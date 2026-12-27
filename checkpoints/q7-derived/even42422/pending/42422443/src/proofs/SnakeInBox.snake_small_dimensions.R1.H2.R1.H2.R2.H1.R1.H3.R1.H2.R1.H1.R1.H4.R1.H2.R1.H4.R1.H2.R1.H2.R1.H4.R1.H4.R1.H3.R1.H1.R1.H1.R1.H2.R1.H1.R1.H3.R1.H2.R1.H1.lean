import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s32307 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457327) (lf 57349) (lf 57349)) (node (lf 15369412773) (lf 1135006071473012788) (lf 15369412773) (lf 15369412773)) (node (lf 44535120437257) (lf 8486511172588747358248) (lf 44535120437257) (lf 44535120437257)) (node (lf 1099008066820014244) (lf 107762474844186) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 9740205152083657170950) (lf 3277151) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 91277957943850287122137102) (lf 1008922877850550356) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12396716473473078771784) (lf 9298059838636526469184) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 140203773255855) (lf 122057602613296) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 117110136283283) (lf 1035935126880305176) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362543157) (lf 1144050654123114616) (lf 4362543157) (lf 4362543157)) (node (lf 16711868569) (lf 8117233999950018412552) (lf 16711868569) (lf 16711868569)) (lf 16712106168)) (node (node (lf 10478164998020038606868) (lf 1144001176099864606) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362592315) (lf 8412553052910864777244) (lf 4362592315) (lf 4362592315)) (node (lf 69825364451359) (lf 84671925010446) (lf 69825364451359) (lf 69825364451359)) (lf 8389533761))) (node (node (node (lf 1138823) (lf 3359035) (lf 1138823) (lf 1138823)) (node (lf 1384489) (lf 1116994971498381370) (lf 1384489) (lf 1384489)) (node (lf 1486246157188972610) (lf 7379562416274619760686) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 7449976939) (lf 114361021104176) (lf 7449976939) (lf 7449976939))) (node (node (lf 1286285) (lf 3309933) (lf 1286285) (lf 1286285)) (node (lf 1369155863667154990) (lf 1026938375871692886) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 6107586579) (lf 9298276011418640646208) (lf 6107586579) (lf 6107586579)) (node (lf 62129722499121) (lf 120959567364166) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10268893331) (lf 878300893853155356) (lf 10268893331) (lf 10268893331)) (node (lf 16711688377) (lf 8412553050711841521688) (lf 16711688377) (lf 16711688377)) (node (lf 1117015867118911640) (lf 130851011411976) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 16846119099)) (node (node (lf 8117414155484147122316) (lf 1026927928699289640) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12819226783) (lf 9298167905236374257692) (lf 12819226783) (lf 12819226783)) (node (lf 9371954918371161194702) (lf 108861181181966) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3383707))) (node (node (node (lf 2483134469) (lf 3260741) (lf 2483134469) (lf 2483134469)) (node (lf 828759099802173604) (lf 1035933476740448320) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 14027432133) (lf 7379562419573154644020) (lf 14027432133) (lf 14027432133)) (node (lf 13429788193594314408036) (lf 122058944790596) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 14027202703) (lf 3424633) (lf 14027202703) (lf 14027202703)) (node (lf 12953460905) (lf 1117015862219309152) (lf 12953460905) (lf 12953460905)) (node (lf 14295916693) (lf 8855446078252865290324) (lf 14295916693) (lf 14295916693)) (lf 2056437)) (node (node (lf 10268893321) (lf 1035935127148740636) (lf 10268893321) (lf 10268893321)) (node (lf 35738222026805) (lf 9372062965723380514840) (lf 35738222026805) (lf 35738222026805)) (node (lf 16846119067) (lf 81373255860236) (lf 16846119067) (lf 16846119067)) (lf 139104664395965)) (node (node (lf 999903581552459926) (lf 963865987097739310) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 680003) (lf 8855337962174994251806) (lf 680003) (lf 680003)) (node (lf 1859683) (lf 114359142055956) (lf 1859683) (lf 1859683)) (lf 3326223))) (node (node (node (lf 4764803079) (lf 3391829) (lf 4764803079) (lf 4764803079)) (node (lf 15906349221) (lf 1026930675532202056) (lf 15906349221) (lf 15906349221)) (node (lf 5302181903) (lf 8855337977568157040698) (lf 5302181903) (lf 5302181903)) (node (lf 69826572574823) (lf 130856648556636) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10403094675) (lf 810731505138958360) (lf 10403094675) (lf 10403094675)) (node (lf 846777897163456660) (lf 1080990363735162982) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 1540282755446259734) (lf 9372081019704308629600) (lf 1540282755446259734) (lf 1540282755446259734)) (lf 7852564533)) (node (node (lf 6862900449933387776138) (lf 900806796221415454) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12685107381) (lf 8855193845887406506012) (lf 12685107381) (lf 12685107381)) (node (lf 139103322218715) (lf 7305703363693911605260) (lf 139103322218715) (lf 139103322218715)) (lf 140203706269886)) (node (node (lf 10773348927599102173218) (lf 878307492533633076) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 8412670172895966150788) (lf 7379535391378320605224) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 64328745918533) (lf 122055723565076) (lf 64328745918533) (lf 64328745918533)) (lf 3440927)))) (node (node (node (node (lf 155655) (lf 3326257) (lf 155655) (lf 155655)) (node (lf 2751782947) (lf 864793392365174842) (lf 2751782947) (lf 2751782947)) (node (lf 14027399367) (lf 9371954888128416448552) (lf 14027399367) (lf 14027399367)) (node (lf 1612345298024710182) (lf 129752707727386) (lf 1612345298024710182) (lf 1612345298024710182))) (node (node (lf 13490135177) (lf 3309923) (lf 13490135177) (lf 13490135177)) (node (lf 131404458745999) (lf 1035944475614822484) (lf 131404458745999) (lf 131404458745999)) (node (lf 1513271053890756680) (lf 9298113881832055013440) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 9372026984762365821102) (lf 107764756545596) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 117110136316053) (lf 1116999920173121560) (lf 117110136316053) (lf 117110136316053)) (node (lf 4362543145) (lf 6862891440528599253016) (lf 4362543145) (lf 4362543145)) (node (lf 16711852233) (lf 7231817306008113594376) (lf 16711852233) (lf 16711852233)) (lf 8389615707)) (node (node (lf 103914386186389) (lf 878300894658461736) (lf 103914386186389) (lf 103914386186389)) (node (lf 4228341807) (lf 7379562406379015110684) (lf 4228341807) (lf 4228341807)) (node (lf 105785658228184424664121374) (lf 103363622961166) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 8120967233))) (node (node (node (lf 1204363) (lf 3522875) (lf 1204363) (lf 1204363)) (node (lf 31338833158153) (lf 1144016569262653498) (lf 31338833158153) (lf 31338833158153)) (node (lf 1925325) (lf 9371846805035894243374) (lf 1925325) (lf 1925325)) (node (lf 8255299691) (lf 129754184122416) (lf 8255299691) (lf 8255299691))) (node (node (lf 1216014783430647814) (lf 3285391) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 16174686383) (lf 1117010364661170262) (lf 16174686383) (lf 16174686383)) (node (lf 14698602707) (lf 9371909869724328706120) (lf 14698602707) (lf 14698602707)) (node (lf 132507191877809) (lf 130855172161606) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14429642899) (lf 878307490923020316) (lf 14429642899) (lf 14429642899)) (node (lf 9150449853405299277976) (lf 8855301930079440338968) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 8255152219) (lf 8117360100739585015816) (lf 8255152219) (lf 8255152219)) (lf 68727732019261)) (node (node (lf 52228882882575) (lf 1116985075893731368) (lf 52228882882575) (lf 52228882882575)) (node (lf 1581121) (lf 9150666010240467468316) (lf 1581121) (lf 1581121)) (node (lf 9371954918370892693662) (lf 8781650056275731136526) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3326217))) (node (node (node (lf 4630814725) (lf 3211591) (lf 4630814725) (lf 4630814725)) (node (lf 828759099802157192) (lf 1116998270033264704) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 14832738501) (lf 8855446060660679245876) (lf 14832738501) (lf 14832738501)) (node (lf 1639378441600868452) (lf 120959567364166) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 14027202697) (lf 3539321) (lf 14027202697) (lf 14027202697)) (node (lf 1482805) (lf 1144037459983581280) (lf 1482805) (lf 1482805)) (node (lf 14832803989) (lf 9372026969911710318676) (lf 14832803989) (lf 14832803989)) (lf 2056403)) (node (node (lf 12416393353) (lf 1116999920441557020) (lf 12416393353) (lf 12416393353)) (node (lf 68723570860085) (lf 7084261378811794538524) (lf 68723570860085) (lf 68723570860085)) (node (lf 68725987057755) (lf 90169349013516) (lf 68725987057755) (lf 68725987057755)) (lf 1139548161054572732)) (node (node (lf 1335331) (lf 1026927929101942830) (lf 1335331) (lf 1335331)) (node (lf 1728707) (lf 9298167906335885885470) (lf 1728707) (lf 1728707)) (node (lf 7181492323) (lf 129752305074196) (lf 7181492323) (lf 7181492323)) (lf 3375385))) (node (node (node (lf 13355786375) (lf 3408215) (lf 13355786375) (lf 13355786375)) (node (lf 129754184581260) (lf 1080973871060746312) (lf 129754184581260) (lf 129754184581260)) (node (lf 14027448519) (lf 9150593969139103825978) (lf 14027448519) (lf 14027448519)) (node (lf 110620845065368920025317422) (lf 1933420) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 945840594210685075) (lf 864774700667502616) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 1098981675319459988) (lf 1135033559263707238) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 14967038103) (lf 9372063014101892137072) (lf 14967038103) (lf 14967038103)) (lf 16712114389)) (node (node (lf 8043618172539877081226) (lf 963877533244899358) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953559221) (lf 6862972507520915324956) (lf 12953559221) (lf 12953559221)) (node (lf 139103053717661) (lf 8117450174931155845132) (lf 139103053717661) (lf 139103053717661)) (lf 8523849825)) (node (node (lf 11342749859) (lf 954870335466537012) (lf 11342749859) (lf 11342749859)) (node (lf 98531217785703672605851654) (lf 9150449844055423057960) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 130307497681093) (lf 107762474844186) (lf 130307497681093) (lf 130307497681093)) (lf 3326245)))) (node (node (node (node (lf 548883) (lf 3506485) (lf 548883) (lf 548883)) (node (lf 11342766243) (lf 954865384912748602) (lf 11342766243) (lf 11342766243)) (node (lf 114912455598217) (lf 9298194933431208296488) (lf 114912455598217) (lf 114912455598217)) (node (lf 127008828350631) (lf 114360215797796) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1171595) (lf 3359079) (lf 1171595) (lf 1171595)) (node (lf 1071961176731410574) (lf 1117009268907638868) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 132506252353737) (lf 9298167925027583557696) (lf 132506252353737) (lf 132506252353737)) (node (lf 7584211053) (lf 129754989428796) (lf 7584211053) (lf 7584211053))) (node (node (lf 7822230220957885309074) (lf 1144021517937393688) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 8120639529) (lf 8855220865286147522584) (lf 8120639529) (lf 8120639529)) (node (lf 15101141145) (lf 103363220307976) (lf 15101141145) (lf 15101141145)) (lf 17114833147)) (node (node (lf 121508719730843) (lf 900812293779554344) (lf 121508719730843) (lf 121508719730843)) (node (lf 8523341855) (lf 9150449837458353291292) (lf 8523341855) (lf 8523341855)) (node (lf 123710025162911) (lf 120955809267726) (lf 123710025162911) (lf 123710025162911)) (lf 3227907))) (node (node (node (lf 1597587) (lf 3350935) (lf 1597587) (lf 1597587)) (node (lf 10920724715757726105608) (lf 954868683447631936) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1925327) (lf 9298239972726016966702) (lf 1925327) (lf 1925327)) (node (lf 15906726115) (lf 120958896275516) (lf 15906726115) (lf 15906726115))) (node (node (lf 11745353871) (lf 3359091) (lf 11745353871) (lf 11745353871)) (node (lf 132504104607919) (lf 1144031962425442390) (lf 132504104607919) (lf 132504104607919)) (node (lf 1744981) (lf 9371954905720602493000) (lf 1744981) (lf 1744981)) (node (lf 1085498367919390896) (lf 122060555403356) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 7895918115861830975622) (lf 954870333855924252) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11585104751533025091610) (lf 8855446045267516456984) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 14967087323) (lf 107761266884616) (lf 14967087323) (lf 14967087323)) (lf 68727329366109)) (node (node (lf 87421577519247) (lf 1144006673658003496) (lf 87421577519247) (lf 87421577519247)) (node (lf 869299194305118384) (lf 9372062967922403770396) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 6510338141) (lf 6051225691885624573972) (lf 6510338141) (lf 6510338141)) (lf 3260685))) (node (node (node (lf 13221568645) (lf 3342667) (lf 13221568645) (lf 13221568645)) (node (lf 163834346553378) (lf 1144019867797536832) (lf 163834346553378) (lf 163834346553378)) (node (lf 14832738445) (lf 9298239976024551850036) (lf 14832738445) (lf 14832738445)) (node (lf 16980484331) (lf 130855172161606) (lf 16980484331) (lf 16980484331))) (node (node (lf 114361021612172) (lf 3539325) (lf 114361021612172) (lf 114361021612172)) (node (lf 11363716799950966136852) (lf 1080989264223535204) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 121510330671253) (lf 8855464099248444571744) (lf 121510330671253) (lf 121510330671253)) (lf 8389599349)) (node (node (lf 50031738724379) (lf 1144021518205829148) (lf 50031738724379) (lf 50031738724379)) (node (lf 68723839311901) (lf 6420223628153316507676) (lf 68723839311901) (lf 68723839311901)) (node (lf 53332555767837) (lf 108861046964236) (lf 53332555767837) (lf 53332555767837)) (lf 8523735135)) (node (node (lf 11208532131) (lf 1116988374428614702) (lf 11208532131) (lf 11208532131)) (node (lf 11953868501719538221060) (lf 9298275992726942973982) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15772475619) (lf 96766955749396) (lf 15772475619) (lf 15772475619)) (lf 3490073))) (node (node (node (lf 13355901063) (lf 3490139) (lf 13355901063) (lf 13355901063)) (node (lf 4228259887) (lf 1135017066589290568) (lf 4228259887) (lf 4228259887)) (node (lf 14966972615) (lf 9372026955618059157562) (lf 14966972615) (lf 14966972615)) (node (lf 140203907735787) (lf 8117450188125295378468) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 29139004497941) (lf 954846693215076376) (lf 29139004497941) (lf 29139004497941)) (node (lf 1564857) (lf 1117024658312331376) (lf 1564857) (lf 1564857)) (node (lf 14430150857) (lf 76974940848136) (lf 14430150857) (lf 14430150857)) (lf 16980549813)) (node (node (lf 51129237069845) (lf 1026927928028200990) (lf 51129237069845) (lf 51129237069845)) (node (lf 16980123837) (lf 6862999529118679597084) (lf 16980123837) (lf 16980123837)) (node (lf 9298167940976811278492) (lf 120955675049996) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 8523817025)) (node (node (lf 15369281699) (lf 1026919680415924276) (lf 15369281699) (lf 15369281699)) (node (lf 7896134315035445444742) (lf 8855337967672552390696) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 134706081079461) (lf 122056126218266) (lf 134706081079461) (lf 134706081079461)) (lf 3457321)))) (node (node (node (node (lf 1138821) (lf 3424567) (lf 1138821) (lf 1138821)) (node (lf 15503515811) (lf 1026922978950807610) (lf 15503515811) (lf 15503515811)) (node (lf 745551) (lf 9298275998224501112872) (lf 745551) (lf 745551)) (node (lf 127008761233574) (lf 129753378816036) (lf 127008761233574) (lf 127008761233574))) (node (node (lf 17985282052) (lf 3178861) (lf 17985282052) (lf 17985282052)) (node (lf 62125695688745) (lf 1144030866671910996) (lf 62125695688745) (lf 62125695688745)) (node (lf 8855446076609906966728) (lf 8855473088855513284672) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 7584210993) (lf 122058944790596) (lf 7584210993) (lf 7584210993))) (node (node (lf 1237015) (lf 878294296783290396) (lf 1237015) (lf 1237015)) (node (lf 12416622745) (lf 6862999526919656341528) (lf 12416622745) (lf 12416622745)) (node (lf 1008923978503880856) (lf 120955406614536) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 17114816747)) (node (node (lf 846763051944411276) (lf 963862688562855976) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 17114341567) (lf 8265105201110486532124) (lf 17114341567) (lf 17114341567)) (node (lf 122610245099679) (lf 130851414065166) (lf 122610245099679) (lf 122610245099679)) (lf 3449251))) (node (node (node (lf 1409359877) (lf 3547567) (lf 1409359877) (lf 1409359877)) (node (lf 92919941079177) (lf 1008911878976176192) (lf 92919941079177) (lf 92919941079177)) (node (lf 1925339) (lf 7896044232040197341236) (lf 1925339) (lf 1925339)) (node (lf 1126030764565946594) (lf 130854501072956) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 11879440525) (lf 3539315) (lf 11879440525) (lf 11879440525)) (node (lf 16174686377) (lf 1035951068926492768) (lf 16174686377) (lf 16174686377)) (node (lf 12544308438262509879316) (lf 9372026963314640552008) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 958563) (lf 129757271130206) (lf 958563) (lf 958563))) (node (node (lf 10330428896601853558792) (lf 1008913529384468508) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 137451705696443) (lf 9150666008041444212760) (lf 137451705696443) (lf 137451705696443)) (node (lf 14967070931) (lf 120955406614536) (lf 14967070931) (lf 14967070931)) (lf 139105067180221)) (node (node (lf 122606218043535) (lf 878307492130979886) (lf 122606218043535) (lf 122606218043535)) (node (lf 106115624272048) (lf 9150422816960100646942) (lf 106115624272048) (lf 106115624272048)) (node (lf 123710025212113) (lf 96766955749396) (lf 123710025212113) (lf 123710025212113)) (lf 3211535))) (node (node (node (lf 13221666949) (lf 3260753) (lf 13221666949) (lf 13221666949)) (node (lf 12685025421) (lf 963880280748900424) (lf 12685025421) (lf 12685025421)) (node (lf 7449747535) (lf 9372080995515052818484) (lf 7449747535) (lf 7449747535)) (node (lf 16175177933) (lf 130855843250256) (lf 16175177933) (lf 16175177933))) (node (node (lf 1812111379) (lf 711652313336627224) (lf 1812111379) (lf 1812111379)) (node (lf 134702591025301) (lf 1135032459752079460) (lf 134702591025301) (lf 134702591025301)) (node (lf 52232641372183) (lf 9298240000213807661152) (lf 52232641372183) (lf 52232641372183)) (lf 8389566565)) (node (node (lf 10404369013426366930962) (lf 878300893987373086) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 11658900736126696718364) (lf 7379454319987958022172) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 12839366271999406669852) (lf 1146892) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 140203773386943)) (node (node (lf 1351717) (lf 1144021519413788718) (lf 1351717) (lf 1351717)) (node (lf 8412670172896167502018) (lf 9297942731852075089960) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876069) (lf 107762072190996) (lf 1876069) (lf 1876069)) (lf 3277083))) (node (node (node (lf 40134926082057) (lf 3293533) (lf 40134926082057) (lf 40134926082057)) (node (lf 3154436111) (lf 1144024269602144328) (lf 3154436111) (lf 3154436111)) (node (lf 14966972559) (lf 8412616123096857378880) (lf 14966972559) (lf 14966972559)) (node (lf 140203907735727) (lf 107763951239216) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 83418980732527781374738436) (lf 1008913529116033048) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1564823) (lf 1144046256076603504) (lf 1564823) (lf 1564823)) (node (lf 16711950551) (lf 5682263782215928414216) (lf 16711950551) (lf 16711950551)) (lf 9298276040562678857908)) (node (node (lf 33537050976269) (lf 1116979578335592478) (lf 33537050976269) (lf 33537050976269)) (node (lf 139100905971869) (lf 9297969746852769595420) (lf 139100905971869) (lf 139100905971869)) (node (lf 69825498701915) (lf 130851279847436) (lf 69825498701915) (lf 69825498701915)) (lf 8389599345)) (node (node (lf 15369314469) (lf 1080962875944468532) (lf 15369314469) (lf 15369314469)) (node (lf 1646665) (lf 8265096200508301541416) (lf 1646665) (lf 1646665)) (node (lf 1099008066820260004) (lf 8191147086930162090010) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3244331))))) (node (node (node (node (node (lf 155653) (lf 3178801) (lf 155653) (lf 155653)) (node (lf 125906229436549) (lf 1135014320561684532) (lf 125906229436549) (lf 125906229436549)) (node (lf 114912455614661) (lf 8855446054063609479208) (lf 114912455614661) (lf 114912455614661)) (node (lf 1892455) (lf 108861986488346) (lf 1892455) (lf 1892455))) (node (node (lf 9740205152083657170948) (lf 3318163) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 97318524477583) (lf 1026937272601968724) (lf 97318524477583) (lf 97318524477583)) (node (lf 1513262256791076936) (lf 9371846814931498893376) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 9372026984762366017742) (lf 8781650074967428808752) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 86321931657349) (lf 1080947482781679640) (lf 86321931657349) (lf 86321931657349)) (node (lf 3825639465) (lf 1144050657881211000) (lf 3825639465) (lf 3825639465)) (node (lf 15101239497) (lf 8191020976244990836744) (lf 15101239497) (lf 15101239497)) (lf 2056315)) (node (node (lf 10478164998020038606860) (lf 1144021518340046878) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362592303) (lf 8486340029205837201436) (lf 4362592303) (lf 4362592303)) (node (lf 69825364418591) (lf 8781343811501069385742) (lf 69825364418591) (lf 69825364418591)) (lf 8389402689))) (node (node (node (lf 1204359) (lf 3440955) (lf 1204359) (lf 1204359)) (node (lf 22542605918217) (lf 1116999922454822970) (lf 22542605918217) (lf 22542605918217)) (node (lf 1695949) (lf 8855301942174068244526) (lf 1695949) (lf 1695949)) (node (lf 8255283307) (lf 120958090969136) (lf 8255283307) (lf 8255283307))) (node (node (lf 1679501) (lf 3342701) (lf 1679501) (lf 1679501)) (node (lf 1369155863667154984) (lf 1035945571368353878) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 14430150867) (lf 9372062987713613070400) (lf 14430150867) (lf 14430150867)) (node (lf 7583965233) (lf 8781641079862801956934) (lf 7583965233) (lf 7583965233))) (node (node (lf 10671562903) (lf 837755301926486044) (lf 10671562903) (lf 10671562903)) (node (lf 12416524441) (lf 9150422813661565763608) (lf 12416524441) (lf 12416524441)) (node (lf 1794139) (lf 7231862342004387381256) (lf 1794139) (lf 1794139)) (lf 9372081034554964132026)) (node (node (lf 990895282651824268) (lf 1035920282600914984) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 17114325167) (lf 9371954881531346681884) (lf 17114325167) (lf 17114325167)) (node (lf 8265145767599913156766) (lf 114358739402766) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3178761))) (node (node (node (lf 4630618117) (lf 3293509) (lf 4630618117) (lf 4630618117)) (node (lf 792726454291169416) (lf 1035935129564659776) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 14832771277) (lf 8265006135112823734324) (lf 14832771277) (lf 14832771277)) (node (lf 1639371844329750628) (lf 1605700) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 11879424137) (lf 3449251) (lf 11879424137) (lf 11879424137)) (node (lf 132504104607913) (lf 1117015865977405536) (lf 132504104607913) (lf 132504104607913)) (node (lf 121510330785941) (lf 9298167936022699835476) (lf 121510330785941) (lf 121510330785941)) (lf 2007267)) (node (node (lf 101715094446217) (lf 1080949681804935196) (lf 101715094446217) (lf 101715094446217)) (node (lf 35738222026781) (lf 9372080980121890029592) (lf 35738222026781) (lf 35738222026781)) (node (lf 9224371956933029675162) (lf 6051198665889813790732) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 139104127525053)) (node (node (lf 999903581552459918) (lf 1008901983371526190) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 811075) (lf 9371846796239801221150) (lf 811075) (lf 811075)) (node (lf 6913040483) (lf 120956211920916) (lf 6913040483) (lf 6913040483)) (lf 3391763))) (node (node (node (lf 1543626759) (lf 3490133) (lf 1543626759) (lf 1543626759)) (node (lf 15906152589) (lf 1026930679290298440) (lf 15906152589) (lf 15906152589)) (node (lf 7449862223) (lf 9371846811632964010042) (lf 7449862223) (lf 7449862223)) (node (lf 62129856897071) (lf 1818718) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 14161191059) (lf 878300893584719896) (lf 14161191059) (lf 14161191059)) (node (lf 1098981675520925860) (lf 1080990367493259366) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14967038163) (lf 9298240002412830916708) (lf 14967038163) (lf 14967038163)) (lf 7852433461)) (node (node (lf 8043492070650799079562) (lf 954849991749959710) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 139100906021045) (lf 9150341751067296202780) (lf 139100906021045) (lf 139100906021045)) (node (lf 139103322218709) (lf 96766418878476) (lf 139103322218709) (lf 139103322218709)) (lf 1148555359906676926)) (node (node (lf 10773348921001831055364) (lf 900818890849321012) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1630279) (lf 7379562412976084877352) (lf 1630279) (lf 1630279)) (node (lf 59930162274341) (lf 129752305074196) (lf 59930162274341) (lf 59930162274341)) (lf 3178789)))) (node (node (node (node (lf 286727) (lf 3375413) (lf 286727) (lf 286727)) (node (lf 3154452519) (lf 878307492936286266) (lf 3154452519) (lf 3154452519)) (node (lf 114912455614601) (lf 8855464068462118993960) (lf 114912455614601) (lf 114912455614601)) (node (lf 1612349146650951718) (lf 96768029491236) (lf 1612349146650951718) (lf 1612349146650951718))) (node (node (lf 13490266249) (lf 3375461) (lf 13490266249) (lf 13490266249)) (node (lf 855780697969049742) (lf 1080980468130512980) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14027432137) (lf 9371900858127027437632) (lf 14027432137) (lf 14027432137)) (node (lf 9372026984762097385646) (lf 114361826410556) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 117110136348821) (lf 1134990678310223896) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362543129) (lf 8855139800492854706200) (lf 4362543129) (lf 4362543129)) (node (lf 14295834777) (lf 8191047997842755108872) (lf 14295834777) (lf 14295834777)) (lf 8389615675)) (node (node (lf 121506572230805) (lf 837761898996252712) (lf 121506572230805) (lf 121506572230805)) (node (lf 4228341791) (lf 8265006121918684200988) (lf 4228341791) (lf 4228341791)) (node (lf 105785658228184424395685918) (lf 107761669537806) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 7584096321))) (node (node (node (lf 1335435) (lf 3178813) (lf 1335435) (lf 1335435)) (node (lf 31339370061833) (lf 1144021520219095098) (lf 31339370061833) (lf 31339370061833)) (node (lf 1679499) (lf 8855446057362144362542) (lf 1679499) (lf 1679499)) (node (lf 909419) (lf 130853695766576) (lf 909419) (lf 909419))) (node (node (lf 1216014783430770703) (lf 3309935) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 106114751783081) (lf 1117010368419266646) (lf 106114751783081) (lf 106114751783081)) (node (lf 14430134419) (lf 8855446071655795523656) (lf 14430134419) (lf 14430134419)) (node (lf 132507057660081) (lf 122059750096976) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10671546503) (lf 900805696709787676) (lf 10671546503) (lf 10671546503)) (node (lf 1531963) (lf 9298023787849274884120) (lf 1531963) (lf 1531963)) (node (lf 6241869851) (lf 96766150443016) (lf 6241869851) (lf 6241869851)) (lf 8389501021)) (node (node (lf 52231030431759) (lf 1116999921246863400) (lf 52231030431759) (lf 52231030431759)) (node (lf 4362575921) (lf 9298239962830412316700) (lf 4362575921) (lf 4362575921)) (node (lf 9371950412022486253726) (lf 129751902421006) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3178765))) (node (node (node (lf 9463472261) (lf 3227975) (lf 9463472261) (lf 9463472261)) (node (lf 163831125229602) (lf 1116999922857476160) (lf 163831125229602) (lf 163831125229602)) (node (lf 15906480325) (lf 9150593965840568942644) (lf 15906480325) (lf 15906480325)) (node (lf 132507057873125) (lf 122059079008326) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 96766553849992) (lf 3187075) (lf 96766553849992) (lf 96766553849992)) (node (lf 33538661720085) (lf 1144037463741677664) (lf 33538661720085) (lf 33538661720085)) (node (lf 16443416773) (lf 9372081013107238862932) (lf 16443416773) (lf 16443416773)) (lf 1859795)) (node (node (lf 828746454143238280) (lf 1134992877333479452) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 68723570860061) (lf 7895918118056491204636) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725718605909) (lf 96766418878476) (lf 68725718605909) (lf 68725718605909)) (lf 1139548160517701820)) (node (node (lf 303139) (lf 1035923581135798318) (lf 303139) (lf 303139)) (node (lf 1859779) (lf 9371954882630858309662) (lf 1859779) (lf 1859779)) (node (lf 106993846205060452603936802) (lf 7231862348601457147924) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 3408153))) (node (node (node (lf 10134610055) (lf 3473751) (lf 10134610055) (lf 10134610055)) (node (lf 129754989985932) (lf 1080973874818842696) (lf 129754989985932) (lf 129754989985932)) (node (lf 14966989007) (lf 9298167921729048674362) (lf 14966989007) (lf 14966989007)) (node (lf 110621361578709332567638062) (lf 1949806) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1220629) (lf 878307490654584856) (lf 1220629) (lf 1220629)) (node (lf 516119) (lf 1135033563021803622) (lf 516119) (lf 516119)) (node (lf 14430036119) (lf 9372081028500401651824) (lf 14430036119) (lf 14430036119)) (lf 16712114357)) (node (node (lf 1286173) (lf 1008893187278503966) (lf 1286173) (lf 1286173)) (node (lf 106115557138589) (lf 7084333436405832597532) (lf 106115557138589) (lf 106115557138589)) (node (lf 9298167940976811344076) (lf 107761535320076) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 8523849793)) (node (node (lf 99517145063587) (lf 963869285632622644) (lf 99517145063587) (lf 99517145063587)) (node (lf 98531217821732469624815622) (lf 9298023796645367906344) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 130307497681061) (lf 108861986488346) (lf 130307497681061) (lf 130307497681061)) (lf 3375401)))) (node (node (node (node (lf 548899) (lf 3522869) (lf 548899) (lf 548899)) (node (lf 11745435815) (lf 963872584167505978) (lf 11745435815) (lf 11745435815)) (node (lf 13490495625) (lf 9150666016837537234984) (lf 13490495625) (lf 13490495625)) (node (lf 131407143297191) (lf 120957285662756) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1269899) (lf 3408231) (lf 1269899) (lf 1269899)) (node (lf 1071961176664227982) (lf 1135023663659057236) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 15101206729) (lf 9371954901322555981888) (lf 15101206729) (lf 15101206729)) (node (lf 62129856946257) (lf 108864805060676) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 7822230218758660702340) (lf 711654512359882780) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8120639513) (lf 9150368770466037219352) (lf 8120639513) (lf 8120639513)) (node (lf 16711950489) (lf 107761266884616) (lf 16711950489) (lf 16711950489)) (lf 16980599019)) (node (node (lf 121506572181645) (lf 900827139132686376) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953575611) (lf 9298023790048298139676) (lf 12953575611) (lf 12953575611)) (node (lf 140202833862863) (lf 122055320911886) (lf 140202833862863) (lf 140202833862863)) (lf 3252619))) (node (node (node (lf 1597603) (lf 3375425) (lf 1597603) (lf 1597603)) (node (lf 10920724719606218145800) (lf 954870336271843392) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1695883) (lf 9298276001523035996206) (lf 1695883) (lf 1695883)) (node (lf 16846266603) (lf 122058407919676) (lf 16846266603) (lf 16846266603))) (node (node (lf 13892837519) (lf 3391859) (lf 13892837519) (lf 13892837519)) (node (lf 16174686383) (lf 1144031966183538774) (lf 16174686383) (lf 16174686383)) (node (lf 51132995625029) (lf 9371972920119112007752) (lf 51132995625029) (lf 51132995625029)) (node (lf 1085498367919390896) (lf 8781650099156684619868) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1253401) (lf 963856091493089308) (lf 1253401) (lf 1253401)) (node (lf 105016045559963) (lf 9150593950447406153752) (lf 105016045559963) (lf 105016045559963)) (node (lf 14832853203) (lf 108860778528776) (lf 14832853203) (lf 14832853203)) (lf 68726792364093)) (node (node (lf 105014032031887) (lf 1144021519011135528) (lf 105014032031887) (lf 105014032031887)) (node (lf 869299194305118384) (lf 9372080982320913285148) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 6510338129) (lf 8117261028144852451348) (lf 6510338129) (lf 6510338129)) (lf 3293453))) (node (node (node (lf 10000375941) (lf 3178833) (lf 10000375941) (lf 10000375941)) (node (lf 12685025445) (lf 1144021520621748288) (lf 12685025445) (lf 12685025445)) (node (lf 15906480269) (lf 9372026952319524274228) (lf 15906480269) (lf 15906480269)) (node (lf 139104396091621) (lf 120960238452816) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 114361021612168) (lf 3383707) (lf 114361021612168) (lf 114361021612168)) (node (lf 11363716797751741415444) (lf 1080989267981631588) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 134705007206549) (lf 9298185957018279116896) (lf 134705007206549) (lf 134705007206549)) (lf 8121131109)) (node (node (lf 10404224882845128286226) (lf 756691608145297438) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 68723570810909) (lf 6641584557038233780252) (lf 68723570810909) (lf 68723570810909)) (node (lf 68725987057693) (lf 114358605185036) (lf 68725987057693) (lf 68725987057693)) (lf 8523735103)) (node (node (lf 15235063971) (lf 1116999921649516590) (lf 15235063971) (lf 15235063971)) (node (lf 11953940559313576148996) (lf 9372062969021915398174) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15504007331) (lf 7305757411287486660628) (lf 15504007331) (lf 15504007331)) (lf 3522841))) (node (node (node (lf 13356032135) (lf 3178845) (lf 13356032135) (lf 13356032135)) (node (lf 3288719375) (lf 1135017070347386952) (lf 3288719375) (lf 3288719375)) (node (lf 16040714439) (lf 9298276008120105762874) (lf 16040714439) (lf 16040714439)) (node (lf 140203907735783) (lf 107763145932836) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 46731190542357) (lf 954870333587488792) (lf 46731190542357) (lf 46731190542357)) (node (lf 1515687) (lf 1117024662070427760) (lf 1515687) (lf 1515687)) (node (lf 16711868629) (lf 5460875831733246869512) (lf 16711868629) (lf 16711868629)) (lf 16443547861)) (node (node (lf 33537051025421) (lf 1035914785042776094) (lf 33537051025421) (lf 33537051025421)) (node (lf 139101174472861) (lf 7084360458003596869660) (lf 139101174472861) (lf 139101174472861)) (node (lf 9298154428528259072156) (lf 8781641047976964751372) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 8523751521)) (node (node (lf 125906229436579) (lf 1026927929504596020) (lf 125906229436579) (lf 125906229436579)) (node (lf 8486430125394151096454) (lf 9150485872852442087464) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 130307497435301) (lf 1261594) (lf 130307497435301) (lf 130307497435301)) (lf 3522857)))) (node (node (node (node (lf 1204357) (lf 3473719) (lf 1204357) (lf 1204357)) (node (lf 15503581351) (lf 1035930178205564986) (lf 15503581351) (lf 15503581351)) (node (lf 876623) (lf 9372062974519473537064) (lf 876623) (lf 876623)) (node (lf 130857387475110) (lf 130852890460196) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 17985404941) (lf 3195245) (lf 17985404941) (lf 17985404941)) (node (lf 62126769446959) (lf 1008923973604081750) (lf 62126769446959) (lf 62126769446959)) (node (lf 5839167571) (lf 9150666030031676768320) (lf 5839167571) (lf 5839167571)) (node (lf 62129856716849) (lf 129755526299716) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 2080579607) (lf 783712106397941788) (lf 2080579607) (lf 2080579607)) (node (lf 16711622837) (lf 9150395792063801491480) (lf 16711622837) (lf 16711622837)) (node (lf 1117015867253227672) (lf 122054918258696) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 17114816731)) (node (node (lf 990878240020267148) (lf 1008898684836642856) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12819325103) (lf 9371909845535072895004) (lf 12819325103) (lf 12819325103)) (node (lf 140202699612319) (lf 96766553096206) (lf 140202699612319) (lf 140202699612319)) (lf 3482023))) (node (node (node (lf 2483101701) (lf 3178821) (lf 2483101701) (lf 2483101701)) (node (lf 97318121808009) (lf 1008913531800387648) (lf 97318121808009) (lf 97318121808009)) (node (lf 1794187) (lf 8264979113515059462196) (lf 1794187) (lf 1794187)) (node (lf 1941613) (lf 108864805060676) (lf 1941613) (lf 1941613))) (node (node (lf 14026924173) (lf 3252619) (lf 14026924173) (lf 14026924173)) (node (lf 1581233) (lf 1035951072684589152) (lf 1581233) (lf 1581233)) (node (lf 12544308434414017740820) (lf 9298276015816687157320) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 958547) (lf 8781713150650979549278) (lf 958547) (lf 958547))) (node (node (lf 1261038683667218440) (lf 1026906486276390940) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 137451571470490) (lf 9298239960631389061144) (lf 137451571470490) (lf 137451571470490)) (node (lf 16846151899) (lf 122054918258696) (lf 16846151899) (lf 16846151899)) (lf 139105067049149)) (node (node (lf 122608365592719) (lf 900815592314437678) (lf 122608365592719) (lf 122608365592719)) (node (lf 106115490054320) (lf 9297996769550045495326) (lf 106115490054320) (lf 106115490054320)) (node (lf 15101321425) (lf 103364025614356) (lf 15101321425) (lf 15101321425)) (lf 3244303))) (node (node (node (lf 13221798021) (lf 3293521) (lf 13221798021) (lf 13221798021)) (node (lf 15906349233) (lf 963880284506996808) (lf 15906349233) (lf 15906349233)) (node (lf 5436465167) (lf 7379562422871689527354) (lf 5436465167) (lf 5436465167)) (node (lf 16980484325) (lf 122060555403356) (lf 16980484325) (lf 16980484325))) (node (node (lf 1812127763) (lf 756688309610414104) (lf 1812127763) (lf 1812127763)) (node (lf 103915996881045) (lf 1135032463510175844) (lf 103915996881045) (lf 103915996881045)) (node (lf 1540282755446358086) (lf 9372026976508780085344) (lf 1540282755446358086) (lf 1540282755446358086)) (lf 8389566549)) (node (node (lf 10404369013426501148690) (lf 878304192522305566) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 106115557187765) (lf 7822176177757792567324) (lf 106115557187765) (lf 106115557187765)) (node (lf 12839492374438441861148) (lf 129751768203276) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 140204511707358)) (node (node (lf 55528088969251) (lf 837768496066019380) (lf 55528088969251) (lf 55528088969251)) (node (lf 7822338331541218279556) (lf 6862999535715749363752) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 59930162520133) (lf 108861583835156) (lf 59930162520133) (lf 59930162520133)) (lf 3326235))) (node (node (node (lf 9740061028098481635332) (lf 3342685) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 4228243471) (lf 963886877818667092) (lf 4228243471) (lf 4228243471)) (node (lf 16040714383) (lf 8486403099391829803072) (lf 16040714383) (lf 16040714383)) (node (lf 140203773485287) (lf 108863462883376) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 83418980840616371656237074) (lf 1026904287253135384) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 1368215) (lf 1144046259834699888) (lf 1368215) (lf 1368215)) (node (lf 15101255833) (lf 81372987424776) (lf 15101255833) (lf 15101255833)) (lf 2039929)) (node (node (lf 51129237020685) (lf 1116999920575774750) (lf 51129237020685) (lf 51129237020685)) (node (lf 16980091037) (lf 9371756723147742019612) (lf 16980091037) (lf 16980091037)) (node (lf 69825498701911) (lf 81373390077966) (lf 69825498701911) (lf 69825498701911)) (lf 8389599329)) (node (node (lf 125906229469349) (lf 1080971125033140276) (lf 125906229469349) (lf 125906229469349)) (node (lf 44535120453701) (lf 9298113868637915480104) (lf 44535120453701) (lf 44535120453701)) (node (lf 1062975421309026468) (lf 8781442897289941483546) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3309867))))) (node (node (node (node (node (lf 286725) (lf 3211569) (lf 286725) (lf 286725)) (node (lf 8412526037914533249156) (lf 1144013270727770164) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13490512069) (lf 9150593959243499175976) (lf 13490512069) (lf 13490512069)) (node (lf 61029808365639) (lf 120956614574106) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 10268778631) (lf 3342687) (lf 10268778631) (lf 10268778631)) (node (lf 131403519221903) (lf 1026937276360065108) (lf 131403519221903) (lf 131403519221903)) (node (lf 1513271052884099144) (lf 8265096213702441074752) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 9372026984762366017710) (lf 129754184122416) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 99516339658901) (lf 1080971123154092056) (lf 99516339658901) (lf 99516339658901)) (node (lf 3825639449) (lf 1144052853146370172) (lf 3825639449) (lf 3825639449)) (node (lf 16711950549) (lf 81372987424776) (lf 16711950549) (lf 16711950549)) (lf 8523849851)) (node (node (lf 10478164998020038557708) (lf 783718703467708456) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 4362592287) (lf 9150422815860589019164) (lf 4362592287) (lf 4362592287)) (node (lf 105785658228184424664186958) (lf 90169483231246) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 8121098337))) (node (node (node (lf 1335431) (lf 3473723) (lf 1335431) (lf 1335431)) (node (lf 26940786663433) (lf 1135009370007896122) (lf 26940786663433) (lf 26940786663433)) (node (lf 1679555) (lf 8265042160611307880494) (lf 1679555) (lf 1679555)) (node (lf 893035) (lf 122057602613296) (lf 893035) (lf 893035))) (node (node (lf 1171471) (lf 3162479) (lf 1171471) (lf 1171471)) (node (lf 12953460911) (lf 1080981567642140758) (lf 12953460911) (lf 12953460911)) (node (lf 14698586323) (lf 9372081002112122585152) (lf 14698586323) (lf 14698586323)) (node (lf 132507192107217) (lf 122059079008326) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14429659287) (lf 878304192388087836) (lf 14429659287) (lf 14429659287)) (node (lf 16711622825) (lf 9297996766251510611992) (lf 16711622825) (lf 16711622825)) (node (lf 6376104027) (lf 8117306057544056471560) (lf 6376104027) (lf 6376104027)) (lf 2072701)) (node (node (lf 1302559) (lf 1080956278874701864) (lf 1302559) (lf 1302559)) (node (lf 17114325151) (lf 8855464061865049227292) (lf 17114325151) (lf 17114325151)) (node (lf 9371954918371161194654) (lf 120955809267726) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3211529))) (node (node (node (lf 2483200005) (lf 3342661) (lf 2483200005) (lf 2483200005)) (node (lf 828755251310133384) (lf 1080969473014235200) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 15906513101) (lf 8855301945472603127860) (lf 15906513101) (lf 15906513101)) (node (lf 1639378441600868458) (lf 129755526299716) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 14026907785) (lf 3473785) (lf 14026907785) (lf 14026907785)) (node (lf 16174686377) (lf 1135030260728823904) (lf 16174686377) (lf 16174686377)) (node (lf 14832804037) (lf 9371954912317672259668) (lf 14832804037) (lf 14832804037)) (lf 2007251)) (node (node (lf 10268876937) (lf 1080971123422527516) (lf 10268876937) (lf 10268876937)) (node (lf 68723839311931) (lf 6198817663272125448220) (lf 68723839311931) (lf 68723839311931)) (node (lf 1810525) (lf 81373255860236) (lf 1810525) (lf 1810525)) (lf 1139548161054703836)) (node (node (lf 999903581552427150) (lf 1008913530592428078) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1614019) (lf 8855446048566051340318) (lf 1614019) (lf 1614019)) (node (lf 7181475939) (lf 122055723565076) (lf 7181475939) (lf 7181475939)) (lf 3227925))) (node (node (node (lf 4764852231) (lf 3539285) (lf 4764852231) (lf 4764852231)) (node (lf 15906349197) (lf 1035937874786959432) (lf 15906349197) (lf 15906349197)) (node (lf 6375989263) (lf 9150548933142830039098) (lf 6375989263) (lf 6375989263)) (node (lf 69826438291503) (lf 129757271130206) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10403111059) (lf 837753102903230488) (lf 10403111059) (lf 10403111059)) (node (lf 1098981675520925844) (lf 1117019160754192486) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 14430134471) (lf 9298240003512342544486) (lf 14430134471) (lf 14430134471)) (lf 16980582645)) (node (node (lf 8043618172539944263818) (lf 954870333990141982) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12685107357) (lf 9297915703657241051164) (lf 12685107357) (lf 12685107357)) (node (lf 123709890928797) (lf 8781442889593360089100) (lf 123709890928797) (lf 123709890928797)) (lf 8523849849)) (node (node (lf 10773348927598900822020) (lf 900827139937992756) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 56630687899719) (lf 8265006128515753967656) (lf 56630687899719) (lf 56630687899719)) (node (lf 64328208785445) (lf 130851816718356) (lf 64328208785445) (lf 64328208785445)) (lf 3227941)))) (node (node (node (node (lf 548871) (lf 3391797) (lf 548871) (lf 548871)) (node (lf 6912548903) (lf 900822189384204346) (lf 6912548903) (lf 6912548903)) (node (lf 13490512009) (lf 9298185926231953539112) (lf 13490512009) (lf 13490512009)) (node (lf 131407143526599) (lf 103365099356196) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 7379454317793297612932) (lf 3391845) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1071961176731410598) (lf 1080980471888609364) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 15101206733) (lf 8855446067257749012544) (lf 15101206733) (lf 15101206733)) (node (lf 9372022478413690945710) (lf 120958896275516) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 6641530511650192507012) (lf 1135014318682636312) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8120705081) (lf 6862900447727854010392) (lf 8120705081) (lf 8120705081)) (node (lf 16711852185) (lf 84671522357256) (lf 16711852185) (lf 16711852185)) (lf 8523833435)) (node (node (lf 103914386186381) (lf 864783496760524840) (lf 103914386186381) (lf 103914386186381)) (node (lf 8523341883) (lf 8412580074508629049372) (lf 8523341883) (lf 8523341883)) (node (lf 140202833862875) (lf 108861181181966) (lf 140202833862875) (lf 140202833862875)) (lf 3162371))) (node (node (node (lf 1597579) (lf 3277117) (lf 1597579) (lf 1597579)) (node (lf 89462576903014139050622984) (lf 900825487919087680) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1695939) (lf 9150593962542034059310) (lf 1695939) (lf 1695939)) (node (lf 876643) (lf 107764756545596) (lf 876643) (lf 876643))) (node (node (lf 9961593105864873598982) (lf 3342703) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 132503030849705) (lf 1135024763170685014) (lf 132503030849705) (lf 132503030849705)) (node (lf 14698569875) (lf 9150593976835685220424) (lf 14698569875) (lf 14698569875)) (node (lf 132507124990160) (lf 129756331606096) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 14429708439) (lf 900827138327379996) (lf 14429708439) (lf 14429708439)) (node (lf 4094124059) (lf 9371810764144247308312) (lf 4094124059) (lf 4094124059)) (node (lf 6376087579) (lf 7231970428395444469768) (lf 6376087579) (lf 6376087579)) (lf 8389500989)) (node (node (lf 10551960982613777399830) (lf 1134999474403246120) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 11806208975238779568176) (lf 9372026939125384740892) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1843297) (lf 130851414065166) (lf 1843297) (lf 1843297)) (lf 3195149))) (node (node (node (lf 10000343173) (lf 3162443) (lf 10000343173) (lf 10000343173)) (node (lf 163834346455074) (lf 1135012668542779456) (lf 163834346455074) (lf 163834346455074)) (node (lf 13758931085) (lf 9298167918430513791028) (lf 13758931085) (lf 13758931085)) (node (lf 139104396091627) (lf 1622086) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 114358739894408) (lf 3219847) (lf 114358739894408) (lf 114358739894408)) (node (lf 11363464596172608667668) (lf 1035953267949748324) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 14295802005) (lf 8855446079352376918102) (lf 14295802005) (lf 14295802005)) (lf 137455329886418)) (node (node (lf 1269787) (lf 1135014318951071772) (lf 1269787) (lf 1269787)) (node (lf 35738221977629) (lf 8264852999531353325596) (lf 35738221977629) (lf 35738221977629)) (node (lf 51133398294557) (lf 103363488743436) (lf 51133398294557) (lf 51133398294557)) (lf 1139544861982818492)) (node (node (lf 319523) (lf 1080959577409585198) (lf 319523) (lf 319523)) (node (lf 1613893) (lf 9298239963929923944478) (lf 1613893) (lf 1613893)) (node (lf 15504023779) (lf 8117306064141126238228) (lf 15504023779) (lf 15504023779)) (lf 3424537))) (node (node (node (lf 11208351879) (lf 3490135) (lf 11208351879) (lf 11208351879)) (node (lf 129754989887628) (lf 1117002668079775816) (lf 129754989887628) (lf 129754989887628)) (node (lf 16040730831) (lf 9150620990736868098106) (lf 16040730831) (lf 16040730831)) (node (lf 110621361578709332299202606) (lf 130857722298476) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 29138736029715) (lf 900803497686532120) (lf 29138736029715) (lf 29138736029715)) (node (lf 319511) (lf 1144040758518464614) (lf 319511) (lf 319511)) (node (lf 999917328870719638) (lf 9372081032898448162936) (lf 999917328870719638) (lf 999917328870719638)) (lf 16980549861)) (node (node (lf 15944730714125) (lf 1008913529518686238) (lf 15944730714125) (lf 15944730714125)) (node (lf 139101174472885) (lf 8264925057125391384604) (lf 139101174472885) (lf 139101174472885)) (node (lf 8265136760400524181660) (lf 108861046964236) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 8523817073)) (node (node (lf 125905424130211) (lf 1008905281906409524) (lf 125905424130211) (lf 125905424130211)) (node (lf 98531217821735768159698950) (lf 9371810772940340330536) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 125909316706469) (lf 114359544709146) (lf 125909316706469) (lf 125909316706469)) (lf 3408169)))) (node (node (node (node (lf 9518817198302440767492) (lf 3359031) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11342766215) (lf 1008908580441292858) (lf 11342766215) (lf 11342766215)) (node (lf 14027399305) (lf 9298239969427482083368) (lf 14027399305) (lf 14027399305)) (node (lf 130857387704518) (lf 122056797306916) (lf 130857387704518) (lf 130857387704518))) (node (node (lf 1155085) (lf 3457383) (lf 1155085) (lf 1155085)) (node (lf 1450033) (lf 1135023667417153620) (lf 1450033) (lf 1450033)) (node (lf 16174948553) (lf 8855464081656258527296) (lf 16174948553) (lf 16174948553)) (node (lf 62129856946225) (lf 120959433146436) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 7822230220957683957892) (lf 756690508633669660) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12953526453) (lf 9297942723055982067736) (lf 12953526453) (lf 12953526453)) (node (lf 16711753881) (lf 108860778528776) (lf 16711753881) (lf 16711753881)) (lf 16980599003)) (node (node (lf 121508719730837) (lf 954855489308098600) (lf 121508719730837) (lf 121508719730837)) (node (lf 12953575599) (lf 8855337961075482624028) (lf 12953575599) (lf 12953575599)) (node (lf 140202833862815) (lf 1163278) (lf 140202833862815) (lf 140202833862815)) (lf 3318163))) (node (node (node (lf 7158066364012550996100) (lf 3408193) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10920724719606218129416) (lf 963875882702389312) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 1794243) (lf 7379535397975390371892) (lf 1794243) (lf 1794243)) (node (lf 16040943843) (lf 1540156) (lf 16040943843) (lf 16040943843))) (node (node (lf 7600842271574514024582) (lf 3473779) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 12953460905) (lf 1026943869671735392) (lf 12953460905) (lf 12953460905)) (node (lf 64327672045637) (lf 9150666034429723279432) (lf 64327672045637) (lf 64327672045637)) (node (lf 132507124760752) (lf 129757136912476) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 10330428896601853558792) (lf 963877533110681628) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 138001394393243) (lf 9298167903037351002136) (lf 138001394393243) (lf 138001394393243)) (node (lf 16846135515) (lf 8781541966586139164680) (lf 16846135515) (lf 16846135515)) (lf 114852565098911132447113276)) (node (node (lf 122606218076303) (lf 810743599766863918) (lf 122606218076303) (lf 122606218076303)) (node (lf 106115624304824) (lf 7379454321087469649950) (lf 106115624304824) (lf 106115624304824)) (node (lf 6510321745) (lf 84672327663636) (lf 6510321745) (lf 6510321745)) (lf 3326221))) (node (node (node (lf 13221601413) (lf 3211601) (lf 13221601413) (lf 13221601413)) (node (lf 11879620749) (lf 954873081494143048) (lf 11879620749) (lf 11879620749)) (node (lf 5436465223) (lf 9298276004821570879540) (lf 5436465223) (lf 5436465223)) (node (lf 16175177957) (lf 1704016) (lf 16175177957) (lf 16175177957))) (node (node (lf 114361021595784) (lf 702645114081869848) (lf 114361021595784) (lf 114361021595784)) (node (lf 103916265447573) (lf 1117018061242564708) (lf 103916265447573) (lf 103916265447573)) (node (lf 9003002017000365523092) (lf 8855473106447699329120) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 8121131093)) (node (node (lf 10404368998033204142098) (lf 783713205909569566) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 11658900736126696767516) (lf 6862945485923151052828) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 68725718556701) (lf 120955675049996) (lf 68725718556701) (lf 68725718556701)) (lf 140204578824415)) (node (node (lf 15235080355) (lf 1135002772938129454) (lf 15235080355) (lf 15235080355)) (node (lf 11953940565910645915652) (lf 7379481348182792060968) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15772442787) (lf 8117414150532183326740) (lf 15772442787) (lf 15772442787)) (lf 3162395))) (node (node (node (lf 1122313) (lf 3195229) (lf 1122313) (lf 1122313)) (node (lf 7449485359) (lf 1144024265844047944) (lf 7449485359) (lf 7449485359)) (node (lf 13893165199) (lf 9372062984415078187066) (lf 13893165199) (lf 13893165199)) (node (lf 132507192058031) (lf 120957285662756) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 46732801155093) (lf 963853892469833752) (lf 46732801155093) (lf 46732801155093)) (node (lf 1515671) (lf 1135039056821846128) (lf 1515671) (lf 1515671)) (node (lf 14430150809) (lf 78074452492296) (lf 14430150809) (lf 14430150809)) (lf 16443547829)) (node (node (lf 51129237069837) (lf 1080950781316562974) (lf 51129237069837) (lf 51129237069837)) (node (lf 12685058205) (lf 8855247889082935050268) (lf 12685058205) (lf 12685058205)) (node (lf 9298167940976408625308) (lf 8781650055176219508748) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 8523751489)) (node (node (lf 12148088997) (lf 1035926879670681652) (lf 12148088997) (lf 12148088997)) (node (lf 8486466154191170060422) (lf 9298059825442386935848) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 134705543946405) (lf 129752707727386) (lf 134705543946405) (lf 134705543946405)) (lf 3162411)))) (node (node (node (node (lf 1335429) (lf 3506487) (lf 1335429) (lf 1335429)) (node (lf 15503515783) (lf 1080966174479351866) (lf 15503515783) (lf 15503515783)) (node (lf 876611) (lf 9372080988917983051816) (lf 876611) (lf 876611)) (node (lf 1071983720075411622) (lf 107763951239216) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 147336437276676) (lf 3244397) (lf 147336437276676) (lf 147336437276676)) (node (lf 62126769446953) (lf 1008923977362178134) (lf 62126769446953) (lf 62126769446953)) (node (lf 6107603027) (lf 9298239982621621616704) (lf 6107603027) (lf 6107603027)) (node (lf 7584194641) (lf 130855037943876) (lf 7584194641) (lf 7584194641))) (node (node (lf 5838675991) (lf 878297595318222876) (lf 5838675991) (lf 5838675991)) (node (lf 12953526441) (lf 7822257240352062128152) (lf 12953526441) (lf 12953526441)) (node (lf 1117010369560772760) (lf 1114120) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 17114816699)) (node (node (lf 990895282651873428) (lf 1008913530189774888) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12819325087) (lf 8855446047466539712540) (lf 12819325087) (lf 12819325087)) (node (lf 140202699579551) (lf 103363622961166) (lf 140202699579551) (lf 140202699579551)) (lf 3514795))) (node (node (node (lf 4630585349) (lf 3195205) (lf 4630585349) (lf 4630585349)) (node (lf 101716168319113) (lf 1026926277485690944) (lf 101716168319113) (lf 101716168319113)) (node (lf 1925259) (lf 9150422829054728552500) (lf 1925259) (lf 1925259)) (node (lf 68726792478821) (lf 114362363281476) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 11879440521) (lf 3375481) (lf 11879440521) (lf 11879440521)) (node (lf 16174817457) (lf 1080987065200279648) (lf 16174817457) (lf 16174817457)) (node (lf 14832804051) (lf 9372062992111659581512) (lf 14832804051) (lf 14832804051)) (node (lf 811091) (lf 130857722298476) (lf 811091) (lf 811091))) (node (node (lf 84122774184073) (lf 1026927927893983260) (lf 84122774184073) (lf 84122774184073)) (node (lf 137451705688218) (lf 9372026936926361485336) (lf 137451705688218) (lf 137451705688218)) (node (lf 14967070875) (lf 129751499767816) (lf 14967070875) (lf 14967070875)) (lf 139104664527069)) (node (node (lf 855771350710796430) (lf 954858787842981934) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 565315) (lf 7379562407478526738462) (lf 565315) (lf 565315)) (node (lf 15101305041) (lf 107762072190996) (lf 15101305041) (lf 15101305041)) (lf 3260687))) (node (node (node (lf 7231862348606289805445) (lf 3342673) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15906250893) (lf 1008916277022687304) (lf 15906250893) (lf 15906250893)) (node (lf 6375989319) (lf 8265006138411358617658) (lf 6375989319) (lf 6375989319)) (node (lf 9298240007368016167116) (lf 1802332) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10109185061857406386195) (lf 878294296514854936) (lf 10109185061857406386195) (lf 10109185061857406386195)) (node (lf 134702859460757) (lf 1144039659006836836) (lf 134702859460757) (lf 134702859460757)) (node (lf 1540282755446358038) (lf 9298276029010826690656) (lf 1540282755446358038) (lf 1540282755446358038)) (lf 8389566517)) (node (node (lf 87421711769747) (lf 864777999202385950) (lf 87421711769747) (lf 87421711769747)) (node (lf 12953559227) (lf 8264898035527627112476) (lf 12953559227) (lf 12953559227)) (node (lf 12839492372788973043740) (lf 130851279847436) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 140204511707326)) (node (node (lf 55528894308389) (lf 878304193998700596) (lf 55528894308389) (lf 55528894308389)) (node (lf 8412634141899923931268) (lf 8264952085320225423400) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 59930162520101) (lf 8781541973183208931348) (lf 59930162520101) (lf 59930162520101)) (lf 3490077))) (node (node (node (lf 9740205143286557491204) (lf 3162463) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 7449468943) (lf 963886881576763476) (lf 7449468943) (lf 7449468943)) (node (lf 1712209) (lf 8855337980866691924032) (lf 1712209) (lf 1712209)) (node (lf 140203773485231) (lf 114361021104176) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 83418980840616371656237060) (lf 1026927927625547800) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 104465954029718) (lf 1135043454868357240) (lf 104465954029718) (lf 104465954029718)) (node (lf 16711868617) (lf 6051198663690790535176) (lf 16711868617) (lf 16711868617)) (lf 206716307144760)) (node (node (lf 51131384569877) (lf 1134993976845107230) (lf 51131384569877) (lf 51131384569877)) (node (lf 9298023808194401697948) (lf 7084387479601361141788) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 53332690001951) (lf 81373390077966) (lf 53332690001951) (lf 53332690001951)) (lf 8389599297)) (node (node (lf 125905424130181) (lf 1116991672963498036) (lf 125905424130181) (lf 125905424130181)) (node (lf 40136939708425) (lf 9371900844932887904296) (lf 40136939708425) (lf 40136939708425)) (node (lf 1099004218327990436) (lf 8191201130125690634266) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3326251))))) (node (node (node (node (node (lf 548869) (lf 3309873) (lf 548869) (lf 548869)) (node (lf 1368103) (lf 1144021519816441908) (lf 1368103) (lf 1368103)) (node (lf 110514274869385) (lf 9298167911833444024360) (lf 110514274869385) (lf 110514274869385)) (node (lf 1612349146651181094) (lf 122056126218266) (lf 1612349146651181094) (lf 1612349146651181094))) (node (node (lf 11342651529) (lf 3514795) (lf 11342651529) (lf 11342651529)) (node (lf 131403384938639) (lf 1035944471856726100) (lf 131403384938639) (lf 131403384938639)) (node (lf 1513271053890756686) (lf 8855392024062220468288) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 8855513644349823500462) (lf 8781713125362212110384) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 117108525703317) (lf 1116976279800709144) (lf 117108525703317) (lf 117108525703317)) (node (lf 8120639541) (lf 1144052856904466556) (lf 8120639541) (lf 8120639541)) (node (lf 15101239449) (lf 84671522357256) (lf 15101239449) (lf 15101239449)) (lf 8389615723)) (node (node (lf 86322065875085) (lf 810740301231980584) (lf 86322065875085) (lf 86322065875085)) (node (lf 8523358271) (lf 9297996768450533867548) (lf 8523358271) (lf 8523358271)) (node (lf 105784551419033653416149022) (lf 96766553096206) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 8121098305))) (node (node (node (lf 1597575) (lf 3506491) (lf 1597575) (lf 1597575)) (node (lf 26940786647049) (lf 1135014320964337722) (lf 26940786647049) (lf 26940786647049)) (node (lf 1794253) (lf 8855337970971087274030) (lf 1794253) (lf 1794253)) (node (lf 7449960547) (lf 1441840) (lf 7449960547) (lf 7449960547))) (node (node (lf 1216014782356905990) (lf 3211631) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 1450159) (lf 1080981571400237142) (lf 1450159) (lf 1450159)) (node (lf 14295916691) (lf 9371900862525073948744) (lf 14295916691) (lf 14295916691)) (node (lf 132507192107185) (lf 129755660517446) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10671546515) (lf 864776899690758172) (lf 10671546515) (lf 10671546515)) (node (lf 16711622809) (lf 8265006119719660945432) (lf 16711622809) (lf 16711622809)) (node (lf 6241869907) (lf 90169080578056) (lf 6241869907) (lf 6241869907)) (lf 68727732019293)) (node (node (lf 52228882915343) (lf 1080971124227833896) (lf 52228882915343) (lf 52228882915343)) (node (lf 9371810785588751483038) (lf 9371972895929856196636) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 9371954918371161129118) (lf 122055320911886) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3227913))) (node (node (node (lf 4630683653) (lf 3162439) (lf 4630683653) (lf 4630683653)) (node (lf 828759099802173576) (lf 1080971125838446656) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 14027432077) (lf 9371846808334429126708) (lf 14027432077) (lf 14027432077)) (node (lf 1639378441399517284) (lf 130855037943876) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 14027202701) (lf 3506553) (lf 14027202701) (lf 14027202701)) (node (lf 16174817457) (lf 1135030264486920288) (lf 16174817457) (lf 16174817457)) (node (lf 16443482325) (lf 9298239993616737894484) (lf 16443482325) (lf 16443482325)) (lf 2056419)) (node (node (lf 12416393365) (lf 1116978478823964700) (lf 12416393365) (lf 12416393365)) (node (lf 33539064504349) (lf 6862900449926877265948) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332555817045) (lf 84671790792716) (lf 53332555817045) (lf 53332555817045)) (lf 1139548161054703804)) (node (node (lf 8191210140077751713934) (lf 1026916381881040942) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1630403) (lf 9150593953745941037086) (lf 1630403) (lf 1630403)) (node (lf 6778806307) (lf 1212436) (lf 6778806307) (lf 6778806307)) (lf 3277077))) (node (node (node (lf 9597689991) (lf 3359063) (lf 9597689991) (lf 9597689991)) (node (lf 103365905514636) (lf 1035937878545055816) (lf 103365905514636) (lf 103365905514636)) (node (lf 7449731087) (lf 8855446063959214129210) (lf 7449731087) (lf 7449731087)) (node (lf 110621361578709332567834702) (lf 130856782774366) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 14161240211) (lf 878304192119652376) (lf 14161240211) (lf 14161240211)) (node (lf 1098979476296204436) (lf 1117019164512288870) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 14967038151) (lf 9298276037806919712880) (lf 14967038151) (lf 14967038151)) (lf 16712114405)) (node (node (lf 8043618171440365453450) (lf 963857191004717086) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16980091067) (lf 9371702679952213475356) (lf 16980091067) (lf 16980091067)) (node (lf 139103322218653) (lf 103363488743436) (lf 139103322218653) (lf 139103322218653)) (lf 8523849841)) (node (node (lf 10773348927599102173188) (lf 954862086377865268) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 98530627489893313900199942) (lf 8855301938875533361192) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13134604257418382426148) (lf 103364428267546) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3309861)))) (node (node (node (node (lf 286739) (lf 3473717) (lf 286739) (lf 286739)) (node (lf 6912598055) (lf 900827140340645946) (lf 6912598055) (lf 6912598055)) (node (lf 14027399365) (lf 9371972902526925963304) (lf 14027399365) (lf 14027399365)) (node (lf 131407143526567) (lf 107763145932836) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1155211) (lf 3457381) (lf 1155211) (lf 1155211)) (node (lf 1071953480082833550) (lf 1117009265149542484) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 16174948557) (lf 9150593972437638709312) (lf 16174948557) (lf 16174948557)) (node (lf 1974385) (lf 122058407919676) (lf 1974385) (lf 1974385))) (node (node (lf 7822122132367603810436) (lf 1143997877564981272) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3825541145) (lf 6862945483724127797272) (lf 3825541145) (lf 3825541145)) (node (lf 16711950537) (lf 96766150443016) (lf 16711950537) (lf 16711950537)) (lf 8523833403)) (node (node (lf 121506572230797) (lf 878307491728326696) (lf 121506572230797) (lf 121506572230797)) (node (lf 4228243487) (lf 8855301932278463594524) (lf 4228243487) (lf 4228243487)) (node (lf 140202833862871) (lf 114358739402766) (lf 140202833862871) (lf 140202833862871)) (lf 3195139))) (node (node (node (lf 1335443) (lf 3309885) (lf 1335443) (lf 1335443)) (node (lf 10920724719606218145828) (lf 900827140743299136) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1794255) (lf 9298167915131978907694) (lf 1794255) (lf 1794255)) (node (lf 16040960235) (lf 108864268189756) (lf 16040960235) (lf 16040960235))) (node (node (lf 10671480967) (lf 3482023) (lf 10671480967) (lf 10671480967)) (node (lf 12953460911) (lf 1135024766928781398) (lf 12953460911) (lf 12953460911)) (node (lf 8043744303020015894674) (lf 9298167929425630068808) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 132507124990128) (lf 130855843250256) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 14429642887) (lf 954848892238331932) (lf 14429642887) (lf 14429642887)) (node (lf 8254873627) (lf 9371846792941266337816) (lf 8254873627) (lf 8254873627)) (node (lf 104576584825608357357961242) (lf 103363220307976) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 8389369917)) (node (node (lf 10551960982613777367054) (lf 1135014319756378152) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 106115557171377) (lf 9298275991627431346204) (lf 106115557171377) (lf 106115557171377)) (node (lf 53332690051153) (lf 84672327663636) (lf 53332690051153) (lf 53332690051153)) (lf 3244301))) (node (node (node (lf 11074084997) (lf 3195211) (lf 11074084997) (lf 11074084997)) (node (lf 163834346553390) (lf 1135014321366990912) (lf 163834346553390) (lf 163834346553390)) (node (lf 15906611405) (lf 9371954894725486215220) (lf 15906611405) (lf 15906611405)) (node (lf 15906726117) (lf 129755660517446) (lf 15906726117) (lf 15906726117))) (node (node (lf 936845489046913160) (lf 3416479) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 11363716799950966136868) (lf 1035953271707844708) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 16443416725) (lf 9372026971011221946454) (lf 16443416725) (lf 16443416725)) (lf 2007157)) (node (node (lf 32437673631771) (lf 1144000076588236828) (lf 32437673631771) (lf 32437673631771)) (node (lf 68723839311925) (lf 9371657643955939688476) (lf 68723839311925) (lf 68723839311925)) (node (lf 68725987057749) (lf 107761535320076) (lf 68725987057749) (lf 68725987057749)) (lf 2089087)) (node (node (lf 811043) (lf 1080971124630487086) (lf 811043) (lf 811043)) (node (lf 55531042054213) (lf 9372026940224896368670) (lf 55531042054213) (lf 55531042054213)) (node (lf 15772459235) (lf 90169885884436) (lf 15772459235) (lf 15772459235)) (lf 3473689))) (node (node (node (lf 13355835527) (lf 3539287) (lf 13355835527) (lf 13355835527)) (node (lf 1433647) (lf 1117002671837872200) (lf 1433647) (lf 1433647)) (node (lf 14027448463) (lf 9298239979323086733370) (lf 14027448463) (lf 14027448463)) (node (lf 132507192090855) (lf 8117414159328276348964) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 46730922074131) (lf 900827138058944536) (lf 46730922074131) (lf 46730922074131)) (node (lf 1396149973103722518) (lf 1144040762276560998) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 15101255893) (lf 76974940848136) (lf 15101255893) (lf 15101255893)) (lf 16980549845)) (node (node (lf 33537051025429) (lf 1026907585788018718) (lf 33537051025429) (lf 33537051025429)) (node (lf 12953559197) (lf 8855220867485170778140) (lf 12953559197) (lf 12953559197)) (node (lf 9298167940976811344028) (lf 114358605185036) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 8523817057)) (node (node (lf 12148056227) (lf 1008913530995081268) (lf 12148056227) (lf 12148056227)) (node (lf 8486466157489772093634) (lf 8265042157312772997160) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 134706081079493) (lf 120956614574106) (lf 134706081079493) (lf 134706081079493)) (lf 3424553)))) (node (node (node (node (lf 1106053) (lf 3408183) (lf 1106053) (lf 1106053)) (node (lf 15503532199) (lf 1008913531397734458) (lf 15503532199) (lf 15503532199)) (node (lf 936859236700815496) (lf 9372026945722454507560) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 130857387704486) (lf 1343524) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 147336437276676) (lf 3539303) (lf 147336437276676) (lf 147336437276676)) (node (lf 35737416622121) (lf 1144030862913814612) (lf 35737416622121) (lf 35737416622121)) (node (lf 16175079633) (lf 9298185939426093072448) (lf 16175079633) (lf 16175079633)) (node (lf 7584211025) (lf 8781641078763290329156) (lf 7584211025) (lf 7584211025))) (node (node (lf 7822230220957885309060) (lf 756690503801831452) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12416622761) (lf 9371729699350954491928) (lf 12416622761) (lf 12416622761)) (node (lf 1117015867253227720) (lf 114358336749576) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 16980598971)) (node (node (lf 121508719730829) (lf 954870334661230632) (lf 121508719730829) (lf 121508719730829)) (node (lf 12953575583) (lf 9371846795140289593372) (lf 12953575583) (lf 12953575583)) (node (lf 140202699612375) (lf 129751902421006) (lf 140202699612375) (lf 140202699612375)) (lf 3416479))) (node (node (node (lf 872488965) (lf 3440961) (lf 872488965) (lf 872488965)) (node (lf 97318121824421) (lf 963877535526600768) (lf 97318121824421) (lf 97318121824421)) (node (lf 1925315) (lf 7822257255745224917044) (lf 1925315) (lf 1925315)) (node (lf 16846282987) (lf 129754989428796) (lf 16846282987) (lf 16846282987))) (node (node (lf 9597722761) (lf 3506547) (lf 9597722761) (lf 9597722761)) (node (lf 1450153) (lf 1026943873429831776) (lf 1450153) (lf 1450153)) (node (lf 51132995510293) (lf 9298239987019668127816) (lf 51132995510293) (lf 51132995510293)) (node (lf 132506990543024) (lf 130856648556636) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 1261038683667218452) (lf 1008892087766876188) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 104466222637210) (lf 9371954879332323426328) (lf 104466222637210) (lf 104466222637210)) (node (lf 14832853147) (lf 114358336749576) (lf 14832853147) (lf 14832853147)) (lf 139105067180253)) (node (node (lf 122608365592731) (lf 864786795295408174) (lf 122608365592731) (lf 122608365592731)) (node (lf 106115624304816) (lf 6862999530218191224862) (lf 106115624304816) (lf 106115624304816)) (node (lf 15101321437) (lf 90169885884436) (lf 15101321437) (lf 15101321437)) (lf 3162383))) (node (node (node (lf 11074183301) (lf 3244369) (lf 11074183301) (lf 11074183301)) (node (lf 15906250917) (lf 954873085252239432) (lf 15906250917) (lf 15906250917)) (node (lf 6376005711) (lf 9372062981116543303732) (lf 6376005711) (lf 6376005711)) (node (lf 16980517101) (lf 129756331606096) (lf 16980517101) (lf 16980517101))) (node (node (lf 1204243) (lf 878287699444989976) (lf 1204243) (lf 1204243)) (node (lf 101716973625493) (lf 1117018065000661092) (lf 101716973625493) (lf 101716973625493)) (node (lf 1761367) (lf 9150666047623862812768) (lf 1761367) (lf 1761367)) (lf 8121131061)) (node (node (lf 10404369013426501156891) (lf 810734803673841694) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 11658900734477227950108) (lf 7084306414808068325404) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 12839492374438441861204) (lf 122055186694156) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 140204578824383)) (node (node (lf 124255955353763) (lf 1135014320159031342) (lf 124255955353763) (lf 124255955353763)) (node (lf 125908377247941) (lf 8264925063722461151272) (lf 125908377247941) (lf 125908377247941)) (node (lf 8634112179769926238370) (lf 103364025614356) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3195163))) (node (node (node (lf 40134925950981) (lf 3277149) (lf 40134925950981) (lf 40134925950981)) (node (lf 61026184060943) (lf 1144024264971190339) (lf 61026184060943) (lf 61026184060943)) (node (lf 16040845519) (lf 8265042170506912530496) (lf 16040845519) (lf 16040845519)) (node (lf 140203907735759) (lf 103365904662576) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 46732801187861) (lf 1008889888743620632) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564839) (lf 1135039060579942512) (lf 1564839) (lf 1564839)) (node (lf 15101255881) (lf 78074452492296) (lf 15101255881) (lf 15101255881)) (lf 16443416757)) (node (node (lf 51131384569883) (lf 1080971123556745246) (lf 51131384569883) (lf 51131384569883)) (node (lf 16980091061) (lf 9150395794262824747036) (lf 16980091061) (lf 16980091061)) (node (lf 1826911) (lf 129751768203276) (lf 1826911) (lf 1826911)) (lf 8523620417)) (node (node (lf 11342749829) (lf 1035935128759353396) (lf 11342749829) (lf 11342749829)) (node (lf 8486466157489704943750) (lf 9371846801737359360040) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1099008066820260036) (lf 6936714446720102334490) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3195179)))) (node (node (node (node (lf 1597573) (lf 3522871) (lf 1597573) (lf 1597573)) (node (lf 8486285992611741450374) (lf 1080971125435793466) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 876635) (lf 9150422825756193669166) (lf 876635) (lf 876635)) (node (lf 1925227) (lf 108863462883376) (lf 1925227) (lf 1925227))) (node (node (lf 1155205) (lf 3260781) (lf 1155205) (lf 1155205)) (node (lf 1369155862660497448) (lf 1026938372113596502) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 6107619411) (lf 9372026958916594040896) (lf 6107619411) (lf 6107619411)) (node (lf 7584194609) (lf 114362497499206) (lf 7584194609) (lf 7584194609))) (node (node (lf 5838725143) (lf 810733704162213916) (lf 5838725143) (lf 5838725143)) (node (lf 12953526425) (lf 8264979098121896673304) (lf 12953526425) (lf 12953526425)) (node (lf 1117015867253129368) (lf 129751499767816) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 16846250171)) (node (node (lf 990895282651873420) (lf 1026913083346157608) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 17114325179) (lf 9150593952646429409308) (lf 17114325179) (lf 17114325179)) (node (lf 140202699514015) (lf 107761669537806) (lf 140202699514015) (lf 140202699514015)) (lf 3547567))) (node (node (node (lf 1409392645) (lf 3227973) (lf 1409392645) (lf 1409392645)) (node (lf 6789194545579406164104) (lf 1026927930309902400) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8634058124478226382986) (lf 9297996781644673400884) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 68727060930661) (lf 120959433146436) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 14026924169) (lf 3408249) (lf 14026924169) (lf 14026924169)) (node (lf 1974449) (lf 1080987068958376032) (lf 1974449) (lf 1974449)) (node (lf 14295916741) (lf 9372081006510169096264) (lf 14295916741) (lf 14295916741)) (lf 1666398940121808978)) (node (node (lf 10268893333) (lf 1035913685531148316) (lf 10268893333) (lf 10268893333)) (node (lf 1548349) (lf 9298275989428408090648) (lf 1548349) (lf 1548349)) (node (lf 14698569883) (lf 78074720927756) (lf 14698569883) (lf 14698569883)) (lf 139104664527037)) (node (node (lf 999886538786652302) (lf 954870335063883822) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 581699) (lf 9298023791147809767454) (lf 581699) (lf 581699)) (node (lf 123709958095056) (lf 108861583835156) (lf 123709958095056) (lf 123709958095056)) (lf 3293455))) (node (node (node (lf 1006706695) (lf 3375445) (lf 1006706695) (lf 1006706695)) (node (lf 12684927117) (lf 1008916280780783688) (lf 12684927117) (lf 12684927117)) (node (lf 7449731143) (lf 8855301948771138011194) (lf 7449731143) (lf 7449731143)) (node (lf 1957999) (lf 129757136912476) (lf 1957999) (lf 1957999))) (node (node (lf 10134659219) (lf 783709907374686232) (lf 10134659219) (lf 10134659219)) (node (lf 134702322458773) (lf 1144039662764933220) (lf 134702322458773) (lf 134702322458773)) (node (lf 1540278906820018198) (lf 9372063005305799114848) (lf 1540278906820018198) (lf 1540278906820018198)) (lf 7852564565)) (node (node (lf 120407194837147) (lf 878307491057238046) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115557187741) (lf 8486258964412544385052) (lf 106115557187741) (lf 106115557187741)) (node (lf 12839492374438441811996) (lf 6936714439023520940044) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 140204511576254)) (node (node (lf 10773132748219717271556) (lf 864790093830291508) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 8412670170696942895236) (lf 7084387486198430908456) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 55531981545509) (lf 120956211920916) (lf 55531981545509) (lf 55531981545509)) (lf 3359007))) (node (node (node (lf 9740205152082650513412) (lf 3211615) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 61026049777679) (lf 1008922874092453972) (lf 61026049777679) (lf 61026049777679)) (node (lf 62128917192777) (lf 9150485886046581620800) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203773452463) (lf 120958090969136) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 86321931657363) (lf 1035911486507892760) (lf 86321931657363) (lf 86321931657363)) (node (lf 1515577) (lf 1135043458626453624) (lf 1515577) (lf 1515577)) (node (lf 14430052505) (lf 6493920521460625080328) (lf 14430052505) (lf 14430052505)) (lf 16712114361)) (node (node (lf 51131384569869) (lf 1135014319085289502) (lf 51131384569869) (lf 51131384569869)) (node (lf 1564735) (lf 8264979100320919928860) (lf 1564735) (lf 1564735)) (node (lf 69825498701855) (lf 84671925010446) (lf 69825498701855) (lf 69825498701855)) (lf 8389533793)) (node (node (lf 12148056197) (lf 1116999922052169780) (lf 12148056197) (lf 12148056197)) (node (lf 44535120453641) (lf 8412724196293774934056) (lf 44535120453641) (lf 44535120453641)) (node (lf 9003074083391570215076) (lf 103364428267546) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3440943))))))
set_option maxRecDepth 524288 in
private def p32307 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2644679832706420bfc17880930c0223c453d8a3109fa13e452a8a7f00f21e2c3c1877715162a4c54b813b0e221f3419e875d0f32284433c883707020d044de8ef7852e0eb2679c31b064e0c8417f82f1012623844ef89eb09fa13e44f189ed00f21e2c3c1877713f22804502813b0e221f2419e875d0f42276c33c8815070226d4551c20b05dd180619082f305e226440488aa319e628d47c186010416270414986750cfe2a943ba8ab099e726447a58f7501ea00a400c831b064e044c190802109fa023477b801900420c9c27e808d09f226445518f4b1eea03d437180290636044c17f82f505e60bc42198093012200b47c286c70c32185c79481c719e61e2c3c18f7b0e2219cc57a4cf394ba33cc4b54f7b8f061ddc514871716092a8e7a5802900320c6c193811305ea0bc404980911ef6071c5514f8585e2024c19e84f913223d2c7ba80f50dc60bfc17980911f0a28a45648a150eea180455e820b138619d41494a298eee28a409b83410fa20b443ce88109f0b0bc4049833d0032008419384fd011a13e418d86ff132200ac3ae875f0ce619fc27186cd0b9a0814148878b143a273410586009eeb0c9c19082f111d223fc47a84f911ee3d243c587771206243c38886730eb93d2e014801906360c9c089832105e2024c1068f4b0c023dd47c1c2f10126284c19e871d0e2e2ac43b58aac9547008400c88ff154625cc07a84fd011a2994679c07919e53dee014801906360c9c08980211ef623fc55180f509fa02344d48a649ef700a400c831b064e044c19082f1012608347a586011ef63dd627c8f7511ca3d2438b833c9eeb03d47ba4f7b85ea0bc421d843301260244509833d0e3a06f42d54f75864e0bc40498021003213f427c808d135229745068777067a1c7453a4f4b864e0c840108019146a23a427e80f5011a3bde51689a980f23412300c6e3064e1bfc19082ff085600b400c838106820bbc40a87a110160b4416780f503b2077447a88fb09fa13e41ed8f490cb618024c8c09313523dd44d28f7b13363bdc4c68f4b0eee1b944d887010e220bc417f832706361d7c3ae833d11b6261c2bb86790ce6262c4c289a30702083c4c8899909e616744ca895301ea046c7c0c1371eff0bbc77687c893230474177881d0f3a21b476984e1132a0f9428489909def3dec4cd8f75134a024c015802106421c0436086cf0dce1b94374899f135a26543b489b107321d7c3ae833d0aee19e4339898b1346087c38585c305fa0464274899909363bdc7694f7b9eea269401080190a26143c0468f7a9efb086c33a861a9ef702440478f79892e03327bac02100323dd44cd85130a1e02347bb8f79131a0c8438086c10dca3cac4d6876713613de63c08775135a26c437287110e020bc43af4f778122023c2dd80cc9eeb1e2c3bf898d135a3dce1908f718dca1c027b7c3990e220486090875e9edb0dcc0cf4f6b861e08cc09d87f1115e1f3a44bc1f70f3e225a7b4c7110d993d9e048808f01993d9654d8ab907ca2972090c43b0866024c048802d0056008400c85a3024206f2681c833075933e647487811ec2242a679c093012233cc68181a719f10a462158019005a0f7447b8a7f156a27b452e83cf03ba0a427b1c1bd0b453d86388874504b61d227afca490f162b027aec71107461d7a7adcd411eb305d46e14ddd87ca37727abc3e50c153d563ce87d09ea72bf479a8a209ea316740e34f4f958210ec2198a4910021e0c57e87110eb61d741d285a29e9b1c743664f4b935a26343c1899a9e9323dc485878311d13d1e01080191e8b05140464f438122023c0684f418e221d7a79fc89111a61faa79ec6250c893cee46988669a471c443ae429180f2348a147c28f05ee0a4279cc1d1043d1f1e45487c69e6f14dc0b1474d8e9a1b043a54f358e2e0cea799ceed106517ee10c85d30c2d0eee2fd86c30c010ede1dd82f1076d3cc66498cdb0f0e337a797cc9b19ce1dac6744f2d8de617da795c3990ebd3ca627383f0913b227441fc8bb107d3c9e17b83b29d97015476547ff85020bbc3ff8f25918620621f9c3c707e520065808ac10eee2922124c8af1001090e12182f30491048609181210b4610ec01a4f2384363c862e686169e3f026414f8f1d8f5a23344024f1b91961fd23c9c0990f5e1e4c41f83d29e330c541da4f178ab63c563d88f13915221da788c3bd0bc60f4a787c3bd0bc601241e947fb8dda1b323cac7950ff53c36317843e9e1701241de83d303ca210c3f3c8830fcd3c2629c86cc8fef23343fb4f0784ee02a2782cee10fc53c0e0548edd9dba1fda780c5f90d4a185a77fc53d087d3b5e0208ed701313bf6024822707fa018403f4efb8c5609d41264ef9863e0ee277bc6bf10d23bd646788b2908f232c4234ef38d2a190a778c6250c853bbe177880b1ddb234c40a4edb8066007476d4eeb8fea232c3d54ee980ca02a2773c3a50e223b42772c0a908360932771c7ab1dc3232c3db47d591961f5276fc7d71dbb23343dc4edb88820f7276cc8a111061eca76bc1e31dab1ebc3f2c8bb0fc93b4e24d84dc9da316543af4ecf842e0bf2766c47b016907f60f681fd00693b2e22683dc9d9319fc763c21b0c393b1610b8616824b13b409285209d87170c2f34ec18142068a75fc3810706307a0fbc5c30c0d07a60f481f700692c6e180830b1635) (ReplayFast.packedGroup 6 0xb2400c820511fe0cbc215802d07c21b040908ad90efe1da45688add14bb0e64514c2bd07710486215843b0ad6135c0ee88b114521454538876914ea0e640904a2983ba0c0c16480290032044c679811d01ea0b4c6e6880b0b621e8467c48ff885600b400c83e1059200a453f8ab503ba22c452e8515022620d447b432f805a10ac00c83e1059200a41978a7f156a07744588a5d0a2a044c7a4883581ea373a197c32f005a10ac00c83e106061e0c73a8ad903ba20d47a4851514e222c61e78e72906b047407a82d31067290409b45c1919e1f2a197c42b087615ac016801907c20b240148a31147228f452681dd0a9e39c41e78a2d0a2a044c7a480f51b99071e4c882c90522135c21d843301260244014801905e20bd419086ff064e20cc28785090226071c5188a3911d203d41978a5115c228c451c843b085615ac526854f1bbd0cbe26b843b08661d3c2bd85a11bc1071e26b802d005210ec25780190592044c17a82f115da047441a8a7f09361b8c07a832f0d8e071c50a87171e9a2b143b58ac8838f1b8c181809301220d041688d7d1b6a202c3d088671da615dc0d381c712d50cbe1818093067a1b3450a85c106820b446da880b065e1e8445886be906b047417a82f305e20c0c26b80930f161ddc41a8a7b067a28a45458a970ce623fa514c11d0dc603d409b8a290f921d7c3d0857719f3219c7694a7b823a1b1c53d8619093603d41f1813709be26ee79d87c8906b1ddc0168029087612bc18188350d8e29ec37180f513763d347bd4a7b9cea1c4454b49bb8f060c0c37180f5026e28a43e487110f422ba45128815041a29ea41ac4330eee10ec1818093067a20d42d1875f13752bb621d8433012602447a488f70eee243c570c71115473d8c3af4a7b87020bba520ca590f9526ee54b86e301ea28a247fc2f305e21d74363861690670c9c19082f305e20b2414884d7132210cc016802b0042006404683f11066141447f811d137601e45068a7b148234041028aa3147929ee03c8433004200b41f882f505e60bc421d809301222b8453d85a1038e33e46808ab90eee2bb2680c5cd0c3133e6164802b00320814049809119ee343469d8d27034e07744b74ae1886610ac016801909322b843c58ab91a6634dc30c83fb0b9a0f746984ae1859200ac00c8ae10c3217341028ad1154707746934a7b85e60bc4181809314ca2ae43c1813b15d21f2438887a1067a1d7440a8a1b0cf20e0455189ca94cb19cc30d4a0d87ca34ca4ddc303012628b452e87830f161ddc5388a6914ea1c4419e875d141a19cc33c8381068229944dd820d052e0bbc79983ac91ff135c2198021005a0fc44748f4911ee23b43c587771206243c388875d0ce619e447f88df07ca0a5c15f8e7a90670a4426b802100320c9c04686ff064226441648091011e00a40898519106623a406680cb092e16f4481877519f2243a52cc8cf101929562de80cc93830bd41788835812602440de4833805a135c219802107e20bcc1788303023a20cc52a8a3100f220d409d87c90f422054177838707020e1454b8a1112c616544dec71d0ebd20d6106820b150e26f430d8f7d0cfe2a2c3ba8a9690670bd41788093012203d44d48f77038e2584300cde11afa069c6da42eb8f4220541774291932200a4010801905221c04193831b05d6141427c850f022629ec4f588f514b202347ba42eb85221c0430082eb06360c9c19082ff05e22644419850909fa29ec4f58a3511ea2a6c37180f51f061e0c3c5877706822ab45528ab105a21c44406875d0f2e19e441a8ef690670a44380860105da0bac18d832706420bfc178899100420064046883309e627ac51a88f5153629647c187830f161ddc03c8341155a2a9455887110eba19e44e08297075a08cc41b88c30fdd20ce380831b064e00a400c8113106627b453f88f71eea2972419c701064e146418d832105ea0bc404980911a0220cc4ef88e10eee046c5028f5112ad20ce00c80290e020c6c1938113064220cc51888e9145a3dd607a89a890670064014870106360c9c08982ed05d60bd4178809301221ddc419811b1f0a258c7a88a9690671ddc3c5832705fe0bc40498f751206243c388833d0eba1d7c472865f0cf2138c46f86cd06820a5c2e083ad0c0e20cc7c3c8d311213e1608d80f51f0a26a453a4f858e221d7c2ce89a912c134060148019022610ec215809301223d242b5811b0f9a39d407a8d01149a25f43bb81c70b3a2c12680c7830a9e34045164e7595261e0c51847cd94021e0c4ef4291932210ec215802100321b9437486eb0522279c4f58a0109fa13e4280808d13c627b42b588e100f2153c69c429180561bac00c86e7040a1ba43728991087610ac01480210f9a13f427c8501011a15ac08982911cea3d2e4788a8314aa077403c8d269ceb39d40ee88fb15b2298407a854f1a0301e46804e759cea33ce679890a9ceb03d46e68cfd0a9e01e453847cd80561bac00c86e7040a1ba43728991087610ac53d8a9f155a07743e68a9b0ad633ce2a78e748f9b1b9c54f81dd0dd229ec01586eb0032081401480210a26143c08988f5011a296407a807919f918064c882f105fe0c841938cf30c021424279850514b228d447a8f83153601e41c083410f161e0c3bb8aa5155a2ac409d87110f9a1d743cc8679106e3bde77b89c08c03)) (q (ReplayFast.packedGroup 6 0xb41ed89fd151e00a46d981131e8e04fc7218d1d14da10cc2158091011e032c06683fd1e962b0424c8783058e29227a5c43301260244016802109f63ddc1f881bf1d4a368470181a712f13d26090822d151e00644fe8093011e00a46d981151be30dec0cf4db38126023c0cd894701ee225a693c6ed0ca617dc576c6c70e8922c64fe802b00322b5410281dd11612a8e28586ef14da1d141f286a71cf50cbe554811d158210cc016802114923d7c4008f4f0f062bc4339867915fa2b941fb89d10e221bbc1068297065e3daa148c3a5154508b611681211a4e251c049808f15d908b60908d27128e0a44536822d151e2644048808f01d60414483830f1b6615140ca8df109ee16f42b38aa915fa126c08e86db09722184799c7970f9604e477bc075019937c621d842b012615ac3788f35144237c47af880115e239d63888e738cae1d1a6f8cac1087610cc0498315076a0e641cb8b010b4e25e42bf8e33065a37c26d9c1211a4e36cc4a34e058de21d226d9c093011e0dd40cf4d2782420a44536822d151e10ec2158029003205ac693810f0a222b042b685511cb9349e0b58121052229b41168a8f087610ac0478d270ada15cc288890701e636cc7028d449ce30b1c0684e0582e60ddc6dd4db3812636ba693c121052229b41168a8f19e62b823ccc093011e1e62679c093011e15445608511120e03cc44bcf5b1b5d1e667ad8db2852304841168a8f087610ac1fc8cf31e8e0a445608799128e15b42a88ae08fdf0e641dc4799887610ac049808f033606641bc856a852304844c8822d0522241c67983f91e8e01d418c8a8f0126023c44b8f430f322bf43f7894715db0dd40cc47ef887610ac0b58aec8f330a5437882e705ca076419f836d06c629245108309070208d43f78799106e0eb244bc093011e16f40cd894715c2155444b8afc99e704844c8822d0522241c5478091011e33cc08280cd128e349c7028afd0aaa3972702c6f1045a04844c88291120e33cc082808f0122033469380cb06320ddc1718dcf84ae1d32693c43b085633e62de856c99e70c645438cf3112f1bc444b4cf3928e10ac547843b15fa2bb62b9855515c3024c0478ddf1c0a05b46b84a87887610ac0498091011e066c0cc80cd06f216f42b548ed8b9a17da148c01907f2024c010813300f2023429082911a1a34e4506894706ea34bc397832d1ea50a46048808f14a908b609089910042006437b82910a0e140c4838a6d011a01e4116831511da0b94264810b141a251a532c393066d2836049808f1a1a33c40ba8d3891db01e4049808f06d6251c6868cf102da05d468284c91a7108b60908991052213bc554850314da10cc010802d07e20064283808d120e01e45068ae5023a1bdc52488ed16021dd43b5838715e22bf47be856313a2082c14b822d06ee1d22116c30f0d8e186417982ef102a1e843e487eb027208b407581d905cd23b6090899109de2aa42818a6d0866008401683f10032141c046890700f22834572811d11da2994339875d0d8e1852532c9910242141c483850314da13bc2198021005a0fc4554811d0032023403c8a0d15ca29244768af10f022bf43888f770ebd23b603c82f7074629944e88af10532082c7b54291824226445608a8715e20a4455484f109ea29b4483807911da2924400878315fa1c4457083a3074a27444bc820b052e046c7b54ae180f22a8c3ae89790ce619e408d8ae513a2083414b8f6a91db04845438af1158229ec57e876911da2c02551c093012204b47a84a7b862a1bdc53d429182422a1c1488af0950f2b0437b877f0ee63d7c57e8b01062a0db438882e509921d22148c12115821bdc4c88291062a23b4580876915fa29ee1b682e5099223fe32b874c91db0e6418a87cd86d20ed2148c4d715821bdc52488011e9e1e0c57e871105221f344838109112f0ddc17247cd8cf227441c1867315ca083438884d7086600b401083f7061204cc08e851f065e3dfc09d432f8122023c03a8495019e105c35384c50e890a4626b843b0866024c04882f105ea2a8a090c991086600b401080190522135c09081c7065e142428686e90a0a0fc44f188e1011a1c044f6807905e60c8450689df13ea1e2c3bb861b13f219cc502432f838e048414884d7132210ec219809301220cbc4f688970dce1c0417882f50642277c3e6877715c2281244bc1c713da279c26b802d005210ec257843d005627c444b851511c20474476870105e20c844ef87cd0f161ddc4fc8a050e221b343ae86730bad23b636086e50f9a28043bf876913f228141cc875d0ebe197c339857713ea3b4c10681f710d721ac44ac8af1129225e0e389f1005a10ac00c83e113da279c21d851913c60c9c1e787010dca28042b5854f1d290cbe0e389e709ae10cc215802d00420064289850f011a0fc41ed88e113c601e450689f5106a0cbc4f848358dce34041798700865f0f3c69841c78dd60c6c3804121932210ac016802b0052008400c82c9038e1c0437386e907c2081409085130a1e044c0468f4b065e23ec7ba8a60865f0774458883511d9048601582c90032071c38086e7040a1ba437286cf0d822644181829101260cbc47f812115262a0c3bf876903ba2a2c54b8399067a1d74508865f0ce60d2454382cf041a225c409412193220a440e387010d9e1b9c37286e90056) (ReplayFast.packedGroup 6 0x3c641484907823a046c4b342918e9625ac1058907023a046c6af8779154a0a444ba42a581220a9414582f3076525ae4e6877913a91d2e04782bd0e9609aa483c31114ca024c0478dcd07120bbc40a87a1101622f40cf890715ea27e44a186d1069203c4168490786221de450088f78dae1bf23a5c08f0056006415e8655040a099a0d0c121011e00ac00c8a6d0342266c47b8311155225ac3a5832f1f2a0e647cc82bd1386082c483826b04ce0ecc32a83150409241e56286d1065e0cfc1b4836f06ba241c49b8a1501e20e2477782d08e972aa447b899b005600a400c87111cea28e43c38abd0cae1d2c3a2837706f61bb44f68937021a081455a80f103ba350a73ac3710e9a1d2437882bb1ea52aa67ce8ac90eda3e247cf8abc834329b409087850ef61dbc5548a2503423e447cd83711ce928964d68f9f13490686554839902421dec049831103423e5448582bd1f3227541058d5f1f4204ec3e487a1102a0bbc1c48a2506ba0cda7d0c091011e01d403c8a71092a033a6afc11d02362ab4148897c83432aa4090878514da024c047802b00321c447d0837114ca1d3473987490342287432d86f11286081456889f9068e07746af4fa58dde3e8e1b887489f432aa45368f9f86e223fa554c1210f121dbc3c28a6d005200641978a45131a294432b83110e221d2c1bd8377021a2aa254dca510f122b22460c8c3118125ae08e811b15360a444b54f9d9f362b243b28ac49f371dec3b78b049f3302441588f7a9f2f00ac01086730cf2087a7cacf95157a1dec57a4f958ef21e145624dcd944a1de450e4db18dfa1ae43034d438126023c6e68db102ea350a737c915130e37de07887989abf024c0478e6f1bee05d46af4e738052006438887490dde1bc40894ae5957a1db45644a6d824210ec215802900322b942b68a6d032a044c215843b0ad61bc47c98f891f1e28e456487870e2239cc55e4f9385760eda7c8c7850ede0af457c4a6d95ca10ac21d856b0ada024c0478a6c9f1f023c0158019045a1bc4376873d040a09b27c6c13b1f173d544634ae5824213242638ae49f131dbc3b88a389f0b125435b4f83860e1b5c7a54f7b8cf20a3a532c09314c93dd638887469ed708cc7b1c6fd1eb71fc445788c49ea7023c015801904ce196c1024e75811e3d4c57c422d9cea08b27a9c65704d52b9621d842b0126023c57281990ae23d6c7b187851cea0edc7b58f6f1ea60af44a14f6f857a240a7b5c2bd13f13d8e049808f033227b447b8f53126d3d6e0498f35011e066404882e505e20bd418a81bd1cea24dc50a8a3912d60d0c7ad4e758f0a1dbc3c48a511cea29127adc14f1bcd3d4e0788093011e35046d781731b752b964c8856915ca266c3c4837113192b9619f831106ee2b944f688f7126e3d4636b8f4f81e23d2e1688f49901a3cce3cb88bf0df92b96188876f0f120dc4554c33f012602444ef8a5111d2249c36b836701e228241688daf101a053c3cb895d0f960e940de8119026d264621d842b0ae20dbc197490793da1dec50048b18dfa0b3c52c88be865f08b4562877d147108b63bd878914990486049808f1322048411689fd06060cbc57288b1120e2b0455484c90ad2066457e878306de2922554c43b0856024c04780290032044c2b58a6d86f60662483c90713fa024c048808f005200642de85b70ace15940df8afd151e044c4bc86dd01ea066408d833f05a23ccc40648b1865e2b9421d842b012602440478aa911620664264814514aa15aa458cae506de04845548afd065e08b44c8842b005a006452487830f022b0457885bd0a0e14445478a6d07b622c432a83bb04a61ada554cae506f62aa26d9c3a503792aa6090832f15ca159c560822d13fa024c04781991e6a051c5108aa9068229241db83b5057a0e64578877316012aa6090809315ca264411689fd065e023c0cc814501d615a454786e30ace151418184330856024416888110f3a218c25c849b155213fc06680cb057e1262572c32f045a36cc5724f47868e375a6d9c0290032132408a41c3872e06f20dfc1bf05f2070a572c121128e2b946e34cf3857e1ada572c093011e37cc0b68d58865f0484049808f065e066c4a38aa38f322746570817b112f05c46a347998126023c44b432f8f32048411689910126023c1978a6d19e637c44c88121045a1e641978a6d19e627f421d8433012600b401480210032251c086850709ea2b0455483f113a23dbc1b885a116023cd42bd8a21068e38ca4e8c4f51552141c5248f5f1e9e200457886790ce61c444e88ae5052e2a8a679c9fd0052006457e86dd19e60434283814715821da43bf878316022bc452e8a4899e703ac18180930122023c0cf8107067e241c1688079101a1e5c3e581390232047408d8aa912f213bc0de8291072e2002197c0eb0f322644090822d13fa0c0c049808f0052006428584f1120e0434554819f023a0cfc197837315fa1b74419c83305a10cbe28589070a0613c41974799932204841168db313fa0c0c5478799011e024c0148019022a067c7a3837b15f91e66049808f0336251c07b8cf30f313d1e4fe8a8f0dc6024c047802900323d1c0cd819f01d6044c19f851109fe0b445608aa91022153c24d879d10c612e26d9c121045a3d246d98afc9e8f2a3c4fe80290032251c08a80f70aaa1e626d9c0190856))) (q (q (ReplayFast.packedGroup 6 0x13bc2d587d1892e16fa3cec0f112ae046c09d46bd82420c4c3e8879d118e1af44b7c6d50df91af61bf82790342048435e8a970eda2a2c4b7898b8ace262a4b7c091011e00a400c810f125e24ec4f38df70b7a39c249dc36d062a235637882e48d7b0a94090837f04f2068401080190ac6140c046898b0d7a1db449d46bd8ac6262c18988d5129e2be435e8a7b1bee281246ac563131613bc46a896e9317024c0478f6c91ab29ec3e8879d118e0c4c46a88f7123d25be3e8879d118e1f243d088670626024c0488aa50dfa047435d84dd0aee160c0df897491ab13bc2b187d10f3a231c3e487a110ce0c4c04980910052006453d810d1bee27ac08e86fd0d7625bc26e8577037d0a961bf827903420484049808f005200644d889950eda158c4d288d514f6067c152498594ea1db4534496f89de29ec483895713d6160c26e493b941a253a46dc7d10f3a231c37e46bd81d6140c27784cd12750dfe13c81a102420dfc35e80eb11be140c27784cd11b61e1c3b8830d15f226c4487893b94ea2ac403c811d02721f443ce88c70dfa1b4c6938adc91b7294447488db1319237e049808f00520064087811306f2067a46dc3130126024428184ef145a28d403c811d02721f243e887a10f3a219c46386fd0d7613742bb8583037e257235ec37f11e2023c049819b0ee22a8c4a7437f8126024401480190b6e159c2b181bf021e0a443b8890f129e2a5c35e8980852300a400c810f012602440df8927146223a435e895c84f30684090802900320a44388827906fe16dc2b38563067a3cac08788d911b6249c51886bd11d1236e0148019021e1e1c481894315161af6079860086ff04840d0829104f2024c047837f0aee16ec2c7859511be1af446d898d0732235473983b5033e0c5473748d591b600a400c837306da0a9235ec12103420a4413c837f0b7616542bb858f11be1af447888d51ce523c6049808f03362a8c49348d591aa23861bb89de91ab00a400c82c906f6043235ec71111aa241c7d286bc91ab1c441cc8093011e0dc473983b5033e1d2418a88d50dde23843cc80f711e11af638883990eba197c15e8311005200644b7837306da043c491893b0dae37dc33f86bd127d25be1cc87110126023c73983b5033e1d2418a86cf0dfa22f43d08867124637dc4978ed3126524ee047809303360db46a1892393ce373448f48df8122023c010801907521e1c18688d912062a947d0811b027603343e4808d0f42140c4338ed315150dfe3888f2b0ebe0dfc1d283a311b2246c46f88e90f0e240a48dc98d0f0e269246fc11b0626237c376865b0e89237e48d8787136e237c51e491b939a2b4446fc20b0da62b1246cc95d0f0e25d23efc2bf04d109e638880930042006419e82790d9e1b4c36a86d70fbe1d243a28653133e25bc47d8a8313e2140c1bc8363011a298449d8a1900f2053c68347df8e2200a400c85b70ace158c3af810f1506279c178820105cd09e6509833d0e22024c014801904f216dc2b385630ebe043c1bf839f07461f7c46f88d911ca235447ac14f1be5237e46f8963122603cc6e348df8236180448d88f511be03cc518491b924603cc50848f58236024c46f8343029e03cc0788de706ee279a46fc3111236082c56246018126024430047df80520064087809311b6262c4a98915132a053c0798dae84f30cf438886fb13460dfc1d18a250eb615dc2c788df11b626144a98313120e29b43ef8815035e09e417748df8e221bec4d18a250eb6163c1d1837f067a0c4437e88bd0f4220544e588d911be23d4105811f05dd272e388875b0b1e0cf448389ca944b0be4388843300421d6433985bf09221a941f987450d8a1bbc276851c93970c443888091011e1d6c2dd86fd118e1e743e88a249347284c19e8711057a1d743af865f0ce619e42bb85bb0b1e3e6c189890713960244047898d131626144d18381041e0bbc40a87a10f92289677b813a94270cf434787110e4a3cac2db8fa91426289250dc29501a1284e795858f1f320e6415e85770eba19cc7cd89070626197c4e5c6bd1396286c105838915891af610686fd117a1e8440a886711220bbc30386bd09ba284c1c589669f57234c45e4fa98d9e1b4c36b87490e8a0db432989f09f37236c46c88df11ca23d4188820b0712047c1778815103a1e843ce88bd10da1bf435d84dc852306847cd82911f4f16f4048808f057603427d0c091011e3bda7cdc1211f363e7e7cf877d0ef229127cfcaf50f0e2932574c091040e08341058ae913aa0a4e33983a305253dae1888f6a9ef722bc3f842a981220aa47bd4f9b834202440478497057e03427a9c9ad0ef2269273aca930ef22a2a6e6c0f30f310cf604980910b2a06fa15ec0930e3a0cf2148c1a102420244047802900420064148836906de043415e890b11c223543bc8f6f0f3203dc47885031abf023406542bd803200a4148836906de043409082bd13b637dc50ac94b0ef2250a4edca010ef227e215ec01900520da41b7810d06ba0e64049808f1f320af450a83b91382350c4ed8957123e053c3cc8ae102f6351a6a1c3130dae37dc48d89231226082c1c4811b158b0bbc40a8a6d8f42299645e86fc942b006401482a5821a39ba148c3990242285414889ad0ef2269415e82a4942b242c3bc89031ede0a963a5831507650a460908399054a) (ReplayFast.packedGroup 6 0xa940908235065e024c047890a854b048411a832f1f3a0e640d0831f13220ed211ac1a10242024c0478507046a0a940cd85bd0ace1e7c4838f9f11b22a1c03a8f4305660a5448a8f6b041626dc3be89d4922b1b4436a8a928f3f023c048879f019923664d6877d1319204e1058f6a8f3f01d47a182950f3e1b5c15f8f531f3e0abc7b5820b12d50af61cf82bc8f3f28044ed877d058e277a152c09301221e7c0df84fb0a22141c0758105028a0a9436a86d713cd0a961528813132a26644c3885f89363ccc049808f101a218416884b9067e15140cf4813854a10cc010802d07e20244047881312ae279c4f189eb023e126c37e88bd117e1e843cb886710c23b4c26f84bb0b060ff41f283cf140a27d44f885cd1d9226d41058f6b102b0a5406548139026205419f8f4a902b024c047819f0a8a159c40a8f4905a520560ec81dd130a023c5568a9f0ef209b432a8aa49027024c04786fd117e1e5c40682d105a60cfc0ec81dd033e2a0c2b3826d0caa39d23cfc093011e16dc0cd81451eed136e3cf8812854b0c441838986846b068427d850702420a9448a892f12660c4436a86fd117a1e8443382350aee3b4c491811f122508d609081a10a0e0a9449786d509f624cc24d8235122a0c44288892b0dfa22fc3cb88610972151445e87a110ce136c2df849714291f3603a814a854b08d40d084fb0a0e0484048808f0052006415287cd102a051408a86f111b23d9c2de885f0196125c48d83111ec2047c4a986d50dfa22f43d088671da6160c528878715f1243e388875a90bf28d43c3849715491f3e08f809301221b5424d84b910be1e8443384df0f9e243c6f483fb1bd923660d081210a0e144427d8815028a3ddc46c4953952e1dc451848d9812602440df895312c625844b3895d11b20c4436a87710dfa260445e87110f421d7c3ad88910746197c339895512e6082c7ab4815812602443cc85450b6e06fc300895312c6259c18886d513091f3611a87cd1f4e1e623e6c2a5005200640d08507022a0c7c378836d05c60edc0a28091011e29546e742a5846a06842838121087610ac01480190ae61e640a28115054a39d4549877d134628c2152c12103421e640a382a5062213ec36a87cd102a1df42aa8985146920567cf86d506222ab452687710dfa267c45e833d15d21e844be8815023e0e1417747cd824206843cc8147054a051427d87cd133e1db43b28af51347024404782c70195267e36a8311160a2ac42aa898589361bf425c88bf127f233c43047cd8342051c1cc87cc854b26b47a9877d0eca263452e89b0846b0684283843b085608d448a82a50ae609e211ac1a109f614442838121062208d4152892f125624cc36a86fd117a1e8443384db8936136c1f2893f1246244c08f8ed30aee160c4a787110eb63cac33989270f0e250a491c093012206fc0918595037a253c1cb8771124d243e08f81a71da51f3e6c783fb1b15136e049809109be136c08f8577037e244a1bfcd511a9e0fec6a942a58a0e0064215802d0a220f6c27d843300420fc40498091011e09e42de85b7037e0a940b68d3f1aa2353c6ab8d53034e0dfa152c093011e0a946a3437f87f62582152c51109f610cc010802d07e2141c00c842b07b609e42de809302f2379c6f48ded1bd61d0c1fd8df51e861a7415f8a68846b06842888507024210ac21d8573003200b41ed82350efa1d9413c894f124e285418f8a5c84f303ac049808f13a108d6215843b0ae62a4c4a580eb01262b8425b81c382e237a20d0c1210122023c0108019034209e40e182a506260dfc487876d0ee21d9457a8a4d135a248c4a589850a0613bc0468a71155a01e408e8cfb01e2280409d83150dee1f3c173879b03b21fc411a8295092e03424c2c923129610ec2158a930ae63732491c0930122023c0cd89070b6e159450081bf152603d4300897c921f0a9418989b1160a1df43688a51121e140c2778a75156201e408e8f8d0df9243e54b890f01ea03cc5028907129d243e0498091011e243c0cd85b7037e247e3008980921f10ec21585730f32253a483c093011e0dac0cc437f824209e40e182a5034200a400c80eb06fe26c4582877d0ef21b445288af9121e241c189850309de29d45588079023a1bf47c58138921f024c04780290032243a1bfc12104f2070c15281a10126023c01480190eda1dc43b28af5149a0dfc487c10d02261594485c36f033d0dfe014801906fe241e087879d86d61af616383b686ff26b401080190a061324085808d14e2252c03c8a0c854b242c3b2890e838709e4090837f0386243c3b683711ede0eda0e1c1c300ea0684048808f14aa04840d0827906fe262c0e1879d0d7a24ec1528df712451e7603a8091011e253c3b68f7912850a961bf86bd1276070c0d0898b0962140c152807913c637dc49546bd83420dfc4c58029003204340e1837f04f2068409080290032262c08784b10a0629ec15280791309070e090831306fe068401480190d7a262c0e180eb021a043c09c836d062a13bc1da8397120d070e0d0837f02420c4c35e898b0126024449d879d0272046408d891f0386244a48fc0930122008400c879919f616dc04681bf09ee241a3cec1a106fe048418986bd131609e404980910f3a0e5c0de811902751e76189843b08661e744a7891f0eda03d44a1892f0ac6)) (q (ReplayFast.packedGroup 6 0x68609081050126023c0d08235148a0a4428286ef0a0e158c2778af112062a941898771023a2be43888749067e0af41bc89f90dae066c0758832857b3b9c4ba82bd143a0cf44a1429183420414090842b01260244016802900322a2c14885450b7a16dc2b381bf128625d430080eb021e144c28884fb15e20f6c53487cf154918060498091037e25d454584330856023c01680210032180407980f7120627e4191851109f6241c1ed83f114d207ec1bf8ad102da248a148c093011e0a440cd8291034204140908235148a03ac5458093011e067c46f83790a2613ec4fc8af1154a0c04371885e852306840828121046a291404980290032250c13c810f0a262bc43b88af9057a3b9c50e88f512e908d611a829105820eda148ca8b1316250c0498091005200641b6811513f203dc13c85b7037e18044ba42359316250c01480190a0e158c3d0850712061bbc4c58943012600a400c8f35143a1e5c08689f901e23d1a0d0c121020a00a400c81a113160a4428286ef0a0e158c3cc88670f2e043411a48b1872a22c23cbc31d0f2d08d64c582350ac609e2433c98b046a00a400c87a186da043413c47998e223e8a148c10503420c74148839905820ee2148c10503420c74090874b05221bc41b687968523262c11a8093012200a400c8115052216dc0df87a10eda1e6448f47a1812602440df8a8f13fa25e407b8600852300a400c898b022a09e411ac9470eda253a0d0c1a102420414215802d005200643a58a490eda29443888ee712ba0a4436186cf0dde1bc43768a3113be0f8451e83070dfa22f43d0886711c21d7c11a82f70c320f8c4788a3509ee13ec51688e902260f3c07a8dd891e3047c24d84de91c315dc2c788d914690a46773895d057a2824388874b14920a4417888f10ebd0a4615e8a090e221d2c524842b012600b400c8291145a23c43af823505ee23841ee891b147a159c2b189271462053c491c3cf1c0123c6049808f0b6e1d2419f833d124e066c1bc80eb1f06277a19ec09311e90a462818511052216dc46f88f08523140c28887110ebe0bdc48d85670521068609081050f0e0cf40d0491b8e221d2448d8744867b1d2c19e491b84c23d8412048e1886600b401085cd1a021b3427283f0867b0af4510833d12f2024c47088f5128d2386049808f0ace37c211ac711087a10cc11a47f181e220ca0d0c7750f0e04143a58b008243041409087f10e960682458c21305560a2a448c241101b0bdc1dc41ad8716053c0d6479b8dae1e6a0d6c313023606b2152c4e70b450a4e191808702950486082874b0fe20a4c3888121087a023c016802b0cae0ddc1bd82b904d21abc15281f90ce61bbc2eb8745100312f436647f186e204823efc39707711e7e18e87ee8f370c1c4584121820a048418b86f10f2f07d41714121820a04843a5c3251ee108d63af890f043f0e8c34341a183422af45788789148906867af874b0f0a28e2090c121020a1e5c0d08ac10ee608d458041a1820a06843a58785043e28e23cbc105157a2bc43c481a1043e29123a5c7870f122af2090c10505720482152c43b085600a400c879a82430414152874b024210ec215802900321e5c3cdc56d022a09e449b89270f12251a3cbc1210f2e024404780ca8f2f024c0478029003206640a281128e970c741cc82c307650a96082829305860eda149c79f10010486049808f024215a40cf41a195ca1e143b78af882431bbc0498f35020a04840d087110e8e08b432b823595e2087c7af41a1820a0684400822d864a1c020d0c105063a1c0418e843b0866024c5608a2113fa251c58083470ee62bc416183b3072e25e42d3857f029e37f2090c6ef03421d243a687110241068608286ef0342023c11687110e6e0a4c564876d046a2af2149c08f0f0a1dbc57c8235858609aa116c6ef03421d1c116812182421e143b7865715f10486564876d024108b6082821f863a0e6416083b283431e7c3888747045a28e43c381218cae2af2082c0930242068411a821f05261e24152879f0e221d2c79a8a09020a1e6c3cb86ef04591e6e049808f1f1e067a3cbca3113be10ec21580290032249c2b68115068e154407b8dd4820b10ec21586f106320b943a48105021215b23a5c21f02420a941498789131a1e1452288e1067e0c4404786d70dfa22fc32b8797101a0b3c0ec87de854b0484149821f03420dc415246b98daa3b4c154c6fd1f56219a152c31f076e0ed41cc8f908527087c11a81a102420a4c1548ac90eda2af435c82350242068410f829305522b243b68abd087610ac49d8a7b06da04141db856d05491ae61b8874a85530c7c1cc837107690a4e090823513360c4410f81a1011e1e7c51c87110f0e2af414982a90d721bf4462879b0fe208bc0ec86570fbd1ae618886b90d9e1b4c36a86d7156a29fc4f6865309ea142c18c8109120e1d140ec84bd045e1b343f585cd0f422ae47b288910c112456117890b85de3bb43f542a9852e0aa44e149078de20b9a149c091040e08341058ab90526270a0d6c1ad05de3c943f048d9823e3b4a3cfcf8915351e6650280f7152d0a967c88aa8843f06841528121046a1e7c3cc88d9065e3e547ce83991f320c7c21d8433012602440158021037a0bf410f8f970ec21d742d186c709ce185246cc13f04f11e6649b877b129509e613c87988f3f) (ReplayFast.packedGroup 6 0x49c09580349d973b840534ab980aa114455c4e758de61352739c72b0d3e192231ec63d0ab939c60e5824c9cdf11dc77f4dfd87b637de37985f89be31cac34f86449bdb13d41f843ef89ce0fba6eac2731b9e1ee40544dcf8fee1894139842100260932465c2731e06232a6e6c3fd07a1363e12687fd10a1351e02f8f06912721f44494d4384fa09321f6c4d707d9349e0e8803482af14ac0ab4d0782f600fc04e4b1b883e156a582c5ed0bea1b32580c4b707a92bf637385cd0bf100463ea852b02aa004440c4aa981c2058a54bc037012d27ae296882093bf017c053491588e60fc2467c05f0151233623a806f0169232e3128273049d230e2d388bb8e3a0e7c19c48b984ee2be2004c1a711c2002405348b78c4209dc33540ad801602b245ac05f0f563b8405448b38152002c12648af806e2452452c47713d51e4e0218792911f17347804821807e2082446c455152d22261de8aa8910f11dc4ef483982da3d62418c4711e510f461de83d087ab0ef41ea43d3877a0f4a1f6c3bf07d90fae1df83ea87d30efc1f443e7877e0f9a414c83910511fce41c87f28fa720e43e947c391861f0a3fec8310ff91fa641887e88fb720c43ed47c190621f02210c8cd0841005646680148a5f221c297486d910e21b2431c88710c51f7644387dc910722bc447487d919e22ca06ec8cf01b921c6467888c8b97220c2e5482f910620ba3c8c8bb0f21212e45d884a9033232c40c478d91961e32427c8cb11492136465887c8d7f22e435f481d916e1afa40dc8b50d7d172e44485ca8a5f21c42974421909e108240cc84d08410bbe40e82ee902f206c17747c390320bba3c7c81705dd03763e180dc802b1e3c00a47918f2200523c6c78d00292be62308ee895eb01441ee4955878a25522d4c3c50b512bc60498f3682cb024c0b24161812605820b3c09302cd05a6049816887ef0f1c1fb43ef878e0fba574c0911d9902d604880b495cb0c3458d41638126058a257c3c9095d0f6e1e283da87eb0f1c1fa43f1878e0fc22ebc3cb0bad0f661e283d887c30f141f043df878a0f7a1eec3c507b913461e284d095c30f1476548a9896215b2440c8a9110120860b680d910420272564c473087d29ee29a8a7a95830f1c20284d0957b11c4152428385063ce2455c88311552ae61e284c507c125ae312896a95631d443354aad80a211241e284c508260f6a554c0430bc61e4a552c6210cd524564c8807d061e2452551cf3f045d2a6e44e86428f5320c43d44a9787fe1212549c3c50892131402d83da951f1ccc2ad4a8b80c22642543c2ef0d7e3bd440b4a7f83620bf253dc5330d99207e1778839103d1f5e46687d694eb0f1422083da94e3353471881751bcd29b63d287ad919a1eb2534c1f9048529561e4843e94a316ec24c4a4d878a016c1ee499f8126267a43bca3b14a61dbc525484190ee22a44204a498a6215b2522c71b0ebd28e63998644946b3c741514a319832301c3b78c1c93eb378c25b8e9a8feb27d43fa4a2d945a05fc0bb8d46945b35540b98dee941b283472684611b29286636386370c321a32506ca0d01762862512c4c90ad5287636689b7079610fa50cc29504d528561d58354901320c440447a18b6e1e82459c8b30d7d284e02981871423038408a4a0d9c9a115472a4a098eaa1b32502c497092631f2500c027087d27f62ac889b90ea2152041c89b119a2152040c083000202024fcc3a50ebd1f1645d87c493eb232c41d421384260a324f6c43f136f18dc31a86cc90c302444db45c18b8221824f5c5311eea169a4f3c031087d278e099810e93bf1d642d349db8e2e0ce24eac3cb0d99274618f83b0939b16c42ad43b3863a0eca4e5c14305f920b6454882c8f6b20c43da49c3900a0a824dec7f51196200a43ac8cd10e9269623e89a4936f02d44dac06701a926c623e80d2935b024c0708f36934b0a5406a499f81c214f40b1499b806e02624ccc4890546201c42d4995883626024c8c03700fd1f6645487d8931b0144046498b80d2101c1f9498783b209a24c2c037130325d404c497d8e6605fc3228ed9013525e6450887892eb3b6432248079106201a3ccc0430f31134602c844909a20f6a4b9c20d03ed25ae01f809d1db2190a450c883114116a602d83de8b4b16a421785a492cf10c421c85a292c719dc338843e92c30e7c4de495d86ce1c5c3a3495786c20b94171833700ae07bc070803492ab014420983de92a70c64172494f9f3e292457e878115e11ede3db88cb0f4521464288420929720f442a4947808624ee04c848312671ed4418885c925f0e7419b47a791761e9a48dc091011e246c06849238f72247e466889a923710ac04784330122126420a80ca920f053c19848e985ea0bc40de48e18a5a069c0aa48df85f20ee2469c0d902a9219e3cb8098907b233441e485f86de0eda410c1550f9f1f543d547998f32025a3d0c4c90ad91e661e887978f6a20c4422460186da0432148c84b11761eea13cc87d1196214a0d0c10503420c9438086e9038e10ec2158093011e006401480910522125c2b580cb010e044c13c819b12961e0c49b42bd81ea0b420d0c091011e068457e87831582125c15e432f91a620820d0c0910752023c0688497065d048608281a102420b141bcc4971e850cf60ba8d06857b0b140684291858a3d0a11ac2170c31)))) (q (q (q (ReplayFast.packedGroup 6 0x10141ec50d58802120a869c0171fa1434622c869b0909433e02b8113219b00bc10250cb88c20f9a864c45b0905431e0d389dea18b11241ec50c3832a0442860c595074a1d8285fc31302361f0a820c05f208201fa856c0d9007e42b40ac50bd8afa3f5a85dc401007a01f285cc043013142de22d80a8a16b214c24240098faa3b8423280089f6b010c7da50b3907e0f4a858c129006942be30683f6a15b1f643d8809ca157116c05548678086219c1e850a988aa1212853c05f00fd429603883f2a147015c0864793877a1e4a850cfad213f3b7c470509d8f56026284dc3c7201a20c403780caa133188422c8818a12f1a842434ecb80be3b2c3d5458b834a135c2c550958d2a1912849c1a50b4542460bd8d07211f3c542ac508d89d63b3a845c52508ae1082844c4f307e115d603283e88adf15bc213857492eb25d404e43e780ca0f9a774c52b1dd12efe1d58bbe908321042ac50879266121a16ac2d5021942163128250a10701841f34af192960f4231ec043012d0f561de8043096e05ec04b87ab0f5e1ec440c883f1e2618f41ea49db804614dc0c7816715e215c41ce836713b54206206808d0a020fc283fc20d046141f633a907b8436185a7b5c0791ed51aee2c78f2a89bb047418281370f921f2c79d8a5909ba1aec16850798a7a0592389c7130e2a10fa7e9c059080a3f4a83bc275049d41d61fd8482a0e70f14224843ea0e30ef4200879286d70dac1da506f8db60c2c1a782bca0db38fc3958e44a0d739a43958e5ca0d30e8c33c8d22a0cf19cc3b0506592c61d72831c44115e9418608d905f81ea04da82ec41b10ae121282dc6a11119416622d84850f8202a2816c4450931273629289cc9e23069c296902d014d2a8e3d787ad107e3c4455183d2a0af14c423b843ea0ab29ec39b856aa0a7010404c484b90962232828c27d0f722be2827c81911321912826c4312097259c2d083a50eb907360e6820f04992a8e03087a5109201f403f83e9061e2a8a824c62f0cb9411e4498972a08b3dec4074f539ea62aa2438c22f10e2179a821c5370ad921c643887eca0833b2c3d150118fee1eb431284210132148c002901102cd05463fb87ad0c4a108404d809902a20014128503f9e26155a42ececb10a51f063e0885c8fd31fa445147a98f52217206ec01501ba1e3a81ec1cb03c5212e4258856a07711e42d150399db2026281bc9330131200e7708802a06b002c80949ed878e27b2819c023011940c629e81c491971184465502f8c5e1a22816c7c110a1267e0da899ea0570f4c42188450fce1ea40f1800b00fd40a62ec8ae0a04f0e243ff502588be3e52811c7a900fd408629d85392005407e02485e307a940763128818a037019423080a693c700f41e8807d0962278a3d0c53103261e8280cc62508413ffe2668ffe93db11cc4f6501784ee02aa80ac27320271894126501186560942807c1671f72058a806c069078e10344184f0788ce3c1a805c27d15f11fd63fa83d2a01317441fb50078ae215b437787130d9919ee29884e70b6e0fdc33d85a0873f1c741cf875c9ea70e740b34047808e3d4a802c5410a7e400e2f485ef0d993d863eb8f60a00313147ffc40507b53ff610c85d303ad3fee2db856a9de718847794fef80a20f142258af507b617a47928fef1e0505060a4814105f93fe637685f89fef118c40c4ff5879e28fa143c28705120bf27f9c4c31f453fc60dc81bb05f93fbe2a0843e9fdb062c7f5c0e102cd3fa623c843e9fcf10fc0b3871f06713f96298856a9fc707cc01a4fe1866220a641486be9fbf0a244304fdd8c5609327edc06b00da0bf253fc1b314fd3f667d1843e9547083455189729faf126c26e84b9127e21a27eac0591fa7112c26683da9fa300941024fcf85d61fac1194fcd936e39ba7e5c147027e0bf27e4cedd01553ece1e38fb29e8b01347a24fc7827a0bf27e2c07305f93f0e070804d099205140874fc189c612ba7dfc0a71f7b3b8c04b4fbb8c5e39be0498e6e9f730e744ed4fb780be01f27dacfa7012d3b962d885568f2309cc0e58ee481db072c0ef80ed0f213ece3178ac896031e5c58047c78f8e1ec27d8c4d7096214727d7c1a710413e967d28af89f5b11940d380aa9f57043437b810e9f5302647d3c79707a53e963dc87ad01313e8e31986310d993e86086810f0dee0b8a7cfc0d902da23827cec3e904de180c3434d438c56072c6a14f9b8c56266c3da8850822f045c0ef4f9994f61b34319843e9f2f18ac40c4f958c5610827c8c42110fd3e3e1e2844b087d3e0e2258f829ecf11947b34f8981c612ba7c1c5f314993dbe1138f6f15150a461f4829115f1045e1648111822e006c0884991933629b44c84f798a7e1b3252ac73d0e6e29ec52a86cc9eef074c42385d70c060fa27bac39b13b5234e0b688d29dfb3bf47b7ca6d13353db60bd84b70f313d9e0d380a69ecb3b8479b4f6190fe161a7afcee315f122ce3d987ab0f2a3b844594f59801602a27abc44b080e17cc57a4eeb9dd63bea7a9c4b707a13d2e79b8f478f721eb404d4f3f8f56027279ccf0307b11d8e1cf871d0ec5206e2f3888310353cde1398af89e6b119c13e88ce9e67225440b4f29899a0f826a3c4671a8d3c9631986311e0712fc26586cc9e031ed404b4eff89d604c277ac6ef0e913bb62028ae09dd303640b881549d9b) (ReplayFast.packedGroup 6 0x2dc6ac47419bde15b43a08a7a9fdb02dc68e84011ca937be2b8856f098e29ea6d7c5371fd920e641c8daf02f637ba6d7c8391b5d3f8e1018fe2a35f05fc72951ad834645ec0cf51ab836a46a6574802302d1469e8d3817f02f636ea8d3ce3102f2370a420c4b71082011a3cbc09d0f2e0f42685c52b0a4a342a759c45908ae3aca8d2c043234740dc24251a18d2e34828cfc45908aa39420dcc5950b3a146a09fc06b037213a406f813f0261467672e817b1b8d466e1fd8e4c9fbb072c7ee4f99889e3e628ccd0fb1a75465e227865d087215aa8cac45f2105464e22b91918a5a20627fbc5250c563fda8c7c1270246428a8c6c3fb0909462e1fd90a8a31311e40da82a70169461e258908ea30b1d0c22281910a6e16f42b8518381c2062402b82db02293de62a08f78a303215488e517fa10e025a8bec479016945ee0708168a2f31b0436385fca2ef04b417e4ab188c62ac24a5c3d312964002788c4651e210ae637182b89f9309f47e447cf82ea1f3a4edc45113b5420603490809f5f14b47d750ad82da42b2830c30520c1232e03288ca8cf711c433d48b78d2a22da1f3c46107cd0c5e2958316a2eb1b4c37e50e18b7643821b5c31506d53db61de8f6c8b970f0c2e55129809a44a22bac4610ae9446636b9118a15f11cc85748f7860e23da7e0c5391f811e8622887a09fff01647ff4a9b95360f4a8b9c47903760e8c05a50f980aa43e28b8c6e7045945be76f815aa2d745ac242516d8a6e2b228b5c94b07a53f0e0c58fc2a2d3048c0e25167862a0ee28b2c5250b0d0b560a382d4843f087c341516381c217ec01a4ec58b9a3b128b0c40d1e892c060218b011a0d441e2da84869153441c454863c8f330ef43cc49ad831626b28afc40715e9418e2089062a2bb11541ff83e89ff714c47fd515b8a6e06442b951598a4a42428abc46b22050fb630183ed0b4545560a0808ca2a711a41f848c19182208a821c471087d40d64298ee110aa1fdc13990352245408e3f287f8a003115c2d784829eeb062c4f149d587922752794c03b044e44ba719c40f15c1379e03d81e38016078a6eec5d91de5349e037883095bb1164349848495b301647944ad580a2101c1ed4ad188924002566c45120852ad6113805f00762a7e3c8807e87cf0ff41f34a8380aa131487c4a7188ca029a3c8c7a31dc21e943fb8790908b408c422468b86ce3dd2342c68b08621a12530c0e102c128f61e380731a4d28b62fe844b0bf127c627485a28d0319f4340843e938f379c0d38e3291f71b8416848d98126023c458ca2d14e10b962be88d8857303dc2a884b8848b132417241a180ea0912082c43d003200842198029012204140908ad903422b743b587650ed228f456a8ab511620c740e385130a1e141427c89c713e21c0447d8a611506044c54f83f10d8603d411a8acd0d1a19946ee41a1820a068418e83990772041416081a182422b640828a3d0f022b4415c81a0a2a31434086514f865e202a8a6c6dd05a10b8e37882e29aff36241968d7ea28b024c8a2514b8e160cc2893c3a30ec10e6e1cd86889d973b2c54b424f9e361f54127824b083e003c0ac4fc988ce3f246a14ed59daa07923e7c52b224e1f3c04d514986360b927cec31b0dd60b8a416c4611f390d5e0b9832d013a0d5c41687b0a28f1e9c03d514587360cda006c00d0151450e2648518a2830a7c18482a0a27f072c77d513d8e821b3289dc53108d644ea151c2270545036e06d811b02a944ee2dc85a6a18f13ac30982fca16b3b8485a507788ca431a401d12310060a7a1aac3ab06a90c8e3159076847f0c8c11f512f80c20ffc897888ca23f01bc42d911f1156107c33343ef88e20fba877c4e721dd226e44d855aa1db233c105805f014e00dc03e811b071e43b289cc437006944b689687aa8bf700942fd83f2915b19a43fec7fd115944de234840b226b01a41f951338b9a1852898c45b00be1214897c7a900fd44b67708f3486ab1cbc1aa512b8f2a094218bc32d02ee0562170c31705c1267e0c4899ea253037c09e8112a24f05d40aa51259e2a026a891c273015144862f885eb0d99447e23a885b10a622ac42685890b0a069426b80b507ee09bc301866ca23b16bc22b8486a23701441ef5119860e0b4a88bc7330c4225d288ac38b103d444e10685c30c1144461b8874ca21f11ec037860d07e5443622c8693090d279e0498541066a279a882c461220929362208a4c8c531884314881a9f3b019477088471f3a02a2885c6a10c4a121c0418642a21300f420083d0a20f010c1e844038882100c1ec46238b86188c44981f6a20b211c770806507ce029c26b9092839b07340fb5103888616f424c43e980c20fa2454c16b1151440638c9064a1ff3bbc8374f018ab621ee780887a90630f1c2028830a1fb01bc87dc3c71061423e847809aa0bf0c1482f4fc580e23f1287cc44d07b5410e0c79042a1ef00243d550f591921bf2879cead07f63a9a878c1791c6d43be29884710b410ece16083b2a1db0c3c7c050eb82e60022874c415028a1482870c40921c104960928516a1cf01841fe807ca1cb00bc00e8112a1c73d8c11750e189ce145a86fc0b91aed12e624d84b8a1bb0e5c86c50bba08a0b4a564c3c715911ede02f845b13be1edc85d4a878b862a1a86dc06f08ea0fc286cc31f0769279e4f38166a1af)) (q (ReplayFast.packedGroup 6 0x171e3158888841308242e38870854b16ec23482a49f03046c1c78f809eeb32ac3c08c76949316e4524486b9cbe05d46fa47938f2621aa554c07d1cd10cf619e8d1880fb01f4064807d017a2aa2761c06922c12aa672a804324523652435c5752196406c57c820f03ee21ac1724aa387321a224f1c0c91ca9224e0c48aa89113010c90f407d80fa34723c9caf90cc615d21abc46913c5054e4d68daf1f723f7a03ec1530182010c04c888902a60d5c3d7883f052a010c6ca8793112601f42348e6b0d52278e204910286af010c04c888906ae1e4e14a80431b2a2a8c7264357a0e2054c02180990f5e1e9c43384b10f26176412980570f623c4c41f8e351b2a017c76182c906ae37cc0708f7513c639740b58733139a071c8708e6286af1cb41ab4f7581c23dd2838c8891c2d0a0e204849882a7395468e923b247e41c402180990f561f543d98795052a483c9068e4d119a06941298e3502a637cc0da8e630d3a469211bc06f046e184c141523f812a033291dd20f04de48ec6ca82851cd541c68ef907082a705cc1969085001e054a551c07d154548f6091814aa477010c22d88b5013148e62a1843ea41f1a4c907523787fa3a82871c31121c548d62f1889ca34b115c8d25039a0721922919c465103147d639591f4a4633c4c2ae43f580d20fd2917c6c90e89190631086910c8147168e28adca45b00bc00e81149547010c551522b8a624412914c69d04fd489e3fb824ca3eb1a448fa4aa388c22a8a912c99b14da3eda03ec07d13353ea62ec8fa884ff116c8d1407d88ce017c3d587af1dc21e9c05380a904fe01f281cc0432071431e7e283f1218e0fca911c6210d261912910c6210d26190a90fc467222f09f4459c8b301313d6604c87b30f561e547708f5920252bc65788484915f05fc88b427f82360e3c13f88aea41b010c906424f865a05cc1278f3e93f30f1c564868920ae14d44fc521d828e133c290521b8ad6200626388008f2f010c2b58571096205ac3cb51bd8a6e06442b845cb85b646f20e7c1cf0b95289622185bd14493f7e0c58fde9fcb110c2dc8fe4a4331a4c22c91a2822f002c08b5217865a093a8d5c53d235548560ca856e9d9f08f4767521382e638da901c17b236b1cac4ba519b87fa2a2a077c0ef00f9464622e91908293052472a5193915646e20a4ce27029242a63508e68829342a40a491b48ccf116490143e987f61004699414987d239a40a4804301321ecc70b91df1ce1052685483f9233611d403383f30c060fa40218e6901321eb442a87b311561eac04a83bd201a398c22b8487029239ac31090990af2199a0a4d00d1cc605248c98df2a42305142648520a337466c854520f88b24692906c455154542a61f490a9012a0352905c31505f9482627f83f6a153389c85483e9008639a435080990f5a21542428457240f40347314ebb88ae3aea854ce2707d2010c73486a101321eb442a90a91c9948160b68dc8a06f40dc85452038c4219a24bcc9790c91480626b81a522c9464e3129192a3ff14ac25b81710ab147f62a783d0a3e31ccc32451ed84ea18ac0e58d8ea3d310844534629a2e61c6c3ae46278c4e18a21f4c3e91ca922761e9889d0c8d26f677d89bd23e1433e310845f10313fb61cc87609d8701f403f8a9b826608848674a0d898247f21f4d1b11fda0fa4761481d8b5e120484588548a5f14bc40e43e987d2389a311c71f0675178630983f687d30fa47348a9b1c2d0fa67348d1d07d2178431186a1091216d472e4623a1a239ac22886a1090a115c03780910c45224e72e80471b8d1786734825f10aa1a842f046238cf6398a2f0c91f1e7a1cb471a43e987d2416c72643e990aa216c4558807123e1a8412f8a0d23d247b401e8855107a0f4c2ed85e12212214c423891f0d42394471c8623225e420c1f48645093625cc3948892a3d3197c01e8855107a0f4c726862323d147f60718fc0a3f7074c2eb467b878e19ea311c0610c45127e24f8892a3f301bc27383f6a3ef1ccc8fac6210c8947ce3aa8722a3e309d4150467b8cf6415a8f7c67f07ed03be077878c9fd7061c7f5462388aa00f442a885310ae20f442387a722120f4c1f4908300fe1b7c106849b0c45231644a88c495371a8454d51ed8c4209d48f5c64505421dac33551e98bb6178401e86a1077a416c22a912f10aa214c48f883d0842211c3229109093a1c2482383e89d8746c406a4a659f0e2992445cec303ee3e1c44551d59ce2210a0a1c14323a9479e1ba8204a3cb14ac84c51e39e36404a1d8c39706de0ec28f0c6cb0bed477e2f18e16a3bb1fdc80951db8c3e19128ecc23d04720bf28ebc18902cd475616b90a2a3a706d46ab51d1832a15b282ec49f1126073254dcf0f0092178c41f905d1535473e34d8ebca39b0cb471a51b98c5646e20a4c47500ce10341f9861307e213ac0278149011a08f47678a7f2391472e16d90c2837706ec8e4c289119939c645086251de21e543f3903d053239c28e3c625207a1fa63f486469bcf1f9c3d38de6a38b426442941978b6e114429881970ad93f7e29b8572829305240a08a7f1fbd470e4508646a3831d4464f51bf81c2061c08751bd81c2062485151bb831e14dc0b2517b8a7a45ea8dcc2750cd134de74f83fd1a6d46de0c38a60a2db11448b64fed9fda35628dac4011a3946ce4278898a363) (ReplayFast.packedGroup 6 0x45ec44988c2a57b18bc23b8f8ea5771a24341821b0c314ae62258ad49f3f071c2904edf9f3e3b7c83b47db9dd21f6c8b2520fa41e443295bc46b09314ad62379102a56713b428f43d58a4a11941ea52b1898e3fea957c28915d14ab637984d50d963cb2122c31b04894aae1cb81c4a5531dd4670528988de1262797d21d1e5e4a2464f52a79d8a0fd2952c3c50bd23e62945c051080e01a404652879a5e49de1138e16a43b1d3c94551cf8ee24a1a8c8c6ff243945b61df91909a6f1a848e743e987d234da812c09322d922de1df90248bd7119c45b41d38bd6074a938c0bb24ed3d4e19087009b9703847a9453f8dc649c2073c53f01cd18b60218dca839f18b40e74fe781263f9a88fc463223d401e21c9006a5471c6421f4f759eea32ba950c40f15254a7e615912719b5451e3d5863ca2871eb482944b5896a222a782c5bd22852a7e79b8f05153d3b5e113803720a63b5c3d7800b228d217622d805f10ba4352148c6890d0609bc30182908ccf1a4c33350cf877e433a88dc40921f91e4e1fd87929bdb457c88d84231bd940a601d822700fd074e0e98fb78c1a49aa54fca9f044e0fe4814903c8f5312143d48fb68517087c145529d8d06087c522529b89de436a84ac62121293d7e13b8f5ea5330ff441645ed8bda3c0a941c0592505405e23390169507103c5414653888616f429b84c50ad6103c1ec86ed1526024c88190730ca6173a78bc17b1e2e341a94bce9b0d3e39e294ac67925270e8c3ae52918dda2bb42ff4213855a084a947d2891e5e4a36944928ca5174a3c797928925154a3e3b687750ece3282946c78119d94a263c3877125114a2e3b6876519394a263be8ceaa50f1d943b78c90a50b0f3c74a5283881e133453a52818a6e062c2b640ef807203ba2e7c5cf0bf149fe2e68f029eb309cc7ac50438a7a024c1e390429fdf024c7f7527d900e0a8293dc043077a14ac93d51d18b72474293dc8190f56499a93cc1b50b4d47be2cb91eea4ef02e40a452758d361164243527381422d928bec06722f9174e10c85d30c312c6e04d87b30f6222847898b1b0c8d43d608d911521e941161679045046149c618280f505a549be1798616a08f170c823526da4da49bc647877519bd49be3b9878b194549b63c387850eda324a935c6310bad42262849088a3bb47743dc5269a33a35627e8c04f1fa202322c9c5930b1a10fa933c175012d04a6255812901d129c602f8a709097212c8ae50118f5a116c04c809b000e05ac80841518f5a02640038150a4cb01bc23a83f282ab1f5c0aa52638c0646e27eecedd1fb92a7e1138a9e9403024423d8a0115d14986868869b10aa468c3fb8efb800a3bea92fc4c90221497605e8208953f017c54f525b880243443e08d46a4b318bc2279056a4af02f40a452558b5e4562929c47d01a1494605280d0a49f03444dac9b515d149360af819ea49711f406a524980be448a923c41f0ab9491626690f8a427072c0229212a48710041045241889e3eca91dc28508f618bc353868696fb2e4c1a48b7ca457043c18c8114a4433b649105209a4120fca03ec40100f948a62ec84b107bd458e23a840500de01641e3809122c517462e8861681cf13940734ad98be62b62870c7170e91412e21785729ec302e47b040e781ce43827b0cf611ca910c621885b709c6412a81dc53d036a40ea912c2571cd13d867b08d58a4331c942af4f61817a34741ff80371ec248647344f6184ae3d828b0c44f22c13d8670b8f611caa35641ff803b08be02648d187b30f561e54423915d0cc63f7290fc32b036a41e28ebc0e123ad3d8605e8d1c8c831cac3204e099c120cb47484ba591324882469c52d1ec2234a442c173008202723edc7db110922b631588ad1fb92dd65d28b6103ba2dd2909c2cb03c9372e020803f1b953b560bc82cb1daa0272907c08324411fd602487f51fb948362d78d56a37b116422b8d749f43048c7d051a58e86113c8ad850322c31d0c8de513d8e7644f28a9cb8b17421dac5d14deb9bd605b46df46398d8618e2843d08701313ee67dc8cfaa1e3107c1284df5a42637d20dbc4090a7a0a9487d81b71f8940c6818816686eb0dd40894da9a1e23722454c4431b5216e43d5883b1151438625e84aea19714c455e4e379c6e05fc72f4cf9899233e21afc35f02d1278e6e38f6d1cb9082610489e31b2a082422d89470f263934806827f8b66398a104c27f1b2a01f414a8dc704123472859c47d019941d6034840b22a541c622a90748413010c1de809910ce1ebc85986df01321ebc3d382090f553ee60bc8d1095532154355c7ad13350826912805f214e0c3c07781db041109fe0218aa91b2a1aac7d480c904fd3e060ba800884ff09fc72a804301321eb442a87931cba40049038e4c84ff09fc72a88670962013422d8793128e16b48cb873d028a3934467c069081a0234116852084ff010c34786a704fe171c75746ab9b2a2aa40758f81247e3474355844504b63ee4467828388d20a0a7dcc5bb1c6a397443d8e629f03365455480eb247e1aac1ab8d1d119f010c04c87af0f4e1eac7709225119e39326d4c46b0b7248aa467c043214e1184187805f119e029c1058f8090f7010c0bf887b11111f4e3e9813691131cbc4e6487188b236a23c9c04301321ebc41f83d30f5a21543d588471dc2219c13f87932191))) (q (q (ReplayFast.packedGroup 6 0x1dec61f4f8b9f260dbc1ae82c70732459c61d8b7f163e03c408d8f8aa67f08341078b50a67b046c88a533b841a06b24fbc10d087a146a480d09d12822b9c575890113ee0d2c7a853398ce6419c30e83c708e24cde21f909d0cb21aca7e7c0f11f1723dc7c581369eb32edc5dc8b47161a2eec1a98f5084371a0c10d86889dbb112c1ed45d38ba618641e58034943b0e0c10583091f9d2656350872b0b6a2652261c4c309a6287267cc44319f126f61d589bc8bf31a942fc424d84e63d6431280050002093476e9122a66b012481e533380a229d2998c2751561421e22d9086932b2654499532f99ae33643be8c8c9bdf103430691349267026449990968e8305b46f944bd9bde1d0425e913c99c3337c670877d19254cb617a82f103894af607b82d086eb0dd40875021a0424af2995c315063a0812994ca6503ed4c9e2878a2ea64b1ce439f89d49dcb14943958ee4a06b1a8422d9035090940ae200803d20554c8e12e80d29f53010c3a18fa90cb919b640f88c911ed08be1058297045d0fd63a88ab10cda107c301858509ae0fd2990c44107b1171636c87070b8a1afa919c52524654c3e29e8162a16f16d47184ef38c42116c13e88b3000a0004987901291473bcc44c88a31dc21ed478380010131404607090109edf0ffc7b74fdd84fa3f7485b516f8e16241a84ec46b091e10fa81fc36f07692ec60d390770a5a45ba5d1d09f20ed055683b81a70a5a03640aa87b8915b11ac29c843e9117103c7c147f98ff22ec43bb8b9e8ff31dc43c48ba28bdb103c57085ed21f114be021852e8feb01cc30983f28c0b1a9434445e5a1a2222c8ae45798a924252297c82d213912061fd84590d3601241de8275227e18ac45691ed0fea1fe43ca87f70c0a179441f885b114e0f44240866b093a151c2bc870d0a5d213e2928e730e5616c481f889e901309dc350889911462284427880910b617ac1508777221928e63128a389df73bec04c4a41861a1b548308a4105794c7e1cc8a44810b021406a531d8daa126c43e531b8dba0d3c167453f8a7e290482f53198aca16fa8a4c11d027504d603c8134a1631bac8a4431b8dd60c6c173412f825e42c215ac2b510bd48d608e81389377047424d80f509be26ec09c50bb8dc2077485d8230a257116434b91069e170ff410448438396178c3128f0f246a3c2c421834922554c5e13e9315808222ca58dc72b163529462358a509dc73b8c5384ba58bb22e92947d21d251e3292989c40f07b93cd66a18edd1e6922d645a899aa19f1524867531188124992536c03714da02628cdc99b1db23bca401c27708ce200a536ca6d2335248e778892322454c3e76e90b68b0f115c2d9848704f2161a97cc59d074a04b43af86c909d94ba61c7811b05d543b602f845b013243b44c84fd98bde3f62970c5b51c790da61b48f929183230437e4fe39c4a4be4711443d87920f14212857109a9080e1018b9f25c22e72101d2e9175e1dfc5d441f3840607cc37a8fe3087a10ec98552e98f0a4ba2986d3050fde1abc35b846d0d19173e32585cea6171c8c4ea489185862242984c76717614c1e1ca82af07714c161ca82b107714c0e18886fc945b0e5c5144897945a17f241cc839112e3552784c71b1e11070e0e18dbca5e339a470b85e31c85108e2138423072e0e642d55139879e330a44bc8971a812d6e0628d588f8f00fc3e345538aa630c23d4c45b0f5115462a891390aa6153c5ad455197f6301c2a88b64a2734bc45ae443d887a44e221dc43b086a00d2042c0d1010a02d2980cdf326023972253c12901d2129c28b530182ea356297fc44b07c11f1e0bd8d070f8e03f251ac043146a0262483c38b120d041649e810500694bb62d392b697672ecc97e92ed173d2ece5d98ba10ede2eba7adcf5b0622082c11852fd8ef61da45d852fb8292034a97cc5af1c414a162a79284a5ef114c32e504b8846412a97ad27101a54bce0058d8ea5e32fe42aa8c068b4f108c21385a6a5df1dbc5d952ed8eca2e8a2f0c07308e61782975d2e30ef21d945d652e98ef62eaa970c77925c14b9e21284350ad93d8e36a8f62a22f119c31091169acf375c6b3817b1d194b966ac8df302e638d2971cbab175e1db45d952e1975e1e145d052df9c6a37cc0bb8e5ca5bb0fa472152db872e2e6a905c5a50cc63a3a818c39924152e6e5a781bc97331d946044b4fa06205825a6c5550aa62a025a5c3930671198e3318b4b1732160c5d14b4b8afe15f45cd4663969a2d2c2bd8b4e842b198c4454211842a0842876c7af0f4e1eac77090ec945b28b41ed4ba5a3ca2e9296cc637087d4b5e39589cca5ab19d446650939dc220640538523212522a629888a888d314dc2344fa7807a3e9c4cd429180ca118414852d388b640d484b52d18026404a108c21100694b3e38c875aa257189489552cd896e4242965c5b121213c36352902c9b67024423d8f0c83cf01c46d9412792c20e940df81c5148a049c0b3407b807601ea0f0c1e7000a0782964ce17258f39fc1138d38a58b31341a08c908d971b2c36385429bd30cb46f45235809248d291cc6c10d8e17fa2eac03303ae1b2c36385d524714b0e09192c18b2a0702234c3c708d1271e4e38d8888d311a421f52bf83ba385a69ac3e51a692a7e01d8a9e9fb30f148108fd8a2f709f46155071a0361f0483848c38a7a) (ReplayFast.packedGroup 6 0xb9464185c5067e0d24631839307690b963758c47056a2cbc3748ca701ea1b9c65986e5197e14fc837880b1022136c79d886309be13e415cc78319610ad640786e9194e1bac62382b917861b9465f85131962153c2808ca90d9e24d485e80f7172e0b94436891d18520e3c2f382ef04160ad22f3c303056b0ad45fb42b98dfe1bac62386e9194e1b3c15c888319060e5c86e83b9067e23ec18185e691f74af481f8b9691071ba465382b902461b9465f86eb188e1b9c6598301069e4c6c47d81dd01d60a4c5fb42b98a0232a42898cb10dd6311c408886305722e5c4418397101d220e37f903f101f220c64145c58dd6311c3738cb3197e1b6c1908b2f01ea0c14168880b1022136c79d8f5510c6203c5e1839709be13e4658877f145232e226fcb2f0db612c453b8ca90a32126c08e8ed309be12e42d685c508ba14947c88588901f1bac8308c468a7f071c6238935034a14fc65386e90a0a13cc6588ca90b4a15f4407894109ba3a3c078837b172d250619f834d06822e5c631856921c114fe0e38c47060a1b8c29f905f0f96296415e906f068232fc63186e50e9625745fb865b03ba32ca49ac11b023e2cbc2808ca8923b0c8498342ab85560ee2441c3270a263dc4658880f8f0632fa304c56711fd0b860fa82e08bcf0b045fb422f8612170c10681dd0dc20b3c405880f1f0e220c7bd89730c12179c117862108be2a948d98644920314c42b848e38826263246ec11d05d523167e283f68cef0bbc43684e083074a8c832418183021d040c1466d9fb602d22cfc0790ced0de6182914c835b03dc07988e282773bbc8a640a386f204ec16383991f260dc41b791670b3e099412f80a30d6e023c1cc82c707720c8417a8ef9092a125c33681ad0eba1b0438d8719118906b616383991df20ee417a831d0642023c24a84970cda0bfc19f81ad0b2e147a0d6c6710ce615dc4b183c50776240470b8919035a25644c488e3267627fa0d6c1ad13563d4446e41ad841a07744b888fd035a2b5a48cc9191242077449e466da63e3cac7f686c90e322b24959459f87320b1c1dc831d06f23be42cf866d092a247449a931f1e563fb438c867912c62804013801f1abd24d6163839922ce3e4c1b783711df20de41dc831d0642167c3368495123a24d42cb84970a3d24d649a8437220124d624a909d004e007c462808d0d82032c94a8a010eb924760108019011a268a462c497092a4274018801f0a42043421e466d87320b1c1dc82f306f20354068866d1fda0a348be466d8cf226d22cfc379058e10ac21284270852123c32c8b0901a226d435943799f260dbc1ae8399058e0ee417a89c106f219c42cf8b9b255600c42cd8963213a028c068459f86f219e41cc82c70772270418e82ff05ea04ec77c8f9306e20dbc1ae91670b3e1d7c2cd85950b3a46ac462895b0cd9239e6de87411a9d19b633c867312c615c4018801f078a04340e18941126a235c48e933f124204741c4866c838720e41329271038638fa462c399058e459c7c9836f1df20ee417a83790b3e1d7c2ce859b0aee2704190833f118a258c4ff890912922aac07884dc918b0b1c4ad46778dc20774822459f8cee19c43aa898703810de61cc82c707720c8477c8f9306e20dbc8b38fed0eba43042cf859b0b3a1b04018801f13ed04ee462813b07320b1c1dc89c105fe0bd477c8f9306e20dbc1ae833f22ce0de438c88e7038a0704059898793ce256e247895a91cf0b1c1cc813b0772231417f8ef91f260dbc1ae833f22ce1d542cf88e713ba3d4449243798ebe1d742cd85950b3a0de458c88e712c6028c32c89870f350de65108b71187204741bc4a218dae3d3c5104b0d94b222fc47b4a218ce224944b1909d12b7196435b48c587320b1c09d83b906423be47c9836f06ba0cfc8b38c3d16462e1407888c50ebe15dc2ce84dd18c923167c98399058e04ec1dc832106ba3be41b78a23063a270417a871b0b3e1d544b181c50382123c0518659015e059c06a8f85003602322cfc7190e360e6416383b913823fb42cf933682773e4c1b8836f06ba0cfc163839922ce04ec46288db187a288c5dc8b8518e6288418280f1229a202c4ad86c70e361c645848c1f11ca31b499c82f30fdd2c2616386791fda427435986591fd20a3a4add2950eba307c33988e518d9236e16387f0918b3e4c1ae82c707323be409d8b230fe30c843f743d78dd23d4a1bcc3130fe22c3209dc399058e3be41eb875d0ce64a543af8f9306e20dbc1ae833f22ce0ee417f831d118a2c2424b8379164a236c09d895a96132c24586cc3f0ef630ea584cf51170e1dec5bf48e5841e4ba2462c8e71612239446d8b0d163d181e462860691b719c424b85930146493a1ebcf9306ba0b1c1cc916707ae0c1c1898b1887af1c6438d86c71f260dc41b7835d067e0b1c1cc91671eb2125c1dc837905e60c7499c8b2511b62c3c58c86d711ce1c6c37e879b117e07640ee8a5916424af432a9239163a1acc1eb896291b704ec7a88bb68277046c3f88bdb187e1b4446d8137027603cc03c8c370a0630d2592cb7116122e0c5a38b55041a1b5c37e879b117a07749748b8116d2195433c86b2961b2eec5928b0c97771dec5dd8c3f02361fc636b87f09eb31bec7c9837106de0d74163839922ce3d647c58b250ef62e1a592cfcf0ef62c927e7c11b1f9e)) (q (ReplayFast.packedGroup 6 0x2424185811d05d6207c40582491522125c98c42498efa0f1436d849b0d7e41bc2e189ff15ae08048bc418587522c9461c8c650b2a0e948338b85041e0d4c091814d038a0cc40528825052609245cb8297050104ee10783a50b2a1d7c360877d1e3e288c1a28c470cf23afc1e392f9155604ec0c2849705a506163be8a9109361b6c075820f0e160f2c00f803102262424185811d0f1e24fc43e84b90b86151456b82010bf216fa09dc0eb020e042c4848ae513fe047409d4137830a05ac00f803105ca04dc0e39150826f0b9407583510efa0ea41e583c9164a30e46328c29170a133c28384ef1e9a24245558a23061604741c081370f920cbc175916f041e25ec29f8679188d0d4e1d292c285cf0e9476842e582d60ea400f8031022a043c0e38c39164a0f141e381450a222e0c24b92dc830b05ac3be8435084a0b9c17281850ae62a442aa8dde830b05ac61c8c651f9e1df41d48b9b078e25740c289ff06fe16f42818deb17060fec6e0418598720ea483083510602453440887dd0efa30e44ae854502d631947e78185078e16dc27783531bd6371426c8aaa92bb42ec27789ff0a0e2aac484811d06a5254e1e78ab6887b2b4c1e78a8c85cb254c17381c702d63f6c21e835117360f1c827850f05ca377c6eb8d4512ba1cac13280c521e5413e0b58fdb087a2d346ef495385ce05ac7ed843d12a6377a172c3510f06297c4f28a570a260c048a684f911de204452d8f5505c9254e0b58b4d0aaa05d454c8fcf1b690b9e82781c702d61df41d48b9b187231947e7874106fe42ec54880f3186e0b9c37a8ad7079e14445c142e78632254c173825f107142ee1e283c920cb1bdc26a437f82d630e46328fcf07522e6c21a842507960f141e483c70ae61bdc7a68a230b7a16dc2818b831be60dfc0a7897b037e02dc1f450618a0e30da827c16b0f06413c21e81ad0a2627bc07b8a80a09f1df41d48c3913fe03c407b8c370a0e2a420d6c1ad13d203c4479443d8a0a10f2822cca914a6293c3b48a3a89bb294c50589e111d628dc1a380f10af613727facf9114a61dcc5234fe98dca2f6a7edc435084a15c428285729f3b3e7457b878b158d3e763c08783157d21de7ce88769fb3141c4754fcf886a00c40b38f1f02c53196632877d0ee22c1a7e0c625209d0d8e378871706c61d1a7a7c3cb078a3d3a7c8cf910f161dd45654b239f822c8c55f4fc18f161e245794f9d9f3a2b2c3b88ac29f3b1e243bb8b029f232bec3bb8abe9f1702841364f7b874619e41094f59a18225fa2ffc3cb078a17fa7a7c6e70bed17fe37385fe9e571b9438887449e4f2bcc57d876515ed3c663b78af2887b10d4374843c963300cc00f86ed16310db61b68f1895470e545514f1f8b2a258278ac01f00620434283811498530f2c1e38c289d8f26bc56d92bf14050a361ca828d05e60ee2743ce871d8e2b2c3b28ac69d8f1dbc3bd8b069d0f2bfc58187691585359e37784d49abf0f2c1e386751d8d32ce52783c7164a291c41a877f148628ec1f284f9146d2cbe5978a72995332a45838777158d32a63c1876b159530e661c8aff0f122b1a653c503151906be05281ae98db0c4c8ba4c6596061dac57f4c63874a348a623cc390efa1dac8608b02987f293c52587650ef6294c8608a3a987b38b41d58e1c986b30f461a89ae987b269c18e8a4698731df43c18ac2986f24243be88ea986b1de44d54c298ce6185260fc2f31e4d2fde1e583c7159e08d44d04bdb8e2227525e1c30126351a3621b842d0bce0c74982868c89770c1407a84ba97770f141e3808b082d26e65378a730eca29e229fc53f13712e5e5cb89ae97731b9c2fe4bb7939e274c3bc89d6970b2e145754b9b878a390a5cbc98f0efa26aa5c2cae70efa290a5c1ca2f14de1df45394b47968e2bec5798771148d2e069708e3e964b2c9457b8af30efa291a5bfcb7f15862b1c3bc8abe928b25344a2877912912dfe5bf8af70f0a2bfa5bfc77f0ef62bca5beca5f14e61dfc5354b6993de1ddc5034b47968e1dd43c38b0296ab2d543ba8781160d2d5657d876b15ed2d1e529876d14952cbe03c890c964b2c94527877914952c963c3878115fd2c8e3c38ac29643010c1398fa4963f11841264b1d8eaa26221b2c43506c92c663788204961f1bdc1744b099fea28ca552c69b2319157678a855c869724a4505834b149d29de23c80910a764b62510c44b1fb107fe0f781ff0069237e17a88de94031a7434b8e8693ef2df41a0834f170d279e22484c521ad2706049853724810d96018816306ca05a2302c62f08da18124d1c8b90f8243424c4c21b1a021a0a257c01700361394257842f07e1261e29d912092f320047e0495d9a0a0ff46ed495b85ee186410f4959a042112c1ee494182260dd47ce493586f620ca48ec4650a4a375247dd0f915c212c42ec89790ab9200e34a880304ee000478f48838e221b943a348338ad23bd2407c0f506f1179e18e82c30fdd17168d38d671a8205f46aa45c19caa39a481a8d948a7f275c3be89d285db14f423c927885a7048c1d28595038225846d785be826b0c1437081dd05a642ec40882ed1eaa04d226fc11b070a0baa187c30f22e912ee24d92350b8212ea15ac2b51ea50aae1ca82aa86a70c1407886dd06a620ca10ac20f04290b9608e905e856b1bac62386e9194e1b9465f86ff056a) (q (ReplayFast.packedGroup 6 0xe0e76987d310dd041610982ad020a29ca156c21304921d3c3b482ad156e14141bf8513042627cc2878505003e00c40898505150a23f407a8a63078e13e4550838317ee0f946ed4383803e009c110808d13510ab63b4824906421d3c21a8425078a007c2168031055a1454287850911f213f40e38a810ad62a742d089ef022603d46f08ddf0ea2160c5a6872b13ea37944b689390d4e0ec2156c76904920ab41c1838507ae2a021c2c2490e9e14141bf85130a0a13e453e801f0062044c10983cb078e0e144cb82c3046a2a241f28ddb035a217c498438593d200cc00f8221026d0e0e52f850514ad0ab6382876904922e6c1e782ad14bd0dfe21b8435003e00c428986eb13aa1c8c1c9835b06d6043c85842ad97360f3c25886d9078a007c0188513038e13e447789e50226296c07a849b055a219435f84b90bbe176c39789f51c2e09846eb42ad89b6203c19f86bc84931d3c0428b9b149e41143b38505148e28cc103c2130a1e28fc1e78a2e810b2e6c1d480850e9e1dac8228c6516aa143c282821314e6061654a83cf15b502160428b07030a0ea457f830d04922b6c369820714ca0c02103c085160e061461c83a915fe0c341248adb06fe2e0c27b8aaf164a124436990c112fe0e1408f8ac5164a0f2c1e38207061218745cb8b85041e1ad4156853e86ff2bfc5cd83cf152a45d445e88c91f0e3cec18090c112fe0e7c513837f09de2aba1bfc11f222a0d461e583c7040e18745c2820f07ca14fc2708577224d0c06592865f0cf219cc29f8b85041e07da124c085030a2bfc1868c3907522c945838b9b078e09245c18301172e0c246148b8506fe14fc14b83830cbe0d44119807505010e0e1e48027085a0f1c86080b507060f94557858f09da0be43b04383878e3aa413e8da086ff0ea40c28085160e2c946148b8518722bfc186824906022e5c1848b83074619e43b090c10aee163c4bf8aaf070a0f9408f867686a31fcc46487eb1f0e36c2184cb25041a082c5c28d5f0a7d0c0659283cb078e08d45c28301041e3dec29f430195fe2e0c59283cb078e08d45c2830106120b9454a43098daa1bf445e8f871e7613ec55783e50c1623c432f8f5886032bfc592890d05ca2a544b788c90a3a0f1c2c792f912c225fc99e8a2685cb0f2c1e286551e590926042818515fe30e41d48b25078a0f1c24884170a2213dc2818075121a2abc54a811d061a3e344b74185810a2c1c1e583c9078e06148b886e7106a084c4d78f4d15d63e7457b8309053a083451384f90a260e04557890d023a0bac3f582330a1e2cba0c2c08517362b6c0c282491f390a4e7c389728493143c53983cf0a0a2a520c2c085160e30a457581c714060c040828a730a122a5409d822d09fa14543608aaf121a4a5408e89d720be0e0c1078f7e8277280c56d8033003e26bc09bc205257d04160e38adb173600cc00f83cf152a1ba411682051d8d02163c18137010a041409d8ca91f3a4a54360822d052504ee0828137010a2e6c2828249030a143c6af82d309f20e8c33c929521821d8436087030e3a15dc289822d05ca04ec1c2837f132e2a24479835114f90dfe1e789a1159e23f455083518612083408e83e50ced0b964c98a5714c623bc52d8a0f14ce0c2410686db023a126c1c08a86830b09243c08b9b087a0612124c78107960f241e391710dce20d4289821316aa2a344d3890515c613e47a686db061208345538a1f023a0e041a282eb10160af40e389fa820b04dc0428b9b020a092428282e506a22d54287821305a50d463c08b9b086e10b41e384f921820b9c38185130a1e0d4441a82130d0d0d4632f835114d6264c52b8a6314b619cc36d849b208e299a1a8c37f079e27244d088fd06a22a821bfc9bf132e23cc53e8351852e01e408e8a1c85cb2e6c8b8850f05a60b9c360822c85a729e456f83cf153109263c18b9b07960f1c65489c525f20e0c54e824922e2071c1168235156e27bc3748abb06022a0410783cf14be145447c811d21fd09261498f9c820b04dc0428783020a3e744e2896d04920a4e1498213156d0a4e2ec899d0066007c0e38205257e27ba124c3830f062e6c1e583c722e2071c1168235156e27bc3748abb06022a0410783cf14be145414988f8820b04dc0828248852741bc08d8eee8503125c1f44249810a1e041e583c916aa273c4bb850507062a341248ad322e21b9c4d385131e9a0c241058297120a287c1a284df1a0509263c08b9b079e06162878a6a820b04dc0428b9b0066007c01380310a1e06144968213020a0f3c2828930830b009c2168184842719547a7413b92e20f3c4b240858efa0ea4013842d12922c9461c8c6502760214511871d252a061605a8497057e0284068408582760ea40c28c370426021461c83a9164a125c15986b4810b30e41d48b25085a0212109cc3918ca0ea4592842d0cf2021624b82bf014202120c2c3a90efa319409d897b070a2c94185811b030a1f0c0d7c1af0ce619e45c2820f0a7d06be1038b2507960f1c30e8b85041e083429f8b970746084a0c2c77d027625ec08d830b068a0e1463283a9164a1f8441b83ad052a061433c9127051e15dc0d741858752009c216853f016a09cc6ca413b98ca30e41d48b250efa0f1c1d28c471e3e165497c90670cbe19e4511875f15562e1429f8ebf0e160d14107813b030a) (ReplayFast.packedGroup 6 0xad428a8509122215ac1408a9882330414190811901ee071c503411994ba0412085c10501ee042c1fc821306422e6c3748a5d05a5042e7a9810581ee02145cd83cb0792294c08289e10216046451d877f148e084c614835b147e290c4758305035e0f3c51986e91e9a08b4505898f069208342cf41af810a042c08c8a3b0efe291c1ad8105086a109451785090ad606ba08cc10b010a04144f09327010a046427c8a370a0a28cc5cd83cf147e45c4659898f0a260c0c4758079137504662828a33040e2e6a085c085020a278436e80f714a60f241e38b2514961dec1838a3b021625845058349023228dc97c84ed09f6257c27782f911d628cc3b09067057a19e45c2880b11ca14fa08cc08501ee294c08289e10dba2c9452583070ef628ec085896114160d2438581f7023230fc1a98679029a14fc1c488c1066104660fb8085149603dc529810513c21b7459283070ef628ec085896114160d2408c8b8312be141c5198c29170a0f9415488f083ef021407b8a53020a278436e8b2514960c1c3bd8a3b02162584505834902322e0c5cd88eb1f6228cc0fb87d08403069c6f941f793c20f1c2de8565099224a41be80f11ba60fec7454119892213dc2df8a370a8a144428188eb146603d415e84b910c62042085c08514961dec51d810513c20c1c36e80f714a615dc2c78595146e257c08f811914160d2408588eb03ee2e0c1188ed3040108c60428a4b060e21a452c82bd0403140c51941f7810a292c1838119141607dc43688c711ed07de0428a4b023e2c9407b8a5309c20f9452190f50ce60d4208cc11f010a2c9407b8a5307960f2438e8f4d073e4a5432f86730a7e2e141c7820f102e0bbc44a886d03ee3b4c51f86f31465042e04280f714a6292c3bd8a3b0b1e28dc2ca895f023e15dc08289e1060e141c35c8a32820b03dc0428a5307960f240e38a4b0ef628ec08582011e9a04642ca8104823302141e483cb01ee294c1008f4d1416071c52586d10ef628ec085834b13aa1c0c7e78b25173608c44af8c3f074a0d4c0df865f0cf219cc0e088eb014a14fc5c281190626125c1c4820f103e16fc3ff88d10a8a0a5439a863b029108c61e483cb01ee021452982011e9a071c525877b1476042c0d28104840302140e38a4b0da21dec51d810b12522c9407b8a53173610d421286c10dee1bd41738a330ae628fc4af8555079e2e0c24884f70b7e28dc2bb8511023e3f5c07988ea8217021452580f714a6042c5198201170613dc51b82310d821bd41738a3f12be047c28888eb062625bc35c88bd0aee3e1c180875a84632e0c4ea870309ee28dc592849114960f141e38c29082e2e14288807511d60c4c1188a3f0b8625bc98e88be84630c4c1e2917903b207ec5cb83091ec608c2100c085021628cc5cd83cb003e0fe41e78a3f0dea080444b410b878a0f24085856520c90d6e1098a3f1736143451983cf0a2a28ba0d7c9e10efe291c00f803111d606bc5198281822609262a780f51bbd06be1098a3f078a0f24374850909aa08b451780eb131e04d603c813483030f141e486e909a9053e57d877f15950416018843502d202144af8a0b0e161dec51d89290696241c0a78823104e1f740c0855514663f641c580f7010a294c59281af217d03de042874f020a3a1c1248f2701ee1d945258281058e0d6c1ae83b686b71d944ff8705086a0f2c013842d00620f1c511838d058e0edc1b7894902ce0d6c4d5831d046a1a3498283b915ce274c1cb866512f602d40a78dfb04e6360a1adc8df06920c0c1c289d304160d6c1dc839711ea25ea1adc2f1063e2424078914d10164ba41ad82ea870b0c0c1a483951abe4c14573831f041a2424078914d10160cbc175890706b704744bd8aab0b220702156c4ed15550a06082808501ee1d941b48a4a83e70c541c9835b076903de082874f04923c9c0428a4f01ee1e74082874f04923c9c0428a4f01ee0c5474381f309220a0421a8425085a15cc2df84f7145a16aa0f9c281152a021452780f7062a04143a78b9b07960f140168027006226e41e78adb0dea04ec1da85fd06b607ca140c105010a293c3a782491e4e0b1c3a78085149e03dc37b9167027710dc21a8393261503de0828aff0e9e0f2c1e38281046a2bac74380f7152a140c4dc8085149e0c7450186d7060e04ec10782ab13ad0a0607b8a95020a1d3c1248f271d0e2e6c00f8027078e140c4dc8507011a0a0209dc50709de1bf44868aaf117a04741f28f8705d61d4c30540f7870a021452781050e9e092479380f7055a0fa207bc38515d6041457f874f04923c9c1e289af0276083407b81d90caa0eea07bca03060e1b5c37e88bf14b226bc8719119052a03da1f4c085149e04143a782491e4e10dc18e82c304824c341d8c261076d0e160828085149e1d3c1248f2707960f1c30c82ad85ee0bcc51440f7810a293c07b885f129909263b6876715fd04163a78249020a0ab4282838506fe0ec45018b9b078e13e42878513155e29cc48683cf060a2b6c8b88835135e0eb4575437f8a0a0dfa1d8c767020a0ab4282838517360f1c4fd84f90a1e144c5538a6b120a10f41829171106a269c57183ad80f20f944dd4385952a1d9c54642ad855a1d9c3b48abe855b2bdc3b98ac6820b0ab408285150a1e142448684fd158e071c54a8aaf140615ec08e80f5060a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc342088084847f021c11f44119f260cc608283990576217c1ae88df129a3f3c51388f5258225fa186cb7f041f028c0168491092e02148348bdb075a1364367843116120c341988a85137e0afc32b86b30cbe19cc544820f26510cc601684db061a1b3c1e784110dfa22fc52c83310971136e37884df079e136c4f444df8822136e1a684b9858624c41e7893c8923124426c808489230db40168a3f079e28cc1d68084870b048c28f436d805a0db41c284d918710e1655b83cf15020eb461c436d98721e241b2cbdb0dde1bb4218413787fa3932016c137005a0d941b68fe901090db60168137145e297c3c48a6e86cb28bc52f877714f104de0168491057604dc1cc8ef917b61bbc3728520826f12440168a5f14f21dbc7b98a6e805b12e4535802d14de04dc3b68a78826f12e45358137005a29bc3c38a2f05821e7a016c02d14f204147f48a72805b04dc192802d1ee229ca016c4b9086e04dc3a78a6b084a1c941b28a630cba18fc0164137892204dc53784b914d63fa453c87751ee628ba09bc993097229ac019801f09b6298c0828a730f0e1db45178a7907320db409b89e4805b29ac53c8385005a299c3308ebc89b712e453581050eda29cc53c84d98dda2f6a25cc497057e041453986570d6d126e1638371076d12460828a7288632a4453783cf15ad104637686f113e50fa61bd8f1487cb1bc436643878e221b943a44381870e0e0451543bb964628ec5258785148d0d4e1a98f9114750ed651b857b14a50ebe1d787730eda2b0a1d7cf19157d0eb63778bda87171db43c28aca870b0f2c1e3802d0c290dfe08a8838805b10dc00f802d004e10b401883c70436174c341431386260c2c5254085810a041452740f7820a03dc583436583f20d921bcc57d15650dae6aa87331a990d961e583c5177107de29981f6808b011476a435b887241321a9c5ad1fe90d4601e90e686971a8c50043318dc64af2184c3c911590af618282bc848b1bdc12241278eea049a08fc531023d0c0602183d285df11cc6f742c386f61822158c31312dd0ab62db90ca855711b478642a988862922140c053237d08d62089332846711cc3fa42318732348a082c7250209081e23989f881db1f9407641f78d9210c20f9c03f2405053e2098fee827710a480341278d1e4a3208fc44323a1042e08280850576293a082c1050216047c74380a316fd047e08f8511024e041407b814f02760b1c1db81a510be0d741b2895111ea28aa0a7c127020a053c0f982c710be3f3a0f9c14f023e049c248810501ee2e6c4c182c7076e07cc35b8105076e047c093849104ca03420f9c149036a46942df414f823e049c248810501ee2e6c00f80310276260c1cb82c711be0edc1dc81bd038205240a7831504ca254408685b71071053e42f8104827704140518127823e042c08280f702760e6427b814f0ef22a9c0fb8295040e27ec0f9836b143e25147e78511120a0c4c08e88f512ee43042ca865f024e029414282c1176e269c1059026840f053c08f8779040e14444824207829e047c07b810b02761de4082839904620ed419f8b0d040d08c60a781f7020a0ebc7c94207901e329a0a7c1050216047c1038bb704620edc0a780750466099424980d48467047c5cd807509264bea103c105055e042c08280f702760e641dc831513fe0c7c48483b7067e237c018885f06ba252451180f10e160de4405832f120e25ec05892da823f042c08280f7010a10941e583c5003e0f2401383c7023e04ec1cc820714de08c446f83b9063a0c7c61a8909011a01e40a789d31d922b9c96e8d3307ca2944156414f8216041407b813b07320ee418a89ff063e2424042831d186a0bfc1db833f15e60a6410582330fda217c52c814f129108c615d8104840f041408f82bb03ef1de408280f7021604ec1cc83b707720cfc18f8315120a27ec47b88bf06de29644a2814f81e20de209dcb030ef22bea08fc10b020a03dc5cd843707960f1c08f831d0586179c11a82ab07722c0c57789d9072e0e4c09d86d1041e260c515814f05a61bdc503830721ea08c20a7c2c3063a22442f8930c823f0414051814f0216041407b8b0313661b4418881f7140e047c4ec82b1260a0edc18f833f12221bf445f8a5906de0de40788950823f03dc0a7810b137226cc58186d1020a2e6c1058207063e28a418883970726260c51584fb15664c0c08f91151191081e4d9820b003e009c488808d1ed60a5424b80d50caa4bd20fbc105086e10d40f986f52615053e085810501ee2e6c0a78b0305a62b7c4dc89b30da207dc98289d90416081c50386f70a0e04ec48883b9052a3daa103c1dd040e08c62838910840f31b403c8f5a83ef2b7c4d98033003e0c5499592bf140d053e05181048217042c287810b0a0a041407b8b9b078e053c1bf82b505a62a645039171106a13e428989b315de2acc48883030759053e082811986420aec3f7410b820a0f5c085811916fa041419080f7029e1fbc1cc83b504b607dc12985fe83ef2e6c21e877f035f254c54041198a2a14240858119038e27bc3bf89fa82330b24082832101ee042c0a78399076a0cfc21a8425003e00c42b5811302322a0447c80f51bbe2d3481f893882331b743bf8a8d120a153c40780f51022218c27e84b9154d042e08280f7086a109400f80310216046416488db1596) (ReplayFast.packedGroup 6 0x49dc73c40338fee44fa018c1150a160432016c6211012190a013c6651d39007e5cd8027010a0414013802d15fe0f5c00f402d804e007c37d8185005a12545dd850b135e243418882e515b60c3c4638f550a1624341e283c7082e13c403a9149155d00b637d802d004e2dfa016c01f0a0a140c0c2401f85760edc0198027066200cc00f8027005a2dfc08587f0805b0b1c7c287f10309007e15d8033004e00b41cc8435084a007c018916701ee0994050856b13a222ec08a816725be253449088d71262092449c402d8066028c01987f1030a0fe41cc8027086e10d4212801f006219748b380f70ad600b4089811506de2742016c5d9005903de19883b68067009c07b402da4d23ed46ac4027835a009c0c28493092a0eec0199111035a009c0c28493092a00cc1e583c9227a0d9438883bb07321d1c1d986ef16323e2c97340279ee63fa40e18033035a10dc00f8027085a0f1c09a83530926144c28284f9005a0fa441a91710bfe1a0c04681d9027204744c788eb148e28dc52180790cc234d208ec775070224145538ae3023a269a09cca53156624444d98aef0702047603c830b023a0834485907e826b06bc0e181ad0796007c1e48027092a125c3a58213227a00b4122850d09e6060404680eb0272294c56f8911136604d40e38b68827310d421685a10562285c51d8a9d11f226741c680790616047409c87c905d6082c10689c51abe2aea158c777131e23ac1da80791a7509161d7802c841f198473541af80661d341588883038606b421a84250b7a0d4c1078213035e091413580bb057a15b428684f3086a00c40b3842d0b4206fc1608e8f0682137449442bd8ad20b4a122c1ad0066220c3a685bd041e10d4858841119f106be0d680331106083c016835304261d2c3a6899d035e2adc28682450ad223e44f7893901e204d2159c0c71ab10ac601988830e9a0ac41c582bf06a50ac60d6803311061d341588353041e4b9c10982d2856300cc3a685bd035900ce0d680330926125c0c286e50a0a2f6c15883210cb60fa2158c1ad0066124c7b8818480670ac47f482b1035a00cc24a83bb264a3e4a158c1ad0562061424a8364856306b4216820f0cae40b2107c4950579070e38b8430835b070c16182b1041e10b41e381ad0dca10c438086ad1f0a0bcc1598a18835b06b4158834310ed0b0e32b81c3835a0ac40e182bd9ee60d4a0e1c1ad05620d920d6c1ad041e143c1bb85030a220ac400f80310386235408782c306862d1a0e1c1ad041e143c1588315075906b610783c5078e105c1078075035a159c28882b1003e00c4287850309ee044c0e18373076e030c0d141c383862784503877113fd070e018801f0226159c24886e3057a0c4c07a81c30f962964168833f1d810af648889090ee223aa0e1c1c3149623ac51b83072469070e57281c3246a24443b8890883872acc3b88aaa835b083c28882b1068606b4287836c835b083c018801f021a140c0d68dc1078a083c018801f021a140c0d6849b0e2e1c0c21e83430b5a0ac41e3850f092212e415e83411b7636fc39d81c320e2365215eca4b13c2282c47586d5060e0d1c7a482bc897312e452589e1141623ac36a8347120e453c15e44b986822b9425c8771140e290448844b993fe288c37182d1229e241a24dc343056210c41d6c3ad168d124654c8a910ee228ca21ec4350062059c1b3900e88631b944ea434386e23e4a1a0c34112420d0c4ee4341869a0d0449243e5860a3d421d6c65719e50ac6018871107ca083c1e283c7082e022400f83f917763fa41d6811313aa2c6426c87251c2e10f492b843123be3c3c1588a8511fa27cc41d860301ea211c6ed85751af910f626c871107ca275458c8e170062007c1d681130e7a4c947608919035a371a218c031003e044c1e392571d4e3ab46f18dab035a1e4c48c80a11aed0ac670b804923be22745428ad7134223f456786210b920ac41068606875f06bc1d78b08882306141bd8f930862104432d82130e9a220c2b3835288630dec28288330ad21c4447f835288230dec7c981850dca2f6c16982c307d10b4e07b802d05a606bc3b98777087a2c241b986bc87d300b4584843d0eea0b4a1d7c77705a50616019818501ee1bb41e583c50cb617da1b6c95112921dc4494430d84ee010c7d24185841e06140198425085a0db418684990717158c07b430d841e125c019887701ee0c341b6437987fa34721b6c20f030a00cc212842d06da12641e2801f079200c407b8b470dde3e4c26a850706e618021b6c49706da0b1c43b436d892e0db407b8877264a0eda1b6c49701ee444443b430d861a0d961d78b0307162bea186c3cb07920b1c89e83b685830b04565837913050b06160896d0af625a2160c57f0b062a72107c3c7005a39341fd8e54830b00cc07b802d030a00cc16984310ee2126c584418580660b4c218802d0eda10f2019c02d061a0d940198105030900ce019820f06ca2dfa019c365061a083c082808515fe2b6c1cc86d300660ee4983829505822edc4d78507165e204a019c085020a00cc00f831d062a4cac7634365878a0f2438883e506da0d9437785630e920fa426a436586ca0c34107802d087a1e1c218436d86da0d96208836487cb0f2c1e483e488231c44186820f005a0eb421e8b0907321e140d786bb0a3a0dc486c430d89b2)) (q (ReplayFast.packedGroup 6 0x38d46e38145099a172c2d48ba51be504e622a83bf0082414c49987b30f56228473581391cb90d4e31086a108aa24cc04c8981219e1eaa1a3c24b04e2005468e8353068d0d7e0ba8df286a7104c7c18e68868f01440488aad08260b0c70b90530f5a21547348e5d223a112c76e8e6315ea12fc23c8a20810747d4041912a82a305448088df286830cac1968daf1be50cee29e835f261d0cc63518e2684e3390c12583311c4e010c1fd827086630fec92e8224849700b46ac41cd9e2647fa0c6c6250319056e84f8f66801f09cc007402d805a030c112402d9c4e00b40e6847d01a62ab41258e4c801f0cb429681a71f5a1ee43eb87f7001e056a125c38b1c861a8c1d9918a805b389c01682650716393422d80651cba3cdc3dc891f1cd21a849698dd50a923cf2016ce2704960d940168331215239741c58e69089a40d41fc8ae121f217643798e350e661924450885b223a12fc00f8fcd1cc50cc61a383311c9a42a41c08352866307346c68d891b16365c22a83fb0d42121442a891f147100b669b8331071600b47288e2f06823922016c38b1a6e0db41fc8ae11cd600b473443319a6e073419d83af0662394471783418682393a198c1cd075e467c19883b507f60db21dacd371c8e0d0472243af9a6e467c6c68d891b32362c6cb8aa5010647da1b2c24b039a11f406983651c9a007c1d784531f7607346ca83b507f23e0c57090f91cba38d47318e170bb212c426685250b5e371c0be82cb0ab221e44398f130fce3b8442c81e115f20a6488e43b5803e07342298fbb1b2a0ed472e43af803e114c7dd83af077639321e2c4b70ab10eee1c08e5d003e114c7dd83b586220ece7b28852875f07346c68d911b16364c1fd900110aa20f40238d7b04c6361402483d1075b12c41c7c14505010d961b28e4d071601941b683f91f0639ac1c6cfdd1c2d0e2e0e68d9486cb092c1b28e4d06da0e061fd8e4286db268c735433ba33e0cec7244365829a07346c68d991b16098c2408d848497092c713435388aa42d479b4347839a392471f8d911cbe0fec81a424b839a39346f98e5d1b2a09cc79b87b90fae1fdc71a832d04950d0640491f6805b1764016424b862e003e007824a8663362471c83311c590cee71f8d911cc20cc645c87c115490c8e390833a861f14942d7855a844b005468e41cd802a02dc68e418d8fd2484a00ace4d08aa0ffc112803b039a00541878d58802b393411281cd07fe06346ca869d00290c4e3128f10831b02e40c64311a002398a158c5d92385073673481cd044a00ec0c68e4d08aa0ffc1588d59062218bc3538d95133624ec3d58ee1108e20b480d908308ee15f473142b1839a063472682b11ab239ac91d860322ba1aac42443119b2a3cd473540efa41a355203fc03b10aa214c42b883d0f4e0f4c1e8807f03b603ba0b7c16f02a90c2e8108e62839b073473442259c9a0894185845507fe356401b830f8d3a468a185ce17244a0632183cd5900fa39a2175c2091ab10b967f8866c844b063412a8e16839b09740c6ce27044a42a47268f291c9a07340c68d58839b0ffc01b9036831b06347268225039a0b944468855123e39a46ee8ab885cb385c12f8e4d07fe11544468853108e420c42a87f7123e212c11283bf1cd238d43128f3d1de2406436c87290b8641720e6c1cd1c8611f40a4918b10a63b8445c8d94839b11541ff83bf05ca391482d884b10aa214c48f87f7108e189479e8ef12032073484187090db2170c24f42e587fe11f40a485c0858f0eac5f342718d4640da0c6c18d00ea492a0c6c2251c9a0634713803b044e42a4897418d9c4e39341128455077e063400280391cd21a8482d884b10aa247c3fb82c705ca28e480c8f3d1de2404c84285290a4e14ac39885c304e23f82172c7f71b86097c80c8e31210a148c195832d1fd637ca163ce4d20b6215422a83ff077e384c6db891f0d4240d43128a392032361440e8e0d0a560b9470a418da152063432f8455077e44bc446884b10aa397473490190a4e247c80c8f3d1de214a4163418d877e34dc446885510a6247c3fb8ee11cba39a473588b923ca47dc6f9818d04be38d20c6cd851c1a06347fb8323243e3852172c99f1be50b1e3989046844b393416382251c4e3dbc6ac42259c4e0b1c112844b05ca00dc01c8d4915b23502172ce4d08aa0ffc6ac82d18d46468a112ce4d05a2389c726863b058e01841ff8d59044a390a169c037007a353a112d0b91f4e2aa43d5899110ce1b7c42382250bc90b1e72682c705a3389c01d82270d4644ba163c2631c2d0b0e73582c18d36389a08dc17f151d005602f845b007644c43d4848520b2088c114885510a6247c3fb8ee1014e046c1c7878f0396189484286450c861c2c36c85dd10fa0f0400a84a120310afe3628542857b1dec5fa42b188fa3d847264249803e038402c8034848b18ac13a91e9156108761bb82e2843337f457a4213834e11940ba8fbe8257024c2a089ec824741d489b9063046a3b1427a928a81fb064c0478537003e03840298feb02c6372c0e2932d024604ac7d58957021903ee07e800301f5070e9968fa10389054e22781530e863f7a0d7c86101a106b61b8826a830b007c10c821d0069060600f8a4525461d7a09cc579213104d60e0866c823b12c4990410b8b362912082d2771d0103de20490da810b) (ReplayFast.packedGroup 6 0x6a40d5883d0f4e44241e990a7096608a411181db01b9012e72a8e17009602dc00a900d075a35640258015029e019c05e847b0122191482987b30f621eb43f38f1310aa10341778915046613942758df31cc6115c1e28e5d076a131c25485f9034a07044f582f11b8e090476145f980ce02f44da92af050e050437f8520895316b425443c58a5a05d42d79001078a423c6e383cf0bf23b0a330c3f92001191602585ff817a389a1d6c015201a0eb4721847f955a39721d6cd59002a053c2a28df31c86398c980852b08962b542d79186829f012c2ff847b0c5e0054330900d002a019c23d8e431ab2397473185250b5e4b342068dc708fe44d2025ce551b2a1914025814f011e0eec73185b31382030c713808f0776398c10083ad10a6116c254c6a3090d0eb6770827321550b1620689148097116c02583cd0c8a18bc0a78453011e2b2423980691cba40342068e63226a24542d784d709520b142ef82010a8645941d788810cba2164347911c858b16bc0618e270a46099471a86a3223a215443a82c502fa11fc6e342c5878a15641d68dc68097012c5568e428097053c3228e430c5e114c0478ac900960b1433b840712b119de3178453011e2b24025847300d2101c48a8233248a13ac2c842c5a00a457a0a7cd950c8a40346ac8645029e270470b8e63058a37cc71a92e521ee22120a7c14f1b29174e02685d288ff013423f414f8c8a40340a7447f9ffa174a0a7c14f058b096c068414f9c2e19140a78e5d08b611cc034840d226a24547fe84d71ab2414c3d5884d1cc616bc2929165259a371c02685d30401053e32284730c5e053c45886611c7e38b40bf8d4e829f1914239840d226a3ff47218069081a245427284eb08e6112c0288ad51ffe053c27a84ef01d24a2c01a80d1058a101c239862f0cc2067c4a1892b08fe24da330c44b0b56457a322c56d0c3b005474f45e18bb2484a256c4ad0a8612a42f0460b8b5e14944fe911c81f712c407d435584e60cb41aa450b889e142a1aac17706aa485c4154609a2f215d43af89888c0f00841dd4601865a43c485645ff889e14dc1e545f984424cd22fbc15b0012000c79f45f18f0a2e422f3c03b00f517960bf835480f7089c891879100f61eea26ec47b034a02c426e85888923499c6f940ed87561244891407b81da01ea26ac6c90d8213522efd1790bbd12b62a185d5095a00d22efc6cb0a861b142fe421d843a19722eec0e301c2150a2edc0e1031204522e9c09301c200d2145c28b0d0d172697b82bf875e0afc3a445c199ae124c65a45ab812640141a3459fa50e39da2c9ce8b075638822c8c5d5006a15fe25680e88afb33c493b8d628af700f442283d28af302ec6ac457585ee340410f456d886239522b4c6971d79159e3518e7e8acb1eb43fb8efa8ac71cb450a45498f563b8480543db897e0f6a29fc7f9171514a64bc86cc8a4f2ab406a44d389a63fca28ec01b219910b6319842c8a2318ac998450b877604847fd43018bb20c02270c3a5255d137e2da869d210d0fb61f6868681f70b2c0bc80fa89bb1d3c81744dba116460225ccf13097113668b08e768973486432e44a18e66491c4be449f8d3a16cc843449b82fe2222248c7bf04e649f2242c5250b5e226c88e41e18fce0782240c17d1d2111563d18350887f18d4400443d8c6a12f20adc06502b510de03a92fa886b385c55a8d9e886720ec023443187c60052212c477084910b629d8346884b14ec31b8346882f0a5497d44138c620ed2185c53108f20d1a138c7fd1561092e39e92b0844b061c0708dcb070107ee00d903282a30a04509831905c500b6266814521c90056726802d04e2005411281fb03fe104c7c18aad1ab211547348e5d02a2215434e824a82a31eb40a88d071b8d07fe05e8d9483f7005411280bd005a09c46ac81ff1b2a2ab422a8e171cba39a402090530f561ed403283bf039618943c681fb10a107fe112827108262ab4028844b1faa3b7457a84b10de612fc13885e9005a005411281ff0d4e18bc6ac8e5d1b8e1b3492a830b1cc610cc58e42518e82371a0ffcd59017a385c02081ff1b29092e22a910683ff02643d987951c2e350c73541fb8a46035c1df8ee11e36206480d82510a56069419581691be5005600a847d005a034209cc3af0a8500567138139049609c400a8d1d155a07fc0fd8e5d1b8e00fc4ca41fb8826019c3508145099a3d144aa81fb0bb204440b5809b0f66228477841ff84e2005412581391a3a2ab472e8e170082265209cc1390122092c138801503fe343c7148051155a104c4ac8edd1faa388c71284b124aa36e20ffc0151a3a39a41388413155a04e4048824b08963e0c57a86a31c2e414c3d688551cba44741854139849604e40ff84171b0e3bcc715441783fe092c09c8b1f1b2907fe713824b027209c400a8e6b1a3a104c6ca8e6911723e0c3dc91431c2d007e00f81fe8823007c53b4183803e060a1fdc01f21390fa600f8ecc825f007c0974211803e08421e5c01f1b650f2600f8fba878f007c2c943bb803e49621dac01f1f310ece00f8680875f007c389438b803e415a1c0c01f1fcd0db600f8fcc86cb007c7374353803e258a0fec01f03f90d1e00f843e83d3007c0f44035803e00d209cce27068e1a84125801504e234741df8aad082604e470b8e6b0c4239741a9897d007e))) (q (q (ReplayFast.packedGroup 6 0x13ac17e41d19d86087a0a1c143258a31aa0a1c143069e0d2462e414398760d146214131828608e411e82fd00d204c20a1c057040a00bc0e8810d02863f1a140c069049f4abc0684241874a0e8434442298dde3da209ec9f716ee2dcc3be8b788263037c275813d231e04c210fc0d5040f095c01541639ef2058a0edd26d1e62335c3b88c8c83ab3a3c2d9853e82a3015c51e82fd1f8a13ac7e58130824f48749478f2f024e1de4651414f995e1de46564147a1ca44a44e5407b8b5e38c2025d1771f8a2452015ce55002a385c0258d1d00560994015808f08a63ecc317807b204a0c8c025825d0486389c11383b71c6a37cc19683ab17bd03ee390833880f7385c015826500f60052076c8bb07360ce206ec06f24ca13dc1fb407b809601ec68e408583b62f9203dc0fb010a349c03d409f837611cc309867505c901ee015808501ba01ec32a8eec80f700ac04784531f6601ec0378055013e11cc38d862f043617542c8812f01d3101486d40dd9fa6021204fc47309590216015808f08a63ecc03d806f08e6021407680dd037614e48fc86130cea3ff417282f501d2027c21d40ed810a012c103802b011e114c7d9824308e60edc06e81bb082214e48fc86130c1a19d417286cd05b2051c37f832881bb0214103802b076e1a3c025808f08a63ecc03d824308e616fc15f80a125be03749648105029e167a06ed27316ba1e0c5ab40858096081c015845300f618bc042841125be090c11183b701ba176481580a1076e30f45ab40dda5ee1d2437280a116c22d5c3c38b62810b023c2298fb308e618bc2ef85c880f700ac03d845308e618bc2d58eec80f701ec347802b011e114c7d9853d040e012c04280ed029a100401d8151080200ec06e8227226236742da83ab133103b66cf8e891cf2116c02f80ec82a34b1c12740858096081c03d82430056023c2298fb30a7a02140a8816b043e16fc121865702d60edc0ea82271cba09045878550843f01bc23982291ef2443c85784ff09e20a02042c5bf076e02145c08c3d17c90546015808f08a63ecc29e85bf040e012c239821f00de090c29e852301420544114c5410a7a17740298fab08763ff4904421f8056023c2298fb30a7a16fc037804b040e090c2918f79221e42bc27f80a109e20a040a8c2cb258e3ac42d98b5c81f7081c02580d280f7081c01581510bb203ec03d821f0dea1bcc50982290515087e015808f08a63ecc239862f02a214f47bc85cd043e0604341415181f6054403d428b9d123a540be8dd8849f44c46d241518c5e00ac97b808f08a63ecc29e82070096093c37786f102a216fc12183b703aa089c1208567058e3a32120c5b51c6a2f741a68be483ab39fc73b817d1ba101ee317802b011e114c7d9853d029a081c025824103aa1764534828b0c1a3de437a86f314260b4405080851d32115c48b803b1b3e39e46ec805f00f50a2e0a68473051608cc1fc82d1086a39e2168d02b24ee037496441d5848200ac317808f08a63ecc29e820700964bdc0ea8f790de2053412180a116ea159c16886a31cf10b4635180dd9b36037474041d588e618342eb81d505150906015808f08a63ecc29e82070a46012c05082410cb6093c37786f10b7e05441218b750ace16d4165808516b90b2e20085b510822d7493b8dd0849f15043a442418056023c2298fb3014218bc103804b25ee176453482291d2a176411482411ef21bd43798e891cf2284c1138dd905962d4a120c06f221e42bc27884f7010a1542114d02b044749dc713420784ba00aa0efc3a51e81076e603876b181103ee20280fa83531e0c5f340fb889611cc31780930b563e3c32e83dd07b2005c37783f3019f18347bc404584523e3a015ce551c2e012c2b680451a66012c0228cf103b600ac02081df13820114025825b040e03ec02583f91a76181c8cc402b8096090401580ce81f7026407d87aa8057090402081df008a012c353825b041200ac69d8457035103ee67b8d0d21d634ba015c62f13820eec298802b044600a4137914501f617bc2f485290e6e47ca07dc0fb1a1109060ef80450096024410383bb1a76115c02082d11a5501166ac801503be076c10380451382490c12d824107f2266c3d987ab0fce1e54770824f20ee38046ff84d113ce17846da424f9b3e36046ce84d1039618046be424188ae00ec0d4c5b3127501161038045248606a2111c3bb005211cc317844f205e1a1c3aa860d049614a2015c3bb005600a4317844f0cba1cf439b8fb70a5106a64cd87ab1dc206a422d805f014e06941564045a486096c7478223008a3a62111c9c120a61ecc3ca803b1b4e381c0e5860121d9081e31786a7089e024414282071199077e70b82231cb903ee1278d2c808b112c1fc804103963f4c12d899b1bc23a3c3d987af059601143f387c503be176403c80fb07b1088e111804b019906a66cf81a91b4d088e111804b1a39088e00a8d590482076c29285af08ae088c43f88810f5a216468390d51b8e3f4c7214241802a35640ed85b508e60a14353902f119a01047318595036a1674980849121b61eb41fc885509061064780848904b60aec0cf8781171508a622585ab0a823ce2111c6a7050a137446641db809603520d5c4d70b0906a64188405002e00844ac414f8e5e121206ec401077a00ec02f85af2002217442a885700fe) (ReplayFast.packedGroup 6 0x332465c8ccf07fe1b7425d424f85b2071c28985050a1e0fa427c8c53167a332465c9171199e305c03c824e87d3141428783d8837706ec9548c90873b09d42b289c2873700f4200916a869f398c72a839b0d4616cc00a83ad073a0d3a1e2d2cf0eb61c6c1a3434f875a1d4400a83c507361a8c2d9801f07d20d3c2df826507ea0eac6c4827724b6344420692750597216c42988ab109a0b2a1fac295076e327c3b19127218246ec62f8c2304ee35fa1a7c34f253e0eac13b82651b110fa614a801f1b1609dc13283b7187a327c8938c2285170a2c71c43c58736007c35184570b66005450d83c507d20e746ae43c5802a1a8c2d98e47073b06ac93a439b87360e741fa83f7078a007c7158d8704c609c470543f7803e359406884570b6610c424381ab1ac10fd612e839b1ab10f1600f83f4873b0e6c00f86971c561a5c12e8d5c8737007c1e2839b07ee0e741fac3f51c550e762d9801f017a0fd41ce41ab88ea01bc3a884570b6606aa1cec457073a34821fbc39b078a007c72383f58ea2115c2d9801500de11d424381ab90a606ac88f884d04de180c466858b07ed0e6e1e2801f07360b0c22b85b3003e02f41ce91a0878b0ed41e284570b660fa624388550f5a42e21e2c3b5012a03442d98457090e21543d6905304ae383a1dac69707590e6e34b839a8763336c7f6890f05b207521d6c01f1cd5091634c846304890e862b288a6835711d403786970b66118c3a8885b10a6447c455884d0c062ac41fb841f03550e7620089468737007c74e43498c560d2489f42718c5609f41388d42869f336c7f68c8c869b3b8c4cd43498ffa19aa11cc72f04710cee596807917d90b0e161833b1cf90d1666d8bc50b0633320edd26d03b60d143c4877719d10d160ed926d193e1dbc64d433b8d323aba19bc44f087214d429991210cb90c1665a8cb90eca32da172cc7d0f0632da07dc0fb066e0b86049834685b31d843ad82f10d821c0216bc42f253904be00d812e83a31dfc0e841bb8f0206ea06ec47501b9092e227824a8493024c12442d189924852165c46307e90b1e2278fa8857f1a644de424f860a26ea11ec6fb25d501ee747807b1d1508e60bf8f00840f13047c441d38d861b1c3a4401f8ada007c72641b18a3a428a0a1c6c30e0104be255802a810f32c46578765195900ae09784ec803f007c8068238803f007c10383b10055007e1038f430c5e00ac23981d3010e270411c82070362113c0348a55159214d429991210cba08f4191868f04c629ec2918f57081a200489a89150cea135c46681a5003e08840fa86f909f2093c0a182bf0b26354c7108a351c790afe2d98e251aae39041d58a34849f3a2c2c38e8e803f18bc043844f0cba11cc11c840d226a19d4015826300d2013c4e090811e8a007c37c423d84c6034211cc02b040e098c06a421f9c8208046c541ef97962f243b28bc683db01a4206823322a907ae0da833a8113335c0448cd88363098401541af8a72261a0b1c77f057d021e0158261010d050623990c6813f28c43b4877b18350236046809f17521e245c7409f8f1617c2046cb9f173a1e1c5c5408b99b633643b58c8c810f00ac13180870caa087c0158087040e18bc0688091049e0234119814101150236206821e811701a4027808d122a07b409791d881131d9466d404b8466012a043c09f0cae022c043809f043e01a404489150a0213ec23991350ce6068c10385c5076e07aa04fc08b043e081c044862f0466034412781408117027c32b81b1040e087c0688069011624542399135005608f4317824f2119027e04381a3013d03960948034803f00ac0f780d1035e02441f4801e813f021c04f82e10361027e015821f01ca021c1038473076e1714068823902c608f404591350cea19cc04f81af0b7e24bc0d98e8b216e454a11cc0d108e600ac0b1823d011608e453f92d52269058e034802b009e058a15fc7850f163282140ccbb0f0a32da0d8c02b043e013c034816281cb087c034802b009e021c10381a301a206c431780e5049f11cc12091c883d307a45c78b61052e2dba0f4c1e905360a645ab41e996a20a745b541b183ea058e206808c81cb00ac32e8427085611cc0e980e5081a01a47e890db025207a2072c1b1117603b434486830d8202c40b1851d01ca3b3a0d8c16502ce06c48ec851c83d704c48a9401f8122196400f857f0795075699781d519ba1e1c64841d58f021dfc3bc8c8e83a31e2c3b98ca483771d9c3bf8c92836727dc5b88b79068a2dca0a8ca31173230120a3c3a5030104c697e92ef175d0406267811081bf06cc957408781be00ac10f8131040e0b7c02b8ec303d601a40688087012206ec01a85bf0202233a09ecce1239e33743b58c8e81bf087c098802b05ae081c09e847301a206bc048828701be054209ec02b05ae3b0c11c808b009504c610f820702620a040988207027a067c0d980d0827b04c4103821f03a23b0c01581d300ae051c458839d074a0edc068808b010e06ec86d81110b7e13cc32b813d03aa3a2a0a3c39d01c2093c2678114826300ac02b821f00d204c40cf809301c2174c51e8147020e0afc7618eff23b10afe0e8802b043e18bc098819f0126493432c8ac8849f03847bc816683a3087c03482070c5e11cc0e88241049d0a2e1d58c8c83a300ac10f806903a208e411e808b122a)) (q (ReplayFast.packedGroup 6 0x4400a847d003e1014887832906d63ad422484c513ce2a4c7fc915b04d90dae23e801f080a443c23d80911cba112426289e7152614dc2ec8ff920e615cc30f816b152e1ecc450869d0c850ca620290db09d6135c14288cd034a11ec03783f31a4e11f400f81c105e20ca472f84c513ce2b04549814b15fa14842d68e651be6372422b88d286530a14466840521b613ac69381c105e2069423d806f07e611f400f8e5d098a279c5608a9302962bf429085ad1be60ca420c845710423712194c99b0f5a215434e848684f31d044b540cd819a390a127c5b721dd033600a90b30122004423a8e5d049e349c1948279006e11241b58ac115a210144f384c5019a016c93290db15fa17344668f2109d63fe417982f7247a0704290915b0b5a36a42b4917e86d7116475d432988ea02446bb827995a210144f384c5095e17bc952424f9cba356473589e70bb2093a066c4050199093e910899a825717a42f784c50896415480140dd840229c2008c0111a5600441ff80dd002239e206ec01108fa09e4048806f08ea037400f840521b613ac27283292496113402a8ae121f2093c58285f5211213bc09584a703e307c401a4329880a11f492280d481bb11f406e832882ef05dc6f9432988ea01bc048840501aa015492280e481bb349c2a2847d1fc6492c1948a010d6216fc202926521b62b8487c8cab1d8a037419cc07918050ca69258055089a11d420282b1031a2b82187c6c315d909e600889b084931cc41e040839a0e3412008c0111a3901ce58285f50255001e88e88550f5a001a022c62b262d0036770827d001a3fda008c073071a02e47218073071a00540088083008901ee13c830e80b31c7c256404584b639a2008c4590a8a11f402286210d2610146939265065201642e28011221a483403d8037115d004642a88530f5a004202cc40521b613ac9328d270cbe016426683df0492070417b8f208493101423a806f0cbe17ec12443298c061a4c466826f0cce22ac42d82e9a23a398a008c1a50a8a2a5c008836b1be612148e940458cbe0ce42768e69080a436c27592651a4e11d40488545008a070417b86170ba21b2c7c74045880a3e0c23a844b21b61394932806f012206341ec84cb211213d479282e9008a184453f82b705760ca20c6c44b0bde0632276c2a711990ce620290db09d64994693865f00b213341ef85cd0672458c0e082f70c2d0ce620292650cbe016426683df0b9a41ec46640fb86721c7c07d438d9b2a42cc12a805f07190f6e78184af056310141ed418d9f4616aa039ce6b1c8601cc1588015031a02e46ac418d9a4e398c01b828509ba414c683818d1c2d0ac6158847d003e437a158c2850562266c26e8d2708fa007c75c44dd8b5e115c3d587ad109a215433081e0856310c4158430f88ae16bc8b242b188fa13b2039ce4300e642ca0c6c4051b8e094c2668625013238d42d487b30e660ac2039c18d1b2a01cc187801480e700540b880d917461374733840510622b841f780731e41137606c817117460054731840521f22b84226808f07de109493f418d831a1372276c01f1d4d137673584d188fa131e00f8e68897736b400f8daa831b06346f942258a7a08920c6c4bb04aa00540c6830f889a3ffc6e3418d802a05f40c687330c4a0c3a0c6c44d0e66101457090f90bb2132c25f818d06da386a187c40515c21764323889f1e260c3c73144bb84b238d21e1c01f1d350f06393914b07860f0441443b181be0ec2256c721068d0fde1fb8892895707ec08644a9a03a3cfa087c5430bba129408744a182fe026c3d987b111423c4c0bf91f124521282229c45708a5018e031809889130f3c81c44838d6e007c35a40638f66018c3d5441f9e3a414a1fac27307e3106420f88b2859709dc16541f382f61cac68381f30f62107c91840e587e217ec07242dd80920fd2080c2dd0201114e22d887087d309dc233862b0aca22cc3dc83e8887710c402a8ad11cf50b1603482c4886b18948b640078c4a001c04c43ff886239ea08dc5250b5e046a031c80711563b8403141eda3b207b2053c201014d0fde6e591690b950fd62f191d5203d002e49188990016478a1f4c0011e0d0ed693b92f118150ec67e585ca8057148428f84a300550e462d78eb4800f001c26d434f88e603b20f0d0db2402233208dc17f224a046a07ac7b301ea078208bc133022d0b0e232824c825f00bc097428b880a093e57090f924ca17346fb41fd80d213d409481fd2515037627784f5166103364f38f2324c9018e34a862104ee119c45188031e0e17ac45c9017228219a4106911300c60e4479940679caa093c1a78067076a196c02a92ff0a062b82033c01f01ba03342d983b10ea2019c132828a80cf007c2d980dd07621d44127890f019a0d3c06a80d100ce0b0c145c3b7051638aa161c2c306e2076a161c74b1ee20c9c471424f803e16cc06e83ad0ea20ec4066834f08960fa4161808f076e16fc262824f024e0f14050904a87d309941dac01f0b6603741d6875107620334161c34f0a4e16fa127c5050a1e43e206ec0cd003e0b0a066c5b3003e0ed41d68751076216fc066834f0cb6279c00a40cd869e16fc556844b003e093c3b092cf05ee197412e8f21019a037400a424f869e112c00f8ceb049e0aec093424f879a071c28985050a1e13e41278c53167a) (q (ReplayFast.packedGroup 6 0x1c0088d5901860cc2003c0bd00fe35640038035077a116c70b802d04ba389a01ac00d04ca11f400f8e251c2a399c74781cb057d001e006847d003e001c7238e0f04e23902016c47d075a00367348011001a11f492b8d95002a00b400680430022403424f8e62805b02f40068d59002211f492b80551b2a389c73185b325a5003e0078df2801b390c003c00d08fa007c7348011001a014400a840700d2245426b804101ca02f434e8007016e1284016807b034a13ac8e481ec805b02440348407122a014474784eb03da4abc06f81a51be614ac3e7882101ae371401a82db0059001e05e869d01ca02dc00390530f5a21541744007800e385203dc07b2239039600891b1008102f6008900d002901ce1268e22808300440208015017a01a4203800d122a494c047807315c243e492281fc817b0034008847313161834203847d0082007c0288219089a0342020c00d09a201040ff8010808302f412980b700fe385c02084de817b01fc00a80b71c6a004408d9206816f11fc008400d80222ab4006801480ab030c008400d9cba02f4008805108fa015404a800d01ca0342006c055017a063c0068e651c5239b41c880ee80ab004402880b701ca39ac05e82c1002202dc05e847d080e112c57a81ab031e00340f086550cb60a3c0f380550aa630aa02ac27700a9079e6c38fe322f5078605b80112572063c258860b1cc502de05e818f001a00442038e651ab638a47368391016e1a6c93a82cb1b2d06ae008840708962bd495c80690a0e13bc953898c81df49d42b28854817b39ac03f8011017a063c22980ef1eae36540228e1681df0034734407f8022030c6ac400d80fe063c22980ef08fa003434e8fe3090e215443a891f01a2388c008840721f212c40d58ee51d0506ae008840715c21764320400d9cba00347354173a0a61ecc3ca88a10f5618940e59315210a4074323827b0491003603f818f001a05cc2d78ef31b250036008818f00fe030c229920d221a214c6ab800d1a7d05ce0088069080e483c2ec8173056e26320b9c069080e37b203fc0ef0c76004405e818f069601fc7158011017a11f47f1848703563892077c0ef052a11f4068818f01de114c008840715c2176413f910a81df004405b818f0d4203bc22c91bd02e63aca077c011080e063c05b80ef00fa063c0088407016e03bc73086a100fa05ce0038e6681df499430186a102e635cc07781e7221905ce93286030d42483484b885b115646e484b8853109a21543fb86a11aea189426d817303c1063e806801082e709bc968400b84e6002c77841298c4a37c2079c72523b50046008801480fb0e840b9405584ea12ea008c18f046e03cc02a828500de024403e801104da0a2c158840500e6491457090db025207c2158c44d00aa01bc23a8091052a11f435883c5080a0ac4570926521f22c14790908904be0ebc60f812685170a1411b828b01e50ab68f783b2850b08dc23e801f01e60154072c40521b613947e9844b00de11d404880e507b909b66938236831f01f40c78010846f01f4721417388b21a6c11b926080fb34740b9847d082e01f212ec27523da0d242c08fc8846f0fe4931926483cf464c42d417382e63472079c9a501e5045e2e38cf48103089c81481170101063e14a89b082e705cc23e83ac82e701f401e84010c760ef422c869b21a20e6c578885510b622ac3fb913f0dbe18ac0b9849d084105ce13a8627084219ac334870d0b86206a079c07d1a3902e60b98d0c80fb01f4713407f88b2115c741407d80fa02e403f40e784963e8a066d1df0c9101fe008807f08fa007c7358d59007a100422c8697234501fe183801080fb3654066825d01ce033403e801104b2095473481e71b8e017c228803d08020ef40798e170a6e063c03f85e3219216b42b887250c4a22720f3c45b007a10041e680fd03ce277c3dc883d25e20f4a079c45b007a10046f981e70f6e277c3dc883d07a23c3c079826c83cf08044e38e6510863852073c07d019a114404780e7071a00542db8531157a19ec0f3824e81cf039c00a41579092420a03ec07d0172365423e8157003e39a4008807d04aa116c01e840123be1a748b541579b2a004403e8e5d02ae11f49918e6882af39ac22d803d08020ef43498add238a2bc442a854b123e488a03ec011055a35641758157080211f400f820900fa00540378f6d050a00f41e68dc91cca252c26e92f10c7a124411b83b11c6d055e23e82ad0022007c6ac843100fa3a9c23e8011055a35641758401003e0824142807d007a0f3446681a5036a21ac2488fb50f561f546f992f102ae094c70442eb80fa0ca2156c0cd0022356472e8e6b080200f422c82eb055a0c4442a83bd107a0f442a68f9485d70054037918908b237cc315927a855b100422c83bd0c7a1e643d587ad10aa43542a38f96819b004420082ea802300440668e7880230ab4066801081cb063407242ad819a492a008c43b0022033473f40e781ce0ab2066c0cd1a390e36228808f071610942db863510022b321b5d1dd01510ca623e801f1d6901ce02a844d080a0ac40398ae0819b005406680110652390a073c18f01ce114423884e70b6e410c4ed900902750ab6228808f08e2139c29882ad049e0d1c47483a5118a06f417d85d0865301545688e5c84db36dc0aa8e14819b390c06690b31ab2) (ReplayFast.packedGroup 6 0x3462159c2a1003e1114236827f0c5e0a2c2d682b301920b841a7c4b71602341c0bd85d909721ec2170c3e307910ace68c92cd0a460b8468542a1803e1114236827f0c5e440c1c683f90e8220b48a34279882a102468a4259819233ba12ac3572206105468a4253809e114400f424f818a34720f6c4770542093c21c8278809f390c0278e68832f0ff4753414b88ee0ff4200404f9b8e065c027814b04aa025403a80a503da15145808f6d23be0fe41fe8e4d019643ec038802309ce16ec23b86a914a2109c2148329054a05042d088e904a61d540d1834f169d07b604a8075014a032c05282c31cb9065e027814b012a029477b414b84aa01542dd804f00ea02940cb81ed0812008422382b32135008620490fb00e200841f7860d09ce16ec14184250ce619bc2d29043061223a4366814b0a321ba428f41ed88ee0f04726419783da16ec23b8e4d1cba3564221838b011e031c12c84250c6a389c40088cb032e47320f6c1ed1cb90f061fe80471076211c1f384d708c2017c1de8625212509566e382551cc50efe94c845484ab09541df83d51cb90efe02a8255009e356472e80c70737017c48e8e26860f0ff41df843284ab013c12a805500ea025405280cb058711b4354820907f2440a12ac055009e09541838e6308ca110c236805f0b7a0b0c6f9852d1ba90c1e14a8075014a032a12cc2c31be5095612a80551c4e031c35483571aa1095612a82b31c4d0956027802d001a0ff412a80411086096407742c3871a2b3431b843e809f013c68e42a18b7611b488283f9049d09e61fc882c809f015413c804f01920daa127c5bb08da29442138429049d09e65ad8054849f01942308ee1108e406c57c81a504de0fb2126c38d032210f2027c24d1a26093469e8453049e0934027862d04f2477c1508cfd19fe0b0c85c42a1a3be0a845808d2920a60b0e73887b285432c046924279849a33ec126845300aa013c12782790bc62c0421d42799a4a477c580424f80aa093422980a5012a11cc204839b220509367218e69009e114c02a8dc723be09345808e5c849b477c89b840b08e6110c881868f0cde0c1c13c404f889a114c22b804f1a6234f4695824d03da34e468284b703e71a7c0f9424d858634aa0f6c40921f600842218357049e14c41a9404f88a611340278e9b1c3a40341c0404f88ae114c226824d1b9238a41e0907509d640340219137009e110c1ab868f0cea19bc33981ed060e1d0431e87b3100e02940df827307e20a841d483a7065642b46f9424d9c4e403412684651cc5115e229844d012a4942229c05508a32d6c68e444d80aa032468e443b8d5211cc20491031a7110c60e5901483e3007c236844504fe18bc4c485750301074e00f846d04fe18bc0f8825b03a64aec4ad8f408647188c191834688571ccc19680a1170d0e2e047845107150bae312827305d50efe23083bf1032187c41644218d8a48ba20cc4971809105e3958f00880f18944c04401a20a10e494c43ff88860e2a161c2c31a750fde0e5903d204640521f9ce131c922a7c71143df9a3a385c7348e2720d600ec93b91c687b317dc6f943cb9cbe388c58f8e488793388c5908e48878339747348e27217218943d988a11be10ec655a8e14875b48146e481551cc90e868758f3e87371aa406543919c963ebc6df438d812614dc1a34381858639021b5ce691c9a2c7c7134363803e111413f862f06f619721a5c6ed0b9a17f209cc139068d095e4c485751e8107c600f846d088a09fc31782570c1219720e1c9890ebe0afc17b8d0082a714dc049834709a6054a076c62f003e1114049846d068e1504142827f01c2061c07681c28157119413f8ee1109a02ac2c4826f0e9e07c20e1d1b70482070a1a4c62f003e11b413d9062866b07a424b8b8b16da0a5c5ae4331812623640cf892686531d642148427085611b41fd848d0482169a175c4650a5a4bcc788418b85d6062a188c805053d0b8e1ae8b4a822b045491582e2860f024c234418b888611b40498537031603844d68daf1b960e0419a9169098604441b18fde85d716e4221846d01260baa112c47704490bae21285370126130c9404117822e344a031cdbd1a9e00fc03142e9892e2eca16bc4b105510016714800188ce09f488b800500020daa022c0451c2d0b2e599849716710b065828a4c810300ec04042af83120fda053c465014d01162338044851b0abc14640678aee019a15fc43905ad07c60f8902e83ff07fc7d9412f805204ba158c605003d0aae060801e851f07fc1e5428b8556007a142c1ff079109fe352801e84f7112c2d54271875e1d12136c3e91c3d0976213849880c739140318e1c84933cd470b4237840201ea10ccf351a3907fe222801e83e311b400f41e785f6185c85241e1984e2f5414e8c208357240c1e28b3c831f16e448040118022168a003c0070b25046e00391ae81df001c74540e5800e396205ec0071cad02de0038e3c80ff001c6e0407d800e394a03dc0071d5501560038e5480a3001c68b4041800e3842016c0071add00560038da28023318c2d0400d9c42001e23e800d003e39ac003802d002201f400a4011802217fc003402d802246c4003cd95001a11f41d6802d000e00d61f48e26800f001c12b800c805b029403f847d01a2003413180079c2e001c22d800d08fa007c0228e6a800f))))) (q (q (q (ReplayFast.packedGroup 6 0x2292056c0ad0d1e09fc0a280431cd2026472e87b30f562284770901b1cc641ac100887b019a172c71a40ad882a051402684c90b7a484478281c7025e044a053ce4302ce04b400f8445001e025405280a70b7609e495b40a7814e04b40078167012a011c05280ad0196074c09640ad803e11b4222815304aa017c1298ee10781029e096800f014e007c22285bb256e0fe405640a782ce04b40078095014a029c056881507fa074c69540ad803e11b4317852e814f059c096862f003e11b4222800f012a011c05280ad02a6029c3d582530c7a02e46884167825a003c02381671c76007c20a828b0b5a1114528846d01920b5c0238145009a18bc0078e3f1c8214940c38093009e0d1c61e8e2d057e1cbc0554187822a0f620b3c01f082a1114528846d05ae059c72490b90f56392c43d8f811c5e013c6f94167803e03245908e268297029404a80ca825b003c1b5800f0242390c052820906f23932090c0c900a904561af8e3e814f3b840329299014e346a087c33304820582071d13d05a1003e0078e428143132408f405381c2015c0c482db0b96460c15780310a0e0972007c047014a003c23b80e30c5e007c13f8285088a16ec038849907f21054087891b01960eec029826504c6048402f803d1c4e49dc85387a50f461f5c41e814b1d4215ec1e885d909624bdc050811501ae380c18b8e2e8243007c222847704fe16ec24c84151a39043e071801f088a003c2dd847704fe12641428047018e043c12d819f11620aec04685090a2a071c088410f8992142a071c00f0186356407e80e31c4e39a493b803d23be0fdc70b40e3811e043c223804701c61e8423b825f064604847488e291d6a0d546f941218e9a4b7c72e8df3085638d2087c43701fb093c02a40e3888e28340c380e10a7a0d941128167136e0d842678a1281873564063805480e316ec204828321f60ca42138071037a0a92024c53d0b76283423b840909ce06dc1f785a123221834504400f808e0294007803d0092007c13f846d1ab20d3c02982650186038c26481930b7a440c131856f022a0fe406b80fd0762389207ecdf300ea11941008bb120820d042cf40e384c618bc00f844508da023c1a3826500a609fc2ef92f70272038c26080a1022903b615382b08093003c6ac80491cd2398c6f9805f077a0c4a024c047014a03f402a80c71cc639a41cd8e5c8083062421c88931b9607148b4812d0202081c4db400f808e0294020801f0092031c13280c5001e030e132805304c603b2007cd1b1a1e003c68840498082012467840ad84b60662024c01f088a11b413f862f008e029420a804d028a0b5c14580c90b5a352c6ab8d550a4a01241db8d4d0e5e0eac1988347057e02ac0df88b1033e08045a440ab803e18bc13f844501c21504087816b0ab621e441780c28093355c00f846d04fe0b5c6aa8525082a03246a5828b0b5a0514026804f1be6080405587e310e601240b5855909620dd406b82732141012600f846d04fe0b5c0a2804d082a111431780ad0cba09842ec80491a91030e1ac82c90226133c41980c31ef1043e2a080e11f563de43a480c38b9a1972024c1cb266a01240f28221059212aa056c1210e72043c1a3404f828a013400f846d0c5e09fc222809301c206242e5834705aa3eac08682bf1ef2173410e404188a2030c052802d009e034c05e8041046e0ef4006807b1be61194296862504e6373c6c787b90159010605e8047071e12c40a283bd001a01ec03e869f08ca149402080ef0e663f02020c5cb05ba0102061c0a5008e01540c583bd0186031c0628d1f1a36343c1758df28187029402380550316030c06580a5037e16f42648415009a051487481c72186044c1db81fb0e96356c6a58df31aae35340d3872d177d066616b80ca8187096402a404f81860142023ce43009e011c0e68199003e1114236827f0c5e16ec14181ed04a64a646ed42538f56266a0f6c01f0b76111413f82831bb618bc00f827f007a111452883f90b76094c23681ed05c20a4441d81331a8a023c1a3859707a20f4c25885d90a361974132838684a70e2c6a04199809e07340238199050a1d0431e862f003e11b413f87ab253211142dd8a5105060fe47b682531c91066602781cd008e007c2dd844504fe0a0c03a846d0c5e02940cc80cb12360e2c1a385231c9a09fc00f846d060e39720ccc01f0b76111413f8283050a11b406381991aaa37cc6a8852b060d066600f80c7088a0a1431783ff04b60664090818e84f30fe410480ca839b371c02383bf009e0a8404a8075014a032c13f801f088a0b1c14185ad04f21d046f9863d1dbe1ec40e68e5a84f318bc00f846d088a024c1a3852304f23972163c38d1c960b1c724438d814a3c2a150c01f088a11b413f862f071a0d5c1508ea51dbe380a1e0c0a71c950efe023804f1ab20d3c1de8e2704c6385c731805f08ca179a1a7c0c7003d0b8600f846d04fe18bc1df4047808e371a16bc41522050b1e2928279896e3db413c9090856716b414542798b5a0fe41454253812a455c1fc82c70f32066416b4047809e007c222827f04a616ec5288283082a345400f844504fe294420a83f903da20ec0238d19003e18bc1c588a919dd094e027801f088a11b413f862f04a60acc12a8279051616b41a78e5c8567094c02782a1003e0acc1fc84151eda) (ReplayFast.packedGroup 6 0xe60628aad1aa900a605280090052034a004c00f00060154220840f0d522942001c039012a003c02a928300060294004804924d100260078055250600e4001840f08da1aa4881919c800700e404a800f00aa4a0c20780a5008201240018dc51c4a396c01f80970f6622840a59063046a00242ec84b11ce6013c1598e648013418c1a485d91ce63992001c039001e0154941800900a601340528053037e003c02a9283007202540208049033608044898df30012011c001839080a700e405280950082032c004800f00aa00e4020928320c608d41a485d90962149402992cb1b91014e029884f1b71014e29292ca80131194052800f00aa00e404a804100924a0c6e1803f013a1eac0048df30196010401c80a5001e0254024834900e6397a027c03f212214ac1fa8df8808f08d426590632506103c220846d058a44d411984ef03fa223c14140418072003c02a9283081e110423680c90d5212642d68041008e37cc295804d1b8a346c01f82391e023a3c395825b075901366f984650402002476587ab0105011e7318039008201540078441081e11b435484990b5a03249418525009a013c01b80970f623c4c2ac84b12642011c734404f88da33ec034811d21210136292800f088211b435484990b5a03240268037082d013667d803f082d010602a800f0d52103c23691031cb900e600780552506103c02680c300822a0c87c8ae1018a12c425f85d9007237cc027817702e237146dc8dbb109e09946e4404f9cb6370c7118d1902de41dc71887b904ca097c3fb8e5f0862384a01cc00f21f212c40628ae108da39740c680391cca01a4038805f08ca014a01cc5d9009e37147128d1b02fa00e4747825f020a0fdc70a405f89023722029c05f04ca097c6e48e1904e649242f381cb0f7210749134041818601340078055014a355c020804a809b030c0268e63001e015494180531be6103c54180c5012608040538873014a06fc87c84b10b623b942af872f015602b444582650486167c0ce8b44815b05546e440ab9a3e099468840a79dc21f54774907719f5024e72d8dc302aa3462029c00f00aa103c87c84cb097e2b84541808f088211b472e80531c4a26dc0c683471cca148c395869f11f5014e007805500a6103c87c84bf15c211b40c68e6880e306347144069808e347a029c00f081e2a0c72e8ae10bb24b5c43c88a11ce6389a027c84f1c4d01360078055250602946ab8d4108ca01340df8df30402036447087d90faa1ef4439907719de418c11a8aad096235540cd8ee50b621f6c4898d5b09ae0b140f8404d801e01540618d57014a010602080cb1aaa352c831823506921764258884f1ab5012e941883900932ab406540478c5e09ea020c46d0ca500a60078aad00f9003e7218029001e025405280cb014a011c0078095014e013402480430d520d5c02080531cba12443d58ee101ba398a020c047014e0134052800f012a0124354804f0812014c03480411cd21114076874f012607fc2a0828b0b5a18bc292846500860ef41f182bf0c06183417389611ef229844cd834d0d9e05ac3d987ab1e02423c42692330e4a1c1c25985850cba23c42ec8869039e21f2020c093014a025402486a908123ae414581ff0b5a148c02180a5008208e4747404181c2024c119847303120104087804b1f9606041a38101019e1a0a034c0a7009a1aa41ab8e5c80a7011c053804d014a003c04a8049009e102402180290876347c68d828b0a4a16b411c825b1a210126204909b0d520124038404f80520294007809501960134007804300520294161804f1be6014c02f8e5d0426398a029c043077a346419e8d1b1a161194254404f814a003c02682c30d52029c2398043077a011c72e8e6308ca14940278e3502fe12a2027ce630a4a11940a680a5067e014c8ef81731c2d012e214842701c211cc0c48893021e4cb4025404d801e029491f8029814e003c04a8047014a40340268145081a0b14272804f017201a410f81bf078603240558357022a391401483b7033e30f45a440ab84fe3a6a034c0b9009e029c023840d046611cc89a82ef00d20514026900d01263f0c2e980b7015a03247228e1d1c7e3904716828b03fe14942d6872f075602aa05cc0a7001e013c80680b701920e0470e40ad828a172c0eb404f808e029c806800f008602b402780b91cba124409787aa8053111414584ef01ae00a41ba40d784fe18bc239813903fe19742a1826122f102e62638043058a1394177900d06ae02e413f8e911bea37cc1d08e64817316f4071404f814e011c00780ad201a02e485c87b11e2639a40278e63093638d205ccfc31cb902b60538047001e02b405c80d7025a42e43d5900d1cba04be6f98f811cc504b685c87b30f2a01a42e981c92029035e0568e268173029404a80d1058a13947618473081a44d41778145009a403426483571f8616f487486750ce606fc07181c70e960c941db925f022628940a090b902d6035c29183a70f560cac3ea81591be502b60538047056e3b0a053c0ad1d26003c05680a704fe3a6c05c8b1f0d5239e2001c17500ca084c001815a817302dc056ce4d014e0154056800f0d52052a056c0a700aa003c02380ad008e003c347827f0d52029405c8b211d0a010c73f80cd8e56101a05cc5bb082a13247e18fe5023e48447b886e511d2)) (q (ReplayFast.packedGroup 6 0x37e0ea816301be1e0c3bd8c9a81bf058c64e878919cd022e0dd808a81bb00cc23d80d10e2218dc34440c1818200ca06ccb67174e07745bd40c58be6090a05fcb37166a1dac593405f8d3e190a021c091006614f40da8479088616e489d83ff2076221c1d986352356031406f4003806615dc2a280430182000a021c11b0027024402f40038066024422180730c3e16e423c85310242048c05f8d1d007a026c009804309623f94154872502d6014426b80031c56352c714869112e9000e01980bf1a3a446c0018d5b1c9e03747364003855205ac7f287251cd6000c6ac40138992004a021c0332236010c019911b1ab200cc01e8df313361ebc43387c507f20ff49448e511b7e37ac34780d901c201e407c40439a96387c6dc874107fa1e62009c033088601cc30f8fe5023e0aa43928e391a9a3a4473b816b0086004a097c033017e3472096d11b0065048e19f81228257026c6ac4123813609aa090c0331cba398c08d8579012200cc1dd92710059046e02a8091012a37cc1dd811b024242e43d9882f1cd24b9471a832d0ac5048601980c11c4d047605f80328237024401985310b720ffc31a8443082212f41bd8052822f0a54134411594da2a6c1a84091812200ca087c42f0872070a086c127129e0602082c29717e10406360863881fb05a4011917281f71254048910f24ca436c83e866f119a16641fd40f38eca2cd2077c495092e32c2047c08f0b8103b61d787fa81c70244237834680a716f402940e184ea038206dc22b01b60e0a070c5650621037e15484a30275017e125844308d614c41a3805f0825037622f83fd0aca055a06bc03d07fa46541f58a8b07a20f4c10684b481a718948da40d18dca1d12067c6190d09026604c87830eee3072065c5e91e46079c30b88cd05ee09ec0e040c98c5e09fc23780910896103c0f8865d264212fc09c401b88964c4c13f844b0c5e197406f82ab013a006c02d826706c60d9c7a0816101620ac2063d0b90f2e1ebc21c883f06021972062c19101f5030e2de84c50256100a05cc46f012212341e240ad9756217c64e40ab88ba12a2054c4050bd20f6c801400188f211ac00040a787460602023c0471679029660b8c130eca305204ec055013702ec019409997da1da45f540979cea359c32e40938d8a4782047c495092e32b2041c27f209101fe0c4811080fb2c2c5ca807916c101ce048830a802b1a7c203400180020052038c023002e0432024c1b51185011e59d8765167100ce6ca80018002011c024827700661a54310846701fa351c3dc87bf123e201c45591ea80a301441a34069887218c4319864d243501960cb8e9a80c735ac1fe8d6c80bf07dc184405390020082028c35b0b42013629d8719068d012e72683fd1c8500ce01980479c4e01540638000806700cc00082631cd100ce70b8049008e351c01987b8808f347400080c500a90116274838513e100ee34c91c0800300046ac40398c4200ea007c3fd07a50006000804a8007026c76c90948003000c01c80e5008a011c007823b00720004761807e808f011c032804d00a2119c01c800100fe37cc0a2827d0b9603bc08d8f4701510136007823b0072013476180530a56187445b905080a700e403e805180722ab42e380b6809b00e4000807e807303240074035888a11ac21686cc801f00d401c83cd001e39aa01cc095014a0344000804f009a4a0c1f48038809f36e49418e1c809b00046e3404b80960124233827d1169012e028804b079a01240528116809734c4000928319f501260018e6a8003000c000804b1cd5000602a8001009239ac721888b0246086470b40498b8e39aa01fc1ab000b01e460b4001800639ac00080a51c9a00147218f0b0099001602a80051cba00049508248800b00048968d06800300140018d21007e000468f403f800a3454024803f01d6096c7dc8fbd0006402c69040498006348404a80a51a1e0c3445c8d130f7201243d68d071a31001602a800520c6003c7358055000a418c090804d9c4e39341868e42809700047344021888615aa002c04700060484025804d0bb2000c025804f00aa0014029830d1c4616f401085490c79014e02a803f01d6025471f8e1d0b7a22e43dc87ad013a239c0bc91611c59013e5808d071c8e3d7c70e4005809603ac04a804f00c60c34002404f800601367158b211c8d012e55680031cba05ec68387ab1dc2402c7a58e2a808f000c7288055019209b2020c441081e294200cc40f003100ee3488ab08073000c74e4019a2ae14c422184c52542431453a8ffb00321bb42e783fa8053110c23591570a623fec1a3868f01e500863a0817909b1004e34a89748017089c01d87a70fca078c8144009806e118c2928f9b0132004c7754003801e02940018009001602540108441081e4a0c2dd80492136032c57a828b046a176425884bf09960db402580291c3e393c6df81f31c9100a60148f4b1c5100a66f983cb0a5600a404d87b3114239ca014cdb91a0e1cac2ae402180160254014400b8012000c00780a50042151402a8441081e16ec145800b0196023c87c8ae1084a12fc2ec8b0507bd002e02a800f081e000c2208a510d1e16ec145800920c6403406285d91aa2352c6ad8461001500a6004925080430024001800f014a00a422092830072032c010808f1506109468c85ed07e5) (ReplayFast.packedGroup 6 0x30a0cac019015e04bc222848f091612340588429088603440c680df032a0e943af86c10d8e23b438082f30c32077c3c5877f03fb2cac03c8bea83bf123c24680df015e07ac0ef81fb97ce1e0c60a41df891e122c222812f016200640ef418d81be022c1d2875f0d821b1c476822d0e020bcc193861903d63dd40c681f786722cc20c6c18d03ee1e0489c8cd283ef2c9c03c8be483bf077c3c5818d0efe322464b83cf1901077e172814d00f22c4414b8b28832b022c05f808503a201e417240d183be06540ed80d11ee21b1c9374075892a124c0ed405d80ea0172061c075018502ee03a80ba81af3bf406b41c3885e070a063c44f018d07ce08e825683cf04741264069885201a2067c2e90269011617b80ce800300040224011800200420e5c11d03950146221805080df01bc0f340fd81fa243a050c0a100a9063e221818e83e302746ac41ed823a086a0f5c06f21110796027902c83c7047434341d7823a1a0a0d6c0010b41065608e8688809b00040264177816641e200ec01d05a905b60b6916d228d032e06580190019004e0bb801282e7065425e815b02a9051e0a387830f122eba0a3c147175e2e843c384971755051e3c0877d1752125c5cf40d580ea035205ec0e5233602f205cc149016d02660b985a4810b026404240918122051a019c0b90065030606081ac81f703ec01940a78122029a056c0c101590756988803281c7038c019407380e600ca024c04900650136048804c8053024401441d3812209c20e7c09103e1073606087de8397024415641c981220f12015c091005507160f58032837f472401941bd89c200ca003c0c1000d0606048818081ef03dc0194185812206120ddc0c1047d06de1768032836b4ad401941b3882200ca0d5c0c111bd060e0488182834f19b4019419d81823be20ccc0910611064e048821083230a3c019418d81824a5a0c5d2890065061e957803282ff40ec019417d81220f1a0bcd265006505de04883ba82eb43f401941739fe200ca0b8d0db006505be1438032829300cc0608148827f04fc0194169919a00ca0b3d1730065058e04883b282bf0244564415ba21e00ca0acc091075d055e048835282ab030435740d5818203520a9cae9006502d605a803280db01b4019406b80d600ca08ec47b006503d6060848281db0a2401940e981820ee2065c0c11cf10036060800c818b030413540c38182091a05dc0c1048502ce0da8032815f02bc01940b1816200ca054c0b3006501be23a8032809f11bc019404180de00ca00dc7b31bce1eba00cc0330176047468e8d59003200cc04884410186266c3d988a1081e0104347801b0bb2013c321861f01c60c2429d82c11c2d013e0548e68803300644cd87b30fce00dc00d85d9044e40f200cc0c1018601043478019009d030e061868f015239a44cd87b31142006c2ec8ef0809f02a400d85d9079a013c7148e2302f625aa061c033018202a42078441003617641e6846f220612642d680c300b629d42588e5d018a013c8ac8e24818b39744cd87b3114239cc73440c38066103c2378441093216b488180a92506006c2ec80c3018a372472f8e651c3205ec6838525044e3b5c07a908e818b030c4cd87b31142006c2ec869f1de1030e01980c1081e11bc22084990b5a440c054801b0bb20f340278e291c4605ec58d40a98182103c2208075012a006c44580c50296030c52880a88187195400d40a980660244220846f081e006c05481f1078a44cc94191030186193c13d40c3833620e45af8b67041e2d82054c0910066006c2f785e908de103c941844124ca03a427280a9018606347d180ed033620e407180cb16ca1c6c13f8b670ece2d820a6c0c11c4d05060048e50817f02fc0a08b430f062cb20a0c7690eee2caa079cb3701e60b2a091ce6b0d2a39a208fcc1d182219945ec40cf872a0e640678aa281b30304179880c819300cc31a8122806b09fc31783710cb9006e060840f029a00cc01a840f2642131422083dd002e09fc1458a51023e006c0644035812200cc220840f07ba005c990846f02a63c9407180350c520f1201ac153006a103c06c865726424a0c02c84cb1ea61314719926905d10166060885e806b00cc220840f2642054c94180d9092e3c94071846f098a132c1ee80171db638cc01a819b02be3de405a926b1efa422432b813c806b00cc0488441081e4c840a9928301b2125c79280e308de131425f84cb07ba005c76d8a4d1c6649a40a087f909e60c6c844870105ea0bcc178861b24d63c0c7bc803500b20ebc0e081b306fa482a06cc0c1081e2934831824300660244237840f0882294424c80b9264214142628a4d1c664a0c9348e1702aa0ebc77a8343126a0ddc5ba81410eea03620aac0c104ce04d41b78126827b04f40aa877b0ede1e24652415582aa1ddc3c18cec82ab32843b48ca282a70304207814d949a38cc134414b8182088a0a2c0c104d105062078b89171a4c8426284b1149a38cc94190630182347470b824316ae49dc03c92c903ba15f43e38dd080a300cc048846f0b7214c402840c18182015209dcea307fa3a5a09cce991d364b5c74a4135847a4b8c9848ba8819f18d406741238d96038a090c1350065047e0198503253503f6019853d036a0e7c07e8d2282370c1408d8cbf0eda32ea08dc7670ef232f207cd1a90065))) (q (q (ReplayFast.packedGroup 6 0x5c4007c0070032390c0078008817304bc04d8d59003200542448064816f1b9c38040ab8a9e04ec91b8007073a35a2021c0ab1902010c64140ab815632bc3bb8cbe81571dac15c409f809e01cc033812f0926125c2dd8513007f053403d809f01421dac01f8cb881432cec65b80791829027e3c0829d0eea307203dc497092604bc03d809f06761d9c0fe409f99021d9c641407b940a2ca403c8be680e70604026875c80cf0c84074405b813e0542029c5130a0a044a028c0190006391a022c023002e2502016c02d008a33143b58cc2808b1ddc3c18cca805b322c64487691909007e00f808b0f061ddc67540298eee2f9a00fc08b193e1da464e4007829a00a40038449003d001e00380b8803f00ec014802d000e052404e801f00ce02dc02d84c507c2176405e40398f36313a014c1f10052045402281f1005242e43d988ab0a22007c73540298032007c7238019000e3a6c0f88019005200ec4cd87b3115609d401c8e40808b007c003812280871da463b4029808602740144043803e001c01ec123029900a6003801f02aa14c401d80290172110c02880e3036a13c430f8ffb0e4a000c01d80071ad6261474d40298076006406a401f8076004404e801f06ae01ec2de8443023a00ec0038145005200f41bd8377097a18d403981f323f6029c04881810c1e054c17880c321a500f61ab81b50b7a110c08e803b007a037c28481c71ff615ac05380910a6a043c15f815303be434a01ec443023a0dbc022818f030100a600c8e4300f6010c014801f00a6016401e40538b7a007c0da83f90ade12c44338d58807b16f42218357036a00ec00380750a1215ac2b78e630a4605ac01e404380f600a40038145003e05342de8443036a0dec06080750a12145427e874b03ce472c6ac8e6304a2056a014c5bd088601cc29881b30086138c31a913d00a5007e00c8e4300f616f422181e7000e125400f8d59005202ac7318e691c9a37cc312816c8053007c6ac90b90f66228403d80a10052398a050c00721721eac7348e4d086a37ca014c443000e01cc05081b30c6a378c4008028803f01ec00385bd0886007c06d815f02e6079c0d285231ab2371c4108df280f7001c0624069875638d2033c007028900b604e802c803f001c0ea83570cde055200ac0cb002a3912003c007003e16f407a4061892a035200fc055003e008600c8e42803f001c010827f003e05341de85231cd609147314021889e001c03480e300a9007e003844f00e616dc0344007813a001c6ac40138ef22cca003c055000e1d0c22783570026007c0e78082803f001c04e8055230a16f43a182d1003206d41fc80c711ce113c009804f0392007c06f836f0269007e02a85bd000e1d0c0da8013089e013c0e4803b003e14242b78021232e0cdc8b8805924ee021200fc0cb00aa001c3a1801f0b7a031a00fc01f00a900ee0978054803f0fe40da400d809e043409383a5074600cc3ab81690c5e06440e18082800f001c2de8054800f001c02a8019013607947218d5907f2031a003c73d000e00340f28357025e004c1fc801f1cc6053400c8e431c9a42e40968efd1f4e018422e8a7b0f5610e470b85d91eed007e095800d800e019c0064011813a0352006c01f089e01ec03985310022138c07340078e6e15840c885b70eb616f40068f93000e01ec01d80e482b7198c05881e8825b110c07186510f2d045604a8e630157000c097403d807a0ef46ac8e690156393206dc1d502d2056c83e40d780da01ac3e680c301b6434a021c5310359000e2dd8d590006003c0bf84d7029a42e43d588470f66228409680d71cd239348ca90831cd6106c0218df11cb9035e007804f0092004c4f1400f87fa04b4726400381ae111400190b90f5e20fc01e812d1c9a39a41fe800f23be06544f140d7800642e43d7883f0f4e00f40f0849501ae04b47268e6907fa003c1a88dcd23be278c2ec813309623e7c08a40d782ea39341fe80d713c507d61fe80651c9247d472841e183160fe40a680030812278c0ca927714da39320cac0d71f4e176443384b121721ebc3d38e4d022a036e16d80c481af03ac0a688671be642e43d7883f0f4e1eac42387d50aee18ec9808e5d1c9a14ac03083511516036c06b400987fa018c7508ea900123a92022c045072e06fa0c6c48b0886123c213809b031a053408280b103c207d40fc8bbd032a1a2c5c48c5b02ca23d20fcc29d176a06543458b5902ca23d45f041f58916123c24681d883c3122c247818d029a0414058848d0886109c04d81d9178206543458b9502ca23d463041958d160dec8d6418d831a1114734418d8032026c0978445091e110c245848d031a065434f814c83b308047ba419584de08846558c7d03b232dc169814d053e20143d6883d1336353c8fe8d54831b12342458443091e11140c68cab18fa06540ecc7890eee32d47958cb8832b0804655418d891a122c2218445025e026c0c68c77032a1e1463f4195984206546408f2b0ee6320a0cac1df18f605140ec81f503f2310463c86e10c7e08520c6c48b091a06343c58c24831b0a6c0a6410583c206340828c7c831b0a6414d8be281a312342458443091e1114214812f016202bc00c80d101be06340ef81ff032a0806172878b0efe32020ffc3270a021c040b886c10d86186430a82f70ebe07b20efc217064a) (ReplayFast.packedGroup 6 0xb3c38580399016016419789070261002e01d82270456026c03084971f260cfc0f7808700f203cc1b4819d072600f4005803919bd00f666e879b1899002e7c9833f0eca1c146258c690dba0b3c02c880b173e0cbc483400980760024005849701e9002e00280090086002c05280b1007a0ac40a6803f8d3239aa005c0090086001401f80790016046a01fc043039a0c7c0588047007e2c4c58a8765162d010e00380a90b2a16fc24680908017124c0084009839a0c7c0028009001601e4021805300ce00441cb80a9091601dc3bf87690ef633a4085818100e606440074077839a0c540588077186600fc67340779f260cfc1d4878518a20f94056406785021dfc3bd8cb480a70e5c05480f5092a012c085802c8097012c3b4877b1979012e65d876f197d010e0e6831f001601e40588043195e30bc025809d00c1012e01f8cd88087073418f800b00f202c40218c2d002200fc0474043839a0c7c00580790eca1de4021808901de0042021c779039a0c5418f800b00f20bfc1cb80a901623e4c19f810b005a32ac6248c2b04160164008835d0406122c63380f103020e248a6859d10162374666402d8306123c02a400b80162cd459987650ef22cdc0518b308017002c59f87850ede2cec0518b4280171dfc3b4877b1672028c5a04009800a016c004800b013a001c1cb800500b6042c0e6831f062a02a406a80190916125407180730c6a18bc02c81450406060402682e302ee20e40888f2d0361002e0028bf3057a2fba004c007072e042c0e6831f03563e4c1fc80110032002405989610ebe475c26a852080130fe40e0859d0a3d001602a80050086002424686e7009e1c042dd82f103010026021800900a60014016800b00ce0534025812f01360a5c03d8d590cfe176400c8e431f4e075409b404b825e1b9c2ec809b191a008402585b10006398a025c007025e026c0108d710e020c9c7d380791651010e0048053000a00b400580770322010c0258c9d000e41aa025c0670096122c0b1807b052e0532025c12f00ce00640ec814d052e01ec33f8179009501ee61587831861010e0c8809b009e123407181630c6e0b9c05a814d038e010a03bc0070012014c002802d001604bc00c804f084e10e438d808300ee124c0be82e70302029c0df8513029a0284082906d00ca0ff43958e4880ef0024213808300a60014016800b0cbe026c0278067038e01dc64e8c45192a051406286dd03ba0c0c869833f003e0b3c33f880b0526326203bc4270106197c04d804f00ee1e0c6688c49028a07745e190d31016007c7c3867f12e6335203bc427010603140a2833f19c61d3c62890d3045e007c33f8ce480cf07ec601402d8136013c13f8679091e19c407181c7029a007c01680b70087434c08b402d809e0bc40078180803f06f408580b4800b001c029800b001204bc002849704fe1254042804300ee01e405f85010a1a05c4016906b01710016029800b003e144c00f8493025e01ec050876b1972001459e40538232002419093070562019c0e6818701363d4c0e386e7008b434c0a2400b829a001c00480450d1e026c09780270106064431785d900a620d40eb82bf050a06bc2c693011c2e0a2c1fc800b0f5e2a5c6ac4053850613e407b4045888a00f60a680278d3e39a2004c009088a00f4013403f85320532013c009091a123c0138c03017a305408c81a8804f001c0048445091e122c246812f004e3364655807916620c9c280850d1982053401f811900ce073402c8423068a2e742aa8e5a807f022c646874f052e003c94f402780121114247848b025e009c1d48783031a028403b85010a1a05c405c8cc6804f026c22280c5091e109c01380ad193a05ac19081cd06ba05945e688f518dd009e003809b088a0314245848f084e04bc00c8769004e063403c8b290a0214340b88c8701560532013c3210232073402c835d179e05945d688f518e10026097804f013e002424984970a0a009c2dd8513007e3fb414683970726053405a9277000e008c04d812f00b201140b0883900fa2d9c3b38b64804f027c0048027007f125c249812f009e16ec28981c9007d009e00384970926026c097804f051a0e5c1c98f93016a053401180170a260da4029805902c220e403e869f0d3209847364009813e0bdc0278009051a0e641cb8169016a04bc0a680191ea6071c30d83d70dce434c93b8099017a125401380c117f6303408f8bf5079e3a72013cc0118122fe45ff8bef17ae0f3c01340c1800e3d4c37383d70ed20ad45fe9285181d02f660b8c150ed2300a04cc12f029a026c00c86991c2e3a746bc8efd1d510026003809f0136006402780090d1e03040c581c902ce0fe42848023002e053434c85151d3a3adc6bc81c702263db46f24009800e027c04d804f0012007c0c581c90746059c2848023002e053428a84fd038e044c0bf819b107207a2004c009013d003e003809b025e00646ac82d3000641b400a4009825e125405e8179029a0bc405b81c700120b640b390d324ee003c5fa8be30f062fba007c12f029a026c0074009800e04bc24a80bd02f2053417882f701360064042804300f202fc28080990012390a05ec2f105ee050c30b409f809e019c039809f018202f40a640c18d1e074404540bd825e019c0278073013e021404d801f092a010c03c80bf0a02)) (q (ReplayFast.packedGroup 6 0x2c7a082f106f6004a005c27f0c5e078c222873f0322006402e82851e1216342e680350176002a00bc0550136045a006c00700021c4402a8005023a0074210800d0e8a08a4378814d0042123c0ab801f002e176c00785428043001c000801d0842015400682290e221d1437880251e560024002803b023a00840148189005600b40d082f1001e3d02016c0070002108400682291e5601b417d82f702a606e40e0402b820606ec07f81928053000404681111dce06ec03680b4804b00041b98399033a0442010c37b03d1007600480550032001401d811d000209fc0c8862f03c6007c011801700d601b40a6801d06960d8a00ec2d500270bf40d0839903d10026003805501360064002803b023a00040b5834306ee0d9c0048011032218bc2228013094a025c010801d003e05340118017015e01c405d81610a0e002a00ec007000a015400083670012004400c819100261294222862f012e1cfc39c86cd0042196c0b58f5d0cfe04fc935816f005e0072010c00702d6026c15880b114c24c02009c0070012001400880010cb61cfc317836706ee015404d801300420ac40f680ed24d205ac7e581108043001c0c8816b023a000400f8f5d0cfe0a147848839245a49aa009c00702d6026c0118017015e05841bf401180aa026c0a2400980aa026c002827f0289001601d8055029a052c0008013000a0024008803f004a00843a88e6a804b195c60b4021813635640708e668027001c02780090002004c24581d30dca0dc403a4013800e0554006801900020014004809b009e0044010801302f205c4037861720f60bcc17b80d90242069c0ed80d109de13ec0e986f100fe0174934818502ba07a40a64013800e055400c80012522004a010c00702aa003402780010dca3dc47a981d305e60c9c246861702f2053404c9277182e00a40294013829a02641da40118022026c0018020801b001c18780008013001c0028001121e1c4469180fd0462059c9498023002e0534008809b00121b0c3a284450c6205f4005c007088a0ddc1bd865703d2062c018883880130004487801101361c440a2873f088a19440cc86cc800b02ec01d40018002002418e80e9000a00ea004c0550032390c012812f01363564009814d13361ecc450800d000208840018a6d1c96002400591710282020c0948e4e801304bc04d80010006013c0044025800e04bc009809b003200041108d591c9229b471f4013801a04bc02780010082004c0058025037a060401e80fb01bd00960e4816700e5004e0ef81d4801b04bc00c8001091a123c245818d01be077c0bc800d000e39241fe8e3e801b04bc2458001091a123c06f81df02f2053400c809b031a1114032869f0e563564169840680130604002c2f705e2030a000c03b001200140008011001a004c60c87890f0e301c24b8c1480271df43c087830832304a006c00517d22fac3bc877b17ce125c5f2400180220024002800d01be002c0278495091e004c026814d004a038c016815700020d6c178816709c600ac01985210f9a00e4325810080731be416f927680671bcc37b90d324ed00ae7d18154804b001c00280090016003406f848f0026013494a814d092a026c027853d0b36165c05a851f0a2e005c012806b00da00ac03982f10f9a04240838033073e0df44584033800a0cd40a38b930ef62e42015c007029a00643ac827f05fa3f2c93b8319255a0812009c007091e125404d8019009e06040e4896101220be417881bd0eae09fc0ab81bf0046005c012814d24ee00ac06b87cd0126150c092810702c1003600885bb00121234002800b009e029c2498497021a010c01981bf029a04140de8025002e008c3ab82f712c2026c0069277018a001c0098439057e070c30c91e702c20322009c0070032026c031814d01c603e430f930103d22a5c8f387b30f6217644508f130272017c0cb400b827a049c24b80108013001c0028f9300aa026c01c80130012124c0db930106de033a004c013001600e402a80090b764bb2009c00b0072015401d8005073206740228a51091a0164029801300b601e40a7405b800a301c3bc8c048027004c59a4059800a019c02c87850efe306403c8b3e80b3001403380a10ef6304c03c8b3880a707dc6554045800e0e640ce81ab01b240c4005803900aa026c02780091f260014249848b00e6014c02d81530046005c0e2804512ce13c4089805900c101160f18d010cba0112030c19b0405016e02a848b009e0e64039867d00aa122c249803906ca3e4c00580550136001402c836f04050166003930080a701040e58168807b124c2c781708017053402a809b001200ec03084970d1e0014051800a8073015404d8009007600140298fed029a00f43478038807b002402a8053029a3fb401d8005051a05a401e809924ee029201ecf9304c200f2029c00700aa00f40c8931f000a01640678f9304c20d7422280830136006400485df14c249a2025c11124d100f601e8047800e397201ec1f10076053473480370d3e033201cc49700c2002e02d800b009601e401c803d16861dec5a0403d8ed21dbc59f40398076089c1158f93067e06ac18f8369033a1f341c980eb007a1da43b78bd118aa31cc166870f007100f601d82271f260cfc01e8c590f3633b201ec03b044e08ac7c9833f0ef6315c63a8bd30dba) (q (ReplayFast.packedGroup 4 0x640018e3e801701540a6800b0d32001c00687b3105e04bc00080050e9a053400c81f1012a000c0288e2d050a37a42f2400d83e2266c097400b83e20154097814d0016107c151400b9c2e001c0028055009e07c404a800b0346067c2dd80488017001c002805503e20254000804f0e9a11140ac8e051dea00247c98657171d0026003816b1162171402b8a10800b00240a6802700120154097809d1ab2266c3d88f1300320b4c00780010e4a002c00289cd01a63992005c00700021c942038e5e800b001c004800500aa006404e812f05a63564000800b0e8a1bbc392835f02f6460c2038dc88017001c0048055025e0064027800106ce0dec1bb809d00161c9438a871102b20034246848f091606340a68d5905a6266c00a87b31142009c008801303ea05c42808007008207ac0254013800e000406e8047016205941af4011971e2eb43bb8b9c801b123424781da80170dc4000400984c20016000800500760024005801104fe00341bd80bb02962d9c5b0877516ad0036002800b002209fc31781d700aa11140008019069600d2005c055029a00040058f5d001e0014004814d001619e40008f5d0322163401d80bb02960dec5ae8b610f161e145ab811916c5002e006800900aa026c002803b023a000400b827f0322007c011806b00da) (ReplayFast.packedGroup 2 0x140008069029900060018e63000e0154023800d0f623c4c3d787a70f661f9c0f8812f000200143a6814d009e11140ac8ef51c0a00dc00c80950e4a14942d8849b139a3c5c2ab8e2d1b7605ac00481111c1a04cc113801b079e0202001c055025e07c404a800b000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32307 : (runProg 6 (evenMask 217) (s32307,get4 s32307 0) p32307).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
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
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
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
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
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
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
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
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h38 h52 h72 h80 h85 h86 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u22 := (R u86 Z1095 86)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6333 u16 16) u52 52) u80 80) u116 116)
  have u89 := (R (R (R (R Z6334 u16 16) u52 52) u80 80) u116 116)
  have u59 := (R (R (R (R Z6335 u16 16) u52 52) u80 80) u116 116)
  have u123 := (R (R (R (R Z6336 u16 16) u52 52) u80 80) u116 116)
  have u21 := (R (R (R (R (R Z7419 u16 16) u52 52) u80 80) u85 85) u116 116)
  have u64 := (R (R (R (R (R Z7485 u16 16) u52 52) u80 80) u116 116) u128 128)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s32307 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3540,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u86 Z927 86),Z4462,(R u86 Z927 86),(R u86 Z927 86)⟩,⟨Z1831,Z5398,Z1831,Z1831⟩,⟨(R Z2593 u116 116),(R (R Z7358 u52 52) u116 116),(R Z2593 u116 116),(R Z2593 u116 116)⟩⟩,⟨⟨(R Z166 u8 8),Z3754,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1173,Z4596,Z1173,Z1173⟩,⟨(R Z2032 u38 38),Z5715,(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨Z2852,(R (R Z7678 u52 52) u116 116),Z2852,Z2852⟩⟩,⟨⟨Z495,Z4104,Z495,Z495⟩,⟨(R u27 Z1395 27),Z4726,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2259 108),Z6758,(R u108 Z2259 108),(R u108 Z2259 108)⟩,(R (R (R Z3100 u116 116) u123 123) u128 128)⟩,⟨⟨(R Z694 u16 16),Z4250,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u27 Z1554 27),Z5132,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2398,(R (R Z7064 u52 52) u116 116),Z2398,Z2398⟩,(R u64 Z3279 64)⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3589,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z989,Z4502,Z989,Z989⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5532,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u37 Z2703 37),(R (R Z7426 u16 16) u80 80),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u86 (R u72 Z287 72) 86),Z3816,(R u86 (R u72 Z287 72) 86),(R u86 (R u72 Z287 72) 86)⟩,⟨(R (R Z1225 u8 8) u22 22),Z4628,(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨(R u57 Z2083 57),Z5750,(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨Z2875,(R (R Z7783 u52 52) u116 116),Z2875,Z2875⟩⟩,⟨⟨(R u91 Z541 91),Z4140,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1427 91),Z4996,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2275 108),(R (R Z6791 u16 16) u80 80),(R u108 Z2275 108),(R u108 Z2275 108)⟩,(R u121 Z3150 121)⟩,⟨⟨Z722,Z4292,Z722,Z722⟩,⟨(R u91 Z1596 91),Z5176,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2429,(R (R Z7141 u52 52) u116 116),Z2429,Z2429⟩,Z3341⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3637,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1037 u116 116),Z4534,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u101 Z1932 101),Z5598,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R Z2774 u38 38),(R (R Z7448 u16 16) u80 80),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u72 Z389 72),Z3860,(R u72 Z389 72),(R u72 Z389 72)⟩,⟨(R u72 Z1244 72),Z4662,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u108 Z2147 108),Z5798,(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u108 Z600 108),Z4172,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1501,Z5055,Z1501,Z1501⟩,⟨(R u101 Z2322 101),(R (R Z6902 u16 16) u80 80),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3203⟩,⟨⟨(R Z773 u80 80),Z4390,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5273,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2488,(R (R Z7194 u16 16) u80 80),Z2488,Z2488⟩,Z3390⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3708,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u86 Z1139 86),Z4566,(R u86 Z1139 86),(R u86 Z1139 86)⟩,⟨(R u37 Z1971 37),Z5668,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2811,(R (R Z7477 u16 16) u80 80),Z2811,Z2811⟩⟩,⟨⟨(R u65 Z437 65),Z4070,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1354 u89 89),Z4694,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R (R Z2195 u44 44) u59 59),Z5852,(R (R Z2195 u44 44) u59 59),(R (R Z2195 u44 44) u59 59)⟩,(R u57 Z2955 57)⟩,⟨⟨Z665,Z4214,Z665,Z665⟩,⟨(R u86 Z1531 86),Z5084,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2358,Z6973,Z2358,Z2358⟩,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨(R Z905 u22 22),Z4428,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1763,Z5353,Z1763,Z1763⟩,⟨Z2558,(R (R Z7283 u52 52) u116 116),Z2558,Z2558⟩,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3551,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u27 Z938 27),Z4470,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u108 Z1849 108),Z5402,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R (R Z2618 u52 52) u59 59),(R (R Z7392 u52 52) u116 116),(R (R Z2618 u52 52) u59 59),(R (R Z2618 u52 52) u59 59)⟩⟩,⟨⟨(R u72 Z185 72),Z3773,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1194,Z4604,Z1194,Z1194⟩,⟨(R (R Z2037 u8 8) u38 38),Z5723,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨Z2856,(R (R Z7693 u52 52) u116 116),Z2856,Z2856⟩⟩,⟨⟨Z501,Z4112,Z501,Z501⟩,⟨(R u27 Z1399 27),Z4909,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2263 108),Z6769,(R u108 Z2263 108),(R u108 Z2263 108)⟩,(R u57 Z3111 57)⟩,⟨⟨Z703,Z4264,Z703,Z703⟩,⟨(R u27 Z1564 27),Z5138,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2406,(R (R Z7071 u16 16) u80 80),Z2406,Z2406⟩,(R u64 Z3283 64)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3596,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1003,Z4510,Z1003,Z1003⟩,⟨(R u101 Z1892 101),Z5550,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u37 Z2714 37),(R (R Z7431 u16 16) u80 80),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3823,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u86 Z1231 86),Z4638,(R u86 Z1231 86),(R u86 Z1231 86)⟩,⟨(R u121 Z2102 121),Z5767,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2895,(R (R Z7792 u52 52) u116 116),Z2895,Z2895⟩⟩,⟨⟨(R u91 Z554 91),Z4148,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1446,Z5008,Z1446,Z1446⟩,⟨(R u37 Z2284 37),Z6823,(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3167⟩,⟨⟨Z742,Z4302,Z742,Z742⟩,⟨Z1606,Z5187,Z1606,Z1606⟩,⟨Z2433,Z7165,Z2433,Z2433⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3644,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1041 u116 116),Z4542,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u101 Z1936 101),Z5634,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R (R Z2779 u22 22) u38 38),(R (R Z7455 u16 16) u80 80),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u72 Z398 72),Z3864,(R u72 Z398 72),(R u72 Z398 72)⟩,⟨Z1307,Z4670,Z1307,Z1307⟩,⟨(R u108 Z2156 108),Z5813,(R u108 Z2156 108),(R u108 Z2156 108)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u108 Z611 108),Z4180,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1507,Z5062,Z1507,Z1507⟩,⟨Z2332,(R (R Z6932 u16 16) u80 80),Z2332,Z2332⟩,(R Z3207 u128 128)⟩,⟨⟨Z830,Z4400,Z830,Z830⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5296,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u57 Z2499 57),(R (R Z7199 u16 16) u80 80),(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3718,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u86 (R Z1144 u85 85) 86),Z4574,(R u86 (R Z1144 u85 85) 86),(R u86 (R Z1144 u85 85) 86)⟩,⟨(R u101 Z1985 101),Z5690,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2829,(R (R (R (R Z7483 u16 16) u52 52) u80 80) u116 116),Z2829,Z2829⟩⟩,⟨⟨(R Z455 u89 89),Z4078,(R Z455 u89 89),(R Z455 u89 89)⟩,⟨(R Z1358 u89 89),Z4702,(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨(R u108 Z2203 108),Z5870,(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R u121 Z2975 121)⟩,⟨⟨Z670,Z4224,Z670,Z670⟩,⟨(R u86 Z1537 86),Z5103,(R u86 Z1537 86),(R u86 Z1537 86)⟩,⟨Z2374,Z6995,Z2374,Z2374⟩,(R u64 Z3267 64)⟩,⟨⟨(R u86 Z910 86),Z4436,(R u86 Z910 86),(R u86 Z910 86)⟩,⟨Z1788,Z5370,Z1788,Z1788⟩,⟨Z2573,(R (R Z7297 u16 16) u80 80),Z2573,Z2573⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3569,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z964 91),Z4478,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1857,Z5410,Z1857,Z1857⟩,⟨Z2636,(R (R Z7403 u16 16) u80 80),Z2636,Z2636⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3784,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1198 u85 85),Z4612,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2054,Z5736,Z2054,Z2054⟩,⟨(R u64 Z2861 64),(R (R Z7727 u52 52) u116 116),(R u64 Z2861 64),(R u64 Z2861 64)⟩⟩,⟨⟨Z508,Z4120,Z508,Z508⟩,⟨(R u27 Z1403 27),Z4975,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2267 108),(R (R Z6782 u16 16) u80 80),(R u108 Z2267 108),(R u108 Z2267 108)⟩,(R u121 Z3132 121)⟩,⟨⟨Z707,Z4274,Z707,Z707⟩,⟨(R u27 Z1572 27),Z5145,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2415,(R (R Z7076 u16 16) u80 80),Z2415,Z2415⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3613,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1013 u52 52),Z4518,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u101 Z1896 101),Z5582,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u101 Z2732 101),(R (R Z7438 u16 16) u80 80),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u72 Z334 72),Z3833,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1236,Z4646,Z1236,Z1236⟩,⟨Z2117,Z5773,Z2117,Z2117⟩,⟨(R Z2908 u116 116),(R (R Z7833 u52 52) u116 116),(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨Z560,Z4156,Z560,Z560⟩,⟨(R Z1470 u25 25),Z5038,(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨(R u101 Z2304 101),(R (R Z6844 u52 52) u116 116),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3175⟩,⟨⟨Z761,Z4310,Z761,Z761⟩,⟨(R Z1653 u80 80),Z5191,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u64 Z2438 64),Z7174,(R u64 Z2438 64),(R u64 Z2438 64)⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3670,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),Z4550,(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨(R u101 Z1940 101),Z5648,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u86 Z2788 86),(R (R Z7459 u16 16) u80 80),(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R (R u72 Z403 72) u80 80),Z3879,(R (R u72 Z403 72) u80 80),(R (R u72 Z403 72) u80 80)⟩,⟨(R Z1330 u25 25),Z4678,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2161,Z5839,Z2161,Z2161⟩,(R u57 Z2947 57)⟩,⟨⟨Z628,Z4188,Z628,Z628⟩,⟨Z1516,Z5074,Z1516,Z1516⟩,⟨Z2342,(R (R Z6937 u16 16) u80 80),Z2342,Z2342⟩,(R u64 Z3219 64)⟩,⟨⟨(R u65 Z859 65),Z4410,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R Z1734 u38 38),Z5310,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u121 Z2525 121),(R (R Z7234 u52 52) u116 116),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3739,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u21 Z1150 21),Z4582,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u101 Z1995 101),Z5704,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2834,Z7525,Z2834,Z2834⟩⟩,⟨⟨Z471,Z4086,Z471,Z471⟩,⟨(R u91 Z1379 91),Z4710,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2251 108),(R (R Z6727 u52 52) u116 116),(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R u121 Z2979 121)⟩,⟨⟨Z678,Z4232,Z678,Z678⟩,⟨(R u86 Z1541 86),Z5115,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨Z2379,(R (R Z7023 u52 52) u116 116),Z2379,Z2379⟩,(R u64 Z3271 64)⟩,⟨⟨(R u86 Z916 86),Z4446,(R u86 Z916 86),(R u86 Z916 86)⟩,⟨Z1813,Z5378,Z1813,Z1813⟩,⟨Z2585,(R (R Z7302 u16 16) u80 80),Z2585,Z2585⟩,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3575,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u91 Z977 91),Z4490,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1879 37),Z5415,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R (R Z2644 u116 116) u123 123),(R (R Z7408 u16 16) u80 80),(R (R Z2644 u116 116) u123 123),(R (R Z2644 u116 116) u123 123)⟩⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),Z3810,(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1208,Z4620,Z1208,Z1208⟩,⟨Z2058,Z5743,Z2058,Z2058⟩,⟨(R u64 Z2868 64),(R (R Z7759 u52 52) u116 116),(R u64 Z2868 64),(R u64 Z2868 64)⟩⟩,⟨⟨Z512,Z4128,Z512,Z512⟩,⟨(R u91 Z1423 91),Z4979,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2271 108),(R (R Z6787 u16 16) u80 80),(R u108 Z2271 108),(R u108 Z2271 108)⟩,(R u121 Z3142 121)⟩,⟨⟨(R Z718 u80 80),Z4282,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u91 Z1586 91),Z5165,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2421,(R (R Z7080 u16 16) u80 80),Z2421,Z2421⟩,Z3333⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3620,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1018,Z4526,Z1018,Z1018⟩,⟨(R u101 Z1901 101),Z5590,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2748 u85 85),(R (R Z7442 u16 16) u80 80),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R u72 Z382 72),Z3841,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R u86 Z1240 86),Z4654,(R u86 Z1240 86),(R u86 Z1240 86)⟩,⟨(R Z2140 u44 44),Z5785,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u57 Z2916 57),(R (R Z7843 u52 52) u116 116),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z589 u44 44),Z4164,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R (R Z1495 u85 85) u89 89),Z5051,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨(R u101 Z2313 101),(R (R Z6870 u52 52) u116 116),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3193⟩,⟨⟨Z768,Z4380,Z768,Z768⟩,⟨(R (R Z1657 u80 80) u128 128),Z5255,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨Z2463,(R (R Z7190 u16 16) u80 80),Z2463,Z2463⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3692,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u86 Z1135 86),Z4558,(R u86 Z1135 86),(R u86 Z1135 86)⟩,⟨(R u37 Z1961 37),Z5652,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u86 Z2795 86),(R (R Z7466 u16 16) u80 80),(R u86 Z2795 86),(R u86 Z2795 86)⟩⟩,⟨⟨(R u1 Z411 1),Z4054,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1349,Z4686,Z1349,Z1349⟩,⟨Z2188,Z5848,Z2188,Z2188⟩,(R u57 Z2951 57)⟩,⟨⟨(R Z643 u5 5),Z4204,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R Z1526 u22 22),Z5078,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R Z2351 u38 38),(R (R (R (R Z6942 u16 16) u52 52) u80 80) u116 116),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3257⟩,⟨⟨Z883,Z4420,Z883,Z883⟩,⟨Z1759,Z5338,Z1759,Z1759⟩,⟨Z2541,(R (R Z7253 u52 52) u116 116),Z2541,Z2541⟩,Z3446⟩⟩,⟨⟨⟨Z161,Z3747,Z161,Z161⟩,⟨(R u21 Z1160 21),Z4588,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u101 Z1999 101),Z5711,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2841,(R (R Z7648 u52 52) u116 116),Z2841,Z2841⟩⟩,⟨⟨Z481,Z4096,Z481,Z481⟩,⟨(R u91 Z1388 91),Z4718,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2255 108),Z6748,(R u108 Z2255 108),(R u108 Z2255 108)⟩,Z2998⟩,⟨⟨Z688,Z4242,Z688,Z688⟩,⟨Z1545,Z5125,Z1545,Z1545⟩,⟨Z2385,(R (R Z7032 u52 52) u116 116),Z2385,Z2385⟩,(R u64 Z3275 64)⟩,⟨⟨(R u86 Z922 86),Z4454,(R u86 Z922 86),(R u86 Z922 86)⟩,⟨Z1818,Z5383,Z1818,Z1818⟩,⟨(R Z2589 u116 116),Z7338,(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3545,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z929,Z4464,Z929,Z929⟩,⟨Z1845,Z5399,Z1845,Z1845⟩,⟨Z2594,(R (R Z7366 u52 52) u116 116),Z2594,Z2594⟩⟩,⟨⟨(R Z167 u8 8),Z3756,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1180,Z4598,Z1180,Z1180⟩,⟨(R (R Z2033 u8 8) u38 38),Z5716,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨Z2853,Z7680,Z2853,Z2853⟩⟩,⟨⟨Z496,Z4106,Z496,Z496⟩,⟨(R u27 Z1396 27),Z4728,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2260 108),Z6759,(R u108 Z2260 108),(R u108 Z2260 108)⟩,Z3105⟩,⟨⟨(R Z695 u16 16),Z4252,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u27 Z1558 27),Z5133,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2401,Z7066,Z2401,Z2401⟩,(R u64 Z3280 64)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3593,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z992,Z4504,Z992,Z992⟩,⟨(R u101 Z1889 101),Z5538,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u37 Z2708 37),(R (R Z7428 u16 16) u80 80),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u86 (R u72 Z289 72) 86),Z3817,(R u86 (R u72 Z289 72) 86),(R u86 (R u72 Z289 72) 86)⟩,⟨(R (R Z1227 u8 8) u22 22),Z4630,(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨(R u121 Z2093 121),Z5751,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u64 Z2879 64),Z7785,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R u91 Z544 91),Z4142,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1428 91),Z4999,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2276,Z6796,Z2276,Z2276⟩,Z3155⟩,⟨⟨(R Z723 u80 80),Z4294,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨(R u91 Z1597 91),Z5177,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2430,(R (R Z7148 u52 52) u116 116),Z2430,Z2430⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3639,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1038 u116 116),Z4536,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u101 Z1933 101),Z5601,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R (R (R Z7449 u16 16) u52 52) u80 80) u116 116),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R u72 Z391 72),Z3861,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨Z1245,Z4664,Z1245,Z1245⟩,⟨Z2150,Z5800,Z2150,Z2150⟩,(R u121 Z2932 121)⟩,⟨⟨Z605,Z4174,Z605,Z605⟩,⟨Z1503,Z5056,Z1503,Z1503⟩,⟨Z2325,Z6903,Z2325,Z2325⟩,Z3204⟩,⟨⟨(R Z774 u80 80),Z4394,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5276,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u57 Z2490 57),(R (R Z7196 u16 16) u80 80),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3403⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3713,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u86 Z1140 86),Z4568,(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨(R u37 Z1972 37),Z5671,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2813,(R (R (R (R Z7479 u16 16) u52 52) u80 80) u116 116),Z2813,Z2813⟩⟩,⟨⟨(R u65 Z441 65),Z4072,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1355 u89 89),Z4696,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u108 Z2197 108),Z5858,(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u57 Z2956 57)⟩,⟨⟨Z666,Z4218,Z666,Z666⟩,⟨Z1533,Z5085,Z1533,Z1533⟩,⟨Z2367,(R (R Z6978 u52 52) u116 116),Z2367,Z2367⟩,(R Z3263 u123 123)⟩,⟨⟨(R Z906 u22 22),Z4430,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1765,Z5363,Z1765,Z1765⟩,⟨Z2560,(R (R Z7287 u52 52) u116 116),Z2560,Z2560⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3563,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u27 Z941 27),Z4472,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1851,Z5404,Z1851,Z1851⟩,⟨(R (R Z2619 u52 52) u59 59),(R (R Z7399 u16 16) u80 80),(R (R Z2619 u52 52) u59 59),(R (R Z2619 u52 52) u59 59)⟩⟩,⟨⟨(R u72 Z186 72),Z3775,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R Z1195 u85 85),Z4606,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u72 Z2050 72),Z5724,(R u72 Z2050 72),(R u72 Z2050 72)⟩,⟨Z2857,(R (R Z7708 u52 52) u116 116),Z2857,Z2857⟩⟩,⟨⟨Z504,Z4114,Z504,Z504⟩,⟨(R u27 Z1400 27),Z4917,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2264 108),Z6774,(R u108 Z2264 108),(R u108 Z2264 108)⟩,(R u57 Z3112 57)⟩,⟨⟨Z704,Z4266,Z704,Z704⟩,⟨(R u27 Z1565 27),Z5141,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2407,(R (R Z7072 u16 16) u80 80),Z2407,Z2407⟩,(R u64 Z3284 64)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3598,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1006,Z4512,Z1006,Z1006⟩,⟨(R u101 Z1893 101),Z5568,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R Z7432 u16 16) u80 80),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3824,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1232,Z4640,Z1232,Z1232⟩,⟨(R u121 Z2106 121),Z5770,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2901,(R (R Z7808 u52 52) u116 116),Z2901,Z2901⟩⟩,⟨⟨(R u91 Z555 91),Z4150,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1447,Z5010,Z1447,Z1447⟩,⟨(R u37 Z2285 37),(R (R Z6825 u52 52) u116 116),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u64 Z3172 64)⟩,⟨⟨Z744,Z4304,Z744,Z744⟩,⟨(R u64 Z1621 64),Z5188,(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨Z2434,(R (R Z7167 u52 52) u116 116),Z2434,Z2434⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3645,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),Z4544,(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨(R u101 Z1937 101),Z5635,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2780,(R (R Z7456 u16 16) u80 80),Z2780,Z2780⟩⟩,⟨⟨(R (R u72 Z400 72) u80 80),Z3866,(R (R u72 Z400 72) u80 80),(R (R u72 Z400 72) u80 80)⟩,⟨Z1324,Z4672,Z1324,Z1324⟩,⟨(R u108 Z2157 108),Z5816,(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u121 Z2942 121)⟩,⟨⟨(R Z612 u80 80),Z4182,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1510,Z5065,Z1510,Z1510⟩,⟨Z2335,(R (R Z6934 u16 16) u80 80),Z2335,Z2335⟩,(R Z3208 u128 128)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4402,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5297,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2511,Z7205,Z2511,Z2511⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3721,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u86 (R Z1145 u85 85) 86),Z4576,(R u86 (R Z1145 u85 85) 86),(R u86 (R Z1145 u85 85) 86)⟩,⟨(R u101 Z1986 101),Z5691,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2830,(R (R (R (R Z7484 u16 16) u52 52) u80 80) u116 116),Z2830,Z2830⟩⟩,⟨⟨Z459,Z4080,Z459,Z459⟩,⟨(R u27 Z1372 27),Z4704,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2205 108),Z5871,(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R u121 Z2976 121)⟩,⟨⟨Z671,Z4226,Z671,Z671⟩,⟨Z1538,Z5104,Z1538,Z1538⟩,⟨Z2376,(R (R Z6997 u52 52) u116 116),Z2376,Z2376⟩,(R u64 Z3268 64)⟩,⟨⟨Z911,Z4438,Z911,Z911⟩,⟨Z1789,Z5371,Z1789,Z1789⟩,⟨Z2574,(R (R Z7298 u16 16) u80 80),Z2574,Z2574⟩,Z3508⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3570,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u91 Z967 91),Z4482,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u108 Z1859 108),Z5412,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2639,(R (R Z7405 u16 16) u80 80),Z2639,Z2639⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3786,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1200 u85 85),Z4614,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u72 Z2055 72),Z5737,(R u72 Z2055 72),(R u72 Z2055 72)⟩,⟨Z2862,(R (R Z7737 u52 52) u116 116),Z2862,Z2862⟩⟩,⟨⟨Z509,Z4122,Z509,Z509⟩,⟨(R u27 Z1404 27),Z4976,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2268 108),(R (R Z6783 u16 16) u80 80),(R u108 Z2268 108),(R u108 Z2268 108)⟩,(R u121 Z3136 121)⟩,⟨⟨Z715,Z4276,Z715,Z715⟩,⟨(R u91 Z1580 91),Z5146,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2416,(R (R Z7077 u16 16) u80 80),Z2416,Z2416⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3614,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1014 u52 52),Z4520,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u101 Z1897 101),Z5584,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u101 Z2734 101),(R (R Z7439 u16 16) u80 80),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u72 Z335 72),Z3835,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R u72 Z1237 72),Z4648,(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨Z2122,Z5778,Z2122,Z2122⟩,⟨(R Z2909 u128 128),Z7835,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨Z565,Z4158,Z565,Z565⟩,⟨Z1476,Z5039,Z1476,Z1476⟩,⟨(R u101 Z2307 101),(R (R Z6852 u52 52) u116 116),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3178⟩,⟨⟨Z764,Z4312,Z764,Z764⟩,⟨(R Z1654 u128 128),Z5192,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u64 Z2443 64),Z7182,(R u64 Z2443 64),(R u64 Z2443 64)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3689,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u86 Z1132 86),Z4552,(R u86 Z1132 86),(R u86 Z1132 86)⟩,⟨(R u101 Z1941 101),Z5649,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2790,(R (R Z7462 u16 16) u80 80),Z2790,Z2790⟩⟩,⟨⟨(R (R u72 Z404 72) u80 80),Z3881,(R (R u72 Z404 72) u80 80),(R (R u72 Z404 72) u80 80)⟩,⟨(R Z1331 u25 25),Z4680,(R Z1331 u25 25),(R Z1331 u25 25)⟩,⟨Z2162,Z5841,Z2162,Z2162⟩,(R u57 Z2948 57)⟩,⟨⟨(R Z639 u5 5),Z4190,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1519,Z5075,Z1519,Z1519⟩,⟨Z2345,(R (R Z6938 u16 16) u80 80),Z2345,Z2345⟩,(R u64 Z3220 64)⟩,⟨⟨(R u65 Z866 65),Z4412,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1735 u38 38),Z5311,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u121 Z2529 121),Z7239,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3742,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u21 Z1151 21),Z4584,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u101 Z1996 101),Z5705,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2837,(R (R Z7527 u52 52) u116 116),Z2837,Z2837⟩⟩,⟨⟨Z472,Z4088,Z472,Z472⟩,⟨(R u91 Z1380 91),Z4712,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2252 108),Z6731,(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R u121 Z2980 121)⟩,⟨⟨Z679,Z4234,Z679,Z679⟩,⟨Z1542,Z5116,Z1542,Z1542⟩,⟨Z2380,Z7025,Z2380,Z2380⟩,(R u64 Z3272 64)⟩,⟨⟨Z918,Z4448,Z918,Z918⟩,⟨Z1814,Z5379,Z1814,Z1814⟩,⟨Z2586,(R (R (R (R Z7303 u16 16) u52 52) u80 80) u116 116),Z2586,Z2586⟩,Z3515⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3577,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z980 91),Z4494,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1880 37),Z5416,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R (R Z2645 u116 116) u123 123),(R (R Z7409 u16 16) u80 80),(R (R Z2645 u116 116) u123 123),(R (R Z2645 u116 116) u123 123)⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z3811,(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1210,Z4622,Z1210,Z1210⟩,⟨(R u57 Z2067 57),Z5747,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2869,(R (R Z7763 u52 52) u116 116),Z2869,Z2869⟩⟩,⟨⟨(R u27 Z518 27),Z4134,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1424 91),Z4988,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2272 108),(R (R Z6788 u16 16) u80 80),(R u108 Z2272 108),(R u108 Z2272 108)⟩,(R u121 Z3143 121)⟩,⟨⟨(R Z719 u80 80),Z4286,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u91 Z1590 91),Z5171,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2424,(R (R Z7114 u52 52) u116 116),Z2424,Z2424⟩,Z3335⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3632,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1027,Z4528,Z1027,Z1027⟩,⟨(R u101 Z1902 101),Z5591,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2753,(R (R Z7444 u16 16) u80 80),Z2753,Z2753⟩⟩,⟨⟨(R u72 Z383 72),Z3854,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u86 (R u72 Z1241 72) 86),Z4656,(R u86 (R u72 Z1241 72) 86),(R u86 (R u72 Z1241 72) 86)⟩,⟨(R Z2141 u44 44),Z5786,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u57 Z2917 57),Z7846,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4166,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R (R Z1498 u85 85) u89 89),Z5052,(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨(R u101 Z2316 101),(R (R Z6874 u52 52) u116 116),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3194⟩,⟨⟨Z770,Z4382,Z770,Z770⟩,⟨(R (R Z1658 u80 80) u128 128),Z5256,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u108 Z2466 108),(R (R Z7191 u16 16) u80 80),(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3694,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u86 Z1136 86),Z4560,(R u86 Z1136 86),(R u86 Z1136 86)⟩,⟨(R u37 Z1962 37),Z5653,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u86 Z2797 86),(R (R Z7474 u16 16) u80 80),(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R u1 Z417 1),Z4058,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1350,Z4688,Z1350,Z1350⟩,⟨(R (R Z2191 u44 44) u59 59),Z5849,(R (R Z2191 u44 44) u59 59),(R (R Z2191 u44 44) u59 59)⟩,(R u57 Z2952 57)⟩,⟨⟨(R Z644 u5 5),Z4208,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1527,Z5079,Z1527,Z1527⟩,⟨(R Z2353 u38 38),(R (R Z6943 u16 16) u80 80),(R Z2353 u38 38),(R Z2353 u38 38)⟩,(R (R Z3258 u123 123) u128 128)⟩,⟨⟨Z887,Z4422,Z887,Z887⟩,⟨Z1760,Z5340,Z1760,Z1760⟩,⟨Z2547,(R (R Z7261 u52 52) u116 116),Z2547,Z2547⟩,Z3449⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3749,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u21 Z1162 21),Z4590,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u101 Z2000 101),Z5712,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2843,(R (R Z7656 u52 52) u116 116),Z2843,Z2843⟩⟩,⟨⟨Z482,Z4098,Z482,Z482⟩,⟨(R u91 Z1390 91),Z4720,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2256 108),(R (R Z6749 u16 16) u80 80),(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z3052⟩,⟨⟨Z689,Z4244,Z689,Z689⟩,⟨(R u86 Z1546 86),Z5126,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2388,(R (R Z7038 u16 16) u80 80),Z2388,Z2388⟩,(R u64 Z3276 64)⟩,⟨⟨Z924,Z4456,Z924,Z924⟩,⟨Z1819,Z5388,Z1819,Z1819⟩,⟨(R Z2590 u116 116),Z7341,(R Z2590 u116 116),(R Z2590 u116 116)⟩,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3546,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z933,Z4466,Z933,Z933⟩,⟨(R u108 Z1846 108),Z5400,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2606,(R (R Z7384 u52 52) u116 116),Z2606,Z2606⟩⟩,⟨⟨(R u72 Z172 72),Z3757,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1184,Z4600,Z1184,Z1184⟩,⟨(R (R Z2034 u8 8) u38 38),Z5718,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨Z2854,(R (R Z7682 u52 52) u116 116),Z2854,Z2854⟩⟩,⟨⟨Z497,Z4108,Z497,Z497⟩,⟨(R u27 Z1397 27),Z4730,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2261 108),(R (R Z6760 u52 52) u116 116),(R u108 Z2261 108),(R u108 Z2261 108)⟩,(R u57 Z3106 57)⟩,⟨⟨(R Z697 u16 16),Z4258,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u27 Z1559 27),Z5135,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2403,(R (R Z7068 u16 16) u80 80),Z2403,Z2403⟩,(R u64 Z3281 64)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3594,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z995,Z4506,Z995,Z995⟩,⟨(R u101 Z1890 101),Z5544,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z7429 u16 16) u80 80),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨Z300,Z3818,Z300,Z300⟩,⟨(R u86 Z1229 86),Z4634,(R u86 Z1229 86),(R u86 Z1229 86)⟩,⟨(R u121 Z2096 121),Z5752,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2888,(R (R Z7787 u52 52) u116 116),Z2888,Z2888⟩⟩,⟨⟨(R u91 Z548 91),Z4144,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1429 91),Z5000,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u37 Z2278 37),Z6800,(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3158⟩,⟨⟨Z724,Z4298,Z724,Z724⟩,⟨(R u91 Z1598 91),Z5179,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2431,(R (R Z7159 u52 52) u116 116),Z2431,Z2431⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3641,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1039 u116 116),Z4538,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u101 Z1934 101),Z5604,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R (R Z2777 u22 22) u38 38),(R (R Z7450 u16 16) u80 80),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R u72 Z392 72),Z3862,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u72 Z1246 72),Z4666,(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨(R u108 Z2154 108),Z5801,(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u108 Z606 108),Z4176,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1504,Z5057,Z1504,Z1504⟩,⟨Z2329,(R (R Z6913 u52 52) u116 116),Z2329,Z2329⟩,(R Z3205 u128 128)⟩,⟨⟨(R Z775 u80 80),Z4396,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5294,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u57 Z2493 57),(R (R Z7197 u16 16) u80 80),(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3415⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3715,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u86 Z1141 86),Z4570,(R u86 Z1141 86),(R u86 Z1141 86)⟩,⟨(R u37 Z1973 37),Z5684,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2824,(R (R Z7480 u16 16) u80 80),Z2824,Z2824⟩⟩,⟨⟨(R u65 Z443 65),Z4074,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1356 u89 89),Z4698,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R u108 Z2198 108),Z5864,(R u108 Z2198 108),(R u108 Z2198 108)⟩,(R u121 Z2973 121)⟩,⟨⟨Z668,Z4220,Z668,Z668⟩,⟨(R u86 Z1534 86),Z5086,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2368,Z6980,Z2368,Z2368⟩,(R u64 Z3265 64)⟩,⟨⟨(R Z908 u22 22),Z4432,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1773,Z5366,Z1773,Z1773⟩,⟨Z2561,(R (R Z7288 u52 52) u116 116),Z2561,Z2561⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3564,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u27 Z945 27),Z4474,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u108 Z1853 108),Z5406,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2632,(R (R Z7400 u16 16) u80 80),Z2632,Z2632⟩⟩,⟨⟨Z191,Z3776,Z191,Z191⟩,⟨(R Z1196 u85 85),Z4608,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u72 Z2052 72),Z5734,(R u72 Z2052 72),(R u72 Z2052 72)⟩,⟨Z2858,(R (R Z7719 u52 52) u116 116),Z2858,Z2858⟩⟩,⟨⟨Z506,Z4116,Z506,Z506⟩,⟨(R u27 Z1401 27),Z4925,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2265 108),(R (R Z6775 u52 52) u116 116),(R u108 Z2265 108),(R u108 Z2265 108)⟩,(R u57 Z3117 57)⟩,⟨⟨Z705,Z4270,Z705,Z705⟩,⟨(R u27 Z1566 27),Z5142,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2411,(R (R Z7073 u16 16) u80 80),Z2411,Z2411⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3602,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1010,Z4514,Z1010,Z1010⟩,⟨(R u101 Z1894 101),Z5569,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u37 (R u21 Z2719 21) 37),(R (R Z7434 u16 16) u80 80),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨(R Z326 u5 5),Z3825,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1234,Z4642,Z1234,Z1234⟩,⟨(R u121 Z2109 121),Z5771,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R (R Z2906 u116 116) u128 128),(R (R Z7812 u52 52) u116 116),(R (R Z2906 u116 116) u128 128),(R (R Z2906 u116 116) u128 128)⟩⟩,⟨⟨(R u91 Z557 91),Z4152,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u21 Z1455 21),Z5011,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u37 Z2291 37),Z6829,(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u64 Z3173 64)⟩,⟨⟨(R Z747 u16 16),Z4306,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1627 u16 16),Z5189,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2435,(R (R Z7168 u52 52) u116 116),Z2435,Z2435⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3661,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),Z4546,(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨(R u101 Z1938 101),Z5636,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2781,(R (R (R (R Z7457 u16 16) u52 52) u80 80) u116 116),Z2781,Z2781⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z3868,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨(R Z1328 u25 25),Z4674,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨(R u108 Z2158 108),Z5819,(R u108 Z2158 108),(R u108 Z2158 108)⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩,⟨⟨Z618,Z4184,Z618,Z618⟩,⟨Z1512,Z5066,Z1512,Z1512⟩,⟨Z2336,(R (R Z6935 u16 16) u80 80),Z2336,Z2336⟩,(R Z3210 u128 128)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4406,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1712,Z5308,Z1712,Z1712⟩,⟨(R u121 Z2516 121),Z7209,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3722,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u86 (R Z1146 u85 85) 86),Z4578,(R u86 (R Z1146 u85 85) 86),(R u86 (R Z1146 u85 85) 86)⟩,⟨(R u101 Z1987 101),Z5699,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2831,(R (R Z7486 u16 16) u80 80),Z2831,Z2831⟩⟩,⟨⟨Z462,Z4082,Z462,Z462⟩,⟨(R u27 Z1374 27),Z4706,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R Z2222 u123 123),Z5872,(R Z2222 u123 123),(R Z2222 u123 123)⟩,(R u121 Z2977 121)⟩,⟨⟨Z676,Z4228,Z676,Z676⟩,⟨Z1539,Z5108,Z1539,Z1539⟩,⟨Z2377,(R (R Z7005 u52 52) u116 116),Z2377,Z2377⟩,(R u64 Z3269 64)⟩,⟨⟨Z913,Z4442,Z913,Z913⟩,⟨Z1791,Z5372,Z1791,Z1791⟩,⟨Z2577,(R (R Z7299 u16 16) u80 80),Z2577,Z2577⟩,Z3509⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3572,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u91 Z970 91),Z4486,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u108 Z1862 108),Z5413,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R (R Z2641 u116 116) u123 123),(R (R Z7406 u16 16) u80 80),(R (R Z2641 u116 116) u123 123),(R (R Z2641 u116 116) u123 123)⟩⟩,⟨⟨Z247,Z3789,Z247,Z247⟩,⟨Z1201,Z4616,Z1201,Z1201⟩,⟨(R u72 Z2056 72),Z5739,(R u72 Z2056 72),(R u72 Z2056 72)⟩,⟨Z2863,(R (R Z7755 u52 52) u116 116),Z2863,Z2863⟩⟩,⟨⟨Z510,Z4126,Z510,Z510⟩,⟨(R u91 Z1421 91),Z4977,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2269 108),(R (R Z6784 u16 16) u80 80),(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R u121 Z3137 121)⟩,⟨⟨Z716,Z4278,Z716,Z716⟩,⟨(R u91 Z1584 91),Z5153,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2418,(R (R (R (R Z7078 u16 16) u52 52) u80 80) u116 116),Z2418,Z2418⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3615,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1015 u52 52),Z4522,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u101 Z1898 101),Z5588,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u101 Z2738 101),(R (R (R (R Z7440 u16 16) u52 52) u80 80) u116 116),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z352,Z3839,Z352,Z352⟩,⟨(R u86 Z1238 86),Z4650,(R u86 Z1238 86),(R u86 Z1238 86)⟩,⟨Z2134,Z5783,Z2134,Z2134⟩,⟨(R (R Z2910 u116 116) u128 128),(R (R Z7837 u52 52) u116 116),(R (R Z2910 u116 116) u128 128),(R (R Z2910 u116 116) u128 128)⟩⟩,⟨⟨(R Z586 u16 16),Z4160,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1483,Z5040,Z1483,Z1483⟩,⟨(R u101 Z2310 101),Z6854,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3183⟩,⟨⟨Z765,Z4370,Z765,Z765⟩,⟨(R (R Z1655 u80 80) u128 128),Z5198,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u64 Z2449 64),(R (R Z7184 u52 52) u116 116),(R u64 Z2449 64),(R u64 Z2449 64)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3690,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u86 Z1133 86),Z4554,(R u86 Z1133 86),(R u86 Z1133 86)⟩,⟨(R u37 Z1959 37),Z5650,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u86 Z2792 86),(R (R (R (R Z7464 u16 16) u52 52) u80 80) u116 116),(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨(R (R u72 Z405 72) u80 80),Z4050,(R (R u72 Z405 72) u80 80),(R (R u72 Z405 72) u80 80)⟩,⟨Z1345,Z4682,Z1345,Z1345⟩,⟨Z2168,Z5843,Z2168,Z2168⟩,(R u57 Z2949 57)⟩,⟨⟨(R Z640 u5 5),Z4198,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R Z1524 u22 22),Z5076,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨Z2348,(R (R Z6940 u16 16) u80 80),Z2348,Z2348⟩,Z3251⟩,⟨⟨(R u65 Z872 65),Z4414,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R Z1737 u38 38),Z5330,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u121 Z2532 121),Z7242,(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3441⟩⟩,⟨⟨⟨Z141,Z3743,Z141,Z141⟩,⟨(R u21 Z1152 21),Z4586,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u101 Z1997 101),Z5706,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2839,(R (R Z7553 u52 52) u116 116),Z2839,Z2839⟩⟩,⟨⟨Z475,Z4090,Z475,Z475⟩,⟨(R u91 Z1381 91),Z4714,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2253 108),(R (R Z6733 u16 16) u80 80),(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u121 Z2981 121)⟩,⟨⟨Z680,Z4238,Z680,Z680⟩,⟨(R u86 Z1543 86),Z5123,(R u86 Z1543 86),(R u86 Z1543 86)⟩,⟨Z2381,Z7029,Z2381,Z2381⟩,(R u64 Z3273 64)⟩,⟨⟨(R u86 Z920 86),Z4450,(R u86 Z920 86),(R u86 Z920 86)⟩,⟨Z1815,Z5380,Z1815,Z1815⟩,⟨Z2587,(R (R Z7304 u16 16) u80 80),Z2587,Z2587⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3578,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z982 91),Z4498,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1883 37),Z5417,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R Z2646 u123 123),(R (R Z7424 u16 16) u80 80),(R Z2646 u123 123),(R Z2646 u123 123)⟩⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),Z3813,(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨Z1219,Z4624,Z1219,Z1219⟩,⟨(R u57 Z2070 57),Z5748,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u64 Z2873 64),(R (R Z7764 u52 52) u116 116),(R u64 Z2873 64),(R u64 Z2873 64)⟩⟩,⟨⟨(R u27 Z522 27),Z4136,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1425 91),Z4993,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2273 108),(R (R (R (R Z6789 u16 16) u52 52) u80 80) u116 116),(R u108 Z2273 108),(R u108 Z2273 108)⟩,(R u121 Z3144 121)⟩,⟨⟨(R Z720 u80 80),Z4288,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u91 Z1591 91),Z5174,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2427,(R (R Z7124 u52 52) u116 116),Z2427,Z2427⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3633,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1029,Z4530,Z1029,Z1029⟩,⟨(R u101 Z1903 101),Z5595,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2758,(R (R Z7445 u16 16) u80 80),Z2758,Z2758⟩⟩,⟨⟨(R u72 Z385 72),Z3858,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R u86 Z1242 86),Z4658,(R u86 Z1242 86),(R u86 Z1242 86)⟩,⟨(R u108 Z2144 108),Z5787,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u57 Z2926 57),(R (R Z7849 u52 52) u116 116),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z593,Z4168,Z593,Z593⟩,⟨(R (R Z1499 u85 85) u89 89),Z5053,(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨(R u101 Z2317 101),(R (R Z6878 u52 52) u116 116),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3201⟩,⟨⟨(R Z771 u80 80),Z4386,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5258,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u108 Z2472 108),(R (R Z7192 u16 16) u80 80),(R u108 Z2472 108),(R u108 Z2472 108)⟩,Z3386⟩⟩,⟨⟨⟨Z87,Z3696,Z87,Z87⟩,⟨(R u86 Z1137 86),Z4562,(R u86 Z1137 86),(R u86 Z1137 86)⟩,⟨(R u37 Z1969 37),Z5656,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2800,(R (R (R (R Z7475 u16 16) u52 52) u80 80) u116 116),Z2800,Z2800⟩⟩,⟨⟨(R Z429 u25 25),Z4060,(R Z429 u25 25),(R Z429 u25 25)⟩,⟨Z1352,Z4690,Z1352,Z1352⟩,⟨(R (R Z2193 u44 44) u59 59),Z5850,(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,(R u57 Z2953 57)⟩,⟨⟨Z645,Z4210,Z645,Z645⟩,⟨(R u86 Z1528 86),Z5081,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R Z2354 u38 38),(R (R Z6944 u16 16) u80 80),(R Z2354 u38 38),(R Z2354 u38 38)⟩,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨Z898,Z4424,Z898,Z898⟩,⟨Z1761,Z5345,Z1761,Z1761⟩,⟨Z2548,Z7263,Z2548,Z2548⟩,Z3456⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3750,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u21 Z1164 21),Z4592,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2011,Z5713,Z2011,Z2011⟩,⟨Z2847,(R (R Z7663 u52 52) u116 116),Z2847,Z2847⟩⟩,⟨⟨Z485,Z4100,Z485,Z485⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z4722,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R u108 Z2257 108),Z6750,(R u108 Z2257 108),(R u108 Z2257 108)⟩,(R (R (R Z3076 u44 44) u52 52) u59 59)⟩,⟨⟨Z690,Z4246,Z690,Z690⟩,⟨Z1549,Z5127,Z1549,Z1549⟩,⟨Z2389,(R (R Z7049 u52 52) u116 116),Z2389,Z2389⟩,(R u64 Z3277 64)⟩,⟨⟨Z925,Z4458,Z925,Z925⟩,⟨Z1822,Z5389,Z1822,Z1822⟩,⟨(R Z2591 u116 116),Z7348,(R Z2591 u116 116),(R Z2591 u116 116)⟩,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3550,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z936,Z4468,Z936,Z936⟩,⟨Z1848,Z5401,Z1848,Z1848⟩,⟨(R (R Z2616 u52 52) u59 59),(R (R Z7388 u52 52) u116 116),(R (R Z2616 u52 52) u59 59),(R (R Z2616 u52 52) u59 59)⟩⟩,⟨⟨(R u72 Z184 72),Z3763,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1193,Z4602,Z1193,Z1193⟩,⟨(R (R Z2035 u8 8) u38 38),Z5721,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨Z2855,Z7685,Z2855,Z2855⟩⟩,⟨⟨Z498,Z4110,Z498,Z498⟩,⟨(R u27 Z1398 27),Z4732,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2262 108),(R (R Z6764 u16 16) u80 80),(R u108 Z2262 108),(R u108 Z2262 108)⟩,(R u57 Z3110 57)⟩,⟨⟨Z702,Z4262,Z702,Z702⟩,⟨(R u27 Z1560 27),Z5136,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2404,(R (R Z7070 u16 16) u80 80),Z2404,Z2404⟩,(R u64 Z3282 64)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3595,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1001,Z4508,Z1001,Z1001⟩,⟨(R u101 Z1891 101),Z5547,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u37 Z2712 37),(R (R (R (R Z7430 u16 16) u52 52) u80 80) u116 116),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3820,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u86 (R u72 Z1230 72) 86),Z4636,(R u86 (R u72 Z1230 72) 86),(R u86 (R u72 Z1230 72) 86)⟩,⟨(R u121 Z2100 121),Z5760,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2889,(R (R Z7791 u52 52) u116 116),Z2889,Z2889⟩⟩,⟨⟨(R u91 Z550 91),Z4146,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1430 91),Z5005,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u37 Z2281 37),(R (R Z6802 u52 52) u116 116),(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3166⟩,⟨⟨Z739,Z4300,Z739,Z739⟩,⟨Z1603,Z5182,Z1603,Z1603⟩,⟨Z2432,(R (R Z7163 u52 52) u116 116),Z2432,Z2432⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3642,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1040 u116 116),Z4540,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u101 Z1935 101),Z5616,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z7451 u16 16) u80 80),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u72 Z395 72),Z3863,(R u72 Z395 72),(R u72 Z395 72)⟩,⟨(R u72 Z1247 72),Z4668,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R u108 Z2155 108),Z5812,(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u108 Z607 108),Z4178,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1506,Z5061,Z1506,Z1506⟩,⟨Z2330,(R (R Z6917 u16 16) u80 80),Z2330,Z2330⟩,(R Z3206 u128 128)⟩,⟨⟨Z776,Z4398,Z776,Z776⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5295,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u57 Z2497 57),(R (R (R (R Z7198 u16 16) u52 52) u80 80) u116 116),(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3716,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u86 (R Z1142 u85 85) 86),Z4572,(R u86 (R Z1142 u85 85) 86),(R u86 (R Z1142 u85 85) 86)⟩,⟨(R u37 Z1974 37),Z5689,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2827,(R (R Z7481 u16 16) u80 80),Z2827,Z2827⟩⟩,⟨⟨(R u65 Z450 65),Z4076,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1357 u89 89),Z4700,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨(R u108 Z2201 108),Z5869,(R u108 Z2201 108),(R u108 Z2201 108)⟩,(R u121 Z2974 121)⟩,⟨⟨Z669,Z4222,Z669,Z669⟩,⟨(R u86 Z1535 86),Z5087,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2371,(R (R Z6988 u52 52) u116 116),Z2371,Z2371⟩,(R u64 Z3266 64)⟩,⟨⟨(R Z909 u22 22),Z4434,(R Z909 u22 22),(R Z909 u22 22)⟩,⟨Z1787,Z5369,Z1787,Z1787⟩,⟨(R Z2563 u52 52),(R (R Z7296 u16 16) u80 80),(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3568,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u27 Z954 27),Z4476,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u108 Z1855 108),Z5407,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2633,(R (R Z7401 u16 16) u80 80),Z2633,Z2633⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3780,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1197 u85 85),Z4610,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u72 Z2053 72),Z5735,(R u72 Z2053 72),(R u72 Z2053 72)⟩,⟨Z2859,(R (R Z7723 u52 52) u116 116),Z2859,Z2859⟩⟩,⟨⟨Z507,Z4118,Z507,Z507⟩,⟨(R u27 Z1402 27),Z4940,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2266 108),(R (R Z6781 u16 16) u80 80),(R u108 Z2266 108),(R u108 Z2266 108)⟩,(R u57 Z3118 57)⟩,⟨⟨Z706,Z4272,Z706,Z706⟩,⟨(R u27 Z1570 27),Z5144,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2414,(R (R Z7074 u16 16) u80 80),Z2414,Z2414⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3603,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1011 u52 52),Z4516,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u101 Z1895 101),Z5570,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u101 Z2729 101),(R (R Z7435 u16 16) u80 80),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u72 Z331 72),Z3830,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u72 Z1235 72),Z4644,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z2112,Z5772,Z2112,Z2112⟩,⟨(R (R Z2907 u116 116) u128 128),(R (R Z7813 u52 52) u116 116),(R (R Z2907 u116 116) u128 128),(R (R Z2907 u116 116) u128 128)⟩⟩,⟨⟨(R u91 Z558 91),Z4154,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u21 Z1467 21),Z5020,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2299,(R (R Z6835 u52 52) u116 116),Z2299,Z2299⟩,(R u64 Z3174 64)⟩,⟨⟨(R Z749 u16 16),Z4308,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1643,Z5190,Z1643,Z1643⟩,⟨Z2437,(R (R Z7173 u16 16) u80 80),Z2437,Z2437⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3663,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),Z4548,(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R u101 Z1939 101),Z5637,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u86 Z2786 86),(R (R Z7458 u16 16) u80 80),(R u86 Z2786 86),(R u86 Z2786 86)⟩⟩,⟨⟨(R u72 Z402 72),Z3875,(R u72 Z402 72),(R u72 Z402 72)⟩,⟨(R Z1329 u25 25),Z4676,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u108 Z2159 108),Z5834,(R u108 Z2159 108),(R u108 Z2159 108)⟩,Z2946⟩,⟨⟨Z621,Z4186,Z621,Z621⟩,⟨Z1513,Z5072,Z1513,Z1513⟩,⟨Z2341,(R (R Z6936 u16 16) u80 80),Z2341,Z2341⟩,Z3211⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4408,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1726,Z5309,Z1726,Z1726⟩,⟨(R u121 Z2519 121),(R (R Z7211 u52 52) u116 116),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3436⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3724,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1148,Z4580,Z1148,Z1148⟩,⟨(R u101 Z1988 101),Z5703,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨Z2833,Z7516,Z2833,Z2833⟩⟩,⟨⟨Z463,Z4084,Z463,Z463⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z4708,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R u108 Z2250 108),(R (R Z6716 u16 16) u80 80),(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R u121 Z2978 121)⟩,⟨⟨Z677,Z4230,Z677,Z677⟩,⟨(R u86 Z1540 86),Z5111,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨Z2378,(R (R Z7012 u52 52) u116 116),Z2378,Z2378⟩,(R u64 Z3270 64)⟩,⟨⟨(R u86 Z914 86),Z4444,(R u86 Z914 86),(R u86 Z914 86)⟩,⟨Z1812,Z5375,Z1812,Z1812⟩,⟨Z2584,(R (R Z7301 u16 16) u80 80),Z2584,Z2584⟩,Z3510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3574,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z971 91),Z4488,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1867 u116 116),Z5414,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R (R Z2642 u116 116) u123 123),(R (R (R (R Z7407 u16 16) u52 52) u80 80) u116 116),(R (R Z2642 u116 116) u123 123),(R (R Z2642 u116 116) u123 123)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3792,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1206,Z4618,Z1206,Z1206⟩,⟨(R u72 Z2057 72),Z5741,(R u72 Z2057 72),(R u72 Z2057 72)⟩,⟨(R u64 Z2867 64),Z7757,(R u64 Z2867 64),(R u64 Z2867 64)⟩⟩,⟨⟨Z511,Z4127,Z511,Z511⟩,⟨(R u91 Z1422 91),Z4978,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2270 108),(R (R Z6785 u16 16) u80 80),(R u108 Z2270 108),(R u108 Z2270 108)⟩,(R u121 Z3138 121)⟩,⟨⟨Z717,Z4280,Z717,Z717⟩,⟨(R u91 Z1585 91),Z5156,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2420,(R (R Z7079 u16 16) u80 80),Z2420,Z2420⟩,Z3331⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3616,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1016,Z4524,Z1016,Z1016⟩,⟨(R u101 Z1899 101),Z5589,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u101 Z2740 101),(R (R Z7441 u16 16) u80 80),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u72 Z380 72),Z3840,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u86 (R u72 Z1239 72) 86),Z4652,(R u86 (R u72 Z1239 72) 86),(R u86 (R u72 Z1239 72) 86)⟩,⟨Z2135,Z5784,Z2135,Z2135⟩,⟨(R (R Z2911 u116 116) u128 128),(R (R Z7838 u52 52) u116 116),(R (R Z2911 u116 116) u128 128),(R (R Z2911 u116 116) u128 128)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4162,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R (R Z1494 u85 85) u89 89),Z5041,(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨(R u101 Z2311 101),(R (R Z6859 u52 52) u116 116),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3192⟩,⟨⟨Z766,Z4378,Z766,Z766⟩,⟨(R (R Z1656 u80 80) u128 128),Z5235,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u108 Z2462 108),(R (R Z7188 u16 16) u80 80),(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3691,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u86 Z1134 86),Z4556,(R u86 Z1134 86),(R u86 Z1134 86)⟩,⟨(R u37 Z1960 37),Z5651,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u86 Z2794 86),(R (R Z7465 u16 16) u80 80),(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨Z406,Z4052,Z406,Z406⟩,⟨Z1347,Z4684,Z1347,Z1347⟩,⟨Z2170,Z5847,Z2170,Z2170⟩,(R u57 Z2950 57)⟩,⟨⟨(R Z642 u5 5),Z4202,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R Z1525 u22 22),Z5077,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R Z2350 u38 38),(R (R Z6941 u16 16) u80 80),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3252⟩,⟨⟨(R (R Z878 u85 85) u89 89),Z4416,(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨Z1755,Z5333,Z1755,Z1755⟩,⟨Z2537,(R (R Z7244 u52 52) u116 116),Z2537,Z2537⟩,Z3443⟩⟩,⟨⟨⟨Z157,Z3746,Z157,Z157⟩,⟨Z1158,Z4587,Z1158,Z1158⟩,⟨(R u101 Z1998 101),Z5710,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2840,(R (R Z7639 u52 52) u116 116),Z2840,Z2840⟩⟩,⟨⟨Z478,Z4094,Z478,Z478⟩,⟨(R u91 Z1387 91),Z4716,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2254 108),(R (R Z6744 u52 52) u116 116),(R u108 Z2254 108),(R u108 Z2254 108)⟩,(R u121 Z2982 121)⟩,⟨⟨Z681,Z4240,Z681,Z681⟩,⟨(R u86 Z1544 86),Z5124,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨Z2382,(R (R Z7031 u52 52) u116 116),Z2382,Z2382⟩,(R u64 Z3274 64)⟩,⟨⟨(R u86 Z921 86),Z4452,(R u86 Z921 86),(R u86 Z921 86)⟩,⟨Z1817,Z5381,Z1817,Z1817⟩,⟨(R Z2588 u116 116),Z7309,(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3579,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z985,Z4500,Z985,Z985⟩,⟨(R u37 Z1885 37),Z5529,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2700,(R (R Z7425 u16 16) u80 80),Z2700,Z2700⟩⟩,⟨⟨(R u86 (R u72 Z285 72) 86),Z3814,(R u86 (R u72 Z285 72) 86),(R u86 (R u72 Z285 72) 86)⟩,⟨(R (R Z1224 u8 8) u22 22),Z4626,(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨(R u57 Z2076 57),Z5749,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u64 Z2874 64),(R (R Z7772 u52 52) u116 116),(R u64 Z2874 64),(R u64 Z2874 64)⟩⟩,⟨⟨(R u27 Z531 27),Z4138,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1426 91),Z4995,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2274 108),(R (R Z6790 u16 16) u80 80),(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R u121 Z3149 121)⟩,⟨⟨(R Z721 u80 80),Z4290,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u91 Z1592 91),Z5175,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2428,(R (R Z7133 u52 52) u116 116),Z2428,Z2428⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3635,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1036,Z4532,Z1036,Z1036⟩,⟨(R u101 Z1904 101),Z5596,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2764,(R (R Z7447 u16 16) u80 80),Z2764,Z2764⟩⟩,⟨⟨(R u72 Z386 72),Z3859,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u86 (R u72 Z1243 72) 86),Z4660,(R u86 (R u72 Z1243 72) 86),(R u86 (R u72 Z1243 72) 86)⟩,⟨(R u108 Z2145 108),Z5788,(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩,⟨⟨(R u108 Z595 108),Z4170,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1500,Z5054,Z1500,Z1500⟩,⟨(R u101 Z2320 101),(R (R Z6886 u16 16) u80 80),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3202⟩,⟨⟨(R Z772 u80 80),Z4388,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5266,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R (R Z2485 u80 80) u128 128),(R (R Z7193 u16 16) u80 80),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,Z3388⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3707,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u86 Z1138 86),Z4564,(R u86 Z1138 86),(R u86 Z1138 86)⟩,⟨(R u37 Z1970 37),Z5659,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2806,(R (R Z7476 u16 16) u80 80),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z434 65),Z4066,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1353,Z4692,Z1353,Z1353⟩,⟨(R (R Z2194 u44 44) u59 59),Z5851,(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩,(R u57 Z2954 57)⟩,⟨⟨Z648,Z4212,Z648,Z648⟩,⟨Z1529,Z5083,Z1529,Z1529⟩,⟨(R Z2355 u38 38),Z6948,(R Z2355 u38 38),(R Z2355 u38 38)⟩,(R (R Z3260 u123 123) u128 128)⟩,⟨⟨(R Z904 u22 22),Z4426,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1762,Z5352,Z1762,Z1762⟩,⟨Z2551,(R (R Z7279 u52 52) u116 116),Z2551,Z2551⟩,Z3460⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3752,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1167,Z4594,Z1167,Z1167⟩,⟨Z2028,Z5714,Z2028,Z2028⟩,⟨Z2850,(R (R Z7674 u52 52) u116 116),Z2850,Z2850⟩⟩,⟨⟨Z486,Z4102,Z486,Z486⟩,⟨Z1394,Z4724,Z1394,Z1394⟩,⟨(R u108 Z2258 108),Z6752,(R u108 Z2258 108),(R u108 Z2258 108)⟩,(R u108 Z3094 108)⟩,⟨⟨Z691,Z4248,Z691,Z691⟩,⟨Z1553,Z5131,Z1553,Z1553⟩,⟨Z2392,(R (R Z7053 u16 16) u80 80),Z2392,Z2392⟩,(R u64 Z3278 64)⟩,⟨⟨(R u86 Z926 86),Z4460,(R u86 Z926 86),(R u86 Z926 86)⟩,⟨Z1825,Z5397,Z1825,Z1825⟩,⟨Z2592,(R (R Z7349 u52 52) u116 116),Z2592,Z2592⟩,Z3539⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32307 ok32307)
