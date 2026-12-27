import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s35227 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 70926889525313) (lf 155653) (lf 155653)) (node (lf 7046766629) (lf 8855464059666025971736) (lf 7046766629) (lf 7046766629)) (node (lf 9445602264933595545760) (lf 9298276031209849946212) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 132506789404901) (lf 738671708655091732) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1204243) (lf 3359007) (lf 1204243) (lf 1204243)) (node (lf 16040468655) (lf 7895981175048344272936) (lf 16040468655) (lf 16040468655)) (node (lf 6510223437) (lf 1112518861070893088) (lf 6510223437) (lf 6510223437)) (node (lf 110621361578709332567834702) (lf 9445579730438756728864) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 1270046982769180690) (lf 3342685) (lf 1270046982769180690) (lf 1270046982769180690)) (node (lf 1515687) (lf 8486529186987256873000) (lf 1515687) (lf 1515687)) (node (lf 105181121531399715726983244) (lf 1071965574978715718) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 9445818464106941382832) (lf 9445777891021384646692) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 106113677910169) (lf 9371648634557661675544) (lf 106113677910169) (lf 106113677910169)) (node (lf 95509714830349899516968988) (lf 7379535397975390371892) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 15772442787) (lf 8117306059743079727116) (lf 15772442787) (lf 15772442787)) (node (lf 17114816731) (lf 9445804925813288452156) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 1089541) (lf 141304224751809) (lf 1089541) (lf 1089541)) (node (lf 3959808035) (lf 8486258964412544385052) (lf 3959808035) (lf 3959808035)) (node (lf 47834058006599) (lf 1112492471449255948) (lf 47834058006599) (lf 47834058006599)) (node (lf 136904835670185) (lf 8117414150532183326740) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 83418980840616371656237074) (lf 3440943) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 91882494649641645491191848) (lf 6862999535715749363752) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 14832804051) (lf 1044933530847346724) (lf 14832804051) (lf 14832804051)) (node (lf 1144046262788341934) (lf 1062937480238137376) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 33537319477269) (lf 3244399) (lf 33537319477269) (lf 33537319477269)) (node (lf 4362543145) (lf 6862999537914772619308) (lf 4362543145) (lf 4362543145)) (node (lf 1008927827197329564) (lf 1112519963803762768) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 1859763) (lf 936845485422542896) (lf 1859763) (lf 1859763))) (node (node (lf 11208532131) (lf 9297915701458217795608) (lf 11208532131) (lf 11208532131)) (node (lf 9298023808193998979228) (lf 9298194943326812946490) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 16443580645) (lf 846753701665669132) (lf 16443580645) (lf 16443580645)) (node (lf 68726792364093) (lf 9445795924111591833670) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1368199) (lf 3260675) (lf 1368199) (lf 1368199)) (node (lf 33538393350181) (lf 8855274910680699322396) (lf 33538393350181) (lf 33538393350181)) (node (lf 57730333810761) (lf 1153057303689166860) (lf 57730333810761) (lf 57730333810761)) (node (lf 62129722712165) (lf 1062930883168370708) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 7822230220957885309074) (lf 3326269) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 434227) (lf 9371783751342576058408) (lf 434227) (lf 434227)) (node (lf 48934106603545) (lf 1112510066051481648) (lf 48934106603545) (lf 48934106603545)) (node (lf 70926084186161) (lf 792723700276658212) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 121508719730837) (lf 3473785) (lf 121508719730837) (lf 121508719730837)) (node (lf 499771) (lf 9298023798844391161900) (lf 499771) (lf 499771)) (node (lf 139653010866334) (lf 1071986465699643500) (lf 139653010866334) (lf 139653010866334)) (node (lf 16980549845) (lf 8781695110963702595632) (lf 16980549845) (lf 16980549845))) (node (node (lf 125905692565667) (lf 8412526029114077249560) (lf 125905692565667) (lf 125905692565667)) (node (lf 17114325179) (lf 9298276011418640646208) (lf 17114325179) (lf 17114325179)) (node (lf 131407143526599) (lf 8707800028486463782924) (lf 131407143526599) (lf 131407143526599)) (node (lf 139104664395965) (lf 1044956066809086040) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 11745353863) (lf 3260685) (lf 11745353863) (lf 11745353863)) (node (lf 103915460010125) (lf 9298239962830412316700) (lf 103915460010125) (lf 103915460010125)) (node (lf 876635) (lf 846764694902824992) (lf 876635) (lf 876635)) (node (lf 139104127639725) (lf 6936768493214165762080) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 2214797333) (lf 3260747) (lf 2214797333) (lf 2214797333)) (node (lf 101716973625493) (lf 7896161319033439420456) (lf 101716973625493) (lf 101716973625493)) (node (lf 103972048137830297584074776) (lf 135802303217724) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 141303419363505) (lf 8560181053094384680996) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1302679) (lf 954855485616971816) (lf 1302679) (lf 1302679)) (node (lf 33539064438813) (lf 9298185928430976794668) (lf 33539064438813) (lf 33539064438813)) (node (lf 15101304993) (lf 6051252709085342334988) (lf 15101304993) (lf 15101304993)) (node (lf 113643749955258445950812216) (lf 8781587031169715273788) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 6912598055) (lf 7896161310237346398232) (lf 6912598055) (lf 6912598055)) (node (lf 106115691421857) (lf 9150548947436481200212) (lf 106115691421857) (lf 106115691421857)) (node (lf 57731273269289) (lf 9445795892225754628108) (lf 57731273269289) (lf 57731273269289)) (lf 17114718399)))) (node (node (node (node (lf 286727) (lf 70926620958785) (lf 286727) (lf 286727)) (node (lf 128104984289447) (lf 9150620972045170425880) (lf 128104984289447) (lf 128104984289447)) (node (lf 581699) (lf 9372081028500401651824) (lf 581699) (lf 581699)) (node (lf 136905372803303) (lf 6936768486617095995412) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 188435) (lf 3326241) (lf 188435) (lf 188435)) (node (lf 1450033) (lf 8855211866882985787432) (lf 1450033) (lf 1450033)) (node (lf 131956429430984) (lf 1153057305031344160) (lf 131956429430984) (lf 131956429430984)) (node (lf 140203907735787) (lf 8560181050895361425440) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1270064576834289682) (lf 3539297) (lf 1270064576834289682) (lf 1270064576834289682)) (node (lf 1466535) (lf 9371972902526925963304) (lf 1466535) (lf 1466535)) (node (lf 105181121517887267174711324) (lf 114357195964496) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 2056437) (lf 7674692308155511570480) (lf 2056437) (lf 2056437))) (node (node (lf 123705863938201) (lf 6420223625954293252120) (lf 123705863938201) (lf 123705863938201)) (node (lf 139101174472885) (lf 8265006135112823734324) (lf 139101174472885) (lf 139101174472885)) (node (lf 59930430971941) (lf 9445471633052583362572) (lf 59930430971941) (lf 59930430971941)) (node (lf 2072701) (lf 8707800060372300988486) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1409392645) (lf 141303956250817) (lf 1409392645) (lf 1409392645)) (node (lf 1342130966965354530) (lf 9371702679952213475356) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 127008023060679) (lf 1112503466565697548) (lf 127008023060679) (lf 127008023060679)) (node (lf 9150666052578913616040) (lf 7674737328758622568468) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 99516071190675) (lf 3375413) (lf 99516071190675) (lf 99516071190675)) (node (lf 132503030849705) (lf 8412526037910170271784) (lf 132503030849705) (lf 132503030849705)) (node (lf 14832803989) (lf 1153019921904435236) (lf 14832803989) (lf 14832803989)) (node (lf 70926084202605) (lf 8707854082677108604960) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 33537050976269) (lf 3375473) (lf 33537050976269) (lf 33537050976269)) (node (lf 12416622761) (lf 9150395803058917769260) (lf 12416622761) (lf 12416622761)) (node (lf 15101288663) (lf 130853897093208) (lf 15101288663) (lf 15101288663)) (node (lf 8121131109) (lf 8781587024572645507120) (lf 8121131109) (lf 8121131109))) (node (node (lf 1351717) (lf 7822194189957278826520) (lf 1351717) (lf 1351717)) (node (lf 4228341807) (lf 9298059838636526469184) (lf 4228341807) (lf 4228341807)) (node (lf 16443547813) (lf 8781496932788888633356) (lf 16443547813) (lf 16443547813)) (node (lf 141304224768237) (lf 1071971067906162768) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 598023) (lf 3514795) (lf 598023) (lf 598023)) (node (lf 59927477755949) (lf 9298023790048298139676) (lf 59927477755949) (lf 59927477755949)) (node (lf 14027399367) (lf 846775146168942612) (lf 14027399367) (lf 14027399367)) (node (lf 68726792429645) (lf 8781641052375011262484) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 5838725143) (lf 3408193) (lf 5838725143) (lf 5838725143)) (node (lf 1532083) (lf 8265006128515753967656) (lf 1532083) (lf 1532083)) (node (lf 66526426882121) (lf 1112518862144634928) (lf 66526426882121) (lf 66526426882121)) (node (lf 62129454063665) (lf 8781442902787499622436) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 990895282853224596) (lf 3391869) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 1126004373065261234) (lf 9298059827641410191404) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 70925010313305) (lf 1153057310131617900) (lf 70925010313305) (lf 70925010313305)) (node (lf 16443416757) (lf 9445804919216218685488) (lf 16443416757) (lf 16443416757))) (node (node (lf 125906229469349) (lf 8264979098121896673304) (lf 125906229469349) (lf 125906229469349)) (node (lf 1581121) (lf 8486466154184659615816) (lf 1581121) (lf 1581121)) (node (lf 9076870068535266164902) (lf 1044912086343942156) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 9445872513900345000124) (lf 1071986461069115480) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1425566) (lf 3195157) (lf 1425566) (lf 1425566)) (node (lf 846773498580074636) (lf 9372080982320913285148) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 6241787981) (lf 891811143248035872) (lf 6241787981) (lf 6241787981)) (node (lf 139104127590573) (lf 8117360113933724549152) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 84628054252200188107210772) (lf 3211601) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 134702859460773) (lf 9150539916047970631720) (lf 134702859460773) (lf 134702859460773)) (node (lf 745555) (lf 1062952878165819452) (lf 745555) (lf 745555)) (node (lf 132507057856689) (lf 8560226089090658467876) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 35736342749209) (lf 6641530511643681980440) (lf 35736342749209) (lf 35736342749209)) (node (lf 35738221977629) (lf 9150666019036560490540) (lf 35738221977629) (lf 35738221977629)) (node (lf 141302345474257) (lf 7674566187574735667212) (lf 141302345474257) (lf 141302345474257)) (node (lf 9445854497302812360888) (lf 1062952873400926268) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 15503532199) (lf 9150539907251877609496) (lf 15503532199) (lf 15503532199)) (node (lf 106115557171377) (lf 9150612004428334268512) (lf 106115557171377) (lf 106115557171377)) (node (lf 66527500738633) (lf 6936696429023057936404) (lf 66527500738633) (lf 66527500738633)) (lf 70927023841393)))) (node (node (node (node (lf 9518817198302440767492) (lf 141304359002361) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 128105521225897) (lf 9372062965723380514840) (lf 128105521225897) (lf 128105521225897)) (node (lf 14295834757) (lf 720652909616037900) (lf 14295834757) (lf 14295834757)) (node (lf 136905372803301) (lf 8117360107336654782484) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 945853788350218387) (lf 3309861) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 3288719401) (lf 7084333443002902364200) (lf 3288719401) (lf 3288719401)) (node (lf 14430150867) (lf 1112492473059868708) (lf 14430150867) (lf 14430150867)) (node (lf 140203907735727) (lf 936836689329520672) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 4093911069) (lf 3309929) (lf 4093911069) (lf 4093911069)) (node (lf 2023615) (lf 9371981909726180720680) (lf 2023615) (lf 2023615)) (node (lf 139103053766869) (lf 990906275217506384) (lf 139103053766869) (lf 139103053766869)) (node (lf 2056439) (lf 8707709976285125509168) (lf 2056439) (lf 2056439))) (node (node (lf 1008894837821505688) (lf 7379454317788934766616) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 139100905971885) (lf 8265006138411358617658) (lf 139100905971885) (lf 139100905971885)) (node (lf 15638241507) (lf 792710506137124876) (lf 15638241507) (lf 15638241507)) (node (lf 68727731888189) (lf 1062958370959065158) (lf 68727731888189) (lf 68727731888189)))) (node (node (node (lf 11074117765) (lf 9482770506747171700928) (lf 11074117765) (lf 11074117765)) (node (lf 3288702989) (lf 8412490002516081475612) (lf 3288702989) (lf 3288702989)) (node (lf 126458200121478) (lf 1112510063635562508) (lf 126458200121478) (lf 126458200121478)) (node (lf 909419) (lf 936830092259754004) (lf 909419) (lf 909419))) (node (node (lf 117110136283283) (lf 3408183) (lf 117110136283283) (lf 117110136283283)) (node (lf 132504104607917) (lf 9371756729744811786280) (lf 132504104607917) (lf 132504104607917)) (node (lf 48934106587207) (lf 1112497971423395888) (lf 48934106587207) (lf 48934106587207)) (node (lf 62129856913489) (lf 8781695102167609573408) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 88521223348365) (lf 3359091) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953526425) (lf 7379535393577343860780) (lf 12953526425) (lf 12953526425)) (node (lf 15101255839) (lf 1112518865097424988) (lf 15101255839) (lf 15101255839)) (node (lf 8389566549) (lf 1062946276331159600) (lf 8389566549) (lf 8389566549))) (node (node (lf 55528894341157) (lf 9150359763266782461976) (lf 55528894341157) (lf 55528894341157)) (node (lf 8523341855) (lf 9298167925027583557696) (lf 8523341855) (lf 8523341855)) (node (lf 61029808365639) (lf 8117459182130410602508) (lf 61029808365639) (lf 61029808365639)) (node (lf 141304224719085) (lf 8781641085360360095824) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 9740205152083657146372) (lf 3211529) (lf 9740205152083657146372) (lf 9740205152083657146372)) (node (lf 59926403915789) (lf 8855446047466539712540) (lf 59926403915789) (lf 59926403915789)) (node (lf 127557309112518) (lf 1112503467102568468) (lf 127557309112518) (lf 127557309112518)) (node (lf 110016824881924623630434348) (lf 7305649331493499338784) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 14429659287) (lf 3162439) (lf 14429659287) (lf 14429659287)) (node (lf 33538930286613) (lf 9150449844055423057960) (lf 33538930286613) (lf 33538930286613)) (node (lf 66526963769429) (lf 1153057306105086000) (lf 66526963769429) (lf 66526963769429)) (node (lf 111225898279994892218925104) (lf 846766895805202468) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 1302559) (lf 3473791) (lf 1302559) (lf 1302559)) (node (lf 1548349) (lf 9150539918246993887276) (lf 1548349) (lf 1548349)) (node (lf 70925010313249) (lf 6936642381429482881036) (lf 70925010313249) (lf 70925010313249)) (node (lf 2040055) (lf 8560181066288524214332) (lf 2040055) (lf 2040055))) (node (node (lf 6641602578041397330052) (lf 9297996766251510611992) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 35737953509409) (lf 8486529204579442917448) (lf 35737953509409) (lf 35737953509409)) (node (lf 66527500755045) (lf 8560280119092047478796) (lf 66527500755045) (lf 66527500755045)) (node (lf 2089087) (lf 9445795936206219739228) (lf 2089087) (lf 2089087)))) (node (node (node (lf 663565) (lf 3326229) (lf 663565) (lf 663565)) (node (lf 1062952877763625100) (lf 9298023791147809767454) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 6241755149) (lf 98417028825120) (lf 6241755149) (lf 6241755149)) (node (lf 1135037413930598572) (lf 9445525687243228184608) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 87971199107220) (lf 3211609) (lf 87971199107220) (lf 87971199107220)) (node (lf 9002839869819446395028) (lf 8855401018067335692328) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16846135515) (lf 1153024870713393212) (lf 16846135515) (lf 16846135515)) (node (lf 141303419314385) (lf 990882084149723172) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 4362346525) (lf 7822122132363240767512) (lf 4362346525) (lf 4362346525)) (node (lf 68723839311901) (lf 8265006131814288850990) (lf 68723839311901) (lf 68723839311901)) (node (lf 1153045214430625952) (lf 8707583855704349605900) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 8523849851) (lf 8707854098070271393852) (lf 8523849851) (lf 8523849851))) (node (node (lf 15503581351) (lf 8855401009271242670104) (lf 15503581351) (lf 15503581351)) (node (lf 141300197728433) (lf 9372026976508780085344) (lf 141300197728433) (lf 141300197728433)) (node (lf 66528037642281) (lf 8117288049742616723476) (lf 66528037642281) (lf 66528037642281)) (lf 70927023808609)))) (node (node (node (node (lf 1204359) (lf 141304358969537) (lf 1204359) (lf 1204359)) (node (lf 1044936279962468516) (lf 7084306414808068325404) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 15302459524) (lf 806234502648332300) (lf 15302459524) (lf 15302459524)) (node (lf 136904835899561) (lf 9445525680646158417940) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 46732801155093) (lf 3244331) (lf 46732801155093) (lf 46732801155093)) (node (lf 3288703017) (lf 8855220874082240544808) (lf 3288703017) (lf 3288703017)) (node (lf 981902380739747986) (lf 936838890433151012) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 140203773452463) (lf 8781587015776552484896) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 6241361941) (lf 3260781) (lf 6241361941) (lf 6241361941)) (node (lf 9076653869361316282518) (lf 9298275998224501112872) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 123709890928797) (lf 1062963873282097232) (lf 123709890928797) (lf 123709890928797)) (node (lf 2056419) (lf 891809489148756016) (lf 2056419) (lf 2056419))) (node (node (lf 1335331) (lf 8412471985918548705304) (lf 1335331) (lf 1335331)) (node (lf 9298023808194401697964) (lf 8855446063959214129210) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15369789605) (lf 8781442889593360089100) (lf 15369789605) (lf 15369789605)) (node (lf 70926889492541) (lf 8781641079862801956934) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 1351813) (lf 9482761497348356702400) (lf 1351813) (lf 1351813)) (node (lf 7315234853) (lf 7084360458003596869660) (lf 7315234853) (lf 7315234853)) (node (lf 5436416071) (lf 1112518859728715788) (lf 5436416071) (lf 5436416071)) (node (lf 16040943843) (lf 8781587009179482718228) (lf 16040943843) (lf 16040943843))) (node (node (lf 117110136316053) (lf 3195197) (lf 117110136316053) (lf 117110136316053)) (node (lf 1080969475564880044) (lf 8412553059507934543912) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1108003719927611542) (lf 1112503468981616688) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 70926084186217) (lf 9445804910420125663264) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 121506840682637) (lf 3375481) (lf 121506840682637) (lf 121506840682637)) (node (lf 16711622809) (lf 7379562415175108132908) (lf 16711622809) (lf 16711622809)) (node (lf 17114521759) (lf 1062977067421630568) (lf 17114521759) (lf 17114521759)) (node (lf 16712114405) (lf 8707854091473201627184) (lf 16712114405) (lf 16712114405))) (node (node (lf 88255274414894044026257412) (lf 7822203197156533583896) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953575583) (lf 9298194946625347829824) (lf 12953575583) (lf 12953575583)) (node (lf 128108608643271) (lf 9445624755439914237964) (lf 128108608643271) (lf 128108608643271)) (node (lf 141304224653501) (lf 9445777915210640457808) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 10470137988) (lf 3326217) (lf 10470137988) (lf 10470137988)) (node (lf 130304007577765) (lf 9150611967044938924060) (lf 130304007577765) (lf 130304007577765)) (node (lf 745551) (lf 806234503990509600) (lf 745551) (lf 745551)) (node (lf 139104396091627) (lf 8560027928508030550048) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 14429642887) (lf 3342663) (lf 14429642887) (lf 14429642887)) (node (lf 93091568025198314593337380) (lf 8486403086197690269736) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53332287234073) (lf 936852088599216188) (lf 53332287234073) (lf 53332287234073)) (node (lf 132507192107185) (lf 8781496945983028166692) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10805829783) (lf 864774695835664408) (lf 10805829783) (lf 10805829783)) (node (lf 68723839311931) (lf 9150593961442522431532) (lf 68723839311931) (lf 68723839311931)) (node (lf 12987084341976047943712) (lf 8117234002149041668108) (lf 12987084341976047943712) (lf 12987084341976047943712)) (node (lf 2039929) (lf 936852082492309564) (lf 2039929) (lf 2039929))) (node (node (lf 8412526040113556504708) (lf 7896107267041817853976) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 96718788228421268288241696) (lf 9150620998433449492552) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 62129454243913) (lf 8707908114877520871436) (lf 62129454243913) (lf 62129454243913)) (node (lf 17249067259) (lf 9445804950002544263272) (lf 17249067259) (lf 17249067259)))) (node (node (node (lf 401441) (lf 3244315) (lf 401441) (lf 401441)) (node (lf 7449600047) (lf 6862963506918730334248) (lf 7449600047) (lf 7449600047)) (node (lf 7449731143) (lf 1112510064977739808) (lf 7449731143) (lf 7449731143)) (node (lf 62129856897071) (lf 8117414157129253093408) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 101165808427156) (lf 3195229) (lf 101165808427156) (lf 101165808427156)) (node (lf 516119) (lf 8855446054063609479208) (lf 516119) (lf 516119)) (node (lf 68725987057755) (lf 135802974306374) (lf 68725987057755) (lf 68725987057755)) (node (lf 9445818464107210014928) (lf 8781641061171104284708) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 6510092321) (lf 8486204919017992585240) (lf 6510092321) (lf 6510092321)) (node (lf 68723570745373) (lf 8486529190285791756334) (lf 68723570745373) (lf 68723570745373)) (node (lf 15772459235) (lf 6936714439023520940044) (lf 15772459235) (lf 15772459235)) (node (lf 17114833147) (lf 8781695117560772362300) (lf 17114833147) (lf 17114833147))) (node (node (lf 2751782949) (lf 8855446045267516456984) (lf 2751782949) (lf 2751782949)) (node (lf 141300197695649) (lf 8855473108646722584676) (lf 141300197695649) (lf 141300197695649)) (node (lf 108807456308923179341512744) (lf 9445453623052120358932) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 70926889590897))))) (node (node (node (node (node (lf 286725) (lf 70926889394241) (lf 286725) (lf 286725)) (node (lf 7046832169) (lf 9150611964845915668504) (lf 7046832169) (lf 7046832169)) (node (lf 9445602264933595480224) (lf 9150666050922397696102) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 136904835916005) (lf 8117306064141126238228) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1543675923) (lf 3178785) (lf 1543675923) (lf 1543675923)) (node (lf 16040452263) (lf 8264916056523206393896) (lf 16040452263) (lf 16040452263)) (node (lf 7583965261) (lf 1071955128343183392) (lf 7583965261) (lf 7583965261)) (node (lf 110620845065368920025317422) (lf 7674737335355692335136) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1270064574955225106) (lf 3318163) (lf 1270064574955225106) (lf 1270064574955225106)) (node (lf 1515671) (lf 8855464068462118993960) (lf 1515671) (lf 1515671)) (node (lf 105180088500219139439820828) (lf 1153030368271532102) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 9445818463007429755056) (lf 8781713118765142343716) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 123705863954585) (lf 6198817661073102192664) (lf 123705863954585) (lf 123705863954585)) (node (lf 103916399599773) (lf 8264979113515059462196) (lf 103916399599773) (lf 103916399599773)) (node (lf 1053968771944571042) (lf 8560027917512914272268) (lf 1053968771944571042) (lf 1053968771944571042)) (node (lf 17114816699) (lf 936857580050448454) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 106501) (lf 141304224686305) (lf 106501) (lf 106501)) (node (lf 1342104577880981538) (lf 8855193845887406506012) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 56630687948871) (lf 891811141905858572) (lf 56630687948871) (lf 56630687948871)) (node (lf 9150666052579048063144) (lf 8707709960891962720276) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 83418980840616371454885892) (lf 3457327) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 97318524526761) (lf 7084360464600666636328) (lf 97318524526761) (lf 97318524526761)) (node (lf 121510330785941) (lf 1112516662316040228) (lf 121510330785941) (lf 121510330785941)) (node (lf 1144045712696983726) (lf 1071944679627096096) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 51129505521685) (lf 3285391) (lf 51129505521685) (lf 51129505521685)) (node (lf 8120705081) (lf 7084360466799689891884) (lf 8120705081) (lf 8120705081)) (node (lf 1135030266232520860) (lf 1153035865829670992) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1728691) (lf 8117504237917893689392) (lf 1728691) (lf 1728691))) (node (node (lf 15235063971) (lf 9371702677753190219800) (lf 15235063971) (lf 15235063971)) (node (lf 4362592315) (lf 9298239979323086733370) (lf 4362592315) (lf 4362592315)) (node (lf 15638241445) (lf 8117414146134136815628) (lf 15638241445) (lf 15638241445)) (node (lf 114852675792889672658419804) (lf 990906273405534288) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 1630343) (lf 3293443) (lf 1630343) (lf 1630343)) (node (lf 26941055082509) (lf 9297996768450533867548) (lf 26941055082509) (lf 26941055082509)) (node (lf 5973352521) (lf 806232304161914900) (lf 5973352521) (lf 5973352521)) (node (lf 68727060930661) (lf 1071938082557329428) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 7822230218758660702340) (lf 3277119) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 483379) (lf 7379562412976084877352) (lf 483379) (lf 483379)) (node (lf 53332287348809) (lf 1044933531652653104) (lf 53332287348809) (lf 53332287348809)) (node (lf 62129722499121) (lf 8117360116132747804708) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 121508719730829) (lf 3506553) (lf 121508719730829) (lf 121508719730829)) (node (lf 8254890043) (lf 8412616112101741101100) (lf 8254890043) (lf 8254890043)) (node (lf 139652608213150) (lf 1112519965682810988) (lf 139652608213150) (lf 139652608213150)) (node (lf 16980549813) (lf 9445777897618454413360) (lf 16980549813) (lf 16980549813))) (node (node (lf 99517413531813) (lf 8855247886883911794712) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819226783) (lf 9372062987713613070400) (lf 12819226783) (lf 12819226783)) (node (lf 9076870068535266394310) (lf 8781587004781436207116) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 139104127525053) (lf 1062970465587003480) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 11678236806) (lf 3293453) (lf 11678236806) (lf 11678236806)) (node (lf 130304812884133) (lf 9372026939125384740892) (lf 130304812884133) (lf 130304812884133)) (node (lf 12175328519692063703106) (lf 846775146974248992) (lf 12175328519692063703106) (lf 12175328519692063703106)) (node (lf 139104396091621) (lf 7305703374689027883040) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 48930482233365) (lf 3293515) (lf 48930482233365) (lf 48930482233365)) (node (lf 134702591025317) (lf 8265096200508301541416) (lf 134702591025317) (lf 134702591025317)) (node (lf 103972048137830297449857048) (lf 990895284127760444) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 132507191877809) (lf 8707755005684329529380) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1564831) (lf 837768491234181172) (lf 1564831) (lf 1564831)) (node (lf 68723570860077) (lf 9371972904725949218860) (lf 68723570860077) (lf 68723570860077)) (node (lf 17248821457) (lf 6493974566855176880140) (lf 17248821457) (lf 17248821457)) (node (lf 141303956283625) (lf 9445669817824467091516) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 11342766243) (lf 8265096191712208519192) (lf 11342766243) (lf 11342766243)) (node (lf 106115691323553) (lf 9150593983432754987092) (lf 106115691323553) (lf 106115691323553)) (node (lf 66528037642341) (lf 9445804899425009385484) (lf 66528037642341) (lf 66528037642341)) (lf 9445881521099734106302)))) (node (node (node (node (lf 286739) (lf 70926084087873) (lf 286739) (lf 286739)) (node (lf 101716705222821) (lf 9150666008041444212760) (lf 101716705222821) (lf 101716705222821)) (node (lf 680003) (lf 9372081032898448162936) (lf 680003) (lf 680003)) (node (lf 132506789404873) (lf 7305703368091958116372) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 679955) (lf 3178789) (lf 679955) (lf 679955)) (node (lf 26941189365801) (lf 9150359772062875484200) (lf 26941189365801) (lf 26941189365801)) (node (lf 15034097864) (lf 806241101328810020) (lf 15034097864) (lf 15034097864)) (node (lf 132507192090799) (lf 8707755003485306273824) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1286173) (lf 3375461) (lf 1286173) (lf 1286173)) (node (lf 1466519) (lf 8855473075661373751336) (lf 1466519) (lf 1466519)) (node (lf 105181121531399715324264476) (lf 135803645395024) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 2007267) (lf 846773492874969136) (lf 2007267) (lf 2007267))) (node (node (lf 123708011454621) (lf 6641584554839210524696) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115557073053) (lf 9298023803242437673012) (lf 106115557073053) (lf 106115557073053)) (node (lf 64328745918501) (lf 6936768482219049484300) (lf 64328745918501) (lf 64328745918501)) (node (lf 70926889607277) (lf 8781587036667273412678) (lf 70926889607277) (lf 70926889607277)))) (node (node (node (lf 2483134469) (lf 141303956119745) (lf 2483134469) (lf 2483134469)) (node (lf 1417261) (lf 6641602571436743295004) (lf 1417261) (lf 1417261)) (node (lf 118210990497927) (lf 98415686647820) (lf 118210990497927) (lf 118210990497927)) (node (lf 1925227) (lf 8117459186528457113620) (lf 1925227) (lf 1925227))) (node (node (lf 117108257235091) (lf 3391797) (lf 117108257235091) (lf 117108257235091)) (node (lf 132504104607919) (lf 8855247895680004816936) (lf 132504104607919) (lf 132504104607919)) (node (lf 16443416725) (lf 846775148047990832) (lf 16443416725) (lf 16443416725)) (node (lf 62129856946257) (lf 8781641058972081029152) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 51129237020685) (lf 3408241) (lf 51129237020685) (lf 51129237020685)) (node (lf 12416622745) (lf 9297969755648862617644) (lf 12416622745) (lf 12416622745)) (node (lf 17114603739) (lf 1062970465587003443) (lf 17114603739) (lf 17114603739)) (node (lf 8121131093) (lf 9445669811227397324848) (lf 8121131093) (lf 8121131093))) (node (node (lf 29139809902627) (lf 7895981166252251250712) (lf 29139809902627) (lf 29139809902627)) (node (lf 8523341883) (lf 9298122889031309770816) (lf 8523341883) (lf 8523341883)) (node (lf 9003074085041039229092) (lf 9445579719443640451084) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 141304224768189) (lf 1153035862406791248) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 335897) (lf 3547567) (lf 335897) (lf 335897)) (node (lf 59926672416781) (lf 8412616103305648078876) (lf 59926672416781) (lf 59926672416781)) (node (lf 15638012103) (lf 1112492471986126868) (lf 15638012103) (lf 15638012103)) (node (lf 110016824881924623630630988) (lf 8781713109969049321492) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 10268893331) (lf 3440961) (lf 10268893331) (lf 10268893331)) (node (lf 1466531) (lf 8412580081105698816040) (lf 1466531) (lf 1466531)) (node (lf 48934106505241) (lf 1071955129416925232) (lf 48934106505241) (lf 48934106505241)) (node (lf 70926083956785) (lf 9445525689442251440164) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 990895282853224588) (lf 3416479) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1126004373065261234) (lf 9371846803936382615596) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 53332555800609) (lf 1153052358504087662) (lf 53332555800609) (lf 53332555800609)) (node (lf 991351) (lf 7674737350748855124028) (lf 991351) (lf 991351))) (node (node (lf 125905424130181) (lf 8412553050711841521688) (lf 125905424130181) (lf 125905424130181)) (node (lf 35738221944865) (lf 9150548940839411433544) (lf 35738221944865) (lf 35738221944865)) (node (lf 9076870067985174806694) (lf 1062926485121859596) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 9445872513899808129212) (lf 8707908158857985982556) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 11678236806) (lf 3227925) (lf 11678236806) (lf 11678236806)) (node (lf 1062952877965025444) (lf 6862945487022662680606) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 7315529805) (lf 1112497970349654048) (lf 7315529805) (lf 7315529805)) (node (lf 1135039063399416036) (lf 8560081971703559094304) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 88520954929301) (lf 3244369) (lf 88520954929301) (lf 88520954929301)) (node (lf 6936804533563976614036) (lf 9371900844932887904296) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1007707) (lf 1112518862949941308) (lf 1007707) (lf 1007707)) (node (lf 141303419347153) (lf 8707800041680603316260) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 4362346527) (lf 6862891440528599253016) (lf 4362346527) (lf 4362346527)) (node (lf 68723839311925) (lf 9298239971626505338924) (lf 68723839311925) (lf 68723839311925)) (node (lf 123709890896033) (lf 720652912099065868) (lf 123709890896033) (lf 123709890896033)) (node (lf 1153058410315284664) (lf 1071960072789884988) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 11745419427) (lf 9371900836136794882072) (lf 11745419427) (lf 11745419427)) (node (lf 106115557171361) (lf 9150621011627589025888) (lf 106115557171361) (lf 106115557171361)) (node (lf 66527500738601) (lf 7305631310497920057364) (lf 66527500738601) (lf 66527500738601)) (lf 70927023841377)))) (node (node (node (node (lf 1106053) (lf 141304359002353) (lf 1106053) (lf 1106053)) (node (lf 828759099802173604) (lf 6346436651858344083484) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 15369576581) (lf 806232303625043980) (lf 15369576581) (lf 15369576581)) (node (lf 132506789388489) (lf 8560081965106489327636) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1220629) (lf 3326245) (lf 1220629) (lf 1220629)) (node (lf 4362477615) (lf 8264925063722461151272) (lf 4362477615) (lf 4362477615)) (node (lf 14698586323) (lf 891811143516471332) (lf 14698586323) (lf 14698586323)) (node (lf 140203773485287) (lf 8117504229121800667168) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 6241394717) (lf 3178861) (lf 6241394717) (lf 6241394717)) (node (lf 1368215) (lf 9150666016837537234984) (lf 1368215) (lf 1368215)) (node (lf 121510733455517) (lf 1112510068198965328) (lf 121510733455517) (lf 121510733455517)) (node (lf 2023651) (lf 8781496952580097933360) (lf 2023651) (lf 2023651))) (node (node (lf 1008911880453079196) (lf 7822176175558769311768) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 139100905971869) (lf 8855301948771138011194) (lf 139100905971869) (lf 139100905971869)) (node (lf 128108474425509) (lf 8117360102938608271372) (lf 128108474425509) (lf 128108474425509)) (node (lf 70926889558125) (lf 1071965570348023878) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 1155205) (lf 9482770506747171569856) (lf 1155205) (lf 1155205)) (node (lf 7315267629) (lf 8855211860285916020764) (lf 7315267629) (lf 7315267629)) (node (lf 1646665) (lf 1044933529236733964) (lf 1646665) (lf 1646665)) (node (lf 16040960235) (lf 8117504222524730900500) (lf 16040960235) (lf 16040960235))) (node (node (lf 86321931657349) (lf 3424567) (lf 86321931657349) (lf 86321931657349)) (node (lf 132504104607913) (lf 7084387486198430908456) (lf 132504104607913) (lf 132504104607913)) (node (lf 48934106488855) (lf 936845484885434416) (lf 48934106488855) (lf 48934106488855)) (node (lf 62129856913457) (lf 9445777888822361391136) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 103914654638229) (lf 3391859) (lf 103914654638229) (lf 103914654638229)) (node (lf 16711688377) (lf 8264979109117012951084) (lf 16711688377) (lf 16711688377)) (node (lf 17114603679) (lf 1071977669606621276) (lf 17114603679) (lf 17114603679)) (node (lf 8389566517) (lf 1071953475720118320) (lf 8389566517) (lf 8389566517))) (node (node (lf 88253503491431971867082756) (lf 9297933715856727310360) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 96114251527134608856825886) (lf 9371954901322555981888) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 61029808136231) (lf 8560181039900245147660) (lf 61029808136231) (lf 61029808136231)) (node (lf 141304224719069) (lf 9445723872015111913552) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1155085) (lf 3227913) (lf 1155085) (lf 1155085)) (node (lf 59927477723149) (lf 9150593952646429409308) (lf 59927477723149) (lf 59927477723149)) (node (lf 647245) (lf 990890334245060628) (lf 647245) (lf 647245)) (node (lf 110016824868412175078228012) (lf 7674584212968361459744) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 10671546515) (lf 3211591) (lf 10671546515) (lf 10671546515)) (node (lf 33538661720085) (lf 9298023796645367906344) (lf 33538661720085) (lf 33538661720085)) (node (lf 53332287332377) (lf 891816092325429308) (lf 53332287332377) (lf 53332287332377)) (node (lf 132507192107241) (lf 8117414159328276348964) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 2214846487) (lf 3211649) (lf 2214846487) (lf 2214846487)) (node (lf 35738222026805) (lf 9150548925446248644652) (lf 35738222026805) (lf 35738222026805)) (node (lf 70925010280529) (lf 7305577262904345001996) (lf 70925010280529) (lf 70925010280529)) (node (lf 2089207) (lf 8707755018878469062716) (lf 2089207) (lf 2089207))) (node (node (lf 8412526040113757855906) (lf 8265006119719660945432) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 70922862469153) (lf 8855464086054305038408) (lf 70922862469153) (lf 70922862469153)) (node (lf 57731273498697) (lf 8707854071681992327180) (lf 57731273498697) (lf 57731273498697)) (node (lf 70927023726655) (lf 9445804943405474496604) (lf 70927023726655) (lf 70927023726655)))) (node (node (node (lf 3288604685) (lf 3490073) (lf 3288604685) (lf 3288604685)) (node (lf 8707709976289488437388) (lf 9298185920734395400222) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7315496973) (lf 135800424169504) (lf 7315496973) (lf 7315496973)) (node (lf 1135039063399366828) (lf 7305757417884556427296) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 828750302635278484) (lf 3227993) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 9002857884217955877012) (lf 9150548923247225389096) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1794259) (lf 1153057306910392380) (lf 1794259) (lf 1794259)) (node (lf 141303419314353) (lf 1044925280483475492) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 6509830173) (lf 7895909108658213191704) (lf 6509830173) (lf 6509830173)) (node (lf 33538661785629) (lf 8412580084404233699374) (lf 33538661785629) (lf 33538661785629)) (node (lf 1859683) (lf 8781370831999322030092) (lf 1859683) (lf 1859683)) (node (lf 8389615707) (lf 8781641074365243818044) (lf 8389615707) (lf 8389615707))) (node (node (lf 15503515783) (lf 9150548914451132366872) (lf 15503515783) (lf 15503515783)) (node (lf 141300197728417) (lf 9298276029010826690656) (lf 141300197728417) (lf 141300197728417)) (node (lf 62129453998121) (lf 8560009907512451268628) (lf 62129453998121) (lf 62129453998121)) (lf 70927023808577)))) (node (node (node (node (lf 1335431) (lf 141304358904033) (lf 1335431) (lf 1335431)) (node (lf 1044936280432255142) (lf 7379454319987958022172) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 125358554284164) (lf 806241099718197260) (lf 125358554284164) (lf 125358554284164)) (node (lf 128108474212521) (lf 7305757411287486660628) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 46732801187861) (lf 3260715) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362477609) (lf 9150368779262130241576) (lf 4362477609) (lf 4362477609)) (node (lf 1744981) (lf 1112503468176310308) (lf 1744981) (lf 1744981)) (node (lf 1144046262788374758) (lf 9445669802431304302624) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 4093878285) (lf 3309933) (lf 4093878285) (lf 4093878285)) (node (lf 1515577) (lf 9372062974519473537064) (lf 1515577) (lf 1515577)) (node (lf 139103322218653) (lf 1062963869255565392) (lf 139103322218653) (lf 139103322218653)) (node (lf 2056403) (lf 8117459201921619902512) (lf 2056403) (lf 2056403))) (node (node (lf 303139) (lf 8486258962213521129496) (lf 303139) (lf 303139)) (node (lf 9298023808194401697948) (lf 9298167921729048674362) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 134706081112293) (lf 9445525676248111906828) (lf 134706081112293) (lf 134706081112293)) (node (lf 70926889361469) (lf 9445723866517553774662) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 1105927) (lf 3162371) (lf 1105927) (lf 1105927)) (node (lf 4094009357) (lf 9297969746852769595420) (lf 4094009357) (lf 4094009357)) (node (lf 57730333745223) (lf 1071955127001006092) (lf 57730333745223) (lf 57730333745223)) (node (lf 16846282987) (lf 9445669795834234535956) (lf 16846282987) (lf 16846282987))) (node (node (lf 117110136348821) (lf 3244349) (lf 117110136348821) (lf 117110136348821)) (node (lf 1080969475564880040) (lf 8855274917277769089064) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 53332287348821) (lf 98418102566960) (lf 53332287348821) (lf 53332287348821)) (node (lf 62129722695761) (lf 6936768495413189017636) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 121508719763613) (lf 3408249) (lf 121508719763613) (lf 121508719763613)) (node (lf 9150449853405299277976) (lf 7896071249239915102252) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 139653010899158) (lf 1071984266676387944) (lf 139653010899158) (lf 139653010899158)) (node (lf 16712114389) (lf 8781641067768174051376) (lf 16712114389) (lf 16712114389))) (node (node (lf 95119098552483) (lf 6862999526919656341528) (lf 95119098552483) (lf 95119098552483)) (node (lf 17114341567) (lf 9150666030031676768320) (lf 17114341567) (lf 17114341567)) (node (lf 131407277777095) (lf 936825694213242892) (lf 131407277777095) (lf 131407277777095)) (node (lf 141304224522429) (lf 8781713142954398154832) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 11543879812) (lf 3178765) (lf 11543879812) (lf 11543879812)) (node (lf 103915728511117) (lf 8855473069064303984668) (lf 103915728511117) (lf 103915728511117)) (node (lf 876623) (lf 1112479278651703328) (lf 876623) (lf 876623)) (node (lf 132507057873069) (lf 8707601881097975398432) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1253401) (lf 3162443) (lf 1253401) (lf 1253401)) (node (lf 93091568025198314593337364) (lf 8855337967672552390696) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 66526963769369) (lf 936852084572684348) (lf 66526963769369) (lf 66526963769369)) (node (lf 132507192074449) (lf 9445579732637779984420) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12819112095) (lf 1080947480969371672) (lf 12819112095) (lf 12819112095)) (node (lf 33539064504365) (lf 9298167914032467279916) (lf 33539064504365) (lf 33539064504365)) (node (lf 106390194929469984315408416) (lf 8559955859918876213260) (lf 106390194929469984315408416) (lf 106390194929469984315408416)) (node (lf 70926621024345) (lf 8117504244514963456060) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 8412526040113757855876) (lf 8265042148516679974936) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 96718788228421268288176160) (lf 9150666034429723279432) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 62129454243881) (lf 8781695091172493295628) (lf 62129454243881) (lf 62129454243881)) (node (lf 17249067247) (lf 9445804952201567518828) (lf 17249067247) (lf 17249067247)))) (node (node (node (lf 663585) (lf 3277083) (lf 663585) (lf 663585)) (node (lf 11142328850567662002214) (lf 7084324435803647606824) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1712209) (lf 1044933530578911264) (lf 1712209) (lf 1712209)) (node (lf 62129856700463) (lf 8560136014899087638560) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 6107389981) (lf 3244381) (lf 6107389981) (lf 6107389981)) (node (lf 93696104730989123072213014) (lf 9150593959243499175976) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 68725718605853) (lf 990900781685899334) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445818464107210014896) (lf 9445723847825856102436) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 87046201075363972919820312) (lf 8855139800492854706200) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 95507501207548606221221916) (lf 9150611976940543574062) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 15369789603) (lf 7305649320498383061004) (lf 15369789603) (lf 15369789603)) (node (lf 16980599019) (lf 9445777904215524180028) (lf 16980599019) (lf 16980599019))) (node (node (lf 3288670245) (lf 9150593950447406153752) (lf 3288670245) (lf 3288670245)) (node (lf 141300197630113) (lf 9150621013826612281444) (lf 141300197630113) (lf 141300197630113)) (node (lf 108807751456828358694338600) (lf 6493992585651732906004) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 70926889590881))))) (node (node (node (node (node (lf 548869) (lf 70926621089889) (lf 548869) (lf 548869)) (node (lf 97318121824421) (lf 9298185917435860516888) (lf 97318121824421) (lf 97318121824421)) (node (lf 9445602264933327044768) (lf 9298276037806919712880) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 128108608659657) (lf 8560027921910960783380) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 172051) (lf 3211553) (lf 172051) (lf 172051)) (node (lf 16040583343) (lf 8412490009113151242280) (lf 16040583343) (lf 16040583343)) (node (lf 101553901350691461298487368) (lf 1112519960582537248) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 110621361578709332567638062) (lf 891800693055733792) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1270064576834289692) (lf 3375457) (lf 1270064576834289692) (lf 1270064576834289692)) (node (lf 2023609) (lf 9150611973642008690728) (lf 2023609) (lf 2023609)) (node (lf 105181121531399715726983196) (lf 114355115524147) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 111830139851395718072385586) (lf 9445795905419894161444) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 123708011454623) (lf 9297870665461944008728) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115557138605) (lf 8855274923874838855732) (lf 106115557138605) (lf 106115557138605)) (node (lf 1876069) (lf 8707601870102859120652) (lf 1876069) (lf 1876069)) (node (lf 16846250171) (lf 8117504250012521594950) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 172037) (lf 141304224686273) (lf 172037) (lf 172037)) (node (lf 1342130966160048162) (lf 9150341751067296202780) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 98530627489893313900199942) (lf 1112497969007476748) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8855486620552901755048) (lf 8781496937186935144468) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 83418980840616371656237060) (lf 3178801) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 106114751783085) (lf 7379508369780556333096) (lf 106114751783085) (lf 106114751783085)) (node (lf 14295916693) (lf 1062947929356861476) (lf 14295916693) (lf 14295916693)) (node (lf 1974385) (lf 1153009474127724576) (lf 1974385) (lf 1974385))) (node (node (lf 33537319477261) (lf 3309935) (lf 33537319477261) (lf 33537319477261)) (node (lf 8120639513) (lf 7379508371979579588652) (lf 8120639513) (lf 8120639513)) (node (lf 1135028616763703452) (lf 1153057308252569680) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 9224480056518695862450) (lf 8560226095687728234544) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 15235080355) (lf 6641602569237720039448) (lf 15235080355) (lf 15235080355)) (node (lf 4362592287) (lf 9298276008120105762874) (lf 4362592287) (lf 4362592287)) (node (lf 16443613413) (lf 8560136003903971360780) (lf 16443613413) (lf 16443613413)) (node (lf 114852675792889672658419772) (lf 1044949469739286608) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 13356032135) (lf 3318163) (lf 13356032135) (lf 13356032135)) (node (lf 59926672416805) (lf 8265006121918684200988) (lf 59926672416805) (lf 59926672416805)) (node (lf 7047094345) (lf 1112477078823108628) (lf 7047094345) (lf 7047094345)) (node (lf 62129722662989) (lf 1153002877057957908) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 7822230220957683957892) (lf 3350935) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 417811) (lf 7822284270745919422504) (lf 417811) (lf 417811)) (node (lf 66526963769431) (lf 1112516663121346608) (lf 66526963769431) (lf 66526963769431)) (node (lf 70926084153425) (lf 8560081973902582349860) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 846764701413179532) (lf 3187075) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 516155) (lf 8486403088396713525292) (lf 516155) (lf 516155)) (node (lf 1843297) (lf 1153051258992459884) (lf 1843297) (lf 1843297)) (node (lf 16443547861) (lf 8781713125362212110384) (lf 16443547861) (lf 16443547861))) (node (node (lf 95119098552453) (lf 9297969744653746339864) (lf 95119098552453) (lf 95119098552453)) (node (lf 17114325167) (lf 9372081002112122585152) (lf 17114325167) (lf 17114325167)) (node (lf 9076870068535266394278) (lf 9445669791436188024844) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 9445872513900345131228) (lf 1153042459476590680) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1294470) (lf 3326221) (lf 1294470) (lf 1294470)) (node (lf 130303739076749) (lf 9298275991627431346204) (lf 130303739076749) (lf 130303739076749)) (node (lf 1925339) (lf 846764698862321696) (lf 1925339) (lf 1925339)) (node (lf 132507057823917) (lf 7674638256163890004000) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 5972893717) (lf 3342667) (lf 5972893717) (lf 5972893717)) (node (lf 134702591025301) (lf 8486457129393218813992) (lf 134702591025301) (lf 134702591025301)) (node (lf 1794139) (lf 1112510066856788028) (lf 1794139) (lf 1794139)) (node (lf 141303419347177) (lf 936838888352776228) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1318945) (lf 6198808653873847435288) (lf 1318945) (lf 1318945)) (node (lf 68723570860061) (lf 9150620983040286703660) (lf 68723570860061) (lf 68723570860061)) (node (lf 15101206689) (lf 6936696424625011425292) (lf 15101206689) (lf 15101206689)) (node (lf 141303956185273) (lf 990895278289256508) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 11745435815) (lf 8486457120597125791768) (lf 11745435815) (lf 11745435815)) (node (lf 141300197744817) (lf 9150593984532266614870) (lf 141300197744817) (lf 141300197744817)) (node (lf 62129454227529) (lf 6051252713483388846100) (lf 62129454227529) (lf 62129454227529)) (lf 2105473)))) (node (node (node (node (lf 548883) (lf 116061638510497148122693696) (lf 548883) (lf 548883)) (node (lf 128104984289445) (lf 9298239960631389061144) (lf 128104984289445) (lf 128104984289445)) (node (lf 811075) (lf 98418102820912) (lf 811075) (lf 811075)) (node (lf 132506789404841) (lf 7674638249566820237332) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 10134659219) (lf 3195173) (lf 10134659219) (lf 10134659219)) (node (lf 35737416622125) (lf 9297933724652820332584) (lf 35737416622125) (lf 35737416622125)) (node (lf 16107839688) (lf 1112485875990003748) (lf 16107839688) (lf 16107839688)) (node (lf 140203907735783) (lf 8781541979780278698016) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 2214830101) (lf 3359079) (lf 2214830101) (lf 2214830101)) (node (lf 1564839) (lf 9150620980841263448104) (lf 1564839) (lf 1564839)) (node (lf 123709890978005) (lf 990906273405468723) (lf 123709890978005) (lf 123709890978005)) (node (lf 2007251) (lf 8117414165925346115632) (lf 2007251) (lf 2007251))) (node (node (lf 123708011454617) (lf 6862945483724127797272) (lf 123708011454617) (lf 123708011454617)) (node (lf 139101174472877) (lf 9150593965840568942644) (lf 139101174472877) (lf 139101174472877)) (node (lf 13134604255219359170596) (lf 7305703363693911605260) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 70926889607229) (lf 9445669823322025230406) (lf 70926889607229) (lf 70926889607229)))) (node (node (node (lf 2483200005) (lf 141303419248833) (lf 2483200005) (lf 2483200005)) (node (lf 3288703013) (lf 6862963500321660567580) (lf 3288703013) (lf 3288703013)) (node (lf 117661167575174) (lf 135799081992204) (lf 117661167575174) (lf 117661167575174)) (node (lf 7449976939) (lf 8707754996888236507156) (lf 7449976939) (lf 7449976939))) (node (node (lf 99516339626131) (lf 3424565) (lf 99516339626131) (lf 99516339626131)) (node (lf 106114751766697) (lf 9150395800859894513704) (lf 106114751766697) (lf 106114751766697)) (node (lf 1098999269653364884) (lf 1112492473865175088) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 62129856946225) (lf 9445723845626832846880) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 51131384569877) (lf 3457393) (lf 51131384569877) (lf 51131384569877)) (node (lf 16711622837) (lf 9371756731943835041836) (lf 16711622837) (lf 16711622837)) (node (lf 15101288607) (lf 1062970470351863900) (lf 15101288607) (lf 15101288607)) (node (lf 8121131061) (lf 990888681219489840) (lf 8121131061) (lf 8121131061))) (node (node (lf 55528088969251) (lf 8264916047727113371672) (lf 55528088969251) (lf 55528088969251)) (node (lf 4228243487) (lf 8855446067257749012544) (lf 4228243487) (lf 4228243487)) (node (lf 1892455) (lf 7674737324360576057356) (lf 1892455) (lf 1892455)) (node (lf 139105067180221) (lf 8560280156475442823248) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 598041) (lf 3383707) (lf 598041) (lf 598041)) (node (lf 33538124849165) (lf 9150485866255372320796) (lf 33538124849165) (lf 33538124849165)) (node (lf 128107132035271) (lf 891811142442729492) (lf 128107132035271) (lf 128107132035271)) (node (lf 110016824881924623630630956) (lf 6493992592248802672672) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 10671562903) (lf 3522881) (lf 10671562903) (lf 10671562903)) (node (lf 1466515) (lf 8486367057400671240232) (lf 1466515) (lf 1466515)) (node (lf 66526426882073) (lf 1112519961656279088) (lf 66526426882073) (lf 66526426882073)) (node (lf 111225898279995991998988336) (lf 7305757420083579682852) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 990895282651824268) (lf 3359103) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 137451571470514) (lf 7896161321232462676012) (lf 137451571470514) (lf 137451571470514)) (node (lf 70925010313297) (lf 5903624713299868942348) (lf 70925010313297) (lf 70925010313297)) (node (lf 1040503) (lf 891816086218522684) (lf 1040503) (lf 1040503))) (node (node (lf 99517413499013) (lf 8486340027006813945880) (lf 99517413499013) (lf 99517413499013)) (node (lf 70922862567473) (lf 8855446071655795523656) (lf 70922862567473) (lf 70922862567473)) (node (lf 1908841) (lf 1071933684510818316) (lf 1908841) (lf 1908841)) (node (lf 9335178535360133824700) (lf 9445777921807710224476) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 270349) (lf 3277077) (lf 270349) (lf 270349)) (node (lf 1062946280693858444) (lf 9297996769550045495326) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5436448781) (lf 936847139521822752) (lf 5436448781) (lf 5436448781)) (node (lf 1080994218402152620) (lf 8707655924293503942688) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 101715631349909) (lf 3293521) (lf 101715631349909) (lf 101715631349909)) (node (lf 9002857885867424759972) (lf 8265105207707556298792) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1810651) (lf 1071960077420576828) (lf 1810651) (lf 1810651)) (node (lf 141303419347121) (lf 8781587017975575740452) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 6509830175) (lf 7084252369413516525592) (lf 6509830175) (lf 6509830175)) (node (lf 35738221912093) (lf 9298276000423524368428) (lf 35738221912093) (lf 35738221912093)) (node (lf 141302345474209) (lf 8117288045344570212364) (lf 141302345474209) (lf 141302345474209)) (node (lf 1121531563521933496) (lf 1153024867290513468) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 15503515811) (lf 8265105198911463276568) (lf 15503515811) (lf 15503515811)) (node (lf 141300197728441) (lf 9150666047623862812768) (lf 141300197728441) (lf 141300197728441)) (node (lf 57731139051561) (lf 7674566191972782178324) (lf 57731139051561) (lf 57731139051561)) (lf 70927023841345)))) (node (node (node (node (lf 1204357) (lf 141304359002305) (lf 1204357) (lf 1204357)) (node (lf 8560118009301034123428) (lf 6641584557038233780252) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15302557896) (lf 720652914179440652) (lf 15302557896) (lf 15302557896)) (node (lf 132506789388457) (lf 8707655917696434176020) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 29138736029715) (lf 3162411) (lf 29138736029715) (lf 29138736029715)) (node (lf 7583703087) (lf 8412499016312405999656) (lf 7583703087) (lf 7583703087)) (node (lf 14295916691) (lf 936838887815667748) (lf 14295916691) (lf 14295916691)) (node (lf 131407411994799) (lf 8560226086891635212320) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1946329101) (lf 3195245) (lf 1946329101) (lf 1946329101)) (node (lf 2023591) (lf 9298239969427482083368) (lf 2023591) (lf 2023591)) (node (lf 139103053766813) (lf 1044949474772582480) (lf 139103053766813) (lf 139103053766813)) (node (lf 2023635) (lf 9445579739234849751088) (lf 2023635) (lf 2023635))) (node (node (lf 1008911880453079192) (lf 7895963151853741735960) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 139100905906333) (lf 9298023806540972556346) (lf 139100905906333) (lf 139100905906333)) (node (lf 15906676963) (lf 8560081960708442816524) (lf 15906676963) (lf 15906676963)) (node (lf 70926889558077) (lf 8560280150977884684358) (lf 70926889558077) (lf 70926889558077)))) (node (node (node (lf 11074183301) (lf 9482770506746634698944) (lf 11074183301) (lf 11074183301)) (node (lf 4094009381) (lf 9297933718055750565916) (lf 4094009381) (lf 4094009381)) (node (lf 48933703852103) (lf 1112516660705427468) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906726115) (lf 8560226080294565445652) (lf 15906726115) (lf 15906726115))) (node (node (lf 117108525703317) (lf 3522871) (lf 117108525703317) (lf 117108525703317)) (node (lf 864788446912544936) (lf 7379535391378320605224) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14430134471) (lf 936847140595564592) (lf 14430134471) (lf 14430134471)) (node (lf 70926084202577) (lf 8781713116566119088160) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 121506840682645) (lf 3539315) (lf 121506840682645) (lf 121506840682645)) (node (lf 12416524441) (lf 8855274919476792344620) (lf 12416524441) (lf 12416524441)) (node (lf 14698602655) (lf 1112519964609069148) (lf 14698602655) (lf 14698602655)) (node (lf 7852433461) (lf 1153018270220746800) (lf 7852433461) (lf 7852433461))) (node (node (lf 88255274378863047984037892) (lf 9371720692151699734552) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953575611) (lf 9298185939426093072448) (lf 12953575611) (lf 12953575611)) (node (lf 108203214782563847118798886) (lf 8707754992490189996044) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 141304224719037) (lf 8707908152260916215888) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 9887797121271134789636) (lf 3260681) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 103915728511141) (lf 9371954881531346681884) (lf 103915728511141) (lf 103915728511141)) (node (lf 745549) (lf 1062947928283119636) (lf 745549) (lf 745549)) (node (lf 110016824881924623227781164) (lf 738678305724858400) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 14429642899) (lf 3227975) (lf 14429642899) (lf 14429642899)) (node (lf 64325524299813) (lf 9371810772940340330536) (lf 64325524299813) (lf 64325524299813)) (node (lf 66526426865689) (lf 1112497972228702268) (lf 66526426865689) (lf 66526426865689)) (node (lf 141303419363565) (lf 8560136017098110894116) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 4228128799) (lf 3342721) (lf 4228128799) (lf 4228128799)) (node (lf 35738222026797) (lf 8412724198492798189612) (lf 35738222026797) (lf 35738222026797)) (node (lf 70925010280481) (lf 7674512144379207122956) (lf 70925010280481) (lf 70925010280481)) (node (lf 2023655) (lf 8781541995173441486908) (lf 2023655) (lf 2023655))) (node (node (lf 8412490009117514285188) (lf 8855301930079440338968) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 96716463925156082222497824) (lf 9150611991234194735176) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 57731273498665) (lf 8781641047976964751372) (lf 57731273498665) (lf 57731273498665)) (node (lf 14093889002893577470014) (lf 8781713156148537688168) (lf 14093889002893577470014) (lf 14093889002893577470014)))) (node (node (node (lf 5436088333) (lf 3162395) (lf 5436088333) (lf 5436088333)) (node (lf 1433647) (lf 6420241649148895789096) (lf 1433647) (lf 1433647)) (node (lf 5436465223) (lf 990879885126164512) (lf 5436465223) (lf 5436465223)) (node (lf 1957999) (lf 7674692299359418548256) (lf 1957999) (lf 1957999))) (node (node (lf 101165338640532) (lf 3277145) (lf 101165338640532) (lf 101165338640532)) (node (lf 516153) (lf 8412724196293774934056) (lf 516153) (lf 516153)) (node (lf 2056411) (lf 936857586157355078) (lf 2056411) (lf 2056411)) (node (lf 132506789224625) (lf 8560280132286187012132) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 4362346521) (lf 8264843990133075312664) (lf 4362346521) (lf 4362346521)) (node (lf 68723570810925) (lf 9150449847353957941294) (lf 68723570810925) (lf 68723570810925)) (node (lf 6913040483) (lf 9445453618654073847820) (lf 6913040483) (lf 6913040483)) (node (lf 8389615675) (lf 9445723861019995635772) (lf 8389615675) (lf 8389615675))) (node (node (lf 8486285992611741450374) (lf 8412724187497681911832) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 106115288670369) (lf 9372063005305799114848) (lf 106115288670369) (lf 106115288670369)) (node (lf 66527500509225) (lf 8707583860102396117012) (lf 66527500509225) (lf 66527500509225)) (lf 70927023743041)))) (node (node (node (node (lf 1335443) (lf 141304358904001) (lf 1335443) (lf 1335443)) (node (lf 1044936280432255140) (lf 8264898035527627112476) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 15302557828) (lf 1112485874379390988) (lf 15302557828) (lf 15302557828)) (node (lf 136905372803273) (lf 7674692292762348781588) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 83417800140907063963435012) (lf 3309867) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7583703081) (lf 9297942731852075089960) (lf 7583703081) (lf 7583703081)) (node (lf 64327672078421) (lf 98417297260580) (lf 64327672078421) (lf 64327672078421)) (node (lf 1080995317913796782) (lf 990879885126467616) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 6241361933) (lf 3342701) (lf 6241361933) (lf 6241361933)) (node (lf 4362543157) (lf 9372080988917983051816) (lf 4362543157) (lf 4362543157)) (node (lf 139103053717661) (lf 1112518864292118608) (lf 139103053717661) (lf 139103053717661)) (node (lf 2056371) (lf 8560181059691454447664) (lf 2056371) (lf 2056371))) (node (node (lf 319523) (lf 8855193843688383250456) (lf 319523) (lf 319523)) (node (lf 9298023808194401632412) (lf 9298185936127558189114) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 15906709733) (lf 7305757406889440149516) (lf 15906709733) (lf 15906709733)) (node (lf 68727329366077) (lf 8707908146763358076998) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 581639) (lf 3195139) (lf 581639) (lf 581639)) (node (lf 7315365933) (lf 7084387479601361141788) (lf 7315365933) (lf 7315365933)) (node (lf 5973286983) (lf 1112519959240359948) (lf 5973286983) (lf 5973286983)) (node (lf 1126030764565946594) (lf 990873288056700948) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 6641530511650192507012) (lf 3277117) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1080969475564863656) (lf 9150422822457658785832) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 48934106603593) (lf 135801497911344) (lf 48934106603593) (lf 48934106603593)) (node (lf 62129722695729) (lf 7305703376888051138596) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 103914386137229) (lf 3424633) (lf 103914386137229) (lf 103914386137229)) (node (lf 1531963) (lf 8855301941074556616748) (lf 1531963) (lf 1531963)) (node (lf 123159933796510) (lf 1153049059969204328) (lf 123159933796510) (lf 123159933796510)) (node (lf 16712114357) (lf 9445723854422925869104) (lf 16712114357) (lf 16712114357))) (node (node (lf 125905424130211) (lf 7379508360984463310872) (lf 125905424130211) (lf 125905424130211)) (node (lf 12819325103) (lf 9298239982621621616704) (lf 12819325103) (lf 12819325103)) (node (lf 131407277777063) (lf 8117504218126684389388) (lf 131407277777063) (lf 131407277777063)) (node (lf 139104664527069) (lf 9445795929609149972560) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 11544002701) (lf 3195149) (lf 11544002701) (lf 11544002701)) (node (lf 130304812916909) (lf 9150620974244193681436) (lf 130304812916909) (lf 130304812916909)) (node (lf 745539) (lf 806241101060374560) (lf 745539) (lf 745539)) (node (lf 139104127639781) (lf 8781388857392947822624) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 1677910037) (lf 3195211) (lf 1677910037) (lf 1677910037)) (node (lf 103916265447589) (lf 9150485872852442087464) (lf 103916265447589) (lf 103916265447589)) (node (lf 66526426767385) (lf 1112503469786923068) (lf 66526426767385) (lf 66526426767385)) (node (lf 132507192074417) (lf 7674737337554715590692) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1319071) (lf 810733699330375708) (lf 1319071) (lf 1319071)) (node (lf 33539064504349) (lf 8486529189186280128556) (lf 33539064504349) (lf 33539064504349)) (node (lf 15101305041) (lf 8707529812508821061644) (lf 15101305041) (lf 15101305041)) (node (lf 113643749955258445950943320) (lf 8560226102284798001212) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 3154452519) (lf 8486403077401597247512) (lf 3154452519) (lf 3154452519)) (node (lf 96718788228421268019740704) (lf 9298276015816687157320) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 66527500755017) (lf 9445777877827245113356) (lf 66527500755017) (lf 66527500755017)) (lf 17249067199))) (node (node (node (lf 663601) (lf 3293467) (lf 663601) (lf 663601)) (node (lf 11879702695) (lf 7379472340983537303592) (lf 11879702695) (lf 11879702695)) (node (lf 6510223439) (lf 1112516662047604768) (lf 6510223439) (lf 6510223439)) (node (lf 69826438291535) (lf 8707709967489032486944) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 6107160595) (lf 3277149) (lf 6107160595) (lf 6107160595)) (node (lf 1515699) (lf 9298167911833444024360) (lf 1515699) (lf 1515699)) (node (lf 68725987057749) (lf 1044943977214443590) (lf 68725987057749) (lf 68725987057749)) (node (lf 8892402629997261095088) (lf 8707908128071660404772) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 106113677910173) (lf 9150287705672744402968) (lf 106113677910173) (lf 106113677910173)) (node (lf 95509714830349899919687724) (lf 9371972905825460846638) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 15772475619) (lf 7674584201973245181964) (lf 15772475619) (lf 15772475619)) (node (lf 16980599003) (lf 8781713131959281877052) (lf 16980599003) (lf 16980599003))) (node (node (lf 57727649128485) (lf 9298167903037351002136) (lf 57727649128485) (lf 57727649128485)) (node (lf 7121298999747529801888) (lf 9150666049822886068324) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 108807751488355205487591464) (lf 6936714443421567451156) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 70926889590849))))) (node (node (node (node (node (lf 155655) (lf 70926621089857) (lf 155655) (lf 155655)) (node (lf 128104447402149) (lf 8855473066865280729112) (lf 128104447402149) (lf 128104447402149)) (node (lf 9445602263833815416992) (lf 9372063014101892137072) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 128108608659625) (lf 8781388850795878055956) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 5570207763) (lf 3277089) (lf 5570207763) (lf 5570207763)) (node (lf 1071961176731410598) (lf 8486276985408123666472) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 132506252353737) (lf 1153019921635999776) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192090855) (lf 8117459193125526880288) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1270064576834273298) (lf 3440993) (lf 1270064576834273298) (lf 1270064576834273298)) (node (lf 1564851) (lf 9298185926231953539112) (lf 1564851) (lf 1564851)) (node (lf 105181121531399715726917660) (lf 114361222496336) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 2023669) (lf 7305757426680649449520) (lf 2023669) (lf 2023669))) (node (node (lf 106113677893785) (lf 6346436649659320827928) (lf 106113677893785) (lf 106113677893785)) (node (lf 106115557138589) (lf 9297996781644673400884) (lf 106115557138589) (lf 106115557138589)) (node (lf 59930162520101) (lf 8781388846397831544844) (lf 59930162520101) (lf 59930162520101)) (node (lf 16846119099) (lf 8560226107782356140102) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 303109) (lf 141303956250849) (lf 303109) (lf 303109)) (node (lf 1342130966965370924) (lf 9297915703657241051164) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 98531217785703672605851654) (lf 936847138179645452) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9150634525732254580904) (lf 9445579723841686962196) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 86321931657363) (lf 3244337) (lf 86321931657363) (lf 86321931657363)) (node (lf 132503030849709) (lf 8264952085320225423400) (lf 132503030849709) (lf 132503030849709)) (node (lf 16443482325) (lf 1071955128611618852) (lf 16443482325) (lf 16443482325)) (node (lf 62129856946281) (lf 8560280130087163756576) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 51131384602653) (lf 3342703) (lf 51131384602653) (lf 51131384602653)) (node (lf 12953526453) (lf 8264952087519248678956) (lf 12953526453) (lf 12953526453)) (node (lf 1135030266232471708) (lf 129754385449048) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 2007157) (lf 8707800048277673082928) (lf 2007157) (lf 2007157))) (node (node (lf 1017911383462019235) (lf 7379472332187444281368) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 8523358271) (lf 9372080998813587701818) (lf 8523358271) (lf 8523358271)) (node (lf 15906676901) (lf 8707709956493916209164) (lf 15906676901) (lf 15906676901)) (node (lf 114852675792889672658288700) (lf 1062963868517204048) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 335879) (lf 3326211) (lf 335879) (lf 335879)) (node (lf 33538393350157) (lf 8855301932278463594524) (lf 33538393350157) (lf 33538393350157)) (node (lf 7047159881) (lf 806241100255068180) (lf 7047159881) (lf 7047159881)) (node (lf 68727060930637) (lf 8707854076080038838292) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 7822230220957885309060) (lf 3375425) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1482931) (lf 7896071247040891846696) (lf 1482931) (lf 1482931)) (node (lf 53332287348761) (lf 1062947930162167856) (lf 53332287348761) (lf 53332287348761)) (node (lf 70926084153393) (lf 8707655926492527198244) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 990879889489035404) (lf 3219847) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 104466222637234) (lf 9150485875051465343020) (lf 104466222637234) (lf 104466222637234)) (node (lf 53332555800657) (lf 1153051255569834092) (lf 53332555800657) (lf 53332555800657)) (node (lf 16443547829) (lf 9445795912016963928112) (lf 16443547829) (lf 16443547829))) (node (node (lf 125905692598437) (lf 7084387477402337886232) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114325151) (lf 8265105225299742343240) (lf 17114325151) (lf 17114325151)) (node (lf 9076843046387410583718) (lf 990868890010189836) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 9445872513900345131196) (lf 1062977062656868440) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1425542) (lf 3178773) (lf 1425542) (lf 1425542)) (node (lf 130304812884109) (lf 9372062967922403770396) (lf 130304812884109) (lf 130304812884109)) (node (lf 1917146) (lf 1112492472791433248) (lf 1917146) (lf 1917146)) (node (lf 139104396091565) (lf 792721501253402656) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 5972959257) (lf 3178833) (lf 5972959257) (lf 5972959257)) (node (lf 103915996881045) (lf 8855392010868080934952) (lf 103915996881045) (lf 103915996881045)) (node (lf 761947) (lf 1044938479656304700) (lf 761947) (lf 761947)) (node (lf 132507057856721) (lf 8117504231320823922724) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 2214846489) (lf 6346382606463792283672) (lf 2214846489) (lf 2214846489)) (node (lf 35738221977645) (lf 9371981911925203976236) (lf 35738221977645) (lf 35738221977645)) (node (lf 17248821409) (lf 7305631306099873546252) (lf 17248821409) (lf 17248821409)) (node (lf 1153058410315284712) (lf 1044938474623008828) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 11342766215) (lf 8855392002071987912728) (lf 11342766215) (lf 11342766215)) (node (lf 141300197744801) (lf 8855473100950141190230) (lf 141300197744801) (lf 141300197744801)) (node (lf 62129454227497) (lf 6493974571253223391252) (lf 62129454227497) (lf 62129454227497)) (lf 70927023841401)))) (node (node (node (node (lf 548899) (lf 116061638501487749844697152) (lf 548899) (lf 548899)) (node (lf 128105521160357) (lf 9372026936926361485336) (lf 128105521160357) (lf 128105521160357)) (node (lf 15369674953) (lf 806225706555179020) (lf 15369674953) (lf 15369674953)) (node (lf 128108608430249) (lf 792714904183635988) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 14161191059) (lf 3227941) (lf 14161191059) (lf 14161191059)) (node (lf 3288719405) (lf 9371720700947792756776) (lf 3288719405) (lf 3288719405)) (node (lf 16107962577) (lf 846775147242684452) (lf 16107962577) (lf 16107962577)) (node (lf 132507192058031) (lf 9445624766435030515744) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 2214830093) (lf 3211625) (lf 2214830093) (lf 2214830093)) (node (lf 1564823) (lf 9298194933431208296488) (lf 1564823) (lf 1564823)) (node (lf 123709890977949) (lf 990906279244038224) (lf 123709890977949) (lf 123709890977949)) (node (lf 2007219) (lf 8560136023695180660784) (lf 2007219) (lf 2007219))) (node (node (lf 864779649745649816) (lf 7084306412609045069848) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 103915996946589) (lf 9298167918430513791028) (lf 103915996946589) (lf 103915996946589)) (node (lf 130307766132963) (lf 7674638245168773726220) (lf 130307766132963) (lf 130307766132963)) (node (lf 68727732019261) (lf 990900775847395398) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 10000375941) (lf 9482770506747171700960) (lf 10000375941) (lf 10000375941)) (node (lf 4094042157) (lf 7084324429206577840156) (lf 4094042157) (lf 4094042157)) (node (lf 126457260597382) (lf 990890333708189708) (lf 126457260597382) (lf 126457260597382)) (node (lf 893035) (lf 8781541973183208931348) (lf 893035) (lf 893035))) (node (node (lf 117108525670547) (lf 3359031) (lf 117108525670547) (lf 117108525670547)) (node (lf 132503030833321) (lf 9297969753449839362088) (lf 132503030833321) (lf 132503030833321)) (node (lf 1761367) (lf 891811144321777712) (lf 1761367) (lf 1761367)) (node (lf 70926084202601) (lf 8707908125872637149216) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 51131384569869) (lf 3482023) (lf 51131384569869) (lf 51131384569869)) (node (lf 12953526441) (lf 7084387488397454164012) (lf 12953526441) (lf 12953526441)) (node (lf 17114603735) (lf 1062970466325332060) (lf 17114603735) (lf 17114603735)) (node (lf 8389566565) (lf 1044931877553242160) (lf 8389566565) (lf 8389566565))) (node (node (lf 55528894308389) (lf 8855211858086892765208) (lf 55528894308389) (lf 55528894308389)) (node (lf 8523341871) (lf 9150593972437638709312) (lf 8523341871) (lf 8523341871)) (node (lf 61029942616135) (lf 891789697939456012) (lf 61029942616135) (lf 61029942616135)) (node (lf 139105067049149) (lf 8707854109065387671632) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 598057) (lf 3178761) (lf 598057) (lf 598057)) (node (lf 59927477723173) (lf 8855392004271011168284) (lf 59927477723173) (lf 59927477723173)) (node (lf 15638077641) (lf 936847138716516372) (lf 15638077641) (lf 15638077641)) (node (lf 110016382146554406048989228) (lf 6936714450018637217824) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10268893319) (lf 3547567) (lf 10268893319) (lf 10268893319)) (node (lf 1482805) (lf 8855301938875533361192) (lf 1482805) (lf 1482805)) (node (lf 53332287332425) (lf 1153019922709741616) (lf 53332287332425) (lf 53332287332425)) (node (lf 111225898279995991730552880) (lf 7674692301558441803812) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 8117414157133615890572) (lf 3383707) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 137451705688242) (lf 8265096202707324796972) (lf 137451705688242) (lf 137451705688242)) (node (lf 53332555735073) (lf 6493920523659648335884) (lf 53332555735073) (lf 53332555735073)) (node (lf 974951) (lf 8117459208518689669180) (lf 974951) (lf 974951))) (node (node (lf 125906229502117) (lf 8855274908481676066840) (lf 125906229502117) (lf 125906229502117)) (node (lf 70922862567457) (lf 9150593976835685220424) (lf 70922862567457) (lf 70922862567457)) (node (lf 62129454243941) (lf 1152998479011446796) (lf 62129454243941) (lf 62129454243941)) (node (lf 9445872510601273245884) (lf 8781713149551467921500) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 401421) (lf 3293461) (lf 401421) (lf 401421)) (node (lf 1062952877965025420) (lf 8855301933377975222302) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 7315628109) (lf 1112503467907874848) (lf 7315628109) (lf 7315628109)) (node (lf 1135039063399415980) (lf 8781442900588476366880) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 828750302635278484) (lf 3178841) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 9002857885867424759956) (lf 8486466136592473571368) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14832853203) (lf 1112519962461585468) (lf 14832853203) (lf 14832853203)) (node (lf 132507057660081) (lf 9445669804630327558180) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 53330676293663) (lf 7379400274593406222360) (lf 53330676293663) (lf 53330676293663)) (node (lf 68723839311917) (lf 9297996778346138517550) (lf 68723839311917) (lf 68723839311917)) (node (lf 141302345375905) (lf 8560009903114404757516) (lf 141302345375905) (lf 141302345375905)) (node (lf 1153058410315186360) (lf 8560280145480326545468) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 11745419399) (lf 8486466127796380549144) (lf 11745419399) (lf 11745419399)) (node (lf 106115557105825) (lf 9298240000213807661152) (lf 106115557105825) (lf 106115557105825)) (node (lf 66528037642313) (lf 720657310145576980) (lf 66528037642313) (lf 66528037642313)) (lf 70927023808625)))) (node (node (node (node (lf 1335429) (lf 141304358969585) (lf 1335429) (lf 1335429)) (node (lf 1044931881915957412) (lf 6862945485923151052828) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 14228717700) (lf 1112477078286237708) (lf 14228717700) (lf 14228717700)) (node (lf 136904835899593) (lf 8781442893991406600212) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 29139004497941) (lf 3195179) (lf 29139004497941) (lf 29139004497941)) (node (lf 35737416605737) (lf 8486285992607378423848) (lf 35737416605737) (lf 35737416605737)) (node (lf 14430134419) (lf 936847139790258212) (lf 14430134419) (lf 14430134419)) (node (lf 140203773485231) (lf 8707800039481580060704) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 4093878293) (lf 3244397) (lf 4093878293) (lf 4093878293)) (node (lf 2023575) (lf 9372026945722454507560) (lf 2023575) (lf 2023575)) (node (lf 139103322218709) (lf 1062963868517138483) (lf 139103322218709) (lf 139103322218709)) (node (lf 2023603) (lf 7674737344151785357360) (lf 2023603) (lf 2023603))) (node (node (lf 1008911880453062808) (lf 8264898033328603856920) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 7084401006900703232156) (lf 9298059835337991585850) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 130307497681061) (lf 8707655913298387664908) (lf 130307497681061) (lf 130307497681061)) (node (lf 70926889492573) (lf 8707854103567829532742) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 1220741) (lf 9482770504547611443392) (lf 1220741) (lf 1220741)) (node (lf 3020201997) (lf 6862999529118679597084) (lf 3020201997) (lf 3020201997)) (node (lf 57729796874311) (lf 1062947927746248716) (lf 57729796874311) (lf 57729796874311)) (node (lf 16846266603) (lf 8707800032884510294036) (lf 16846266603) (lf 16846266603))) (node (node (lf 99516071190661) (lf 3178813) (lf 99516071190661) (lf 99516071190661)) (node (lf 1080961229026328744) (lf 8264979106917989695528) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14430036119) (lf 936845487502917680) (lf 14430036119) (lf 14430036119)) (node (lf 70926084202545) (lf 9445795903220870905888) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 103914654638221) (lf 3252619) (lf 103914654638221) (lf 103914654638221)) (node (lf 16711622825) (lf 9297996777246626889772) (lf 16711622825) (lf 16711622825)) (node (lf 17114554527) (lf 1153042462899437660) (lf 17114554527) (lf 17114554527)) (node (lf 16980582645) (lf 8560280138883256778800) (lf 16980582645) (lf 16980582645))) (node (node (lf 88255274414891845003001860) (lf 6641611576436974796824) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953575599) (lf 9150620994035402981440) (lf 12953575599) (lf 12953575599)) (node (lf 131407277777123) (lf 8781541968785162420236) (lf 131407277777123) (lf 131407277777123)) (node (lf 141304224653533) (lf 8781695128555888640080) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 94568470126724) (lf 3293449) (lf 94568470126724) (lf 94568470126724)) (node (lf 97318390243469) (lf 8855464061865049227292) (lf 97318390243469) (lf 97318390243469)) (node (lf 876621) (lf 1153019920830693396) (lf 876621) (lf 876621)) (node (lf 132507057873125) (lf 8117306070738196004896) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 14429708439) (lf 3293511) (lf 14429708439) (lf 14429708439)) (node (lf 93089501971846011145191444) (lf 8412616109902717845544) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 66526963769417) (lf 936852081955274803) (lf 66526963769417) (lf 66526963769417)) (node (lf 132507192107217) (lf 8707709969688055742500) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1288063580436160534) (lf 837753098071392280) (lf 1288063580436160534) (lf 1288063580436160534)) (node (lf 35738222026781) (lf 8486511174787770613804) (lf 35738222026781) (lf 35738222026781)) (node (lf 12987084341976316444704) (lf 666609716570521612) (lf 12987084341976316444704) (lf 12987084341976316444704)) (node (lf 2023639) (lf 9445624781828193304636) (lf 2023639) (lf 2023639))) (node (node (lf 8412526037914533249156) (lf 9298023787849274884120) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 96718788228421268288241712) (lf 8855473093253559795784) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 66528037642343) (lf 9445723834631716569100) (lf 66528037642343) (lf 66528037642343)) (node (lf 14093889002893308969022) (lf 9445795942803289505896) (lf 14093889002893308969022) (lf 14093889002893308969022)))) (node (node (node (lf 5436219405) (lf 3195163) (lf 5436219405) (lf 5436219405)) (node (lf 7449485359) (lf 6641602578033813061672) (lf 7449485359) (lf 7449485359)) (node (lf 7449747535) (lf 990890335050367008) (lf 7449747535) (lf 7449747535)) (node (lf 69826572574823) (lf 846764696781946912) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 101165808427158) (lf 3178845) (lf 101165808427158) (lf 101165808427158)) (node (lf 466967) (lf 8486511172588747358248) (lf 466967) (lf 466967)) (node (lf 1810525) (lf 1112503470458011718) (lf 1810525) (lf 1810525)) (node (lf 141303419117745) (lf 8707854084876131860516) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 53330676293657) (lf 8412417942723020161048) (lf 53330676293657) (lf 53330676293657)) (node (lf 68723570810909) (lf 9298023799943902789678) (lf 68723570810909) (lf 68723570810909)) (node (lf 15504023779) (lf 6493992581253686394892) (lf 15504023779) (lf 15504023779)) (node (lf 8523833403) (lf 8707908141265799938108) (lf 8523833403) (lf 8523833403))) (node (node (lf 1384489) (lf 8486511163792654336024) (lf 1384489) (lf 1384489)) (node (lf 141300197695665) (lf 9372081019704308629600) (lf 141300197695665) (lf 141300197695665)) (node (lf 108807751488355205487820872) (lf 8781370836397368541204) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 70927023611969)))) (node (node (node (node (lf 89070240841860) (lf 141304224751857) (lf 89070240841860) (lf 89070240841860)) (node (lf 3959791651) (lf 8412471988117571960860) (lf 3959791651) (lf 3959791651)) (node (lf 1630279) (lf 846775145632071692) (lf 1630279) (lf 1630279)) (node (lf 132506789159081) (lf 846758099712180244) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 83418980732527781374738436) (lf 3326251) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7583834161) (lf 9371729708147047514152) (lf 7583834161) (lf 7583834161)) (node (lf 51133264076821) (lf 990890335318802468) (lf 51133264076821) (lf 51133264076821)) (node (lf 1144046262788374702) (lf 1044923081460219936) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 6241624093) (lf 3211631) (lf 6241624093) (lf 6241624093)) (node (lf 8120639541) (lf 8264925065921484406828) (lf 8120639541) (lf 8120639541)) (node (lf 1135030266232520916) (lf 1071971072536854608) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 1859795) (lf 9445624775231123537968) (lf 1859795) (lf 1859795))) (node (node (lf 811043) (lf 9150341748868272947224) (lf 811043) (lf 811043)) (node (lf 9298010295745849426076) (lf 9150620990736868098106) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 130307766132901) (lf 7674692288364302270476) (lf 130307766132901) (lf 130307766132901)) (node (lf 68727329235005) (lf 8781713137456840015942) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 1237127) (lf 3227907) (lf 1237127) (lf 1237127)) (node (lf 7315234829) (lf 8264979100320919928860) (lf 7315234829) (lf 7315234829)) (node (lf 7047028807) (lf 1153019920293822476) (lf 7047028807) (lf 7047028807)) (node (lf 1941613) (lf 1044916484390453268) (lf 1941613) (lf 1941613))) (node (node (lf 7822122132367603810436) (lf 3309885) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1466419) (lf 9297996775047603634216) (lf 1466419) (lf 1466419)) (node (lf 66526426882133) (lf 990890336124108848) (lf 66526426882133) (lf 66526426882133)) (node (lf 70926084186193) (lf 7674638258362913259556) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 121506572181645) (lf 3449251) (lf 121506572181645) (lf 121506572181645)) (node (lf 4228358203) (lf 9150449846254446313516) (lf 4228358203) (lf 4228358203)) (node (lf 139653010899102) (lf 1153057309863182440) (lf 139653010899102) (lf 139653010899102)) (node (lf 16980549861) (lf 8707908134668730171440) (lf 16980549861) (lf 16980549861))) (node (node (lf 99517413499043) (lf 8264952076524132401176) (lf 99517413499043) (lf 99517413499043)) (node (lf 12819325087) (lf 9372026958916594040896) (lf 12819325087) (lf 12819325087)) (node (lf 128108608413863) (lf 8560226075896518934540) (lf 128108608413863) (lf 128108608413863)) (node (lf 139104664527037) (lf 9445804936808404729936) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 94568470126724) (lf 3244301) (lf 94568470126724) (lf 94568470126724)) (node (lf 130304007577741) (lf 9150666010240467468316) (lf 130304007577741) (lf 130304007577741)) (node (lf 876611) (lf 1112485875721568288) (lf 876611) (lf 876611)) (node (lf 130307900350637) (lf 9445471644047699640352) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 5972893719) (lf 3244363) (lf 5972893719) (lf 5972893719)) (node (lf 103916265447573) (lf 9298059825442386935848) (lf 103916265447573) (lf 103916265447573)) (node (lf 103971162662587912732344344) (lf 103366106218556) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 141303419363537) (lf 8117459195324550135844) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 12819112095) (lf 864783491928686632) (lf 12819112095) (lf 12819112095)) (node (lf 68723570860085) (lf 9150611975841031946284) (lf 68723570860085) (lf 68723570860085)) (node (lf 17248821469) (lf 8781316788803793485836) (lf 17248821469) (lf 17248821469)) (node (lf 113643749955258445950943288) (lf 8707800054874742849596) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 6912548903) (lf 9150485864056349065240) (lf 6912548903) (lf 6912548903)) (node (lf 96718788228420168508112928) (lf 8265105231896812109908) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 66527500754985) (lf 8781713105571002810380) (lf 66527500754985) (lf 66527500754985)) (lf 17114816751))) (node (node (node (lf 5436219425) (lf 3326235) (lf 5436219425) (lf 5436219425)) (node (lf 12819243183) (lf 7822194198753371848744) (lf 12819243183) (lf 12819243183)) (node (lf 7583965263) (lf 1062947929088426016) (lf 7583965263) (lf 7583965263)) (node (lf 69826438291503) (lf 8781496943784004911136) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 6107389971) (lf 3293533) (lf 6107389971) (lf 6107389971)) (node (lf 1564857) (lf 9371954888128416448552) (lf 1564857) (lf 1564857)) (node (lf 68725987057693) (lf 1062958375723958342) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445818464107209818288) (lf 8781695104366632828964) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 123705863954589) (lf 9297861658262689251352) (lf 123705863954589) (lf 123705863954589)) (node (lf 95509714830349899919622172) (lf 7084387492795500675124) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 15504007331) (lf 738667310608580620) (lf 15504007331) (lf 15504007331)) (node (lf 17114816747) (lf 9445795918614033694780) (lf 17114816747) (lf 17114816747))) (node (node (lf 3825541157) (lf 8486529178191163850776) (lf 3825541157) (lf 3825541157)) (node (lf 9445602264933595545776) (lf 9298240002412830916708) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 108807751488355205353373736) (lf 7674584206371291693076) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 70926889525345))))))
set_option maxRecDepth 524288 in
private def p35227 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x429c87891032046386c7a9845b08a642c48118e1b08b6116422990bf00ca3d3c009805b0456194448c892311fa1424882c49f1e99440e853910180f239ca87dc10321f3002c11250a7a1e2429c085828921ad429e853815d21e2433c034827521de429c878807d21f2408c034827500ca00ec86783c905360f34880856f0916065421990faa203116c22990dd1f4122e64a388b8a1f7036c87d50ff957e0d4c55750fb88b6114c86e90faa1fb009402850fb9c5a009485c907f80a241fc44a50f980d209d4867845b08a643747c4468b8d16119a877c34121720dfc44a8945116d43763288913128a225485c50a7a1de054422c90dd00f2429a87bc0791d0543be03490f1219e01e487790a6a1e343c40378d9ca1e343ac0ae90f0a1eb0cbc1ff50bba17601a2879c89d12060d0443e810492371164229891312362514481887510c6040c0008054a1e343c403450b988b642e2878d0c708b6114c0378db50ca243be85d90eda00a244a875c07900de359a874ce8300e636b2873c10b21ad42c60a890e1216221fc32888c51239439608590d0a1c715bc84250e188b241aa86fc56f091d4376489894510ea436e1a08104a1b303b418c87230971435e02c90d580ba00c413550d382223a0a868c06500260162867c22b0482092480d8ee2a19b158c24750cb92320dfc864c9231179431e12482471b6943164628864a187036c05e44a38fb613b409f855f0a42128c29d48879246221a47cc94711f1128e25184b8a18300fc25c50bfa152004c03250bd92323ffc28350bb88b609d485cc341044d42de276853ea16713b43ed90b2a16b13b4859c55f0a7d42c611782331ea542be0938506a15b00cc2d18418a1573d5c3ed8f54a15304e402c50a788b6114c7458e7304921942852c7570ea6150a851c7570ea614ea850c3411cfd427e18487210b89427636e869ca1370a04033487b924621ea84cc6e10d3d425e3ed853e8f6b1eac3da872487f3422447f43e787ce0fe418c5095859a0b2c00f5093878219422ddc5bb089610ba848c15d0a79423e01b84a9082d42360ac815b0631422e239802900aa0f0432750899206246a19ac33501ed421e232853c8d131a242334337866e086a1a3c2c9068d421636f848ea10704ec09984aca1031294392507f928a213a83ec6f1091d41ee6b1811d1cd141e62b0852291cb23942314347877e0d1a3b5c7510ed524fe3a8893ea0ef24dc429505d8ea21874459476f8ea21dba4a6d05d129941d64a389149fdb1d447f6504fa09e0b6a839c0b501e541c6463906f929e2532836c30f080941ae0428102a0d3040c4a8c73110b524fe3108950915b035c346c4910971183649f88ac843b1d4c306868d0439419e45582daa0cb1b2c36086b71f7524be3a8892ea0c71cfc33187c4919b1cfc46650618e860bc216dc2c105b5417e1638389064e1d0c177505d929e24e282dc32707fd416633387caa0af232c49ec93f1279250e39f87c8909321244a142f3858e0bca3bcc7790f8d4156163832705dd233633187c6915722ac49d484b90962332829cdd1021e3a9a498c7510e7a0cb43b4484d909a24c438250518aee171a827c8c91157252c455490d929e2432826c1f10d1e1722497c7370ed124b6497892ca0971d1c1784873823a043c6f84849909221ca176c2c705d90bc616382f0a09308dc11c8d96a08f3b1c11f8d76a08b11cc11f862f0ca1410e3bc87e28197032c07a5041936213444d4503f81a203d20fac1a103e91f3e491886c85d70b1c17547cb8f9e1c243e5503d94322a8c1ae8ab2a0771d4439c9012a0731c642d5503785920d1a819c751206522be3a087cc87bb0f7417d88af118d403e3a8900e958f1d540f6857f0b89101e5688ac7097e2b1207cc7090e3612b2078c0f9060603c2201c40705fe100a81acad515921fc45685033866e1cec3b65031866a03dc1898218a05f2eec60287ed180d40b609a84a90a4140ae09c902980660162813c3350435409607b80f5204704c480f5021816a407e017805883030cc40c080f692230fdc1f28318908b2114488501d84ca406e018805aa03300bc09f805891670ccc3b748a18066106213dc27b05f6228449f88b2a02f1d444a850158066016a4a8c3370edd228e197833503291f5e12b805a875f1d341d787d704f6254449788a2843b07a42e44217842e0c0410e5013866e1db2806d00d13d227cc25d89faa0230ce43b7500f86721db2579d00f15e62bec25d8ae8a01f403c57684bf15c5403e26284d115c140364f089ed097e278a4f0c4c509a22782805c5650a8140260f885770b89401e39c8766a00b251444a5003864e1002800c8611fff248c47e4ffd8e7e1c927fdc84511393fe631984669fef1bbc2474891920622427fac4f30e493fce36b86330cd9225e4a388969fe31b6c2464fef8c6209dc1124fed8e6e1daa7f5c94b12653fa644588d1928a23427f3c88d128e21427f2c6ad0c9d3f8e317864e91530bec45488af929e22ba447c895128a216a3c1c6ef09191cc64a288748783246c481886285f324dc44742f785ee0be41ec434b89fa1cc43d340b3814e02cc00f41cb87821e0c1a541bd837a072c00f4fe183e2172a7efcfdf1806179c5864fdf8b9e17545894fdd83d217121ebc21104120c620e2c31d06a60f5a0ddc1bb038a007a3aec74b0eb9) (ReplayFast.packedGroup 6 0xf34882829b2212437289fc065007e449e2b387db212e448e2a0911d89e6444e3ab84b8a2130f241ac836b0f42344c6878fb30632159c451819506562a82882c065007e34747de85670fb6425c2a084f3097142f60348275217e116c2298fbb1f6209243d090dc9f3b025c0ae807f012e3e7423a90bd220a046c08f8dbca20b042c144856109da42cc88491018326064419883fea17b01fc23a910100fe025c85e910508ea08bc03780691b7a09d43d090ee8947004c25151059f3a158488950bd80fe3e7485e83cd0792025c03f847500de37142b387db0a821d5c0328069032a064c020803f050a43640a6510180de370285ec3cd08ea42cc0378dc49f3b11e423a8b3d80de370a538c4910e4929be0bc850692671d9418c409780fe025c4994953a17a1942499c47511e301e473a48bd92661c12429c34108b2447204bc07f012e11d403c8e96812f01e404b480d80360752251c01b03a1025e124809700fe11d422d84531d261e843288913128a21d444a807f08ea025c749811f06fb116c22c83410137026c083409780fe214c53784a300f2025a0b3ca7102ce275a04bc54508ea116c22c84531d2e3a6c1248799079a19444898915123225144a3892310ea22544788953117a20343e8834106fe0df404b81510212026e0058228812f3a442768543095e10f480c8ded0136025c26f4a6f88ea3e447ce847508f2157c7c883cb09da0a2422d8453049229bc201806902224404137868b167944067df86ff0f32291c28d8bbc90a701fc251847510a63a5c1e5822f08ea11e47dd84ed08b244140a8811122021e241a0911d86fe041439888b6a20311d423c8fbb1a3a346489a485389da116c229824910a644043288919124622f488e510188f211d43c487991a4a3efc691913490a70924429847908ea116c2298e9b1d321e643288913128a21d4889815120324402889c4ed220b14fc874c069219f1a5c233485388ea13b47c888531f3b01cc6e0485388ea116c229824910a629be0a88a6f0f321944489894510ea43a2537c0731b89214e12483cb0512100c23c847508b6114c034853f0fa23e743cc8651122a251c4a9880d10a605b43488a6e9f3b100c8898fbe9f2301bc6b444a380fe11e423a8f911a3a3eec74b90b3079605440b0811100e637042518f9d1c6e1e248708875128a22dc11790b09f2301fc7c890cf08a6116c12486511232248c45e8913128a21d4882911d8796444608890b0a20b11e423a8c6f1d3242cc0a88161094644066f6811721c1433e03f824908a6116c7c8865110a6244c4a2887508ea42cc0a890cf21d3116408890daa19f35a408d891a90a711e423a88529f231e247c8807ea14f16143274f9188f211d47ce8cd580f23a62429cdc300e63a62417c7db105d01fe85388531ea63354669807f1f2243a47a787971eae15bc0378d9d0916408c24784331c361bc48828f5102ba4444032803b008200fc012820307ce065404280db219d43ae7ca8050a1d33e44429828900de43546ce50ab8ad613b4893851e9f23214c880407f90a63d4c8538f4b1f223d3c3cb8f572156159c03f50c18a0623e447450ab90a63d2c23b8f53214e3e447a7879721563d5c7aa8cd500fe057484b80650a8213cc86050c7922a251c474482f906a20bc19983fd02c60a1429f84650d3d3e464298f4b05123e4486a807f80fe39ca7ced0b302c2448a7c8c8531e9601dc6ce4e2d8ac64212429d0a721d6447486388531c5a158c7d04e2da18e429c8758853223a1e842b18f9a90a7429c875911d218e43a4247848b0866214c7cb8fa10de23e7401980591f22042c10180791d16057481180651c5a00ec24f802501ca44f604290cf80a2027c7cac8511f1f251c43448a790a20142429c433219e44743d08f9b0de23e5401980591f1e042c10180791d0e0574098806500d238ac01d8275004a0394042805110a2214c4a3893710d2229c04e836b054143a685390eb00de43a289ad1350a3d44ee25384a1223d06060668180a27307941435137806e107289ac4a72267128489248ad8fb614ec3ab88aca26310cc245512f8db61222896c53b0eae44ae06b84b8a25324dc4354907927a241a875d0a70f12431c2ae84ed0a3e449c87590cf225201e474551298f121e6403c855d09da147c87b816102a2148c09f912702163a3c6f5912321c23a3443e8903113a09dc85c50eba18e429c3c4855d09da147c875912789da157488dc15d21ef429429e806509224302863d0a70f12431c03e8f8922361e647c684ed0abe148c09c90f6a1ab04e486a90a8a0f313b483c4889918a2222892d11f08cd448e276855f0fb6147c890c53b0d1b1d5c346511f8c7618e439250c7a14e431c87480772235425e0ae9096a23b1e643cd8f96a2373e243d08f84a1d336d43d08db0a18f429c86390e8a1e743cc85c5119913621ec08250c7a18e1e2422c845309da1584291851f021604d424d807d1b5a38a4014808500aa216c42f8945126e21d4435810706be028a88bc3e706321d9441c50e9a1d201dc03f8d66a22b075c1708318a2271a441378b3ca223408c08c8e1aa21f0384012910d810a02723bcc4ed21661de429f510b8ad6122a84bc567212d44263f0853ea20f14542335103906a14fc41b877d21e31cdc3e650e78ac240b2858c34106fd429e14490f121ce)) (q (ReplayFast.packedGroup 6 0x451c3e38161175123f66d4810f1cfd21d643a8d650226368a43ac10f023a39e222dc94710b9108e210809700fe23f4211887508b615940ae848f00d201948a58691007e2eaa48dcce319ca0c6248ac1c7042d116e04b807f084223f42118875051238b486b8149005e016c115901100f239e4740845b0a9239da487c0b501e1116e22d845908a6254a43ac479051221d448d856502ba122c0348065008200fc48790230aca33bc676828907ce245243acf731efa0a2424785650ac639fc2018f810f963f52211c09711fa1084276855d084640642478f9d228e05440b086890a761a3428f878910ea404603c8e7c90eb21d41158245203601e4727487588b6114c3288913128a21d403c90e11bd13e7604b8423084201fc48dc47900f239fa47ec421012e01fc144891b0aca23f423c806f1b51246e48d8421012e01fc1448f9d00de35946d18da70466450c20187cb1b560f4c3cb91409fab0f4c3cb8bbc92a739e47ea8952a01700e420c4fd59d021e5c73c491b8842025c2118fd5123601cc73e4fd5812e108c2108fc980f2359248dc4ed012e157403f842108463e74247914b02a2116c229824b1f921e2448d86509f9313b48504f9d88f239fc0398da883970b240e5486989da1482210c421012e0a24434810b1a6b15940ae806900ca06440c983b7008200fc1989101091e2074805875721b240fa5dcc7a10ca121a604b84210aca05740348065007e123c434914b0d222eae2799113201522b658c8afd0fe22c72434c09708421594456848b02ba0194009848f084600fc020803b00d20a24434890f889e1bea434c0970842159424584332046123c03f84790de2243c7e78d411a86392c7ea83e7010a0094101819501b6014442889471f9221a424f809e921f025c210856500b608ac13a807f08f2243c3d090ef012e10842b2902305120f2448ac195050e0bfc07a490f851234cc69a83e7032a409417f8286915b025c2108565051222b447ec48f0aca057403482851c5a44042118065007e010400980190d22402c0a687570d1a43640ca905b018522b603f8479121e23f404b8421084601fc23c8249115a14a448a854900de373248ac06f1bc523f603f847911fa243e0378dde91fb025c210842302ba0194009856500fe11e422d845908a609245d586f1091622b43d085290ca2246449188fd0a12126c229845b04921e843288915128e243c219841d0b0a01bc6e68ddb09a2080c2ff4bab812e10845bbc565091d22b60378dd488470574034856509da42ac247853f214a452c1e290e48843025c03f84790512108408584230aba22b2211c2890846042c456d0d70ef3044408f811b1ad9108e08584ed0a4614843a08b770ef222b43e387110e361f7c2114ba98fbe44825bbc111023635cc80c81171bed108e895853a8843453404b8f9d00fe108c03c84208a53116c22c84530f42254a210ce2d0f960a2420185291d6e3aa41e6879b08422ddc1478bb88a5338b43e58289080609245dc4421977a1a2c2438529175210845d54bb9a0223adc7548ea1079a1e6c5dc50118a8a116c22c845321a2194448c892311fa141c7568e9d079a2ee621e8bbd090e2ea2211c079084522563a890108847025c7ce914d1c5a1f2c144840300fe22541e684231d521e6c5d885491d41108e1e6848f0db60a24716840321a22ec485d90db0a6e14d45e28bab0fe2108c5e08bb90d1e019c5bb804105220cdc56950db9762123c36d82890d161a240338b77178a010414887f115a60cdc5e050bb80d2452c032869109e600fc8898540912b38b422d845908a63ab475b87a104921944489894510ea225485d815121b51a8e38c863b0b8e1a8a8a6cf9d09da025c2ae848f0973452c0b086df08ce1a2431d853b0eae1a3428f87c70e1a12e28a5c0690d2214fa8a4c5510a0d451e3458068a28b15445d850858aba42121a4c2c90691450e36f814b04de28ca8a0c26f168143463cc87a11d594286291851f095205127cec07f08f243447ce914308f201e4124815108b611642298eab0f421944489894510ea428408250fd859e030a7cec07f08f2450c04b855d00fe43447ce848b091e40640a8807921f9442643a809f128a219a87ec249086611e422d84531bee438443a89451226213c32887991d721bc47588ea301ca00f410190fca1a3025c03f910921a211e403280132282450e03c8eb4a283016c115845b08b2114c8a185450ac645143288919124623f42839140a28b1e643d08fd2a287016c115848f0916450c229845b0ca2246449188fd08b201e475591450a0e1bc475c85491d454516229845b0ca2246449188fd122a251c487843308b23ac475582030a0e142424d841d1d46161426885fea2871e848a0c0791d55442604b84ed214a157429f848f00d243dc1e2851f21cb204c82150d180fe3e7623c806f00f235ca04bc07f08ea025c7ce815d21ca042c03790d11b3d439603f84751f3a025c23c8f611ebe0a2422d845908a601bc6cf90d51eb608cc85e8f630f2e194448c892311fa141c2a48f58a17b057489f4f9d812e05747ce90e5217943760858058a17b025c0ae80971f3a01a403f847508f242f41178275217e43748779105a2123ebc3cd9104a2131e643d0913f1f6543767ce809700ca01a4142903700fe11d41178275007e010485f845b08a6) (ReplayFast.packedGroup 6 0x3ac076831888b3214c7af84590ada3d8c35486c11ec2251c784445980de11622c9c5930b6e160a22cc85308b23d7c7848945128f0a0403449459e123d843548f6307f6064a49ac03b00863d2c528843d0849214e037885291c7010c03544599ebe11cc471893508b22514360824b0d5a3d8c82d8f6102a242ca4a2cf0902ba23ca2ddc0430b7524d60858f5f08e604d470e8029047e015442d88d1218a057431789351e9624de0218064926b102401e88e509ca158429e84af10ca1092491c20d0579240e004822491c7238c47ac06f1e11238e0858f5f08e604d470e802911c6015442d87310512214c870815111e701a4032828100863d8423c8f4a91c708fc7af46a38e221a8a462c0291fd521ce11690488fab0454439476189b627822dac74f0b691d2e3a587608ebf1d2c3af474d8e9a1f52213c409084d0b5e16082d685b30b0416c4425881210920e2c3a30389211e462884691832314460489f918a227a449c8c5112521fe462887e90e3231443848c3928e230a41ec947107922364a3888c917b252c45e48e192962522440c94f110122fe48188be8767248c1d948df924623d241fc937107d237649b88f291ab24dc46a4841928a210241dc94510751c1649a870488c7238423148db91be118a461c8dd08c522c647184629083236c23143b391860eca17dc8b105f500464208010907b20f40084847908e0042421c843002120fe41f8010907720ec008505190524172821c753208541363aa904ca0771d5482850078ea2401a459c7511165404e3a89012a0131d54804434f85920d3a1a6c2c906991f8e3a987e28edb1d443b647698ea21da23b3c7510ecd0246166809085df0b1c17745c78eaa171a7f0c7551fc1172e3aa85ca8b871d542e14fdd8eaa3f722e2c7550b8917263aa85c8834f0b2c0d347178e2e427a30cc619207542868158d9e90a7214c848cf4b20d3010c832c15d00c93fae08a8feaa0b7042c09a8e1d00523fae042906900a93efe01c84a71f3b16a420e442189e21082429c8531e1121ae49b886b013d249613e831890bb240c49248539ebe40ac6cf841f19ba3364429856d10ba045470e8037211e12a4816841d08a213c427788fd8b221684392485d807a40ac6cf8409083e3d6421e88fd0ada0fec42e8ba982ba064a47ecf5d11fa34d45d48e1d1f2311448474d3588a210625d4c585113b18bc11f908a90a7214c432c43d1eb1214e8158d9f17523d7c8158d9f004600f42398409113a214c01c8ecf04a2015443288c511b21094528c4af149f13b42b0909090a721747ac88531c3a423c254841d0c2e184c5278a5f09a2158452848539eb20394042885290bb3d640118473026a387404280e510a600e4767825100aa216c42e885f128a251c49b883b10a221ac008886d80a206ae0d5809c90a7008c2398d350936027c435886d126e248c42f8855108201540288011045609440fb819910a63b3a69ac417083a16142d186050c263b3c128908b0c5618b47b082810d3922767b18f5f2056367c20f8cdd1eba227447e8f5908a21d6c20c9007149923f601b8d351c3922767ae8f631ebe40ac6cf841f19ba336409a8e1d1a6a3d6422884170832227447e4d35802600e476782510b12422c316909b1ec12eae01a81d4975313b42b0902d022a387259ec62d0d0917de2d785f690b3231442c49539b3e154c6d048fd9eb233747ae900708761d6c5268519179d22762768545113a401c21d875b17b6293437c88f18a3a44d244ecf670aa63d7241bc73f0f8d0ce62b4848e80ff01fc19c88371e963d7c23c86c11ec23d8c85e8339106e23c243ac2fb0e0a3fac45848538b46075241bc07f08ea1b0c7a9482f88b243ca0edc20f0631074e0ed801703a5108e020828300cd10862778724867301fc144882f02ba01a419c842308ea11e45d5828508421f2c882829f053a40dc1a08b9521ea2afa210c07f105e0ce42118475051243540378ba8867320bc0ae8065007e0104034807f1f7e20dc89f856700fe1a9421084791a3e3eec69083e70d7a3edc881856707ce06543ee87d90632445c45183390f9a1c2c39f8fe10c4520de0ae90b3217e108423c8b3c905f01fc417842308ea01e44a9482f90a63efc677807f045e20bc0a884590682041443e8903113a0a5485c482f91fa01fc35288751f7e08bc4298289105e151414f80791a6a3e72417c0650026006403482850fb620bc29f84f500b220dc457814907fa0cc466ac327018523f603c8fbf1f2121d67df807f19aa1082429c07f0d4a0a24276855f1f7e21d43ed882f0a761ecc42988fd08cd40fe088811b1ad1214e2af8875051201fc352882f2166054411788529fab089c467cffb10f9214e3c4829f10a521d643a8fbf19a922d617d88cf1169335623c8cd490eb3efc2af807f0d4a0a2421090b3045e20bc0a8878921a621d27dfc47f00fd20de41a90f1106d21de4a388769f3b11642298e930a0e23fc48188bf216134d674b87a11d2533be08f81111d251d8e3b18838975741947df4ba99b821b046e249539d2e1b0474d48fd8eae042c2908491223e044463648759d060f2c429442388463e243658fa088471b043618f8c884310847c484771f3d108635686c31f1501fe211810b0842025c03f8479051234d486b810b11fa21d4276855d0a4238b4291848f0e82))) (q (q (ReplayFast.packedGroup 6 0x126c8cdc085013d466631686790c9d45ae2d3916a8357169c4a74095812a40a40d551979ff6210a8cac2650062017a8c9c25f00b9463e3e78860a30f44a443c51838e7a461a8afd08d03252f262d78bc88413456c0d18208a2b718dc87ac6350e4942463a382f291eb1e24280486591aa23ea0d5cd9f22b6457c0d588f48c4b1084392863708cd116636986330b3e460a0d5d09103563d6c0118cdd19b21164374917d1ec211e4204862921ea3b3a0d5d06908b2337466c86e922fa3d847a586251d9e21940d58f58a2bf367c8af918f11e946462f48a24a31f41a47ad8f5d1e9600f421f918f126a3d828c7c40909ce11c423c85af084e234c8c4c6311185457e6cf915b20d23d2c7ae915f08b2423c3148e1d1d9e08048c48f61231b18cc8c5c4ed08cd462601e802308f216bc2138f5911b2039442c8050a30f0cb43b55185811e12628afc4471eb12eae00e81d48c53169c80546258dd2167c106825922be45ac33986250c52074c31a87bd0b960cb40f680c797560bba060c0c7002a03028c1c59322e1456e834915aa30316542d2840f084214948bfc65d08cd456e8ad8d9ea2fb251c140842302b6056484683d707ea0aea8b8c66b0f7a08228adcf4b0866456c76784511eb206ac8b88f60835711642ce8409004611e40d58f5b21eb11c411b917d10b643d28bec4e708e218c442041ab807a10240118a51129e109470e88d311b203947c7885900a2021408a81ab107945ee08a906aa2b711448bd88f508b209648ad517b88b2169c4a7806f1e12455612c9154a2d718cc12c916aa2f33fec437515389b62d4a88bc009084d0256848809508b24074767819b02623874012808522a6102401e883b109e222c22c901d1d9e066c0129173222e3c2445081fb086601440728f58a2ef0ca43a482eea2e7097c80a4095a0d202548b98f60a2eb00e42d3841ca2e7367c8b8c8f5126b05744a340959b3e23d408591531b3e3d2c23c8631007a102404a802308b20964767819b126a0154431885b1ff620ec42080ff045124d60cd91531e9611e4318803d0812008c23889351eb609d409a82251c3a2264042883e926b3d2c01e84090046042c22a84711eb604d470e8085107a0044469887b0206054449a8062812b367c834809484131084233409591ea11648a98f4b19b2337404a86330c6a3d841048f5d0b8610fc2d7845116890826374917104220824846806500d200fc13f8318a2e30af415b83e302fa0fd413e916f80ca00fc18c51178b0a16740da82011eb902567a591171d9e066c22c802322a6042c8a78f5d0402025470e8135006e3d6c238805510c622440da85851a69025621f8201007a1024011915308b245bc0da81b30b0a19b436c8f6108f216bc21388d311b220f442c809500a145be4459165810a20ea88bd06911ea11642d380390832107488b863708a21ba41068673057a14743a09164a22f116488b915aa2db18cc8b5c6d90cd9454e8829152a2d321ec23151678c661b4c33651558dd208342cf8673057a074c3de9054a2a7367c8aa84591b3e454c11582311e1241a48adc03908b2169c20c915b0c6e1144374820d0ce60af40e9874322cb0fec3e4515ba2b619b433886ed0f921df63be8466a2c7139c0835161907e21e4080515f8dd2167c33651538456454c88b515d877a0d228adc5a50ce21d0420e515981760bba8abc7410f91455611b8ecea2a7336466e86370c6a08dc76780391f7e169c39284a108394546468884ea29f1ba42ce866ca22f00e42d386710a3a107222cc15d08b123ce24a809088b31164479893700fe3c2285dc7db0a7542e68448842a143021408c810288b3057422c4f63805e015a4f0c19b044911667af90a108de278422c8d9f19b233740198947084624dc0328f092046016480a8f4b007e3874085822b0812009431784e7010a23944208871122623dc88b90bb1ec60f9c0ca80db2172027a8a6c5850b1222842258f5ca2871e0439251418e8a16aa88bc46f0f2e1b0432850a1a1423d6a877c62f0336211c47249e188b2367c81491171ec23d7c4f086ad1e1211646cf90a11eb611bc31681311c3a139c04290ee93c311646cf912b08b2367c814911708b2367c49b8f4b08123d7c8508f5b08de3d8431681311c3a139c042884111ee42ec316846f126e3d2c20488411226193c2c288e5113e230c48f88d3114210cc8778f0904ee3fbc34280090fa2278421250ef806624dc7a584090fae3b3c016819b11ca227c4238225007643ba850c459214144868908224a27f23dc281512b821640a2890c89f11c9445e22c8d9f220b08ac80a45938346164a881c4e710814406225841aa1e71c6c889494b8e0a07fc45a445982ba252c0ae8f5f08b23d6c47a8473128e3d8411f90f3004643d608e8054a1e718b443190c51ff601a413a8225001e139c47250f1808643be13a806aa1cb068400f50db89ce041286cc3fb0dc20aea86bc12b00520152869c5990b521c9285fc7390c0615dc2d550bd801606d285dc545217542c639884e72162040a85dc5032173127c7ac50b38e62139c08390b1801a2102855c4e7214b0214083509f8b5e109a82ec42720b71a0c7f5c85d11ad2786257854088b3057422c494f806e12a420e445988b2252e47988f492930f5c15d445982ba11624a2c44b211d24d649a8f5890a7) (ReplayFast.packedGroup 6 0xcc01e84090a8e3884786802501ca45cc3eb815d1ee23b4c034862f033621b413a88990449312e814902b021612146718c4b1c120094072849f19cb139c04291be989740a4085803d081245cc6258e2323ce009407291fa98971a9431786ab1896039424f802523a1312e6248c4b22fa3892671c6a51e1a3394671917322fa3dc43558f72a3f7127c273886d11f6140a873c033007a10247858e1f215245cc0128f650fae3da48d28ed0a05b19ac3c491b523fd354608e8c2189ce140a4a9c09508a2254c8168c211aa140b6234846d08d6368c8b38da6984310244a980951cea11442198f091842362c60f8d65006e368481691fb090a1a948be8da90c621aac6d3859d129e10746d1849b095612948ad866b0f12439c8ffc4631ffe14028fdc0370812239c873884123f618bc24d8da70b3a10728fdc8e911f2239c2048841115218ac3178da91b4e1b4c2ce866b129e1e242808da2a1cf139427390e71b4540b62a285471b4613b481651f78ea2188a8f7c6e921eb19cc336877b21e9459e2ce894ea0bf1ba42ce8673041a459c82f81d2a2cf083412c82bca2ab08dc0cd8055107e217a88dc59d22cd35e621291cd098e027a4a9c09512a635460388d9c92a7114404a895314a301c46c54953812a10cc73a803d081247bc0388d651aa2254c234846b1b46369c8aa8d790336294421288d3010a20f24a9cda11aa2039420491ef086602548fb91ff223612142a289531b560fec5d4511b810a3684072803d081210cc47491fb107a04640cd8da31af200e42d1841d09da158488d51ff983e3084352917d1b5218c435586b51b4e36ac2ce91ff1b46127c08c91d0a3ff1edc2b6852308ca19aa8fbcda11aa203948f78433012a042c0a691f723f612142a289531b5613b484b815d21ee14f423380650a3e03643bd87b7222647f638f863ca3f7021401e840911d223ac7c7886d013e35e424d91f98072168c20e51f79aa2307c610803d081247bc352917d1b5218c435586b502ba369c6d5859d22aa1edc6bc8673033621b41158899044a47d613a8068a3e718dc31a84a709421c928f8c19b107947be01180251aa147b6072809ea3cf00cc80a87d704be3b5a8d5c84111cd469604284e721dd45a611c9168a31345cc7b8516988d61aec3178589229b193c7aa88939126247287ed09f0c5a236a87dc8e709093d863ed8540836f223441e81b7010243f27afc7b70a3d3d6e2d391a49eb3169c69a4f55833606d27a5c8d511d53c2603880949d9f139c4614e7588ea11dc7398f55126a3c1a6cfc15d0a7d33762af852299b718cc34f4cd78a4a1dec31e4095812a042c66b408d811a0c6266cd169020d335e8148d9e812b367c04a902899ab09dc31788e510fe227c87d48a988f2462230bc9250303058403240959b3e185c09f8f5b030211bc04a4181830202567af8d9f012a39d403c901504be3c2216dc5770e4906066cf8617027e3d6c04a8e751eb2152c0c0893702c2010c0338275126e05446cf90150456185c09f8f5b09ce00bc04980951cea336466b8cdb19ba18bc03c8f090fae2494767831b004e45340cd82251132226c17c887b1ffe06e40da8103020a140c39a82db03f202241a288a8911321dc44b90fa83033d647a5843d007a10246cf9015045618fc30b813f1eb6025473a854b01ce139c0178cd919ae336c66e862f23da01e478487d71d9e009c0cd8f6102a2058c0c0849b0a0623fc47b88fb12023fec420883b20ee2224112822908f20224028817b07520774190827a8303105c20e84510c36184c8f3803f0082018418c82bb030233527b0c40900d2251c8d58f611ff611e445851ed9b3e40541158617027e3d6c273802f00320204057806500ce105c20e815108a2168c0818ecf04d621f40cd8ffb235547ae27a84f31eb947a631782330c9e422445851e7803e019c0e0857b03d6069a8f2c4f508cd478e317884091b7235446d51e18c5e230a8efc7db0d3547763178224a3b71e5c2a8850aa3b30c7c3af486d810a41dc894886d107d475e29185210e821dec39251d584be016a8e9c3c902f5474604284e7013e21c44724617812a185c6cf90e18066052402c4f5d8b2a16943924e1d9ffe118a30bcd9f0066185c66c8cdd1c3a228420b84a7094213b42338579223e010c216842f096e024400f8ac703da168c0d34e1d9c3a025430b80f11cea3d64071844b1eba010c8708d9f00661f5c02d80671d9e097c14082a3054e08047af8f610d4e26728e7c75b205d473626784bb0849185e04a8e750c2e438603c8f088c2f3d2c01e80951cea387407080250812367c0198cd919ba02143eb805b1d9e08ac0cd8011107a210c3e7887b110e234c7fd809f013a46ac24d82cf1eb203c40338069082e107421e803f008205440b184510c2e0c6487083d7067610941e484bb02f5472e2d181d6a39321ec00851c780661f5a8e2d0c500a93f963168fe4a387129c25091c1a2b6462a492c065124a019a8dfc503013e46f6438890085070a0c1428318a37701ac8dcc16102c60c62492c3c3124946de24b9112a36b13942334d9f9b3e02540368e74a36713b428f408f811e46c625a8498a35f08fc32751ad900225fa8d5c27505023d848d4c6310449469e01f80410631427e23c909ea34b09640e951a3a2b6119a8d0c4a521a5467e00d81d6a33b)) (q (ReplayFast.packedGroup 6 0x10b2850c3310801426618782ff01ed4036009919e9e0300740eb4efd8c7a119a77ac61f042d2cde28b87410f892cbe8698b23807210721b6c36d06e60d845bf4a2f965e0d745158353145d0d76597835706ba2c8a2f7c5ef15ba175c56c4951810a00a4083895100a92cae1638b371dea2cac1b28a2a965f28b45908369165d3bd659b835f06ba28d25f2c07d192d2f3e62382d319152cde16482c7166e2c841bb8a2c93b30b2416389d8979708fc11e8d8a8ec71ecc3b14bc796822f1c11d82351b092f1e11e8b41978e2d045958353166d2f1e5e38b2f06be2c8a5e3c35906d62c8232ac20304023232178c0b905e1193632684570ca927ce09a84a9006e03124f6c68f085d276609d83f30f760e6a26ec6d52401132e2c784208993170421842f18e920bc2123c25304a23aea121c2431e2209347634243848e090c76b44c38986132426589db098a277a265c4cd098e2f3a264c4c3178e276426d8bca8987130c26489ed09ae27ca264c4dd09b22f92261c4c30992132c4fd4bd3a0de241256bc2fd0ed928ce5e98ad6946328cc518864314693bce39691d89dc3177c52d45ef8be2176c5ec45d98bb217bc2f98b0c9dab1d543a9869a97c700d405e4be1a01a1d845efcbdf098e13045f14bdf97c2134c5f2476189aa1d842668bde97ab181481d408d806a030405f82c701192f4e5e98bd50be617945824bd597a62c4c2f68bfc97a717bc2fa85e916052b5e56b8bd517a617ac5ed4bd58bce17c45ea4ad795b62b742f18ad69d8b1b7c2444a6f8c5a11dc42041978fb642620b6d0010a0503ae0cb8e5901d601e476240eb81d629bc0cb816d1c0b00cc6c1c05b00b2096c0a44a6f832e29bc72c40eb832e39640758a6f80da360a075c0eb1de522fe0a1825b00b903ae5378ee9117e123c0cb8e5900f23b1437b8f0102da381407080eb0aaa03c44ba901502860ac476a83cf13a529be0cb807b1cb122fe0cb8e590aba01ec774419794de3ba48958ef50ad644ac77a88bf1b0601bc7628a6f1dd242843778efd08e61bdc7808ee10d4a05b4702802901d608fc02a909310be1e243cc91291daa04ec1f781970a4e036c8ce512b917e360c0378ec514de3ba485086f71e021bbc77e8ee10d4a05b4702802901d61e5c11f909388e6424c02a50a194de3ba42478a6f0aca3ba277fc3ef05713b8637786e31dfa18b477f4a6f917e01c46c1447f89ce428223ec47d08fe14a245fc8bf20563bd245fc16d1c0a0094075803300b204dc7798ed5093e0394042809f2426219a0c8d01f027a09aa0b6c19120323bd401780eb00b6407c811822b027a396476a807909ce3b1412f8efd08de1e841a088bf020a05ac0b6837f0a0e230448048bf90fa1cc445f88f714de0dfa1f1c3f3032d06466c183e31b06486c6c18191026a3bd4273847102663b540ae8947126e01a477f8ee104ea102423c863104760d04472889f044d328e371848e9943216c02a4191a43206441f1c06d1cb106460ae8565194632840c9819100de3b14034827d07c6214a075cca31942042c89592211cb2487476292231b0601c4774811b023a3b5477a83ef0ad6065c0c980eb01da2494020908ca43b44ac085806f2439488e895810b203d4886895810b00da487680f8d82a25748748958d82a43f0c0407a521d822a381290dc06f1d8948660388ee8a42f0b7c05e52158c5e08a2212c03d0849484e39883412155484631090128e531ca43ae520f83e217123bec01f212a07ac18c477b8ef61df2906c01300360762905c28502b601a2904c277044d481e09c8520a40b15ac24748498086019a3a5ceaf1d661e5c753472b90260f14348904281d31cac26a80e910921d2a1d3c3a707b1480e34487e297a32f4456e8ad90ba22b5a5e8d2030bd6177c5e8520397b217545ea52018c6619ba7acc0391eb147ee36c869ca1fb102487e51e78b5e46228e8c7db0d4146fe42388d8a31317e48bec84511ad43ee2a686b50909439e290852709ca1e2485dc8411226194273ad0870a760f1c3f14e21833a07841124e1b8c6619aa672c15d0329338e36e917c98cb13b429e4c6188ca19b2625c03f1221254e2af90ba929700bc09f805e90db12ac84045758dd200cc12f859d10d90ea604a807b12a6114404a83a908d211ac2ba80331cc239e473e825f0b3a1ba4436c05f083a147433945758aea40ac7864575a05646221d4c953012a39d422883a90aea408c73945758866025420490231cc239dc2ba90152032097c73c8e7d10da312c87d486da02a097c73e84e723c515d62a285471cf204fc25488688753254c04a83a91c3639cc81580251e9e40a47a68547093e042c0728ce48753254c04a8e7508a200f42048433006640a480a822b10da39846308c651bd239dc3eb825f004a03947278e7d033618bc6258ce3090a23a447388eb20ea225c41e88c311a241dc3278651045208940438083084e01442ba858b0ee607841d4894a99c7042c2048085107a20ec46988671af1312e6318c670d4a1aac35f8e7f1d02108c140894700ce00fc48882bb07ae183c1e386a090db40a4085803321ce40ac6718c4b11d223ac7c78e2110da382401280e5093e466a436c03d2052042c2049173237e388c8f3802501ca21b28dfc62f1d9d388601e84091c423c3401280e510da1f5c7694ce3a05240ac80a822b0216) (q (ReplayFast.packedGroup 6 0x455617381d29173047c45c42d786b60b5a87bc253246129be0159154919f24dc87b436d845e233a1aec36d06b9254608a8950864b11ac53740e9864a03a287dc47721f50b6618f82d8a473139c91c45ef872649ca0afc56702bd1176007845c848f092c12345d98bb217ba3b0c0db0ec1435e37b83388b03160494a50ab88e2435a82ac11921550e1e1c39054a53700cc20b42f186560bc2068c0d10d19164e31c8592a53318c411440c7818e074a916c44d24594a5e1938404a52b1e1431e42c5846e4482161c2c50586458a92dc5770c0e3f72919c5610a4147a601a9232a37f1e2432651698f9e0042892c03300ad3e0623a843924453dfe133805a9ef715742474f7587860a1a7b6c49f0a053d5e17c8898815302a400f4f1587ae0af2784c10d23353b6e01391689d031cec3b34dab894214348924cf1889e30862d1900a8faf1b8c246400999e23c247bf862f0fae1124245848d0a8a1a940048dab0066405481488a1243208ac0858585093614647ba846f0c9e24647ff8c20801301bc78a86f50dc60022713c19b107d1f5e7b68f751eae00f42048cf10aba4a54247848b1b5610cc2278033205640647bd8e811c4e01e40128f15010a1f5c3718edb1f02066c8df909e9edb3c247bf862f1eae11bc8f492951b564054115803319e2401401e84091eda3a0403c8f150fae3b6c273819b1082089423c82751f0201a421186e321d7123c24692910a5a113c92d85c69edb4a546d5902902164054678902302ba42cc2b28e2700d210cc227848f004a02147b68f7b054e127c0728f15013e080c875529599e23c247bf806d00de3a0478a815d2166251c227800980123dea8f4cf091efe216c8f490291b564a4e011928f823a49a28f4c4e7021623dc7ab8cf123d23e049478ff1889e3fc2947cf5711ee042c2738cf123d23e042118f091efe11bc27b8f7b251e3c543718281091e01a42a2817f2522140c0a5903b09360072948c5330d414a3e21f884f007a01bc10180791b563a040988e27004a4a3a8f4cf091efe11bc01e840919e211e48f48f7b251310fc87e51e988de113c245848d0a8a1a9437a85031e2a126c8f48cf38b0a1052678cf091efe33cc678809508d601c403d807d1b563a0478a80332056405481490230fae3dd4115810b1c4e3b6c012862f22d23dec6718f810d564a24489864f0b0a2284945c44b07514a2623b84e708d629bc858840902a224dc7ab5169840245a2784cf09012a01c49455213806e34d2784d2891b5600cc9468f7b22e63c5410192131e123d5c01e8409203a3b6c013819b00f23a048118e27010a20f4428928f80a203947b6528d889e167420c52139e123d5c21e8f6c9e13484c04a8f09251736ac03e901504be3c52784cf092427112424684490c523b6c3778f15045a4a2c3778f1508921b9c3148edb03f6085c9098f7aa51711243c18f1524421994450806f1b55484e9098f6ca51301b4740806f1e2a45363778b7680133e048a68edb0d4e18b4239802300da3a0411f80091226216c327865100aa16143c4810b201610cc2248f5708f200f487e84e509f63dd4943c56b0a45002680288d10012089413a884900ce3d5c01d90e48013234400490b30866112484f8f56a29b3e04100858904a200ac239862d0d4e4532942c437213d439621f909e915718b4353864e85b30b644558ef299b30d043188cd8808b011487247778eea1e9a306c3ab0eed0b5e465860d046e0b5a16cc72d05b13fb641083331fd94a0e3ad8dd8a50308e46b850b98c5e066c85c864ea4ff1cdc3b3527d8ee21d3293dc39b24f30ef41a751a5805a469293bd0050e62089c11184610016041a491c6f312451dde3bb874ca4df1cf49375275865a0bba939c0bb0a3a49c607c88aea4df0cb43b642ed865a1cf4176526d84ea0aea82ac74901764152935c6ed0f7219ba934c23f085711cc02a40d981b210ac346526790223fb20afc7dd02be14fa467c4e7068248e44679208a4cb0e2c201525182864942931c19b1fdd49868c7809e8f831f04392525789da495a92fc4f30a754976021801ea4b718e4233525980c2007a107c2dd041e074292bc55d0a7d49460189250a4ab00c4130805aa4a7139c1a092390016489a861c08121854946130805ea49f0cbc202524d879a117a904c631241142ce2b2848a91730d0431890b282d302147c7887711720274080816906f5492e1408848a493093402a51aba3561212923c0e513212036009880ca48b006c563842ea48711e4911505b88f2416c9114bb7976e1fdc5f549278d06227c49345c38aee170a920c0511f2a02728a8d15100a148fe033923d8026016a22fc79b06fd117622e800d08be48e41a0887d24773fec11452398682047c083523786520baa91ac13700ad48ce17381d0a4631e843169092a45f0cac05c80f4a13b0a0484e522d8dce1232174c1d503a6068c174872488c718bc11e834108c622c443d8ffb020e002c90a522b84ce0172914c4e70226040a913c731200a0414111922582a247d2911c03d084d4886224848ca43b1574245521b876e0a1a1f3c065032a00fc02083e6a013180480452198892105a0b6c16d00a9484e2238a7ca4031d0425651d98f7219ca8cfc3e904160af27afc4ed0abe3d7a8cec34310e928fe1a08a3e803b00cc20e4017803a005c061512b8086) (ReplayFast.packedGroup 6 0x10f4013919d1b7e35546e080950242093c16993e10d4a1bcc6e283810aaa0f3c3cc88c1117623644aa91292562203c25f80a4a7c30b4c127841f0cea4f7c13889a4a7bf0bcc3a393d6a7bb10249edc4e711514f6635a89f8a7af0bb417982eb0652188c38583010b950d0e7fd93c4867f167420a42fb867e0d0c17d52b984ba167495c53d5810a0d0441f889927554f4e11a93c4a7a3139c1a088e5113e4eaa9e7c0951b7a11e445c53cd9b7e46740738dbaa75b45a49d653cb80da37029e4c19b0c5a42244488ffb0ca606e49e3c35f27554f161a093aaa787244c32753c1808246e2944c03d08f24a229dfc79927094d76237935ca53316bc353843f040216248d2d1892485467621f803d040245468a8909e810f021c886458b88de4692043c2d3033600b4437886711223fec41d81b903664bfc94c80870106161c2c581f903fe09e48ce53bd8f42142a9ddc5790c7944fe858913ea22f1d0c17949218c5a11e4341891f1242225c46a911723b94ee642285fca76f0b4c1a08a36a76b139c23792e2a767046c924c02b24912fae44a8bea858b18c40cd82c4970b0b4c1a08b84924f15e431e87090b55240e318886310b63fec46889028be718c449391a88bcb17942f98f549207240c84f5327886e4c9a9d8c58916b94eb6016812127594ebe5938a83035e2d529d6c2d301394eae0cd9298a4630974918405784b6015a9d4c2391ea94e9e7278e5526e6397a9d2c27f0ef94e8e11e9360a7430a9c3114a41868229029cfc5af273b1d6c3578c02a73708d404a5399846a307a9cbc63122412d765ae8a850bbe2d7a6a1cd411a860c629cac23719494e4e63f8c8106314e4631b87e28f83217434047af8f5e1f029c7c70b0c794e3619880f2a717158c7fb538982660b9c1cb4bdb8bb22f6c5eb85df15b54e1e0808105001611841145385879e0dfa830c32920c14e0e105820506314e061b18508a0bf096482f41ef8efa07bc18c537f89aa134c5ac4fe18dd219cc336916d057a0adc31a8fed1fc2188a9bec25d0ce61efc87a523389da04d4919537b8aba3fda8ecc25d23b121a62ae8868a6f308dc7295377846e396a9bac7a90e494ae637492b88f1f1e3c1a1837ea6e74c3c86392c0824b049404a5371858e0b2c0e8536f87e2248a9b6c1f705794d8e01f83b926c54dae1eb82b6a6d30fa415a536784023d529b1d1f726c5445601a9305003600fc88a536587d20aea9b1c1d726830b1c9a045bd808216f29b0c341242a002c08043818f320f3c1c0530f8f324c3a9afc25525414d763cb930ea6b71e6432653598ea61a829abc4870df14d5616382c9072d4d4e354862d26a14d1697f93451ea94d463cc812921254c3e354930ea69f04a402a534d84aa45529a5c34121b54d2631686ab0ca14d1e31686ab0c9d43de09790f699430d0408d927719414d160fb926ca2931e5c8a451b38aba46ca9a1c34124ed2f4e3cb909294af068c00f47a38bd6295a17dc7a311c20bea3a6c1f10b91155e3a68bd30aad4d061938318a46b00c491a533f808610bc99ec84903e23dd299dc0e50232027a904c34124111a6634886990c454ce61fc864ca66f054449b533580ca006405e8327031d4cce17080c0a663431c242532f8a8e139c8d5523584c248d2996c7570ea61502995c2770c62066c890532984ea4a9a993c5af0bf14c963d0811f0a0d205640a9042a647139c231510d82220384169910ca643048404f531f81ce0384718531d895e151429e531b8c5a11e44204885912e221298cc2490f4242ea929c11f24a54c5e3c2834ca62b01ec73653138346160a66ec4ed19b94c467fd89e0a61f18b4328530d8abe147a985c13f0a494c262738324a5cb4b94242530787720e2c1fe4fd59faa0402982c2c70596075a981c2cd058e030c6234297828609aa02bc13d00ad0a3614b828d15254c060a08520a5ff18bc11c89e0a5fb139c08f8462a5f71aec3558f40a5f3139c97152f78d761afc7a143bd877a0a1a878c15121e14bd61e283b710654bce1248bb8a5e31e643284fe384663f8a835c10d20d54ba627392e8a5df18bc7aa88930ca54bb613b8684a17718b435690baa5d70b9c1cc52e98226140a973c28502c601aa972c32511cd076e10381da8b7b16f40fa50bd9226245c39882f9217a48a2971c11108c53dd649b8f7510914b8613a8848a5bf1ecc2104125824a04a46f652dd84fe01a41dc82b8975700545d552db858e0b2c0ec52d984160b840e952d78a6a10c2226cfe1089a171296ac125025e3a4a969d00100a9060601f8180a5a301b463652cf89ce047428352cd8ea61d5c0ae8542a597119433752c980822492963c27f00d10566021893702b22492962c7550eae4b0e021843082b70964374859f041a47dc0e982c702b54b0623b86b50aa6121295fc23704763b620adc15b257b09f413f916f25770fd410882bc82b7019c03482b7007e056c1eb52b98f8619ca95bc47708ea3a3295ac755086146a60cd91a8a56711dc3588484a56311e421252af846e3962956c1d3241a0aa403352a184164a827ccc47708ea3e62955c86100a94aa63ad84e2a54f057403452a58b5e416a951d1130a854a8616e81d2a2df42348b7529f8eae035c18c51f78eaa47da94ec13310a6063a94ac2b705720cbc10c52739076213a83cc7c3027641e2918c3e90579))))) (q (q (q (ReplayFast.packedGroup 6 0x21c0928409007a009480a822b029e0384012803d0242102464c8c951dd2203c1a088d310ee429427484eb02d1067e0928083081237b4729803d004a4054115825b012a053e0cd93d4810f020c0438e05029e10f4718414f8106021c62881251bfe405412d809504be38dc11590290216313c20f867506824eac44c889b11aa432495884af0302053c9df8e3a829f13b423386f30abe4f7c29d8c65078e072c3bf83d70c7a03c498f8591137626340d789ca810f0494041814f010e38120cece050105021e45f8095081200f4012843d202a15d41158ee51f4e34246828086829f020c7028125010622fc81490150aea08ac04a81210812107c33a803d004a03840cf819d08aa13b4233814f05a60b4428e84a701e20bcc4de89c5081e19244e042d1a5360074309859101e24f7c31e89c30ef6191c4e2414f8c5a009401e809508f20d0404290a510fa21e48448ffb22522354113809f24464ac433c849b095e00740a7858526b63bba0cfc19f1dd506762768467033a02540708025007a10240cfc19b010a4eb20cec0e1004a00f404a812108f2102464c8c9525c60d0427484eb02d2234c95884af029e3bbc98783cf0f32432a0a7c08509da157c843853b02a2072c080887901e23b948948d79139104968e38083896204940a78dbf087e35546b480e10b5e020c20f867501e211444ee85c30b0d053e258812501061f4c0a74169868202147c7887702d220f499081010e6a0b440ce819f02aa054c43a47d3841a35546b485a3021a00e420e849b01e235546b480e10fa609542768467103302540a28341262e25aa3e9cd55004a00f4070840903aa074c0cc82cf014a4594433458d887a36ea0a7c4b1024a36f4041905f1b82168c6b48d550246083407080f11b76127c2c68255012a053c3d0897124e225fa2c6cd551b76127c2378123004a038420481d3059e02942c688668f6f114420b4793883e3d62092c1250962020c0368773883e3a5440788d320ea3d6474b862d08e61a9c2c38585235d161e228900a824b01b42588125087a3a42092c4b1010631b4637905f1d2e08fc2d180391bda008c10687731f7e03c474880e5024a3a6c9a9809504aa4d7c4068616824b11cc11f802308f2161c092805510b6234491185870de608342d686230eca1e4c13a86790cfe0aec40c8a0e8f2711cc11f812505de01540eb886303323fec8ee477388e608fc2048e932156216c2c6c4e7263512ce11e8d64896301ec0388083083e19d46a68039087212c46b785af01e235ac22880e50832170c4ee44b1887200e460b8c11182a304c0d484790812107c2e6820d0b46417c6b8863108d603c46b581810966107425084ed08ce444c3c988e911ce41d445488d11f024ac42d884b10b1a08ac11e880d1aca4d7c492458d88d61aac9a386510ee61cbc426890b0b191e4e0c08d4d01ca35c423586ab182e304c33a92c1090a35d42a286f3119e14ec4f887d9098a024431e8a0b14ae1d949e044b388d61aac23c840909651e2e08a80548b0f09549b741b1809606ca041c0830362394c0368d7c836301c403d8d608107020c0d842fb8ef61c9213cc46b21f6431c9ae4083804e03c403d808300e235346b580e5233a35bc11c8d710dd2167411a8d65257247646b68d750ae2151c9ec408381e2009c0388d4d1ad603948ce8d6f04f235c4374859d010609748ec89af0d6a35d2041c0271a9a03948ce8d6f1ae21ba420f86751aca4f7c1698083029e35b4096896881070394013919d1ade35c437482d313861ad46ba859d138226940cd8c11182a00f420484f70f6e2714335872f0c6a161c469888d112e20f40d993ab010607e40ff82fa8b0f270c35a8d75182e304c7c08679136e157c1528763118109e60138d4d01ca46746b7843908f2102420f86ab08d6439413c84b39ada151c242930911cd09e601e84390d5611ac01380e51822305423c8409233635d496088e911da239c475907510ba234483b9349268e3e0495880510f261e2c2c385b3096612c40ff8705116a1f4c13c8b3ca3371eec66e810b2689439623586ab1a9a19d46b282d326e635d437993df1385203e01e90e4836306c46b48ded004e3a440729379101e3a4c095849f2156217c894919a901f06c40138ded1d2203948ce8e9501e235a420f8675101e3a5c95c86e9012a04949ef9224901f37b46b4803d081211cc08a808514dd0e06276930c8363009c078931f233a203c0368d551b7636fc6de81230a960e049eb825d0dd2167433991d90ae225d44d689f5072606c44df53d79aaa37046de8479007a10242c543819aaa36f40918027233a36fc20f8675012a053c1c082d30dd24f7c4b4480f804e4c7c8ce80f1083e19d4407806d1aaa36fc2ce86e925724f5c04a8121244b0b4c0a28968901f4c7c078806d1b8235546dd8381021a36ec21e803d0812203c11c93e108aa0214013819b002220fc43d889920d6489497f53e18d4a4d160428955804e066c85c883d002221443e78051035e0272407c43d007a1024407895512f6021411c8027135e0e541c58a0d0336192441d883f111622649a2480f887a00f4204880f12ab02140cd8027007a11e4204883d107e234c44c92230cf24bfa460c4210abe147c41a84a10fb21c92407c97b010a08e401389af071e270c0cd90b9107606bc42780508703) (ReplayFast.packedGroup 6 0x36fc6dd844701e2010c298853901220ecc217881908521be46e2855513f110a623380430f760fc428f8833106a2124208926f054e007c2c08398876736fc56384290afa007c7ee8039132208046be41ff8afa1712027c04f037301b46aa404f80da015c6d68043089644ac0dc8c271852038449b884901ae09fc1eb853101e2276c0278996837306e46de854b1b7506e62a2844b085e16e42df8c27185212dc25a8dbb0aaa3714379891101fb1d8c392877b1181020e0368dac80af07fc041802f23aa015c80c80fd08f210248e3901504560ecc74b8e7d1d52396c23481b8876707fc80a822b2052042c04191c7005e015c80c80fd08f2102420f82890c5a0ecc355846b0966132c328864f0f4213ae2c283a9114113a62a38484896711ac35584390c5a40541159029021600f480c8479081239e472b8e9d004e0d0423193ab09ca22647fd900508ce41dc46a88ed12264c5c95884850c9e131c2c2895500a10ece7498095068711bc991424d92161cd20ffc1ff068601c407e8083081231b46378e95101e234c126809507663a5c4268e9308e24f6a1d9c41f253211cc9448e5309ce0b44749424d81fa3a5440788d3111a008c041841f07663a5c90985850b4e394c100824d1ea90ece74a92990ee6394a1a1c1ff01fa020c20f8d691ade0ecc6b8846b25323584168834325110ece6b7880f11ae21146b486b1083e3d649098d610b0a080499341ff876601c407e8c6f18da0ecc0118083081219d40ff890b0e6a3a5c749847309ce4c6c42d928e83ff18c46378c6d004600dc23c8409012a08ec0ff8e970b3a10744a784a509563a4c96a915b08e2015442d91b5108107fe04a802308f211cc0ff8e9325aa49a445c885a83ff11cc04a823b129e16142d1903f03fe394a1d9c0fd1ad210e460b8c13010611e420486750c6212cc6b886ab08d60ecc39a8d6d0686478447484850a8e35aa259cc17182600dc20486e90b3a10744a78d6b093612942558d6d0a8e456c234902c8767359420486ab08d612cc1d98d6d0f424d24265d30912250ece2598d650c62253c2c285a30c9e05a46b0434389ce35b216ac7a109ce47fa0ffd2492792218a0fcc59b099503f61a18083005e475402b91c700f6406423c8409012a03f421e8fa3276a3e9a07ec095202a08ac814810b203200f423c840901fa0ecc01384e91a2e346c7d38faf0336039c1a093ab1132226c83b88d5107e21ec8648051084e022c04490db03f207fc2d8816b02aa0dec1bf88b505aa1e4438244e9804e115401e8479081211bc6868d111f460d040cd80e72756226444d907711aa20fc43d90c900a2109c0458089020a07e40ff85b102d605541bd878f116a0b5438243b39dd611bc77340fd812a4054115901908f2102449280fd1f5e06e631893d081fb025407e847908124be207ec62d004e025480a822b203200f423c84091a1a34447d192e309d213ac1a0819b01ce13949d5889911364014233907705f2235441f8913262e0144213808901fa07e40ff85b112aa16143278653233206e433b879d06d60ecc43a4955a052007481080bb139606bc4dd49259dd64be4773434380f60d0a3e0d1f722b5163611a89e089631f0446b434380da12c4041858d1852309c6be802706864f34485c0370b3a1ba420e84a526f921360a0908f0c8f46044a74343810612c42c68d7d184e30a401b841f012a4e6c323894f242610746de86e90936129425581271b76456c2a5866b0f12213422a8505068623fa426cdbd279e23dc2854647804e16142ce8dbf101e3fa49b3458d883e01b412c8c29184e169c8ba84a5095647bc90944b180da020c25886470cea30a46138dc11afa4a646df87351b7a1634237863108f21024881803d004e08e423793dd08f2214494c8dbf033618c4204891326ba371437983f11b76039c02881f7057609d43e9c4e722411cd60a084a9129e16442d0842119ae119a323c06d0c8d1926468880e8c8f107c6e082d11b7a11bc2ba8dbf0c37139c9444575841a168c9a644b180da12c41388dc11afa4a646df8095047a11e420485750336009c0418037012a00f4204908f0952253c30d86130b0a0d049d5889905f220fc0dc8081059e060415e80c30b0f0cc407b44b1810612c4036809508f210246e08575a76a36f2258c41f05a3423c4a785a308a1072e3cd8506833b00bc02b4125a6e208346194121806a4b640ea880d175606849d291ba810f08342cf8fe08107021c0908083024a45cc6fa4125810604940908087033a4054013803d081208ac12f825b029e39f20ced1731cb5021e0438121024a020c204803d033a072c01392991be608e480a825b029e39ea0e5c083010e0494090819d08d6107c72c880f11a6405483a822b268e067e2c28451114106760ce819f2052405412d81490872405412d8de92052042c11c846b0d5611e420480f11bde4dcc23183411bf213949d586f30abe22647fd88d511da4ac424284af098e14ec0e589ce833f40540ce902904b608ac21c803d08d61aac204810b033e39dc04280e512a9067e013803d0812053a0ced029202a096c0a48de5202a096c727822b087211ac35580f11caa4e9c07286f30682273c0e59037077e42d20b4c913200a4f12090c07b010f020c092819f010e048471a8dff253245cc71b4121833a020c45f8095033e)) (q (ReplayFast.packedGroup 6 0x9c01e80e71fcf01447f39366a17b1bd485ac44f0919413e38f870b095940b68038e81226d407e227912ea013126c8734fe98d1e4022271c4e30eb60022774c44909151a0e35385af0c5a11e43414ec58eb62d1a123c691078a1f8a121c247048539664aa82869bd31c8c8894d79981240bc68dcc091a35345e6bc902f1812345a6bcc7ef0fea1fa45e04d1b9002302a604c8070fe6302268bc7ef0fce2ef2604c7fd181134463f387f11761343634a81f103fd342606288f69a0b161400e4cd7803a4494334852491eb0074335849b11e9326614090d8992b15e42d54c7fa3e6119a62ac55d2601310e2549232984304f480f4c158c5a11bc35692f289bb1cec3b642db89e613d423287db0daa1374336869b0f620b6a608c585226d2f9694d8b81a276462a58fc5631d8927b64f6848c953324dc245853122552a4e36b848e949311c49674a3d868249dc45b837a945f07b42bf85c6941f08b499549f18c22401a4e5c06d00de39821aeca2f06ba272c51b83551471272e1b3835b14790a6601a82e703b1033606680cf00c90a3e14c8a83051e2a4a14cc29105322c7a4e1c6350b0525a6189921e81a7034c05788f292c71afc004495580ce0f0c032489f8a56119a43fc5a70072075224bc49701aa02423b5c73b0ed52136426829f052a2a42426ca9905262b3a04dc87f113e026a3b9c0470c7e03f438e870f05920b1c1f7896904aa04ec3e283988b0300e410684e0829b010c217404781fa011c038807d029a30dc8118c54829b05346079173188d053607e82c7059a27cc01b9023185e012423489a5029a255461193990336102423a84e7254e24d413a93971875053609989c2808f01c44f8804701fa11ec02487630ee62704815901500760534115819b005a01f46558cbf0682272a0a6cbe51915012603e8c1a808f45cc023895500723062023c0fd22e6009417e830905920b1c0d4814d109a307c16983410b0200f4024804718462e04550844b043116064268c1f05a60b24163834112c64e640a7854d926a30ea0a6cc2f08d203f416482c709ce04640a683ef04ba0e642c089350f1230fc61d854d08ee18c428388f7108242c4204815113f324dc611414d985e046404982c9058e307c0a693b693e303f461b807d004a1d8c8159029202a331c01d80431a5a04dc12b8cff19d232942048085033620fc43c923893b7066c1a0802d1397021422e91c920a9270e16482c707de09741cb484d84ba21324e0c137245526de1188cc2934b0b2c166925c92d30b2416383ef04aa0e5a45ac2c9058e096c45a4955a2e6171460c493386120bf428d892504b2086a2c0c2c9058e09742c0492585960b1c2d381d691db1c3c39185a3095a0072460c59d0896106245ac3ef072d213616482c70f8604ec1cf4831846208dc6454819846230da3dac59d0cd51ebe01c82630a350da61b48aa08ee700cc132851a81fb01f407e87af0ee601ec8b98c7e8f670be40d947af80f601c4609477381fa1dcc8e3807b18b11e3e0428777a32e48523b9c0fd0472066c235807b004e1d8c80a90290076010c12d810b18d2318c204847508c60d04273921518ee226480c883f010a310a3b1c03321291cd607b80bc8b8b096428d45818f720e6228dc2cb058e169c0ec44e185960b1c8e5433f88960cfa265c4e708ea118a17dc2810c6647ea0e2c31d06a6413c0e2424d94920d7c51e4205988e00bc98141218e661dda07ec07b18b903163989238817f02fc19580c4810711142218dc8802f01ec00b404f8de612dc25a85b90b7e03f200bc0570106013c316867500da309c17d824d1b7e1a9c265822b002e08e46be4017808608148f49245158e10c410291e905ce4b1425b84b50242434c27a840f002e1dec23380f70f0a0fa4214420580864b14102820b0b89132e9628c27083636f42378dbb1b7e111c07384cb1afa009c2c482010c9e4cdc85e44cba58a309c20d8dbd09ce044c01b804305ce160412a8dbb096e132c95092ad01ee26ba265c4b5095e152c2378c27258a1614869864f122e246446e8fff09c2141c8a487590f1237141f887d9106612ce2988936883712a44a7814109da023c23385250af21eba126c2fb00da013c6dd8037184e010c9628675089615d4126912b085e35f46de85b90b7e152c259823909ce044c316841b1afa010c0d384cb0102007a20dc46f122623dc32785030b0a126c20d44cb8e62401491490f113c112ce25a84b7184e4b1435286a91b8a0fc425987b509950bee036804f1b7619d404a87631b7e1a9c39a8095184e4b14254894f207e146c276808f08ce15e417d47658b3218f228dcdbf1b7618fc6e286f9200e15543cc875b180a2fb428d8a5e8ec701b40278dbb0896423c39acdbd08de152c09387a109ce141c47f88f71ff60df6398846f047a0df445c4705824e4ef22e2d1b900c916062188ac70b0112ce1f887b50965160612a82e723d2496c0ec42fb89da157c28f87b305f5132e298852f11c620c413f8932896720e441a87650fba0c6207ec9110abe03f2214c25525d5001600293088767112c61041b98e3647f2027c07b0372015c041802501c2013c0368dbd024636ec24f893702a20214884847e809f0434036804f0cea18fc0708dbf0d4e13b42338937184e010c96283b3086207fc1808616876712d425b84ed08ce) (q (ReplayFast.packedGroup 6 0x3cac2738c21001240a4085802f00b608ac79a90231ce2039c135819b06824a347a18201244e213c477805107ba00f42248f1e9e8f01d479e821f1c3231542738c21001240a4085802f00b608ac8118e711e6a152c80e8f4708de466226fc09b12010f7610f8e191e6a31548118e7101ce01d479e854b2536228424d84a50956137c25783dd22563c7a8cdc4a5095643d2667d1eb18c1278e62a89e3043e386480c9023205240546108f3d1ce2042c115800909ce153c6678f4723331e8428388f719a31cc49294ccf98aa087c70c90231ce2406479e854f184200244f18ccf19a24074765819b0682139c80a822b2052042c91388f70a06126c00e9181a3d6197c2334f498cb2119a62acd9b18aa39c47a49151a0d20de62b2815d03020de4034510b806e105c20c84a50956447c8f290d29e9301c47954c5580da366a03ac21f1c32310c73880750cbb13b44a784a918aa46cc233873f0ef619743e349e3843e38646678cd113c512ce259912a93d300dc7ae841887b700dc46040759e5601d410f83da93c711ac2348f471e7a423c4a7813f2301191e09a8646843f3d2479e89e313d2087c88549e99e5627a48cc4f499e6a3d2479580711b36452e0198059021627d24f4c9e91e693d2610f90b313c5087e4f1821f1e5601c46cd902b20523cf40858f3513eb021427380252335087e219802513c611242278f351e3e3d0c0728409007a27a46cd821f1e7a15ac9028085022a27d446988d908b63e3c41e8859013e02740cc805109360b3c0fb82011d9600e40e89175045610ac7a349f5901e3d24276815d2295087e78f8f35093e00f42048025010a4cec43387cf0e6220ec4309055043e42aa4f4c02513c640ac8148f3d026e127c004808526760316062886693c7278c6cd806d1ce1278e79a8e712342278c9108f1f1ef63cf424f803d08120094071902901260214784814910ce495441d819b1d95279e4f389930be227a24f1c09301e239c479a80e3234200cc4fa8417083a121c8a891b51e7a152c24f89e2a36b40543329029199e33440a1826b1f7e16642108467226a18ec46649f59ce23cd407191a1199e33444fa84a1094e48748cf915093eb024c7388f3501c6468480a80f913ea454445087450cca12b438f91af89263bf28a8cf490892113c78f8f430df646748a849f59e6a39c479e854b0936009404980f101c6468480a86db0dae3d0c7408f47088e11bc8d788a10892121c78f89fb13ea00f42f5858900a23b2c428925511f21c1400451af881e1d1448a89df095a264424985df08ce1a1c4ee51a19e5601ec738519fa23e462a8ccc0711b35454680e8eca86f3123c1bc911306e901d603a8d9aa27f038c7844f6384ce3d8a833d029202a0f7e09b826a87bb10f401e80e7199e334401383dd09ca13d48f588fd1e8e044c7a1846f0a06080447d907700a10f766678cd108ce18ac8ad911f0af23d1c7a4872508de11e43bf854302a2139c089913e87b7406470c43798e3613cc123853e86eb14f42a084f5048d0c863a7832103be0f721b9c2c706520c6217ac3df05ea0f6a1b1c363036a1e5c7b243638f321e6c7e1436186c20d6c1ba837314850d861b08a3706f22e1a1b0c36306c228ea82bc37506c62dfa824c72d20ce3bca823d0571de530263f987f516250d9e824904686ab0d541b78367170d2efe688902f18122efa89ec301062603da897c5950c4943f637590cca0234ee446b4f7d83f6080c0754d17847644ba688c7d11a2d24ce3f98d108b8b00e42e245bd807224ca090c35f0241081e10385bc9eef11ac9a34f7188d64d227b4c6c325f53d4e36192f69e2305f49834ed784aa467a226c1f108992f7e07e92d082b34b140ac47618ec22f7a454c409115139f61169262916b04dc45a44e180721382492c0391249146e01c851a811f13cc0474e238dda476206ac0d5236d31b607e8c6c9a33011c68c4da7804a4902174d30505d133ae23c90fc99d311948eb48db8c62236c40748df8efe119a271c84510ad06d60da8f112022138c8d090b30129138e2718da7006606d47888f69234202542198449089e3d4c7bb803d0406237c7b88ce91cfa0164811810b1c46009424f913c99d306d403c8f1089c7369c7b480e701ca138c73e48dfa34202546d388df094e007439f91b291bf468404a84491ea613b423388df036a3c442278f77040600f42198ceb19d23b5c25484a11c46447c01291511ef93b5e8d080950aba369c0da8f11233240426d3c1b51e2201bc6d348df9ed2039471180e7188639f2271d0231c4506d67b491af236a3d4c73e91a1012a039c01e843d23763ddc0368da7202a471c1158ed70402009c8ce819b00a23df442888550dc6223446f848f036a15142c2801d1c5a126c271519d804e46728ddd1a1217a02528dad1a1012a2a662248a98a35f46bc8348f52a35f468404a8f69087a159495389352166123c13a8f7d089e1a947bb863125492f2621d8bc8a34301ec03e80711cfa3c446d3902b238e40a47b88ed72046042c27380271c4602147b4919b893e3db48de933a9edb11a42a38f6ca33313b490351658846482c8b7513b88124c6a897c23f04623c42892c033118144268d08416a1f7426c01f82810dba4b749b54c4ba136108c62550f18e3e16aa873c5af04ee416a872c033251943661e98008a197) (ReplayFast.packedGroup 6 0x66c013803d01ce485444c907700a208042278fcc82a70774044808b0f421e64017901900b6054c91090cd1f35054e37b82a710923e6a045c02f23aa406402c810b01120774811805b04560d341a083b5033615cc20482c31a5634c46968d2f0302009c01e817b02a2054c0aa8069128e09d4153827f04fa3f3c111848d219a0c6423c889908663f4418d88d5107e109c3ca878d011615e20bdc22b068205ec13a82a724ee123c86688830a8a3f444c28fc282f706046968d31033601a40b1817b1f9e4eac44c889b11aa221c4078fcb0dea0f5c2478fc30576151407391d282f71b8c716848f1fa2151429683cf1f86119c073862b02f6221411442c383360d04115879b09ce1e7c3c882c3020a21f47fd93ab044608a42bb82750c56123c62a806885870d04115815102a605540348065128e09d4153827f04fa00fc111848d1132226c21988d510f648e4161808b219a351c6a48d451fb60c64921831b0af316c42d988748ae708ac2bc857302a216d43cd8069126e0a9c8668fa08b6b24dc7cb457989ce3e5c91082a7109115ce1da819b0682041443e8ffb2756088c11482750c5615cc7e784670dc61a7c295848e8ae71e6c2b985778dee1b8c7ed4573a19a48847d043b5a38e3bdc3cd83a51e090d361a68ea90f3617921a6c3a521a10776044802f203206748ea9023036a07741a68e7883bb067480c81dd076a42f47b743b5833a00bc2b9808883bb0774017819d0112406454c91d5036a0ed42bb8363016515de02d822b0ae63d3c083c43b020d15ce8ea834d03690ed68e3834d1da5077601791d5033a06d40449019238e16141da85891da62284224879703ba002437190cc876b00bc8ea819d036a02242c290191142113c7b7834d8f2e02ce1d28008811300bc02c810b203206748ea91c7204639c485e80890b0a02cc0da8175069a03ac7b788a1003a112423784e71ece10cc24d8f510a12039c013803d11f6271483b81af00a10d3681191c7033a42f404480b3005e47540da81750b0a39c480c85891da6324464788a1003a029c2248ed1204212940ee854b01ce447c4fe84670a5a251a0bace7b0b12393a059c175068202ca0eec1b50b123b4c76c8ecd036f11bc30d4175833a033e1a68787262e119a059c0890b0a42f4738802f00b2042c02d822b2032475481180b3003a029c24d902113a2033c5d182af00962afa067c0cf1d5e3a9c322864109ce026c4808508819f178c2f38ba520262afa059c0890b0a42f4738802f00b6471c00e802f00b2408405d89d1170e05d45ca82b1055a2e8c55f85e71c31029e255801c811342f4738802f00b2016c0ce91d5238e0a24811847b0112033c0db83b5069a029c15882a5055a2e8c5b78abf03ba16ac383870f0096274484c8331227a0c642bd80b283bb07742b985790aee2e8433c85db0b6a243449486cf0fca40b45d288050fde2e6c44f8ba6814f00bc0ce91c723aa42f47388089019e06dc1da834d014e2e521dac7092071029e85e802f238e06747388089019e06dc02c902302d605d40bc83b5068e27445cd9021014e105c2439031227a0aec2bd9258876b06747388089019e408c5368167213240da0dbcb9d206e0d1c1da8a72819f022485e8e71005e016c80c819d23aa471c1a080cf12323d947b78ed30336281490c84171e9e10cc20480e70402009c01e81b7114d28162558a04923306740178059021602248ea81b508de139c5c788ff211224625c7c46f0a0e45242a28ecb0011246601791d5033a06d402d822b1e85033e01791d5033a06d404490bd00b2042c02d822b2032471c81180db2042029c00e9219206244f42bd801f019e03dc1988b8f0d4a1bdc371864d0012244c48c88d11ffe2ffc237855117692ffe7b78f4f101e3dca5c7c2bb091e09d41408545171e2ffc7698f4f233a3dca5ffc46f0c5e194c48c8fff176b139c2834b8f81d63d447bc8f6f03361024316847908de1f4a2bdc57b034d2c1e5c7835317612816502840f0b5615e424682b102ce31542454a05940a05d45da82b1055a2ffc58385f118020ccc3b641078402432a044d0bd203200bc0ce90230112041c1a08e78820f408c017819d203242f408380889e8718bc3294107a3aa3cf4237805b0456471c1a08e4f0c5e194c48b82f918ea39ea044c0590216016c11591d5238e02247578e5b1d52041c4458c75804e4d9a2f2ceb7074b1bdc86641078e62401486d93ab02a2251c75a408980b2042c02d822b238e0a2404481070c5e194c190c9130e624014114800b22c5041e72b862f0336194c87682288113114c22a845708de31d472b8e791d4e066c04d8229123a236444c889b0c9a0be443d90c90d4a1ae4082810706fe4884000800701120e9474385e527520c842134f3d868206d2539cbb502d629ca4c2c3cf01ce05ea059c0cf0165059e0b3816b02ea26124e2c02f00b2408405d89c49e6b07cc0334f2b8bb62c125fccf2b17f22c0c2e88b0a97f317ac2ef8bf89e5717c42eb85e316013c7e810929a9d971bdc2474e71a032067401791d51ce21cfc3a0801c9ce31dec3e6457f83da15fc0d34e19835e03aa62ac52d08cd23be09e8f62896718c435990e687bb4ea44498fe2843f47ac8d1407593c63cac03a8433043e3cd421e84b31e3d087e89880759e8e3b2c01380751e7a087c70c8c5513c6)))) (q (q (ReplayFast.packedGroup 6 0xa6c69e8ce71a721e6481289d6880f0a2417e83070612086c549870f0e4216ac92a83ff0e3a1f1c18584072726321c6318799079a2b4a203c28905fa0c2410d8a93204629b42034a938cca4052203c28905fa1c3c3b48721060e1c8c18585ab1a8a1d8c81592550086349c25683ff036a444c1e6840694db1c3c391863f0e0600cc81584ad24320de2534c03126090dee5348a6505fa1c3c3b4872106120b241638a6d06f61b8c36c909b238e345468c8043043216ac64b85c70b124ec4100825b05622aa455c809506a62b2a1bdca6505fa1c3c3b48cc300ea32d41bd8caf087e0de462e82fd061632ec812875b0aaa039c4ef848713f529b65368049183601b462e8a7386f20dee224837a94db29a43718281184e01a40ae8bde94d32994023863f08f61c0c49a80fc94cb1b7436986db009229945318cb494cb01e41ef8c6c94c70f7c07e48ed804e07ec1ee43dfa04640ac814901511da0f7a024c049183601de0388cb48093298c03b804894c701bc6134a61826e40a221ac4350909281620486512206244a07fc83d01fe485210fc5a5043d241e4838a051b25297611b8ec08caf195c64a4a518072105a526c7e914cd292e089811d0232358c73688ef1bcd29265248d81045a364a524c231046e3b0a50dc7d5143635640868d6c9443366c3cb8d968e2b1c542564a1b822604646a6436784660d9a483c053140a01b473447298e52156e483855a9423014c036894c940b01e40378d6c93fb01c46c949eda50235824e8c23106cd272e4c29052938b0c549644985822604746b749639b2a08046bb45579aae04646e341e78efa019a0f2c1e503ce019a1d8c7710762155a4a6c94d00de01c4732494d9ac601f46b4490d80de373a322c4d10fe224322fad06f0c1917ae54785eb16c517b632285f50bda46422faca590bea287a494c1b5045e365a48cc5cd0b8e17a2486c75d1177253430646458c8a292a453c8a7023e06d2453c1b502223aa2443c1a30e49221608f8094910708ec65048758bc21fe43f38a62906f056422847b3834207523cfc8490f2a01ec9e580171b851e566b980571acd1e4681f80948f1b06d44b180948bc3298453287ef14d117662f08bdb0bb217742fa8b0a8d9f1b3c3c68a210bae288a3c6c5f11dc11b3e5128a5f0bb629722f0cbdb0bb2300c2f08b12831b063407b468b8fce2bfa322ca1b0bd629322f4cbd10ba719142e985ed0bd22c32322c6450bba17845824645960217d45fd4641950617ac5ac45e58fd62c6a13ecbf91fbe2ff47958bfa816f01040324063808209f403140a9816e02a2065c1e7019516ce23592e48b37009424f933a869b00c402c415382a639842cd8c431e1a139c8118d8b08e201c404a856520d241941bc848b1e0e00ec83e8433069a3c3a2cdce090b36025478581531cc216cc786902b14a116ce038914b1b15166e0a98e610aca123c24586a50866113c2248f0f1e0e4a9c1bc82751c5a1bac78981b50c5a4a92161d30912263dda0a9c1531e1a0b0c2c7c07b012915de23791da86f70dec99f415382ca13dc03d80950b36362c2c78cad195640a4785854b01ce052427385770b66158c29685330012100c23385e502a63c4c7f88ff91e1e40b40da826b0eb61ae48858487205d054e27b85e5001208ac32081b502a611bc9ae8f072276244a320c0091e16439432d8f0f205a3444357875b180d179633087ca8b673c2c245844f08923c3c78384090b663c4c23c919d11b63aec237901d036916ce27b8e2d1526002481681b50f961d6c3cb8bf28aef05942cd8d8b205213dc03d809502923c2c073806500d201042d984670aee227c1e2848f0d220a1a2bbc181126e13cc88984f51e1632b4783843d00ca01040348cab0a82158c00484030bca3c4c14390990aee113c78785c9205a1d6c2d78a088aef13d4279929b114227a42bb45e580123c2c7f88f0f205a1d6c2f28f1f13bd1796243869b17aa007481091571a2228422d9c07b012a01a449b81650b36362c81484f702923c2c2c78181195a32ac23285b30b6a444c386871f09224a6c00e844f23023c3c0da863d0f9a38b48a390cf0012100c81686b9239d16d62328543210e1a5c1e285630fc516ce232871b0efe4a8a2d8c63b08cd166e0b289ca8b1f017402d8579805e05222bbc40f11fa15ce245848d0ac61bea213c56320f90f0e2a4879714910ed6276813f129e12a466b85212616157c3bd883686f7010c4f68848869b438c2b78f13091e33ac37581b485870d341618f06869b157477442c382ca15742768cad1956119c4e58f7b243a362c352844f1e16406480a8f0f1c1208ac32d81b5058623444078f130dbe44d431d826b1f7e1f1a161c02501ce244c427886705863c2475d849b164646cc2c291be858710fc01e802704020144073902b1cc10a46319828100d214cc34f41e3898a3682065c1e3003d02ae05580ca8453066c1a08a3d06f60a443d988ba82f71b940bd4223a2e606d20eec7dd078614fa0bdc17b22b61ec42cd867282f719b4337859b0b1e4dd20a9c9371092010c0a9817b086214c429a868b091d05ee347869502ab315424741538112112499f408b90ee225c9b0408983ba022404587a10f32408c01791d52032016c115834d238e054c0aa86f70dc61bd477d8fd325323f320aac48d0866433477d8fc50682) (ReplayFast.packedGroup 6 0x48e802837c824332d407e815313b20fcc65f8121021604dc0998c1b188e139c85588611ffe3db465d4121999632d4023846b08ee0b24163839b0f12332c3168309060e04f2079c0970d4a0c2418382c9058e29b43f280f3199632d423b80fd008e11ac316812102a627641f98cbf02460e6c3c4813d850e28144248cae8247054c023862d01fa05942358c0d057e042c09b81331836311c27390ab211600a44a8885b21264c243978775081a102c4af88bd11920bd2090c09701e632d4023863f0dfa1734536871d0e1e0d44090812302ae32fc3e687a10279055e65a80470c7e03f409c826e81e701f4079413d953e135c0c38ad282470b241638a7914ee0d4c1af8a7b09ae061a090c2c9058e055c81e8829030e04841af83651429048616482c715420ddc50b40f394da1f9404b86a505920b1c68f8a971a321bf431685cd02420f2409e80f302ca048c0ab80950736204c40f816f063a05cc5608abd208e0e9a0b9c31d07460f6446588c7127a41bc779860d163505be16482c715422ab45588323074e41c4306415785920b1c0ab835706d1055e16482c7142a0d4c50b41239a321c74387810b02ae025454f87cd026a04e40914157821604dc099812281e703cc6834123984e313c014909281e7048463683cb012a0f441e48097152e1bf42e68a6d0fca0b2416380f307361eec411881f1a1e152c5538afb143a048c824413d82420f2453682c9058e1e2454e80950736055c683816f01e703cc0a1817281e731b438782fd0e460c2c6878173027a313c07984ad01c6127c4c9416f8e1e1c8c4ec90830266343c627849f0ace2b8a0abc12107920b241638789153a02541cd8097152e1bf468c8a6d069605bc0ab813d026605ce613807318d9055e1e482c9058e1e2454e8095073634643f28c4f02e605944ec81370ab2343c6138905121211bc27c88811096254446282f70746055a0b7ca6d02fa2a7404a83c905920b1c3c4839b06f6313c2a2883302162bcc29c808502de276409b8d0f184e13f401490ab15d2217c26d886a82df0bf41858c6d01e605dc0b7898286970f2416482c70f122a7404a839b012e347c536861d102e1824683817d06960dee099814118da152c687434b9a0e0f2416482c70f122a7404a839b0c5a313c1a589d9026e343c613846f09f213f4855896115ca2bac42d867d10810d2e17e830b18da03cc0bb8991099e264a0bec3c905920b1c3c48a9d012a0e6c3878723210605ce0bc8c6c8243025c54b86fd0b9a29b438782fd0e460c2c16482c702fa02541d887890242187441488271a0e2b0c1cd8ac9099e1364562837b131d04862e683b1012a1f94387872305920b1c0b98aa315662b443ba831f1de6412449c893b0126238409084f70bea2b5440d8ac9069612b456241738fca0b1c1f9881d105a31b41d58a77154e0e2c0b98a1487570b241d58a8b15f60e2c0b98a2487571ccc18f8ef3209224e449d906f11c20eac53c8ac1156e0e2c3b88a1709fe1e9a1d5c1210246156c1c583ab151d156e51483ab875649f21d8c0950fca0b1c26b83b107e620946368aaf151a2c641c5831f144e043482443b189ae02543f282c714f62a8c5698ad10f760e5418f8d0f14320464824417d812e2a5c37e8d1914da05f41d884d79052207c56943b194da2a5c68c80970dfa05f41a885cd0e3a1c3c16482c7030e40f45518ab315a62b4441187cd10261cb4564851d15aa191456241878fca0b24163881d104a2c7455f8aaf163222ec779417d86a217343f2830705fa0b2416387a10f3a2d6440e8829105a0ff40b281870c26156c1af837715822adc55e8ab5142e135c0be83b114d5156e5538aad154a135c2ad875c830f059416482c716de2aa45508aa7155a0d943948a1509b6061c4c54b6f82ca0d7c1bb8ab9156e2af450b8729030e136c4c64b5985920b1c551835f15652a5e04b8d1f14da1b9454b8d14953f0b2416390ff153b0b24163835906d62a8254bc0970dca1c5c3878309060e0bf413b828714ea2a5c3328a950ba21db454d4a6d812e1c74184830705fa1f8c37f863f008e347c65a8d23050e09dc5398a75192e098c1ff8a6d012929ce04b86a506120c1c13b8e7d050e29d454f90050cce229454e87ed054129b61e68a9094cb0f341e98c62899700e49824407808e32d21bdd08320e5025e352837b0dc21b7c36a80491a32025c65a80fd08d61d8c814902b0086042c09b8cbf195e32ac22e84ca812f3464024807d00f231b43b190292056010c08581371a1e025c04a846f08ba4c8a1bdc37b0512101c024828900f201bc5398c12880f0bf41848a6506f60a2410d840714d23df4536807916b2011c144830705fa0b1c1ff8b6f0dae348c6368c97012a408c1e68c4f05a62a8a5b7c2fd060e0ffc38e870f05920b1c3e38b8f03692d6617e8309060e0c2c5ac8a6127252d6636b89c118d929b6532837b05fa0c24144821b080e29a47be863f14d20a24532871d0e1e0c1c17e82c9058e01e45368b590f8e0ffc5b78b8f84d62d025b7c63f191e16241358a8496b3299417e870f0ed22d645308c8696b329a45ac858914c231625accb050eb629846384a6d80f20a2469e8c7b14da29846734a6d8c7e1c7438783510f321f1c1358a8c880f0a2417e830715261c3c39085ab24aa0ffc38e87c7061601e4203804b0406)) (q (ReplayFast.packedGroup 6 0x1bdc3f1817716c62cb454785eb1c3105de002830905fa0b1c95682190e1e1bdc3b480970e2e01cc316863f0d4a1f9c3f88177030e17a42438640830f0b1c0758c33004e4ebc84985650aba272a0bbc70f0e3a2d845aa855d0f89055e17e870f0ed22a545b98b7b16fa2de43f985df1a7904f680e8c96826300e426582af25b501ce04b80731a3e04c409ac071187504c604b80731a3e011c23580fd000a1a9445a8ced238e329c3178edb03360d0469d92150de640146a5891325e101ce04b80050dee352c37a82fd0e1e1da4183871d06160c243778d431a761c5c352872105960b1c0399357026217a42d591c7007230ec0e8841700460954676863d0c5e1e6423390930a1a04bc6994131812e001437786f70dea01cc9ab871d06120bf416482c705660abc10c8a51166e0e645a08cec80e7025c00286f70dea0bf43878769060e0c2c18486ef1a861c5c35282cb0e460b1c03981f7055e08648e3862f187611cc011803903b242542c2803b0c9e245c83b848b02e610cc207805122261d846944073812e001437b8d4b060e0c2c18482fd0dde350c37a8d3b0d4a0b2c16380730402329c8e38c3b004600e40e8825519da18bc090c7990236424a039c097000a1bdc6a586f505fa1c3c3b483070e3a1f8c69d86ef00e60ac45418a8f0fe22a2a039cd4b060e1c743f1830b06120bf46a1870f206a05f43c487c70f8a22fc61d8473004601cc12a8ca70b124bba039ca8310122a2a002c121012e01cc680800502ae1b9c69d86eb1a960bf43878769060e1c743f1871702620c2410d8203087e04d42438d290eb62a2c58d8afb0cce1fac45641358bd2199453e412184e62122039c307012e0c2409a82fd060e00140ab86eb02ee1014373871d012e1f8c38b81310612086c0908f7d00e610cc0c3805b1efe0a1c15f866714ca04f2039c131000a055c37382fd0612086c0908f7d060e1bac0bb84050e1e1da404b871705920b1c17a80730cca198c5438a8b14fa0e645a085dd19cd01ce3908309123231ec0398c3285eb00140ab86e705fa1c3c37587690e420c24549891905ea34f20bbc00502ee055a17ac3070e3a025c00281570dd61f8c373813114e603aa090c12126090afe69e84b31a0509ce1848307012e0a1a0bed035115a1fb43fe880317e905de375837882af04c40ab817700de30da0bbc0970612055c0988f7502ee01bc1398005012e04c461d8c23185e11e420484e72176236c3cb817c84e711cc2378c2e830f01bc03c8c1282fb30cc3788c3e82ef025c38e87210c7a462a0b7c58907b9055e04b87210e3a18f4233815709da0c1c04b8309050e01a4033801300b2042c27281511eea04c40ae8177190631dc0b78c6882ef01e4098416f88de102423c8cd482af0014183809706120a1c033801300b201a417e805b1e221c74390863d08ce042c27281511eea04c4352870f0616350467f82770c6211e444488d3123e203c3428d390de235140ae84ed0a5a4e4c3e2848b12660f4c30e8b74827b0b241638a9115662b345518ad515a619fc1af8cec8263001404b816f027a306c35283090262055c373901d19863dd4645820102f9055e04b800502de04f460d81571916331c665872106121d8c81480430216172c0bb8cc30de2113c03a929b0916126c2a28519197e11bc3cb935d07f2142a0abccc719960c24183803124aa0a1c7ba8059195601a4657810b02a2022c469880f19e2330a098c58502ae331c450844f0261055e387830905fa1b9c375901d0e2e330c10d80750ed2055c645416f8c62332a09ec005027a01b462e844f216504f609e8097000a1a9418482fd0e2e330c10d816f191608040b9817d999632bc079843f234905de94c8caf02e711240a6416f9996249466384730c9e244c01c88d1134a203c657413d800a025c3878309060e0bf42c2813d198e1b9c3758717198601d43b4821b02ae322c09a930482af16142f48201089203cc65d875b161904f6002813108e61614011844f082a106424d8037188e32ec0728085022a498402a413580260a1c03341318b0a0c2417e8cc30b12322c10d84ca824319949b840f3999616bc65740c78062098496d4005800a0c2417e821b000a031c30a88a10091031e18482fd0c3e086a002c097000a011c31f86fd0092011c31f8a62800b0014079820303f634542708c96800b025c3528ccb196a03f4023846b0c7e18b437f86fd0242031c6238157122604f409a8131197e306c00290f682af194432787a10b0a253c65f413d996a03f416382cd13e60d44023863f0e3a1c3c3e68b2b09c240a413940c78d4a025c65a80470c7e1bfc37e812106a2332c38e870f058e024c063813d197e1f343d0812d147613845e7413d8126011c316846b01fa11dc163856d010a045c09e802502ae3dc448b912909c22f3c4ae90090145055e0128117010a024c023862d08d60b1c3c485270a46126c27281571226219c32780a30b0a29a45e74157822e1cc419290a506be257209ec11706a2011c31f8c1b0052424c3c4826f1655031e04986a5012e32d4023863f0dfe1bf409083510b9a332c316846b01fa1c3c17e82cb05920b1c085813d197e15b409c81571836021484580290b0a424c02a80c70f121e7442f8c8b179e2d0489493af1642028c40e8829165a1914594413d8216011c3d08f711226) (q (ReplayFast.packedGroup 6 0x1cc3778097035209449ca4097824201cc17e86f7060e1bbc002822b06120c2c0778c37047606d404b806d272503be03986f70dde1c7438780ef0f8a03bc09080050456055c09a82b300e6061c002822b05920b1c1cb851500e61bbc371871d0e423bf2077c121000a08ac16482c701de04d41598399047e049209ac2cb058e00e40e840ef8242055c0024073800a1c743878309060e0bf41858073026a18fc37486d90dda011c38b8d1f0fc61da46918d15192e08dc11a8c27012a22d4477821918da313c077820101c2266c4d1899f0cfe1fcc4c482ab131d04d6002910500e63464002813502af08fc60c4135800a08e468c4131992e09446134121a20a001204bc3ef04f101ce2c085c51a32048403980970dc21dcc00291c700e2049611e8c1e82433464002822b0072471c11f8124812f1be40398097238e04d204bcd1900e603f41fd847708d618b4002822b0d4a0b241638131238e1614038823d183e27641cc8397185e1e24085864b122642c42738151251227e2039cd19000a471c11f8c26800b001409081571a3217140ab8121008e001468c86ed1a461ba417e870f0ed20c1c38e80970fc6345438b81af012a097403983090432325c1008a87151e2a2c33f87f314ea0aac53d4157800a025c37a871705b205cc0ab42d9800a1bd417e870f0dee1da4183871d012e1f8c0d781210dde06d46a28d390e2e01cc390843f0b5e0b6415882af04aa16ac65285e90402121c81a8b110fe62c3216ccb4516ce2d9424387f116ad06be002812100e61a94184830705fa0c2c0d782d902ae471c17a86f50dde34e461b843f0b5e01b49c986312652416a17ac2d9000a04842e28d1885b30d44002812100e6025c390830905fa06bc2e5815705b21bd437781871a72086465282010b5e2a7c5438b0f05622d6216cc0050242011c039830905fa346464b80570dd2345410c82010b5e0b6454341af86a20484002871d0e1e0b24163884905560a9c5a0835d030e34643768659220e1f220c3c71d0e1e1bbc37b87c682af0484023800519ea1bbc67f4121800a01cc0ab8187035e0c7419182f5000a0484379863f0e1e1c7419283510f8e01cc0ab8187035e0c7416482c710920aac1538bc6864b0c8c0d780fd02ae001409086f30c7e0c946498c8f10920fbc1538278864b0c8c03981af08ee061c21986a5064a334c424814d04ea16b42f9432586460014039812102ae061c0d7831d01fa1bcc31f83ef04f20a9c42482f48647061c21c81ae863b11dc07e843904e506be00281210dea01cc0d78057057e33d417bc033134906be00281210dea055c64b86f31a4601cc31f86a5035e0bdc04a41af804e18b416382cd035e0c8c61341af804e1d8c811902b0076313c687845d029d061e0ab800500e6048437a83070e3a025c37987e3035e061c67a8c97007a102402b8027063a309c45a9023012a053c627431d800a048437a86a500e61bcc183871d012e1f8c0ab81af030e325c0138cf500ae348c31682c7059a0c7404a8323a6a243dc62789f31a1d0c7600281210dea01cc37983070e3a025c3f18157035e061c67a80570c7e0bde1f7827905b30a9c95342798e3a1c3c16482c707320e5c09d87c4830f03f423b818704e60bd20d7c00502420c1c38e80970de61f8c2e682c9058e112c424814d05520aac15386090c0229f45988b2516722d2c5a38b43035e0d4c3f982d884e700cc3b188b5204640ac4d2803b19a6313467d8c9308ba162a0c3c0fd0812061c654803d00e2009c61f88b5204600240a78c56830f102407e8309060e0bf41858279030e327c013803d00e230bc45a90231236053c629418781fa05de2b0815d216d055e0028581024318fc0bb827302ae04846198005054e01b49538c7a82af001404b87210e3a1c3c39191c7011240a42d5863d003a119c28984ac82430c1c38e8097000a09cc37b87e302ee0a9c42482af05621c5c039862d0d4a061c6118d030046055c12a812119a5055e31f87210e1e16ac64985890402055c580867f1611061e0028177054e09cc033803b05fa1c3c37b8769055e0ac404b871700e618b431f86a50e4211e42d781870b5617a42e98487213e235c42e86810b5e4a646548c9d0eb62eda0c3c0730b5e11e40028177054e09cc37b88490c5a18fc04b86a50e421c74098863d0b0a119c2728187101e10fc46988d720ea2174422864d0d021f9c2fb4273800a05dc153884900e60bdc68a8cf5253209cc64b8473238e309a17bc00502ee0a9c95380fc85eb01c461142bf802e31b20bbd01502ee0afc0388c32857f05dc07e9069000a405403980711846203c94c88d3183241d409885851eed05de002901502ee025c38b870f05fa3454613847304e633d44d28849029a00e41548413192e1db49d84273800a01cc31686a5101e4a644698c9720ea429c0984177a02a025c38b80730c5a18fc00286a50e421c7438781770b0a16ac01c817326e207dc159863d08ce1394139812519fa11cc204931b278509ce1398c23101e16bc21f918884e718b416482c708e6008c3279289123a4314934810b06ba4d5466941879a7a340c61f840908f211cc46d417785fa1c3c00286f70ed2025c38b8309058e4ab410c818702ee34f49d88ca8830f2d7c5458b2916ca175470c4177800a0c2417e82c7255a0864183871d012e) (ReplayFast.packedGroup 6 0x4ca48d440c7989e160464b82fd06160b2416392b9012a341c07a82d3068203944dd409780e6025c49a80c7050201dc4248124818f01dc0638281000a1c842e68309083e171c18582fd01ee1c8c889870f0eda01a4077848f08a2130a077c0052521025e0398077000a025c0779221091e049438782fd0b9a1db406385cd0e2e00140368c830b5e158c9ce8c86824b01b463440ef81fa173438b807700a60014387830905fa347c02b82bf19ea34644d2814d0b7a104c10c80ee812f025c039807720d2049431f8047229a33d468f8d0f101e11c427388a911a504960399069012e01dc0028b771a3211cc0388d0f09ce33d49448d1e812f025c03940c780da31c204bc077000a3dec04b906917bd025e0028f7b0e460c2c8898a4f17bd01de0028077012e309c7bd8077012e30bc6138005091e031c615870f05fa113c3b68c330e42112418485c7061615942b18c1301ee30fc07381130eb6282c504897d0bb61ae40a5899f186e097428d8218818f01dc04b8005091a309a04bc70f0e4600cc04b91730112471c02c80c7024214642564121800a123a063c7210e1e107420b844f0b55025e38e870f05920b1c04b9173116a40ac8e390231a32025468787cd192e313c3d082d306822e1a04bc2f719ea00cc636901500ae471c8ea80590456096c68f8c971a32042c04a89470336009c0a88341242a226444d912910f6443486d8c4f2032343a03bc077012e03f401980590216405411591c7205622d402389a504e633ec23e8cd2812f01dc07e9069184501de03b801320ca03f203bc077018e306404b8c2f01fa11d4204804708d6139c11c862f03364ca4890409780ee031c60c9095007603f416382cd13e6303c042802708ea1024023846b012e43ba063d095007603f480a90a9204622d402c810b018e048415192a6818f031c0028309060e0bf418582c9058e327c48d8b8518a5048602380fd0d561afc0638d37193234ca063c0c709ce11d4204804708d6162c2318c48818f11d4204804708d64c8c6474077a12a00ec07e91c70b0230cc21b804708d601dc04bc0470c7e03f4390871d09ca24d477e407799d61532039c097191601cc65a80fd008e11ac0638caf081211d401c8077183642a48118cbf246a311c273811908c632aa03bc07300ed031e04b8c8b018e00c44d240c7809201ce0638c1b000a123c2b28072818f025c645803905fa0c24678821b260a330c002870f061612342078cbb0eda409410280e513ce127c7bd8cbe812f025c66180c7196a03f4023863f02420f7c60d4121818e01da079cd111af22f12063c0c7000a1232063c097089e330a04bc30903520bf41098097000a1c8438787230616173410080c70b5619a431f865f008e32d4090844917aa103c65d876d22262bcc2b180750eb62c34079889f0d3504862e6870f0e4216ac31f804706120bf4109800505920b1c09085d90e2e19d465d8447154a2ad456d8adf15ba1ccc3ba835f0ff21b343d288e1125504863878ad6818f173418481a905fa084c002870f018e16240238cb502421db451941218b9a0014390870f06120bf4224876d0b8e09f2063c0c7198e0804002830903520bf41098b030b9a025c1158c75111640140908269024a19ac315863303fe27846658679160104960028b030e1e0bf43dc838d0ed201d45658807160904861648ab9012e099c1a08caa818f0804002830903520bf41098b03004e025c31f86bb0d7232d403a826d2752437c4488c5d10ae1d8c450803b086601440738cba812f06a4390870f06120bf404b8cc3042a031c66385ab0b12080411c8a8481df1db413e40c78352405460d88310c7e011c65a82fd0612025c10a8cc3000a1c8410080c7150e48842e340c7800a2a2438782fd0bae1db45454097818e025c0298048818f405460d4097800a42d2039c06d18b900160398121024a331c0778cc3000a08ac04b8c8b047e08f460d81530062031c30a9370812f04840398125012e331a092c07301de0484661863f0dce101a090c005045a049431f8047024203bc07586e7192d04960028233024a04840778073000a08ac38e870f060e0bf416482c71a3234e46528c370de209040da805d028604dc3e2840507310496090807310620012090c005024218fc80e8047024a1b9c1188c26824b03bc0398005136e30ca090c06f0242001411582cb058e04d430a812503b104d6002822b05960b1c0e88125806208cc61b412180e60014115830905fa0492077c12100e603bc002822b0a3620c2090c0ef00e60014090823f198d04860778053000a092c40c40ef8b9a03bc090813500e60014115830905fa08cc0928c8a826b01cc002822b06120bf46528125843604d2090c0ef000a04840ab822f027a049460f415780e6306c80e8c8a827b03bc09081250f5e3062092c5cd05fa1c3c3758769060e1b5c0398309050e086c80e8ca719523df413b8a9b0eb63272090c63f008e04f461340ef80e60014077863f008e0494090822d196904960398005045a08d4655412181de04944e08120824b01cc002822d1835048607783070dae01cc002822b06120a1c03381210026016c609412181de1b5c0398309060e0014115828700ce004c02d8079183503be0398005012e08b4663409784720012039c00500e61bbc090809701de08e461b40ef800a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ccc74786f306fa03f415d83f707ca469c23d80570e663a3c37982bb07ee0df407e8616902344143fec67508f601c43ca4685a02a11ec02b863105024adc13a822b054e0a94038879504ae097c12d8e511d1639cc8d4846b0d56401444b8913123e40a47bb930f1ee20afc34285851d1e1e2474387d1003a146441a41f383aa074c0d187490e49029631a846681431d145384001814a000405041ed83da07cc00f478b80521e2a3f9c10f20f51f5e23988aa8f8b3a840708e408f7f37bc0888e1e89ff167c27f47ad99de02521c3c387106519e603c8e8883c3078433c827a87fb0c1418883fc8f4f4afc11a8d868f4b01ec734479d8d56366229fc3030626086a06bd11301ae14fa3bace5900cd048e08f81228ee7119473a46458d96191227fc63709fd1dc6117920887bf11a41ef42bf88de0afa3b4c25d24d5025e2048096896710fc259418d866206321b7c36f20ad1cb63fa872c8ec304644fa472380521c8a3aec1851e15182639b86088e870eec40a473d847242e20a7c235029d03b607693348e6711ac9b9472f80824452396c6a51a351ca635893268e0b11bc382401782ca005a391c25326a51c8623791488e3b009c88647178c3a3a0237fc62103ad0e261c490028a0f11c496985068dcf01e46ba46cd90ee225c9d146c586824e1a340c74905e508a61a0819b04520a6c14981b324ee222a33ec4d309aa2bea2d8c06f00e9073627a85b0837f06fc0e6801e8cc70c0c83646599aaa04646de46458d7e1ad47a2424d849a0d4c1b58a428c831bac86f461f80f235ba309c6c513c5146e28d903b0d351836038807b20ca35ba304c82102ad1816408892f05fe410a2fac3950bb917ae237929b1142126c2c293390a11177e23c905c8bbb14748ab45d9812a151c73c45d3a082134c26d8b508b8b39a473385471cc916f61198d628b6708fc71b45ab847e3a5a2c7c6050b850ede1dc83b700d1160694d904f228115b628e88ae8ab711dc2d9455987060d1a0e1c1c3246d155e39d81568a9b237c90144078aae04542034523a34e01aa28dc69b03e21a7a281c03d01ca014227fc6e50f5219aa1b3c36713a221cc6c244fd86be28aa27dc1f91ff113e637a8f7a89e3057446744ef84c619ca270c77b0f89063e0ae818e85331eb43df91750b4e1294443829881eb244c80280f489b32fb45f787fd1759135e8038e810839133e2e4904d1e6912c62d784b1101d132e3e187bb0df5130e8f987b488fb13bc27888fd082a129c23284210b72160c00d842e88b72fd45fb87fd176511062e09312886f00e4206cfbf0b46164c20e840b884244ca203c11d1c790fce1cc8b4102a50f7e220854725650f668f58ff886c70c9c19781d6861b18bc11c864e8533098c14c42ef8e860bba111c30d05fe086a110c347145902ce05980952052088c0858185016602541108ed3204627d46fe422380f6393a059c1850446088476980891bfa127c23790290216139c161912911f6140c2a480b2858702142cd4221844240ac72742218442163a13cc013054e019a110d0191bfa021486b8009004a4dec90e902b0aba13b47bd81b50866393c35286f50dc618bc07080eb1db211247668409007a16bc407905b11a6119c41e9317030a03c41108555139106160c282c30129021e9168086830b06147b590bd15323d3401e8f67087e09e40da83d91da2471c6d0847319d61394353802306c6234c83a845b24d24114036810b0f1213ec73b92871ec90f6685e8a991e9a3d9c0c28f6b253206d413cd1731b4201b48a68e76830b1b8c0c2827905023fc43eb909b091e36840da80691ece10cc009803b0112471c02d805902fe387c768822b1cee0094100858901c23f9a1b1cf67101e2a647a6418584f21b8c7f88f6706c63b446708cdf0502123c034818500da39da0c2d09b007e0a04905818527060aea1b1c1b508e6008c10082510b1201b42478e770ade15ac004836325dd0ec624d8cf285870ec41ec8f6500e2368423d8ce119be01f480a902302a608ac8b98257036a3b4476d8f672516338c450929b1ed616143a282c3095a1024248912b1e990f660388da1006601ec8548e7687a30acc94d43b180f639da1d5c94d142201ec6c74213842627b21d3c74922b10e8e11891051ae10df69628c6a86f713cc233437986f2299c3fb8a5286f31fcc4048a5486d31284897434b8ef62cda192c75b16250c8e23490c109090c762d782770be50bde2d7827712410bd63a082d9892612b2165c913200a39f215fc62f047a2ee2159c5190a2623c2148c6e305210a5e2538daa8523123c140842300d214b494884670afa171a13cc6ef05223fda139c44f0831092e24d8219806e1074047821e842b080472d4213847e4dda103ca570e49021e12c8086840b0a0410386dd041a426c03482bb0026006c9b141af80ce00fc15b92dd2705061e0c3829d0536291a0c3ca23053e28620b9ca130096259a0abc3330ed104f6199882b0ed504d639e927482631e847b8412589363412077d015052e40a2063c1432455025e318847911c901de063809700e601dc002848d091e113c2b2806d18f5031e0398077012e01c468a8581192e01dc0118053058e0b345ef80ef1a1e27cc62780c7022a3464239813100aa218c7fd80f5a6524bfa077c11d08e208dc02a88631ff603bc49a8d1e81df) (ReplayFast.packedGroup 6 0xb40a746c38d861e7207fc19b047218bc44b80ff11851e3619382ea8263093c098477785022072328c7a1215d183e00e80a72101176602b8fce8aa71dec274453984be206a294c2d300010f2e1e590d889d33b547fa846689331f0c335427184e205a48dc429984c60a64338440b81fa431c15f43f784ea220a1f2c6d31ff207e41348c6087a33d5c90a43b98c5a14a216ac341010a3f520bac7a102e9040622e92fc81fb11a427440c7805a0b4c114408b81fa11ec03880c70c7e022c4a68c170f2a108c140909b00d2004c01f81011ac23b6c6b790fb0dba09c40b4831907720f1c15d86a10c0e183c20c416984224d92080c47b0116253403887952136004c14080690846305c06383e508ea102407e810102d235b422881ad9f7e106420b8599081505a660b846b01fa46e410592fd1aca09549b441018b460812045c0c700fa0f9401e840901fa06b40b482d52136251c00c81510202009c80a90290456096c08583f720320f4476d819b01160d0446987771f0202142d68df3188a0acc00e82810dba16442d0909d0d42108488f853909310fde0d6901504b604041f280c702d20b54235847508123b6c1fb92fd0c7e11ec63c8ea70ca21b7474e85711d5a1f2c86886bf0aa62fba1fbc0c702020f940d6816905aa405412d8edb0c7e01f421c847b1cf6319c1d486510dba06142b8878d0bb22f32080c1ad07ca031c0b482d5128e054484d8013003211ac23a8439081203f41fb9019117e471c02d80591bca02cc62d822b021602141a08463011618bc08084e511a621f42338425211218ec25782b3003a12642c288fd0c9e1aec07543f7835a031c23583e508ea10248e390151cae096c97e80b285ab00f420491c71cba009c11c819b202a40a412d810b1cfe0b5475590190f1e37da16ac46b08ea102499141ad818e18fc03e83e5007a11d42049015035a3934077882c835b06b403e80c708f640a408590150456317c1f2843901fa49540a982d51cd61aec1fb82b308a24a6a1fbc62f08f620ac3d242d5818e01f40d6862f24aa054c814803318be11ac1f28475081203f42d1841d09360acc3d283f705a906b603e80c72052042c80a822b08d60f9401e84750872102473786ab0c5a20647268027107240640a18de702a6399c169808501ca369c04e886f10ce422441d81ad0c9d20e6726863f202a20b63d2826b1842162c6f3482b8b8a14a240cc0c700fa39bc23d9015045611ac1f2803d103239ac94288d320ea067c4554819a02a49540a98e6f2052042c11580330872168c733841d0e6620ac24d80751cd2157c80c85131bce233c01280e5010a0d040a8809f230e0402063c07108f6031c4a68d710f2a117e14080690db20a0412bccdb0c6614dc23340c784ae01f41f2803d0812117c4169019018e426c8e3801323aa37d472d80251031031e80c8e6d104239ac6f380c71ff2009c100815309ca08d4169819b03660d0408b9227111520b622f825708f620b484d801323aa3abc75491c71cb64054814822b04b61de40da482d84ae01f423d8e6d104239ac3d28033202a40a47bf822b02a61de60a48cd12426222c2c28c7488bf20e412b807d07ca00f421c847b1cde208473582010b5e4a1435888d7108a067c2fc425780e20f9407e847b04ae25346b88c170f2a13ec17d828121f635b42d6806904ba3e040a88d6511a621dc3bc934a84af095c013807d07ca00f420480fd105a20f440d86dd0502426c4a3822b04be096c01f8c81103206d47548163114e3cf41eb8cd10576194445b83c908be3ada41ece6d0da63fe431984e5231a1e9423480330b3a446c1fb88f51efe08ac47b8cd102a520b612b83e5105a20e60b48831a2e63ad2416c02700fa00f42048e6d1cde00cc80a90291efe042c0a9882b1cd240640a78de6905739bc1158469105318c427383410136025a12bc07108f6095c4a68d611ae21e542d3820484af01f441081691052206c12b825f1cb520a672e901d1d692086736901d1c990f4607e847b18ce0ea41e8481d8eaa4d62328c28101fa108c4a386dd0ca1206e91e909a8f1f0d043c744fb8c661ba417d8ed50b6e13ea40cc947203222fc0a88df5036a3cf40cd8117010a4582156c2ad20bd205612b8281035d20462768952874708cc1d146858b4e19ca1fbc47b0b890f961f28e8910221a141fb8e5100e2359c84d80131db64754745481387b245b21f2c81307c913ee31984fb22e1204e408868507ee39440138c6b01fa204c74590fb128e426c115825b0076066c3178e732052042c1a38e850886205480c8deb01e20394042834112ae1dda40ace851ce6108c1408e8b0dba31ac07e8e870a8e14a435f8e8f0ca3312c15d8211237114a63d0846b0ca214a4998481390221a1463580fd04be43ea408c68502d23a323fec15108fd0fde1fb868580fa398a310c1a303b10fde8e383e580e2359a156c2590b4e484c1068fe082d311ec02b87fd02d2471c728416988f6015c0b48e890ffa3b6c8b98e8a82d311ec02b88110ffa40548e3825f04b639447458e73004e05a42c288a108660ab20b4c1691eed0ab623d8057202a097c74586ab08d6096c73991c71ca240a434284771142007474287331d1e1bcc1f281f7055a18841fb88e9090a15142a388390a3a3a1a1fbc19b20ea223444b8f71278e06ca1f2c47b00ae)) (q (ReplayFast.packedGroup 6 0x9ee2648257009214e413d807b0116408c832803b00fa3c6c0a989db1c15132612b8ff90c7e011c3198043258a24dc3478535099200cc1ec8779031d0b6e16d87348f031e04564468f8086212434789368e6b19b44a192ca8c273df473542578c26095c6be873500de3afa39ac61304ae01249258edc84af1cd430980491b5a1e5412b861300921cd46d687930f2b01bc78b47938c26012439a8dad0f2646347c24793809233d43c9809504ba204a3c9c237033611c47c38201004e04bc02a886311223d540d9858505a6484c714468f8d1e4b5a3c0cafd0fda2bfa3bcc8c50cd5184e30987358086426c364d0690b35184e03880490aa6167e03e8d8c8aa724d43d844539b7e36ec3ad8dc484f709ec75e822f1d9909ee11a822d02a507e63648612831f18cc76a846707b2167a024c6330092063c80e859b05121b6412c828100ee3b540d7418fa31a07e420f818f009209ec2cd845300f240541338095045640a420f8e531d2a1de47494453a02a099c04a822b20523afc79287791e450bee12e83e9057109ee0c78423083e0bec84d8013207634d20fcc049083e1ec2063c341018d037603e8d94809301240c78792818f08bc08f924d268622da060c117018d012649a84232416063c20f863308ce07e44e080dd0266085c90980490b2a40ec102916f10a60fac16f833b018221b474087810fbd08163ca807d040903760fc89c10c66119c27289350846482c0c784090cea01242a988b50f2a45bc18d80dd0e6a09ec6be88c7010a00f4012819b1076213c2818dba84f7154c319846703f2270433a818f126a1394905842300921e548b7831b00de037645a84091b1e3afc6598cb71e4a383401e8025022a08dc21f819b010a210c41d8847002229bc7fd884f11b221ec229845700a2488c8bd89e11c42037413d4795985201bc65c4553926a07e44e0818f118601f44e08409087200f403888ab004a35dc042819b1076213c2818d90840b01c460e41f9926a482c0c781f9204609a481b8553012a085c45a8795045e08123cac09504d2363c75f82370409154e49a88e1241607e481b8935204609a40c7821700fa01c44558d77046a08161a08a7883f324d420f818f0f2a154c04a90290216102401e820503f210fc45a920b206e085c47242a1879a0a822a9c795205624d431f807d0aa637ec40c87611d81154e49a807d02a600f40c7840911de08042a98e1291df01f421c920b206e24d40a9818f042e107c472c34108a22ad23cac93508121e5404a803d040a01bc39a84611af91e563ca88e180fa054a3cac8c30c66119c2728409007a01f403880250f2a35da16dc63305b6119a467c2371d89231e21f8dbe8b3f13cc20e92010cd5154e23080ea840b3afc2308e0c83f303ac0638e34831f063c80e859f03f208142cd41f9831e164c80e86d30c66056c76a804903f20bd646382f4831f063c12bc28100d21b4c12b418f831e166c2a988c980663dfa2a9c18f083e154c3d8c07b0115154e04a818f0b361b4c20486330f6201cc75f918d007a1184706859d0f6a029c2a947b18da6063c04a8633045e3fe4272807918da394c8c681fb004e066c1a087ad1d26489c44588b71eaa49342c28e9b0cd61ec42a9459b929a01e41d5418f8b36408c2cd86d30c66012490584231daa214c8b788c907d604cc0c7416d88e2139c08e816c919309a488d48c380fa23222cdc6d30b363fe4319918d1185166e36986331daa01240fc859b00fa23240388d9311971d846c848c980e2353a063c22d018d166e36986331daa01240fc84090b363afc6c78e0d1e4600f408a808508e229ba2cdc6d30c663b5402481f908121cd40378d7d1b7a00f40138085033620ec433859b1b751cd60378d5488c300b40cd8341046a1e54042846088b300dc0d142cd805600a46ff42c7859a0b1c18582fd0e6907e622c81f8918b231489b48c78f6a45d4462c77b10d913a60e684e89187167400e84930b3a1ed4900801c85eb119c3da82f522e909ee1d6827a834721b420e40ada30e11fa054cf7d02a502362a580e713a500d60d180350e5e295c0eb80a9015a02c404648bd9446287c2f18a249177007433587410ef61f2245acf7d1e4a080475f48ab9efa258a409c2fb0eaa204a3e1d04f0039103601c840c8d771aec79f47c19f7e0a2403b85a71eb2229c12c820d0dd21f048a744ef8b4e13ba291c1ef0a4502e605c81d683db07b42e54299a2ea12ac252915b0b4e0a62277c7c309dd1f7e31986d50d351a8e3ef86a29153139c99248a7894245d200ac0151e0118de31b91e4911b18d498948898c624bb2390c11309ce1c82443ca4f0d1a3d7a440c085022e028a43ec4ed126a4a9c0bb846704fe4e42439c4ed126a0604527817710ae119a435c56707cd215e889877f23f9212e23584691ba520f635586b51bc120e613f818107ad20b612e8efe90571e2447c85008fc31d24256440d835a1034228469f8fc21a7a414c4ed21462e0240ccf39203a3b0a230c84308c248ea35dc6bb0d623d123a3c74700391e7601691f08f2b045c042819b068220fc43c90a48e53203c8be87288f1f0d04913408da66602322a9c1cd0aa61f242db91de89f7047c414428b85162dc224cc6e123a107e631986d309f63fe476a81f887cb0f3c88841f987ca07e424c43cb879601d41e78152829f) (q (ReplayFast.packedGroup 6 0xfbc21c863102ba4a9c05b827504fe1634328c6b12549163661a8dc9253a1d846ad4445887211a46ec88e50a8e372a1efc47708d20f7c80a825b0ca10f7e33a80711b6a1ec40388db308f611446d7862907be35ec4748897088a367431893290b1911160388db3088a36bc1ef88eb20ee11ec22886291af6080401383ef184a057403292a7016e00ec13f8051253a03946a9467580e211a441688f90cea40548b9822b09f606d233ac8f908f6015c33a84f7107a1ba42ce815d00ca4a9c0c08637016e004c13f841d0d1a242423284f318c21ed41519157240247dc2b3891990a60f9a484c15d09e2150c2b387e2907b372c2a38c39036a10e423d8057081211dc234863102ba4a9c0c080b704fe0c641fa84e708ba13ec8d58d850456248c41e48f988f6015c53088f90dd2167412e8c6125ba4aec966868491f311ec02b8dcb18720fbc0ae92a7016e09fc94e87611ab920b603887b1105a11dc23486511b6a36740ad845d1af520b63d88a611b6a3094374825d257a20b2328d1c722e63b8c22e81b48b03160445045d39b5e3674205c443081504066bd901514c208ac08041cb8396174c32888f900e201ec482cd73238e23d472e844b1db63ac247cc07100f620c247ac14d008600cc8e3929b00b215fc46d8936906320c46b948f1806e44dc20b859d08a119460e587b08ba70a040e588490f61085610a8eae839701dc49a8071039641a43288a61238e408c478840908ea00f42e948f19c5e1d847c94651987a36dc23a815d254e018c13f8dcd0d0a0fd432888ef1b51194661e929d0ec2357a2e9c8f111de162c71241cba0d201c423d81cb238e377c156c2ad1eb1072e0388651007a102423488f522e630f40c0815d254e4194273806304fe373400983190a8e1d841fa8d5f10a64a740768ce51b52174c085856719a2378c47b81ca91eb3c0c6ef8a61204606d42308e4a8ca336dc8b98f9e8bd71e5c2f54083810637242058da489bf137c32848f191de3b62080c1011d9922c68ba85a7233515e697491bd1e111176273863127a608d47fd845d1161097e12f91d50af2017226fc34109bd23be11e810091cb203c7a592b28f0f1e1c23341fd83fa162401689e11eae4ea2470d1e310b649a246dc0d3003d1c0e3cc879b1e711c0638180470e01231e9418dca886b11d421a43eba0020f0a0b7c1fd02dd0f861f583e106311c2e3d0840909ce3b3c42088d311ee1c2a462c08506d922f68118e150ec23cc245dc443088a3cba454d1290585223607388759cce0384707402980524d3a425c6a721ed211e0728df48e2b1c1c38a432388660c8a421c82f020120865558abb06a62b3a056c0ad0585204e00e87f38e1a43c23f6c47308de36f23f0c5af16151f7e2338d0d08611f6e28c90288f5f026c46c47a7823a424a220d11f08811e8e019844b134a228494d912b0b2203e4050470b8e16473428440a381461e568de85088ec749bc81981d68da710ec17b46cb80721dec362c7cd115e3e7235ac28900ee09647df85a7114e43d223ec47d067f31fc19f459f80e2167a34fc07d00e23662345cb6b0fce2da2342c30922dd174e3b192bf1b51172e038807b1ae50bd611d86c483f32b3c6048b1683b7076c0fc82f51e4914d62e9868a86ab18d42e542f58d6e3eda177c30506d60bbc906428584b21a120fcc6af0d8e3ca20edc6cb03f21ad47a041bb9d0245d2060c2850d3d01260ed803f0375011e29a86d30182164c31983550c7e01240238ed5231a0bd235dcf690d7519462378650820311bc080479388de4bf2258c47909611de602987f28ec70d443d342f784660bda18ec22d06391c6623c87188e1711bc45442998f5e0a62050c7570141140e21e850286130c24385475989e646c2236c46d1095165e2cb888c8e6b1a24348872d8a6e01a2114c22f04510bde35682f6863b1acc18e455b8d56156a38cc40911b511f6225847c8a070094281470b8626271236cc75910e91b5638587190f910a36182831504350a2e146828b1591011e0238cf4802b005405887e08d93022c741469b802a2f8a2cfc59f1b5914d61aa84510a691a3e3ad8bc08d1726b49bf8b4e8a732fb429c8bee89fb1ffc27e4355818240741aa45f186ba054a29cc7e717e104a6094809486ab0d5436445358c52030227ec80510162f0226cc4d909fa2fcc4038bb089fb20043ff87f9175d09361268a3714760d6451c44c9915a1a2c57d445b96b62c9c1af8b3286df116c4998bf30fda2eba1b5c75725690d861b08b0717350d861b0836b06be2e421b0cb8306b22e221adc4910861037603880dc825304a46de812d1aa904a609781291c650d568b580c084f70d8451a84fd1459095e45e82570be21e8a12bca5f0bce29620c7c18f16820dbc5c5835b172903ce68880f3177e1cb43fc8bc2831f0f241aa8b408183132413d80950092063c76e82570a723c5c03c80c11d06408c714418fa31a063a193c39f073a0c9c82542db86822ae20c7c4c904ae3fe43198043258a1d8c0c783d90d1e22ea13dd18d04ae09ec4e0863f0a7214d213dc04904f60b6c12b853900fa3af216dc25720d218fc02382db0a6b09ec29a418fa58a095c7fc84f3039a18cc36a87db0d3600cc7ae85c10c1e063a29ac07d00f62082264c8c904ad09ee12b88c904f50b6e3198467039a1b6412f8ed505b5) (ReplayFast.packedGroup 6 0x241435583e10882393c76d8e7a8883117476d84411ca9117674f844181ca10d61a089ce87c337cc76d8de487af23d42259173238e41a41eb807b1d510f5e03d8e571db63a9a1dcd02b0f610dae100805e868f009c0128e02865b009c0128e06855b1a2c3f487ef16d9018e031924b0aa5084e39890052745040609d83ef0ac22ea206cc88f27a5018e007810100ee018c06c87b10302221c43e40d98f6201dc439806380e2018c23d8db11baa374406c8213055a3602109cdb11ba211ec8ce82010e5216149098d5901ca371a06cc80f11ae217423d80571ba64ca4341406380e2018c23d8db11baa015c0ad8d81033618c42048c310dd216747cc8637030241949538019002609d413f8419083a0f5c0f7834f01b224249188fe108ca13946d1822b0f6a44841a091570902120c2b38b9880c711b403180711ba5018e0388f9908f636c46ea8c31087200f402b862d0d5605740c09065254e018c6e3827504fe0c642ef83d70b5a03fc6c085a3201a203419693a081ff00f421c8409004e08e40cd80ff2242234c47484e5084a4c7421a4101801e0d1c109807706d601c4276846720d24b1408091f30c6a13b49628043109224dc6868431096a14c431287bd0a3d0dae03892c508fa41a40804213868e01dc109807109da119c834863f008611ec1b584311a1a1e7a1b5d06908f60dac01c84ed08ce18fc9628043096a1e7c30b85811a1a05341dc84a9081e125c9af8a57028a33a21dccb2f0ef6147a1b5d069008601ec3068edb1ac1084e834844b076601c42e5814d0b5a18fc23d8477002e1aac6b0821325c217ca1a3c07120d201ec6b64083896a020c3ac42ef8fb220d2102d279073106ae0d582590b4e1ad41778284826f19c41b5915a80bf021408b82d31b4d003e007805f068e11a410283b9081211d403d90290116042c09b8153264611ec02388bc877311043d8420588f6011c03b83b9081211d42cd820500e2482c21191651b2e0c0c0ae879302a60f8494e88cb11850ee623d859e868f017c00783b900f6022c2209029026e054c8119015045611a427d83468883408c70587611e310ee623d859f00e21a7c6c884e708721024038847b040a166c23480770a8e1d84472855b118636546cb803720ca167431b801b083a1064436849b0c6a160c2d6860b248619ac41588d2834f044c273823d09bd017e007805f0b7611ec023804309ee41a41ef81a7126e05842a780b18066016421192550162007c04880d31025069e1ef805f039a11ec02392c500ee023c0d38191832240520d3cb2f21a612ac220886c8163069c2bd87c281431cfc89b405f8772112c0a685bf0b7244ac02184f708f601dc834845d090a0f7c01990ad11424a6c3d186030c0202843bd84f508ce15fc3c2877f003e02bc058805f04d60e6c275921b11c513ae03b8163253e14c41f680750c8a14e2242d1250b350ee6234847b20d222ec22e84eb0d761bf41dc80f1068e111423b895b090a239c9849314877313ac1ef9069077230840a943b9823e1aec22e88bb202a08ac03d8e6f077239b22c0c9371092010c29685310fbd13ae1ef803320d213ac7bf854f89ee4382275c077205218dc962821910da00cc02180af003e06947ba445d89ee11ec2a785c4888b223443a80e51bcd0f7e834847b0b350d1e79987611c2d0c8e1119138839703cc03a4175812e08dc8e241098ed2388c2d2915a81070064218400f8396020c00790150066471c83488f522e608ac12d8849126e016422582a705460544085834708ee11a4084862d00f642c44898f7702ea3dc2084c47708d206d422e86b100f6085479e8aba801f072c041800f07bd03f63c28786801f020c834800f00e201ec2228d6a801f020c03b906900864b1423b8469109224dc4aa861704ea05441f482df00e201ec6b584430a8e18c427383231ae21aac2ad80fd001e003447488e710ee225c8588109044a042c19e822b072d0c8e12e8637043202941a7849b094a1394667839713d21a94085832288171f14073884687bf01c403d847707be1aac8348d65081635aa1efd0691aca35c46b584430a8e0f7c222c7611a990f7e23b846907b635bc95988b911cd04c61ae86610499040603d8d70814b18dc10c80a510d903d607c863c811f129404740838f62020c03b813107bd020e07a847b00ee0f7c355862d00e211dc00b808b0202111421c803d254e09d42ef85af0105111635584770ba5040623d807707be005c04580f50d5618b40388101007a10e41f7815d254e02dc13a827f0bbe16bc2c6410188f601dc1ef8017011601c42228dae81eb11ec03b83df01ea015c0808131a02a08ac53091c708ee4a9c13a813111de02ca098d1a921da04c2080c0f5007a10e403b83df00e211ec02b84090d5618b423b92a704ea09fc0ae80650bbe004c00d85ad020213ac2d1820d101a075c153862323ee0cb434244eb88d24cbc6bf410188d208e40cd87d281eb1ec403b807107be160480a825b0456471c23b810101ea04c6355862d08d211ec327813109d5160635584770ba611ec03b8daf002e022c222c3ef184a057495380b704fe4a743b08d5287bf13dc23d867507be015c22291c722e6408c2288580888b0f7c23d867500e211142288629105a10e423d805708ee11a431892a704ea19446d2845d88ba03aa416c47b00ae)))) (q (q (ReplayFast.packedGroup 6 0x3a22442c46f1fc9211e24d884687830f043eb4881a1a6402a43ec317060a03da43bc563001121ce12c88b090bb0dec10f485780c61ad2423c78908a91c2e8b985be89df298404a43ad88de1c2a0f0c3ad03c10bd601291ec835713bc0d5411b82360bd241ec70f10790c2618083088e9f3fcc02346d78dae011a0f0c74f03c11c4e237931883e74c140f940358e2600d20d6c0390359005624a80149083220c04a483d8e0e1c3438484ab165d07667409007164507560ea917703b1140624f85490f2e1402006c46f0f4204b428488f711f62104894800d013d20d62d790108a03139c16191bd0a0120c62d284ab226d10ee2d7843b17922f6426689dc8a17400422a4505893e11c404a883105a6217c894888088ab142c22a8504906304a492480948a5304a42948094805311cc014431d88f20c72416c555255120ae079818f0011206621e84471b6510b6013842c90271abc2fb47ed83f611da3edc7db2535003e00787ec8253003c0944811801e22d2166c00f0599114e00784528f5b003c3d645ab801e16aa2d9c00f0b65196600786588f23003c3c847df801e22123e9c00f263d1f16007903e8f87003c7dd47bd801e3eda3d8c00f1a391e960078d12812b003c04a479f801e309a3c9c00f1b851e1e0078dc08f0b003c6dd4769801e33d23b0c00f1d311d660078c4e8e8f003c68f473d801e341a399c00f1ad11ca60078dc48e07003c71a46fd801e3492379c00f1a411b460078d0a8d8b003c63746c3801e1b4235fc00f1f691aee0078eea8d6b003c7c446b1801e3ef2355c00f1d2d1a7e0078e368d17003c7934685801e3e9a341c00f1e5119d60078f208ce3003c7914651801e32e2323c00f1b7919160078fae8c1b003c687460b801e3e8a301c00f1f5917fe0078fb28be7003c71c45df801e38ca2ecc00f1aa9174e0078e3a8b97003c62845c5801e37b22dfc00f1c1916e60078e308b3f003c7d4458d801e3ec22c0c00f1cc915ee0078e9a8ac3003c749455b801e3a422acc00f1f55154e0078f248a9f003c7d24547801e3a5229ec00f1f7114e60078f8a8a3f003c71444f1801e3b72275c00f1b59138e0078f8489bf003c7c144b7801e3c5a242c00f19ed120e0078f8c8903003c772447d801e3afa23dc00f1ddd11de0078e5288eb003c773446d801e37fa235c00f1af911a60078eec88c7003c64b445d801e326a221c00f1b1d11060078dbe8873003c6144435928a0b42217c6f721bd10b63ad82010b12014427185fe80bf039402f4425a58a3092027c42f009e10b21efc1530e0601d2051c2d309ce0214051430d91260c321ebc1432051011624b80448773047c86d4091876602421d4c0f9235e12b20d4c49b1821069e25684930a85053e3328b0a81ff100c4e9408b85120d9c1368f7d042e2a2203ec07d01ce03946fb407d9c860384751400f80fa003a03dc6dd129101c63748f1480c718bc0d3400f80c601c4019808b001e42a43d88033215211ec023807b1cda03bc92881531f7e00cc2dd92c5008642a423d804700ee462c0e6919f076a12d422280f10862204434380751ea61f1c3cc8a0c801f022c23d804700e200cc031800f1e7211ac07f814f1e36102423a87a52052482c92a810b02a640dc1a0846309ca119c31d815d212e1b148a380750d7e1c0c5d1414f80c6003c83487a481ff018c23d808b008e003c03890670f49022e038803300c611ec0a790a900f6406480a90290116050c49b8153088a03c47338559088603fc80e83b30dfa1aec21a40ff81e211140a98de71c9a03fc16989bd0896085c73582011315024601980430896251494d814d225612842bf84b70122007a0a7c07100c6003c79d84770f4a4054814902314c208ac0858e1102a602140a781a9103211ac8348f1b081233642729065254e010413a82872686057c489930f00e9053e8118e1114c2054c76190691e36102401e814e80e3018c1d4807108f6166c06ec4ed254e433c0bb40718752018c23d80dd07ae166c038869f0b3e0ee46cb917509da158427843b9887211dc35583b887af018c1ef40dd8752018c23d83d707be01c434f859f1aee365c21280dd1f22467446180e51b21109623d80630b3e00f4204859b0752459c4619079029e054a1f0c647211d0f5e23d859b00e21a7c361847707be363421c83b982ee293c95387d1095e09d459e8feb08490ea6031800f13f9083e12a820e84e3108c034827121f506c6379926c81b303649d940b3889623d204ec239047a02ca014c2530051018e031809d03620ea41dc89351c090ea681187b08363492c04ec063001e0f5c23d809d077206c21a3c71d22f24f4a0d8d173202a096c0da91c71f2e3bdc204803d0bb2408c2308e46813b0ee404e40ff85e6129c3a3409d8f623e6423590290216405412d822b22e6471c04e8ef91dbe3bc4059840908721ccc2318efb09ca06040ae856708ce367c42b853c813b471c811834708d6405412d847b01fe02747a78f730752102401e86ab010a22842c2873c813b408c80a822b2052042c8e3834701fe0b4c0cd80850682485444c912905f206c404e40ff8c5e3e642358e2b1c9238f4355815d254e09d407f43d780c6003c49b884900a640548e39173205223d412d8559054e0a8c22583d72056406407883e1081601ec4188eaf042a1ac44ce43e180f6) (ReplayFast.packedGroup 6 0x23044718323241e0d6c17441058146270421c829881472704221879308d6028c2ec8e7d1152226206dc151126e13aa051c9c1088611ac0fd80270f2604cc01b8e7d045a066c44c82f91eaa06cc2c282cf083210cc06d84eb07b6028a06dd077081200f441f90c300a1028e221846b03f61e4c834814e813f05ec0068029013e01bc051815d0b7e11c427382c310e2025c49b84b68147194414c409f80de11f4015847109ce0474318823700aa218c8628ffb012e278497084b680bf3fec73e400d8052025402f809f001a19142c686710492040432390232052177c834810b010a138c25982770c064d0c491400d812a003434187c320d201fc477400d812a028c08280db0b7e1a2c072849f004a18b483484e7096e11e400640db812a036c462869e820b408c3c390230886036e04a8c150246244a051c17b012a04bc037868b0046257204fc095013e036c0ac810508d21f0c2f9832d014505668338646820b0254082847d0b7e1a2c01380a3825a11bc3d080a2820b419c082412990a2140a082c0950f0e11ac2ec8c1501ca127c48b91290a51036e02982cd0202036c23485050be5036e0298129059a090c04a847100aa218c84480db182a11f428285be81b70b34029869f0a0a1aea04fc095013e408c3c3846b0f26191c22182cb1829027e04a815902f5017e04a802900be407408287930c8e110c06d85d90252039424f80250b4e18a48ba84330c6209dc117906909d611e401e809f10a2234c48f8051256207dc14e84af111241940ae87d1201a150c3a482d8813f3e3c44b90f9013d036e80e844308721e7c3c985a70c5245d4219827720d213ac9098771018e226439488d509fe036c9214105820204140bdc06f0d05041604a847120d201bc25b823b09f5036e2d6859710d9017e04a802900be1a0c2c6806f0f26408c2f980c5810a0314161405f812a00a40d881d520d2025406d86470ce2138c81181fb087a00f402f85de81b741a40bd8095041640543ef822b004e0d049e984e71132226c83b912910f643241619239020a1d642e5870b0a3e001c0a881fb249a10f402885d301b621aa105c4430bb213ac0fd80e5093e140c7ca852882f741a404a90230f3e10e422184eb048207ec21e8831029e167489b84a522b609a473e827702f619b480287290d4a2294150414f89d6110c220821708a2484c35985af14fa170c0a742098b3a1b9489b88470f69075623a846b08fa408c462846c836302540acc159115a04020acc06f08f9040603786708053167c389815903a21a14014855b002e471c45f90190902075404a40298052040404a4029841212048e38785004611cc10584df05a216e4014872310b6156446883fb101e153c441820d0361082e01183f710910826104902b0f09082623980d883a30564389859f03a208248e389570f0908261048957117e1e12104c4810ab602540368785203207561a385b883a3056438981d10202096439e86d100720f842d39175114e3efc10481d483a3056438984810202056439e86d1012a41a426f8409007a0f8423085b882b3254c240871302b2471c3c2415992ae254c240859f02b21e1480e92350d0a025411e895082b31c4c4a984810c16167c0118471106e1a144af809509ce056426f840908f24a24470854f025615d42dc415992be025412a8039047e008c39e815904160b740e8819912b5257e011812f12bb49a4091885a906f182c238871312a6120439e859f02b6153c41b823b012a139c38c84df02b2082c16e8f5a906f1c4c4a9848102b6182c39e895d012a169c314935f106d25762388023025e0154668885a92a71c4c2cf895322e61a1411c895100ae137c424827525fe226417c863b0166153a4a8c60b09de11bc27d895092a7009c305859f0f0a254c34282510336256e238811d09ce49a4431885b1ff644ec8ee92e109bd254e4a9895780da156a4a9c60b0e26167c318819b046e22b404a89530b7242ac4318ffb265208924a9c73d0da2242c2a7847109ce1c644a8d06909bd22b623880d88e2722b43c289570cea182c4a9895b12a21a1445687850cea167c91a90690e25256e4a888ad0f0a19d483389528e27137c03f80950812139c389495192a222b43c289578cea40ac4a9c0790ab51886018860f017618824a8c8ad0f0a167c4a8855b00f219d24a8c60b0cea27048118095118a16e2456c06f0ce9155e4568b1d15fa155c3fb8ad2929b37742c48d889293011c34247cb8f96100c03a83cb228924f61188e668f5701b475042ef8f560bba285c7970a1502e681380b89277098c9c446ffa3061bfa49cce81200e0072499d01514c208ac4ed80948f2b127c3ca82c2925f471c33840a3893e028a495c7990f4217fa492d18f0585248e43391f909360bd2285c12b093e142c85549218b12080411c8fe692372be480b8bec921304cc90b49058926450a47cc06f1cd123d636f8d7491d703946fc48e98f2e35d2473c7970d72192a465c8cb029523963198c5491971b5c319874f072a19aa461c113021e375245ed04f075122ee59d84cd167d22e62ae84ed225a495a0fec23303f918ee2c4823918e9135e26b85550eb627ea2bbc3f90aed10b622386b90859068e31d8639034522d62708c049127022470240f5a09e03d2447c4f708e2003c3c3488da03a11f2443c43d088e)) (q (ReplayFast.packedGroup 6 0xc2413f80190a46484c42983f50dd21ed4672856722ad028e1a88341019e25aa031c64720d201b42b0400b8f86015c35a400780520004003806300160594702400b805200040038063001645cc0628a61238e405404a87df0456028c23787a109ce029424f80851a121422052c5f309f6147a051c69f0d6a1aec01e893280c7002c8b9819d012a408c062854b10ae015c051400b80160594702819d012a002c093854b126e05448b991c700c6023e3e186bb09ce0d0488c93d28017002c006d0691c09002e4248275126e05448b9819d20d21aac04a823d0f5a210a003c0010052001c00680810016031a040c7330f0e005c3c9400b80da00040148007001600342e286ab124a4a4a005c06d001a223c00387610d5600dc011811d09ce4a4c431885b10c242244488ffb1ffe0f0c2bd808f012a24dc1f8873109ce00dc355862d0046010c0a890b121b6040c19e80810016007c2d591dd0cf6424c3c4842908ee15fc31d814d0896151a047c62d0f42094c42585090ca6151c24d858522010036003800d018a01b4038c79300ae13aa006c007001a01c439985d909ce0b0c4338731266e41aa038c06d0b8a0b0c43387310ffa24da006c007051201dc03887330f2610e42a5811301ce015c27583db014a086404780d9001a0424229902d14a602d44fd40d98a5a24da038c00700e2031e03680c58ec2015c3644071800e0314036825d258a010c14480770ec218c449b815102c60584424861706360fa416f8071018e14b405240c78a8e09d412e811d01260a2403b80c70af615243ad80d911ee092c04f40d989ce0d44398900521b6040c19e834500160e64112927f175e2e3416b83d4818f097437687b905de0812062c0070296008c08e847100da02543b0888301b20d0411d827508ee238c12c8220801b02540a580cf147d001e0638007018a0fbc447828900ee4a9c0ae9069016e09fc00685d90f2613ac27380db0585003608e8023001a03b43e1892524d103b601182c301f21f3c11592aa801b04742f985b30a3e139c02a90c5012d001e062825d07de031c07685d90f26196401284e7010a0b0c433873111a2040c0a8893709d6102401e883b000e066c00640eda0ca00ec953827f02ba02dc0c09069023a11c412e83ef051201dc07686f30be614e4038808508121144537862908d103b608e847104ba0fbc144807701da03e624f847109ce0b0c43387cf225221c4398886111f6025c852878b0a12121419e82370f1245bc1cc82dd09e103b614480770b96147c03884e70e321c0a06dc871012d0316063809501b603142ec40db88e2036a063c0f901fe0fbc01b828900ee03b421c80c681db04cc1f7828900ee4a9c0ae818117520c24076827f0ace0c6437e86f30f621aa43cb862d004608fc3d340ff812a223c953906904ea03fc3c3879309d611e447740ff812a008c44140f9806e03e407f80f9026600dc144807708724a9c0ae830901da09fc8b740ff88e204cc1f7828900ee4a9c0ae9069030218dc18480ed04ea09fc93c831912761bcc966848508ba13942048479058903e604a8831006e0a2403b80f908720d04953815d20d241940c086370612033c13f84eb003207bc429843d07ea06542b387290f921f8c3cd8ba7172a2e5c3fa84510dd22e8a07cc471012a036e01183f7254d031e953815d061209fc94e400d851201dc374815b05720af422e8838800f1104407906909d5000600680010ac201e43384001801a00a400380c70b021a2c2a580010b7e127c071846f004a15e2000c00118420eaa063c029001a01e40038001018e1d84355859b074600cc2e286ad08de139c161886f10ce42247fd873122761ff47f18fef1cfa1b244718585033211dc02187a30646007c1308baa818f0004610859a800f0004464859a8003001c00085810a96025434580630b01028e03187c2800f000403c80950146244c3b081230d5500060008581000e16fc50884430d0602541a3888c800f000450884430d06031c25b888d0b020254093854b106218c4073865100e608d48ce85530b3a44dc252915b20420d04273809b120208241e58006818f1604073865100e6010c41883db018e465413285a722ea22c42528621026e1ea438040c7812a204410b8f75019e0d0489e898c80bf17cc236851f063a1c0a003c57101fd000603c8a110e661d84003901d012a171423b82d3025a127c072800100be21ba003ca110e6631b43628761012a00bc80e805b08ee1eb4115802703f609dc3b8834106da49dc06388991136001c427888b11ee15ec46a887b1eaa0ee42c28151106244dc4508937094a10cc22886c922b6014495884c70411028e3b08c150d55004607285c4801b0034008810114c2191a008c00d0052004405180f9020a29843c985d908de139c16188670e6244ec06d847e820b04148118442820b04148118792820b04cc07c846f20d2057408282e7246a13ac11984e7081211e485d92a7016e1e2490d83bd0735041607c846f204611ac27584e7081211e450740f994c21e1a051c01102f601bc345823f004611c4273811d0856216c89d9069096d027e2388d508023003401489c1013e028c08285d922ea03e4827802504c610e4161808510ce1f3c398885508fe054409784eb081200f4281801103ee066443f412f807245d42d382630086) (q (ReplayFast.packedGroup 6 0xb444cf8805101226744c786db0e850b4616689a10c3a3fb44ce880b131d0b363fd87ff133e18744ce42cb8fca0b2c4d087fb1006267c459898e85970b2c166899d0e561cb434442cd900a202c4cf8609131d0b2e3028743133e20244c742c58fd61fc43fb82bf9342267c7f6898e85730ae407080e71c890ae64758ea483fb18bc0fe42a199e209fe01783a881f311942da80f90a85082639f8c04834b129c25082090c4a06944e14265862600fc3ba426382c64b1a130c2a70112096c7bd8148805f3084017808904d6016a12fc7e50f2e1ae43ad87671169000e11f862f208a424c4898003200a47d48ee42438fc6058c1214247868207ba10fc01b06c60ffc10d880d070a40320cbc4d700e904ee09d86fb099633720bdc7ed0b0104b6180877480bf4074015812d008e0004814813f048e129c250917300be087c0bd834704c1017e09680470002091c02f800520561b148e1405f805604b40238001205204fc80a8265048e1474289902b22e6097c0f6819700be098603c8682832f011c2c086c50986065a02fd173025a011c0009029027e091c28e901504ca00ac815825f0a2607b402f84a709420d1c10f405f808e16fc2e584c300bd097e231875918da0d1c3a34247825a011c0008033003a105c2ca85a50b3a114496289a50842119c32f901483db4b1463f417d9bce39bc7358e4d1cc646740728874825b091c00e901500660164015835102fa04b432d86eb08ce144c8a88148825b00cc02c8247003a05f40158351091e1464096417d848e0074019805900560d440be86330dae19ac3bd90cd0bb905f60158351019e091c00e803300b202bc05a80bb094a20c481188a1251a2a6480a901d22e600ac1a8863703da123c002865b0cce1bac267840306c205f43928583034b006c0d2877482fb00ac1a89173006640749468059202a2a64123801d1142408c41880bb016a02bc0f6848f0dd640640be807518be1544660417d80560d448b98033203a4a3402c90151532091c00e88a1204620c405d80b5015e07b4247917300560d44375840300664a3480e82171efa01e40be8c8883db06043468637042e121c2b184030ece17d419d866b0c6a07b413e80eb04be01a429980f300ea07ec426425f8b6a058c0308287062a1df2123d015045600cc02c810b251a45cc80e821700560d4432f86690cca119c24782472046033c12f8263219a14b4201806904ea0982131c46709ca161454c826300ee331442e426384c63af476483410c621ebc407426398ea066c3c7888a84bf00cc80a86650cbe119c247928d1532097a130cf7d045609841318359053e2c52131c29f157509865598ad306be28f212fc52b0a35091e0158351202a197c2338665091e00cc02c850f025b04b40a4402b80663dfc04a802b21fa0022015c095203a00cc94691730152085c3f280590c6e454449c840302fa123c7bd802b029220c43e480f30a5e227c29985b482fb1f94019928d127218dc80a865b0cce199423388a1090e05f4123872c80d749e41a783bf00d5094e30a82168497453412f4243878a01a2120c0430481055e26481570f01090699e843084671b5c319826704ca445c848866a845f1dec07c8832845b1384113cbf3090e2f72112ce8124fe46ca110c97b05da445c179909112fa25fc393897704ae1d7c3218941125a1b0a10fc45d08c647020d0c1a10ee9083e2bb935c841b16bc4bc420b846208fc34542098e8a0da2102d2c5090907be3178321057d028e07380a283b7110c119878683ab051c50d86ce836706cc4d58b5309aa2d320d9c1b3135213345a841b3898212fc4d841b1839a434a0ccc1db008e066435f86c10aa5066636386b90d15043e0878733022a1712087c10f021a17620cbc6c90a8e11dc18e876082df1af40b740e38a96038c0168195893e15e20bdc0790b7d058603686aa82b71a7c28f804700ae17ca05ec019002602f20acc0470001053e21182810dc212649258c4b00d2065c2be82bb237208442e3412f884605742b3920b123104b6320915081ff03fc233412b84662f2a091c5bf238e11b2084d11706b9041631686a70961040e1ef87ca81ff1dcc07c853a81af1c6c27a80f901ae14ea07cc4f511bd03b638f863d06f5036e23784e71c3a1c8206ccd67101e35ba063c1470bd902963de820108d1018e10182011d8100ae42682bb02a500a6273812b08e2219c3e791290e62218447d9055270242aa006c02b04a216241e08054800f1c141fc8c14800300a40008289000e1634031800d09c6102402b803d125e11d481185df08c213ba006c063001a212413a858d0c620674017809523aa0d04322823d044e226417c91c7016611d431d860280c7163403184e3007a10f402b84090c8e008c3d2828900ee02942ef8115010a031c3228473254e0574832818104ea09fc00c80130036148c11f926914de220c4818475012a083c30140c7810a0394271803d00ae10240638475233a11843ce8603012a214437483ef04ba4db428140c782b63d62052c4e300ae191c01187a5051201dc01b80a50c8a11cc953815d20ca0604184827504fe0064291885312122102052c4e3087a015c32387a5051201dc47884a5014a097448582990212180c22884750bfe40b446740a590621e941448077094a456c01b92a702ba41940c08637043e) (ReplayFast.packedGroup 6 0x178c33b8dda815b241c18f8079015a353218fc0ad1a9d0c760018029013d0c4e001802901e2027c0c08003028e286c01489751532122c247844f062625c43468973098a25f439d8e81095a205c92f4313897613444b9897d22264144386896d0ece48440bc86f712ca0c3e6b182031add027e07380e51a9900a6001806d00a6051c3ea802901ca37c423884e700de379c18490bd074a2a646f982b9052237ac2e48df70d5e16bc9448a5b0dde37d2014c00301e201b402981470faa00a44838003061242f454c8ea71d0e0a4475585c9041900a600180f100da014c0a387d500de00a4184809f093e42f454c8df31bd60a442e4820d1bed027e03680030faa014c0a3806f0052060418480f112e2413c85e8a99074a3a04443868d0b8e25f44b7897312f2103c2628977013e174447d88a91be500a623880230006379c62f849f015a0b0c068815110ce1f3c01487890e6221840a9905500aa0cf4115839d030202dc1cf83b7268104ae68b812b12510c360c09112861735ac21e8d6685e708fc2de42ef9b7237746c4919d1bc5005e2e2869f002e17ca176c93d1ad503b638d80ec85d324dc424815104ea0b52171d0a101850b662a4816c85af3dec2ae84ed09710b462c4830d0c7506562a58194859b27fc2eb8a02859708fc16541e792aa079a162c5c90e9a010403342bf8e124e3a14cc037090e08b42558416852f15748d983950a690a56371848f15320a2403b8309091a0a0484d881d00d2004c14b929117aa1072120c0fd069d081e92583090dc60a04875806883e311e406d4049a1ae3dec2ae86e3009107763bd8ffc834f18cc1aa4189822e0b520bbc8f708a901167ba80450481057610082031c990456001811500be359a08ac003022a01bc731411580060df427b80010b9a0a247fb86ef00ee158c0c08a991d0a3a3474786af0eb6017c6b381150d1a444c29891750e1a01947288767002608dc20e918116d1045602f8ff70ac60a2403b86ef00060df431b84f7022a004c0ae806901f20dec42e866b26fa455c20e415d8006359c1be828900ee06041318309063213dc03082fb069e0474739814b14810456001805f1ace008c238828900ee1bbc7fb837d0c6e019c032827502a214b44418467015a39cc31a8deb04ba0a64418886d230a062487a40d189ce1e5203fc449009313b407f80d701da444c45c830f0fc5000e001804922a1000e8348003000201fc527804900060604879824280ff000c0bb80008093012403b8289060e0452024c56702ba000c0248001216e1f64276807f265a41a40c083e72226034438f8f5f1df9062e0f886268313456c493407f800601240ae856718ca0002024c15d0ace41a40c092a7009207741e291228093159c0ae932d016e0f9c9538003009201fc143415f9b6a36148ce8dde825f1e8455f8aaf06a62b4a06ecf3f1e5e3d0479b8f1d02a618b423c83ac80934194009856703021904834804901a2444c24786f10fe61072024c04901ba41a40c0911d02be10bc08ad2a702ba02dc001828681bb012406e815d0ace4cb401c8115216e3efc3ec906909220354346830b007e081a08ac003000103760ae8567000600e48ba800109da42dc20e84670fb21d92024c07f0092419203fc56702ba31940018ecb000101262b3815d0a821f7400192a700820a1a001c15d126a41940098043007e000c02f9067059a040434682d100fe000c06e805f204641940098043126a419c16681010e2a4594827803f0d1a4a9c0ae804911460dd484384e90e8a1d24806407f80060b3402f9065008601fa024c003205206240c59065007e017c0218013126a419c16681010d1a0374811871524164a9c02d801b003205748b28115215a01242d186ff06761a6417181a6822b24e42288419039e071c19d4101a3f21eda001c0dd126a0574097829522a2045402381db0006040415f868b088601d42df85490a150afe15f806f0f0d0afe447806f0bb2140439441018202191a14ad065007e010c0ae912683330cbc1b9818e825f0b3409784670c72011c49a92cd212e03740e690650086004c0cc82950f0e1e7c2218729001e1b040d185850b4623b4235429581ba0b34023812f126a425c011829500de1a2c3388675023a0fac934419988a2105c43682bf00ed04be27981cd20ca010c00d8013126a011c16b80770d16194422182c52426434c23e8811042e0944097826d03320a5216bc0dd008e13cc0e690650086006c009806f0f0e10e43cf800f058a484c220858521a6080c35e846b004e0f72162c4f308ca23f420e841910da0b142c142d18ace3d82166ce2d22a10b2e3178bd2858b17042db8450814322bc05087cc858309b41cc420b831e0e6404a40038ab2252433a86c112921e1430587970005045632c8115023a177a0edc20b03b50afe037879e80ff1da42048d1900ee40ac530860d012a1f7c03f834283331f940cc870115110a562d88728810700143438083223d078600083810df103263f282c5132e121c4ce80c913421fe4400899f131e113c45940c9858a265c243899d057e268c3f2853313060b2c4cf8807131e1d0c297852b0776159444f8995219e0e2434980c91312262c4cd829505820c7c0f042cba4ce1cdc17f90430aba227c31984e0857f1fbc3f487f5057d0b1616582c513450b2e16582cd1342))))) (q (q (q (ReplayFast.packedGroup 6 0x3ad20e5ceb10d523aba0e2c2ad151e012c4da41c38b9e178c50441a788aa21944078c8500da30f20c2cc7d00da30d20b5c0230a0d052654c80488213052471f85b902d6355c006918b0aba000c6f780791c1e098c8e38ca302124dec45f8e01124e090472081850402162416d416b800601b46f7415d8b4e167410b4149800637bc2dc800d00f213e4707413180560d32084c48f05520abc91f405d80b209e402e40b182ba184a015c003016100360c0805b00060034084834d14362a640158cf101e21f9407181d905120c24131829100ee17240988e9d18e635ac7428e9f1d464e0c273847103aa4a243778ea0826304c403680e11b9236bc1068dcc826301b46ab4109800604c4058d2550291003602d80b1001a00ae001902901c60e94752806d1b9d0036058805b0006003474e902900da371a006c00300b600ac058810908de2a648148a1b01c642f414881351caa35ac751800d1d3d04d6273846f0e4201b447b8daf22763732084cea1205201b46e540b1800604c444980030262052401580b107164052015c003021204c40158351029104c600181468213042487e805b000604c409a80e3076e0604001830907d205540368c7118e60c620aacc2d18560c6209ac00321fa04c450d8181271a0edc31b805b08060d24200878d0dde117c3c18185065e0ccc09a82b704f605cc4a186d50476095c22686231b9104d61db800321fa1004199832f08061bbc7fb830902620a9403488490a5a119c32f81a704ae188c74f806d1b9104c691591930805042602d8003021204c40158351019e0524125805900ba004c09a824d046604b4175413586a2045c3df41318006051c084805b0006286c0b3863721fa000c14482630dde117c1a78243026a19cc3378327212204c43ae413581e20a2412e875d049a070c1758135063603cc15c8220821318dc87e818100b6000c0aa816b0612098c7fb86ef01e2051c1a7810904ba198488b87c908ce1c1c38787370a5a0c6403482a30675042614482bd021241841cb410982121d720aac00300560d440a4805900ba004c330866702aa01920b5c00300b6059e02f80e381a201e40378d6a81a3399c0368d908163016c00180b101a201b403c8d91205240541ca8148816302c402d8003153203c4068807910ea3cb47078ec11e623c644ac89d7007a1e5c03a858b1c5a11e479940d19532016c0018def1d3a3a847338e551d0a00942378409007a162c0b784791d3e3fc475140b180b6000c54c80b11bde3a847338e551d0a00941498409007a02140cd919725fd02c654c805b02d601e47968e0f1d823c640128409007a021423f8e2710f1016e0688003015a02c403480650026016c02c814904c2099c071816700f238520b3c0ad016201a400180650026016c02c82610292495407180d1126e09d40e2838b072a03c40e581df004e059a0efc0791bf5059e032803b126e059c03c87971c1601d421e84271242384a0e5c0791c21038e0688003015a02c449b806904ea0194009805b00b2052413081c524aa099c115803b004a038c0e58079010a065478d819b25fe10248cb41cb804a065403c8ec2832b11bc0ca40e381c601e476340e3804a01e479c849f227e038c43784572621034600180ad016224dc034827500ca004c02d8059029209840e2925504ce042c01d81cb004a02140688ea91d16396c1618409033645a2068c00303be395c72884e7058611bc43880d1012e1e5c72e8e2d1cbd077e042802503364bfc44c9129107e0b0c2048e86839737ac6f38df51bca10f40fd802720fe4bfa0e2d25504ce08ac07380e5088a102c6f88deb1bca11bc27384090c5e066c013912102de11e46f98ff100f902c605680030162039c07281c5091e122c3528df100be40a4227840b029237cc237925505a237920e2c0b101ce000c0728df1015a158c29982b9038a12348149015089e05241ca893901e6381493241c58006158c15c84e70d4a121c02f9029202a102c085822b0bd502c6056902902c6000c07880ad030205241a892550056381454c901507060e541c7838b0162123c245844f1dea072c00e87f322262f8449c8739217e1f9471688170eda0c0414381df038a3df44cb829b897626520e2c0f102fa071479d8f391e363cdc94c8ec2838b152c24f849d011a27240e289be83bf27ac4c989e513723df40ef867f075d072e24781810d1a072c29b868901ea119a0e5c715000a14ec27984ad0e760cec41991b908461bea058c003029202b480a838b072a2a6470283510056495407881810ac614cc29684670396413c07a84231fe2171c058914100c2228424386a08397405494d801d089e121c48a893903960a744ea829b13390a7614f829d131d03e61208398815b00a40018a1b028e0c4c2b1831d01f22a64078831f02a214c40568973217a0a4425e84bf12de25f424381d9116649fc4bd82ef235a25b218fc49b016e01940098417083a113c2438bd5200e25ec4bc897d0bae356c24f8dd081f30c7418985630302000c0a38a1b00522a640788971209e1a3418f80b700ca01a400980f906f6227c256920113021d1439d897f12ee09cc4be87e70b8e37742e88978863f000c50d831d028e03c44b8904f15320c4c2b1802902a214cc4c080ad061242f414885c710323a044bc896f12fa121c207897b12ee) (ReplayFast.packedGroup 6 0x23e00580cd016602740078db91b6636c4353808e819b492c14840b3813a01fc007863f001635cc6ed8dd51b9a02b40739221074a36dc6f1803d04be10b441e8d86814b10cc82d8a0704ea0334119409d801601fc7bd40818d4e077a03fc00b0102157437b921d0dc618fc03f408180162a64005826303021b8c37a86f7000a1a940078309010202746b68dd51b623744618862d253210fc18c81df1b0209d49c1824b03b2371c15a80ad0eb6155412a905905c209046d1814b041a089a04ec00f0102002c37186f5013a35bc6ed8db30c5a10240f8409d801e020400586e30dea1bdc3cb86a5011e35cc6db87210aa200f421f88fb11ba3734056875b01ce20b48168227085a126c3bd90631646361a047c4e70f2e11bc31692891ace1c8447f88fb1b5e422446e80ad1032039c32581a91059020600586e30dea1bdc6f18ddd1bae06dc6dc40718ef614543e382bf08cd015e7bd800c807702246c1400f8016224c31f81488017058c03886a5001e0204001800b00ae023c702819d012a1eb412780a5109209843708947213624ac0a8803b03fe041c1a080b30ac1023e3528475020e02540ce8e0480af002c14488bf20320254047847702460444317809d023e0ba402b411f86821b844a3847b02a21e64059c3cf04b5023e005811f011d02961539014811f023c45f8095049e09841a08849019e0a9c15480b302ee029453c408f917e02540478761111640149e9411f917e0254005824f0d4a1b8436e89472136492c0a88013007643740ff8799033e1934109891280171aac35d811f117e406404a869f0016038436e909b24961afc01d86b5087e0daa08fc6bb03361aac322811309ce38140ce8095001608d41a086e1244e1ac445b81b52709041e08f80a08103058c0d580030e6601c436e8441249613ac0b18787001e11ac2c48239020e1e12007d1c70102003c92584ea801f058c03891c701021e1c352800f012a10e41448077083e000c3c880a1081a191a040c163238e06aa007c00302c6471c040800f24960492007c16300e2471c3c380810c5e1b7422086e10e521ccc12a8647001e044c39088ff11f6422489488e70b0a4ab416782e7221e1762092c163238e020421c828900ee1032050c23d048d01c60b180710006028204dc7a108de18bc1a0809b123a240432981250a11023e047847680af11a402b84f0814302840ad829f0129056e8e380a10016056c0d7847708d218bc11e8057022213c449b884902a209d416a882f08da23bc80c8474835f06bc130c0c5049e066c1a09215113244a438e827100ae09842f942718a3e098680c8000835f093c4248275035e1d8408880b326861ef4445863a835f0c240c08279051201dc0bb857b122202cc2a3884904c60d4481b86a70b12080480a82a300022c0c4109019212105de088884904ea24dc0a8824f016620bc1a3934311de222c31d87032032180a0adc0a104c60d4481b800b047a056c23b8469079e015c354834109e22cd45c982a51091056e0cd823d0f320d0490a889911360be486483e5011f18ec2a380b30189002e00587c30d561aec49b8111068e054434f808f20321912050c30904f20a2403b826303020c6414089472136492c40a814f02a20064009803b035e0254050881b00f608ac850934103fe437413086ab0d6a1aec204846102b64064061864509361e6c2a88cd102ed09861848279051201dc131818106320a0440a81af012a492c0a7894702a2426c01d80a1103608ac0ff87990026437403d83c90682096e130837e83ff15ec3588341090611ec08884090336118490a85d31136406443d90db0bfd02861848279051201dc131818106320a0440a81af012a053c94a822b01421ac41a0847b0a7a066c1e8863a81430c2413c828900ee098c0c08319050220540d7909b002600640a7924b128e0284702845117c9028635183b50142484c81d87f30d3a4a4488f873905ca12ac1718292835f05a412d929480e309c40ff800300e20a0439981630f0e10e41448077035e01a412a81510556053c394427183fe000c03882810f0a1ccc07384eb087a00f40b1878708720a2403b846b004e2484138844085571e4404a83cf0f3208f48888261842622da105c28900ee053a0ffc163249606ae001808082c7000c144805f008e01dc03881630e52056427681ed1ebd058e023828900be01c421c8077000213b419f82ab02c6011c3f2805f00e2000431b87e3231618d4120873303a2155407384ed0086110422981ab04c23d2432d820b12620dbc2988431158e07fc7ee887f227a267c100846a8357017c023879308821abc3f284530e6607442aa80e70002462c1558071035607fc180913d0ede282a0d5c05f08a611040238001008610c40d5853108d6080448d42ab808e017c49b8070853b1ccc355847305390a7e45f8000853b15ec2a386b904f50a4e26c84fd0526200c3fd8bba852713f45de8809180900463e9801084f7151c168847684f3081402b87770de5099e10280570de5092e158824a84c30aac424404d969201344d9424d88de11541fc864a84970c2415593410946019a119c18d066a0aea110c2330442266c2f389fe8467281c4ce85d5140108862e785db13310836126837106ee0d945bf41df887e4a920dac79b0f2e06d20eacbeb13ed072e0e586af0d72)) (q (ReplayFast.packedGroup 6 0x84733887502a60d0401489c70806421419c8f33008a133c78c85af139900a60058179079615a44e440218016033c1a6901d2036005c101807918e631c47508e7706822a64742843f05ee3a8c84282b31d4a100c00e83cd038e2aca00bc00b001e005c6e48021027200a2010c00b001e005c6e490191c7e00ec7b381171e5e0d3402c80eb00420b4c114403b802e37241eb800f8016003c014ce9f00f23cba007c0171b92003c02f8fc6802f002c0378f2e801f002c7e084e71e5e408c71f811914c23d9c124809a8017005c01d937b0016024c006803a801700ec85e8003002e00ec9bd800f08be01240058eab1be24e2c7568e9d1d0e0c2437785c9205a4e7c753400b8052003c001800b023a00ec1318181002e18dc9bd938b051201dc7fb854506121bbc22f8053010e45d4142849b0f12455c76b831918d6069c0c24029801e000c273800b023a11c400b803b26f6117c027802900e2015c08a90bd1d1101c6007800309ce002c08e801700764e2c7fb854508be3ae472e8c85046e02740b5879b1cfd015e007800309ce002c08e84710076008c04b8719218a015485e92ae809f005c22f800b00463a1475181751ca9012654c803b800601c4024803b0006002c027800f00ad013e00b845f03a20394005806d002e117c000804f012a4ae412e800300e203c4133828900ee470c7af803b03a2151c23b857b088e08043ad89a7130e24fc4d8404f800601c4078801708be099c000828900ee470c8c584ed03a2002c02983510f8a08ec0a2804f0a4a0394330896680e3005c22f800304ce0004144807723860864478404f86a2000c00580530f8a005c22f81d101e2051405185c48093003c2e2403b802e117c000828900ee1f048ba88a70b4e3efc12c804303da144409b401780060124038800f0d92492c024803b0016003c2ad80710d92010c102828900ee008c02980010ec201ec4a2844b021e005c0279269010a15ec42f86a9225222741d882f480f7003c024807b0ec2002c01d84730a8e1a9c13d407b8092000401d800b001e156c03886c909da119c0218205051201dc23980230766212449b86170b5609d46868883029a10c404a8531083609549af8ed701e2103c37c81e1103e14d2038c41f0092003c0628049001600ec038800f0d8a107c14480770046014c140807f0af6426c21180690302098c00c801302a246e4044926910c6216c4308ffb0e623ffc08d83c3012a15841f4840d00f60a72044c6c5051201dc00580530216043c08e80bf1702158203fc0490dc209e410540718092255c00540498006002c01d8473217a2a64007807f00e23a7c742928909ce012474e407180fe003c54c8309217a081c2e4800b0076098c1d280490482022401481cb205a01c4047800b08e6014c4e592890b5e1d6c07d8b9e811f002c01d823f0c5a008c934909310b619243a540718016008c0388e868113002c2398ead1d1e186c759407f801e2a6410390bd001600ec01183a500923ae475581cb00e30474165403b80e22a64001803a80e3002c038800302c101c61038003001601c40368eb51d16203c85e8eae80e30c24038828911ae211400780771d6a3a2c640843d0302098c85e8319074a17247578eb70b5e1abc3ad85f70bfa161410a935f03b240dc79e8b9e80e3002c00187aa80bb00e40804057846e11da01dc1610015003e036800b801e002c02b909b0026000c14a803a801f01740058057050201a422f86e3103a003c1848c37237101760058057213600fc009828108be000c371881d001e0bf417f814f019a3dec03d8169007642846e5807f0159015e005805700be02240a4800c80af015c007800b0612017461b8c39011e435c6f080a5118e000c0c082631ef6157427682251ae20c642a680e70aaa27ec0788331175e0dbc0b88379028201c2052c00b09f2023e007805d0016374c85e805d001e023c0018d70811f003c02e80571bbe37640058a991b6a203c4698f8f058635742d783090b92111c073854b02be20f41d287671bc24e7c4638bd9090e075202ec05700161bbc001938b04c64dec31b80ad0fc6017461e8d731bc6230c85e8831205a02740a587c901650176005937b00ae02b49c580030dde0294212808f153201746d88d671b66044c816809d0d5e1d6c0a58a5e814b002c85e80a481671b642f08a4d14bd029620f800b04c64e2c31b87e326f6015c05680030dde0c242e48831205a01749cf8c351ba2261404e814b1b4a1f243cd85e0813b0c2414480770302098c18c82410c6e1bbc12e82df07d2333c1cc846722fe18d422c405d8512002c02b807726f602b49c580030dde31046ba887301ce0bba02bc00b217a015c001800b00ba35ac9bd8dc702263734318830904c606040aa938b1b9e1bbc54c8dc91b5e17242d786af03be296c13a82fb0295017602b800f1b95015e005808900ae22fc006405780160224006800b0302017c04490d700ae0174038855d09da46cc07f8a990d19023e85e800a801f000c00590bd001d01fe0338309060a08440b482bb02964d0405e400f80fe002c910800b074a002c06680b30c5a0274007808f081211e40528d6f1ba2036c6ee40a5811e002c184807f019a1724059862d013a003c35385af087e02045eb8275001a01a4247902d0a6202946018be7099a35ac6e381351b9d) (q (ReplayFast.packedGroup 6 0x2c04c8e6f1cd612c473140998406027a038c00b00e1025e4cf8997098a265203ec4672626241200cc00b1646003c245844f091e1bec22481f70a7e088c81981e5204e0dcc10d832f003201ac906822b012e01a481b826f045e002c814810b02a22c8c007848b089e123c37d86a5089215b441987d1000614dc01084670c5601f44a780a301ce01e404c40a3813a028423c84b11d4e39ec4778eae814339fc75582471d6902767458e87048e39ca03ec00b014201c6038844501ce027403e40a1813201e404f809d1cfe3a346fb8eb50d9a04a204ec4b11bd60274739409f9d6239ec6f9809d84ee062204cc00b02a60d8404e809f09620264735409f80160264731409d801639bc04cc34102f2271a04bc00b0916113c11181e5001e0a1a035c00b03ca003c3ba40198016495429f90330446123c37d86a506020cbc19482870eea01a400c920d000603b404b84cb072a01ac900409790661f4429b84670c56002c04b809900da39bc7358e63020a39b204cc00b1b3236346cb81051b29025e037809900f2025a04cc0171b9a12c46d740979ae6359c6b786d31ae1024e01c8362811f002c0278157076e493a03fc00b00fe021a046c00b01c5021e00589ad136226ac26280e280ff1114071806f013d01c607380e51be501ae0058217204e0dcc5f1403b80de3f2201ac035140e282c2e88a00806b070c166400f80060734007855d0ac601c401a844f19e209cc36d88a1002600dc973806b015a101c0a3807f1c36002c1368367007628b45188f3c80ff2cdc90084f31ff100d6005800f00e2158c2ae81cd00063a0401a805f114200340199015205240842118181166e00bc24384a524ca02ec03d863900fe0bf410d930480ff002c053860f051a021a03dc00b2052042c2ae800d1842000c2b1901524ca08ac02f8467113e1394079807510ee01e4756809b1d6d00d6005800f0ac601c4740855d039a000c0468037094a12ac20c8487084600d405a80bb11962cdc03d828d04360bf4197911f113e03cc03f407b8016000c2ae88cb0296158c03d82c905fa0c1c9828405058101ee00580030aba232c0a581810846158c04383b70716101403d81d3060a01d488f889f06ce0712043c33b010e447c0608318810f1d543a9827d01e634fa03dc00b00061574465814b0ac60edc1c5840503a60c1488f889f06ce01bc0e2807a806b002c24385631d02157400182c7011e00d40438093076e4a5a049c00b0132061c04e89cb04060c9407140878016021c735808980da3652043c00b01121de448381131ac500d6005808f0302108c24385631d02126c2ae81cd0006024c0c6909901ee0c1488f8725113e00d412080970c7e1d3c11582690132241c04388ab03f202746ca8a4b011102760c386c713950266005807e812f002c59b826d073620aa049c00b0ac63a0400180bd0d3601944728533166e0d9c13681c500fd023e00581810846088c146902706e6447c05e84670a5a0192046c55d001902262f6848704ad01c62ae91370019003e0058003203e003c591801d226e085c078800d0016000c43491b3231a05143dd927f072a0e4c1b38535002e0424031898714ee026453f400f9c5a003c0908828801f002c0078411203e000c740800d095601c402f8059202a123c61084e1021608ac93286a50e6a013c03a800900f20d0475681ef1d6d01c6005901f001e104400684ab094a3a040e6800300e2022420186630b0e02742708093011a01ec04b800b011e4554455408d84560232049c00b0112000c2018093013b1d3c36b8633071a19aa049c00b000602243318587080601c40068093012f49941c2869b04d9024e0078411001a000c0448071094a126c0e6808d010d023e5418a8d0ff62a2a046c00300160edc202830503e60d9a044d01f001a12ac740808d04561d3c2708089011e0a4c39a804e811f002c11880748113002c046822b0e9e01c480f800f0822003425281cd0006022403a8ddd1b9e35d46eb8c411bc2080c2a581f3129a2bd2044c00b203e003c2248411001a12ac046822b0e9e13840388e8100060224149804f05da35b46b186910a920a2a046c00b00e2407c007844908220034740849b0006023c04980891ade35ac6b68d630eb615241018afa8113002c04680171b8e36442a883d301110236005855501ce025c4e58d951ba20f4c04680b51489025e0058e810eb62bec5f489fb1156175489e80b9145e0752049c00b00ea015c6ee8d751bae039c10181130a96287405a8996811f000c043408984062b22043c00b0046038c037890705b201d2038c00b203e003c2248411001a12ac2528e81039a000c10b828d00e202bc46580cb09c2086c17e832f03461c94989848f043a013c03fc07500de01ee00586e700e901c60058003203e14fc19a828d0446085c0078449039a0b1c0d18725262607a41b980bd091e413403340578016243403a400f8016407c00188a12016106420a8b1f0912085c01b8e81000a20a4056800f080e031a027c36f009e1fec3f888091789013e02787f71006302a027cbc10fd62f0a024c00b016100ee005839d252e0e7a018c00b01a200860058017069a4074085802100623cc40a98f2d01421a9435c848f0ac601d2018c017203a00841a6810b00f23a8474e8e770d7a0282010c00b019e40640788031002e) (ReplayFast.packedGroup 6 0x3ac0138cc500e61514007805f1b2a015c4a79137094a12ac79b849b21ea08ac0b640578016365400b80ad001615ac036817c8053002c00c8073042e003c54c82c5002a121c4508419082a00dc01486fb1d0217a400b8cc5034a02b2014c00b090e085c162856f104e05f42f480888033002c10b800f15320b1400a80190052121c20a85e9104e3a02014c00b00323df410b800f15320b1400a827d0052255403382870602158c3b740298016003c54c82c504fa00540098041083a137409e82ff050e213200cca990032000c33c4019801e0064014806f1bb61ab435b8dd91bba190430f402980be012c03c80288097002c02f906680533ac43568eae8033002c00a82171efa005c21e8019090e01e4037802900be007481485190006158c3a5834b162900a60018d6e8033228420c8013006e01e403780651ab635bc0c19246802b002c007848b091e10cc22784490d4a133c00a87570ea20a3400c804b00ae3df4014801715e601bc03c8c3500d631f2014c07900de018c01480031909018e3a8875719f2021c5794057801632c46628ccd191a4a64664404b80160064245844f002a0a34007848f0892133c352843300be015c6588cc5199a307432a806d00510066005848b089e005414687530ea20c54188848f001e00e400c87e50df61dd4038821f00c500660058b230916113c00a828d0ea20c5c3ab800f091e112426786a50866006403a8cb1198a32f466686eb0b5e3324316808104ea019c806922f012e012c4f789f7098a282204bc7510eae00a407380968033002c591848b089e0054146800f091e112426786a508660064101807900de021c0148c3d00d63212043cc6b084a01ae81590230e2900a63ab807f0b5e2bdc57784c5000631ca00cc00b164600e4245844f002a0a343a987510e22123c0078d3f0dd601bc61a902924aa15b41c38092802b122c227800f091e1124219801900be1bac035802900ae005404f800f091e00642458433089e112402f86eb00d600a402b801500de378c2598db880af002c37584cf0d4a085c7be8087013e015c0378de31b720bbc03f85af09b62bda04fc06f1bb9021e7be86a50006021c04cc06f0c3d021e005807900de038c6b98d670eb601fa014c00b001e122c224848f00321bac035805f089e01d400a802900fb3654005800300da39aa035c0d70485005600580190916113c007848f0892133c0028b23034a1bac0dd803900d6024c00a8071037e199c020804f076e087a038c00b00f901ae005800f091e006403886eb0916113c0dd8039044607940358373043e4834031c667009d00a6005848f00321bac03a805f09161124227800f042e018c01486670cb6000c06b82432316021c3ad80ad226e12ac81685570bca055a043c00b02cd01fe41a880e80c7002c455806d00060122014c00b0916113c10b848f00321bac03a84490052018c0019137088a03c406440298016122c2278217091e0064375807500be003c22484cf000a00a438b81a500fe000c071407f80161d6c5458afb0a922922014c00b042e44dc20e80130eea0c044b4876f00522bcc52e8d9080c70604346401b8036265a02cc52725be148201dc4d3098e2b8200dc29b13250066005848b089e006410b800f091e1bec22484cf0036004c0198037082225543ba836704da25a40149051103e00ec93780f8807740dc001803a8053002c29a801700c62d7454585d1150d006e005800f00e2122c2278019042e123c37d800508921074346801b04d640540958059008200a417f9037050e000c01d807f01c6026441293410b0e116c04384c722a5026600580e301321a0417880bb010e05cc02588bb06ae29e204cc33b121e0d7201dc00b025609ac9379051103e0fcc0c7803a80ff002c095826b042e054c054806f051e2a2c0f18a808053137418c83b7005202643bd856d22bd0166005826b202a04ac00780710916112420e868d089e085c3ba830109ba000c04c401b8016003c038848b08921074346844f0032085c24786fb00360194033877503d60c0400f84dd0156034c02c836704da0f8c04c401b8016003c038848b08921a3400c844f091e1bec020809f05fe0fb4051801b014a029c1b3826d01f21d2417888bd027601fa053c00b01de0032052c00b24de1cec07c826d01de22f2051c00b0082003c245844f003201c4224868d013e0bfc24786fb07da308416f826d0146207c07c40a3801609b416f83ed05fe085c19d80b504820e5a04fc00b00e2085c24786fb000a137418c83b70052006c610836704da026484681330325026600580f7010e038c0258a8b09b62a0a014c3b70131006e00584cb0e8222f200cc00b001e122c227848f0df6001401c8b230032006c038802909ba024c17388f303ce01044068319070a0e4404cd2f510660f1c03440938016075c80681a08053002c18082dd201a1dd200dc00b00322c8c01c848b089e003c2478449099e001400d807100520164137807d8f6620343ba4029805225541d3900c80e3002c13240298632010405b81f501a61df200dc00b00322c8c01c800f0916113c24786fb0892133c00286a506060c0417f868d0eea0a1c81b801b201a203439780690ec6024c3a4832b045609bc0a890290bde20cc3e8807d0c5603d486a802100e2025c04c807902a60d0401489c68133)))) (q (q (ReplayFast.packedGroup 6 0x260058007202a245400d92552052008c00c848f000a1a942d385990b52004c207844901ae003c27980ed0d121b7c16b81d9119a49940278eb700123ab2007c00b061a1c940078c7d0406317a011c01b002e35ac010d255004100660098487000e006c2d385a9081e104c22480170aba158c0c0805b09c2076400c875701aa14bc29891131bd201a4076800b03020a0c17080c30b0e03cc6ba80751d6e3acc75692550d7a002608380088033002c0098487000e006c2d385a9081e005c01a80190046358c6b780151ae21af401b40238016004c00380230036158c0ec85a90b4e1574270805b090e103c80a902924ca01ec2329185005603cc29990e88057322464381b08047002c009801b0ac6076400385a90b4e157427084870b32112400b858f00564054814925504564994085807b004618f43bf80f300ea3acc2598eb8805700ac6b7403795ce2bc426084bf133a403c5894035801608ac80a82f31ae1008e0058e631d123a2c35e809c8037002c011805f01de014a007caf30e72403c00d803b001e2b8a011c00b042e01240038013081e112400b8d611ade35ac6b38023006a121c37586d71aea27c46b9875b15d219f48ce40358016008c0098449002e359c6b78d63042e012400380350b1e35cc35987e0806b304c60b83d88047002c00980171ade358c6b08217009235c435e808b002e11246b392991ae600f46b58007081e121c36f8d7513e21d6c216867d15d1004e0058017000e12340118013006600e401b80671ac2358c6b7801504a6353413a8fe9029a359c21f8ad90b5e35cc36b81fd1ae1008e005848d000a122c00b8007082e1d140118043008200fc81d868d006a0a340ae8253038e409c19b8055202a359c6b78d7100ae06b40268d6c80af35bc6b9843b1ad501360058d6305e612cc0268d730f2e23d201ac00b0046010c00380412076105c3a2848b091a015c2d38055006a40543ed9255039e01941888c7d18be320463c83fd18ce40dc101812e80cb122c24680230086001c020903b00ae105c3a285a700aa00d43ed800500d6119c032911f094a04c2032c00b091a008c0218007008240ec02b848b082e1d142d38055006a40a40859015045649543ed8599007e1a3435286fb0c7a209c38d84ad0042408404e8065014101ae2468057082e001424984f51101019621d8ea71d5e041c73d4035802e00d202bc0230086001c020903b082e1d14245848d002e012432b84670a1a015c6b38d6f1ada10fc56c85af1ae61b5c36f80551ae235d43cb8ade80af122c0038745091a195c233850d00be014e017800c8047001c20b87450916123403280230cae3152011c48d082e008c00380671fd201943a2848b002e169c0298055006b305c01a40559046145c2704053a02a40a40e088da806b001c2d3814d000a005c6b38d6f002a35c421f8adf15b216bc6b981ad0dbe23a46b64023801601944aa80070e8a001400b828d03ca094c0e381c90a7e086c0de8599202a0cbc24a80d30e4a07741d080fd0332359200bc06f002d006600581e5122a186481381b2802f000c0058019002e008c7364017801600647f88e6b006a1b7c03a800b002e1d6c7f880070dbe401c54c888700a6073402a806311f2152402b40638016001c245840f1fe2401c31f8a9905ae13b432e852101e20bcc14b4057801623e48318797044d0156005863f0a8a157447c800d0f2e0a6201ac00b0c7e00d400c8ff1002e39ac0038e2d1ef6401c03a88f90eb6097c3cb8208806b002c00c8ff11cd6008c73686b91c5a01d2011c00b18be01cc1ec80068033002c00b8023000e16140018e6f00322a641628e6b110e398c2d7803d101e235c46c884510b200a401a85fb00a2140c2fc80df01d21a94353848d1cda103c0ae8ae4806b002c735880f11a641d402985850092169c73682f30fad00a63ad88128033002c7378023000e16142278cf10b3a12347268e6d0d4a0944239862d0c9e24748628055243a1de200bc06f0016000c733401580160c3a007c4c115d9001e003844f082a123437882730026019c00780150016255489c818b0ee90056005812d0ed5001e00580150032402c2438007001e2a641628039164600a413e81f7002e079481380350866000c2b1807500ae00c492a808c80af002c073875b1cde398c357807e802f002c00380150032402c243800f15320b1401c8b23005209f40f29027006a005c001856300de038c073802b9ae635d49cf8d66805349bc8198092802f006492a80170006008200bc00b00322c8c00a90290a32017c92a86cb202a001c80584870866003c54c82c50006158c01581d924ca408413e80350646039c034853301e63adc74782f71d71001e01480030132002c00c80150ac6076400b900b090e3dec02d800300522c8c24d80390a8a003c02f9015205249541a592650176024c19180690a6603cc7598fd91fae3f3400388768053002c00c900b001e2a6400a84871e3a00f40018f7b1cd63cdc03681131b2a017c92a80dc803300542b1800b0052006410b800f15320b1400a807500ae09f449c926f1d02225481688b30ece49fc20e82210e12004c222806500ce05fc93d915d04d217c202bc00b005200640078a99002a3d0402b8f3f00c6405400e90290456126c025810b0a3239ac1078f3680c7002c03e40578016) (ReplayFast.packedGroup 5 0x1604380891532002c00c800f002600bc00d880f11ae211421f804d00ee00140038585002a039c014919d00c6008c2b185a701ae03b4869400b805e2a640448077001e00140b2800700be4054814818100f6103c018800d0016308407680372226008436580350ac6035c597875110fa2f8201ac05f02ca24e4031805b00d6010a018c007005e017c54c855d2316035c9dd400b953202240078035007a40a4085805f005e0034610800a805f2a64044800f0072017c80a90290456042c018800d005e308402a803b00120192018c14305ad00be04480391c5a018c0078939000a059480a902900b6017c0068c21005e00c403586cb008701cc3474039800e022403b8087009a0f640078013000a059400a80e70072104c71680430aba197407880808087001c0438089000a00540738057001e004c54c8019007a018c21680230b5215543ad9007087e010c12f8067045900e60028089010e0054073800700ee01341ec80571532006401e800f002610fc0e68165163e018c803875b085a277c01180f100724422010c00f000a0594010408980f20012043c06d0009002e00580dc8103002c0cb40458016011203fc00b02f501f600581da80f7002c2b940758016040a039c00b07bd01c6005819080df002c2cd406b80160f2a034c00b01dd019e0058a2080cb002c0a94063801601d202dc00b24c9015e0058d9680ab002c79f405380161a2a028c00b0ce9013e0058670809b002c60e404980161942021c00b1b25010600585be807f002c2c0403b80163cda01bc00b04d500d60058f1c8057002c25b40278016085a011c00b1aed006e0058d988033002c6c640178016110a00ac00b1b21004e0058d94801f002c002806d001e01e47f88d99089e001c2468601029a363423c84090b3a365c31686f100ea059400980db120d004e227921c801f40a42278007091616842ce929b0a323fc42c882a08013139c04d40058006005c0048d6b00120014227848b0a8a123437880070d4a3fc42ce858525361f6c814849b02163a847518ea51d3a18b43cb824c80130014227848b1fe2001c2ce85a10b2233c4004929b0fb609fa004c00b000a113c003848d0c0205343088cf104a63fc400b8d611ac6359c6b9830b004e07ec01e8add0012244c48b88d120ee4ac426680508013002c00b800519e235846b180070b3a35c4122844f1fe235cc2c28885243a35b2002c017000e161400984330892008c00c848f0d4a00246b780151ace00146b991e701b1001600d8007004600642478005002e002460b80130892035c86984f30b4e35c400a85a90dbe018c34481d91aea13846b68549011d)) (q (ReplayFast.packedGroup 4 0x4c02f800b253600cc002800700d247e4022845080270014007805f00a600cc005800700820434070802509363c2443788671ff61cc40c0902900d214640a18045012a1a349d1815118c9003e002801480170014007800b00ee00140248b81008e212400b400b80ee00140248b812316011c34a800b002600540028937002f0174034401582ca01ba009c00500c214c4218805d00d2003a005d18b0d2e01dc00280491702011c2768007216e14ec03084970016003e0368016801700cc80a8069003a070400f4007800e002c2dd89450001002e001800b00dd001e0018007005601e4364400d800600fa005d01902b2308404a9023001600fc027801500a5002e04a902300f2151c2b086ab0d7a041a003c003000e002c0068017001e0254009804f024e017c029804f00120252009c41f1f22003c005800d002e000c02f8007002600644a58435006d0066027857100e9004e001800d0016005c02f800f012a014c0038013009e00560938009847a0022009c00b001a005c0248077129e12a409f85910abe0162007c00b001a308400b400d800601e4003400b800601b4003c06f2032017c355856108de1b14636841f000207340038451001647e42c9886c8017017c038400780be1aac01f86c518da228494d84a511fa434c2a386bd04f5) (q (ReplayFast.packedGroup 3 0x40ac3b08033000e00342a38013008a1b22006d02b001609dc3179251012a00441d991f920520c3428c8c6502a20622004c01f0036001400e8003002200342b0811900120082006c0030ab631b436280330016001c7df8b81231610dc5f2919f083a151c35e80f1001a003c00c4021a4aa025200fc01b000a000c355401b80f2002a00cc70d08a2103c25a8019258626bc00d899c803b4414002807c8037071c303802680334b14041401781221e8a00ac05f00d1004e259800a8023001c2e2400f8406002a006c0070021002e002800d001e001402380530016013c003804101c200940ca8050801f0014000800b801e) (ReplayFast.packedGroup 2 0xa000c0378001000a017c001806e8003001400d80010096004423b802d003e002c00380150ac211bc0b785470012005c3644009802211dc01680850336102403f803d0ab649cc2814001803600140048001003e00748c581b90002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35227 : (runProg 6 (evenMask 217) (s35227,get4 s35227 0) p35227).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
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
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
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
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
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
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4075 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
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
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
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
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6661 := (m.poolC false [45, 53] [24] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6707 := (m.poolC false [53, 63] [58] 0 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h4 h8 h13 h21 h68 h71 h85 h98 h102 h103 h108 h111
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u72 := (R u8 Z353 8)
  have u77 := (R u13 Z618 13)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u47 := (R u111 Z2382 111)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u13 (R u1 Z212 1) 13) 37)
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s35227 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3279,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u4 Z1005 4),Z5043,(R u4 Z1005 4),(R u4 Z1005 4)⟩,⟨Z1655,Z5860,Z1655,Z1655⟩,⟨Z2674,(R Z7208 u108 108),Z2674,Z2674⟩⟩,⟨⟨Z406,Z3460,Z406,Z406⟩,⟨(R u71 Z1184 71),Z5319,(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨(R u8 Z2026 8),Z6340,(R u8 Z2026 8),(R u8 Z2026 8)⟩,⟨Z2827,Z7443,Z2827,Z2827⟩⟩,⟨⟨(R u13 (R Z639 u5 5) 13),Z3749,(R u13 (R Z639 u5 5) 13),(R u13 (R Z639 u5 5) 13)⟩,⟨(R u91 Z1380 91),Z5403,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2350,Z6594,Z2350,Z2350⟩,⟨Z2910,Z7563,Z2910,Z2910⟩⟩,⟨⟨Z809,Z4920,Z809,Z809⟩,⟨Z1526,Z5588,Z1526,Z1526⟩,⟨(R u121 Z2532 121),Z6953,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨(R u121 Z3143 121),Z7732,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨Z35,Z3303,Z35,Z35⟩,⟨(R u21 Z1053 21),Z5083,(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨Z1770,Z6060,Z1770,Z1770⟩,⟨Z2693,Z7242,Z2693,Z2693⟩⟩,⟨⟨Z482,Z3539,Z482,Z482⟩,⟨Z1223,Z5340,Z1223,Z1223⟩,⟨(R u98 Z2148 98),Z6386,(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨(R Z2857 u103 103),(R Z7471 u108 108),(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨Z683,Z3821,Z683,Z683⟩,⟨(R u27 Z1399 27),Z5431,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2377 u102 102),Z6624,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨(R u121 Z2943 121),(R Z7660 u108 108),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z859 65),Z4950,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1552,Z5700,Z1552,Z1552⟩,⟨(R u98 Z2581 98),(R Z6985 u108 108),(R u98 Z2581 98),(R u98 Z2581 98)⟩,⟨Z3178,Z7795,Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3323,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1106,Z5134,Z1106,Z1106⟩,⟨Z1835,Z6100,Z1835,Z1835⟩,⟨Z2754,(R Z7275 u108 108),Z2754,Z2754⟩⟩,⟨⟨Z508,Z3604,Z508,Z508⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5362,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2227,Z6472,Z2227,Z2227⟩,⟨Z2874,(R Z7505 u108 108),Z2874,Z2874⟩⟩,⟨⟨Z716,Z3862,Z716,Z716⟩,⟨(R u21 (R u13 Z1455 13) 21),Z5462,(R u21 (R u13 Z1455 13) 21),(R u21 (R u13 Z1455 13) 21)⟩,⟨(R u111 (R Z2433 u103 103) 111),Z6702,(R u111 (R Z2433 u103 103) 111),(R u111 (R Z2433 u103 103) 111)⟩,⟨(R u121 Z2978 121),Z7683,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z916,Z4985,Z916,Z916⟩,⟨(R u91 Z1592 91),Z5750,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2632,Z7013,Z2632,Z2632⟩,⟨Z3203,(R Z7819 u108 108),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u71 Z343 71),Z3376,(R u71 Z343 71),(R u71 Z343 71)⟩,⟨Z1138,Z5188,Z1138,Z1138⟩,⟨(R u37 Z1885 37),Z6305,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2788,Z7423,Z2788,Z2788⟩⟩,⟨⟨(R u4 Z576 4),Z3666,(R u4 Z576 4),(R u4 Z576 4)⟩,⟨Z1347,Z5382,Z1347,Z1347⟩,⟨Z2248,(R Z6508 u108 108),Z2248,Z2248⟩,⟨Z2894,Z7535,Z2894,Z2894⟩⟩,⟨⟨(R u111 (R u71 Z768 71) 111),Z4279,(R u111 (R u71 Z768 71) 111),(R u111 (R u71 Z768 71) 111)⟩,⟨Z1508,Z5497,Z1508,Z1508⟩,⟨(R u111 Z2465 111),Z6932,(R u111 Z2465 111),(R u111 Z2465 111)⟩,⟨Z3075,Z7710,Z3075,Z3075⟩⟩,⟨⟨(R u27 Z954 27),Z5021,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1635,Z5793,Z1635,Z1635⟩,⟨Z2657,Z7035,Z2657,Z2657⟩,(R u111 Z3257 111)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3283,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1022,Z5048,Z1022,Z1022⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5871,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2678,Z7227,Z2678,Z2678⟩⟩,⟨⟨(R u13 (R u1 Z417 1) 13),Z3475,(R u13 (R u1 Z417 1) 13),(R u13 (R u1 Z417 1) 13)⟩,⟨Z1201,Z5323,Z1201,Z1201⟩,⟨(R (R Z2058 u102 102) u103 103),Z6348,(R (R Z2058 u102 102) u103 103),(R (R Z2058 u102 102) u103 103)⟩,⟨Z2834,Z7457,Z2834,Z2834⟩⟩,⟨⟨(R u13 (R Z644 u5 5) 13),Z3764,(R u13 (R Z644 u5 5) 13),(R u13 (R Z644 u5 5) 13)⟩,⟨(R u91 Z1384 91),Z5407,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2354,(R Z6603 u108 108),Z2354,Z2354⟩,⟨(R u121 Z2931 121),Z7635,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z816,Z4938,Z816,Z816⟩,⟨Z1539,Z5601,Z1539,Z1539⟩,⟨Z2554,Z6958,Z2554,Z2554⟩,⟨Z3158,Z7773,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3308,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z5087,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨Z1799,Z6072,Z1799,Z1799⟩,⟨Z2699,Z7257,Z2699,Z2699⟩⟩,⟨⟨Z488,Z3563,Z488,Z488⟩,⟨Z1234,Z5346,Z1234,Z1234⟩,⟨(R u98 Z2161 98),Z6398,(R u98 Z2161 98),(R u98 Z2161 98)⟩,⟨Z2861,Z7476,Z2861,Z2861⟩⟩,⟨⟨Z688,Z3826,Z688,Z688⟩,⟨(R u91 Z1422 91),Z5440,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u111 Z2409 111),(R Z6646 u108 108),(R u111 Z2409 111),(R u111 Z2409 111)⟩,⟨(R u57 Z2948 57),Z7665,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z883,Z4957,Z883,Z883⟩,⟨(R u27 Z1564 27),Z5715,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u98 Z2587 98),Z6990,(R u98 Z2587 98),(R u98 Z2587 98)⟩,⟨Z3186,(R Z7801 u108 108),Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z148 4) 8),Z3337,(R u8 (R u4 Z148 4) 8),(R u8 (R u4 Z148 4) 8)⟩,⟨Z1110,Z5146,Z1110,Z1110⟩,⟨(R u98 Z1845 98),Z6190,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2770,Z7281,Z2770,Z2770⟩⟩,⟨⟨(R u27 Z531 27),Z3615,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5366,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2231,Z6484,Z2231,Z2231⟩,⟨Z2878,Z7510,Z2878,Z2878⟩⟩,⟨⟨(R Z720 u77 77),Z3874,(R Z720 u77 77),(R Z720 u77 77)⟩,⟨(R Z1495 u85 85),Z5471,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2447,Z6708,Z2447,Z2447⟩,⟨(R u121 Z2982 121),Z7687,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z924,Z4995,Z924,Z924⟩,⟨Z1606,Z5763,Z1606,Z1606⟩,⟨Z2645,(R Z7018 u108 108),Z2645,Z2645⟩,⟨Z3207,(R Z7830 u108 108),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103),Z3413,(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103),(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103)⟩,⟨(R Z1142 u85 85),Z5192,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u37 Z1907 37),Z6314,(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨Z2797,Z7428,Z2797,Z2797⟩⟩,⟨⟨Z588,Z3690,Z588,Z588⟩,⟨Z1351,Z5387,Z1351,Z1351⟩,⟨(R u37 (R u13 Z2294 13) 37),Z6522,(R u37 (R u13 Z2294 13) 37),(R u37 (R u13 Z2294 13) 37)⟩,⟨Z2898,Z7542,Z2898,Z2898⟩⟩,⟨⟨Z783,Z4908,Z783,Z783⟩,⟨Z1512,Z5503,Z1512,Z1512⟩,⟨Z2475,Z6938,Z2475,Z2475⟩,⟨Z3100,(R Z7715 u108 108),Z3100,Z3100⟩⟩,⟨⟨(R u91 Z971 91),Z5026,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1643,Z5840,Z1643,Z1643⟩,⟨Z2661,Z7191,Z2661,Z2661⟩,Z3266⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3291,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1033,Z5055,Z1033,Z1033⟩,⟨(R u98 Z1753 98),Z6041,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z2684,Z7232,Z2684,Z2684⟩⟩,⟨⟨(R Z455 u77 77),Z3495,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u8 Z1207 8),Z5329,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u121 Z2093 121),Z6360,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2841,(R Z7461 u108 108),Z2841,Z2841⟩⟩,⟨⟨(R u13 Z674 13),Z3799,(R u13 Z674 13),(R u13 Z674 13)⟩,⟨(R u91 Z1389 91),Z5411,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2361,Z6607,Z2361,Z2361⟩,⟨(R u121 Z2935 121),Z7640,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z825 u72 72),Z4942,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1544,Z5656,Z1544,Z1544⟩,⟨(R u98 Z2570 98),(R Z6975 u108 108),(R u98 Z2570 98),(R u98 Z2570 98)⟩,⟨Z3168,(R Z7779 u108 108),Z3168,Z3168⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3312,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u21 Z1098 21),Z5096,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R (R Z1817 u97 97) u103 103),Z6080,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z7265 u108 108),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨Z495,Z3574,Z495,Z495⟩,⟨Z1242,Z5351,Z1242,Z1242⟩,⟨Z2172,Z6460,Z2172,Z2172⟩,⟨Z2865,Z7484,Z2865,Z2865⟩⟩,⟨⟨Z708,Z3833,Z708,Z708⟩,⟨(R u91 Z1426 91),Z5444,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u111 Z2415 111),Z6664,(R u111 Z2415 111),(R u111 Z2415 111)⟩,⟨(R u57 Z2952 57),(R Z7670 u108 108),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z901,Z4963,Z901,Z901⟩,⟨(R u27 Z1572 27),Z5736,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2606,Z7003,Z2606,Z2606⟩,⟨Z3195,Z7806,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u4 Z165 4),Z3352,(R u4 Z165 4),(R u4 Z165 4)⟩,⟨Z1114,Z5174,Z1114,Z1114⟩,⟨(R (R Z1869 u68 68) u108 108),Z6204,(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨Z2777,Z7402,Z2777,Z2777⟩⟩,⟨⟨(R u91 Z548 91),Z3642,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1319,Z5370,Z1319,Z1319⟩,⟨Z2235,Z6492,Z2235,Z2235⟩,⟨Z2885,(R Z7515 u108 108),Z2885,Z2885⟩⟩,⟨⟨Z724,Z3884,Z724,Z724⟩,⟨Z1500,Z5478,Z1500,Z1500⟩,⟨Z2451,Z6906,Z2451,Z2451⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7701,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z930,Z5000,Z930,Z930⟩,⟨Z1623,Z5774,Z1623,Z1623⟩,⟨Z2649,Z7023,Z2649,Z2649⟩,⟨Z3211,Z7841,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z366 4) 8),Z3420,(R u8 (R u4 Z366 4) 8),(R u8 (R u4 Z366 4) 8)⟩,⟨(R Z1146 u85 85),Z5266,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u37 Z1914 37),(R Z6322 u108 108),(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨(R Z2804 u102 102),Z7433,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),Z3726,(R (R Z613 u68 68) u108 108),(R (R Z613 u68 68) u108 108)⟩,⟨Z1357,Z5393,Z1357,Z1357⟩,⟨(R u101 Z2310 101),Z6530,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z2902,(R Z7546 u108 108),Z2902,Z2902⟩⟩,⟨⟨(R u8 Z791 8),Z4912,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨Z1516,Z5535,Z1516,Z1516⟩,⟨(R Z2487 u108 108),Z6943,(R Z2487 u108 108),(R Z2487 u108 108)⟩,⟨(R u57 Z3106 57),Z7720,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u91 Z980 91),Z5032,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1647,Z5849,Z1647,Z1647⟩,⟨Z2665,Z7196,Z2665,Z2665⟩,Z3270⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3297,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1039 u68 68),Z5077,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),Z6046,(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨Z2688,Z7237,Z2688,Z2688⟩⟩,⟨⟨Z475,Z3521,Z475,Z475⟩,⟨(R u8 Z1213 8),Z5336,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R Z2112 u97 97),Z6371,(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨Z2850,Z7466,Z2850,Z2850⟩⟩,⟨⟨(R u13 Z678 13),Z3814,(R u13 Z678 13),(R u13 Z678 13)⟩,⟨(R u91 Z1393 91),Z5415,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2368,Z6618,Z2368,Z2368⟩,⟨(R u121 Z2939 121),(R Z7653 u108 108),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z830,Z4946,Z830,Z830⟩,⟨Z1548,Z5689,Z1548,Z1548⟩,⟨(R u98 Z2577 98),Z6980,(R u98 Z2577 98),(R u98 Z2577 98)⟩,⟨Z3173,Z7785,Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3316,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u21 Z1102 21),Z5116,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u4 Z1825 4),Z6092,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u101 Z2738 101),Z7270,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z501,Z3599,Z501,Z501⟩,⟨(R Z1251 u72 72),Z5357,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R Z2220 u108 108),Z6464,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z2870,Z7488,Z2870,Z2870⟩⟩,⟨⟨Z712,Z3858,Z712,Z712⟩,⟨(R u91 Z1430 91),Z5454,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u111 Z2427 111),Z6690,(R u111 Z2427 111),(R u111 Z2427 111)⟩,⟨(R u121 Z2974 121),Z7675,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z908,Z4970,Z908,Z908⟩,⟨(R u91 Z1585 91),Z5745,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2623,Z7008,Z2623,Z2623⟩,⟨Z3199,Z7814,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z3359,(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨Z1134,Z5180,Z1134,Z1134⟩,⟨(R u37 Z1879 37),Z6294,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2781,Z7407,Z2781,Z2781⟩⟩,⟨⟨(R u91 Z558 91),Z3651,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1329,Z5377,Z1329,Z1329⟩,⟨Z2241,Z6502,Z2241,Z2241⟩,⟨Z2889,Z7520,Z2889,Z2889⟩⟩,⟨⟨(R u71 Z755 71),Z4079,(R u71 Z755 71),(R u71 Z755 71)⟩,⟨Z1504,Z5491,Z1504,Z1504⟩,⟨(R Z2460 u47 47),Z6911,(R Z2460 u47 47),(R Z2460 u47 47)⟩,⟨Z3052,(R Z7705 u108 108),Z3052,Z3052⟩⟩,⟨⟨Z934,Z5013,Z934,Z934⟩,⟨Z1629,Z5780,Z1629,Z1629⟩,⟨Z2653,Z7031,Z2653,Z2653⟩,⟨(R u111 Z3240 111),Z7851,(R u111 Z3240 111),(R u111 Z3240 111)⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z370 4) 8),Z3445,(R u8 (R u4 Z370 4) 8),(R u8 (R u4 Z370 4) 8)⟩,⟨(R u21 Z1163 21),Z5315,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u37 Z1970 37),Z6328,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2813,Z7438,Z2813,Z2813⟩⟩,⟨⟨(R (R Z617 u68 68) u108 108),Z3743,(R (R Z617 u68 68) u108 108),(R (R Z617 u68 68) u108 108)⟩,⟨(R u27 Z1372 27),Z5399,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2332,(R Z6576 u108 108),Z2332,Z2332⟩,⟨Z2906,Z7555,Z2906,Z2906⟩⟩,⟨⟨(R u8 Z797 8),Z4916,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨Z1520,Z5572,Z1520,Z1520⟩,⟨(R u121 Z2519 121),Z6948,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨(R u121 Z3132 121),Z7728,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u4 Z992 4),Z5038,(R u4 Z992 4),(R u4 Z992 4)⟩,⟨Z1651,Z5853,Z1651,Z1651⟩,⟨Z2670,Z7201,Z2670,Z2670⟩,Z3275⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3280,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u4 Z1008 4),Z5044,(R u4 Z1008 4),(R u4 Z1008 4)⟩,⟨Z1656,Z5863,Z1656,Z1656⟩,⟨Z2675,Z7209,Z2675,Z2675⟩⟩,⟨⟨(R u1 Z408 1),Z3469,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u71 Z1193 71),Z5320,(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨(R u8 Z2027 8),Z6342,(R u8 Z2027 8),(R u8 Z2027 8)⟩,⟨Z2829,Z7453,Z2829,Z2829⟩⟩,⟨⟨(R u13 (R Z640 u5 5) 13),Z3756,(R u13 (R Z640 u5 5) 13),(R u13 (R Z640 u5 5) 13)⟩,⟨(R u91 Z1381 91),Z5404,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2351,Z6598,Z2351,Z2351⟩,⟨Z2911,Z7564,Z2911,Z2911⟩⟩,⟨⟨Z810,Z4921,Z810,Z810⟩,⟨Z1534,Z5591,Z1534,Z1534⟩,⟨(R Z2537 u97 97),Z6955,(R Z2537 u97 97),(R Z2537 u97 97)⟩,⟨(R u121 Z3144 121),(R Z7769 u108 108),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3304,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z5084,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨Z1782,Z6066,Z1782,Z1782⟩,⟨Z2695,Z7245,Z2695,Z2695⟩⟩,⟨⟨Z484,Z3540,Z484,Z484⟩,⟨Z1228,Z5341,Z1228,Z1228⟩,⟨Z2150,Z6388,Z2150,Z2150⟩,⟨(R Z2858 u103 103),(R Z7472 u108 108),(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨Z684,Z3823,Z684,Z684⟩,⟨(R u27 Z1401 27),Z5432,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2379 u102 102),Z6626,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨(R u121 Z2944 121),Z7661,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z866 65),Z4951,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1554 27),Z5703,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u98 Z2583 98),Z6986,(R u98 Z2583 98),(R u98 Z2583 98)⟩,⟨Z3179,(R Z7797 u108 108),Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3325,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1107,Z5136,Z1107,Z1107⟩,⟨(R u4 Z1836 4),Z6174,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2764,(R Z7276 u108 108),Z2764,Z2764⟩⟩,⟨⟨Z509,Z3610,Z509,Z509⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5363,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2228,Z6478,Z2228,Z2228⟩,⟨Z2875,Z7506,Z2875,Z2875⟩⟩,⟨⟨Z717,Z3863,Z717,Z717⟩,⟨(R u21 Z1456 21),Z5467,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨(R u111 (R Z2434 u103 103) 111),Z6704,(R u111 (R Z2434 u103 103) 111),(R u111 (R Z2434 u103 103) 111)⟩,⟨(R u121 Z2979 121),Z7684,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z920,Z4987,Z920,Z920⟩,⟨(R u91 Z1596 91),Z5751,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2641,Z7014,Z2641,Z2641⟩,⟨Z3204,(R Z7820 u108 108),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R (R u71 (R Z347 u69 69) 71) u72 72),Z3378,(R (R u71 (R Z347 u69 69) 71) u72 72),(R (R u71 (R Z347 u69 69) 71) u72 72)⟩,⟨Z1139,Z5189,Z1139,Z1139⟩,⟨(R u37 (R Z1888 u5 5) 37),Z6306,(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩,⟨Z2790,Z7425,Z2790,Z2790⟩⟩,⟨⟨Z578,Z3668,Z578,Z578⟩,⟨Z1348,Z5383,Z1348,Z1348⟩,⟨Z2249,Z6510,Z2249,Z2249⟩,⟨Z2895,Z7536,Z2895,Z2895⟩⟩,⟨⟨(R u111 (R u71 Z770 71) 111),Z4423,(R u111 (R u71 Z770 71) 111),(R u111 (R u71 Z770 71) 111)⟩,⟨Z1509,Z5498,Z1509,Z1509⟩,⟨(R u111 Z2469 111),Z6934,(R u111 Z2469 111),(R u111 Z2469 111)⟩,⟨Z3089,Z7711,Z3089,Z3089⟩⟩,⟨⟨(R u91 Z964 91),Z5022,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1640,Z5799,Z1640,Z1640⟩,⟨Z2658,Z7036,Z2658,Z2658⟩,Z3259⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3284,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1026,Z5051,Z1026,Z1026⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5872,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2679,Z7229,Z2679,Z2679⟩⟩,⟨⟨(R u13 (R u1 Z424 1) 13),Z3488,(R u13 (R u1 Z424 1) 13),(R u13 (R u1 Z424 1) 13)⟩,⟨Z1202,Z5324,Z1202,Z1202⟩,⟨(R (R (R Z2059 u72 72) u102 102) u103 103),Z6354,(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R (R Z2059 u72 72) u102 102) u103 103)⟩,⟨Z2836,Z7458,Z2836,Z2836⟩⟩,⟨⟨Z671,Z3775,Z671,Z671⟩,⟨(R u91 Z1385 91),Z5408,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2355,(R Z6604 u108 108),Z2355,Z2355⟩,⟨(R u121 Z2932 121),(R Z7636 u108 108),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z819,Z4939,Z819,Z819⟩,⟨Z1540,Z5606,Z1540,Z1540⟩,⟨Z2559,Z6971,Z2559,Z2559⟩,⟨Z3160,Z7774,Z3160,Z3160⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3309,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1095,Z5089,Z1095,Z1095⟩,⟨Z1800,(R Z6074 u108 108),Z1800,Z1800⟩,⟨Z2700,Z7259,Z2700,Z2700⟩⟩,⟨⟨Z489,Z3564,Z489,Z489⟩,⟨Z1236,Z5348,Z1236,Z1236⟩,⟨(R u98 Z2163 98),Z6450,(R u98 Z2163 98),(R u98 Z2163 98)⟩,⟨Z2862,Z7477,Z2862,Z2862⟩⟩,⟨⟨Z689,Z3827,Z689,Z689⟩,⟨(R u91 Z1423 91),Z5441,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u111 Z2411 111),Z6661,(R u111 Z2411 111),(R u111 Z2411 111)⟩,⟨(R u57 Z2949 57),Z7666,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z885,Z4958,Z885,Z885⟩,⟨(R u27 Z1566 27),Z5730,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2589,Z6991,Z2589,Z2589⟩,⟨Z3188,(R Z7802 u108 108),Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z158 4) 8),Z3339,(R u8 (R u4 Z158 4) 8),(R u8 (R u4 Z158 4) 8)⟩,⟨Z1111,Z5151,Z1111,Z1111⟩,⟨(R u98 Z1847 98),Z6192,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2774,Z7290,Z2774,Z2774⟩⟩,⟨⟨(R u91 Z541 91),Z3616,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5367,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2232,Z6486,Z2232,Z2232⟩,⟨Z2879,Z7511,Z2879,Z2879⟩⟩,⟨⟨(R Z721 u77 77),Z3875,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R Z1496 u77 77),Z5472,(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨Z2448,Z6710,Z2448,Z2448⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7697,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z925,Z4996,Z925,Z925⟩,⟨Z1620,Z5765,Z1620,Z1620⟩,⟨Z2646,(R Z7019 u108 108),Z2646,Z2646⟩,⟨Z3208,Z7837,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R (R u71 (R Z352 u69 69) 71) u103 103),Z3415,(R (R u71 (R Z352 u69 69) 71) u103 103),(R (R u71 (R Z352 u69 69) 71) u103 103)⟩,⟨(R Z1143 u85 85),Z5196,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u37 Z1908 37),Z6316,(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨(R Z2800 u102 102),Z7430,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z592,Z3691,Z592,Z592⟩,⟨Z1354,Z5389,Z1354,Z1354⟩,⟨(R u37 (R u13 Z2296 13) 37),Z6524,(R u37 (R u13 Z2296 13) 37),(R u37 (R u13 Z2296 13) 37)⟩,⟨Z2899,Z7543,Z2899,Z2899⟩⟩,⟨⟨(R u8 Z785 8),Z4909,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨Z1513,Z5504,Z1513,Z1513⟩,⟨Z2476,(R Z6939 u108 108),Z2476,Z2476⟩,⟨(R Z3101 u108 108),(R Z7716 u108 108),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u91 Z973 91),Z5028,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1644,Z5844,Z1644,Z1644⟩,⟨Z2662,Z7193,Z2662,Z2662⟩,Z3267⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3292,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1036 u68 68),Z5073,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u98 Z1754 98),Z6042,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨Z2685,Z7234,Z2685,Z2685⟩⟩,⟨⟨Z459,Z3496,Z459,Z459⟩,⟨(R u8 Z1209 8),Z5333,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u121 Z2096 121),Z6366,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2843,Z7462,Z2843,Z2843⟩⟩,⟨⟨(R u13 Z675 13),Z3810,(R u13 Z675 13),(R u13 Z675 13)⟩,⟨(R u91 Z1390 91),Z5412,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2362,Z6608,Z2362,Z2362⟩,⟨(R u121 Z2936 121),Z7641,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z827 u72 72),Z4943,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1545,Z5659,Z1545,Z1545⟩,⟨Z2571,Z6976,Z2571,Z2571⟩,⟨Z3169,(R Z7780 u108 108),Z3169,Z3169⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3313,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u21 Z1099 21),Z5098,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1818,Z6086,Z1818,Z1818⟩,⟨(R u101 Z2729 101),Z7266,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z496,Z3575,Z496,Z496⟩,⟨Z1245,Z5352,Z1245,Z1245⟩,⟨Z2179,Z6461,Z2179,Z2179⟩,⟨Z2866,Z7485,Z2866,Z2866⟩⟩,⟨⟨Z709,Z3835,Z709,Z709⟩,⟨(R u91 Z1427 91),Z5447,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u111 Z2418 111),Z6666,(R u111 Z2418 111),(R u111 Z2418 111)⟩,⟨(R u57 Z2953 57),(R Z7671 u108 108),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z904,Z4964,Z904,Z904⟩,⟨Z1577,Z5737,Z1577,Z1577⟩,⟨Z2613,Z7005,Z2613,Z2613⟩,⟨Z3196,Z7807,Z3196,Z3196⟩⟩⟩,⟨⟨⟨Z247,Z3353,Z247,Z247⟩,⟨Z1115,Z5175,Z1115,Z1115⟩,⟨(R u37 Z1873 37),Z6210,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2778,Z7403,Z2778,Z2778⟩⟩,⟨⟨(R u91 Z550 91),Z3644,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1324,Z5371,Z1324,Z1324⟩,⟨Z2236,Z6498,Z2236,Z2236⟩,⟨Z2886,Z7516,Z2886,Z2886⟩⟩,⟨⟨(R u13 Z725 13),Z3888,(R u13 Z725 13),(R u13 Z725 13)⟩,⟨Z1501,Z5485,Z1501,Z1501⟩,⟨Z2452,Z6908,Z2452,Z2452⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7702,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z931,Z5005,Z931,Z931⟩,⟨Z1626,Z5775,Z1626,Z1626⟩,⟨Z2650,Z7024,Z2650,Z2650⟩,⟨Z3220,Z7842,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u8 Z367 8),Z3437,(R u8 Z367 8),(R u8 Z367 8)⟩,⟨Z1147,Z5301,Z1147,Z1147⟩,⟨(R u37 Z1915 37),(R Z6324 u108 108),(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨(R Z2805 u102 102),Z7435,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R Z614 u108 108),Z3727,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1358,Z5394,Z1358,Z1358⟩,⟨(R u111 (R u101 Z2313 101) 111),Z6532,(R u111 (R u101 Z2313 101) 111),(R u111 (R u101 Z2313 101) 111)⟩,⟨Z2903,(R Z7548 u108 108),Z2903,Z2903⟩⟩,⟨⟨(R u8 Z792 8),Z4913,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨Z1517,Z5536,Z1517,Z1517⟩,⟨Z2488,Z6944,Z2488,Z2488⟩,⟨(R u57 Z3111 57),Z7721,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u91 Z982 91),Z5033,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1648,Z5850,Z1648,Z1648⟩,⟨Z2666,Z7198,Z2666,Z2666⟩,Z3271⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3298,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1040 u68 68),Z5078,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R u98 (R Z1762 u97 97) 98),Z6054,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨Z2689,Z7239,Z2689,Z2689⟩⟩,⟨⟨Z478,Z3522,Z478,Z478⟩,⟨(R u8 Z1218 8),Z5337,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2117,Z6372,Z2117,Z2117⟩,⟨(R Z2853 u103 103),Z7467,(R Z2853 u103 103),(R Z2853 u103 103)⟩⟩,⟨⟨(R u13 Z679 13),Z3816,(R u13 Z679 13),(R u13 Z679 13)⟩,⟨Z1394,Z5416,Z1394,Z1394⟩,⟨Z2371,Z6619,Z2371,Z2371⟩,⟨(R u121 Z2940 121),Z7654,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4947,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1549,Z5691,Z1549,Z1549⟩,⟨Z2578,Z6981,Z2578,Z2578⟩,⟨Z3174,Z7786,Z3174,Z3174⟩⟩⟩,⟨⟨⟨Z88,Z3317,Z88,Z88⟩,⟨(R u21 Z1103 21),Z5125,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨Z1826,Z6094,Z1826,Z1826⟩,⟨(R u101 Z2740 101),Z7271,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z504,Z3601,Z504,Z504⟩,⟨(R Z1252 u72 72),Z5359,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2224,(R Z6466 u108 108),Z2224,Z2224⟩,⟨Z2871,Z7501,Z2871,Z2871⟩⟩,⟨⟨Z713,Z3859,Z713,Z713⟩,⟨Z1446,Z5456,Z1446,Z1446⟩,⟨(R u111 (R Z2429 u103 103) 111),Z6694,(R u111 (R Z2429 u103 103) 111),(R u111 (R Z2429 u103 103) 111)⟩,⟨(R u121 Z2975 121),Z7676,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z910,Z4979,Z910,Z910⟩,⟨(R u91 Z1586 91),Z5747,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2626,(R Z7009 u108 108),Z2626,Z2626⟩,⟨Z3200,Z7815,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z3372,(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨Z1135,Z5183,Z1135,Z1135⟩,⟨(R u37 Z1880 37),Z6296,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2783,Z7408,Z2783,Z2783⟩⟩,⟨⟨Z565,Z3661,Z565,Z565⟩,⟨Z1330,Z5378,Z1330,Z1330⟩,⟨Z2242,Z6503,Z2242,Z2242⟩,⟨Z2891,Z7521,Z2891,Z2891⟩⟩,⟨⟨(R u71 Z758 71),Z4107,(R u71 Z758 71),(R u71 Z758 71)⟩,⟨Z1505,Z5492,Z1505,Z1505⟩,⟨Z2461,Z6913,Z2461,Z2461⟩,⟨Z3069,Z7706,Z3069,Z3069⟩⟩,⟨⟨Z935,Z5014,Z935,Z935⟩,⟨Z1630,Z5783,Z1630,Z1630⟩,⟨Z2654,Z7032,Z2654,Z2654⟩,⟨(R u111 Z3245 111),Z7852,(R u111 Z3245 111),(R u111 Z3245 111)⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z371 4) 8),Z3446,(R u8 (R u4 Z371 4) 8),(R u8 (R u4 Z371 4) 8)⟩,⟨(R Z1173 u7 7),Z5316,(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨Z2011,Z6334,Z2011,Z2011⟩,⟨Z2816,Z7440,Z2816,Z2816⟩⟩,⟨⟨(R u13 Z628 13),Z3745,(R u13 Z628 13),(R u13 Z628 13)⟩,⟨(R u27 Z1377 27),Z5400,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2339,Z6578,Z2339,Z2339⟩,⟨Z2907,Z7556,Z2907,Z2907⟩⟩,⟨⟨Z800,Z4917,Z800,Z800⟩,⟨Z1521,Z5574,Z1521,Z1521⟩,⟨(R u121 Z2523 121),Z6950,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨(R u121 Z3136 121),Z7729,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u4 Z1001 4),Z5039,(R u4 Z1001 4),(R u4 Z1001 4)⟩,⟨Z1652,Z5854,Z1652,Z1652⟩,⟨Z2671,Z7203,Z2671,Z2671⟩,Z3276⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3281,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1016,Z5045,Z1016,Z1016⟩,⟨Z1657,Z5869,Z1657,Z1657⟩,⟨Z2676,Z7211,Z2676,Z2676⟩⟩,⟨⟨(R u13 (R u1 Z411 1) 13),Z3470,(R u13 (R u1 Z411 1) 13),(R u13 (R u1 Z411 1) 13)⟩,⟨(R u71 Z1194 71),Z5321,(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨Z2032,Z6344,Z2032,Z2032⟩,⟨Z2830,(R Z7454 u108 108),Z2830,Z2830⟩⟩,⟨⟨(R u13 (R Z642 u5 5) 13),Z3758,(R u13 (R Z642 u5 5) 13),(R u13 (R Z642 u5 5) 13)⟩,⟨(R u91 Z1382 91),Z5405,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2352,(R Z6601 u108 108),Z2352,Z2352⟩,⟨(R u57 Z2929 57),Z7565,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z813,Z4935,Z813,Z813⟩,⟨Z1537,Z5594,Z1537,Z1537⟩,⟨Z2541,Z6956,Z2541,Z2541⟩,⟨(R u121 Z3149 121),Z7770,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3305,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z5085,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨Z1787,Z6068,Z1787,Z1787⟩,⟨Z2696,Z7246,Z2696,Z2696⟩⟩,⟨⟨Z485,Z3545,Z485,Z485⟩,⟨Z1229,Z5342,Z1229,Z1229⟩,⟨(R u98 Z2152 98),Z6390,(R u98 Z2152 98),(R u98 Z2152 98)⟩,⟨Z2859,(R Z7473 u108 108),Z2859,Z2859⟩⟩,⟨⟨Z685,Z3824,Z685,Z685⟩,⟨(R u27 Z1404 27),Z5433,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2380 u102 102),Z6628,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨(R u121 Z2945 121),Z7663,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z872 65),Z4953,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u27 Z1559 27),Z5705,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u98 Z2584 98),Z6988,(R u98 Z2584 98),(R u98 Z2584 98)⟩,⟨Z3180,(R Z7799 u108 108),Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3326,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1108,Z5141,Z1108,Z1108⟩,⟨(R u4 Z1837 4),Z6176,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2765,(R Z7277 u108 108),Z2765,Z2765⟩⟩,⟨⟨Z510,Z3613,Z510,Z510⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5364,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2229,Z6480,Z2229,Z2229⟩,⟨Z2876,Z7508,Z2876,Z2876⟩⟩,⟨⟨(R Z718 u77 77),Z3866,(R Z718 u77 77),(R Z718 u77 77)⟩,⟨(R u21 (R u13 Z1461 13) 21),Z5468,(R u21 (R u13 Z1461 13) 21),(R u21 (R u13 Z1461 13) 21)⟩,⟨Z2435,Z6706,Z2435,Z2435⟩,⟨(R u121 Z2980 121),Z7685,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z921,Z4989,Z921,Z921⟩,⟨(R u91 Z1597 91),Z5752,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2642,Z7015,Z2642,Z2642⟩,⟨Z3205,(R Z7822 u108 108),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103),Z3380,(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103),(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103)⟩,⟨Z1140,Z5190,Z1140,Z1140⟩,⟨(R u101 Z1901 101),Z6307,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2792,Z7426,Z2792,Z2792⟩⟩,⟨⟨(R u4 Z580 4),Z3670,(R u4 Z580 4),(R u4 Z580 4)⟩,⟨Z1349,Z5385,Z1349,Z1349⟩,⟨Z2276,Z6512,Z2276,Z2276⟩,⟨Z2896,(R Z7539 u108 108),Z2896,Z2896⟩⟩,⟨⟨Z777,Z4905,Z777,Z777⟩,⟨Z1510,Z5500,Z1510,Z1510⟩,⟨(R u111 Z2470 111),Z6935,(R u111 Z2470 111),(R u111 Z2470 111)⟩,⟨Z3096,(R Z7712 u108 108),Z3096,Z3096⟩⟩,⟨⟨(R u91 Z967 91),Z5024,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1641,Z5820,Z1641,Z1641⟩,⟨Z2659,Z7188,Z2659,Z2659⟩,Z3264⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3288,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1028,Z5052,Z1028,Z1028⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5907,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2680,Z7230,Z2680,Z2680⟩⟩,⟨⟨(R u65 Z434 65),Z3489,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1203,Z5325,Z1203,Z1203⟩,⟨(R (R (R Z2060 u72 72) u102 102) u103 103),Z6356,(R (R (R Z2060 u72 72) u102 102) u103 103),(R (R (R Z2060 u72 72) u102 102) u103 103)⟩,⟨Z2837,Z7459,Z2837,Z2837⟩⟩,⟨⟨(R u13 Z672 13),Z3784,(R u13 Z672 13),(R u13 Z672 13)⟩,⟨(R u91 Z1387 91),Z5409,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2356,Z6605,Z2356,Z2356⟩,⟨(R u121 Z2933 121),Z7637,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z822,Z4940,Z822,Z822⟩,⟨Z1541,Z5635,Z1541,Z1541⟩,⟨(R Z2565 u34 34),Z6973,(R Z2565 u34 34),(R Z2565 u34 34)⟩,⟨Z3162,Z7775,Z3162,Z3162⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3310,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u21 Z1096 21),Z5090,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R (R Z1813 u97 97) u103 103),(R Z6076 u108 108),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u37 Z2703 37),Z7262,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z491,Z3566,Z491,Z491⟩,⟨Z1238,Z5349,Z1238,Z1238⟩,⟨(R Z2166 u108 108),Z6452,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨Z2863,Z7478,Z2863,Z2863⟩⟩,⟨⟨Z690,Z3829,Z690,Z690⟩,⟨(R u91 Z1424 91),Z5442,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u111 Z2412 111),Z6662,(R u111 Z2412 111),(R u111 Z2412 111)⟩,⟨(R u57 Z2950 57),(R Z7667 u108 108),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z887,Z4959,Z887,Z887⟩,⟨(R u27 Z1570 27),Z5734,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2594,Z7001,Z2594,Z2594⟩,⟨Z3193,Z7804,Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z159 4) 8),Z3341,(R u8 (R u4 Z159 4) 8),(R u8 (R u4 Z159 4) 8)⟩,⟨Z1112,Z5154,Z1112,Z1112⟩,⟨Z1850,Z6198,Z1850,Z1850⟩,⟨Z2775,Z7399,Z2775,Z2775⟩⟩,⟨⟨(R u91 Z544 91),Z3619,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5368,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2233,Z6488,Z2233,Z2233⟩,⟨Z2883,Z7513,Z2883,Z2883⟩⟩,⟨⟨(R Z722 u77 77),Z3880,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R (R Z1498 u77 77) u85 85),Z5473,(R (R Z1498 u77 77) u85 85),(R (R Z1498 u77 77) u85 85)⟩,⟨Z2449,Z6902,Z2449,Z2449⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7698 u108 108),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z926,Z4997,Z926,Z926⟩,⟨Z1621,Z5770,Z1621,Z1621⟩,⟨Z2647,(R Z7020 u108 108),Z2647,Z2647⟩,⟨Z3209,Z7839,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z364 4) 8),Z3417,(R u8 (R u4 Z364 4) 8),(R u8 (R u4 Z364 4) 8)⟩,⟨(R Z1144 u85 85),Z5256,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u37 Z1909 37),Z6318,(R u37 Z1909 37),(R u37 Z1909 37)⟩,⟨(R Z2802 u102 102),Z7431,(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨Z603,Z3694,Z603,Z603⟩,⟨Z1355,Z5390,Z1355,Z1355⟩,⟨(R u111 (R u101 Z2304 101) 111),Z6526,(R u111 (R u101 Z2304 101) 111),(R u111 (R u101 Z2304 101) 111)⟩,⟨Z2900,Z7544,Z2900,Z2900⟩⟩,⟨⟨(R u8 Z786 8),Z4910,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨Z1514,Z5506,Z1514,Z1514⟩,⟨Z2477,Z6940,Z2477,Z2477⟩,⟨(R Z3102 u108 108),(R Z7717 u108 108),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u91 Z977 91),Z5029,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1645,Z5847,Z1645,Z1645⟩,⟨Z2663,Z7194,Z2663,Z2663⟩,Z3268⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3294,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1037,Z5075,Z1037,Z1037⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),Z6043,(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,⟨Z2686,Z7235,Z2686,Z2686⟩⟩,⟨⟨Z462,Z3517,Z462,Z462⟩,⟨(R u8 Z1211 8),Z5334,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u121 Z2100 121),Z6369,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2845,Z7464,Z2845,Z2845⟩⟩,⟨⟨(R u13 Z676 13),Z3811,(R u13 Z676 13),(R u13 Z676 13)⟩,⟨(R u91 Z1391 91),Z5413,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2365,Z6614,Z2365,Z2365⟩,⟨(R u121 Z2937 121),Z7642,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z828 u72 72),Z4944,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1546,Z5661,Z1546,Z1546⟩,⟨(R u98 Z2573 98),Z6978,(R u98 Z2573 98),(R u98 Z2573 98)⟩,⟨Z3171,Z7783,Z3171,Z3171⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3314,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u21 Z1100 21),Z5100,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z1823,Z6088,Z1823,Z1823⟩,⟨(R u101 Z2732 101),Z7268,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z498,Z3579,Z498,Z498⟩,⟨(R Z1248 u72 72),Z5353,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u111 Z2207 111),Z6462,(R u111 Z2207 111),(R u111 Z2207 111)⟩,⟨Z2867,Z7486,Z2867,Z2867⟩⟩,⟨⟨Z710,Z3841,Z710,Z710⟩,⟨(R u91 Z1428 91),Z5450,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u111 Z2421 111),Z6668,(R u111 Z2421 111),(R u111 Z2421 111)⟩,⟨(R u57 Z2956 57),(R Z7672 u108 108),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z906,Z4965,Z906,Z906⟩,⟨(R u91 Z1580 91),Z5741,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2616,Z7006,Z2616,Z2616⟩,⟨Z3197,Z7812,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3355,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨Z1132,Z5177,Z1132,Z1132⟩,⟨(R u37 Z1875 37),Z6222,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2779,(R Z7404 u108 108),Z2779,Z2779⟩⟩,⟨⟨(R u91 Z554 91),Z3645,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1325,Z5372,Z1325,Z1325⟩,⟨Z2239,Z6500,Z2239,Z2239⟩,⟨Z2887,Z7518,Z2887,Z2887⟩⟩,⟨⟨(R u13 Z727 13),Z3892,(R u13 Z727 13),(R u13 Z727 13)⟩,⟨Z1502,Z5488,Z1502,Z1502⟩,⟨Z2454,Z6909,Z2454,Z2454⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7703,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z932,Z5008,Z932,Z932⟩,⟨Z1627,Z5776,Z1627,Z1627⟩,⟨Z2651,Z7025,Z2651,Z2651⟩,⟨(R Z3234 u47 47),Z7849,(R Z3234 u47 47),(R Z3234 u47 47)⟩⟩⟩,⟨⟨⟨(R u8 Z368 8),Z3441,(R u8 Z368 8),(R u8 Z368 8)⟩,⟨Z1148,Z5313,Z1148,Z1148⟩,⟨(R u37 Z1959 37),Z6325,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2806,Z7436,Z2806,Z2806⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),Z3729,(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨(R u27 Z1363 27),Z5397,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u111 (R u101 Z2316 101) 111),Z6570,(R u111 (R u101 Z2316 101) 111),(R u111 (R u101 Z2316 101) 111)⟩,⟨Z2904,Z7553,Z2904,Z2904⟩⟩,⟨⟨(R u8 Z794 8),Z4914,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨Z1518,Z5539,Z1518,Z1518⟩,⟨(R u57 Z2490 57),Z6945,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R u57 Z3112 57),Z7722,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z985,Z5036,Z985,Z985⟩,⟨Z1649,Z5851,Z1649,Z1649⟩,⟨Z2667,Z7199,Z2667,Z2667⟩,Z3273⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3299,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1041 u68 68),Z5081,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),Z6056,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨Z2690,Z7240,Z2690,Z2690⟩⟩,⟨⟨Z480,Z3524,Z480,Z480⟩,⟨(R u8 Z1220 8),Z5338,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2129,(R Z6374 u108 108),Z2129,Z2129⟩,⟨(R Z2855 u103 103),(R Z7468 u108 108),(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨(R u13 Z680 13),Z3817,(R u13 Z680 13),(R u13 Z680 13)⟩,⟨(R u27 Z1395 27),Z5417,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2374,Z6620,Z2374,Z2374⟩,⟨(R u121 Z2941 121),Z7656,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4948,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1550,Z5696,Z1550,Z1550⟩,⟨(R u98 Z2579 98),Z6983,(R u98 Z2579 98),(R u98 Z2579 98)⟩,⟨Z3176,Z7791,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3319,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u21 Z1104 21),Z5127,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u4 Z1827 4),Z6096,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2748 u85 85),(R Z7272 u108 108),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z506,Z3602,Z506,Z506⟩,⟨(R Z1253 u72 72),Z5360,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2225,(R Z6468 u108 108),Z2225,Z2225⟩,⟨Z2872,Z7503,Z2872,Z2872⟩⟩,⟨⟨Z714,Z3860,Z714,Z714⟩,⟨Z1447,Z5460,Z1447,Z1447⟩,⟨(R u111 (R Z2430 u103 103) 111),Z6698,(R u111 (R Z2430 u103 103) 111),(R u111 (R Z2430 u103 103) 111)⟩,⟨(R u121 Z2976 121),Z7677,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z913,Z4981,Z913,Z913⟩,⟨(R u91 Z1590 91),Z5748,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2627,Z7010,Z2627,Z2627⟩,⟨Z3201,Z7816,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z3373,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨Z1136,Z5184,Z1136,Z1136⟩,⟨(R u37 Z1882 37),Z6302,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2784,Z7409,Z2784,Z2784⟩⟩,⟨⟨(R u4 Z567 4),Z3663,(R u4 Z567 4),(R u4 Z567 4)⟩,⟨Z1344,Z5379,Z1344,Z1344⟩,⟨Z2243,Z6504,Z2243,Z2243⟩,⟨Z2892,Z7531,Z2892,Z2892⟩⟩,⟨⟨(R u111 (R u71 Z759 71) 111),Z4139,(R u111 (R u71 Z759 71) 111),(R u111 (R u71 Z759 71) 111)⟩,⟨Z1506,Z5494,Z1506,Z1506⟩,⟨(R u111 Z2463 111),Z6914,(R u111 Z2463 111),(R u111 Z2463 111)⟩,⟨Z3073,Z7708,Z3073,Z3073⟩⟩,⟨⟨(R u27 Z941 27),Z5016,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1631,Z5786,Z1631,Z1631⟩,⟨Z2655,Z7033,Z2655,Z2655⟩,(R u111 Z3247 111)⟩⟩,⟨⟨⟨(R u8 (R u4 Z372 4) 8),Z3447,(R u8 (R u4 Z372 4) 8),(R u8 (R u4 Z372 4) 8)⟩,⟨(R u71 Z1180 71),Z5317,(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨(R u8 Z2020 8),Z6336,(R u8 Z2020 8),(R u8 Z2020 8)⟩,⟨Z2823,Z7441,Z2823,Z2823⟩⟩,⟨⟨(R u13 Z631 13),Z3746,(R u13 Z631 13),(R u13 Z631 13)⟩,⟨(R u91 Z1378 91),Z5401,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2341,Z6586,Z2341,Z2341⟩,⟨Z2908,Z7561,Z2908,Z2908⟩⟩,⟨⟨Z806,Z4918,Z806,Z806⟩,⟨Z1522,Z5576,Z1522,Z1522⟩,⟨(R u121 Z2525 121),Z6951,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨(R u121 Z3137 121),Z7730,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z1002,Z5040,Z1002,Z1002⟩,⟨Z1653,Z5857,Z1653,Z1653⟩,⟨Z2672,Z7204,Z2672,Z2672⟩,Z3277⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3282,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1019,Z5047,Z1019,Z1019⟩,⟨Z1658,Z5870,Z1658,Z1658⟩,⟨Z2677,Z7213,Z2677,Z2677⟩⟩,⟨⟨(R u1 Z415 1),Z3472,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1196 u85 85),Z5322,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2054,Z6346,Z2054,Z2054⟩,⟨Z2833,Z7455,Z2833,Z2833⟩⟩,⟨⟨(R u13 (R Z643 u5 5) 13),Z3760,(R u13 (R Z643 u5 5) 13),(R u13 (R Z643 u5 5) 13)⟩,⟨(R u91 Z1383 91),Z5406,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2353,(R Z6602 u108 108),Z2353,Z2353⟩,⟨(R u121 Z2930 121),Z7634,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z815,Z4937,Z815,Z815⟩,⟨Z1538,Z5596,Z1538,Z1538⟩,⟨Z2548,Z6957,Z2548,Z2548⟩,⟨(R u121 Z3150 121),Z7772,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3307,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z5086,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨Z1788,Z6070,Z1788,Z1788⟩,⟨Z2697,Z7247,Z2697,Z2697⟩⟩,⟨⟨Z486,Z3547,Z486,Z486⟩,⟨Z1231,Z5345,Z1231,Z1231⟩,⟨(R u98 Z2160 98),Z6394,(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨Z2860,Z7475,Z2860,Z2860⟩⟩,⟨⟨Z687,Z3825,Z687,Z687⟩,⟨(R u91 Z1421 91),Z5436,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2381 u102 102),(R Z6642 u108 108),(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z2946,Z7664,Z2946,Z2946⟩⟩,⟨⟨(R Z878 u85 85),Z4956,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u27 Z1560 27),Z5707,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u98 Z2586 98),Z6989,(R u98 Z2586 98),(R u98 Z2586 98)⟩,⟨Z3181,(R Z7800 u108 108),Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z147 4) 8),Z3327,(R u8 (R u4 Z147 4) 8),(R u8 (R u4 Z147 4) 8)⟩,⟨Z1109,Z5144,Z1109,Z1109⟩,⟨(R u4 Z1838 4),Z6186,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2767,Z7280,Z2767,Z2767⟩⟩,⟨⟨Z511,Z3614,Z511,Z511⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5365,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2230,Z6482,Z2230,Z2230⟩,⟨Z2877,Z7509,Z2877,Z2877⟩⟩,⟨⟨(R Z719 u77 77),Z3868,(R Z719 u77 77),(R Z719 u77 77)⟩,⟨(R (R Z1494 u77 77) u85 85),Z5470,(R (R Z1494 u77 77) u85 85),(R (R Z1494 u77 77) u85 85)⟩,⟨Z2446,Z6707,Z2446,Z2446⟩,⟨(R u121 Z2981 121),Z7686,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z922,Z4991,Z922,Z922⟩,⟨(R u91 Z1598 91),Z5761,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2644,(R Z7016 u108 108),Z2644,Z2644⟩,⟨Z3206,(R Z7827 u108 108),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103),Z3412,(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103),(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103)⟩,⟨Z1141,Z5191,Z1141,Z1141⟩,⟨(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),Z6308,(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103)⟩,⟨Z2794,(R Z7427 u108 108),Z2794,Z2794⟩⟩,⟨⟨(R u4 Z583 4),Z3689,(R u4 Z583 4),(R u4 Z583 4)⟩,⟨Z1350,Z5386,Z1350,Z1350⟩,⟨(R u37 (R u13 Z2285 13) 37),Z6518,(R u37 (R u13 Z2285 13) 37),(R u37 (R u13 Z2285 13) 37)⟩,⟨Z2897,Z7540,Z2897,Z2897⟩⟩,⟨⟨(R u8 Z782 8),Z4906,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨Z1511,Z5502,Z1511,Z1511⟩,⟨(R u111 Z2471 111),Z6937,(R u111 Z2471 111),(R u111 Z2471 111)⟩,⟨(R Z3099 u108 108),(R Z7714 u108 108),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u91 Z970 91),Z5025,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1642,Z5828,Z1642,Z1642⟩,⟨Z2660,Z7190,Z2660,Z2660⟩,Z3265⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3290,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1030,Z5053,Z1030,Z1030⟩,⟨(R u98 Z1752 98),Z6034,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2683,(R Z7231 u108 108),Z2683,Z2683⟩⟩,⟨⟨(R u65 Z441 65),Z3491,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u8 Z1204 8),Z5326,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R (R (R Z2061 u72 72) u102 102) u103 103),Z6358,(R (R (R Z2061 u72 72) u102 102) u103 103),(R (R (R Z2061 u72 72) u102 102) u103 103)⟩,⟨Z2839,Z7460,Z2839,Z2839⟩⟩,⟨⟨(R u13 Z673 13),Z3794,(R u13 Z673 13),(R u13 Z673 13)⟩,⟨(R u91 Z1388 91),Z5410,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2359,Z6606,Z2359,Z2359⟩,⟨(R u121 Z2934 121),Z7639,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z824 u72 72),Z4941,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1543,Z5636,Z1543,Z1543⟩,⟨Z2568,Z6974,Z2568,Z2568⟩,⟨Z3167,(R Z7776 u108 108),Z3167,Z3167⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3311,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u21 Z1097 21),Z5091,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R (R Z1814 u97 97) u103 103),Z6078,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7263,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨Z492,Z3572,Z492,Z492⟩,⟨Z1240,Z5350,Z1240,Z1240⟩,⟨Z2170,Z6458,Z2170,Z2170⟩,⟨Z2864,Z7483,Z2864,Z2864⟩⟩,⟨⟨Z691,Z3830,Z691,Z691⟩,⟨(R u91 Z1425 91),Z5443,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u111 Z2414 111),Z6663,(R u111 Z2414 111),(R u111 Z2414 111)⟩,⟨(R u57 Z2951 57),(R Z7669 u108 108),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z898,Z4962,Z898,Z898⟩,⟨(R u27 Z1571 27),Z5735,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2600,(R Z7002 u108 108),Z2600,Z2600⟩,⟨Z3194,Z7805,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z160 4) 8),Z3351,(R u8 (R u4 Z160 4) 8),(R u8 (R u4 Z160 4) 8)⟩,⟨Z1113,Z5161,Z1113,Z1113⟩,⟨(R u98 Z1856 98),Z6202,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨Z2776,Z7400,Z2776,Z2776⟩⟩,⟨⟨(R u91 Z546 91),Z3620,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1307,Z5369,Z1307,Z1307⟩,⟨Z2234,Z6490,Z2234,Z2234⟩,⟨Z2884,Z7514,Z2884,Z2884⟩⟩,⟨⟨Z723,Z3881,Z723,Z723⟩,⟨(R (R Z1499 u77 77) u85 85),Z5474,(R (R Z1499 u77 77) u85 85),(R (R Z1499 u77 77) u85 85)⟩,⟨Z2450,Z6905,Z2450,Z2450⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7699,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z927,Z4998,Z927,Z927⟩,⟨Z1622,Z5771,Z1622,Z1622⟩,⟨Z2648,(R Z7021 u108 108),Z2648,Z2648⟩,⟨Z3210,Z7840,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z365 4) 8),Z3418,(R u8 (R u4 Z365 4) 8),(R u8 (R u4 Z365 4) 8)⟩,⟨(R Z1145 u85 85),Z5264,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u37 Z1913 37),Z6320,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨(R Z2803 u102 102),Z7432,(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨(R Z612 u68 68),Z3725,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨Z1356,Z5392,Z1356,Z1356⟩,⟨(R u101 Z2307 101),Z6528,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z2901,Z7545,Z2901,Z2901⟩⟩,⟨⟨Z787,Z4911,Z787,Z787⟩,⟨Z1515,Z5530,Z1515,Z1515⟩,⟨Z2481,Z6942,Z2481,Z2481⟩,⟨(R Z3103 u108 108),Z7719,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u91 Z979 91),Z5031,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1646,Z5848,Z1646,Z1646⟩,⟨Z2664,(R Z7195 u108 108),Z2664,Z2664⟩,Z3269⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3295,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1038 u68 68),Z5076,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),Z6044,(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,⟨Z2687,Z7236,Z2687,Z2687⟩⟩,⟨⟨Z471,Z3519,Z471,Z471⟩,⟨Z1212,Z5335,Z1212,Z1212⟩,⟨(R u121 Z2106 121),Z6370,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2847,Z7465,Z2847,Z2847⟩⟩,⟨⟨(R u13 Z677 13),Z3813,(R u13 Z677 13),(R u13 Z677 13)⟩,⟨(R u91 Z1392 91),Z5414,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2367,Z6617,Z2367,Z2367⟩,⟨(R u121 Z2938 121),Z7652,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z829 u72 72),Z4945,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1547,Z5670,Z1547,Z1547⟩,⟨Z2574,Z6979,Z2574,Z2574⟩,⟨Z3172,Z7784,Z3172,Z3172⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3315,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u21 Z1101 21),Z5115,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1824,Z6090,Z1824,Z1824⟩,⟨(R u101 Z2734 101),Z7269,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z499,Z3598,Z499,Z499⟩,⟨(R Z1250 u72 72),Z5356,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u111 Z2214 111),Z6463,(R u111 Z2214 111),(R u111 Z2214 111)⟩,⟨Z2868,Z7487,Z2868,Z2868⟩⟩,⟨⟨Z711,Z3854,Z711,Z711⟩,⟨(R u91 Z1429 91),Z5452,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u111 Z2424 111),Z6670,(R u111 Z2424 111),(R u111 Z2424 111)⟩,⟨(R u121 Z2973 121),Z7674,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z907,Z4966,Z907,Z907⟩,⟨(R u91 Z1584 91),Z5744,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2621,Z7007,Z2621,Z2621⟩,⟨Z3198,Z7813,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z3357,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1133,Z5179,Z1133,Z1133⟩,⟨(R u37 Z1876 37),Z6230,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2780,Z7405,Z2780,Z2780⟩⟩,⟨⟨(R u91 Z557 91),Z3649,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1328,Z5376,Z1328,Z1328⟩,⟨Z2240,Z6501,Z2240,Z2240⟩,⟨Z2888,Z7519,Z2888,Z2888⟩⟩,⟨⟨(R (R Z749 u7 7) u47 47),Z4075,(R (R Z749 u7 7) u47 47),(R (R Z749 u7 7) u47 47)⟩,⟨Z1503,Z5489,Z1503,Z1503⟩,⟨(R Z2458 u47 47),(R Z6910 u108 108),(R Z2458 u47 47),(R Z2458 u47 47)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7704,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z933,Z5010,Z933,Z933⟩,⟨Z1628,Z5779,Z1628,Z1628⟩,⟨Z2652,Z7026,Z2652,Z2652⟩,⟨(R Z3236 u47 47),Z7850,(R Z3236 u47 47),(R Z3236 u47 47)⟩⟩⟩,⟨⟨⟨(R u8 Z369 8),Z3443,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u21 Z1152 21),Z5314,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u37 Z1961 37),Z6326,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2811,(R Z7437 u108 108),Z2811,Z2811⟩⟩,⟨⟨(R (R Z616 u68 68) u108 108),Z3742,(R (R Z616 u68 68) u108 108),(R (R Z616 u68 68) u108 108)⟩,⟨(R u27 Z1365 27),Z5398,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2329,Z6572,Z2329,Z2329⟩,⟨Z2905,Z7554,Z2905,Z2905⟩⟩,⟨⟨Z796,Z4915,Z796,Z796⟩,⟨Z1519,Z5540,Z1519,Z1519⟩,⟨(R u121 Z2516 121),Z6947,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨(R u57 Z3118 57),Z7727,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z989,Z5037,Z989,Z989⟩,⟨Z1650,Z5852,Z1650,Z1650⟩,⟨Z2668,Z7200,Z2668,Z2668⟩,Z3274⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3301,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u21 Z1047 21),Z5082,(R u21 Z1047 21),(R u21 Z1047 21)⟩,⟨Z1765,Z6058,Z1765,Z1765⟩,⟨Z2692,(R Z7241 u108 108),Z2692,Z2692⟩⟩,⟨⟨Z481,Z3525,Z481,Z481⟩,⟨(R u8 Z1221 8),Z5339,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2130,Z6378,Z2130,Z2130⟩,⟨(R Z2856 u103 103),(R Z7470 u108 108),(R Z2856 u103 103),(R Z2856 u103 103)⟩⟩,⟨⟨(R u13 Z681 13),Z3820,(R u13 Z681 13),(R u13 Z681 13)⟩,⟨(R u27 Z1398 27),Z5424,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2376 u102 102),Z6622,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R u121 Z2942 121),Z7659,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4949,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1551,Z5699,Z1551,Z1551⟩,⟨Z2580,Z6984,Z2580,Z2580⟩,⟨Z3177,Z7794,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3321,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u21 Z1105 21),Z5131,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u4 Z1828 4),Z6098,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2753,(R Z7274 u108 108),Z2753,Z2753⟩⟩,⟨⟨Z507,Z3603,Z507,Z507⟩,⟨Z1254,Z5361,Z1254,Z1254⟩,⟨Z2226,Z6470,Z2226,Z2226⟩,⟨Z2873,Z7504,Z2873,Z2873⟩⟩,⟨⟨Z715,Z3861,Z715,Z715⟩,⟨(R u21 Z1449 21),Z5461,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R u111 (R Z2432 u103 103) 111),Z6700,(R u111 (R Z2432 u103 103) 111),(R u111 (R Z2432 u103 103) 111)⟩,⟨(R u121 Z2977 121),Z7682,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z914,Z4984,Z914,Z914⟩,⟨(R u91 Z1591 91),Z5749,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2630,Z7012,Z2630,Z2630⟩,⟨Z3202,Z7817,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),Z3375,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨Z1137,Z5187,Z1137,Z1137⟩,⟨(R u37 Z1883 37),Z6304,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2786,Z7410,Z2786,Z2786⟩⟩,⟨⟨(R u4 Z574 4),Z3665,(R u4 Z574 4),(R u4 Z574 4)⟩,⟨Z1345,Z5380,Z1345,Z1345⟩,⟨Z2245,(R Z6506 u108 108),Z2245,Z2245⟩,⟨Z2893,Z7533,Z2893,Z2893⟩⟩,⟨⟨(R u111 Z760 111),Z4271,(R u111 Z760 111),(R u111 Z760 111)⟩,⟨Z1507,Z5496,Z1507,Z1507⟩,⟨(R u111 Z2464 111),Z6915,(R u111 Z2464 111),(R u111 Z2464 111)⟩,⟨Z3074,Z7709,Z3074,Z3074⟩⟩,⟨⟨(R u27 Z945 27),Z5018,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1632,Z5789,Z1632,Z1632⟩,⟨Z2656,Z7034,Z2656,Z2656⟩,(R u111 Z3251 111)⟩⟩,⟨⟨⟨(R u8 Z373 8),Z3449,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨(R u71 Z1182 71),Z5318,(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨(R u8 Z2021 8),Z6338,(R u8 Z2021 8),(R u8 Z2021 8)⟩,⟨Z2824,Z7442,Z2824,Z2824⟩⟩,⟨⟨(R u13 Z637 13),Z3747,(R u13 Z637 13),(R u13 Z637 13)⟩,⟨(R u91 Z1379 91),Z5402,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2345,Z6590,Z2345,Z2345⟩,⟨Z2909,Z7562,Z2909,Z2909⟩⟩,⟨⟨Z807,Z4919,Z807,Z807⟩,⟨Z1524,Z5587,Z1524,Z1524⟩,⟨(R u121 Z2529 121),(R Z6952 u108 108),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨(R u121 Z3142 121),Z7731,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u4 Z1003 4),Z5042,(R u4 Z1003 4),(R u4 Z1003 4)⟩,⟨Z1654,Z5858,Z1654,Z1654⟩,⟨Z2673,Z7207,Z2673,Z2673⟩,Z3278⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35227 ok35227)
