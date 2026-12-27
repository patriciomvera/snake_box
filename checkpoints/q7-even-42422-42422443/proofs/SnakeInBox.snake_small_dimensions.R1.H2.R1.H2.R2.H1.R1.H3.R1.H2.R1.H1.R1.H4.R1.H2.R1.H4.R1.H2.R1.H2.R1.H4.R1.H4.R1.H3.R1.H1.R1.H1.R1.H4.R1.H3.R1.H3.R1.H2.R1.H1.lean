import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1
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
private def s38556 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326221) (lf 8781641074365243818044) (lf 57349)) (node (lf 1859747) (lf 900827140743299136) (lf 1859747) (lf 1859747)) (node (lf 95509714830349899919687724) (lf 8486340030305348829214) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 70925010329633) (lf 7231916385199915925512) (lf 70925010329633) (lf 70925010329633))) (node (node (lf 1155085) (lf 3342661) (lf 1155085) (lf 1155085)) (node (lf 11879653513) (lf 1134992877669023772) (lf 11879653513) (lf 11879653513)) (node (lf 106115288670369) (lf 8412616119798322495546) (lf 106115288670369) (lf 106115288670369)) (node (lf 16175112361) (lf 8117459182130410602508) (lf 16175112361) (lf 16175112361))) (node (node (lf 10330428900450345598984) (lf 3473789) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 11215908654132681343016) (lf 6346382606463792283672) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 778321) (lf 806229005090111500) (lf 778321) (lf 778321)) (node (lf 958547) (lf 1062958370958917646) (lf 958547) (lf 958547))) (node (node (lf 18144022421519) (lf 1135014319085289502) (lf 18144022421519) (lf 18144022421519)) (node (lf 1466519) (lf 7379481341585722294300) (lf 1466519) (lf 1466519)) (node (lf 16711852185) (lf 882808889044140092) (lf 16711852185) (lf 16711852185)) (node (lf 17114816699) (lf 6936768495413189017636) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 1597603) (lf 3440927) (lf 999907975236288582) (lf 1597603)) (node (lf 99517413531813) (lf 1117002671837872200) (lf 99517413531813) (lf 99517413531813)) (node (lf 139101174472885) (lf 8265096200508301541416) (lf 139101174472885) (lf 139101174472885)) (node (lf 8634112179769926238370) (lf 990866690986868744) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 97316510998665) (lf 3408215) (lf 97316510998665) (lf 97316510998665)) (node (lf 33538393350157) (lf 954857688666898476) (lf 33538393350157) (lf 33538393350157)) (node (lf 1459221260487139332) (lf 1144046259633373248) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 16846266603) (lf 891797393312530446) (lf 16846266603) (lf 16846266603))) (node (node (lf 1269787) (lf 116561319952468) (lf 1269787) (lf 1269787)) (node (lf 106114751766673) (lf 6862972505321892069400) (lf 106114751766673) (lf 106114751766673)) (node (lf 1744981) (lf 98418102239246) (lf 1744981) (lf 1744981)) (node (lf 1859763) (lf 130850474541070) (lf 1859763) (lf 1859763))) (node (node (lf 999903581619609754) (lf 878300894926897196) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 3825541145) (lf 8264979100320919928860) (lf 3825541145) (lf 3825541145)) (node (lf 16846151899) (lf 135804584968272) (lf 16846151899) (lf 16846151899)) (node (lf 139104664527037) (lf 891802891542118436) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1351813) (lf 3326257) (lf 999920072146010204) (lf 1351813)) (node (lf 11745435815) (lf 1144031966183538774) (lf 11745435815) (lf 11745435815)) (node (lf 4362592303) (lf 8265096202707324796972) (lf 4362592303) (lf 4362592303)) (node (lf 15906676901) (lf 7231817308207136849932) (lf 15906676901) (lf 15906676901))) (node (node (lf 12147957907) (lf 3391845) (lf 12147957907) (lf 12147957907)) (node (lf 15906218125) (lf 900825488254632000) (lf 15906218125) (lf 15906218125)) (node (lf 1646665) (lf 9298185950421209350228) (lf 1646665) (lf 1646665)) (node (lf 132507057823917) (lf 846766893925957646) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 51129237069837) (lf 900827138058944536) (lf 51129237069837) (lf 51129237069837)) (node (lf 417811) (lf 1135039057694261272) (lf 417811) (lf 417811)) (node (lf 16443416773) (lf 8590909454) (lf 16443416773) (lf 16443416773)) (node (lf 16712114357) (lf 8707745992987516633114) (lf 16712114357) (lf 16712114357))) (node (node (lf 10625756967207516209176) (lf 954870335063883822) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 94905178124558541550665754) (lf 8265105201110486532124) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123709890863261) (lf 7305541231908302716936) (lf 123709890863261) (lf 123709890863261)) (node (lf 140203773386943) (lf 882802289357127728) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 9740061028098481635332) (lf 3473723) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 10920724715757726105608) (lf 136355549569144) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 17114325151) (lf 7084387492795500675124) (lf 17114325151) (lf 17114325151)) (node (lf 16040911047) (lf 8117306059743079727116) (lf 16040911047) (lf 16040911047))) (node (node (lf 5838725143) (lf 3391859) (lf 5838725143) (lf 5838725143)) (node (lf 61026184060943) (lf 1144030863249358932) (lf 61026184060943) (lf 61026184060943)) (node (lf 1646729) (lf 1112473779482869768) (lf 1646729) (lf 1646729)) (node (lf 140203907735727) (lf 882808885621522446) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 121506572230797) (lf 963877533110681628) (lf 121506572230797) (lf 121506572230797)) (node (lf 134702859460773) (lf 7822176177757792567324) (lf 134702859460773) (lf 134702859460773)) (node (lf 9076798001593970114710) (lf 806241101328810020) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2039929) (lf 8117414157129253093408) (lf 2039929) (lf 2039929))) (node (node (lf 123708011454621) (lf 1035935128759353396) (lf 123708011454621) (lf 123708011454621)) (node (lf 33539064504365) (lf 9372080982320913285148) (lf 33539064504365) (lf 33539064504365)) (node (lf 140202833862871) (lf 6051225685288554807304) (lf 140202833862871) (lf 140202833862871)) (node (lf 14167680481138641207360) (lf 8781641067768174051376) (lf 14167680481138641207360) (lf 14167680481138641207360))))) (node (node (node (node (lf 286727) (lf 3408153) (lf 8781541999571487998020) (lf 286727)) (node (lf 55528357437477) (lf 1026927930309902400) (lf 55528357437477) (lf 55528357437477)) (node (lf 106115557187765) (lf 9371846796239801221150) (lf 106115557187765) (lf 106115557187765)) (node (lf 70925010214945) (lf 8707655911099364409352) (lf 70925010214945) (lf 70925010214945))) (node (node (lf 1206988891270258692) (lf 3457353) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 12550791341) (lf 1008893187614048286) (lf 12550791341) (lf 12550791341)) (node (lf 869299194305052832) (lf 9150593969139103825978) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 16712081609) (lf 999876089399083020) (lf 16712081609) (lf 16712081609))) (node (node (lf 1253527) (lf 3211649) (lf 1253527) (lf 1253527)) (node (lf 97318524526761) (lf 8264843990133075312664) (lf 97318524526761) (lf 97318524526761)) (node (lf 909383) (lf 1112492471449255948) (lf 909383) (lf 909383)) (node (lf 1007667) (lf 122052099571726) (lf 1007667) (lf 1007667))) (node (node (lf 86441664369572614550798358) (lf 878304193193394216) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1368215) (lf 9297942725255005323292) (lf 1368215) (lf 1368215)) (node (lf 16711753881) (lf 1112510066856788028) (lf 16711753881) (lf 16711753881)) (node (lf 70926889607277) (lf 8117360116132747804708) (lf 70926889607277) (lf 70926889607277)))) (node (node (node (lf 2483101701) (lf 3326241) (lf 8707854103567829532742) (lf 2483101701)) (node (lf 125906229436549) (lf 1008922877850550356) (lf 125906229436549) (lf 125906229436549)) (node (lf 103915996946589) (lf 7084360466799689891884) (lf 103915996946589) (lf 103915996946589)) (node (lf 13134604257418382426180) (lf 74775381278728) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 87970662154376) (lf 3539287) (lf 87970662154376) (lf 87970662154376)) (node (lf 59927477723173) (lf 131952939237420) (lf 59927477723173) (lf 59927477723173)) (node (lf 8412634141899923931268) (lf 8486511190180933402696) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1958123) (lf 1071941381091704846) (lf 1958123) (lf 1958123))) (node (node (lf 102815008792731) (lf 126456924602470) (lf 102815008792731) (lf 102815008792731)) (node (lf 132504104607913) (lf 7379535382582227583000) (lf 132504104607913) (lf 132504104607913)) (node (lf 1531274456545771588) (lf 108863664209934) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 8121131109) (lf 720660608143589402) (lf 8121131109) (lf 8121131109))) (node (node (lf 18144022470681) (lf 954870334929666092) (lf 18144022470681) (lf 18144022470681)) (node (lf 12416622761) (lf 9150422815860589019164) (lf 12416622761) (lf 12416622761)) (node (lf 1810525) (lf 130853897093200) (lf 1810525) (lf 1810525)) (node (lf 1139548161054703804) (lf 8781541981979301953572) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1006706695) (lf 3473717) (lf 1006706695) (lf 1006706695)) (node (lf 15503515811) (lf 1117015865977405536) (lf 15503515811) (lf 15503515811)) (node (lf 4228341791) (lf 9371909854331165917228) (lf 4228341791) (lf 4228341791)) (node (lf 134706081079493) (lf 8191048000041778364428) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 12147957893) (lf 3408231) (lf 12147957893) (lf 12147957893)) (node (lf 103915728511117) (lf 1135012668878323776) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535120437257) (lf 9298185957018279116896) (lf 44535120437257) (lf 44535120437257)) (node (lf 130307497500845) (lf 999889283538255886) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 51131384602653) (lf 131954482806808) (lf 51131384602653) (lf 51131384602653)) (node (lf 1466515) (lf 6862900449926877265948) (lf 1466515) (lf 1466515)) (node (lf 14832804037) (lf 1112510064575086618) (lf 14832804037) (lf 14832804037)) (node (lf 16443547861) (lf 1062934181703188506) (lf 16443547861) (lf 16443547861))) (node (node (lf 123705863954589) (lf 1035935128356700206) (lf 123705863954589) (lf 123705863954589)) (node (lf 12685107355) (lf 9150593952646429409308) (lf 12685107355) (lf 12685107355)) (node (lf 8265136760400524181660) (lf 720650709317566472) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 1148553160883421374) (lf 891809488611885104) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 9740205152083657170948) (lf 3309885) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 11342766245) (lf 1144050657881211000) (lf 11342766245) (lf 11342766245)) (node (lf 35738221944865) (lf 8412553066105004310580) (lf 35738221944865) (lf 35738221944865)) (node (lf 131407143297191) (lf 792710505600253964) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10671546515) (lf 3408249) (lf 10671546515) (lf 10671546515)) (node (lf 12819243183) (lf 1117015862554853472) (lf 12819243183) (lf 12819243183)) (node (lf 1794243) (lf 1112485874110955528) (lf 1794243) (lf 1794243)) (node (lf 1080995317913796782) (lf 999902477677985806) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 103914654638221) (lf 1116999920441557020) (lf 103914654638221) (lf 103914654638221)) (node (lf 516153) (lf 6641602571436743295004) (lf 516153) (lf 516153)) (node (lf 14430150809) (lf 135800692539428) (lf 14430150809) (lf 14430150809)) (node (lf 2040053) (lf 8117450185926272122912) (lf 2040053) (lf 2040053))) (node (node (lf 123708011454609) (lf 1144021519816441908) (lf 123708011454609) (lf 123708011454609)) (node (lf 68723570860077) (lf 8412490003615593103390) (lf 68723570860077) (lf 68723570860077)) (node (lf 140202699579551) (lf 7231844327605877866504) (lf 140202699579551) (lf 140202699579551)) (node (lf 3514795) (lf 1062946277673500720) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204357) (lf 3522841) (lf 1071964470836330564) (lf 1204357)) (node (lf 88255274414894044227608610) (lf 1135014321366990912) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 103916399665325) (lf 1135039058096914462) (lf 103916399665325) (lf 103916399665325)) (node (lf 123710025212065) (lf 7305793433487435923464) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 774704907479523460) (lf 3244369) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 128654538801314) (lf 1134993977180651550) (lf 128654538801314) (lf 128654538801314)) (node (lf 1630403) (lf 9298194943326812946490) (lf 1630403) (lf 1630403)) (node (lf 1117024664420122824) (lf 8191345237617185357836) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 1319065) (lf 107212988088350) (lf 1319065) (lf 1319065)) (node (lf 97318524493969) (lf 9297861658262689251352) (lf 97318524493969) (lf 97318524493969)) (node (lf 909327) (lf 1112510063635562508) (lf 909327) (lf 909327)) (node (lf 2056437) (lf 999920069864292366) (lf 2056437) (lf 2056437))) (node (node (lf 122606352326811) (lf 963877533915988008) (lf 122606352326811) (lf 122606352326811)) (node (lf 1515577) (lf 8412526031313100505116) (lf 1515577) (lf 1515577)) (node (lf 1117010369560772760) (lf 1112510067393658948) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 70926889361469) (lf 8707709969688055742500) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 4630814725) (lf 3408169) (lf 120954869743696) (lf 4630814725)) (node (lf 8412526037914533249156) (lf 1117009268907638868) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7084401006900703232156) (lf 1080966176693501996) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 13134604257418382180388) (lf 738667307118739468) (lf 13134604257418382180388) (lf 13134604257418382180388))) (node (node (lf 792721505079361672) (lf 3277149) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 12685025453) (lf 900818891184865332) (lf 12685025453) (lf 12685025453)) (node (lf 6912811079) (lf 9371972920119112007752) (lf 6912811079) (lf 6912811079)) (node (lf 68726792429613) (lf 891800691847462926) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 981886983952629915) (lf 139651064135806) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8855301943827497320616) (lf 8412553050711841521688) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14832804051) (lf 120958292295694) (lf 14832804051) (lf 14832804051)) (node (lf 8389566549) (lf 738675006653104154) (lf 8389566549) (lf 8389566549))) (node (node (lf 53328528793625) (lf 131954482970668) (lf 53328528793625) (lf 53328528793625)) (node (lf 12953526425) (lf 8412616103305648078876) (lf 12953526425) (lf 12953526425)) (node (lf 68725718556701) (lf 1112511168515915868) (lf 68725718556701) (lf 68725718556701)) (node (lf 1139544861982818492) (lf 1062939679261327396) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 10134560903) (lf 3408183) (lf 10134560903) (lf 10134560903)) (node (lf 8486285992611741450374) (lf 131956697751652) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12953575599) (lf 1117024660526923820) (lf 12953575599) (lf 12953575599)) (node (lf 1892455) (lf 7231844329804901122060) (lf 1892455) (lf 1892455))) (node (node (lf 954848893111255172) (lf 3195245) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 130304812884133) (lf 131954818285640) (lf 130304812884133) (lf 130304812884133)) (node (lf 13490512069) (lf 9298276029010826690656) (lf 13490512069) (lf 13490512069)) (node (lf 9298240007368015970476) (lf 846773490995822606) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10805813403) (lf 878288799225069596) (lf 10805813403) (lf 10805813403)) (node (lf 11363716799950966136882) (lf 9150296715071022415900) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 12618104422856248573974) (lf 846775146974248992) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 991351) (lf 8707854079378573721626) (lf 991351) (lf 991351))) (node (node (lf 106113677910161) (lf 1144021519413788718) (lf 106113677910161) (lf 106113677910161)) (node (lf 16845889723) (lf 1080989265364287516) (lf 16845889723) (lf 16845889723)) (node (lf 9298167940976408625308) (lf 882780298318823432) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 70927023808609) (lf 8781541988576371720240) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 110511187435657) (lf 3408193) (lf 110511187435657) (lf 110511187435657)) (node (lf 101716705222821) (lf 774704907478728732) (lf 101716705222821) (lf 101716705222821)) (node (lf 96716463925156082222497824) (lf 9297996781644673400884) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 15504023721) (lf 7305757406889440149516) (lf 15504023721) (lf 15504023721))) (node (node (lf 14429642887) (lf 3506553) (lf 14429642887) (lf 14429642887)) (node (lf 16040452263) (lf 1135032460087623780) (lf 16040452263) (lf 16040452263)) (node (lf 14832738501) (lf 1112496869227397128) (lf 14832738501) (lf 14832738501)) (node (lf 16175194349) (lf 891820483057057806) (lf 16175194349) (lf 16175194349))) (node (node (lf 14832345229) (lf 878304192522305566) (lf 14832345229) (lf 14832345229)) (node (lf 93696104730989123072213014) (lf 7822194192156302082076) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16711868617) (lf 882803945067020336) (lf 16711868617) (lf 16711868617)) (node (lf 8389615675) (lf 999887084515360800) (lf 8389615675) (lf 8389615675))) (node (node (lf 8265006124671624773776) (lf 963877535123947578) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 68723839311925) (lf 8264925058224903012382) (lf 68723839311925) (lf 68723839311925)) (node (lf 1144037465621446814) (lf 6493992579054663139336) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3211529) (lf 8707746011679214305340) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1335431) (lf 3391773) (lf 8781650085962545086532) (lf 1335431)) (node (lf 88255274414894044227608580) (lf 1008916280780783688) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 139100906021037) (lf 8412553059507934543912) (lf 139100906021037) (lf 139100906021037)) (node (lf 6913040483) (lf 8117459179931387346952) (lf 6913040483) (lf 6913040483))) (node (node (lf 918828892453707908) (lf 3473749) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1417261) (lf 1134999474738790440) (lf 1417261) (lf 1417261)) (node (lf 55531042054213) (lf 1080987068756918336) (lf 55531042054213) (lf 55531042054213)) (node (lf 1117024664419893416) (lf 8781713105571002810380) (lf 1117024664419893416) (lf 1117024664419893416))) (node (node (lf 101715631349897) (lf 107214464483380) (lf 101715631349897) (lf 101715631349897)) (node (lf 132503030849681) (lf 9150296712871999160344) (lf 132503030849681) (lf 132503030849681)) (node (lf 14430150867) (lf 98417028366350) (lf 14430150867) (lf 14430150867)) (node (lf 2023651) (lf 1071978764487606286) (lf 2023651) (lf 2023651))) (node (node (lf 122608365592731) (lf 131954482937896) (lf 122608365592731) (lf 122608365592731)) (node (lf 8120639541) (lf 9297969746852769595420) (lf 8120639541) (lf 8120639541)) (node (lf 14832853203) (lf 135802974240838) (lf 14832853203) (lf 14832853203)) (node (lf 139105067180253) (lf 8117450188125295378468) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 13221568645) (lf 3408175) (lf 1071986461069115472) (lf 13221568645)) (node (lf 3154452519) (lf 1026938375871692886) (lf 3154452519) (lf 3154452519)) (node (lf 9298010295745849426076) (lf 9298023798844391161900) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 130307497681093) (lf 999876089398542348) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 1269907) (lf 3440993) (lf 1269907) (lf 1269907)) (node (lf 11611185293) (lf 1026922979286351930) (lf 11611185293) (lf 11611185293)) (node (lf 963880284776317062) (lf 9372081006510169096264) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1639378441399468076) (lf 1062937480237678606) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 18143888236557) (lf 878297595049787416) (lf 18143888236557) (lf 18143888236557)) (node (lf 8855301943827363070096) (lf 9371846792941266337816) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 14832804051) (lf 135805524606990) (lf 14832804051) (lf 14832804051)) (node (lf 7852433461) (lf 8117414153830718210074) (lf 7852433461) (lf 7852433461))) (node (node (lf 10625612834976808796184) (lf 878300895061114926) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 1531963) (lf 9371846795140289593372) (lf 1531963) (lf 1531963)) (node (lf 1567320846287667228) (lf 630578715562180616) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 70927023595583) (lf 1071946879858491428) (lf 70927023595583) (lf 70927023595583)))) (node (node (node (lf 13356032135) (lf 3522871) (lf 13356032135) (lf 13356032135)) (node (lf 26940786647049) (lf 131956831969382) (lf 26940786647049) (lf 26940786647049)) (node (lf 12819325087) (lf 6862999539014284247086) (lf 12819325087) (lf 12819325087)) (node (lf 13208400242012120989734) (lf 6936714439023520940044) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 954862087519273092) (lf 3342701) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 1433647) (lf 1008922874427998292) (lf 1433647) (lf 1433647)) (node (lf 13490512009) (lf 1135043461646352504) (lf 13490512009) (lf 13490512009)) (node (lf 69826438291503) (lf 990888681219162126) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10537361549) (lf 878304192388087836) (lf 10537361549) (lf 10537361549)) (node (lf 12685090997) (lf 6420223628153316507676) (lf 12685090997) (lf 12685090997)) (node (lf 14967038103) (lf 135800424103968) (lf 14967038103) (lf 14967038103)) (node (lf 2040055) (lf 8117306070738196004896) (lf 2040055) (lf 2040055))) (node (node (lf 106113677893785) (lf 954870335466537012) (lf 106113677893785) (lf 106113677893785)) (node (lf 35738222026805) (lf 1135039057962696732) (lf 35738222026805) (lf 35738222026805)) (node (lf 69825498701855) (lf 999873890375286792) (lf 69825498701855) (lf 69825498701855)) (node (lf 70926889590849) (lf 1062946276331094064) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 7379454313395251101828) (lf 3195205) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 12416524453) (lf 1008892088102420508) (lf 12416524453) (lf 12416524453)) (node (lf 106115691323553) (lf 9298185932829023305780) (lf 106115691323553) (lf 106115691323553)) (node (lf 16711999689) (lf 8117450174931155845132) (lf 16711999689) (lf 16711999689))) (node (node (lf 10330428900450345598984) (lf 3375485) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 26941189365801) (lf 1135043455203901560) (lf 26941189365801) (lf 26941189365801)) (node (lf 14832738445) (lf 98415418146824) (lf 14832738445) (lf 14832738445)) (node (lf 132507124990128) (lf 1071964470836232206) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1302559) (lf 1008913529518686238) (lf 1302559) (lf 1302559)) (node (lf 1515671) (lf 9150359765465805717532) (lf 1515671) (lf 1515671)) (node (lf 16711950549) (lf 1112510066051481648) (lf 16711950549) (lf 16711950549)) (node (lf 16980599003) (lf 8191345248612301635616) (lf 16980599003) (lf 16980599003))) (node (node (lf 11208532131) (lf 131954483085370) (lf 11208532131) (lf 11208532131)) (node (lf 68723570810925) (lf 9297969747952281223198) (lf 68723570810925) (lf 68723570810925)) (node (lf 70925010329693) (lf 738665111048454152) (lf 70925010329693) (lf 70925010329693)) (node (lf 3195149) (lf 999902477678149692) (lf 3195149) (lf 3195149)))))) (node (node (node (node (node (lf 155653) (lf 3162383) (lf 891820483728162884) (lf 155653)) (node (lf 1351717) (lf 954870336271843392) (lf 1351717) (lf 1351717)) (node (lf 95509714830349899919622172) (lf 9150422816960100646942) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 70925010313297) (lf 7305703361494888349704) (lf 70925010313297) (lf 70925010313297))) (node (node (lf 147336437276676) (lf 3162439) (lf 147336437276676) (lf 147336437276676)) (node (lf 12416524425) (lf 1144000076923781148) (lf 12416524425) (lf 12416524425)) (node (lf 7121298999747529801888) (lf 8486403096093294919738) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 16711983305) (lf 8707754992490189996044) (lf 16711983305) (lf 16711983305))) (node (node (lf 1261038684137005064) (lf 3539325) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 1369121227842879528) (lf 6420169582758764707864) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 909393) (lf 1112473779751305228) (lf 909393) (lf 909393)) (node (lf 1007735) (lf 1071965570347876366) (lf 1007735) (lf 1007735))) (node (node (lf 52229017165839) (lf 1144021518340046878) (lf 52229017165839) (lf 52229017165839)) (node (lf 1564839) (lf 8412499009715336232988) (lf 1564839) (lf 1564839)) (node (lf 16711950537) (lf 1112496872717058108) (lf 16711950537) (lf 16711950537)) (node (lf 16846119099) (lf 7231916400593078714404) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 873787397950718084) (lf 3490079) (lf 1062958370958999622) (lf 873787397950718084)) (node (lf 125905692598437) (lf 1135017070347386952) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115557073053) (lf 9298113868637915480104) (lf 106115557073053) (lf 106115557073053)) (node (lf 1876069) (lf 999873890375827464) (lf 1876069) (lf 1876069))) (node (node (lf 97317584773261) (lf 3424599) (lf 97317584773261) (lf 97317584773261)) (node (lf 59927477755949) (lf 963864887921655852) (lf 59927477755949) (lf 59927477755949)) (node (lf 125908377247941) (lf 8412670170690432434248) (lf 125908377247941) (lf 125908377247941)) (node (lf 1941739) (lf 84667764260878) (lf 1941739) (lf 1941739))) (node (node (lf 32437673631771) (lf 117660831580246) (lf 32437673631771) (lf 32437673631771)) (node (lf 132504104607917) (lf 6862999526919656341528) (lf 132504104607917) (lf 132504104607917)) (node (lf 51132995625029) (lf 103366105989134) (lf 51132995625029) (lf 51132995625029)) (node (lf 9224480056518695862450) (lf 6051252716781923729434) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 999903581619609750) (lf 878304193461829676) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 8120639529) (lf 8412553052910864777244) (lf 8120639529) (lf 8120639529)) (node (lf 14967070875) (lf 129754385449040) (lf 14967070875) (lf 14967070875)) (node (lf 139104664395965) (lf 8117459195324550135844) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1613957) (lf 3375413) (lf 8781713150650979549278) (lf 1613957)) (node (lf 11342766215) (lf 1026943873429831776) (lf 11342766215) (lf 11342766215)) (node (lf 4362592287) (lf 9298113870836938735660) (lf 4362592287) (lf 4362592287)) (node (lf 16443547845) (lf 7305604284502109274124) (lf 16443547845) (lf 16443547845))) (node (node (lf 12147990675) (lf 3457381) (lf 12147990675) (lf 12147990675)) (node (lf 103915728511141) (lf 1008911879311720512) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535120453701) (lf 9298276022413756923988) (lf 44535120453701) (lf 44535120453701)) (node (lf 139104396091565) (lf 891802890870751246) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 51131384569883) (lf 954870333587488792) (lf 51131384569883) (lf 51131384569883)) (node (lf 1482931) (lf 9298275989428408090648) (lf 1482931) (lf 1482931)) (node (lf 1745093) (lf 16576937998) (lf 1745093) (lf 1745093)) (node (lf 16980549861) (lf 891797393983979546) (lf 16980549861) (lf 16980549861))) (node (node (lf 88521357631641) (lf 963877534318641198) (lf 88521357631641) (lf 88521357631641)) (node (lf 11585104751532957909018) (lf 9371909845535072895004) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 139103322218653) (lf 630578719991365640) (lf 139103322218653) (lf 139103322218653)) (node (lf 1148555360443678942) (lf 8117450194722365145136) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 9740205143286557491204) (lf 3506491) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 10920724719606218145800) (lf 138554572824700) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 9371810785588751483038) (lf 7379535397975390371892) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 16040911015) (lf 738667313292935180) (lf 16040911015) (lf 16040911015))) (node (node (lf 10268893331) (lf 3539315) (lf 10268893331) (lf 10268893331)) (node (lf 11142112670088899641358) (lf 1008923973939626070) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1679555) (lf 806234502379896840) (lf 1679555) (lf 1679555)) (node (lf 140203773485287) (lf 891816085010481166) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 10805813389) (lf 1008913529384468508) (lf 10805813389) (lf 10805813389)) (node (lf 16443220149) (lf 8264898035527627112476) (lf 16443220149) (lf 16443220149)) (node (lf 15101255893) (lf 882803944261713956) (lf 15101255893) (lf 15101255893)) (node (lf 1693423836756623476) (lf 8191201133424225517600) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 106113677861009) (lf 131954483036212) (lf 106113677861009) (lf 106113677861009)) (node (lf 33539064504349) (lf 6862945487022662680606) (lf 33539064504349) (lf 33539064504349)) (node (lf 123710025162911) (lf 7231817306008113594376) (lf 123710025162911) (lf 123710025162911)) (node (lf 3162371) (lf 8707863098672456384560) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 286739) (lf 3424537) (lf 990899676335702084) (lf 286739)) (node (lf 55528894308389) (lf 1035935129564659776) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115557187757) (lf 8265105202209998159902) (lf 106115557187757) (lf 106115557187757)) (node (lf 12986944728738600452128) (lf 7231970428395444469768) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 95117487743109) (lf 3539273) (lf 95117487743109) (lf 95117487743109)) (node (lf 12550774947) (lf 1026907586123563038) (lf 12550774947) (lf 12550774947)) (node (lf 869299194036617376) (lf 8486529196882861523002) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 16712081577) (lf 1062926485121794060) (lf 16712081577) (lf 16712081577))) (node (node (lf 88520954929289) (lf 3309953) (lf 88520954929289) (lf 88520954929289)) (node (lf 106114751783085) (lf 8486204919017992585240) (lf 106114751783085) (lf 106114751783085)) (node (lf 581647) (lf 1112496869495832588) (lf 581647) (lf 581647)) (node (lf 811091) (lf 129749620490254) (lf 811091) (lf 811091))) (node (node (lf 86441664369572614550765582) (lf 878307491728326696) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 2023591) (lf 6862999529118679597084) (lf 2023591) (lf 2023591)) (node (lf 1117015867253227720) (lf 891820490371940420) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 70926889558125) (lf 8191147092427720228900) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 4630585349) (lf 3227941) (lf 999920069864292432) (lf 4630585349)) (node (lf 6641602578041397330052) (lf 1026937276360065108) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 139100905971885) (lf 1080962878158569516) (lf 139100905971885) (lf 139100905971885)) (node (lf 13134604257418382426148) (lf 8707854069482969071624) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 96766755176584) (lf 3178845) (lf 96766755176584) (lf 96766755176584)) (node (lf 59926403915789) (lf 1116987275252531244) (lf 59926403915789) (lf 59926403915789)) (node (lf 8412670170696942895236) (lf 9298167929425630068808) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925347) (lf 738678302235164686) (lf 1925347) (lf 1925347))) (node (node (lf 120409073885339) (lf 16107724944) (lf 120409073885339) (lf 120409073885339)) (node (lf 132503030800529) (lf 7822257240352062128152) (lf 132503030800529) (lf 132503030800529)) (node (lf 1531287651155091538) (lf 135802974158862) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 8121131093) (lf 8117288053041151606810) (lf 8121131093) (lf 8121131093))) (node (node (lf 35736342749213) (lf 963877534184423468) (lf 35736342749213) (lf 35736342749213)) (node (lf 12416622745) (lf 9297996768450533867548) (lf 12416622745) (lf 12416622745)) (node (lf 68725987057749) (lf 135805658841168) (lf 68725987057749) (lf 68725987057749)) (node (lf 1139548161054572732) (lf 891802894763343908) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1543577607) (lf 3506485) (lf 1543577607) (lf 1543577607)) (node (lf 11745419399) (lf 1135030264486920288) (lf 11745419399) (lf 11745419399)) (node (lf 8523341883) (lf 1080987067414741036) (lf 8523341883) (lf 8523341883)) (node (lf 130307497435301) (lf 8707556834106585333772) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 14295670937) (lf 3457383) (lf 14295670937) (lf 14295670937)) (node (lf 130304812916909) (lf 1144019868133081152) (lf 130304812916909) (lf 130304812916909)) (node (lf 1477224663142154308) (lf 1117024664016584800) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 9298240007368016167116) (lf 1062939679260966926) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 51131384569869) (lf 1116999920173121560) (lf 51131384569869) (lf 51131384569869)) (node (lf 1482805) (lf 7895918118056491204636) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 1112511164086730778) (lf 1761367) (lf 1761367)) (node (lf 16443547829) (lf 1071941381092147226) (lf 16443547829) (lf 16443547829))) (node (node (lf 88521357598865) (lf 131954482987054) (lf 88521357598865) (lf 88521357598865)) (node (lf 16845873339) (lf 9298167905236374257692) (lf 16845873339) (lf 16845873339)) (node (lf 9298167940976811344028) (lf 738665108095483912) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 70927023841401) (lf 8117459201921619902512) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 84122371432583) (lf 3326269) (lf 84122371432583) (lf 84122371432583)) (node (lf 97318121824393) (lf 1144052856904466556) (lf 97318121824393) (lf 97318121824393)) (node (lf 70922862567473) (lf 8486340042399976734772) (lf 70922862567473) (lf 70922862567473)) (node (lf 9076870067985174806694) (lf 8191147079233580695564) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 14429642899) (lf 3424633) (lf 14429642899) (lf 14429642899)) (node (lf 16040468655) (lf 1135030261064368224) (lf 16040468655) (lf 16040468655)) (node (lf 1925315) (lf 846775145363636232) (lf 1925315) (lf 1925315)) (node (lf 1144046262788374702) (lf 1062952873400696846) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 121506840682637) (lf 1135014318951071772) (lf 121506840682637) (lf 121506840682637)) (node (lf 466983) (lf 6862963500321660567580) (lf 466983) (lf 466983)) (node (lf 15101255881) (lf 1112510065246175268) (lf 15101255881) (lf 15101255881)) (node (lf 2039993) (lf 8707745996286051516448) (lf 2039993) (lf 2039993))) (node (node (lf 7084274890716363292816) (lf 878307492936286266) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 68723570860061) (lf 1080958479172468766) (lf 68723570860061) (lf 68723570860061)) (node (lf 1144037465621479638) (lf 720650712538939400) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3547567) (lf 1071953476928258096) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335429) (lf 3162395) (lf 107760730112068) (lf 1335429)) (node (lf 88255274378863047984037892) (lf 1144021520621748288) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 103916399665309) (lf 9298275992726942973982) (lf 103916399665309) (lf 103916399665309)) (node (lf 15101321377) (lf 882780299124572168) (lf 15101321377) (lf 15101321377))) (node (node (lf 918820095555379332) (lf 3342673) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 128655344124076) (lf 1144001176435408926) (lf 128655344124076) (lf 128655344124076)) (node (lf 1728707) (lf 1135039059975962682) (lf 1728707) (lf 1728707)) (node (lf 1117024664420122792) (lf 8707854071681992327180) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 12416393353) (lf 107213659177000) (lf 12416393353) (lf 12416393353)) (node (lf 132503030849705) (lf 6641539518842936737816) (lf 132503030849705) (lf 132503030849705)) (node (lf 6510223433) (lf 1112518859728715788) (lf 6510223433) (lf 6510223433)) (node (lf 2007267) (lf 1062970465587003406) (lf 2007267) (lf 2007267))) (node (node (lf 122606352326807) (lf 1008913530189774888) (lf 122606352326807) (lf 122606352326807)) (node (lf 4362543157) (lf 8486313007608072929308) (lf 4362543157) (lf 4362543157)) (node (lf 1117015867253129368) (lf 1112511166905303108) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 68726792364093) (lf 8781496945983028166692) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 9463472261) (lf 3424553) (lf 1062971565098647632) (lf 9463472261)) (node (lf 8412526040113556504708) (lf 1135023667417153620) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 9298023808194401697964) (lf 9297996777246626889772) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15906676963) (lf 792710503452491788) (lf 15906676963) (lf 15906676963))) (node (node (lf 1204243) (lf 3293533) (lf 1204243) (lf 1204243)) (node (lf 11879686285) (lf 900822189719748666) (lf 11879686285) (lf 11879686285)) (node (lf 56630687899719) (lf 9371981927318366765128) (lf 56630687899719) (lf 56630687899719)) (node (lf 200119438647396) (lf 87966299193358) (lf 200119438647396) (lf 200119438647396))) (node (node (lf 981886983818403986) (lf 878287699444989976) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 8855234388183685070992) (lf 8486340027006813945880) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14295916741) (lf 135804450734094) (lf 14295916741) (lf 14295916741)) (node (lf 8389566517) (lf 7305703371390492999706) (lf 8389566517) (lf 8389566517))) (node (node (lf 35736342732825) (lf 1116999921515298860) (lf 35736342732825) (lf 35736342732825)) (node (lf 16711688377) (lf 8486403079600620503068) (lf 16711688377) (lf 16711688377)) (node (lf 1567320846489067604) (lf 1112518865097424988) (lf 1567320846489067604) (lf 1567320846489067604)) (node (lf 2089087) (lf 1071946878650286116) (lf 2089087) (lf 2089087)))) (node (node (node (lf 11208302727) (lf 3424567) (lf 11208302727) (lf 11208302727)) (node (lf 1384489) (lf 1117018065000661092) (lf 1384489) (lf 1384489)) (node (lf 12953575583) (lf 1135039059036438572) (lf 12953575583) (lf 12953575583)) (node (lf 13208400242012121219142) (lf 720652911562194956) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 954862087519273106) (lf 3244397) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 130303739076749) (lf 1117002668415320136) (lf 130303739076749) (lf 130303739076749)) (node (lf 110514274869385) (lf 1117024664285020260) (lf 110514274869385) (lf 110514274869385)) (node (lf 9298226494919463764140) (lf 882802288551657486) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 88521223397517) (lf 878294296783290396) (lf 88521223397517) (lf 88521223397517)) (node (lf 11363716797751741530148) (lf 9297870667660967264284) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 14967038163) (lf 882803943993278496) (lf 14967038163) (lf 14967038163)) (node (lf 1040503) (lf 990876589007536154) (lf 1040503) (lf 1040503))) (node (node (lf 123705863954577) (lf 878304193998700596) (lf 123705863954577) (lf 123705863954577)) (node (lf 16845856923) (lf 9298185919634883772444) (lf 16845856923) (lf 16845856923)) (node (lf 1826911) (lf 891787497707782152) (lf 1826911) (lf 1826911)) (node (lf 70927023808577) (lf 891809491833110576) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 110512261177481) (lf 3440961) (lf 110512261177481) (lf 110512261177481)) (node (lf 97318121808009) (lf 864776900026302492) (lf 97318121808009) (lf 97318121808009)) (node (lf 96718788228421268288241696) (lf 9371846808334429126708) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16712081639) (lf 8117414146134136815628) (lf 16712081639) (lf 16712081639))) (node (node (lf 7895918115861830975622) (lf 3539321) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16040583343) (lf 136355549151352) (lf 16040583343) (lf 16040583343)) (node (lf 15906480325) (lf 891787497708085256) (lf 15906480325) (lf 15906480325)) (node (lf 132507192107185) (lf 107757508788238) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14832607389) (lf 878307491057238046) (lf 14832607389) (lf 14832607389)) (node (lf 1515699) (lf 8264916049926136627228) (lf 1515699) (lf 1515699)) (node (lf 14430052505) (lf 1112496871911751728) (lf 14430052505) (lf 14430052505)) (node (lf 8523833403) (lf 1062937480238071840) (lf 8523833403) (lf 8523833403))) (node (node (lf 8265006124671624741008) (lf 1008913531397734458) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 35738221912093) (lf 6862999530218191224862) (lf 35738221912093) (lf 35738221912093)) (node (lf 1144036915530088606) (lf 6936714436824497684488) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3227913) (lf 8781532987974186729532) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1597575) (lf 3490077) (lf 999906878006476868) (lf 1597575)) (node (lf 99517145063587) (lf 1026930679290298440) (lf 99517145063587) (lf 99517145063587)) (node (lf 139100906021021) (lf 8486340035802906968104) (lf 139100906021021) (lf 139100906021021)) (node (lf 15504023779) (lf 8191246156226359771144) (lf 15504023779) (lf 15504023779))) (node (node (lf 3154370575) (lf 3490133) (lf 3154370575) (lf 3154370575)) (node (lf 33538393350181) (lf 837764098355052588) (lf 33538393350181) (lf 33538393350181)) (node (lf 1459221260487163973) (lf 9298167925027583557696) (lf 1459221260487163973) (lf 1459221260487163973)) (node (lf 1117024664285675688) (lf 720660604922314766) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 10805780617) (lf 107214867136570) (lf 10805780617) (lf 10805780617)) (node (lf 106114751766697) (lf 6862945483724127797272) (lf 106114751766697) (lf 106114751766697)) (node (lf 14698586323) (lf 135800423710734) (lf 14698586323) (lf 14698586323)) (node (lf 2056419) (lf 122054381387790) (lf 2056419) (lf 2056419))) (node (node (lf 855771900802187414) (lf 1116999921246863400) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 4362543145) (lf 7084387479601361141788) (lf 4362543145) (lf 4362543145)) (node (lf 16846135515) (lf 120958292295760) (lf 16846135515) (lf 16846135515)) (node (lf 139105067180221) (lf 8191237164420267802660) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 1155205) (lf 3457327) (lf 129750962896976) (lf 1155205)) (node (lf 6912548903) (lf 131955758227542) (lf 6912548903) (lf 6912548903)) (node (lf 9298023808193998979228) (lf 8265042159511796252716) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 125909316706469) (lf 1071933684510212108) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1728659) (lf 3514795) (lf 1728659) (lf 1728659)) (node (lf 15906218149) (lf 131953878761530) (lf 15906218149) (lf 15906218149)) (node (lf 1035937878814244998) (lf 8412724220483030745172) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1639378441399468076) (lf 1071944679626637326) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 33537319477275) (lf 878300893584719896) (lf 33537319477275) (lf 33537319477275)) (node (lf 434227) (lf 8412724187497681911832) (lf 434227) (lf 434227)) (node (lf 14832804037) (lf 130853897093134) (lf 14832804037) (lf 14832804037)) (node (lf 16980582645) (lf 8707709964190497603610) (lf 16980582645) (lf 16980582645))) (node (node (lf 10625756950164884652056) (lf 878304193596047406) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 34638710399003) (lf 8412670146501176623132) (lf 34638710399003) (lf 34638710399003)) (node (lf 12839492374438441811996) (lf 5903588682303826657288) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 115457138711704186634616894) (lf 7231970450385677025328) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 891803995751907463) (lf 3359035) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 31338833158153) (lf 1117019164512288870) (lf 31338833158153) (lf 31338833158153)) (node (lf 17114325179) (lf 9150395804158429397038) (lf 17114325179) (lf 17114325179)) (node (lf 16040911075) (lf 7231862344203410636812) (lf 16040911075) (lf 16040911075))) (node (node (lf 1237015) (lf 3285391) (lf 1237015) (lf 1237015)) (node (lf 26941189316623) (lf 1026937272937513044) (lf 26941189316623) (lf 26941189316623)) (node (lf 1646789) (lf 1144050660901109880) (lf 1646789) (lf 1646789)) (node (lf 140203907735787) (lf 999895880608120846) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 12684861595) (lf 878307490923020316) (lf 12684861595) (lf 12684861595)) (node (lf 12416622757) (lf 6641584557038233780252) (lf 12416622757) (lf 12416622757)) (node (lf 14430036119) (lf 1112510064977739808) (lf 14430036119) (lf 14430036119)) (node (lf 2089207) (lf 7231916398394055458848) (lf 2089207) (lf 2089207))) (node (node (lf 123705863938201) (lf 963877534721294388) (lf 123705863938201) (lf 123705863938201)) (node (lf 35738222026797) (lf 1144046257217454108) (lf 35738222026797) (lf 35738222026797)) (node (lf 69825364418591) (lf 1062924286097997832) (lf 69825364418591) (lf 69825364418591)) (node (lf 70926889394241) (lf 1071953475720052784) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 7379454317793297612932) (lf 3227973) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11342749833) (lf 1026906486611935260) (lf 11342749833) (lf 11342749833)) (node (lf 106115557171377) (lf 9150620987438333214772) (lf 106115557171377) (lf 106115557171377)) (node (lf 16711999657) (lf 8707745985290935238668) (lf 16711999657) (lf 16711999657))) (node (node (lf 1261025489527685128) (lf 3391869) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 35737416622125) (lf 1144050654458658936) (lf 35737416622125) (lf 35737416622125)) (node (lf 15906480269) (lf 135798813491208) (lf 15906480269) (lf 15906480269)) (node (lf 974965) (lf 108857020432398) (lf 974965) (lf 974965))) (node (node (lf 18144022454295) (lf 1026927928028200990) (lf 18144022454295) (lf 18144022454295)) (node (lf 2023609) (lf 9297933718055750565916) (lf 2023609) (lf 2023609)) (node (lf 15101239449) (lf 999897535378866224) (lf 15101239449) (lf 15101239449)) (node (lf 16980598971) (lf 8707854082677108604960) (lf 16980598971) (lf 16980598971))) (node (node (lf 1351843) (lf 1116999922454822970) (lf 1351843) (lf 1351843)) (node (lf 68723570810909) (lf 7379535385880762466334) (lf 68723570810909) (lf 68723570810909)) (node (lf 53332690051105) (lf 8117306057544056471560) (lf 53332690051105) (lf 53332690051105)) (node (lf 3244301) (lf 1071960072789819452) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 286725) (lf 3260687) (lf 8117459212916736180292) (lf 286725)) (node (lf 29139809902627) (lf 963877535526600768) (lf 29139809902627) (lf 29139809902627)) (node (lf 95509714816837451367415836) (lf 9297996769550045495326) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 53332555735073) (lf 792708306576998408) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 147337511018500) (lf 3375433) (lf 147337511018500) (lf 147337511018500)) (node (lf 6789194545579406164104) (lf 864777999537930270) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 869299194305118384) (lf 9371846811632964010042) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16711983273) (lf 8781541968785162420236) (lf 16711983273) (lf 16711983273))) (node (node (lf 10805780631) (lf 3359103) (lf 10805780631) (lf 10805780631)) (node (lf 1369129474381430828) (lf 6641530511643681980440) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 663567) (lf 1112477078286237708) (lf 663567) (lf 663567)) (node (lf 1007715) (lf 108860241657870) (lf 1007715) (lf 1007715))) (node (node (lf 52228882915343) (lf 878296496611885096) (lf 52228882915343) (lf 52228882915343)) (node (lf 1564823) (lf 8486285986010308657180) (lf 1564823) (lf 1564823)) (node (lf 15101141145) (lf 990895278289027123) (lf 15101141145) (lf 15101141145)) (node (lf 9372081034554964132026) (lf 7305703376888051138596) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 1089541) (lf 3211553) (lf 1071965570347958342) (lf 1089541)) (node (lf 125906229469349) (lf 1144024269602144328) (lf 125906229469349) (lf 125906229469349)) (node (lf 139101174472877) (lf 9298167911833444024360) (lf 139101174472877) (lf 139101174472877)) (node (lf 59930162520101) (lf 1062924286098538504) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 97317584773257) (lf 3473751) (lf 97317584773257) (lf 97317584773257)) (node (lf 59926672416781) (lf 1008900884195442732) (lf 59926672416781) (lf 59926672416781)) (node (lf 8412670172896167502018) (lf 9371900862525073948744) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040943843) (lf 990876586591076366) (lf 16040943843) (lf 16040943843))) (node (node (lf 1270031589472165906) (lf 123158389719136) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 132503030833297) (lf 8264952076524132401176) (lf 132503030833297) (lf 132503030833297)) (node (lf 64327672045637) (lf 135802302988302) (lf 64327672045637) (lf 64327672045637)) (node (lf 2007157) (lf 6936696432321592819738) (lf 2007157) (lf 2007157))) (node (node (lf 999903581552459926) (lf 878307491996762156) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8120639513) (lf 8486340029205837201436) (lf 8120639513) (lf 8120639513)) (node (lf 14698569883) (lf 135805524607056) (lf 14698569883) (lf 14698569883)) (node (lf 139104127525053) (lf 8191246171619522560036) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 13221798021) (lf 3391797) (lf 13221798021) (lf 13221798021)) (node (lf 15503532199) (lf 1035951072684589152) (lf 15503532199) (lf 15503532199)) (node (lf 8523358271) (lf 8265105209906579554348) (lf 8523358271) (lf 8523358271)) (node (lf 16443547813) (lf 693631313797922828) (lf 16443547813) (lf 16443547813))) (node (node (lf 12147990681) (lf 3539301) (lf 12147990681) (lf 12147990681)) (node (lf 97318390243469) (lf 131954281414720) (lf 97318390243469) (lf 97318390243469)) (node (lf 40136939708425) (lf 9150621006130030886998) (lf 40136939708425) (lf 40136939708425)) (node (lf 132507057627309) (lf 90165322481678) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 33537319477261) (lf 1008913529116033048) (lf 33537319477261) (lf 33537319477261)) (node (lf 1532083) (lf 6346391615862070296604) (lf 1532083) (lf 1532083)) (node (lf 2007253) (lf 1112492472388780058) (lf 2007253) (lf 2007253)) (node (lf 16980549845) (lf 990876586591518746) (lf 16980549845) (lf 16980549845))) (node (node (lf 88521357631633) (lf 1008913530592428078) (lf 88521357631633) (lf 88521357631633)) (node (lf 12819341499) (lf 8412724189696705167388) (lf 12819341499) (lf 12819341499)) (node (lf 139103053717661) (lf 8117197971152999383048) (lf 139103053717661) (lf 139103053717661)) (node (lf 1148555360443678910) (lf 8707746005082144538672) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 9740205152082650513412) (lf 3522875) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 97318121824421) (lf 139654084452478) (lf 97318121824421) (lf 97318121824421)) (node (lf 1581121) (lf 7896044232040197341236) (lf 1581121) (lf 1581121)) (node (lf 15503777959) (lf 7231916387398939181068) (lf 15503777959) (lf 15503777959))) (node (node (lf 10671562903) (lf 3252619) (lf 10671562903) (lf 10671562903)) (node (lf 11142328850567662002214) (lf 1144031962760986710) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1794253) (lf 1112479277041090568) (lf 1794253) (lf 1794253)) (node (lf 140203773452463) (lf 103359462211598) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 12684894365) (lf 1026927927893983260) (lf 12684894365) (lf 12684894365)) (node (lf 16443154597) (lf 8486258964412544385052) (lf 16443154597) (lf 16443154597)) (node (lf 14430150857) (lf 1112496871106445348) (lf 14430150857) (lf 14430150857)) (node (lf 13872528070710259515448) (lf 8781496943784004911136) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 123705863905425) (lf 1116999922052169780) (lf 123705863905425) (lf 123705863905425)) (node (lf 68723570860085) (lf 7895981169550786134046) (lf 68723570860085) (lf 68723570860085)) (node (lf 140202833862815) (lf 693629114774667272) (lf 140202833862815) (lf 140202833862815)) (node (lf 3252619) (lf 8781650074967428808752) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1161947396767268868) (lf 3473689) (lf 999906875724660804) (lf 1161947396767268868)) (node (lf 55528894341157) (lf 131954483134528) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115557187741) (lf 9150593953745941037086) (lf 106115557187741) (lf 106115557187741)) (node (lf 12987084341976450695200) (lf 7305757404690416893960) (lf 12987084341976450695200) (lf 12987084341976450695200))) (node (node (lf 95118293082253) (lf 3178833) (lf 95118293082253) (lf 95118293082253)) (node (lf 12550791331) (lf 131951999713310) (lf 12550791331) (lf 12550791331)) (node (lf 869298094524989600) (lf 9298185936127558189114) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 16174882985) (lf 1071933684510752780) (lf 16174882985) (lf 16174882985))) (node (node (lf 10805780617) (lf 107212585435160) (lf 10805780617) (lf 10805780617)) (node (lf 132503030849709) (lf 1080949682676662296) (lf 132503030849709) (lf 132503030849709)) (node (lf 909407) (lf 98415686582284) (lf 909407) (lf 909407)) (node (lf 111830139851395718072385586) (lf 130849266335758) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 88521357615255) (lf 900827139132686376) (lf 88521357615255) (lf 88521357615255)) (node (lf 2023575) (lf 7084360458003596869660) (lf 2023575) (lf 2023575)) (node (lf 1008923978503880856) (lf 1112497972765573188) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 70926889492573) (lf 8707655926492527198244) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 2483134469) (lf 3309861) (lf 1062970465587003472) (lf 2483134469)) (node (lf 8412526040113757855906) (lf 1035944475614822484) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 139100905971869) (lf 9297969755648862617644) (lf 139100905971869) (lf 139100905971869)) (node (lf 13134568224772871192612) (lf 8781641045777941495816) (lf 13134568224772871192612) (lf 13134568224772871192612))) (node (node (lf 96767761850508) (lf 3195229) (lf 96767761850508) (lf 96767761850508)) (node (lf 59927477723149) (lf 1135001673762045996) (lf 59927477723149) (lf 59927477723149)) (node (lf 8412670172895966150788) (lf 9371954905720602493000) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 2056427) (lf 792721498568917006) (lf 2056427) (lf 2056427))) (node (node (lf 837756402579759250) (lf 136352529252472) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 132504104607889) (lf 7896044216647034552344) (lf 132504104607889) (lf 132504104607889)) (node (lf 1531287650685304900) (lf 12013142030) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 8121131061) (lf 8707583863400931000346) (lf 8121131061) (lf 8121131061))) (node (node (lf 53328528793629) (lf 1008913530458210348) (lf 53328528793629) (lf 53328528793629)) (node (lf 16711622837) (lf 1080969474154692636) (lf 16711622837) (lf 16711622837)) (node (lf 53332555767837) (lf 12013535312) (lf 53332555767837) (lf 53332555767837)) (node (lf 1139548160517701820) (lf 990882084149657636) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 4764803079) (lf 3522869) (lf 4764803079) (lf 4764803079)) (node (lf 15503581351) (lf 1144037463741677664) (lf 15503581351) (lf 15503581351)) (node (lf 4228243487) (lf 9298167914032467279916) (lf 4228243487) (lf 4228243487)) (node (lf 134705543946405) (lf 6051252709085342334988) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 14295670941) (lf 3539303) (lf 14295670941) (lf 14295670941)) (node (lf 130304007577741) (lf 1008916277358231624) (lf 130304007577741) (lf 130304007577741)) (node (lf 1477224663142137864) (lf 1135039062526099552) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 9298240007368016167084) (lf 1071946878649925646) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10478020867438799962124) (lf 1135014318682636312) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 11363464596172608782372) (lf 8264852999531353325596) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 12618104422856248672278) (lf 806234503990509600) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16443416757) (lf 84670985928730) (lf 16443416757) (lf 16443416757))) (node (node (lf 106113677910169) (lf 1116999921649516590) (lf 106113677910169) (lf 106113677910169)) (node (lf 138001394393243) (lf 9371954881531346681884) (lf 138001394393243) (lf 138001394393243)) (node (lf 9298167940976811278492) (lf 792708304429236232) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 70927023841377) (lf 8191246178216592326704) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 110511187370119) (lf 3350935) (lf 110511187370119) (lf 110511187370119)) (node (lf 11879653543) (lf 131951597060120) (lf 11879653543) (lf 11879653543)) (node (lf 70922862567457) (lf 1080966177230372916) (lf 70922862567457) (lf 70922862567457)) (node (lf 16175128805) (lf 8781442889593360089100) (lf 16175128805) (lf 16175128805))) (node (node (lf 10671546503) (lf 3449251) (lf 10671546503) (lf 10671546503)) (node (lf 131403519221927) (lf 1144037460319125600) (lf 131403519221927) (lf 131403519221927)) (node (lf 1925339) (lf 882780298319126536) (lf 1925339) (lf 1925339)) (node (lf 1144046262788341934) (lf 1071960072789655566) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 121508719763613) (lf 1144021518205829148) (lf 121508719763613) (lf 121508719763613)) (node (lf 466967) (lf 7084324429206577840156) (lf 466967) (lf 466967)) (node (lf 16711950551) (lf 135800692932644) (lf 16711950551) (lf 16711950551)) (node (lf 2056315) (lf 891800692518862880) (lf 2056315) (lf 2056315))) (node (node (lf 8264866511433774596240) (lf 900827140340645946) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 35738221977645) (lf 9297933719155262193694) (lf 35738221977645) (lf 35738221977645)) (node (lf 1008928926708973726) (lf 8117288043145546956808) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3383707) (lf 7305793462074738245692) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1597573) (lf 3277083) (lf 8707854102468317904964) (lf 1597573)) (node (lf 88255274414891845003001860) (lf 954873085252239432) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 139100906021045) (lf 6862999535715749363752) (lf 139100906021045) (lf 139100906021045)) (node (lf 15101304993) (lf 8117450172732132589576) (lf 15101304993) (lf 15101304993))) (node (node (lf 918828891648401540) (lf 3375445) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 128655344107682) (lf 774711504548495400) (lf 128655344107682) (lf 128655344107682)) (node (lf 1859779) (lf 9298276008120105762874) (lf 1859779) (lf 1859779)) (node (lf 1080990369708572840) (lf 8781650055176219508748) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 1253513) (lf 107213927612460) (lf 1253513) (lf 1253513)) (node (lf 106114751783057) (lf 6862900447727854010392) (lf 106114751783057) (lf 106114751783057)) (node (lf 184724396580936) (lf 135799082319884) (lf 184724396580936) (lf 184724396580936)) (node (lf 2007219) (lf 1071977664975962126) (lf 2007219) (lf 2007219))) (node (node (lf 122608365609119) (lf 1026927928699289640) (lf 122608365609119) (lf 122608365609119)) (node (lf 3825639465) (lf 1080962877084827676) (lf 3825639465) (lf 3825639465)) (node (lf 1117015867118911640) (lf 1112519962998456388) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 114852675792889672658288700) (lf 7305793448880598712356) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1122437) (lf 3457321) (lf 1071978764487606352) (lf 1122437)) (node (lf 8412526040113757855876) (lf 1144030866671910996) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 9298023808194401697948) (lf 8412580083304722071596) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15369789637) (lf 891789696731037708) (lf 15369789637) (lf 15369789637))) (node (node (lf 1812127763) (lf 3342685) (lf 1812127763) (lf 1812127763)) (node (lf 15906250925) (lf 954865385248292922) (lf 15906250925) (lf 15906250925)) (node (lf 12027736550504451858438) (lf 1135039060915486792) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 200118431940652) (lf 990879885126008846) (lf 200118431940652) (lf 200118431940652))) (node (node (lf 981886983952621714) (lf 878294296514854936) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 8855301943827497320592) (lf 9150422813661565763608) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1745107) (lf 122057803939854) (lf 1745107) (lf 1745107)) (node (lf 7852564565) (lf 792718202181648410) (lf 7852564565) (lf 7852564565))) (node (node (lf 53328528777241) (lf 1135014320024813612) (lf 53328528777241) (lf 53328528777241)) (node (lf 16711622809) (lf 1080973872201269276) (lf 16711622809) (lf 16711622809)) (node (lf 1567305453124878364) (lf 135804451029084) (lf 1567305453124878364) (lf 1567305453124878364)) (node (lf 70927023726687) (lf 90168544067620) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 13355786375) (lf 3473719) (lf 13355786375) (lf 13355786375)) (node (lf 22542605918217) (lf 1135032463510175844) (lf 22542605918217) (lf 22542605918217)) (node (lf 17114341567) (lf 1144046258291195948) (lf 17114341567) (lf 17114341567)) (node (lf 13208400242012121219110) (lf 8117288045344570212364) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 954862087250788484) (lf 3260781) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 130304812884109) (lf 1135017066924834888) (lf 130304812884109) (lf 130304812884109)) (node (lf 1646791) (lf 1144046262049292388) (lf 1646791) (lf 1646791)) (node (lf 9298240007367613317292) (lf 891809487940616206) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 103914654638235) (lf 878296495806578716) (lf 103914654638235) (lf 103914654638235)) (node (lf 11363716799950764785700) (lf 9371657643955939688476) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 14430134471) (lf 1112496870838009888) (lf 14430134471) (lf 14430134471)) (node (lf 974951) (lf 7231862355198526914592) (lf 974951) (lf 974951))) (node (node (lf 123708011454623) (lf 878307492533633076) (lf 123708011454623) (lf 123708011454623)) (node (lf 9224227824150620029082) (lf 9150620974244193681436) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825498701911) (lf 74772159512584) (lf 69825498701911) (lf 69825498701911)) (node (lf 70927023611969) (lf 990888681219424304) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 6198790635083801870468) (lf 3547567) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11879653541) (lf 900805697045331996) (lf 11879653541) (lf 11879653541)) (node (lf 106115691421873) (lf 9298167918430513791028) (lf 106115691421873) (lf 106115691421873)) (node (lf 16175128777) (lf 7305793435686459179020) (lf 16175128777) (lf 16175128777))) (node (node (lf 1253401) (lf 3187075) (lf 1253401) (lf 1253401)) (node (lf 1071961176731410598) (lf 138554572406908) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 13758931085) (lf 891811141637423112) (lf 13758931085) (lf 13758931085)) (node (lf 16175194289) (lf 999906875724562446) (lf 16175194289) (lf 16175194289))) (node (node (lf 121508719730829) (lf 954870333990141982) (lf 121508719730829) (lf 121508719730829)) (node (lf 1564857) (lf 8412490002516081475612) (lf 1564857) (lf 1564857)) (node (lf 16711868569) (lf 98418102501424) (lf 16711868569) (lf 16711868569)) (node (lf 17114833147) (lf 1071944679627030560) (lf 17114833147) (lf 17114833147))) (node (node (lf 8265006124671490523280) (lf 1026927929907249210) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 68723839311901) (lf 8264952079822667284510) (lf 68723839311901) (lf 68723839311901)) (node (lf 1843297) (lf 7231862342004387381256) (lf 1843297) (lf 1843297)) (node (lf 3326217) (lf 882808889648119868) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1335443) (lf 3359007) (lf 1062957272789778500) (lf 1335443)) (node (lf 99517413499043) (lf 1035937878545055816) (lf 99517413499043) (lf 99517413499043)) (node (lf 106115557138605) (lf 9297996775047603634216) (lf 106115557138605) (lf 106115557138605)) (node (lf 15369789603) (lf 8707754990291166740488) (lf 15369789603) (lf 15369789603))) (node (node (lf 1215997190170861574) (lf 3539285) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 26941055082509) (lf 864785696119324716) (lf 26941055082509) (lf 26941055082509)) (node (lf 1459212463588810756) (lf 1117024661869101120) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 16040960235) (lf 738675003700232206) (lf 16040960235) (lf 16040960235))) (node (node (lf 12416458905) (lf 107215269789760) (lf 12416458905) (lf 12416458905)) (node (lf 97318390276241) (lf 8264898033328603856920) (lf 97318390276241) (lf 97318390276241)) (node (lf 14430134419) (lf 98417296834574) (lf 14430134419) (lf 14430134419)) (node (lf 2056403) (lf 1071986461069115406) (lf 2056403) (lf 2056403))) (node (node (lf 999887088878043286) (lf 1135014319756378152) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 4362543129) (lf 7379535384781250838556) (lf 4362543129) (lf 4362543129)) (node (lf 14832853147) (lf 135804450734160) (lf 14832853147) (lf 14832853147)) (node (lf 139105067049149) (lf 8707745998485074772004) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 11074117765) (lf 3211569) (lf 130850474541136) (lf 11074117765)) (node (lf 6912598055) (lf 1117010368419266646) (lf 6912598055) (lf 6912598055)) (node (lf 1564735) (lf 1080973873275011116) (lf 1564735) (lf 1564735)) (node (lf 16443613413) (lf 5903651734897633214476) (lf 16443613413) (lf 16443613413))) (node (node (lf 10403111059) (lf 3539297) (lf 10403111059) (lf 10403111059)) (node (lf 12684992653) (lf 1116994971833925690) (lf 12684992653) (lf 12684992653)) (node (lf 8486466154191170060422) (lf 9150593983432754987092) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 139104396091627) (lf 87969520418830) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 51129505521691) (lf 878304192119652376) (lf 51129505521691) (lf 51129505521691)) (node (lf 483379) (lf 9150593950447406153752) (lf 483379) (lf 483379)) (node (lf 16443482325) (lf 135805658841102) (lf 16443482325) (lf 16443482325)) (node (lf 16712114405) (lf 882790194729222170) (lf 16712114405) (lf 16712114405))) (node (node (lf 10625756967207516225564) (lf 878307492130979886) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 11584834534455804051482) (lf 1080980469271134236) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 139103322218709) (lf 6493884492663606050824) (lf 139103322218709) (lf 139103322218709)) (node (lf 140204578824415) (lf 8707709976285125509168) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 1122313) (lf 3391803) (lf 1122313) (lf 1122313)) (node (lf 31339370061833) (lf 1135033563021803622) (lf 31339370061833) (lf 31339370061833)) (node (lf 12819226783) (lf 9150422825756193669166) (lf 12819226783) (lf 12819226783)) (node (lf 15504007367) (lf 7305649320498383061004) (lf 15504007367) (lf 15504007367))) (node (node (lf 2080579607) (lf 3482023) (lf 2080579607) (lf 2080579607)) (node (lf 61026184060967) (lf 1117009265485086804) (lf 61026184060967) (lf 61026184060967)) (node (lf 13490495625) (lf 1144052859924365436) (lf 13490495625) (lf 13490495625)) (node (lf 140203907735783) (lf 1062946276330831886) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14832345243) (lf 900827138327379996) (lf 14832345243) (lf 14832345243)) (node (lf 16443187381) (lf 6862945485923151052828) (lf 16443187381) (lf 16443187381)) (node (lf 122609976631495) (lf 1112518861070893088) (lf 122609976631495) (lf 122609976631495)) (node (lf 2023655) (lf 792721500716531744) (lf 2023655) (lf 2023655))) (node (node (lf 106113677893777) (lf 1008913530995081268) (lf 106113677893777) (lf 106113677893777)) (node (lf 35738222026781) (lf 9298275991627431346204) (lf 35738222026781) (lf 35738222026781)) (node (lf 123710025195735) (lf 1071931485486956552) (lf 123710025195735) (lf 123710025195735)) (node (lf 70926620958785) (lf 96765613834288) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 7379454317793767399558) (lf 3260741) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 101716705222793) (lf 131951865495580) (lf 101716705222793) (lf 101716705222793)) (node (lf 106115557171361) (lf 1135039059573309492) (lf 106115557171361) (lf 106115557171361)) (node (lf 16712081637) (lf 882782501369053196) (lf 16712081637) (lf 16712081637))) (node (node (lf 1261038684137005078) (lf 3416479) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 35737416622121) (lf 1144052853481914492) (lf 35737416622121) (lf 35737416622121)) (node (lf 1062970472097415308) (lf 1112510063367127048) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1007733) (lf 990900775847247886) (lf 1007733) (lf 1007733))) (node (node (lf 18144022454287) (lf 131954482855966) (lf 18144022454287) (lf 18144022454287)) (node (lf 1564851) (lf 6641611578635998052380) (lf 1564851) (lf 1564851)) (node (lf 16711852233) (lf 882808885621522483) (lf 16711852233) (lf 16711852233)) (node (lf 17114816747) (lf 990879887542419488) (lf 17114816747) (lf 17114816747))) (node (node (lf 15235063971) (lf 1135014320964337722) (lf 15235063971) (lf 15235063971)) (node (lf 68723570745373) (lf 8264979101420431556638) (lf 68723570745373) (lf 68723570745373)) (node (lf 70925010329681) (lf 8191093033839028895752) (lf 70925010329681) (lf 70925010329681)) (node (lf 3260685) (lf 103362683600956) (lf 3260685) (lf 3260685)))))) (node (node (node (node (node (lf 155655) (lf 3375385) (lf 8707755023276515573828) (lf 155655)) (node (lf 29140078370853) (lf 1008913531800387648) (lf 29140078370853) (lf 29140078370853)) (node (lf 95509714830349899516968988) (lf 8265006123018195828766) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 70925010313249) (lf 8117360100739585015816) (lf 70925010313249) (lf 70925010313249))) (node (node (lf 147337511141389) (lf 3424585) (lf 147337511141389) (lf 147337511141389)) (node (lf 11745468579) (lf 963857191340261406) (lf 11745468579) (lf 11745468579)) (node (lf 869299194305118368) (lf 9150548933142830039098) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15369576617) (lf 990868890010124300) (lf 15369576617) (lf 15369576617))) (node (node (lf 10268893321) (lf 3383707) (lf 10268893321) (lf 10268893321)) (node (lf 1369129474381414440) (lf 6862891440528599253016) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 778311) (lf 1112479277309526028) (lf 778311) (lf 778311)) (node (lf 1007699) (lf 120952453726222) (lf 1007699) (lf 1007699))) (node (node (lf 86440483642843358226989070) (lf 878300894658461736) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 2023615) (lf 9150368772665060474908) (lf 2023615) (lf 2023615)) (node (lf 16711950489) (lf 990895280101228604) (lf 16711950489) (lf 16711950489)) (node (lf 2072701) (lf 792723699739787300) (lf 2072701) (lf 2072701)))) (node (node (node (lf 872488965) (lf 3277089) (lf 108860241739846) (lf 872488965)) (node (lf 125906229502117) (lf 963886881576763476) (lf 125906229502117) (lf 125906229502117)) (node (lf 139101174472861) (lf 6862999537914772619308) (lf 139101174472861) (lf 139101174472861)) (node (lf 59930162274341) (lf 1071931485487497224) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 792721505079361672) (lf 3490135) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 33538124849165) (lf 1026915282704957484) (lf 33538124849165) (lf 33538124849165)) (node (lf 7822338331541218279556) (lf 9371909869724328706120) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16846282987) (lf 1062934181702746126) (lf 16846282987) (lf 16846282987))) (node (node (lf 1270046982769180699) (lf 125357412974692) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 106114751733905) (lf 9297969744653746339864) (lf 106114751733905) (lf 106114751733905)) (node (lf 12544308438262509879364) (lf 107764152565774) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 8389599349) (lf 7231844337501482516506) (lf 8389599349) (lf 8389599349))) (node (node (lf 1318945) (lf 900827139401121836) (lf 1318945) (lf 1318945)) (node (lf 12953526453) (lf 1080966175619760156) (lf 12953526453) (lf 12953526453)) (node (lf 16846119067) (lf 130849266335795) (lf 16846119067) (lf 16846119067)) (node (lf 1139548161054703836) (lf 8707755005684329529380) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1105927) (lf 3424565) (lf 1105927) (lf 1105927)) (node (lf 11745419427) (lf 131956429316192) (lf 11745419427) (lf 11745419427)) (node (lf 4228341807) (lf 1080981569856520236) (lf 4228341807) (lf 4228341807)) (node (lf 15369543845) (lf 8117261023746805940236) (lf 15369543845) (lf 15369543845))) (node (node (lf 14295474329) (lf 3359079) (lf 14295474329) (lf 14295474329)) (node (lf 130304007577765) (lf 1116998270368809024) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535120453641) (lf 1135039061855010902) (lf 44535120453641) (lf 44535120453641)) (node (lf 139104127590573) (lf 990882084149297166) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 51129505521677) (lf 1026927927625547800) (lf 51129505521677) (lf 51129505521677)) (node (lf 1466531) (lf 6641539521041959993372) (lf 1466531) (lf 1466531)) (node (lf 134705007206597) (lf 98416626106394) (lf 134705007206597) (lf 134705007206597)) (node (lf 16980549813) (lf 999883785980477466) (lf 16980549813) (lf 16980549813))) (node (node (lf 106113677910173) (lf 1026927929101942830) (lf 106113677910173) (lf 106113677910173)) (node (lf 105016045559963) (lf 1080987066340999196) (lf 105016045559963) (lf 105016045559963)) (node (lf 9298167940976811344076) (lf 693629111150690312) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 1148555360443547838) (lf 8781532981377116962864) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 9740205152083657170950) (lf 3277117) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 92919941079177) (lf 1135043458626453624) (lf 92919941079177) (lf 92919941079177)) (node (lf 70922862583857) (lf 8264979113515059462196) (lf 70922862583857) (lf 70922862583857)) (node (lf 131407143526599) (lf 7305703363693911605260) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 10268893319) (lf 3375481) (lf 10268893319) (lf 10268893319)) (node (lf 11879702695) (lf 1026943870007279712) (lf 11879702695) (lf 11879702695)) (node (lf 1925325) (lf 806241099449761800) (lf 1925325) (lf 1925325)) (node (lf 1144046262788374758) (lf 990895278289027086) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 14832378013) (lf 131954482839580) (lf 14832378013) (lf 14832378013)) (node (lf 9002857885867424759972) (lf 9297915703657241051164) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16711868629) (lf 98417297195044) (lf 16711868629) (lf 16711868629)) (node (lf 1693419988264583224) (lf 882793493264105504) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 123708011454617) (lf 1135014320561684532) (lf 123708011454617) (lf 123708011454617)) (node (lf 33539064438813) (lf 8264916051025648255006) (lf 33539064438813) (lf 33539064438813)) (node (lf 140202699612319) (lf 8781343808202534502408) (lf 140202699612319) (lf 140202699612319)) (node (lf 3416479) (lf 999895882890199088) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1106053) (lf 3490073) (lf 1062957271447371844) (lf 1106053)) (node (lf 88253503491431971867082756) (lf 1116999922857476160) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 139101174472891) (lf 9298167906335885885470) (lf 139101174472891) (lf 139101174472891)) (node (lf 15101321437) (lf 8781496930589865377800) (lf 15101321437) (lf 15101321437))) (node (node (lf 112711552868493) (lf 3211601) (lf 112711552868493) (lf 112711552868493)) (node (lf 102266259734690) (lf 1116979578671136798) (lf 102266259734690) (lf 102266259734690)) (node (lf 1614019) (lf 9150620990736868098106) (lf 1614019) (lf 1614019)) (node (lf 16711753897) (lf 76974404534284) (lf 16711753897) (lf 16711753897))) (node (node (lf 12416458905) (lf 107212853870620) (lf 12416458905) (lf 12416458905)) (node (lf 106114751783081) (lf 9150287705672744402968) (lf 106114751783081) (lf 106114751783081)) (node (lf 778255) (lf 135799081926668) (lf 778255) (lf 778255)) (node (lf 2023669) (lf 8590589966) (lf 2023669) (lf 2023669))) (node (node (lf 105014166282395) (lf 954870334661230632) (lf 105014166282395) (lf 105014166282395)) (node (lf 9076653869361316282518) (lf 8264952078723155656732) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1117015867253227672) (lf 107764152664132) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 70926889492541) (lf 7231970443788607258660) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 4630618117) (lf 3375401) (lf 1071977664975962192) (lf 4630618117)) (node (lf 8412490009117514285188) (lf 131955624009812) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 139100905906333) (lf 7084387488397454164012) (lf 139100905906333) (lf 139100905906333)) (node (lf 13134604253569890156580) (lf 990866693402886152) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 96767761850504) (lf 3244381) (lf 96767761850504) (lf 96767761850504)) (node (lf 11879686309) (lf 1144008873016803372) (lf 11879686309) (lf 11879686309)) (node (lf 1630279) (lf 9298185943824139583560) (lf 1630279) (lf 1630279)) (node (lf 1941613) (lf 846764694902669326) (lf 1941613) (lf 1941613))) (node (node (lf 981871590655615122) (lf 138551552508028) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 7084346957107568115856) (lf 8264979098121896673304) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1531287651155091524) (lf 16576544782) (lf 1531287651155091524) (lf 1531287651155091524)) (node (lf 8389566565) (lf 7305649328194964455450) (lf 8389566565) (lf 8389566565))) (node (node (lf 35736342749209) (lf 1026927928967725100) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953526441) (lf 9298023790048298139676) (lf 12953526441) (lf 12953526441)) (node (lf 68725987057693) (lf 16576938064) (lf 68725987057693) (lf 68725987057693)) (node (lf 9335178535360133824700) (lf 999889283538616356) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 4764852231) (lf 3359031) (lf 4764852231) (lf 4764852231)) (node (lf 15503515783) (lf 1035953271707844708) (lf 15503515783) (lf 15503515783)) (node (lf 12953575611) (lf 9371954890327439704108) (lf 12953575611) (lf 12953575611)) (node (lf 9003074083391570215076) (lf 6936696424625011425292) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 810733705035399300) (lf 3178861) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 103915460010125) (lf 1026930675867746376) (lf 103915460010125) (lf 103915460010125)) (node (lf 13490512069) (lf 1144046261780856928) (lf 13490512069) (lf 13490512069)) (node (lf 8855504637150434525356) (lf 90168543707150) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10478164998020239958042) (lf 1144021517937393688) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 93091568025198314593337380) (lf 8486213928416270598172) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12618104419007622332438) (lf 1112479278651703328) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 9298276040562678857908) (lf 8191345245313766752282) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 123705863954585) (lf 1135014320159031342) (lf 123705863954585) (lf 123705863954585)) (node (lf 12819325083) (lf 8486529180390187106332) (lf 12819325083) (lf 12819325083)) (node (lf 9298154428528259072156) (lf 846751500762988552) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 70927023841345) (lf 8707755012281399296048) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 92919001391241) (lf 3375425) (lf 92919001391241) (lf 92919001391241)) (node (lf 11342766217) (lf 711654512695427100) (lf 11342766217) (lf 11342766217)) (node (lf 70922862469153) (lf 9150422829054728552500) (lf 70922862469153) (lf 70922862469153)) (node (lf 16711999717) (lf 7231970430594467725324) (lf 16711999717) (lf 16711999717))) (node (node (lf 14429708439) (lf 3473785) (lf 14429708439) (lf 14429708439)) (node (lf 131404458762415) (lf 1117018061578109028) (lf 131404458762415) (lf 131404458762415)) (node (lf 128657491853506) (lf 882803942382665736) (lf 128657491853506) (lf 128657491853506)) (node (lf 1144045712696983726) (lf 103362683437070) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 12684861581) (lf 878294296917508126) (lf 12684861581) (lf 12684861581)) (node (lf 319511) (lf 7379472334386467536924) (lf 319511) (lf 319511)) (node (lf 15101255833) (lf 846775148047990832) (lf 15101255833) (lf 15101255833)) (node (lf 8523849851) (lf 990879885126402080) (lf 8523849851) (lf 8523849851))) (node (node (lf 8265006124671624773784) (lf 954870335869190202) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 35738221977629) (lf 9371720695450234617886) (lf 35738221977629) (lf 35738221977629)) (node (lf 1144037465621479582) (lf 720650715760164872) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3178761) (lf 8117450201319434911804) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1204359) (lf 3293467) (lf 990899678751719492) (lf 1204359)) (node (lf 88255274414894044026257412) (lf 963880284506996808) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 103916399599773) (lf 7379508369780556333096) (lf 103916399599773) (lf 103916399599773)) (node (lf 123709958095008) (lf 891787498379329544) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 918828892453732493) (lf 3391829) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 128655344124066) (lf 810740301567524904) (lf 128655344124066) (lf 128655344124066)) (node (lf 1613893) (lf 1080973874617188416) (lf 1613893) (lf 1613893)) (node (lf 1117019166727536808) (lf 999876091680899084) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 1515673) (lf 107214061830190) (lf 1515673) (lf 1515673)) (node (lf 132504104607919) (lf 8264852997332330070040) (lf 132504104607919) (lf 132504104607919)) (node (lf 5839167571) (lf 135800021008398) (lf 5839167571) (lf 5839167571)) (node (lf 2056439) (lf 1062971565098647566) (lf 2056439) (lf 2056439))) (node (node (lf 122606218076311) (lf 1035935127954047016) (lf 122606218076311) (lf 122606218076311)) (node (lf 3825639449) (lf 9150395794262824747036) (lf 3825639449) (lf 3825639449)) (node (lf 14967087323) (lf 108863664291910) (lf 14967087323) (lf 14967087323)) (node (lf 114852565098911132447113276) (lf 882795692287361060) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 11074084997) (lf 3522857) (lf 122054381387856) (lf 11074084997)) (node (lf 1368103) (lf 1008923977362178134) (lf 1368103) (lf 1368103)) (node (lf 9298023808194401632412) (lf 1080969475228434476) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 15369789605) (lf 76971182768140) (lf 15369789605) (lf 15369789605))) (node (node (lf 1237139) (lf 3318163) (lf 1237139) (lf 1237139)) (node (lf 12684992677) (lf 1008908580776837178) (lf 12684992677) (lf 12684992677)) (node (lf 1035945575462789314) (lf 1144046260170244168) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 200119438647340) (lf 999887084514967566) (lf 200119438647340) (lf 200119438647340))) (node (node (lf 1286173) (lf 878296495538143256) (lf 1286173) (lf 1286173)) (node (lf 8855301943827497287824) (lf 9297996766251510611992) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 121510330785989) (lf 129754385448974) (lf 121510330785989) (lf 121510330785989)) (node (lf 7852564533) (lf 7231970438291049119770) (lf 7852564533) (lf 7852564533))) (node (node (lf 53330676293657) (lf 1144021519279570988) (lf 53330676293657) (lf 53330676293657)) (node (lf 9150449853405299277976) (lf 9298059818845317169180) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1567320846489067548) (lf 135804585246814) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 70927023726655) (lf 8707854084876131860516) (lf 70927023726655) (lf 70927023726655)))) (node (node (node (lf 13355901063) (lf 3506487) (lf 13355901063) (lf 13355901063)) (node (lf 26940786663433) (lf 1144039662764933220) (lf 26940786663433) (lf 26940786663433)) (node (lf 12819325103) (lf 9372062976718496792620) (lf 12819325103) (lf 12819325103)) (node (lf 13208400238163494748198) (lf 8707583855704349605900) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 954862087519223940) (lf 3309933) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 8707709976289488437388) (lf 1144024266179592264) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13490512009) (lf 9298276031209849946212) (lf 13490512009) (lf 13490512009)) (node (lf 1957999) (lf 96762392346638) (lf 1957999) (lf 1957999))) (node (node (lf 121506840682651) (lf 878300893853155356) (lf 121506840682651) (lf 121506840682651)) (node (lf 103916265447589) (lf 6346436651858344083484) (lf 103916265447589) (lf 103916265447589)) (node (lf 14967038151) (lf 98417028759584) (lf 14967038151) (lf 14967038151)) (node (lf 974935) (lf 738678305187987488) (lf 974935) (lf 974935))) (node (node (lf 88521223381137) (lf 900827139937992756) (lf 88521223381137) (lf 88521223381137)) (node (lf 1548349) (lf 1117024659453181980) (lf 1548349) (lf 1548349)) (node (lf 53332690001951) (lf 990866690986328072) (lf 53332690001951) (lf 53332690001951)) (node (lf 70926889590881) (lf 999895880608383024) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 7379382255801213173892) (lf 3178821) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 101716168319113) (lf 954848892573876252) (lf 101716168319113) (lf 101716168319113)) (node (lf 106115691421857) (lf 9150611980239078457396) (lf 106115691421857) (lf 106115691421857)) (node (lf 16175128745) (lf 882782498147827724) (lf 16175128745) (lf 16175128745))) (node (node (lf 18143619768329) (lf 3219847) (lf 18143619768329) (lf 18143619768329)) (node (lf 1450033) (lf 139654084034686) (lf 1450033) (lf 1450033)) (node (lf 15906611405) (lf 1112497968739041288) (lf 15906611405) (lf 15906611405)) (node (lf 16175177905) (lf 1062957271447273486) (lf 16175177905) (lf 16175177905))) (node (node (lf 8117414157133615939724) (lf 963877533244899358) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1515687) (lf 1080958479038251036) (lf 1515687) (lf 1515687)) (node (lf 15101239497) (lf 135801497845808) (lf 15101239497) (lf 15101239497)) (node (lf 16980599019) (lf 87969520812064) (lf 16980599019) (lf 16980599019))) (node (node (lf 1335331) (lf 1035935129162006586) (lf 1335331) (lf 1335331)) (node (lf 33538661785629) (lf 9150395795362336374814) (lf 33538661785629) (lf 33538661785629)) (node (lf 53332690051153) (lf 7305649318299359805448) (lf 53332690051153) (lf 53332690051153)) (node (lf 3178765) (lf 891816085681651772) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1597587) (lf 3408159) (lf 990900775847329862) (lf 1597587)) (node (lf 125906229436579) (lf 131954818703432) (lf 125906229436579) (lf 125906229436579)) (node (lf 106115557138589) (lf 9371846801737359360040) (lf 106115557138589) (lf 106115557138589)) (node (lf 15504007331) (lf 891787501600555016) (lf 15504007331) (lf 15504007331))) (node (node (lf 88520417976457) (lf 3359063) (lf 88520417976457) (lf 88520417976457)) (node (lf 59926672416805) (lf 900814493138354220) (lf 59926672416805) (lf 59926672416805)) (node (lf 1459221259681832964) (lf 1135039060378615872) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 15906726115) (lf 846761396367736846) (lf 15906726115) (lf 15906726115))) (node (node (lf 12416393353) (lf 109964250185800) (lf 12416393353) (lf 12416393353)) (node (lf 132503030833321) (lf 1080958478769815576) (lf 132503030833321) (lf 132503030833321)) (node (lf 8043744303020015894674) (lf 135800692178958) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2056371) (lf 129750962896910) (lf 2056371) (lf 2056371))) (node (node (lf 8191210140627843104918) (lf 1144021519011135528) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8120705081) (lf 7822257242551085383708) (lf 8120705081) (lf 8120705081)) (node (lf 14967070931) (lf 122057803939920) (lf 14967070931) (lf 14967070931)) (node (lf 139104664527069) (lf 8781532974780047196196) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 13221601413) (lf 3309873) (lf 8781650099156684619868) (lf 13221601413)) (node (lf 11342766243) (lf 1135024766928781398) (lf 11342766243) (lf 11342766243)) (node (lf 4362592315) (lf 9371846803936382615596) (lf 4362592315) (lf 4362592315)) (node (lf 15906676933) (lf 6936669403027247153164) (lf 15906676933) (lf 15906676933))) (node (node (lf 14161207443) (lf 3375461) (lf 14161207443) (lf 14161207443)) (node (lf 15906349229) (lf 1135009370343440442) (lf 15906349229) (lf 15906349229)) (node (lf 1035945575395639430) (lf 9298167936022699835476) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 139104396091621) (lf 792723697592205326) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 33537051025421) (lf 878307490654584856) (lf 33537051025421) (lf 33537051025421)) (node (lf 417827) (lf 9298167903037351002136) (lf 417827) (lf 417827)) (node (lf 1810645) (lf 12013535246) (lf 1810645) (lf 1810645)) (node (lf 16712114389) (lf 8117450182627737239578) (lf 16712114389) (lf 16712114389))) (node (node (lf 10625756967207516225560) (lf 900827139535339566) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 11585104751533025091634) (lf 9298113862040845713436) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 123709890928797) (lf 7231754255613330292744) (lf 123709890928797) (lf 123709890928797)) (node (lf 140204578824383) (lf 7305793455477668479024) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 40134926082057) (lf 3440955) (lf 40134926082057) (lf 40134926082057)) (node (lf 10920724719606218145828) (lf 1144040762276560998) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 17114325167) (lf 9371846805035894243374) (lf 17114325167) (lf 17114325167)) (node (lf 15504007335) (lf 738667310071709708) (lf 15504007335) (lf 15504007335))) (node (node (lf 5838675991) (lf 3359091) (lf 5838675991) (lf 5838675991)) (node (lf 61027123601455) (lf 1135023663994601556) (lf 61027123601455) (lf 61027123601455)) (node (lf 13490495625) (lf 98415417606152) (lf 13490495625) (lf 13490495625)) (node (lf 132507192058031) (lf 1071953475719790606) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 103914386186381) (lf 954870333855924252) (lf 103914386186381) (lf 103914386186381)) (node (lf 12685058213) (lf 7379454319987958022172) (lf 12685058213) (lf 12685058213)) (node (lf 122609976631447) (lf 135800424497184) (lf 122609976631447) (lf 122609976631447)) (node (lf 2023639) (lf 7231970441589584003104) (lf 2023639) (lf 2023639))) (node (node (lf 123705863938193) (lf 1026927929504596020) (lf 123705863938193) (lf 123705863938193)) (node (lf 68723839311931) (lf 9372062967922403770396) (lf 68723839311931) (lf 68723839311931)) (node (lf 140202833862875) (lf 74775380738056) (lf 140202833862875) (lf 140202833862875)) (node (lf 14167680482238421270592) (lf 8191345257408394657840) (lf 14167680482238421270592) (lf 14167680482238421270592)))) (node (node (node (lf 7379454317793767399556) (lf 3293509) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 12416589993) (lf 1116978479159509020) (lf 12416589993) (lf 12416589993)) (node (lf 106115557105825) (lf 9298276004821570879540) (lf 106115557105825) (lf 106115557105825)) (node (lf 16175112393) (lf 891789697402585100) (lf 16175112393) (lf 16175112393))) (node (node (lf 1261038683667218440) (lf 3441021) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 35737416605737) (lf 5829873772398985314328) (lf 35737416605737) (lf 35737416605737)) (node (lf 663623) (lf 98415418540040) (lf 663623) (lf 663623)) (node (lf 958563) (lf 999907975236206606) (lf 958563) (lf 958563))) (node (node (lf 52229017165851) (lf 1116999920575774750) (lf 52229017165851) (lf 52229017165851)) (node (lf 1466535) (lf 6862972507520915324956) (lf 1466535) (lf 1466535)) (node (lf 14295834777) (lf 882808893070671932) (lf 14295834777) (lf 14295834777)) (node (lf 17114816731) (lf 999887086797176864) (lf 17114816731) (lf 17114816731))) (node (node (lf 1368227) (lf 1144021520219095098) (lf 1368227) (lf 1368227)) (node (lf 95507501207548606221221916) (lf 8412553054010376405022) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 53332689952801) (lf 738665114269679624) (lf 53332689952801) (lf 53332689952801)) (node (lf 3293453) (lf 8707854098070271393852) (lf 3293453) (lf 3293453)))))))
set_option maxRecDepth 524288 in
private def p38556 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x473e15c822aa397165c2f751b39e020a8c77149098d521ec23f0d1c30d6e1404281850505ee472c7818eff1dc611ac3f08dd312123ac404f8ac31dfa12348e74ac38c22474a484c5050a023bfc46a88db1162234447b89090c121f7c3d98ac323a23bf2561c59723651f8628285011dfe140c78188d511b622c446888f71212223c02e8ac30c26474c77e848d0c0616cc28a87e115d6326c29084c10ec2078c2ca51d389f205ac2cb85ef0b9217343de87450f512b0e7588489015e18245648ac30c1e12328e8c1490b6d473e309860315d5473607090a6a397470c35b88d7116e1ffc2828e351dc6021c8c8813f026e3bf475091c981721eb28e3c53f01a147160139196a387141478051c18d520a5a8dfc145010d46f605c91bb8b4604ba8dccc39011a2b228dbc16b012546d60138084a367183c2f751b18ebe1d6c2f951af89ca46b63af875b0bd542ce26b90b2a357020c3fb87f911ea23dc40987f1024a001c03251a9899e42ca8d3c7db060946960138064a347034420f80d4902b236c40a51a183f60b5a8cfc1fb052d467601c807aa3371354859519983f608ba8a8c8cf11ae23d445b88130ffe45428cbd1850109465608891938a8603428c8c7932319463e08885430172010c068518d855a052c8c5c6b720c2021a8c4d1771165461e1a483470045461683086b6a307096410751818cc2134425d483f916e20fa8a5c02f229545fe27d8098a2fb45ec137838ea2f70a0c089807aa29f010c278914ea12313dc8485045847641128bcc6050a2945de45b88d6a2eb13d404c5173808a12aa8b8c4ed0bd945be36d84eea1e71d6c22d90f28f8f1d6c3e3516d80721374255516b86f20dd40d251698c2217328b3c879111d224e400886d1125459622a8484a2c7012404287fb00ca1fce47287f2a2c323dc468515f8d16164a1e0c33d02460f028aec33d0781456e1bc8375033524164838904a2b306140925157870a122a8aac1e10911454e0ee8488a293452404251518106000c092487991ee21e28a7c53b094d453683187f6a297020c24e9149900221b444051478eaa41128a2c11500ed211e476884690b7241c42d5143a1ee0d428a0c87108e121162f986168fcf1f9c4228350a27f18cc391513d81c2145c2a7513ba2120d4289cc42f0d9d44de3ad85e10f8e0e142b05135a1fa0d42426c33d0892048c3a883a501ba2132899c5570bd944c608d81eea25f14c4391512d88a6122a885c7510732442a895c111019d44a622f86e8a21f1d0c8875121875e11541948484a14f1d4439590570ece227e890889e909b06241b890a710411fae3f5884c86a30cec1a851278eb61dd43e1512591fa225a891d11701fd213e1b88767109e448648388e6a2270e8c3a89112906b237441a511f874e121288ec6c3091923ae47688eaa2370fb488651198202445e3f488f0a22b1dd43d4511384c61d9c888c83511ba23ba887c6bf0f5144361d1875106761cb4103910b8ece0d3c884d0f511d122f6230819a8c17204430587eb1179068629f80d6833b06741c281a0a20f06ec3fc910591ee2092881c7470f55440622a848a901723b440550ff914a232e46e88caa1fb43dc07e50fb91fa202246fc80701f91fb63f688df0e1943e68688806a1ef202487ac8fd108943ce3c087c6a1e31fb44278370906723b441948c7920e231a877c0fd20df0dc48378806a1db1c7c1c750eb8742098c080880d906a237440650e98eea1c8a873c663071d21be4378470a1cb37940a08e20a1c71384870c11b00f533d62618cf4a1bf08ac327480f81e60e3a3f4c7e9101d37d66fc84c31be943761a2875b0f021c8a1b3c34306cd3f167e2878d1f85436e08a807aa1b3111c86bc771077f0cf41df50d589c201ea708c4b31c21434e104825ea1a3241c44f50cf8eea1f12866c6a30f61432e30a811102ce07d23d8c1fb05211eb62ce812e891b1ec438887ac891312341ba848899b3327466c87cf19b543260b390c78a921722862c191218702e409750c182d642fe01f8092a17b11543e350bb82c642e601d8092a16f14342818efb1e1242d624890b38aae12e2858c2d309f600f404a50af91a642b6472887aa1570e0c24245518eae1542854c4f9007605c4049504f807e413a853c8ed10a512ee24884baa14b00fc27a80949077237441d50a3805a0a74042830321431fe447b883ca13f0bac374509d810a1f963fd87e510f6127a84dc3a7090d42663fe909791b622c284ac627093d424e3138031093d146e28d8722a1231a8c277508f8d3a13ba846c2010e45422e16086cea1130434067508790fe20b645b882ca10b1de43d550838b3e1c8a840c3c7031e04b283fc5a309dd41f6129905f805a417c042507b8f261ae283cc03104b213140268064a0ef0ad454f5075850201e2839c3b1091541c647e88e0910723d4441506f920e213a836c0210032198425d506b84f601e2834c4610eea4152833c7f720cb23d4401410b82160e3a831c8f51025418646b88b70ffd417e109905d8ff6416e472882aa0b310fc19e83db077d415e28b854ca0ab1d6c2f287c6a0a71d74122838ea0a3116c3c083d4a09f13d425446e58eb61b94826c24d0cd50c7618e808d05ad412e1c9833b041a0fb41a7504984fe09b41c74cc58eaa1d5c6625047887e110462e50458c3219523b1c7510ec5) (ReplayFast.packedGroup 6 0xa8c2848f0d11a2235c78387930d6e233c46988d511ea239446d8813105622c409381250b720ee4059800b000614840b1803b01ae0344354834b021a483c6ea91831d89235e27f850b0a0e3c2446890a91e1e074423591be91a306447518179054638dc46b86b70f1e3c3a289c0070a12142c27f8f0d0a0e3c2487d8513026e234471b8ac31e0e050c8de8ea291a304dc09f814b1d4647247834513800e142c27f8f0b0546142478685071e1243ec8c58e3715863c1c3c986b711a2235447b88db107a22c42db92110bea058c289521189fe142c04f8dd50a123c34787846b060a0c1c16c825910023b12907c2b9241b07ec14a518b8546462c787520b8d520a4a420c86d108148261ad822aa3171e3c8c550fb800e142c27f90fb1dc947d630791dca3af475c35b51eb8d52467a470c8e10e1943ee003850b09fe43ec78551b9a3722eba87dd0fb000e142c27f82a323d63c1c3c9814923e9481e01d81590172035a8fac6b711aa236c45885b70c0e3c3a8f7c019045d47ae003850b09fe3aca8f4c46b1eed208e45d8822a1f7001c285850709fe3c2430790faa3cb04ec72250fb800e142c28384ff05ee122487d84f91e123acc2cb8469237e04dc09d85cd0b923a8c3a280b90f521dec09951bf8a0e13fc2858f090b2e142478684f90d5205c44ad84eea2d3131424e50fb8a1613fc71b8f0b1d663c3c152878f230a46fa860c8d111ee4792034c48f09be453a033c6230d69001e0038ff70a0a3b8a000c0690002019a85dc7fd0383209c0e0488791da221a45cc8eb1171228e47688a29cbb07ec11848978d5a1aac391487b8b2e45a2414c86d1051219e35386a50e45200e23481bc8a2704440f64405891e00e426e84a8837314fc2e34007800e101428281b8880b3c04003878f1e0906e6811878f204d009687d8896800f001c0128ff6813705c48f34025800e47a428981b9000e0bdc8118efb0d6e143c46988d52042239446d887b1162026c01290bb203e13942028f43028616dc2dc85f50a4204440b1803b01b207b40fa83a7032a1212202c19102a6430a012c4f902d618442cb90c10b92024c8018521004a00f425086271f41026e00390230d6e235446d88b110ce234447b883d0fe2233c47a88131df6143c8108511204a144c0dc809f1c2e200c72e901f0d52026c7a1819102a6168c097801f09dd026e28890250d5201240a185b90a421014181809b024a02cc001806102c600ec07a80d0880b094c12c91ef1f420d2c15c81fb080a0ee414a51d98b4604c272ec803000e3bec0dc851320461adc46888f7107a143c8108511204a05ac30885970b9a17243a290270f5211ac353830505b239725f6c201052d200e0038efb0372144c04f8e170092408c35b88d111ee20f446788f51026200c27384f9011e407c8ec9027091a11ac5f6809b0609476677d850f204205e40c8809d1e860b640a1812707720a4a289c1b9000e144a864c7c10bdd39762cb85cd0b9213bc3a280210f521dec14b4513a04639fc8fa8efb232e464409f850f005e407c7a190212006167430884f1219106e600391e90372476428980071cb9479e01e91e6904b125439148018d52480a0dcc00723d2144c8f591d9000e200416c8efb0a22026c2349023204a1adc35488d111aa23dc46d8825107a219c0dc83070806101c07a825307720d2c8f7829704b2006400980751c2d20062348305107a23dc4688800a3d7144c00391eb23b1481600e80cea4070ae43d8520183f60a3a8f5c46905ee408c0578efb0d6e00cc28888d111aa409447b88db0d52209441e8867060a100c20382d901360ee41a58293052e06e4046801d23d547fe0fd822aa3fb418c46751fb8762120a8fcc5f90b6d47de1a58218a3e70ebc24248d7919e235c47a88b710261ffc0928003011146ce00c91c09cbb11a40a48137204647cc80f86b7007602e42ce88d50266236c1dc886708020d2c0d04e43802204ca289c0070a2646cc09b8f6d08d2390c0a281491d063a0435b80b90b3a234446a813311ee236c1dc883d10ce1004183834b034200d40208dc104b239728fad023231639fa8f9cf6d02763d0a8f8c5210b7147be7d091ed807a473e0fd91cea3d30a8c81151d9800e3db28d9c0071cfe144c00380870ffe22dc46b88018d6e408a3f0c8db10cd144e15182a11d0506fe4368800800f14148d987e11e023b8c35b88d7116e1ffc46a88db1162234c472887b11a223dc3f888cf11ea204c28285011dfe06fc75881911d42476471a8007026e050c77e86110b2e13e485490c90b92027c77885211ba61324015849c800f14142808eff03223a842818f0302f204940598003000e1aa40b1803b23d23bf42dc85130a42374c08680d0a3d3058c2cb84f9215213bc0e88f0508d6256a289c5b90b6e148428980d101ea018a8ecc13f010d06fe46b88b70ffe235446d88b110ce234447b88250a0a140477f817908d2476477e8597237e38d48f4813702763a8405c803b02663c141dc8609080206fc1a591eb81ea033a8f4c50508d2234447b882502f206f43048f04a3cf0ae404c482791b6209a8f2c83d0609390e0a2813b1c85478e35491a1852e468414951e191ee22b28efc6a90dd5477629f85c8a3b71aa414b802109dd1f8628291b30fc23c128ecc60523a1475e46a91d5a12e16da8e9c6a909dd)) (q (ReplayFast.packedGroup 6 0x904977c45705e94bb62fc85b2a5cb13ec97252eb80760262974c6610d294b9e27d82d3007a0262972c2c101314b8e27d80a3059a025a970c66509794b7e14e8084a5bb0804310454b8a9614842c852db85ce0a4210dc0b9019e086c01152d9819e1d3406852d7a1e2201c08052d588a21212969c53f01a54b461d48366a59f1a8434f8722a59b033c068874d06cd47de290849923ee034a965d2130e461a8427752c9891e13cc27752c78e761eaa962c5a707a604ca961c25300c904663308118a327010c8c952c1856a1b3a952c4f3254945f634e86f122f94afe05d851e81b3007411740d381b2004406952bd853a09648da88f723494aee0fd9232a5731a8c15a8290a56f169439152b5919221a431552b389ee1b2c7fac79f0f32484c7fa8722a5630b1c13a8041045e0074068512f89ee18f431992130b9a17243cc912ea55f0a7483c88f7236946560219194a55b13ec019809f25570b0404a52a9856a0a0437b8332a52f0aec0fd827b252d4a2e35182b525154a1601c92848c97011432584aca27f18f489f52a785b20c0a952c63f0a861292951c54309594a861ea877b0dee1b4294fc20105294a7634e86f10d9d3fee29985410e4504662888ffa82170464085529b91024a660df8082a52f00dc94ac641045d4a4e37b86410d9d4a4622b83d4a51f00e42a1926aa51b1d143d5528b89e61bdc31f86cea51300ec06b5287807a0b14048528589a6015403b5283891a2ab2940c38f01db03a40768022a4ff094c181527d8f1a1aea93dc0a3056649d40098090a4f3005c03b527788ca07ba93ac2b3243d49ce33084b6a4e312a4253926f8a661d2431a8722a4db150c253526b89ba129a934c0550045499e3c686b6a4cb155c25b5241a482127a931c0d10e96089c1d58366a4bb00f492e52618fd2040292fd22900e9497615c8090a4b70acc04850bf89ea42fa92cc2b32149495e0b18090a21707f4885525582a2430a929c2e9071d49460fc8022a49f198c374524d82a242da925c0130521193631d864d0e45492626d84a4a4870104921524789be01f291bc479246d48ee0138082a38b13c4021923aa2fb1984374517b85ce0e3a89ec2a52369043e082810f071d442e31b865b0c4142de05c80d0a0af198c128504584f601ea485c66109aa12ea13ec661097509ae135827d071d241e44d852691fb165c89948fb806a45f247ac511216d23b6017909c91c70a948e2484d83522132470c72d2215235e0a488d691bb00d48bd48bb8eae44f243ac7552089195e3aa86568cb31d5432c46538eaa194a32ac7550ca90f0e19e83c2877b0cf41de454d8eae1532436c75720ad1d963a887648ecf1d443b3454f8eae153a3ddc7530f750d5619d8354869b0cec1a6434f86760d3a1a9c33b06a5219643a8864906f21d441b481190ea2042428c8ed10a121ae436886a914f22ec453489b9176226a40dc8bb1035230e46e88c29113237444448c191fa238245bc8fd11f521a647e88c090bb23f442e481991fa206240ec9071039215e45b890a90ab22dc434400d91ea0032386c8e30e190dc642b837090a721541b8485190a60dc23f1c85106e100363f1800ca2db123c8b650cf8eb6433a8b9c48f22e542f63ad90bc897f124425f44b7892212da3e1c75b0f851f163ad87c48a3f124c28f44a7891e129a3e4c75b0f9141363ae904c8cd71d74335504b8e6e412a25ec491097912e624884b88c43125431044a5891e1292256c48f095912ae24784aa8953123c25445618ebe1582866c2bb219933163a88cc4a09f123c827428b803a0a2c0995245855e1ec2921c38f021e0d6c067524190f21fc291fc2af045d48f613a822ea427166c909514f8922133c8a750c789e2431a03fc0a509ae01fa321c6350c861c8a91dc48f0a7612b291cc48f09b6453a91bc481245148d605284e100fd48ce020822ea46300bc1558627213948be3bd8294a4530144914522d88f20bbc19b522b814a01fa912c09f244948a6029838ea36f13e48db5227893e42bc35a522589f205ac01980928feb21b43fa5223891e453a910c1570f5901fe08d828100fb01f4007807ea43f1aa41758290a43b1e4c2db521b809a4692838c3710e1a41c4428423584f20e3a116c235002608b290cc483074e485e1d880cea42b0ea406752138b321c8a908c4e100ed47960bb8a70a3bb0a0c1c751d7a3ae05148f251d79ca604fc794485986e221d442c51bfa37e050c0a48f28a37f3dbc09d8f44a20b0ebc2414f618a6a3ce62a2872297db1aac5f648ada20a22b2792c69b0d32186c3354e4f8e761ea271fcf251c9e38fc09e8e729e4b3c9409c81471e713c967b081411e4923de3f887f991ee1fe28dec46f0f1a2b227fac49309dd3fbe7f7878d1fe9414614b8f4f868a414246dca0714261f4450748b19162236c43e4e91875e07d2724cf4f1d22050c7244f4f827e052c7a751ab8efe1f1a795c7930d6d395601391aa9c8f1dac2ca4e3d9c7a051409d81491c8d38f672a814b028638f272ace55027e3caa8c5c79323ad43ee046891c91cb20f418348d78f22234630385b687ab0d141ea482b86960352409c4690609144e3568722800f001c28584ff1dca43ec003850b0a0e13fc7848f0b0a2606447518813026e04fc0a18e371e0e13e4308859723b9204e27f850b0a0e3c240c88ea302f2) (q (ReplayFast.packedGroup 6 0x51be1528084a8db0a948cb45b3893a22c42d9546b8c821b32a34c147253316dc94c88b4a35312448d44701a29a020a2e8c47b04e20ce2297c5d1010d14a629787010a51519e1cb80fca8cb038443641038b561cc429740fb82060db407d52e180b24b827fcc0571ff1518e27a84a6a8c3118409a545f91e61d9aa2ec5970bd547ce19391f2a8b700fc25654598222034aa2bc1150b29515602684c500c5514e00e801301a9514612f91110ecd513e0fd8232a89b397416b544b8a0a3ae2a24c32d0911511e28b852aa88b4e741a95443892213baa20c5051dd550fe11d90718c3241c29f1c13927c54c660709318a87b0c9c34d543b8762121aa1cc76710d223a2a1bc2090416101aa1ac4cf094950ce007930ea8630c8424450d581aa005c86a542f8082035400e8230a85b0a9c044542b94ea29dc24c8a7a95cf2b3456c849915cd31860b980d298671cac3b24c2f8b7a1d143d34c298bca11843e44b6d89f205d404c4b6b8ea20e9406e885087e70fcc1fb83e718c12da65b58c2716d20f645b64c2796d60f741f18c2883430d0c1a481a096d72dac61383ef185d30b6a158c39185a0f64619542ba85630bc1f28c28a8570f7c1f88c2681cf175c98c40e381ce038c011542982ce152402180d6a84f00bc042528986860d249444cdf8a0a337aa12c2f105e60e3aa11c6350cb64b729b0d3610ec950863b8844926574cac47352f58ebe1d642c74fbd805e4bd2075c0eb00453e461a3820124253e0615682ab1f013e367c88fbd054e3e327c8c2a1053a3e42a0fc0490139507622e84592381506e29e92128117022c16b80370155506601a803b01553966152829f054639629a9c72d26a5505e42d88f8a82b00bc8a4849ca827141476a541189da503e3ae875b0dcd5036014940b80920192a04c4ed09ca02640098294a80f015c25d54058082033aa01c0b7019d4db602080d301a20d0c9b65401a45201ea9ffc5150d6a130431184aaa7fb05549f553fb828204922e8d0990b69172e2e584e50ba14fe6017938aa69700cc9a553f782ea0b2404b5185a30a02229fac2c127e71a8c14a53f1916216e2435c86b11694fbe08993ed86b2033a9f5c4e709ca0f249f4c13327cf007414a53e582824f8e0178082a7c302e41e48132a69713ec9a553df86a643dc07f53dd847609829edc67d045d1b5639487628d9b1b3427386d4a7b3017c88953d781be0e5c07e88071012434487a854d0e020d42123c023230e091c1c753d581ba06c408053d38eee1de427753d180864c562679314a79f003c00c8232a79b136402a827ca797123c27884eea79313e40b585c8a78f132447653c58d5249129e1c7750f4d4f063968766a77f113c1ea53bd83c2107c24353bb8e620e741f88350a7733da43c68f6aa76f117c37090cea76b1d1c3bd83d506ea115c8668366a7671b743e453b181ba03f29d7c69d0da14eb63ba87c6a75719b400784baa753028c04b53a78b2e13ba91ec04503f6191c91e53a5805a0aac04253a3858a02629d0c51f259d4e7e8b885eb08c21f129cec83510914d369a690c2a72f097c9cb862aa73713b4367539982ae16742e4539790d220c29cac4ed0b914e4e01d817101314e462d1938f82b2430a9c6c0272717051c0415389a12e16ca862c15121894ac632092b0a70f1d6434953858c7e47129c1c63f253914de350869f0a8e14dc3915381a2ee1ad29bdc50526f54dfe013937d8d6a41868308084a6f713fc7715379a5b21c8a84ad09510fe4dde8bb933a90cb21944665375802e01ea9b9c5a303454dc627a928ea6df1a743755207807e481a9b6c0b7071d4dae08b80d0a6d300240325079898a00ac83c5211822a48429b3c77b07a94d9627d92aaa10f421c10952418d5e001a83cd0790c4e49029a4c5a1269118e62d0859f0c714d8e01d84f524d94d8642c88f2a6bf1684277535d8062189c250535b83f64b329acc55b09714d5e2ab84d524e54cae42d83bea4c71284290932aa3eb165c0b891f4a40f02e4903926322e949b626d926ca68b150c9a250b380aa124485953558f1a181c2dd535387321d929a8c5cd0b921d143bb8722a33712448cd445b8f02116c3e2534f826a4c242f9534d88b204ca9a5c0a1059a025231cc6390c921c8a9a4c6ad09dd4d1e29d9345899e129a9a1c64704614d061598098a67f00fc27a80a10566025299ec03f09ea14ec26d84a6a677189c35a53398a4242b424e53058c1e171a8eec26f23b9047e08f9304a66f1f94044533589322822999c539259d4cc62fd85b4a65f0574996c0b902653b963f887f92475157605d855d0a3d046608c8ee4a65702cc00580d70696085a994c21f00454c9e3239172a64b0aac35a532382fe0492990d3210a1221d2990c4b50a0e153298fd2cf09dd4c764618898a637141c98cc5170a9a14ac89288a0a62f13cc947531380ee4c4c03d531589e649b2989c28101594c460899228a61f0064118530da1e220bc131530b90ce41fa984c3cf07a61f12983c6eb0cda1bba97cc11702120e3a7fbc63f0949046697c850b02323fda86dc03521b542de0ae90b6a60b041c1c74ff980b20e3a08cc50f1ff2155c08c84b6a60702e4980c03525ff14fc08a80d0a5fb154c28f523f83f648fa97dc69d20fd4be628584d51fed4bde0248062a5eb1f9404152f38d5241fa978c291052a) (ReplayFast.packedGroup 6 0x415aacac01323815026331869884d30b3ca4b423584d208d2742c5031d09390e29f9594907b20f4183415f857a0f240af93eb2812390c04c483da2c220f2ad2c85d0fc5568e05c815901a1568605c815b2809567e2ce8130aa33168ca8c559d8c8a1c8a9a8d35109dd566e2818e6c9d2b140474a559988de0c1aacbc1490bf651d44568802aac713e4ab15595a83617243d19212a8371734a0d85caa65f167499755938c0e11b40de532984524ca206cc01101b15646a8c8176ab1f4264044558d828216daac5c35f02ca562623f843aab0f139427686d0a8e313dc36694710da55616240827f0671560e3d286cc9bdf37bc3018deca5831a8c960458f8bca17a42c74f7f8bee180c7bf55818eba12faabfc2cb29bd4b2e27b92caaafb1bdca35557b86920d140994f5981d20394a024f239eb2050479155798bfe182482043ff811253841ff55778b3a4f82abac0b902b601041af80d6aae7169c95b5291852a4a441485571893a459e8b3851491f71a8c47d556f89ca55b627686d2a89f01041af944ea6674ccc2e7508da7d64232ab5c015004208aaab4c74b06cd54fe3af80ef071d4e1e3ae9386aa270e9ca72550588f60ce2846c0b902b61a8c84650878062421a9efc2ad29114ec61cb93dea4e3136c938514d8e725412613c14122990fce1f98c26a40f0e5c9d8510ba40e442a47ac50911e9460e0149182aa230e64a8855038e5e540aa51c13d294553d639487669f030a947c053ef806a4fba9dec3a727794a4e163929291c30cec47054f3857e54faa4fc4532a25524e1cc94f4a91700dca49547f8146527a3ddc44b0f75508e396948a8d571aaca1153f789f24fda91ec2af247949b6021926ca76b10549da53c187324f0297ec59f25f94d160219344a72713e49c9417589f205d2a31c42129e5516e351947ea5bb00fca31510b89ea516a57ec6ab25b92bee352910a95972bec56587d915f9537e27b94deaacf029423f8338aacb115c17a82692465558e2ce9442a6070574981554780aa551aab0c46f0609557e22882f4aabb09ec03e48fb87924f9c096421b80aa135c86d8491022a00d405c815125b2086c06788dd06ce420447d855b031a03ca47dc05511ba23ec829875f0979556e05c908108fe05449f083c9056213b4a87829508620a4c0c6801900260d641235211806a48429f6c11727d955660a8818f2a1e113c0f755578532487aaaac2eb0669554e08780ceaaa30baca40554f806a04349265129a2521b9aa77c03729dd553608793ecaa97165caa4c6110b9142369f083c90da21b3c96285a5052a1d0c846554789ae436aa4bc041292d192e2a1864aa2eb00fc8ba51c982ba4722aa2c045268d460e19f833b2305369e2828da6aa870a7c99d53058b2e4c12840c1552101550615883c505d20a3aa9fc6a32a7b0f14149553b85c2428aa9cc11f00f54bfe08a92fea0eb00e426f9074a3eb13e48fa553791d6217aa9ac021052154ce47b8000aa6309d495d552f8182008a7fec4ef104b124c4124eef9ffa1414777552d8a060462a95c6a90dea427aa94d06d243d549e27f8118aa4b18fc2a19524a18b168c862552589e64922a91c4f3099e3fdaa90c6a30521192e279864aaa3f00e426984a6a68f13c49a35087a10e127aa8ec5050231546e14c8290aa3302e409a55178aae1632a8ac6232389544e0e6943aaa2353d48849352aa1f02e4096525189220164928550d8ab217b29e2c2eb2789542e3b88794aa131cdc1a84e3f9c7a38faa83c5d728c954162d69446aa070fe4106834eaa03037c07e54ff90b6435aa7ec0dd228603e2a7dc05f04c553e611c825ea9ef1ccc1a854f58e5a0d3aa79c3a729e31d1c1b354ef84e608baa76c77122b953ae22f87c8a9d31d94a73c79527f722dc474514da7f6453404347bb8ee61eea772c02700923b9403254e588a6121aa71c3ad0e820d9aa70c7e10ff9537e3d286d0a9bb24940115165876645928a2c0352289428618390a1010d536e12682f4a9b3108c24452ff806a4dd497f47df88d61e443ef54d7828e021aa6ac03706ae09dc1154ff19fe20a8473d54d3857a2db20bac175297905860b08098a5bf01dc3468074a01f00b496f4ef7a01e3bdaa68c7a30e45533e1af822ca99b096414e8306a99702d406e8124a7c3056c9f05439a87218a2a64c8e90ecd012e0258060a98f08cc340822a84f30d5c13c822aa98b056485c54c385b22002807c505201d52f601e94bca9830af404c54bf89d61bbaa5ec2cf013152ee37086f8a94311aca5054b98fc61cdc3f354b78aae51729a7c5570b46005c9a754b580aa01e2a59c3cf051d52c62738294a95f13ac01154ad822a01f2a55c7b515ad47be00791eea95300dc91f54a780aa12eaa52c0f50001528e0be8126a9431e44201549f82d20b24048549d817a0634097549b857a05a404854998292200aa4bc35f0455525615b87b0a927099c0fc822aa9234264043548f8a06140480c539b89ca4e6aa46c0390955522e1cc8352a9131e4c8c25487867a112442c54858476195e30c8656a9071094246548187920a4aa3fc2bb241951f634e84f7274e46ac277547b8c8213ec169929ca5430acc27d86a3012a004c148829505d24a82a3cc4fb05aa025aa3bc13d024949ae01984f524d551d60a485fb243951ce017849ca8e313dc27686bd0b9d)))) (q (q (ReplayFast.packedGroup 6 0x58c461b86f51e295a66776937b2d2f1bd4974568784ea23b43119687299e0462b43d6472d0e3c3ab47c7ff22ee56c2b23c481005e02143fd87f311da188c91880a52c8e14146fc8049234a59ec12996778dea4ba4b2cc50b1f41591e476862304ea533cb4756318c2a58c2833c6f50a0a59c46a1d5b1023112062408d432c8e1414833847f05564254b3c56479a86120413a95bb20cd4aee31192baa2c70d0c1a28430a0cf0ab4a8e4481acb2350c24090669f73140c9188fb8a0cf1414b3b4481acb2350c282967b005e350c28296590dea48d40888481023211fc0b281eb02f2419c12991632c8d419e19b82d92d2e46d4833941ead2f1414b2344818a0a0f5c3c7969721961204b4a569787ae1abc246850b24622b5426a8fa0ad2b04440b3853f2c0a58eab32c2af0665490e05c9242acb309d46a196590dea1414b389695058659929b4d369292d596613a8d432cb25a3e9e2968f2d2b00bc28281192d271e3c8cb568f8a0a59c2aaac2af0529425615892269a87350c84a829905560ab47628ec108fe5a44913c6f52aa942566a1802f244e425476252279a8600bcb4786f5244e189cb48c5031d995a3e6a1802f212a5a2426a8ad0ad1b189caed9092ad1313fc7614d4384ea350c15696890dea57d415682752d17140cb345689855a0a6413a9659066604641759688ab17377cb3193c70c4613fc9748f049a8709d40888d430dea562c0179663244e5a1c31194cf2d13140c77656878f1e5a160179196acc7140c7904d43822209d46a1958aa67302e4b0952e989aa4ba26a1c2752cb201040888d432cc62b4426a878f005e4ce2b31cad109aa4dea99cd6630d6e4ce4a17c4ff1d41350e0888275246a377c69f8d43278e140ca0a862309fe3c84290942f1e0a242c916968386b63fe2b40c6272be559fe8628ee8acfb188c91f54e1a9c2100ab3dd2312cf314447d95677a4623ed299cd24d2672234ab3ad197153e1e3c1618118ace746d447b92f6ace3144481e54cf8586533aac5cf0f2ce221fc8bb86b70f0e1e3cac55671808200bc24e94730a420d7c92681191d46598e3c7813f2309596623f9662a13b188c84e409dacb20a6419c833504a60b6404e566f8a1e3ebab36c19102aa0f248ec5061805e41823f7cff9216902760248ee5234a04dc3f781f120ca0272b2cc02f236a01243fb87fb20ca1fcc031806501ea094cb2c566ba4623b12ac5c1190586562ab34d5bb1dd9599e5f68722accb0104a4b816506be044490254b589b252d2b31c2c306714f7e0a593deacc3596c3a1869aacbf0bac35483312aa2094c79881411dc959763228747045954ae33d952aacb71a6c34c861b0c9d59660f983372caf05e416c941eacab14448125653855e0cc2b28cec32c9f1984a95564d8c4e1ae204ec1790139592e0a388d18f1a2342ad0c35f2b4157ae3b483650a8a1d3a289c29717da144aa39c02f093e51cc31195eaac930ab4afa5647a46237e2b22c7872c6154ce12c9533201d590e9e68fa0ac8317ec2db563f82e6172ab1ec62726f9567e0ab959eac77185429f85caac73044430a81670b9607bca3180d2876f1dac1db5613822214fcb095323898a486a87bc733072e0d4487b80fa8e0304e43809322ac6f12540fe8022ac6b0e943b3532382724c8a7f1d0b31fc54e069c087feac671d0c3275617822a585ab18c16d0b953e9e14e8fa6ac5f0e9c1c750438a061404821562d8c4623b2b15c4ff1f9d58a63048514ac4f0d141a391c0a0d700dc83556258ed6164ab11c163019d47563c991d4ac4315141b280d49fa3140c27f8fd09fc714047f1561f86b6034ab0ec35b076d41ee151907aac370d641db5619a3ba042c03e56178a7e1652b0ac6030a29584e0b380d0ac230444b07c16506be034ab06c793028616da454c8a9102203f2b05c867225158263b5838eac0f1d642c95605a9e2034ab01c7870b95580607a80d2abff0f2c39155fda8a60a5a134c16f06be09a49b4c01d2809421e01590930c4e0a7c12c8881210e1fd49b455fb86be05bc01e80d301ae03d400e800104a609a2afcc4550f91574e26a95d2abef018c03280f504a650ba97ec53525f956d629f95b4abeb56ec08c55f38f1e1aea8bcc88f22f157c62a98722a5fb02ec97e55efa90e22a2901c4e7240557b62738290abd31cd4af455eb8a4250baaf4c2572569575e01e95d6a33300f415c9198abcf035c00e8232abcb056499652b58c324ad432a55e3919623baaf0c4ff1d09577e46088c910e9574646388e70ecd571615e95d08227044cae255b3ab6621faaeec4290461411601b84e12089576ead6887eabb314047e655d7859e5742aeac34906860352ae9c6f915a157460b78090ab9f00d408380b701a109de8ee95be84cf09dc133838eab9b1ccc9d855cb90ce1baaae4c15b02651006235878f0801571e072838eab8b0d6ca0248138546204aae1c4e12a7156ee0fd95baab8309ecadfc4e121b556f608380b701e556ee15b9496900705fc40155b98062189c14f92268937148424d5209806e09dc90455b7803a08aaa27c2b7289d56d61af8c60900704ec4014cf799ee33ec2628d9899ef13242618cf6ab6745dcaa14f2b85463caaad8c78f0d6d56be3039026ab5b45dc35d55ab907a1aea04dc4f9013556a609e85b4ab4f039405e87ac82c313e40b0505783fe) (q (ReplayFast.packedGroup 6 0x4bda84dc2eb23bd419e20680ce9bbf0d8c1ac84af071d350e9f084ed290123b616194968e43593c7ba44af8f824bf4ae54309895e1c846ea9651095e1c846ea8481005e02040548309246237e447680850ffe45dc13a8d4320ce59926a1c2c309aa2a7a476c27505320ccc197909b2ca11c86257830901021204054802f0e4201246a19673236a23b407a87ff0ff6188c42a87f3215a01941298ddf27564f1c28594cf28e604641a581452be6409a9e3c4810a163db29d5c4af0102120405483090e42350c6ef802f009246d43fd87f300ca094c4768623275659c426a9674a7571bd43308333066e1bb434982c308aa0ecc2434ddf805e01248da87fb0fe6019412988ed0c4648c4b3b967a9a8748c414c82ad02325a9413a8333065e1bd423a924503f61ab414787c50812103c116867f0cfa2b5456b8ab115a61f2ca884721890200bc759966b04ea57d44769415010a188c29087ff0ff621543f987211df60134a6795fe8e4359acafa802f010a1ffc8bb966b1e1e135454f82c31a8512be2828481095e0c2404080a9005e372439080850ff2223cb148dde8e4312049188dcb04ea0a649d544af8a0a0c240408481015200bc25780850ff213fc44794ab095e1c8413a802f010a1fe444793c70c46140c24096492c6258a4ac55631810a1fe444786f52c615926b4b8eba8e43140c9188ecd0a024d5c76444af89020a6439084af04ea4eae19781fb051e113cb244721853248c4240872104ea0ccc197909b84ea07ec147844f2756102484d53ab845a08ac33f93aaac9307ec02095bb04560d6c2434721ac9e5a42184c3090e4259246ea96518a16385ab24d6490a160bacb2a5649890200bc759966b1df609d4026964911da505404286230a421ffc3fd94cf10aa1fccaffc1192bee05141a58f0f2be71e3c2368406aa63141427f8dd2a5770a6495d54ab9d6258a478247218a0a0c2428182eb09fe3c0a257d2312d110c26a9884d50102120405494ab061209d4afa88ed153e188c186830b05864ba456081192ce214442368f74861312bc35784972be62a7cb3d830d06121c82af9d23105321444b548fb2a95759acaf982751e1e0a641568119278a07ec1748f0d2bfe1f24a558f08ac7b140c6ee553189aa020424080a92a6257ce54f830d15a154c6568952904ea0ab414c85050dea54c4af9888f2c63140cb05c5150c123c82af9c02f2d3554c613a8505090256ec75755298a0a48c4b284e1f9c3e409c2628e289c3f130c2648e1ea8a31d643278690a80f0d141a38296a6fb052c09f8f44a487054492151419b2e131467c4e0d874651426fad0f5228114c6330890b24e64ba434c85550c8a1dac4339530890314c49e28e0d0a62120491a8df51c521314b2790269beb501c24085311c1a48d49be8df5005e54a43ff9177105a582c129821303ee487c15895f2ac1712046fa85311c1a48d49be95290ffe45dc37a960b2be757cc08c560b88fe56b617582b106611c86939875f1216198497486990ed61da432787210d4a54c68948ff8aa5337d4a135407a46a383429884811bf21314b50537d8dea130431186271bf235a46b384c51f42198493992e9280e1a442aa90490ed2582a99dc2b1243d383624084c9098614c46fa802f246a02143ff87fb22ee42b4b278e1f1bee189c9ae86bb0a421e1c3c7878d1c1a58c470c45319bea00bc9be85310c4637fe15795309be756b43ff45319bea14c4158802f2c7a12046fa933b1bea00bc6f99235010a5a3c6ff533b89924cec08c5061a0c21ae299dc4c9005e59e4b498fb48a6354a491a85311c4e14446ea4531aa5212042618df5098200bc04287ff22ee4cec29846b78a0a3772298d2351bee33946ff86b50d6e188c3c7878d2d5a37cc2988dfaad67193c34b56798c4e418435a55299bea00bc042848109921ffc8bb933b2cf23b12707c0192a5137d61558299090237d47075529802601da6fad3c52d66130424b92351bea54a46fb56b3898a132426093c52d5354a47d04e0f855a5aa408c96a90902132415692350a06383ab58c595002e19bc25d4df3a46a37ca298c47f02da458c29844bd80aa12f2b55c1950bd957fe8cd9265001e015c02c875d045609e41a1838e8a6305b423f96ab2b1258c421b874d0a6257fab55c79d0f46484c39185310aaa147c00b84b8ad53120415596a92d0e1204260922b05565aacb4f56af882a0a52b56c65d15f95aae15584c1099213146b48d671f4204442878faf2336184c2ab801900ae01642c995412c115aa6b438ec5099248d46e554a984e652a2b53c7872c615a760b3963a8d671e34359565780924bdc8d280f504a607acb2b832ead331d6c376555ba7c213a4aad568b86b20e3a240d2312d3a120476296518a063b3427f965089035a6413a969d09020ab49e2968aad3b5a7428296a5a4625a8e288850b1f665a86b278fa0ad3f14146fc569d8a0a5a62b4dc8792576127ab4cd5f509014da61af9368abeb0ab4afa568784ea56eab31c10f0b26591e3b58ff8abeb09d4afa4c97803a004c06b4481890248c401788ed010a188c3fc888f2c8e598c7628ecf0a063b34b4485150dea135497491970fb60c9c64b5663ac8e1204a0a852111da188c052802f04ea5a1cb4c96630dea562ab4cc50304ea02143fc888f0a2a465c30187db0f0e1e3cb4c847f0586) (ReplayFast.packedGroup 6 0x1fcca78921b1562135477148fb86123bac37b8d231a4a38b4319863d2ad2350c47d4e2d86123bac36692c129e213dc47dcee719c21484a2c47219d820c2477586f7053200bc3908137038a077c7de80830c4608243fd939b0fe6486c2808ee322663ba2390c3091dd61bdc6918d250e42188c319863d1f7a350c47d8ee69a871a8c27b92130da21e6441290908e430c2477586f7258213dc773872119c3452c47dc1411d3e1404b3f47218dee4b0427b86cd0a420444069952d0e8e02e496287aa842b5a1c67082151a8642543908215053211fc0178165093e22043fa887720ca595c2828cfb1c5a23ea84ac309212a14147b95095805e127c44087f510ee419414c830902ca11fcb2b95289a8759ec37b82991f7a350c74ecd1b1a321a8cabf96791d6a4e6cac381410c6618f43cd92b71d35350e14c93332cbe11fc09b90951a8610dc1e49552842b020405482152c7a4ccc47dc02f093e3ef4b1e86f708fe22043fa82990a0a23ec74e82532816439274ed5ad1bce050474e48fb88fe059444087f510ee4194aad88fb19f605e467e4e9d8a223d2a6f3c511205d345e0a08f48842b3ef404080a90532379c74e93332cbe5964136831104a61bdc04080a902ca11fc8b18fbd005e127c43f882d0d46345ca7982910ce200740fb8013042a0d2cac480cf1a865a64087565f9a5e3c1caad81411d45596637b8081015211fc99981650d4656b46a186d127d6554ab16c55f0bd9554eaa995838a063c526a1cd432ab6140c69e4d439a86554e0a096591d51350e28196769a2f020405483091a86345a999c6f70d4655fa74ecec51a3e38b474e90c50a023b22716c6f702ca11fc8b194ad2afe1e9427b863d09da4cca6f3c081015200bc24f88810fea0c246ed8f0b1bce094c90d8f012c9e59926f3cde108fe56b4b324de18dea5992670c2990c463384ac18de11bce1bdc36694ad0f0e38b41048ee52d1214146f54e2d9f72059423f965e9bcf0c24aa94de199c2560c14c86232c7a52b437b939b0d9a4f846f082091bce1c8628585050a221c847b64de7826e11fc84a962d0a2238b40a08de69bc30a64311939b27c23c8c2888de0ac7b0c242889670ab07560cb3d86f72d1e0824b488dd51b9211fc84a963cad23188c37b82990d9a1e1ca56939b27c25a4474d8eb31d6a3af491d86030ffa425cac6569182ca4f84a52c02f0106452c3fd85210fe65294a96568f9d565a260b28a7cacf70c2475c8f0b08fe4254b32c5031e39560e31182992b061bdc9cd94ad2cca59e675a814127c23a6ab32c2990dee52b49cd830927c2345eb2c8d16ab070c2475c847f2196560aae5cfb11c4a08247724ce199c2572ab2fd69f005e020c3fe90970ff61fcc3fb906525ee33f407a817903de17d428285b71f593b3e7628ec72cf63b3aae5d14b0a42020405481650c460a646a1965f2cca572cb3c56658532188c04080a91a86452c29081650612572cb32567b8c0616dab2fc02f01061fec3f9914b0a220a6431180810152350c29081650612597c10496752b971bdcae586ccaceb00bc6ed8f0b243601942808f01008e466c78b565f8a063b12aa9d66b04123b94a94c5051c4933f6024941f00ca0b64129833099c354a4b3a8299010202a40b2847f22c6188c1848d431a2e59e437b86cd0f361e846f082092c5a33f40a08de719c20bac84d921f29e64eb410092fd0e4533f60b2847f22c638b467e9552ac5b00bc02480650fe221e4b16849c9bc3378414c847f0a0a3eb4b2f8fb2acf30c24b384d1782ca11fc8b195830dee1b34b3b81411d52345caa9567782ca11fc8b18f151a66554e175921f241653cc00e801303fe4ed4aa956758532188ca5683092cca59c628585052072593c811566b8a0a3ec2b32cf1d1e1637eeb2784ff1e0137866fd81411bc154a6a9485112cc9350eaad8d430eba1d6418883190d25599614c80810152188c18495830dee4e6c9f09659acb2140c78356598282140c751562d8a42572e088952d8d46034c9da8295003a54b274ece9d02823b1aac1cd391e26556c0a08ea6aa531444a94552d80260342a94c2990c4652b418485031e1552b637b9582a8e31e94a38531180f24c4403e52bb855e0ba41995001871e57d419b84550dd53d9627094ac9a9b11640d143099a9a0c24b1695289a9b353415681192a524f1418484e11eca0ab418482811a9a4aec7de8137028e140c97f9000a5770c24a94828125753d96a9482ad1a9a12049e2952d1ec956c62858ec4aa5348c46a695cb2a5200bc04287ff22ee56c2b2ad6591d8956c608c95b11f69435608a90d4abff538c06a55f585da57fa6a6cd4d061257d4b16d62d2951430e0ad90c2ac9311d491456298eba1d6434c4fb98a0a3d5a6a6cd4d24623ee476296592c860c227dcd5f5005e02143fc888f06120a0415896291f72487c00c95beac870a04aa34d4d861212049188d4cac630d0c1a3822aac5f0ba423a832ea13f1aa484f55ff85de0e3aafac3092b9609ccadd55f38dea0bac1994d4d8502353c6a695bf022a006402980512a820e3c1ac847b076d572e18482ab2b9657cc2828fb30a16590aaf9cec51d9a13fc9e68ec2ab970aac28185111d89562e7ab85051d5552ae2048486a8e70ac46a153c7868658ba9d5c2eb2381477e01794cf06be525c311801d093e501444080f50fea))) (q (ReplayFast.packedGroup 6 0x505429082cb02ca4e6c36680d3082a4cb401780850ff642b424f86230d9a5054290952c9c5b0504a174de189fe3bf268cc111005e02143fd90ad093e188c3fe9097282a148455886f709aa373c68c8f091e0e378408c814b1bff3c3c6fdc79123f13786165816527361b345b780d3028210549968ea29bb314046ec4d19a82a148408884d51b9e1404b278d189bb714047884dcf8c26545a6e5ceb309fe3ac26a1c0d329c6165247dc02f000202143fd90ad093e188c47d85d09a6f57d43744d2589da173a558c02f010a1fec8568ab1093d34662818f188ba334942e88d189a67142c8114d259a3200041848d252a5134c60ff82969a4b00bc8da87fb215a127c31187f32816094c1848d250a161414288902325d240e2692c3090dea347e2828511207134661848f0b0a0637ec78e4ce18a023c5a000cd250002338494b82810dee0a9c14c802f1a32347c0a28fbd0106188c3fe86cd212e1e1c69b85052c823ebc85996549a3f0a9c7dc8281006a0294a5a850b0a0a3e8268cc02f1a3a347c7628d191d5605147de80830c461ff436692c1212e34ca68cc035014a043468c4ce19a4a33840008d2505320a9c69885052d4534de96084f70a0a3eb2699c4f70f0e34cc7634d3199c21bdc6e58d3124763ef43fe8623212e1b34960878709ee3b3a698cd1f1a3a052c6a18ec69a4b000469881451a4934c600082a71a620c247de86231bfe59aa698c3091d96010413a967d1f79349600082a7061204fc0a5963d1d723b2c7538f1300824ce2670c04104ea3382691c01d0026033a60bd40f20012d7e05c8a7582a2033a083cf7b02823cb206cc20101ca4de2000c00101b229d40834a9782fa51da53ad51d050200d414c85d10dee29d409b914b1f7a148431186cd085a435253ac6f7006a0a64017850526662d7c8a58fbd0106148431187fb0d9a42b454b8a7496bf0a6409c81471b9d2a5e05c849f093a188c290939b0d9a04cc20a80d694eb0454a9645d186121414285850f204642cc819421589c24bfa083c0d9020e00020f5c5a327c1041ea8e8281006a0a64184850503d61bdc69195671eae355c6ac86a32afe3dbc0838d591aae04dc0a0908d1e5107ae01a8f731b4636940b280a5021a11fc197807503d6005c029805108ba4fbc1c740d98002036410a85d102310856140803505320c2410a8f0b1a5e34b437b8d2314ea3b14083ca9706720cccb178106952f0a647de914b0c460834104852127361b349f08b5e842b0a0414c802f042a1bdc6918a751f7a020c8a586230ffa1484a56939b0d9a425c9f087871d9e08341048b5f0672108454b4b5f8d462d7c216841b182e0a54038945296bf54b40388b5e94eb0a6453a4d238c82533a53ac1370dee1a8cabf8a74842b0a0401a8299061234dc69c82151f7a188ca678ecb1bc2083410484e116be1a6c60b83ad083e031419882e92801036606c80009a37459c24f40d9806a0a64184828101b23abc6928eeb1a46029408686f71a3301d491b833881b30a641848d19014a3acc69880d89a330a6414080351bb61bdcab383390666346c68c8475020f11ec92f810722f5376e14c8281006a34dc75c8d392c5e48ac086847f2ace497c344961a81b30a04184802f1f7a020c31187fd212e036437b94ad2ace1b3475a87870b6e180c75e4d3185020a6406c86f72ace3a7206cd2351d71000606c8001023254742e8c299061200bc77586f70ba23ef404186230ffa1b3496090970f0e13dc6998ee68ba30c247758d231a4a051c6a18ee680030a64184800104ea533c31186410ba23ef409b91df2a5117460178275299e188c24f8881037e1904020835f0456006400e956b0102069c05483091bb634e4785938d2476378478981370272174419c8333019e3a9c23a95a7048d000604081a701520a6418480010a0a34c437b8e2d0d4655fc710814727f23ef43fe8623212e4e6c36693e10f0e379471486072b1938b637b8299005e38b47de808322963b9431187fb0a42094c36687f306724bdc21384212c0138b637b8299026e04e40a393331b9f3d146ce8d9b211934c669895cb1f7934c609c81471e9255dc81647218c1238ba000c081034e02a414c8309005e34c46ea8f0b1d8a1c8437b813702b605cc7de80831d463c1c31182090ff61ff436687f3212e39543c38001036216da698c081034e02a414c8309005e34c43908ddb0dee1a8cabf8a751bae3ef404186050c461ff436690970f0e16da698c081034e02a414c8309005e04dc0b98fbd0106188c3fd87fd0fe6425c69886f70d9a1e1c21392272b0634ce30285b69a633b2c10496748e430c2439086f7053200bc351957f14ea3ef404186230ffa4b04366909727d61e1ca5282091d9d29d609c81471d4a34cc698908c8e4300bc76582151f7a020c53a82090ff61fcc90d84d51e01085609c81471d4e55dc78940d9842a04643908e2d0232141406c4ce18c8248fa06cc299061200bc775957d0f0e036409b81670106373c77340d984ea0c2477580d91dce338429081112561036602082990c820364b094721842a04643908e2d8a0a3aba390c215023214143904d438dee13dc96086330c7a350a6e7c7fd212e16dc3018eee9563188c47dc6f709ee4b02390c299061200bc6e78ec11dd61bdc390958511f604dc7de80830c46083410487fb0d9a) (q (ReplayFast.packedGroup 6 0x396ab2cc44f23e5595e2ce815d0b91595615e9174879b169c1e6563ba196059cabc94632c754766ac891d8aca3168ca21563d85aa2db29e5c03b25c914de29b93caac63152468c562f82de42e2b13c1912441588e8d4800f268d586e15294d70ffe58168bb9266a477050491d56019be6021aafbc09f217d517e06e948728bd579e1a8814f1036212aaefc34f273a0982ae5c39706a535163aa86192bbd2e6e5cd82a1053a3e3a5cdcfbb054e3e0a5c6c1411a892da65ed8bd70fa22f1a1f9cb6907e62e6c5c583db17192e6e1f683e11735572614d8c2cab5b01041af8232ab1f1f2c564469f8d3e1882ac6c48f09e24e9a987c037261e01ea3b9c773077d177e2ef84eeab13058c05755858282020a9d1c03d274555fe9cf8d8eaafb1154abdc44f0f0953469bd94d0a667011413a9332aaf3059c08892d294eb00d41a18349021a29d2abbc343069244aaab3c5051a4d422601a9088aa3b168c1a283492a39554e26a9552aab70d0c1a4803b2c45554e3308698aa93141468e547982d251e292fc15724bd54b634e84f7274d54a6270858caa3b064409a55178d46501aa82c2d92c4d53be17a94069a6b14142808d3526ae13fc69454d18a0a140c69d54cb8dca1a62a5ac4f30c7e1b2aa59c2bf27e70d1c1a293f2a95b2a743618ac4a94b1324adc5459857250b2a17c09509ce483aa16c37f06fa0d1c1a2828f052a1aa417a53f5868e0d149fa53eb850256fa9d5c48f007e461a9cfc505273d459e162803d22cd4e7e281850109fe34ec69a93571a514e6e2a192dca68b13d49a2538185664e4a9bdc347068a4eaa9b9c37d07020d141a4812d26e655ea9bcc1792a314d0e26a805aa6730d1c1a282b527e54cce1a3834326854cb632391f89e5b09cc796532199ea33bc2638d8a99eb132467a5179a7f21fe48bc5269868e0d242489268a59714fc95b528982e24a22964c03b02e20682690c5051a414ade01a81152ba90da61b483bea563211c1a8525f8b3a55ea925c17f169948fe31e92caa46f0aac9c093a4a45f0ddc1c184869fff3ffc72d522b8c46148425543cd81720f34ae445bb829216ea913c74b0e45486e81b85fb2061481631191f88937188c24d51f98086150c26d84aaa3bf0104161827506be035c00e9496a2f74814a4b516784ea58c28b1c5ef0ac617ca876c60f0aa64e7a791cf230ff5439625284ab09ce492a86ac6a3259142563ff91772a2a1ad2848c3b902693fde27984db1fed42363b68722a0ef02e4ae45001827a234267ec78f19f93ffe1548e6e8b771e4c2dd4fb989ba45127b1c02d28593d5e4d0820b135d3cee15682ab1f1d340e16595049a03340c680838e9e5b00dcb184f23a15a128274ac5031d293bae0a38f229dcb05cc980479d8f3a5342767c7590eba1c3c38c96b29d831814abc4eb58c0e40aa755c20b11c13a9e15882909d4b1c5c8764e2d9c5a0462717c5390176034224ec35f008212726f3c1650f4a58ea6e5cdcb027e052c7a84dcb9e7605047ff4cfd88da100a623d373026509c621480d484cb09c4132838e98770ba4a59449d893e127431185212bcd2ac6100866a91f73c649e68efe8ba3091c125838e88c74d5c77e43398b0e1a6a04ed22f2521000604e85d10002372a04ec5d10dee0004040809d01520ad4554409d91f6174419c80011d4a505404e8e210a42594401780850ff642b424f862302221bdc26a8dcf1c4638a42fc88d702320b2c0b28a9f273630ec5b781d3028249546f2409d8dee00bc8da87fb215a127c3118e2f005e59cc07a91b50fee41943fd87f3215a127c3118cfd02321bdc04e850b236a1fdca0a802f0ff642b424f87352ce61fcca0583a120c6069c80f90270296235c81090c51e86532c07e88071022434447985510ece0ad461e8c510ae2311a04ec787005e59cc07a9415236a1fdc83287fb0fe642b424f862319fa1bdca058253270e14843fe909709aa373c974869b0d2a449c3b4876b0cca1eac558871f0ef604dc04e85f50b6e379a04ed4150a4200bcb3980f50b1a156c1c78479013a0714174846299fb1bdc017940b04a60b2c0b2847f19fa05e428581ef0a22143c309902125d240d2752c505067138be15a86cc9b9f13546e74e2d9dde18242fe8f62867317440008dcb0671378615a86d09b9700bc04294150ff61484856849f0c46372c14086f7006a138408a95bf0d36005c00c80d529c60b1ca774dcba82a148401780850ff642b424f862305021bdc16586cd006a0454adf801701aa10b40684d198b2e059caa44ab1a562581246bc02f0296563c6fd43398002174455886f7005e020404294150ffe1fec29088550fe642b424f8d19015238b446b8dd51df63acc783804d2436051c15a862304a6372c08c86cd06721e1c2328407286e0d2cafb8ec49b970b2c3668a71084e0ce246bcde1005e02143fd90ad093e188c3fe90970dee372c27f8605028e16dc3c386cd05963c1446b8ee29c5b020405484d520ed34660009415005e02143fd90ad093e1fcc3fb888320c617445588d191c5a375477d8f07009a486c29180631c5e3a762838f089c5f0e8402681a7218a3a8c0a094cb01fa201c46390d1264138b668c8ab11bc2140408886f71c5e38b427f8efe9c5b43149bd84ff005e02143fe90971c5a3c1472ac6030f2216da717c02f010a1fec856849f0c46) (ReplayFast.packedGroup 6 0x4dcb6e83ab0e8e53c416380c10ef24cbc09985a70f5d1de609b8321075653c49438bb5058e1d1c0658e3f0b921de43d44bb58b0a093a5cfc2391c19093e1d5824f2dba2e7c191831724020d9a127c24f173e1c4c3a0874b17820324191832d018a024419483172dba1bd434b949f2a1e044471f943b07060a3c33580192336185c7168a78849f031406096dd049e2dbea8781cd2dcd093e5cf87470e962f041b296dd018a032c06484ab065a0c8c18b8091049e044471f424f96de093c538821917692f463588a809783032c3a38b9f062e0c8cb6e80c505262efe2738d24849f093c24c8b70976b3bdc79d8ffe973f5b740658343202e1c3c39287470e821d2c0628bc10b52172c0f38c1117ae2ed45de8bd117b21264294912511d21d8c3e5943b08aa2f6a5b8cb71173e0fa45df4c118b961a6c80e831b08a61154307856f18aa304462883fd07d630c2628cc5307ce324a608c6cd28823ba47778c511822176c6634c518f9631443588cd298ab1b3466e8cd518aa1ac41fe9440a3af475c08c4bc1a02e1d2c3a0943d17814076824869a9783405c3a580cb019212ac06287410e8e1c3cb6e83430d360c6c82486cd01222fbca158bc0a02f044495d4ae395da2b8c2ed8a889fdf11441579200978312345e08bd91cfb39f47f794409cfb1e443c79014978312347779017203a2f0473e52bb87565bb4a1d84512dba0d9cb7492baa177181c85d56eda8761144b6e83ab06ce0c6c90056eb862a48025ced287188e38fa5b7cbb7173a0fa45b756e9864248029d0c6d12b0e4e82b73c4531839488e2f88b4b1dd12116253922309ca211228fc51f0f0a1c8ab72c75b08aa4f1a820c7d720815b8e228875d049a4f1a60ecc4703352fbe22984792a1e38fa5abcbef16ba2d9c1f48b5697df17c47248bef07fa0f9c60e4b798be22d2c5bc8ba907d23ba2623cc47025938f671e824f97a62e8c1f48b748493092412756e189d65b7e0108296849f093ca974ad98b6216bc56c56dd889e2f0e088943a97830ab43c98b7a96ab0ab43c9960096972d2c5aa8bc10bb62f325aac5d90bae2f0a5a5cb4d169617545aa53bf8ef64efa53bd6db14f216ac53b56db95022b7c2d68aea9fe33fc415182a51cdd5b665b98b7b0b562dc2b50d3292ad154be064952e847f090c11f483990ba20e2923c11b248d485603e9279242a5a82b6bd56901a94c468ee9310adab4774a0056638aae42d489981952cc55b4e169822e9da304642828ed0915322a42a656d1a2524eb23f2c02b0fca46d285dd38d028e42eab67c01324e9598e9709662ad9b043cb1256cb90b63122b64c2eb24154ed63bd93b50f515b1e1109672847f08fc01156c387c65422a17c2b9285d51c60b99470a8bb09ec7b254578a86515a99bc02f02964cda9cac24105e922f630785970aae42d4899945d00ae22f28d5c4e7272903a68798461033a068c8d580e902655b062e18427091908663518292842300a403040058432001410847838f064a42b55d3bd01a95636388871b0c9d4c7e07292eb8bca067a955c16f25d53ff61c18375050918e62478639263d3fae0ac91e69fcf05bcb2a4fdd89f600ec95547998aae044430992fd09aa466c6e792650b26151432e876b0e463fe42d096aa8d7b1e6435e879f1ff9346629f8d189fa73f9c7e984ff1fb93f9e7ee96c31fce140c9ab8feaa7c71aa4ac64d4d82ce5b0205ed1c9265e057405e8d4ca20f05fc09c910727c55b1602891dcad8714047ee55298a7e059c30a95cf1c5e1584a9456c1822255e4b4e8615219607b421083a72d7f114c24256adad5a3fea9afc03f2cea13d49af52378c4e48da29ec53d26095af6272935ead1f1daca00535f891e4d7c938567589ce5a3a975c4fb05aa4baa869c23905f2434ab39c3a929e1313e1a183a9071d312622490d6988b0884a714bef97de31145f385db189d2fbe6248be50baa2fba624c5d70bb2312266cd67519b259cc650528580aa134c01c928500f215a433884bcad7742c4973816b015d58c62789630ad7300e4269805500f559d63d99674abd71914af5562180825882b1cc53f2c71415e17890569eff18147bf421b94ea086a885c15922154f2630893c8a69b02e49a655cb8e72572a3b9c44b0ee515762cf855caaab07ecaaa55bd80a256f2aa8c6a92aa1355e9cf8d569b474e7c6d151f7806247dab5bc77d09dd5ad63fc900ead671d1ca26965ca0eb029483a56a98ade17cab52c0430222150c92653c98b2e4f228a2c4d72289496e05181630076496ab51c5d71dd15106a208118ad4301f493c92cd0442033a9ffc199079e5462297c52f0ffe1fe42909177111e4ffab4fc2732a8d5a6e02a906aad2f1384aae569182fa2d3291fc02904b20192319c633247d22c624f88b10b6d503612c940cad1f1a9c9384ee99dd20462b44c163250d3ba62828ee8a62b46040079314acff11bc77752a182a64a823d6c1fb013902f602b80bd097203bc3d6555185625542b3ec78d0f263bba7d3c2a51f4d49e60089278a41b0adc906567b884659e62068294abbb57741174f8d8dc2117c3e24f819f023e327dbc29d054a3edab35d66b1ded59d666c96732ce959de22e82f4ace71f4cb3956758f96327ab39c7d919b959c618783af25a93c8e0178f23011159ae15582a51f054a6e017929b0941597e77b8e65053e))))) (q (q (q (ReplayFast.packedGroup 6 0x10841eb8b632dca4f1c3dd8db305563442621c06d06be030420e84750a3e10246b58c2498832414064806d083a03042048475064e0cb49c38c2596c64f1a5ddcd4f1ada339485d8d06920b01b420e841f08120eac5dd81e30192122c2288ae31209308e0608b62977701b41eb8421081210742c28573083e29dc62a96e50f762eec28f8a8f019202441af8cc88f772a8c5568a9b154a315c6288aaf11f217543dd4763955a2aac628872f11fe23ac3b14bbb8222032403684210b0a147c547841d083e10241d583431886308c5dd805d018231046bc84db1f8630942818fe1284a482a620cb6115ca08241218a86984716147c48c231881310e1af806c98833e246208df0977716142708bbb1c0d31060388a76984b30945728fd4984b189c7ec4c2380ba2eee0578a7695cb2b945dd4b6396c607fc125828e84870a141218b6296c35b645b08c4318992d862d885af18812a1e6118a870b5e16ac5b04c23984630942d68b6698af1f5c3e68c5699933edc749829f1cc12d8e0ff94af05292a1e5438b62988716b46214c51955a2a6c55587272a152af62748022956f2adc34d465f95be2bc424c8ad48a3f01b420e8a9103ce16142c384090842107c2bd8bbf0a3e197c55e86968cbf0eac140865e96af0a4c2288246957b5b8c149465f89161144149451f80da108420f8a9103ce15ec5df8a8f08120eac1a1858501820d7c1b185870ade2af432f848b070e115428f8b4b8d361a5c32d86f88a3f484c28f465f86860eac0368a9103ce108420f857b0b0a03041af91c50b0e15bc3078409157a0d8c5df8a8f08ea1a6c34b8ecf27664f1c124865f09d2147a55eca9308ea0ca455bd0530d212a4e7fe848a952301b420f84210196172a547c115156e5b940368421083a55bc20f84091522079c0f181cd08ee04c462893c70eb21d7c10e8d4b1b6e2a3c53f4a9180da108420e86cd083e032ca388abd152629dc1968a9095272adcb72806d08421074366840907562d2c5498bc4969755bc5ab4abd957a01b4065841d28e22adcb7284212ade2d2c5abc453157d2d2e1d5806d0842107436686f717892af6036840908421074ab79077019651c49558ab72dca107c55e93c70ebe356c6a48d11235a04e45ab8b4b1b61330655e848a957f5aa430b4abd88a253ca55bc06d0842107462a86cd08122a4e18b821895234aac0584a77952629da547ca8f1522048c53c87d715012a4655f87d7156d2a3e54487d7152129fe53f8abd02462a3a65dc4e309d61b4a256c4f3095931561d583830222122a628c7792ada17ba5e2c1e709152eee5e98bbb0b562f121e0c449078122e61f5950a8c1b22e43064c2192ca008a608c95d0045241603881e301611eee48287ba97c344445efc3a3047209825edc3a321a52f0e17c8b9e976b1f5c3e68bde973b046470584c71fd92e2641a826096f3007414b4b7383ce12225b8c4fb0d952b9657285ad0b5e3302572ccbb0b623322571c717013101b6036811109112b6601e942e952704dc56c96da950f30842d88c248ef313942f7421d95c6087454985d5150d187e7248ee8849f3bbc77485fd023108762eb85d915c901b61d5824f043a138c060858900da5a8430f8317061e5b8c349461f8c3e0e0c5e1461f843a5b7427387792dba0874273861f06360a4a30fd6e5043a139c37580c1049e138c1d5806d2d421624a9786930c3e13543354b57839a114c0cf406d82222e74127806d26852ac6228824b278d1de61918292843b2f6c194831706460eac5da83670e4a518ca719569018a2ac43bc821d049e0bdcb6e80cb0b0a172ca4f8573022250ec22a92231c7a2dc45ab8b8916f22e841f48b7297132f745bd8b8904122e7a5bcc5f116962de42d59040979b1f445f04bc997922f2c3e58bcc97df0b9c0ff94af052d2f6e06583ab176a55a492494e3018a2ac410e824f0982527c2c28573022250ec22a8b69169617c474b800120352ed6b6e8fef17852e761c1943a956342e419080c901311de6b6e80c5293e543a38bc4e70525087609b821d0e2e0cb455896dd293e543c3bc831701962ed48d58292971b051409f8f2695630324048477987565b7438b832d293e1de418b821d1c7e11e49e381ff051d1de609b870f06ce4a1ca878bdb0ef22e346c44779829604fc6a44717956204dcb6e83ab0ef255a43208647173a0e1c38b949f2876543c0f1928717b62fbc2408dca97df360c0a58d9097b70e2c1c38d111a02050c684471787562ac43bc95690e962e745da87170c8204dc06587a90b952f5e27184e90b912e761d58ab10ef21d2cab48637043e087409b824f01960d0c5ce921317ae0ccc22893c7049654bc27185850b912f5e1d58ab10ef22f5cab44b9d95620eac3bc9569173a2f5eb6e821d2dd52f0609e8e9e973b030410e81372dba0ccc228811117392ac610e8137049e5b7406583ab06860c9c13a967306ce1614064870f0b9602445f790488ef3093c3bc85890d251de610e8137049e5b8c19981e300e2135406480a90132138c27382492dca016c3758ab12a5d087608881372dba1de4272821d018204ca10ec21d056638fa10ec77909c60c8c18d8137049e032c1d58bb50b9653c4113821d2a5e01b42c484d50d26092402d4779864204dc5e090b91c7e1de409b824f019616142e54bc1826e5b740608b6e8ef3) (ReplayFast.packedGroup 6 0x29e0368421083e10740f3857b075601ac12486811172561c20480a709160c3c10c4249875601b420e81e704921c5c30d84090431186e064806d083a0eac0f3857b04921c5c1af806b0e9610242c28bed1209147e2d1907684931614036835f0192079c2bd806b0e960eacb1482490916114c22a88ff0c36147c327856f1089147e1d581e700da58a4660824980da03041a18421083a01ac3a5857b06be11d42b793c70a3e092447f4a7f8dee193a53dc6410df12416149864f09ce129a47fc2470d3122e65df94de903f239c38547bb88a20c54245471788a20c5c245470b87461d9a332c74b0e3234141af854c8cbf111c1df454da55645d43274247848e01b420e806b019603041af857501921624204871708421d2c33e8759083a10241a193a1094e2fb43274247868601b4210841d00d61d2c3ac867d019603041af85750a3e03241d584511562091a28fc48f092a138c9d0864e86732ef45e385ab17b101ae065806a848717e40c4412d81c2175c0c48821103e228c42e854d0e0e0f02083c13d2d2101ae036841f083a0eac064851f00d6041c0f1840909161144571410780da107420f80c900d60264271851f0f7612ac1af8a8f064e3b3c47f40a788a6115455f406b8a3e01ac3dd806d06be107c21083ab025a029c1218ae4814f0eac064851f00da0d7c096806b0f7612ac083841d083e10840538e5b0cca090e0f18338814f2a3c083806d06be1eec06484ab0a3e078c12183ab025a01ac053865f067302b419683388cbf189c20e841f08422d843588e630c0e32ac24c8cbe814f2a3c036835f020e1eec06484ab014e197a332cb6104122a1a32fc3ab0a3e01b41af812d03c6041c3dd8a8f015a11d419693c70d2a198c3328e990a123a0a28fc06b0f760324255806d0182041c547841d083e102421080910a3e22e45b789050e16197ca1586b1027a392a482ce411cf604f45e8870a917301b420f806b084229ec56d85b115e1147e28f80c900da107420f809100d61eec255835f020e2a3c2108e510486394c08a8dbb09922ec465185b1195d147e036841f00d610840f38a768487395c72886271c99029e6898d070c4e342a035c7bb019212ac03681070a3e107420f806b014e024473c8e87022a37142648ace814f04540f1806d01820324083851f083a10241218d11184a029a121c1e300da032420e841f0812026427380af062a0a4a035c7bb019212ac036835f0182041c28f8a8f083a107c20483ab0486024404c81e309c6139c45c8d9100d602bc47fc7bb00da11d4193832d278e092434a406b9b2201aa45cc8b911f340b42828f129173189c3b1cfad0dab1414763406b80d62d5a121ce931cf2189c730421d806602420e0ccd10b5a330a096c1e300de0c9c5494107820e08743dd8a8f00da107420483ab019203041af812d00de0c9c121412d883a102409686970d365b8c90586f8825b0d0c23a832d156d041e3dd851f151e01b420e841f0812108423280f5025a17d40f386d50e160324060835f095607045b7810683832a0453d942b03821ac40168f9c83832a0453d942b01061ac43fe81c11ed5041e0a38eeb0556041a385caad14e216c455046d5825a079c10e80810f7601b420e841f081210841eb83ab0ec61b5453d870b0556147c547806d01920d7c62185f08e17147c547806d083e10247bd89050272114ca878f508dab0eac03683d70842102420e87bb043a04b43b1851f151e1b545698add15f21264358870a8dab0eac03683d70842102420e87bb043a04b43b1851f151e23e439488b90da923e639483ab00da0f5c2108409083a1eec10e812d0ec6020428f8a8f11f20a9415586b10cbe2b7c57a88ff06d20ca43b383a3153123fe2f891731f8523e63dd812d075601b41eb84210812107410e876311f2147c547870b0cbe126448287cb08aa2b8247cc06d08422b5435887cb120a115456b48b991d222dc47f88b915aa23e455948ff956a2b7c47cc7710d621e5a45cc4990e160aac1b4476383ce2aac54f8aa7155a2a8439484990ec61f2c5578aa90ade440455183290a2e2a5429383a3224a5322096c21d00da107420f840908420f5c0968b6115562a9c5568aa50fae22e4628412d80da107c2108a77025922e69fd86d48be333247c4412d8f76147c547806d083a1024096870b055603242558c430be11c2e80a84ab094a004ca58436991de23a446191250c5e1c2c293412d843a1eec28f8a8f00da107c204842107ae2b9ca15865f025a114c48286b115de2b6c55c87d70e4e1dc445c88ff11f223ac42d83691865241628f8a8f00da10742048db3278e0324611412d883a107c20483d7120a1ac453f8131025a13b49f34a7f8102107c2048f51027229fc1af8f7b0fae332423f8fe8920b2bbc55c8a8b0fae1c9c3b883c1282e22e22f8d015054a3f0a10ec06d0842107c3dd8587120a29dc2ba87590a3e2a3c20e840901920d7c255821d153e2a8c5538aad15362a8455287570a2e1cbc19e87710932040c7cc9015112a18943f6421d80da0d7c06080c90102147c547841d081233245b196e5278e114c23a85f1043a3f7a482c75900da107420480c901822414612c4751849241608a81e3010202c23ddc58900da107c2108585188229dc48280c9188215cc2c28c4300da030420e841f012211d428f8a8f0812)) (q (ReplayFast.packedGroup 6 0x1a7437886e69a1716542c687692be1342600d90da9a0f415cae147b184461ec2318c469028a4282316c62d0dfe18c2682c75f2c0d3406319908e99d733ac6f24cff805e51ba675c5051b8d339e26b8667294d33960f2807a99c7189c9ae86bb0a425a9a484c6f1275d197615b89088b37484c9a845478ebe1d7425b44a589e216642cd8643094a151c32e4cdd8c2a165cb31465d89da484c32e8621003212ea66ac37906ea068a138c27101a118ce2cc863299a759e404c4cd1889e11448e04cc9874e0ebc1184cc389d600842278cc188a20a5a65fc79b0da132f62098294995f0b44ad64cab8d8628323cdc79b0f422092651c78d25d9315e7fe9104988313ec01d8159298a310405748b18da21b3c3c386231161315601787a529be1b2c14c909c98a308f436c9146904711248ae81891046218a626c4530345310e11c82fd04bd0c16235829b06093106166917e9867028cb444aa58dea0a04052922d154930b60ae859d23924d340d14c2580aa136403d4c23853e3b42606c09d0da12f460ac93ca977b1a8c27d84ee97771dc41e04bb1875e09041424b6f8846121a5b4c291052608041e58ffa96af512c7b94af1ab7602dc1334aef8d5a0f2c9064539817601040b9835f0a72035a576c77b22052ba60b791e68cd3016433484ba95c32b847944ae7a4fa1e342fc938911a90b86170927e95cb1e4cb464ae3855642549d24ae18a0a3a6a2aec28101423d92256c7ff22ee4c92053c4f3008612b42ae80a695bf1e4c94c4add8f361c8a295c5af07f614aa56dc3a50e4e53a256ac39f0e5606bc8a1920691831cac28b88c095a70104a714acf88ba4a0255fc45d2b8d2af639983f1069d2ae691994e2956f16842f54ab581be0402559c41f2a2503c602f80f881d703c40754ab188421212557c20d0e6a572c31788c310912aae06e81b128cd2a9e06f80fe9207037c28b854f21f203fa3cac73704165114130470788364d9a295c73106a2212c3f5889b120614ac3838794954b2a9402980512c312a9603b807904de042a551c5050a0638ea482c4c500010d1e1a3939f12092a869cf8d0c868f22e49cf8346861322e41848a9fa73e00e49bd92691b5214246cb430991722a8c18494d11a5a5474550430991720c24a6888b88693077464f4309954633e46a3834925160c240138d9b2b0a1ffc8bb93330102368c54f92671b592a8e184939f19f234b4551850b229e365a551cd57273e366c9c6850b0ffa365c84b93d11b46592c6d64aa18a1e367a38ac13902fa29ba1a3d37b1b510c269cf8d0d007e1c7c38a8347068a0d0c99c82b324b2368c14783150622473c6b392c91fce1ebc184811895374d1c007890a86130aa461641f1861207c414c942c86134ce46d1830903e22a6c9cf8a9f9ace0aac6864a9ba73e368c18481f105321c7c38a8347068a0d0c6b382a902320a3c18b831908664fdc3d3430983e20a641a383431e5a1bdc8b3933304ea368c115822d001e19fc3368309273e33e2184d39f1a1a363c18484c50976365a1a4c343069250a254cd39f1b512a4e3e58a1291ef009c47b8084952308ecaef48f791ee4c8a547c6c30f962842545c46b060907c69cf8d2d03e214446d449058a2234b247fc3430692422245cd39f1ae91a9e35786f88ccb4d4c2d794e68c930234058463988d611bc6a8461b926218463e9892c867305a485f41f18dea1bc419c81f11b46184430d8d210c72125c32485052b72516468e46398dea1bc46d1833903e2184431c861a8c934d5c990463986fe0e042828d2727564d5c02d461b868e0d1431c9459238250b415e82d90c363f4c6738d611ade13243c7968c8c3719242648cff19c633ac313861a8c9356e4aa4463986fe0e04ab393ab00b613448278623068e0d148e0942d057a0b6431c85051a7d18e62808d7b0c363ba2308cd2d0a16143c6cb93571b3d07c66d180ab1a6a35d46868dad19f234b401391b50ffe1fdc8bb883f20ca51b428792670f1e367c6cd81192a0a5584182941f1aae11940bc861102da07c230dc78f08d6430435d4339a79a0ce427f85051a510ce66cb82478a1634b210cc7ff045245dc29096030d7507062f4846101de1f1c38e85608193460400784d124e6139c35384a70952146432140c1889a037487840a78c9218e2036c6030c0e3d9a035c3ab00da01ac48280c901820d7c05388b903c60e1c24540a7920a078c065861b014e01b420f8421065a070410c88ff1abe36d40a38338843307044828315065a01b423a811503c60d7c06080cb0192186c053824700d6107420f84090842119407a88b90eb62da410c8d5b0272311c6a4421981022d845dd8147055608646ae41c1920a0cb403681e306be032c30d80a7048e01ac3a5841d083e108447f87190eb619942a68d111a2a181c19c8a8b038216c465e4a8b999a1f2c6674a879912048c60649058c36029c123806d083e108408880cb14ee23fc3ad8d5b1b6a36743048ae915d61f2c57648ff80da0324060835f00d622e63a5841d08120d0c5b193c708a253cc5f682930c9e139c3569270908b54dc3b3461b814e2a42114c02f2292128210fc229043e1d2c1a19329295e2af4124c7851049029e08a806b04920eac11281e7152609b41d5824900da01ac11281e7152611d418780c9083a10242c280a70af61d2c9e387191209) (q (ReplayFast.packedGroup 6 0x5b2c421414d9a4606b40f481a701f2039c19684550e361094211840b07ae3494069814d162e2fd46078665072e1ccc353877117e2210c42590f5088e216c3f488e90bd245720a6c32d08aa1c6c6928d23035a07a40d380e7084a1124091814d167e31d406e860d1042061c28781888c1b0e5c1aac80b01f905360738123065a115438d8d251a4606b40f481a707ae2eec42f8863108e206c0a6814f010216a43828b250e6653dc1aa83990c1a2cf2382c0e70ee20cb422a871b1a4a348c21180d307ae06b42f381a701ba208c2e995f922de1b142a184fc8d4f0e5ca7b460d8cfa1a2c59d820b163917a607e80df1816159c3b38a868bcf0cb422a871b1add14ae0918d26835b348c15e81ac8947254c4ab820b12c906b619680ac81f3348c211840b08aa0cb40e8848b06f203e460e8c4d003e179c5d1916e82071cdc10595de81f31154196871b1a46108c69287c51ade03e2073c455065a039c0e8848b06ee040c37082f48207040c07381d108aa0cb424583af07220de438d8d23084a108c20583d71a4a06b43bf84a32bf2067c099801d2381128e196845501ce074424581030722348c20583d71a4a1ef407c8d3f13a506b63e387c50bce17942f481ad164624f45838b3716362cbc8b787d70d8a2384295820304162cac5988bed0e92128c32741ad8ba634fc5c58c6718ca06d406f860c8207115419680e703a2122c1d9871b1a46108c20583d71a4a31bc59a8ba902061f1c2e985e50bd2322464381b527ad040e6918455065a039c0e8848b0766102c4fd837901f21ef40d140f98efa1dfc1968d6a81cf348c212842308160f5c19684551a4a06b4073810318de300c5d48c9506760e5c0d480dd29ee210c42587e901f201743328c5d06da323c36e86f905aa02aa332cd23065a1b8415f86f886db1d545fe410381ce0cb422a8d23084a108c20583d71a4a040c33e868b0d1219941b7836d01ba2fcc5f18bfb17fe017c3ca466587661a24345867d065a44040f481a708aa199460a8b8b18e2319c6318c69074216bc02f872f0202201c40488c7116e21d436b87c50eda1a9c3cb46658e121c1433287370e663232382c3970e0a3202384c39718321c1687e95088ccb0e5c11d805f0202577c404820b21ea53dc64641038cfa1a2c34486731836320c6358c011922322c02f820b01ba5732073c1ad065a115438d8d2308162cd407386731665039e691840b065a115438d81ad166a0ecc88081e9165e34945918b1508462c1c2128b370e6616bc0738b2907ae19942eb8b2d0ace040a332cd2308160cb422a871b1a4a2c8c58a81ad166a108c5838425166e1ccc1d9910103d22cbc2d780e716520f5c38285671a961992382cb29166e2cbc59181039656040c3458b1a82071ccc1ca8351109619f444d8b310932040a332c5670cfa1a2c5968b31163612cca4290ff0aa1039e2b8857d165a2cac07080e6835b0cb422a871b1a461094211840b07ae349433287c71f1a1f142e986d70dba1c240d381e90eca2c8c5838b3716422ccc59783990fae08f438281ac8ecb0f5c1d28765171635745a44765874a183406e8ba08c1b0e946ba8c7118ce1c9c3eb85af0c1a1d92384c455065a1c6c33287c50dba3e343e38d23084a108c20583d71a4a122c1c883af17561c245ae8ba516fe25c2384c7511a7e30545f98b8b18e2316463380dd0e4e08e422681ad0fae1c249b04bfd847a03025d5c6dd0dae2c8c49e8b07166e2c845998b1b04722e9459781ad0fae1c1638293532bc619525d2c6db0bbe2e8e04780ac8e37078c83946659a46102c19684551a4a19941cc83a5164519963be877f0e36348c212842308160f5c19684551a4a19940f4848b06ee0ebc6b68b5d174634fc5914ba396fe2e8669f8bf296ff06a406e8d751a912d765c58b07174a2d245ae823b0e5a0cec3a8876711c2239c10580c117462dfc36094ba8ccb1db469184250846102c1eb832d08aa3494332848b075e2e840d68b07169206c46a741ad97562c540d68d60975706d46024ba19a46102c2118ba117fa2cbc0d48d508ccb348c1eb840b0846109419684551a4a069c3328c6717fa36245974665834e0f5c3328b8b17561f5c9a988e921ea53da332c76d180a2c8c59b872d0fae1992602cadb180a31c46c4c0dd1aeb1cb489a4d4f8eda1d8469184250846102c1eb832d08aa34946a78d511ac22e2c5d58b0716ba1cb43eb80dd1fa61d94a8888f104b249826b0cd6116462cdc39687d70b5e53a26b0c0dd1ab631c456dc7d70b5e2b6a6a8cd2308160cb422a8d2518ce35745974d4998e21c9c6a887669a4f03744114d23865a11548908d251a461dfc3be91532862078c0e88d271a9235846ba4d7b81ba521a6bcc3e327ad35d62778d6f803e00540674d498efe1b846a491da9adb1b7433584911ad713bc6b0c6c50df1357e88c87669abb03746add3c11aa3445c07e4d4f97e6300c5a48c0507f634fa464c8750416232487a94229a9703845964d23865a1154692912122a650c40f18f8d0f8a074469386db08aa349469182969a93023c36291e29a8f0f8c69fc72d1a6b44ec9e04d278f0243cc7a787c52376168c0088017003e45bc04786c5289a02ac33f807a9a4b0e9c20e8484849b1d74126838e9a431b9c12686ea9a3b00b415380849a2b110411c839b2619344e3c6946c9a23) (ReplayFast.packedGroup 6 0x122424594d9081610742298bb9190a31cc604833d2d860db442141b190ca06c2121c451061e122a0d8c3b3025a06c41218c3f0e722ce460f83a1196e19f438b86731962317c659820921a60d3430c8831197221a439786b10c550626399820703120d3a1a6c3a1084231cc103834d03134e740c442438abe12220d8c5e915ae0c8461f843d07ae04b439c8b3907661da4a7284871812113c0d481b1190a2ee465683e91972090c2e183c28bd30f5c0968488887b0f5c096873916720ecc24494e5090e0bdc604845101ba317c21e8c7329c6080c13a8c1f074208e407e880d04bd10f61d983d7025a121c2278c8507c2183461f43c387ae12240bb848d0f5613ec1668777252630fca3183e118e5090e0ae8159210a5642096c73916720ecc3b48759034e2b5c0ee81d103d221d409683d7048632141a2844f0ef612143d487ab0d461bdc15a84f7225e1b3a121c3d7181203745dc833d07c60f9c224812318e630fc3848321183e4b541d08c5f01fa08e4403885b01821c0c1e1412d90ea1da439c8b3915ae074460480dd03d232b40ee8bb9034e1994777843d18e6518c56985e9190a1124091812d0486329c07e85670742034460f801d044259c41474243900e202440e88190486053a2f4c77b276a4724881443d8e722ce40d38ad703ba2ee40e88c0910ea199406e83b306760e5c07e8807101243d41a8834d2a121bec4118cb1087a17a2332c0dd0842103c6398c85072e03f4403880910b643d433248758e722ce456b81d1181203740f48cad03ba2ee40d383b3197216bc4108c7310ea22dc2048c8511bf11240a6c123029922de1d98ad703ba2ee465c88750e722ce40d381d1181203740f48cad0b5e5a746c38d85196e1a2c1968c1f074210f446f487587ae0ff41f58c3f190a0c84227848490430e5c39983fb226910f624292d5087a317c11c90f08efb0c3c5d8473990421ce4639810900d51ce63be8865183e0e542c38cad076616042438575194a0f5c653873906a2212c44d914d288e2ee42d5842719711df64328c1f072a161c656845108a6113c62f8c09190a08e42c085750efa329465395070eae57ba432c68b196d208e1938321183e081c61f482183c62b5a405c0df28cd1df606e80e1167215d4653470988565b1a36dc03524291b161d7831b090919961a886fd07811836a188ad68bd31a1460f45e78b864472241c3a7083a120a2afccb7065a2b5a0c4c2f929f1061e0f49430829b1c24a76413188aa348c06d877f1f1a13b4196871b0846102c692941916f2033a07cc4b31c31039e3ab8371114e154206dc665065a348c22a8d250846179c07380db0155039e16a860d0df1036e0d6875b08aa348c23e81f101b605341968d250816108c21280e701f2179c0f4871b02621b6c0c3868b0d1250042af86c52b2a1be20c3c3d7034e061c02e8189024617a42d78bbb0e131d9443145e99686335c1cb87370bd11b6e0f886c10d0219fc37c9595280117a62f494fd168517a609185af2bcd06261eb81a7030e017460990f71631061e1cc8d468263115469283d7081610940d3847d030e1d6c0f89229084604c4270855f0d8a1be4aca86d70dba2fb403d868b0d0247740c4876d0bd21c2409183c10db6218c2d487659036053a384cb1315b62fe236dc1230782217c47586db164e31e4382c3a529e91b6e2d787d71ea517a662d8c7f18f62fdc63b8c49047a21948a3455fa3b61154b5b87c483131d6c3e3962d0e45061e3ad81f10e221f1c3e295952a1a157a080c1231045036e0a6832d08aa349469183d70816108c21280e701f206b42f3847d03d20cf438d875b03e217a436e86e10c1a040439281870db62c445818b0b088e1d5411e80ab2b2a0624587855f07321f5c06d93608db70e5c0f8875b0dc21c9430686dd034e0cf40c480ab00ba56542af80db1abe2f545c38b5106da201c555455fa3ba1384a0041898de2183439f867d0d12172c8b784fd291a02aa0c3c7250dc21b7436b8b47160a2e645be8b930ee208f43aa81871af606244668b97228e19f45c84187874a1da45cb4101865a11546928d2307ae108c07380f90bce17a430686e10dba1b5c38d855f217a1db40808b47160a2df45c98187074a0e845cb868b16b5061e3aa823d1af6233432a91470dfe2e440c4867d172d040619690bd0eda1b8436e80f901ce115438d8d23084a108c1eb818702022d3c5c28b0b072e06245ea867d0d161a245e78b65176608e4355c05f02050626224932b0ecd04066918423084a061c19690bd0eda1b6c37086dd035a11f40d380f901ce115438d840b07ae1d6c0f882971a62006400980ab071e017406d95c30d161aac1cb8101100e204442d88f3077e1d9c22381888d571d5419e8b1116062bfc5878c49088e08f41cc95a483132e1c33e868b0d1206222afcd23081603e40d685e90dc207a43ad81f10f7a17b42af85192ccd1836047916e8abf03e40d681e90bd217b43de86db0dc20cb422a8d251a46102c21184250bce11f43ad81f10b9618348b7808f09fa1aac391855f1a620e3a306c6c522dd17a622a87c50efa0cb46928d230846179c6b54277ab7a09da0c4c39717062d645c08b850416017c54841878e6e1ccc3968bd30cfa2f720a6c32d08aa349469183d70846109407380f9035a07a438d814d16122d345e58b8f0d4e)))) (q (q (ReplayFast.packedGroup 6 0x2fee24784910ebe36342598a3c97f30e7c3e98a5714be1ca430c943897eb13ac27186cf179e2982593c36b172e24f435f8b27172e2fb6363863d09d6125401084930f2f437414a436b972e2e643cb893d09d6138c249898b17da24041b5875b276e1dd436793f3227d0dae50786af142628343e886bf0d1a19dc5038a091402282c39486190c5222fc43488c711d21ca43b3836b074a195c49f84b30ade28125f6c79719562e5a5d5c4b314092e5e5cc87970d5e24f45f68b9717562cbc37886810d1a19dc5918b3917ea283c5478a0914222ec4a75872f0c321f5c4b985d30c52281c45f85e121a2281425980e10aa12fd649e8bed17562e5c5fa8bcf17ef29a43e78a6697eb2c845cc8bed172e24f43cb8bab165e0a2434081f105b2123c3ad945b05822d645f98bf51f1e39bc8518fba97eb11ac27f8fc097e7123c2488fbf08d63fb25f6cb990f2e1abc49e84950922262c4ce8b3f16ba1f6c37289991326265c37886890cfa30a4a75898d132a25bc2e985e10e5e18644c886290966038445f90d10aa12e663cb8b99131613ac0108291052e2df45f68bf18d8626625f6c93d16ba3d3c4cc8be38de24c225eac75909d6138c24a877b1fea4b1a5ccc4eb092a0084a03829716fa2e643ac868b0d0a2eac959877b258d2e665be84eb00420a5c1488797127a2e645478f4f26121bc45064a8f941e284c5478a0c973313ac0108291127a2e645e78a6914c21f3c3618a66979f1f643e98a6b0d8629925cccb7d09d6008414b90cd127a12542498f4f21e6437498485d30de22e64b39874513c6298451787dd148e4f0483485e111ce25f451d90d128c92ee623090ce976724f45c387d90f9e30a45344bb1927a284450787cb0fae284c6148a06975713ac271868b0d0a1b2a5d4cba31f762e962378f5e974711ac2368f5a97430f6c5ce4b4981562d225cdc92f17271f644964797964213ac0108797075e2e043cb8b93057e2e5a5ccc4eb09c61bc437486710d952e5e27584e30da21a0465d4b938f2e0ebc59084eb0042330c2428b91881e254e2128294920313ac271868b0d0a1b3a3cbcb21091e008400a8797120226640f886c30d7e26144ca822f28c6261c1068d650f362e0a480c797164224f41bd837306ea0ecc1d3879b133612244cc84e3091e005437886c3219e2614ab5899f169a1f4404a81e913251e5e590893d133a2664378879713361f2c3eb899f132611543e287c918521db43c085d30bc225bc4c4899101c224041d3898707ca50849e0490188aa440424281a703c20f5c08089528f2f2c844cc899d0d5e13ac27186730cfa0ecc4cb86d3132a18643978629118624045c183d70846102c4a989890ee21e5c2d785b1132615e44c74b8f93320ebc5064b8b83be24b25c3c7d90fb629225c2c94b0fb224fa5c1c4eb00422e0696a8b7909092dfe15f848496fb13ac01082bf05212de6227829696cb0ddc8554b5d933a1f3c4cf4b5b8eb61dd44124abd87262af25acc4eb09c61e6c15f86d296a313ac5a7c62b075e1c5c3774439a24218ac0ee8438969b2e6c7378e650536396a5a4c92f125a1f6448e4b479442288c3e58a24968714b44de4b3f9676267259ec68504552ce659c8a5c9677262c3ec899a9673296c3ec8a0a9647280451087d914452c8649e86f716422c8ca5988ea964713ac27182cb0da21d643ad8b23166f299453087d314192c8e2078b2296431bdc49e84eb09d2123c590837b070e1d643ad940f1b2a299453087b50fa21f4c6c98a47141a46c40ea8486966b0c84495406d80da402c3048f68966713a427185810b0e171a598c4eb09d20eccabe8486965f298c53087d914192cae2478b2b1c292ca65948a4696431bdc27584e316423782596c92f03be292a595c48f0922402c26390049653298c3eb8a609643123cabf8b20964f29943e98a60964b27743ea89e896432c84591c4eb00420ad414a4b218dee138c249877b227e4b0258eca650f9e298a58dc05f12912c6602f894c962f0ebc1214b158042005400d801f29b92c4e7828505204d2c3e08a801500364c4a4b8c50b12e104d62748134848b09143354b0b8e8e08c2584c41b05292c1e65e822a960b4cd450143e987d20f6c1ef89b487d326941f48a1096072c0c4d283e113a92c0e1ed83d913412066275881895ff2bfc4d183f913f92bfe1f083e513692b6e2718015012a108c0494ad789c60054a604ad38a0a3c12555c50b204d2a1e01080150c825b4a49ec93d0a162a1a553c1df0b292a1e24890270a0a24f24b8c4ff1e1d24f6787849109fe3c12475c4eb09c60b2c65f410f821e0eda45bd0990b7121d600f80152c2521964ad89eb07d6284239cc00b20c61ce2418c37922ad208e278853b286920660108294826b007c097841702691dde1e482bf27d11ce60be81248b171d642c547038c2a02a2138c0d504e2538a37dc7751c9d19962e2928c8c570ebc19491008c1b10841d3831725a917a60fd82b729a9157e3bd87ae8a5b273c3ec89cc887b482400e811287874fe415094e086df039423085e5033e43cc997861681e30e5c39b820b06a61e54425836f0fd203c21a6c72b0ecd0c3e06e844321e106c61d094f4804b145c55380250a5904b61d9812d03620c3c62f84510616122a187c1b1025a1ce459c83b310ca307c1d08cb70cfa19cc1918cb11966) (q (ReplayFast.packedGroup 6 0x577a036c289057e0a24036836b127a269450681f104a613ac24780210c520a545478a0916b208246b2428989c60a242478b2100da26941b582530c522d34506893d09d6008414a8a8f0da62f4404e4a8f892a124c33e86bf0c7a283c50890dd152518a6010801525290a265e78bf30576538c5f1806d127a284450787d7140e1c9c1b583a30ea22e945048a8f165e1abc14486df08be1b844f58a0b0f922ec419e823b0c3217844b98629140a112446180e110a52f8e036893d17e62f3c15d94e3151e2cbc2758021052e2f8c7a746df892a124436f904c97e701b46554bf184161cdc31688c50fd60d4a5e7c06d13aa0dac12989f700da0dac2478491174a28241058f9509fe3e5a5d2c06d0d8228325d0c1231e6d2c6e2478b211f82123c24889c389fe3efa4ddcf57040e08244ef46bd896615b4502446794022abc3418b2e80db0dac1298b21127a119435e846700da26ec58c848f1f82123c2488fbf098e270a58ccaaf165e1a0c50f4aaf8cfe19f459149c393e238024ddc6bd1642119c27584e30d96123c3788fc7092214247df406d891e2c8423384911f7e1af427584e300da1b2c37885091f8d01b649e848f1642119c5d18fbb1ae612447df8d710d7a0dac2328253092644fc036867f0cfa3f0459184c71c020f2c4e1406d9642123c23386bd08ca0dac129893d002a006c597868300da01ec7008b1b143d213658c8a2280db24f435e8465165e123c2c38b3300da291a233c6bd08ca0dac1298b21127a125424780150926006c235846f05fe119c7af8ba1109a26ec320863d1eaa437412c8de913862cbc53186830fb601ec2c38a469387005400d867f0d8201ec21980c5086d26ee2478d5316b12136237848f1aa611ac7af8b1d179e2fdc33e8b5888cf0dac17f86bd0d5e24f44268b1d179e2fdc34486730cfa119c45fc7e314d61f5452547e38fb61f3c52644678fc6074c23347e3925e1f3c498446788ce11bc1cd8253091e005400d87e3125e29ac5118a5d130207943a9823b129a01ec02f80dd19da4b5a3f1c4670736094c247801500361f3c4988a2514be295c4c181e50eaa08ec3978619129e01ec314805f01ba21a467687e2909b0dac35e846504a624f427584e909c6125424780150926006c00f884d0d962cbc531892b0c7a1a0c3ed90dd143e291c4fc81df03a607944b3812f12fa252403d812300be378a426c36b127a11ac35e8253091e1244378884d0d1219f465d88bf0fb6288c4f882bf173922fe35e836b0de20bf445f89cf1496184ca7548bf86d61af4378884d0cfa19cc49e846708d60bf435789bb138a29145218f8d0e5e18643c0862913e653fc45f49bb8d7a0dac378884d0cfa32ec339868903e21d6c49e846708d60bf41cd8b21092a124c55787410b0e209486e856d0c2615e43b694eb137624e44e089c9138e270c19e80df0e62145c3aa943e955f094c2478015003627dc5d28079155d2e96129848f002a006c0f2807b155f0afc557484d927a11bc23582fd08ca12542488b430dca3e34a758b390eda1e042e9823b173221345c387d91766178449689fb12fe28f40ef80e1020225a2426ca67125e27f452581df03a607944b58981109a25325ccc7db0fba299a45bcb8714ce1f7452546bd86d62c8449e848f0d7a22dc1a1874717322e9441287750ef62fc417f8fbb07b627ec3e989fe97e32f3c4d986c314c12f3e3e98bcf136d2e966b9846b1b052e662758021172f10acb5748b786d6094c590893d091e27dc45b8b9717322e843cd8d7108de354a5d0cd7308de35525ccc25313e12e5e2478b970f3635cc67882591ac922de1b5825313ee2c8449e848f17ea22dc5578fbb08de3d7c4f8c0150036438a45bc36b04a627dc3c38b21127a13ac2718495091e2e8c2358d731f063fd47e1848f002a007c08880cf01aa04dc0b185211cca22dc7b146bd8eb21af41a1879b17aa516ca7146bd802a007c35e89f10b1203524f8c6bd002a007c59389f0972f35c467782591ac52abe7dd8e0b04b23e3a4fbc021002a190411849f18e761d641b58253164224f42478015003655fc3cd882517aa1dd459289f713e627c41ec807b1f76046c5d249f7891e1f544ff8a6507b21b0c7dd82ff136d1af639d875906d6094c49e848f002a006c24885790b0215f403d957f0f3620945ea8775164a27c43ea89ff0d7a28924f8c48f092228644f986bd87b22e721b5cb21127a123c5cc8b9706d61af43ac873b174227dc2bc85670afa55fc3cd882517aa1dd45928ab713e22abc4c949f1891e1a2c33d8d1113e23fcc77487b514c927de4fb8ba18eb200841a1879b29c619044808bf115712406622890093ef1d644fb873b091e2e84345868f0cf62fcc5fa88250eea299450f8a590faa12cc523856d14752fd66b8846b1afd2fcea59879a93ef123c2488d8b0f362fca4f8c3d707b22fcc4f689f7096627c25d0c015003e2abc4c98b278b0e0352557c7d513324edc4cf46bd86d62e5c5cc893d092a124459386bd276e1b9422f8691275a174c530839f0fba291c83485e112fa28ec07090a70aee28ba35ecb2706d62e5c5cc8b210d5e24f427484e3092a123c2488bf503e21bc4361904d17f2266c52989b314b629a434686190faa28845248bfb0d7a1e6c5f984b3147a15bc2b1894b14622abc4f291032ce61dec13d8ba113f5) (ReplayFast.packedGroup 6 0x17344b585cf0fb215e44b4436b94c229943e58a6280f30dac5e7807900da24f4247848d1cfa298a1b5c6ef02ce0daa5f8c97d129229844f180dd0732356a1b5c07912562f3c377807900da24f427584e9091e005400f81d103c6495406880cf25b20e9c1b3836b12ce27e44be81231e823cdc3c78a630a7e12325eac7d114c10dae227836b09092f3e3778079179e13ac010967917aa2df43774bd589d600843164bcf883a108c2128b35927a005400f80cf01ae079c2c08b288ddf13ac0108b35052201e4377831512552cd6377807916692c2e01080150e862c2a5c1c4eb00422e425c0c20d11c12de6010921e96cb0c843144a8f82b2056c0ae848729ca113cac8495589c60054049832101311bbe00a801f09121bbca6c841d0816255490b848a92ab13ac0108cc08ddf13ac01086ef0916114414846ef89120e9c1d884eb0042005400f9067052901e627584e30042005403c86ef05f20cb42448cd300f21bbc17c832d057a1222377c079002a007c53b89550e2e0ec41d386ef29b2033a377c07912aa1c5c1d383b100da1bbc53b8489127a2a3c4d98b65136a1f2ca5d89b696cb005400f8427019d2d66205829692ab01e43778a77091224f45d294d9083a10940568b588d070c8c34146ef80f213ac01083b30e2e1bbc19182908ddf01e41d9871709d600845bc848a85f3138c00a8adb012a0a26191848880f301b417c83b30d1219cc3458955064601e414486ef15b6459496a94bf0df11bbe17c86890d1601e41448955064619cc1d9806d09d604c437c86ef057a4b5203cc015003601e40f1807a8513255417c83b306462e0c010867d002a1a2c20e8231084a0f5c3398689051202ac489428981560a24493495589d60084341806d05f21d64344868b12aa00841d984eb25aa0a424aaca9303e213a42718495091e005400d801f08fe2a3c4c289a7122a07740e881e303d22554097893700f6017c6df8ceb0282390c70a42f980da07c45c08a9316ca0be423f8a8f179e07a448a4a8f891e13ac0108015151e483420494c6979f11dc23e847f00da24f424a80150926007c4d989ad0fa21f5c4db89b50eb61dd4558879d0f4e1d1406b4b65970213ac010868317022a4c036893d091e00545b28bcf2ce24b54aaf83a70dc247fc5478915136626dc0f487d113592f3e5c08ba589d654d2549c4e3002a2a4a5c0c06d17022e9400a801f179e07740f18bd505722f8ea3180ce97ab0c8c37c8021002a006c16b80ab19a209ec03d8d250cfe51325e7c32300da1be45c08ba5091a185449e8021002a006c00f91b705ae334449694dd090a1f4466489310eea443a5d2cb81064601b449e84eb09c6008400a86f9174a18f422a912102621b846928bcf0126054c8284bcf89d61254010801509260b5ca2682970c8a43725d2c48f1dee12440f4892f0f1e549c7f64b81883a108c5be4b7f8dc20a5a5bec015003e44aa5acc015003e24b449787cb12622d3606783b122012c862f290f29637005400f80cf0af6035a547d66b2cbd29de19184eb00421a0e18b82908c531eec148438b927a13ac0108291052a1eec370840f076618f21b5c31524890be627580212cf501b60368b2109260be40f886f10c520dac547845105ea0afc341838b14ee32ea547cb7d06d529de1e5913e8d0713ac01082bf052918f631e8683149a1f2c52546838fa21f5c535463d94ce29a43e68a488c5b102414a452b92f2258c4f9852b12890dae0368b2109d600841b583a717010dae590806d16ca18a417c86f103e213ac010836b0d8218b427584e909260e1c22a844f0f0a44fa316c2f505210dae17c8b2100da2d9431e836b04a618a427584e30da607c43578021002a006c1608683052e113c242837b2b8602ac4968919124e4f0410588ef118618b2341c2f90de22c840368b652abd18a617c86f100da0dac129848f0d861afc314946313763e5c2818f9e8c7b0be40f884eb00421d6431e86c30f362f5414a463d85f21d640f8863d0ed22092144c92f1232247c494823b051118f617c806d0cfa13ac27186d316420afc5a642f9891e55fc27584e305f21b2c31e8a8f00da0ecc34187590da20dac1298b2109d212544128b4d083a108c2058785220227c458d8a1f28362cac6b781e30b0229da58dc41d0b0e2c6a5a6c3b309d613a48b2957b09092c6e1d984eb09d2108c20587852202069c0f481d5125e2464486890f169a2442547c4eb09c60be4365863d0c821b440368b2109262c6c5d28a8f227e0e1c5bf4a8f927a2ca45ac848906ce079c5474ba5891e55fa5acc4eb09c61b442058423083a24f459484e90f0a115424581a703ce075453189e31292259c4be8b4d81ba208258dc4eb09c61b440368b21002a007c1d883a7151e108c0674a8f927a2ca400a801f22aa033a17cc06d06d6094c59084e3091e0054547862905f20dec1b9879b136212245a68a938132077404a42f980da518c58d836b1642123c4d889e305f2081c4e58d631aca1e6c96a4a8f80da2c842758021084a2a3c1d98b80951f2c84036842516ca0dac12986c70d5e12542488693151e19ac9b7845125aa34941c889e317e22942547c36b04a61b1c9c3806d084a2c8427584e3092a005400f84550eea3494242837307623fd494680d4898f25cc0e08a048513123c24883950e66082c7ca8f97098e))) (q (ReplayFast.packedGroup 6 0x6e4377807900da0c7448e422380f201b424789971dee24f43c781b903861bbc111868b1315088e0b9848f1f1e538c10589d48373265c377822303720f5c03c8a0900da123c77b822b13aa1cdc35e89e1141d08ae216842914221ac44d241b980f2088c5048203038616a4377806d127a123c1158a110e5e265c77b878f0d6226940dc8a0f0fae281c2df8a030d7a08844c583690e151af65048203004200544ea8231292619dc4248a0b11862f3a0dcc22b038613a427181b9091e124449e80790456284403689971dee1e3c7f686730d12282c35e8a008457088c0e185a90dde01e42e185c5140e280c1158a0c89630da49e0422b80f2282439a820300da24f41158a0f0fa2284c1b4877527821ea43a389d48457282439a82030ce6282c30c862f263a14a2111c1c30dde01e4036893d044608ac2e187430f52281c3ba8a130fa2283433e8a0e845701e45068079142201b449e8495091e124c2488ef70f1e1e2c7f68d810c8a119c340867d0cda262c5078a0b0f961f5c1d1823b0966284c5038a0521ba07042b78b8713d5088e10186ef00f20f5c115842f0852088c50889d513161ccc1ca834f21ea23a44cb89e10e16283a115c6ef00f213ac258822b0f63104c906422b942224f42758021002a08ac3428a0f165e1f2c5098bfb0f6112c6275841b2419070e37781c309d601e42588833142112c6247893d00da2c245838e7d00f212c44068a091676262c105820916552cee3458a0c8963123c49e806d16122c1c4ed8e7d0f0e01e45978b3b0cee1a3450584b114012cee03c893d141e1f5c50387cb142601b42478787165e3bdc59d8b8b1412119c336865114152e2e358820b1657269421489d48ca3130403c806d091e124c248865109661a5c502958d226d2c2649e806d13b6123c73e878700f212540108015092612445848a0f165e1d443e587270fae3bdc5098a070f1a2cacaee8b3b08ce191433683a321ba282c4f5823b096628140e0856f170f25cca2f893e96571a3413d8b2b14012c26247893d00da39f44cb89e18042005433e868b2bb9265e03c8a0c92b310a465e41c38dde123c49e806d038639f44ac842913c20adc4cb49e192b2123c49e806d0fb21e1c03c8b2f13c23f14192892c93c324f4036848f0fb22e1c2378b8b2771265e247893d00da2c1c4ed87db101a265c5238a5113c615b451d820b13c22662583cf9d0f1a3e624f0c5830cf6287c2598a5893b7123c24890070f1a40124cbc06d101a24f43ed848f09223bdc3c690051f321a2c58386730d12276c1058993132e2634259856d1321276e4ee89e113ae12cc2b689da960f12442479005148619cc3448a4f143612cc2b68a3892b324f43ed806d160e2c245cc868b101a26c452886b112b12e66036880d091e2e644cc89b114a21ac41048f9c973301b4406893d091e3bdc3c68f9917322fe435889bb13292e66247801b130a26b42c395bf0d1224dc70a805f134d2c1e247893d00da39f42758021002a2e645834c0580be38425ccc48f127a01b473e84eb004200545848685197a08ca584c93d0fb21e1c03c84eb00422cbc6018bf6838713ac0e186ef106701b4246842f00422c220e1c1c3180a1bba1f4c93d14ce1f4c5358079165e13ac0108c0282f726d4101893d14ce1f4c535875b073e1d4403c8b2f03e22e64525849500420054249899d045e08ac17f874b104a4374336876d13fa2ce419e843f07d208ec12f882f1066216c878887322ba197c2388b4302f61b846148980980b24f453387d314d601e459784eb00422cb4601cbfb0521300624a848f040e08244f38a550e96193a5fdc4eb00423e343c0829497eb0c34a5d4b2d927a01e45978b2d125e2e8e046832501592cb65cc8b2c95ab2e645258b2f08522e8c56a81df125d2e8e237846d04e23b4256ac48f1ebe2e8c138c325125d070e3778ad517ea00940e1842929c5070e0128bff13ce01b44068a550e6e123c4ce820b1f3209c449e84e9091e161c52585750bf2181c7cd8f55038617b2138c94d04e2159c51f80df0afa21349d84271802a007c138480d892a123c5fd402597fa008400a8a55004a2ffc118402584060884062899d019a25341cd8a330e6a009452581b714c61a24339884d14ba03ec40693dc804b25342c1856d109a009451f4bf595aa008400a8bf517fa08bc5ffc68b14c52ff633e8a6297eb1bbc0368495091e2fe45fa8bfb8e7a193a5fcc4eb004232f4a714bf595aa29544da84eb0042279c39b904b041a21244618a6305221b7c52e8bcf8c3218ba56ac6ef00da13ac010848d0e761e9c3bd842f052925662478ef692671254247864f0d0a55aa377c07900da24f44ad86ef126625a44ac87db0faa25ac4b6873b27852566499896912c6255e2c3801f002a25462bc80d092671bbc03c895b00da24f41cf87d90fba1f4c4b5896312da12349e1906907ae1d143a3895112be255c56a893312b2185c2e985e1239a25824acc96303ca243a377c07912b624f42748495091e124c00f86ef179e25a43ee87d312c625b44b385bd0eb641a43ba81f112be04bc4a8879d104a3d3c3a3895912ae0f6479b8ee115aa05f4499890f03ca3d7a5e7c07912b61bbc036893d092a124c3ac8bcf12c61f544b3896d17e707c43ce86fa979f01e44ad86ef002a007c2de858701a11bbe49e84e909c6) (q (ReplayFast.packedGroup 6 0x1bbc036893d091e008400a822b07b20fc477b93db0cfa08c421486fb004a1e3c08c84338a0a3b82214c3f10852160c0dc893d0dde008411183d9002a4f6c11585e7004a1f3c512806d091e3bdc3c7801b092203148228b9c8853008411183d9002a0fc49ed822b040606e40e185a90dde24f424787e3004a171433e8231018a1a24339816717520c9421487d5126110a651489930736251450c8a450a52017c11d8b8911310fc611581b903861bbc036893d07e2170c37d862487e30f6411182030372070c3778079127a008400a8429063e08c4012866f166629644f1894913322c6411d839307e21ccc02f95de885324f40dc8b1d0456088c0e186ef09d6125424784930e8243740b3955517510f6611581b9127a13ac24a802109261a2c3288b1d07b231143a0879687b324f434581b90ca21a141118203038616a4377831f004a1f6c1ec422b885206e449e86ef0b8e088c115831f004a0f5c10181c300f2008400a95dd0cde2ccc4f08b191292278c4cc8a5900be0e743998a908853088c37789e10d0a06e449e86ef0b8e088c115831f004a1f6c10181c30b520f664f18a4714a21cdc55e85bf0ada212c5178a3b1136145c293431f8042005459e823284571bbc11184eb0f61088e0e186ef044608ac0b994e28457088c0dc81c30dde01e4036893d09d6008411587d90fa60c345978ad5180629aa186c93d0b8610b418f422b844606e40e186ef00da24f4186822b0b860c7e3a391150d790c36275802112b108ae49e848f00f22cbc0dc88b70dde13ac010892d03be08ac5d483190521088e0dc81c30dde01e4036893d092a123c24982230c4612c41868b2f116e3bdc2df874f07b2299c4f28bf70d621e3c86e89b302e63e3c1058b3f09d6008418f43d98962088c311830d0dde070c49e81b9116e16fc3a78079165e01b424a84930fb21f4c4f38a6b21ba27f41ec87ed165a10ca18fc31f08511fb62478f8f041608344ce87ed13690c3625881b903861bbc49e85c3061a1e2e523852d8fba2982186c93d037212c437781c30b861af43ad85c5044601b424a848f092607c43ce830d0fba27943c5820b041a14b44d987ed863e0b5c0b58ba88f171af4271848f1f1e11b41ec8f5513f64e647a7430d83e224f435e875b0eea209439293b713ba29244e2830d1326082c17e8b9e861b4edc4e281f10eb61dd4412872500da19dc522823d0cee29141c9876711ce23a446390f5228e412c36b830d13591af635e8a4d0fa6292235ec7dd0faa29a2296c9930fba266a258c1b903861bbc036893d0962170c29685c70df6194434589930faa267a328c06d0b8e1bec37781c30b8606e449e862594ca1f5452345c78eb2070c24a848f092655fc3ce452d89621cec37781c30b86088c31181b900da24f4247852d0e3e358c3d4842f137514b639d8759092a123c249879d104a1bec3bd8b2504163e3c1ec89f30faa27fa258c223037224f425889e707261cdc5ff899d0416298c3398a5d0476186431788c50fd620dc1a7846b04bd12c611181b903861bbc036893d091e1f6c258852d1dee1e3c31285c713b9189649e806d091e3bdc3c782230d62070c37785c7134208ac48c45c7891e082c0b98f8e8a5b1cbc3ed85a913c6291c2b6820b0b7e28ec55e8a2f0a2e241c42544b184461cbc0dc893d0fb6070c2d486ef0962278c523856d0b7e28ec51785170a4e22743f593bb0b0e2522258c2230e5e06e449e87db038616a4377806d091e3bdc3c4868b130e264c19d85bf0ada263c4c887570a2e149c44a889d0fda1fac3128abc844706e40e186ef00f201b449e8015003e12c4111852d101a29543ed8a430b7e2c9a296cb2f167e1a0452a87d914a512c624a848f0b8612c4b1984c794861f7452944b1892a124c3ac880d14861f545288bf314ad088e0dc81c30b521bbc49e822314aa277c3ec87db0e6629445298a430b7e15b45158a390a2e249c293822b113a26ec3f58abc844706e41cd81c30dde01e4036893d09d2138c24a848f0c9e56344068749165e171c77b822314ce2fdc4f2878f1f1a14b40c48417936624b4115c1df1745088e49e806d0372203437787d913ce2cb488d89b48373070c03c806d127a13a42718495091e06e4111864f101a1d0c3a5874908ce283c5088b2f13aa171c3e586810cda4f04509898b1416239c477823b0ca2231c44486590a06132a111c1b9038616a4377807900da24f424a84931412265c0f882231422170c2e28a0714061cd4115898b0cee1a2c5058a0f0fa2284c3ad93b70f3a26f420b823d13aa4f044738369118e08348a389a50dae0c3618f86f8845701e45048223142201b424789971dee07c40dc81c30dde1254249830d085e08ac3ce89bb1ac90c3603c86ef0386088c50885c514061cd42e18a07037216a420b89d504160c342588a0e861b123c0dc80790446284437781c30b86281c20b89d504163e3c4cb806d09d6008439d87a90ef627ac5818297061a43ec16b441780f201b449e874729c61ea45078775063b1f44509422380da123c4cb8ef70372070c3778079127a1244397878f0f121ac44d28223141e1d443e587d71426281c2df8a03063a262c5fa83a3137a08e40b98f8f1afa189410589d5018a24fc3b388e711d2030446084c6863b1bbc2758021063e0c7420b8429852e117c3709394863b) (ReplayFast.packedGroup 6 0x2cbc45b817b04460534067894b01a2089c1ce81b313f60cf421f818b12fe11845d985630bca4ecc3708a3d167233145a180df047a43ba0c5c0dd17760d5442f414d826e24f43ed80fd116e05ec1118465165e0fd43ec81cf12fe06ac0a68443019615a44f284b1147a0cec1c994f713f61d5c070884321ea1e0487990f1103a21c47c685d3031611c416d8b42829b06ac1fa8137002a007c06b8a31044e16c44fd843f029903f607e85810b0e16241d58a1881fb04dc49e8495002a124c00f92d901a215e42be8567117e0f644a2915f146e4374339839d0366264c3ab80df13e6291411d80fd067a10fc83744c790a2217c86c44b187ea04dc00a801f13ca033c1c994f71086216c5dd897f039f11840e7931e8853118482a43dd8b0e01ea1d5c025127a0f64514867d06d312645214221804a1a14345813b94a212645174079917e284c50887cd140d01b63128a0c804b10a403684eb004201e4115802504421232012c13b004a04dc27484e3002a007c29f80d10b0e172203cc369127a0eac03c813b163a1a2c5ae86730d12123c00a801b092229ac5118a5d0faa292c2c3856d00f621347088a3e86d324f41d5807906d21f8a03cc3ab00f224f45098a110f9a0da450343ab8276009409b807900da24f427484e3092a123c249801f09220f741d58a1108521d0486e813313d60da450385cd0b5e276c79f8a0d02461a2433989731402282c0e08baa885304ec012813707e3005400f83e981ae160406743dd8276009409b806d002a1cec3ba8b5b03421e9a1d5c13b004a04dc036893d09d2138c24780150036007c24883690b9a0f6434586730d120f7403d80d10ace0eac4a68a3f144626746028a5c87bb009409b84e909c6173409d806d127a123c24885810aea0eac51f8a331446292c52e84b30b5a40121ecca630fb6291a1d5c7db13b628dc50c84b314890da609d8025026e255a0dcc6bd11b504ee012813700f224f4275802102762cbc0dc8a0f14221f2c3eb8a13140e088c1b487811e9e3e34148841116350da6012813700f206e449e813b1422283c3eb8a070f96284c111806d091e2cbc77b878d0f121e3c275802106d225cc5bf8bb086d327ac09b84e909c6123c09183c11e7e218c2e7881b029e06a41b3c57b127d06e6036893d00f204ec5978025026e13ac2718021002a22dc0bd82230372026404983250df21b8414b82bd1e9d06e60128137127a04ec45b8b1b004a04dc49e813b116e05ec1118079165e01b411381b9086e2fd40bd82272dc10c76275802116fd06e60128137127a04ec45b817b044601e4597848f002a006c0dc8c290dea2ea40e781d325be2d220dcc48f063a1f644fd81b912fd0c7624789fd03722602113c49509263d3c1b190dc844713a400f8133164204ba0bdcbf70fb21f4c535413b82f6089c036822b004a01e449e813b0387070c246413b86861d1c5ad801f026e13a409984eb004200541118a1313d61f4450385bd01a208841d58a07026e138c1b391e7091e0c741b08b8d1ca204ec720436183ca247218ec48f1e6e39bc091813912e6073c7af422386861d1c5ad801f026e13a409984e3091e00543e986bd13fe16f41ee80d10756070c79b81b906ce088c4c14227804a04dc00a801f01ae14fc113430d8eb61dd40f88824844f009409b8015003e035c3a2807900da24f43d38b1b0eea1af418e8a0683730f745d0417b804a04dc03c893d002a007c50781b902f616f406b893d004a01e450781b90b7a01b41158137002a007c11380d084571d1c3bd84150f51089e1d58747037204dc27484e3091e007c09989fb07ba070c1b38f37024625fc111c1cf17523d7c9d181391cdd070e2758021044105ee49e802500f2283c0dc813700da13ac010848d02f630bc3bd8221163505ee036848d004a13ac010817b0ef6070c110c42b0529070e09b8015003e035a0bdc06d004a04dc00a801f02f61e9a0dcc137002a007c35e8a490eb61dd429681f1104a1d140bdc74701ad009603c806d127a13ac2718495091e008424986ef038606e4111802502f6089c2e185c50d7a1d6c3ba822b149214b40f893b70f3a20945858275044108ae49e806d00f21bbc0e181b9044600940bd82270b861af43ba875b0b8a080c2d4849509260e7c3ee8a47145207c4395879d221e131c1b48766844f080c2478021002a2cbc45b8ef70b7e089c59f82312ad60e6c557866d167208ec11587d91466279c3958e0d08d62382115cb2f13ca28c453387310f1e577c02e805f170a24b40ed83250c91089e59786810cee2ce411388c510d21fac474822b13ca2af4533422b8fb24f044f34227844e1f645198a550c321cac317422794a6299c3978bce84432ea49cc905082f7088449e81b9004a01b437781c3061a22dc03c8b2f0446123c010801502f61d2c1b0822f07b224bc247893d0dde06e4012807900da070c1868b2f116e088c110817b06c20054010874b045e0f645c9422180da123c49e80250dde070c0dc830d1dee088c112822107d21f6452986b1136505ee036848f127a009403c86ef038606e41868b2f1dee088c101849509262cfc1cd822b044e19b40bd8b390fb21e2411d8bf71366437417f89fb04be20bc42d905884572cbc01080152bba08ac11743d983be0c945d4422b916e123c30a8ba9064a2e6a012c2230372)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15b450b423784160e5411d893d0f9a009424c8a190e5e1dbc28b82630fd620dc11b834f04be25041eb82f716e509c63ac84eb09d2005400f85870e8220943c2844f277a0342131c6190ea623343868c5106760cf44df89d713da0c5c20492d4846f0e5c01284990fd62044a8186a71016269c1eb81a7051101e63d980fd004a24f403c8579141a280c33e8583141205ee24c8a0081fb009449e846501fa1ecc3e7807902f62c742c185790cfa062e511814d9466126452a40fd81fa29ac49e814d08ca299c1cf818b14aa1ca411b95d1036d08de07e8a6b127a053445b846514ce0e7c0c58a55046e2c8c2b58a3f0e521d44614845b130227f4221833d01c2213c49e8b2f03921a3459f423794ce009449e8499146653d447388f3118e43440db8c291302116c4fe82370ac628fa11bc75101c2521c110c93d092a124411b866b167208f42598b430aa2174ca7541b7965e1b5c37086dd16862ce411e91468317088449e8465029a03f45358b2f0cda2ce445b8a67073e062c0db8b3f03922c8c22f86e11f1a1f2461487810ba617844c089fd147e110c19e84b301c2039a110c93d08ca053407e8a6b165e19b459c8a67073e062c0db8b3f03922c8c0128b4305fa09c44da82db04c60b8c36b822085c720dc479882f118e195437f876685b7124426484c5125e0c947e4427185fa0e7c248827104c6310c26484c50406300437b8fc884e30e7c417883710b623cc3b3849509261bf4392905921ba27f2110c6c104e21be20e4cb2f047608e459c86df168506de49e8681165d062e0a6893d08ca19fc597414d81fa2ff407e8025127a29540a6818b07b1053607e8a55004a0534525818b8b06288c24c85791465053607e8a6b0ce6297452a8025092a124c3458689133a288c24c8a330b021cfc4a690dd036e27f411d8755087e0cf42c0894d073a017c2b38a3f01be41bc55a40fd927a125424887db01fa05340c581c912c622fc1ec86e51f1a19f4522878114861a2c4f9899307be0e6c11d868914320eac2c0894500be040c06689dc8393062c07e814d004a15e411081c90b061b7c172856d08be1b847c68c290f921db43c085d30b0e1a2c16d81b308860d544c78a2d1286289c17189ee86ab12644ca8a4f128e28e44fa82e3873608ec06f84b3067a039a16dc98d142a286c4a08a1713da28741cd823b0e62037c3ab8517067a10fc83841c98442009409d81c8844324f4232849509261a1439e866f0b0e19f458e8a2f1332252452c856d21ba0e6c3aa823b147627e428b80df067a10fc1b888a70a9e12cc58c418b81fa053449e802503160b8c2bc822105b62c742c1867d05c90b6e01284eb0ada2c8461484290eda161c2c182db0cde19f437442db8dae0b6c50f898d142a286c50b89ed0dba1cc428b833d0627351450e42db82761b741878499138e2654527894714720b6c4fa430f9382263c5168943144e27bc16dc2fd0eaa017c06f82da8443160c3458221143d0b965128a57093228d2171c93d0fb6124445f83d9138a070451b868b127a0f644c9839b04720bf4339867d0d1229145218a19075612cc2c08657128a233441b94fa831703f40a6893d0fb6062c1ec89c512f21a2c4c982fd127a0f6445f8495092619cc3448a4514321d541d585810e7e251486e80dd00be27cc16dc33d1a29062e07e814d05b61a2c07e814d0af20b6c0c5867d0b06009433982e31456271c4bd8a1b132a293c2b682fb073608e451c80e10a2e12cc2a78587114a251c41a94fa85c71cbc35882e309320b92171c98d137e0b8c50e42e59382263c51682e385f60e6c11c82090c324e5a16dc14d127a12542498b1d139625f42bc856d088228bc51d875705b62944342873d1332161c86e839b04720bf44a489f9035e0cf41ef830f10dd0b6e01284990393160c50f418b81fa05340128021002a006c00f85830316257433e8c21093215e44af418b81fa05342c1818b05b61a2c0e442db934e2e8c48f41c98af200940e48921093219f449341c98b0600940e4832503b719f42bc89af093226a20e4c01500360f7405741b392f612644ba418b83be245c0ef891101fa05342c181db03be069c48f890d01ba1a2c489805f04720bf48754181943a19dc4c6414d927a1f642328969165e22dc0bd814d13f61e047c6841709d60084a8d414d829a24f423287d90ee20f7c0c58b8503020e4c06289e4830324f416d88b7067a11940bd81b312fe110c0c094eb0bc228f407083bf10be0724428418185b622dc0ed833d12fe110c2328b2f092a12445a1892d174626cc17d865f10be218442e883b10e211c40c08237047a19ac59c418190a2060417142db916e076c4bf844302f6119459786d70dba1b8459c8b43047a24b45d189b305f6197c41c82e483170cf4232893d0fb222dc0bd81b3029a25fc2218b2f073a03740c58851044f072436e86e1167208f45a141c9846e24f45978495092219ac59c823d04762d0c59f845f06260bd20d9c93d165e125424887550eae2ce451e86dd0cd617841c187c8831724f43ec814d12fe0f7c221885f21ad053649e817b116e11945978461176617949d986e116722d0c23085e5127a1f6459089fb17661b84823849103824ecc6628a3d03920dbc49e87d9047a0f7c19e894b073a037c26340fd927a1f6c3ec8465002a007c09b83f501fa) (ReplayFast.packedGroup 6 0x13a401080150036007c2488f4f21e6116c17596270322427c90f92b9025e0c8418d81d900ea075433c8a1e83ab07543c8878f1c56131481441d5a88204643c684c309923862060c93d06ea0d9c1cd80c10fae01e40ea8b1487370cb40f48b2886cf0dd449e80fd165e0d9c37a8bb086cf03f4060893d0fae281c1b3807901fa0eac5094375927a03043eb807901fa0dd45098a0707360eae30990f2873724f406087d701fa0dd4503839b03a624721cdc0fd06ea24f406087d7140e0d9e0d3814f044f077c48e414f81fa25cc4f58771127a1f5c503895b10ca0f04091885f10c6206c0a785b114060d9c224833d00f203f4509893d165e089c5b54375927a03043eb81a700f213a401080150036007c1b5813703aa18f459494dd08aa04c40e8871b135a25e4097894507fa07344f9833d0ee211245dd852b10be174c5b595f927661b84522823d1389075649e87d706d604dc0d384e9003e07540f481e7025e24ac4888931121a0dd40e6891a86eb037422a892b067a1dc41f584490782040442f85d316d657e49d986e1125208f448b436b86d607840f4890e86d7008400a801b003e258c0ee94dc839b087c7a7419f889e0e9c2048484818301e407e84eb0042283c534845501820e9c0cf8d250c5a12120cfc0fd141e24f41a7819f1651030607e8a0f01820dac1a780fd166a283a060c9e501fa283c06083fb06e9030607e8a0f13ca067c06081cd0d4e252a1bac96906d7077449641cd927a2ca452480fd141e01e45348455034e0ec40e681d9090a25fc4b485af043e237c4fd421f89d6008410f40c1927a03f4507807914d2067c594845509d60084421885b0182252c1d881cd03b212144bf8969177627ec10fc7810816081e7c68290818301e453484910182037406f897f038228f2060c0fd141e27940d3892d03ba20844b4407981fa24f43d980790c7a0dac10387cb141e087c060819f83d224b2060c93d0f960d3c060844f002a007c244848b081a485a060c93d0f9627943b7875309d613a4010801f13f6112c1a784891032108c4b481330182266c1d78717052d030641883e50e660e541cd89cd04720304245845312fe0f04958885e81830cec1ba83b1129653dc42180c1033e43c21cdc39507ca0cec22886df0e2e296c1d8823b129653dc421885b21e20f040cfc0df12fe28f42f1819e843f01e407e893d040e1f2c50787b306d618f42758021074e087c38b8237052d0d3e196892c846f0e9c22794aa843f0e9c49e87cb09d600840d381d503ce07844bf894b12d2037410f89fb089e10243418484843f1dbc1f583c10246040443185db103628f40a785b10ac628c2103c93d00f21ecc31e80fd002a007c5088237043e161410381e101a1081e49e80790f660dac31e80fd1422081c1cd841f069e45521cdc39b127a01e43d980fd1422081c1d3863d043e08dc27484e3003e173c30b856b0be6114ca72840918390e6e49e80790f660dac07e8a11069e20c210fc237146603f45088207074e24f403c87b306d607c431e8025092a123c00d801f168e126452a874b05fa4ef41b781e700d62f14243838d14fe102410f436f802a007c068423780f203f4508893d0f660dac11b834f865a24ba11bc7b3127a01e41b581f101fa2844103874d05fa18f41d3823709150bf627584e9070e113c12442e388a6458a11bc1e9125d081e03c8a6701fa284449e87b306d6279c1cc872d040e19dc52e868114aa53d447388e9118e43d462889cf2ce20f5c1a84207933a081c519807913ce03f4508893d0f660dac31e82370aee267452a820b14ce1cb41cc863d0d2e53d436f88ef11d2273c41a90f517b60d3c4da892f07ae061a11bc207146601e453389e70e5a0e6419d893d0f660dac31e866d0cfe29745a3823b0ea615ec2b18767129a28fc47380df0966231c87887b70cb1081e03c8a6713ce1cb41cc80fd142224f43d9836b0c7a009411b8a5d0ece239c46382e3133a08ec17e867f168e081c262884d125e19641d881e70f761b644e742fd933a299c1cc872d0ece23a487a8a550d2e082c2c295cb12990b8e49e80790f660dac01286810d1a295424c8b46846f01e449e87b306d60094336823684c707a4245423794aa126433a8a22840f01e4533872d0e1623a487a88ef106a08ec1cc80fd142224f43d9836b0c7a138c00a93dd2226080c10382f7136a1b041a883d705ae45540c3809280f31ecc49e8079046e098c17182718af20d0c13842e3927a08dc1318579145e00944f1856d0b06161c51d8a1f129204ec1cb86850cde266452c82db80be12cc481426394c61f3452342378d1219f411b8a550f66009427480150036124451184991466098c339868b0b02159c5258a5d133a01ec4268a3f0bd617542598e1a846f19f40f880790f6624f43e68237148615e413885870af20a2600a801f01a908de344893d0f9a1ecc3a984e9002a006c248823704be098c51485810ace25143458a370bd619cc4c9807b01be291402f83a1096608eca428cf31c3623343dc885884c707c403c87b30af209c42c3857913b2098c105828884c715e42b68a270cfa098c144c68b131d098e4a18021002a006c248825300be08c403d8df7096619cc516425f943215e450a4237927a1f340f8807907661ecc012852109322864339868b143a263413889d7046e)) (q (ReplayFast.packedGroup 6 0x33c5b78294839f124c24a873f21ba13ac010841d0529040e07c8103143e01d406083b300f22994880875908aa121c17b834711d600840e7880d05861a14a4b41cf827600920e4c3691451040e2c480c1076615f403a807901f2299422a8487002a007c08189e3083e0342081c34b051103e6060807500f2005400f810303920d2c0e7812d0b1203e20e7c3b322020cb4344891e839303041d981c90d12073a081c0c10766130408181c9039f19f40f88759018201d403c802509d613a417289e90e7e08dc12441c9818201d438b84eb004211548808ea7090d040e26080c1076601d438b867d00f20094081852109320b944e38455220218ac2438323132a0f5c0db89ae8207130406083b300ea1c5c33e8079004a040c2c082e513821154880862b090e0c8c4c783d7135206de1ca8188820703041d980750e2e07c43ac8079036e1a2c41281031662253c49c893507ae44041ca8189064624da0dbc4c10cfa07c43ac8025092a1c4439f82e51a1642f2081c39701820ecc03a87170cfa07c43ac80790d1620943398b3107ae06dc0818a57138e44040c48323135d06de4cf910102f70cb44894103872e017c08180f1847208ec4e440c180f203f401284950926284c06089d501e2283433e8673044e2824505893f072e05ec24c8a030e7e437434589eb13160f9411d86aa82f703f40788a0d044e030400a801f140203e62be80d481e303f406089d50e660cec03c8a13127a124c2488b2f141e1f5c1cc8a0701e243cc4f583e501f228140e085610ade25cc1c2893f0f924ecc1a886e11672210c1b68b4281f324f407e8079142603044ea8733165e283c1cc87d7140e03c487989eb07ca1dc40bd80f91762073c37081211686111c422915c81f305ec07e8a0f127a01d403c8a13018227543998b2f07321f5c50380f121e627ac1f280f9164600944b9857b14061264504866d167212cc45d889f0ecd05ee49e80fd00ea01e450980c113aa1ccc50783990fae281c07890f313d60f9407c854b140614fc30b414f830a2b8207cc56b0c2e28142d4857714060d44a23889b109503c607e893d141e1f5c50380c113aa0e64399833b00f2284c2e985e10bca28144b980e101f227ac1f280f1127e053c59181b710da05ea0dbc0fd141e0e643f388a082f715dc501414f81fa283c19d839901f227ac0a788a711e24f020a7c0fd141e03843a8893d165e01e450985510966282ca2f86dd044103e607080fd141e1d4449e8b2f00f2284c24a84930f02437422d8f8d0dae1b745a18b39089a08f442983711196229c8a3886d14121d2450140f181fa01e4509893d141e1f5c50385e1140a17944b980e10ba603044ea83990af6429c50140c180f203f4509875b127a125424983430182283c39387d7140e03c44ad80f9104a43743b689eb10ca05ec50281b70ba617944b9814f078203840d4885f127e228c2bd886d140506de07e8079142601d40608a0f0e4e24f43eb8a0701e2088c0db819d12e506de249849500f203f450980f921ba01d40608a0f0e4e24f43eb8a0701e2256c27484e302f2053c0d4893f0af6173c30b417b8926125403c80fd142603e486e80c1141e1c9c49e87d7140e03c44ad8491038215bc4b9814f035224fa07cc0fd00ea03045078727127a1f5c50380f112b601e4509802509d2138c388874d0e9610a450185cf141225cc2d88499164615ac30b8a050ba64c62078c0fd127a01e450980cd140603c4591856b140a03e4388874b085228244b980e101fa283c49e8b2f00f2284c3468b3f07461d9c85388e70ba6231c0db87c281f3283c591856b140a1d4459783430eb61254249882521ba1db44f5833d08ce1a3433a8a09167e2ce430c83a311825322078c0fd019a280c07e8a0f127a2cbc1a1807914261d6c012849509261264504874b0d02209486e8b3f13d61c2c477883501e2031449f40f1927a2cbc3408b3f039203f450783a30ea2123c02f945f04c225cc1018bb10de25632060c0fd01822834012867d0d1203340bd8a08818303f450686891402130407e895b00ea009427484e3002a006c33e82270d16282449f898b00f6126402f8a030af2281c2e685af036a37b203ac07901fa13a42718491018201d450981d5140e28343398a0b044e24fc078895b03de17342d781c1140a1a2c34489f11316280402f80f881e303f403a80c1141a19f4504802501e2033410f417b82f6280a078c0fd018201d45068227034e03c2113c67d141200942c08a030932162450040f193aa283433e8a09004a24fc078821f940612643448a0081e319f4504857d0d1628044c5805f01e1075607e8075044e01d407e80c10af20d841b74075818201d40f0801f0af200540f380d080eb030403c84e90926124403a838506fa1154229844f05fa11dc52689ff130617bc3a0856113d229041f296a280eb01d406083b3090a005400f81d5043e108c69283e8843f030403a8a930cfa32ec03c84eb09d2138c0108295033e103410f831f0b9a25b452689b713d2295c2d7820d0be1075603a80c107661214275802103aa0a5420684eb004218b459a41d580ea03041d984850846349459a407580ea01e453b8a6508f203041d980150036007c0ea87c50f920c6c5f78ea4863713a40c9950c83ab13ac5bc830b2dbe01d649e807914ee299423f80c1004a) (q (ReplayFast.packedGroup 6 0x124c24880ef0ac10e561d2839d141d0e4622b945a84830904b3b438b891e12447c38f8509863e0a07ec0fd00ea284203cc07500f229aa1bac5d714810dc61018c0081f3166407c43698e7a24ca1b3c1390e710d86351877686a300aca2a434d8e56511a19dc45515610cce1d88bc4863f1374a2b431b874a5402185c41527690bf621785e685b70e941a64289838e2aca138c3b322010926395870a8487183c47e42218076568a10fc4f32705073622a90ce80eb1e1c03a41ad80264d920d4c3431bbd04d61c384ae825b58a429840f98e3a43b2078d6291e4903a60a49592818324bc03ac0c1127a03e40748b2900ea0cb4096407581e224f407c80e9165218f4060807509d6008424481350716116c14a4135927a03e4074812d8042005400d801f125a1f5ca6e40f1818224f407c80e90c7a11545948075002a007c19194d91a4a2d32074c0f10b0a03a4060807500f2005400f81ad03521224096823720cd04b603c8075018204b40d6894f01d206a440c848902f25364205813512da05ec4ff41ad825a05e407880e901f2030403a81cd0912087ca6c81ad081604d4486891b02f6243a10fc075018203a407c80f1039a08845d241cd8c560bdc191832d062e24b44898917122a19fc3938b9f0412249a096c0e901f2030403a812d039a11543158223277a087c191832d125a244c48a891907f2443210fc2230912088420696e0839b03c407480f9018201d403c8a69130606a4229848909160f5c1d783a7133e27a433f88e10416295a096c0e9018201d403c812d1306114c0d48831033506a61968930825b03a40608075025a073411096e0825b0cb448886f5185103a607880c100ea01e45328455025a278c11b93bd13f2259c1118585129205ec4be85e501d105ee0d4812315c104b6078812d0b0a2522096c21f00f22994060807508aa05ec24383d7025905ee10f817b018201d41d883a708f625244f193c111d243d435383f9136250c4495418989d600840ea40f181e2062410fc0f914c1075619082908313030403c80f901e2299422a807501fa12542488727143e05ec17b81d5090e0f5c10f899907461d9c473885b0312532c4e5418992560c844d8818921b2278c11b89f8843f030403a807914ca115407e8727143e05ec17b81d5090e13ac01082431d4d075624a849107622e3c4a493d9047208ec4e586e514b105ee060807914ca115403a848909160f5c1d883a71292278c096c249278103c607c80c100ea01e401281f101e20ebc194862b0cee090c2458a6914be2744229844f05fa1d44393823d130627fc34082e50e9a27a41cc945f043d03c607c80c100ea04b40ea80f1133605ec393910109120e441d883a707ae24d4138898681e303c451083a3123e0cb40989101091208844d383a707ae26fc0c489d681e319b422a875b03e20094010801b05120ec42b787172202094417b832d071e039449687270af603c416d90d1103d0b6e88984c51246244445d8920851319b4144894b07420d3c27580212202122411083a707ae27344f2818916b226ca144c015003601ec39383a3051208e416d910109120e9c185876711d243d405783d70d4e2462185c3d7074e24ec0c48937035a243216dc2f7065a4f6448642898e4e0a2417b83171272272411d93d885130e8c393910109120e9c1eb8221137209c449c4221a2020ddc370955e83ab04b407c80c100ea01e449e8a69168e267c39383a303aa27a411089d1062e1c5c24483b107ae253c138c767049323a487a86a6844301e4096893d01f22d1c4cf81d513d229a41d18727018201d411c822107620924245848706460f5c0c489b684930e8c3a88453089e260c4ff856f14821c2c070948711e508864cf8239002a006c4a7807b27b20bdc057893083ab01e407c8a690e4e07c4060807509d613a41d382370e961c5c3c282fd13a220942458239071a0bdc03593d9129d04b60f880f9018201d403c8025127a04b453482e514ae2d1c4cf8727039e1c5c4e8823903aa27a43a6857b05fa253c24582f727b1075610581d5043f15ec4a741d58e0a017c5f041cf94ae29a44cf83b1074e253c4f4870500be082c4778697106a1b7c5ef89d0825b073c00a801b018201d407c812d076201ec057848907ae04b41d3892d1226249c7558918839f29dc060412d8e2e4404191832d125a244c4938915122e1c9c1048bc281f3030403a8079004a0ecc07c8579025a19f42c182e522020cb4081412d81f215e406083b30eb201d403c8025025a2cc4243837d08aa209439e858305c904b607c8583025906de4dd8995130e08344c2412d81f215e40608079004a06dc138812d05ca28d44f486850cde15b42c3899f14be29044a7839505b506de1eb80f90af203041d9875900ea009422a910105ee0d1c47581cf03aa255456d808d277a1eec18f880d036d075603a80c101f20ecc8808759004a0bdc1a388eb039e08842bc81d5043e0c2c08180f90182115439e8933277a255a10fc75905ee0d1c47583330586203408141d580ea02a20dbc1d5043e12644d389bf131a06dc4eb4221802a006c1ee421f938e26544d781b713bd07564c789c1135206dc4ec41cf8af2009434283270207249c48f8499124103e607c8075018201e453283b308aa121c08185810e7e073c249849521ba13ac0108015003e) (ReplayFast.packedGroup 6 0x6ae0f88103012608c407e93b716b6092418b90690e4a1d1c0d980c1160a0e7c221825f0676276451589c1069a257c0d582fb13520c9436186f90dae1b74516823d2ba2451a17dc2fb1bea412a1a6c2fd170226a219dc10304be0e7c39284991a6a0d3212fc747067612644ec83ed07de097c4d4433b869a0fb41f789af04bf0bf412f4313ab664d7212fc95f09322592118c1f104620c5c07e42318462040c0f88a090932097c501423183e2040c1188313127a22dc18bc74316b50c4e0f88a43093228a412fc24901f908c60f8893d116e1f745ad87450e8603020c3c1f10625040e50f81f1030e040c118825f06270c5c07e425f8206061c5008a1907562882118ca01143228943ea893c830f040c0498187031208c422a871b143e07c45ad87450e761652118c189030e040c50c849500420054249801f144a287c0f8893d0fa228843ac868b076619f439d86730e461dec118842115721224b09911c846327b450d898d09d6008400a89d70462082c4a98a1d144a024c01080150036007c8a992d5182226fca5f83e30db23e4a0c4c1890125075618a81d483130c540c480928207040c50f418780ea288a0c0c34705ee122a081c181131a097c51083a3012624f403a8a230206286c394876711de20d4189833b0d861be434b86dd144a1f4c5008425030d0cee510898d1436269c5ed89bf0dbe1a5a189c09306320c944df90d3134d097e4c6809303e217d424a80150926006c3ac85870cfa15b412f8075128201ec50d8a170e6a288c1d080df0eae145c39d8b5b0e4628943b6877b13da0cf4225832914020c4c18c8325137e269c11c95a520b10c4e03a8a230eb207c424a84930e761c8c3bd89ed06261b0c3cd89a705fe0f6c768431380ea288c3ac81f1092a124c39d87230ef627b419e876d0cfa286c37c86d70ce60c4a194c09309c6005419681e9091202c4213830d884a02620c0c1810d1628820c0c67701260cac0f880751446040c50d8181140207a41d7848916a2122c37c83870f3506063948075144624f4129818101260cac0f8839f0fa61d9c51288e711d24edc5ad88c721ea26fc3a3823d13ae451c82586d7134e1b0c37c4103812607c427187430d7e098449e8b5b144a1f4c500832d03d25b0405694bd091103061868a30812724ac049833b0206248449581f101821d145ad83290c3624f219dc57907e90c36510849914a5040e29080250676024c1fd8587061a040a1fdc33b01260fec2b683fd061a14841948025127a249c17284990fa628821fec0930182124c2488775226d0c36194893d0c2224ac060874306190fee19d85211256024c1fa859086770ca404985830ad6161419d839d073e252a19dc0c106760fec3a1892687f70ca4495893d07f61f4c33f8a5287f724ac0f880c116b619fc52b434d8e861d1c4ef433b925607c4060834d125a0fec19d8b5a87f724f419487d312610fe6215911c869b24b439a8329125624f404980c10ece23a447890f5224a1fa4825950907ae11b41f7834d12c20bf44d5434d925603041a6880b0b52447449b43eba2722c6a1f4c4b31c2d0f961a187470e450f761f689a287631dd496343ab8fba24f2049c09312790c8e222843f13fd098624a848f0d7e193a049c09306462474130892486d71e2c506432381821cec191434f885e4472191c32312490cee3a389188653024c48e43238126247406087d512560c36186893084c31f7449641e7940a175450941c787ca267a049c26106520d3c1d3848504c203041a783a7067624c419481e71242032c19181c7121e138c00a809309d2124c248838508a64d348b181ed122215842de83ab12450d3e19181c716f90ca65c180c08647030413084eb00420b6e5c8848884c30bdc060834704c21d145ad893105b624ac19483230182098449e8015038e008400f87d1125a16049ed8be285b70b6c492433397aa291a18bc73b16b50b6e0f38921038e030427584e30b7a2c6c2109463252612320e3c0c1038e0b6cb6086f712550b6e16d8924838f071c060842709110be621384eb09d2138c24a8387089e114c7fa959085b70be416d81c70182109c13085c502ee109c274893d09122a3c3e883b3069e298217cc0c1084e079c49887750cca248216dc1c705f224aa130c1e71241071e0e3892a84931d145ad41e1898a388a0e3c1c703c20304213813703ce13a4490836b1222199406685c50ef61dd448c911d123624c42f789150bb20f8477441e787d203040f381cd12561b5c06087750eb6125424981f10dba1c8c49487430e761d1c493892d119224620f3c931125614841f58925004a0fa40608495091e0fd449683a305b61d0c35f864f0cfe19b4101891f1252092411d88e711de231c41a8261098a017c32c890d0db20ec40f38717122d0b6e29083eb124a00944938103062e245c16d8c510cea24a216dc317122e14841fa892d07d2249c06088cd118e20dc4738bdb05b624544868323084a2dca18bc52107ea24b41f4872b04a6030418b84510c1a0ccc48c83dd121a572c884963487eb009433e858302050fae012893d0fa224b4495867d0d12040a1f4c521122624ac34080250d1a040a1f2c3e50bb225ba1f2c5d30baa0e6c4c843df898a130c70243dd92262464105892687b312542498343244d0eae2ed861e848b125424882448737)))) (q (q (ReplayFast.packedGroup 6 0x304a18806c82eb01e449e810301260b940e487d502762c14213944881c303840ba40c1901a0da416180c0838701b40c0c57904bd05d61f8806e81c301bc04984eb00420eb4070807901fa2d9413840e180de038400a801f016205d48e387590686125424987410e461dec0e1417580de13a427185810b0e17240ba40b186861d6404984eb09c61e6ca718901150e4a4c058417580de1d641a1849509261d043918775127a040c246842100da19f411381c902031f5417240e181c22c3a07fc6d30cfa1b42070c01509c60264037801b022a01ec6228709083a03f206ed1bf0231030604984e3015a02bca5e82cf04f60382037c06f01ba024c24a848f127a01e43a180c1166e0b8c0f480c701fe0c9c1d7826309120e1c3cd80af04f6193a07fc0dd127a030459b82e3012607a4063806f127a0b8c0498b3703d201e427584912c5203fc2448315260e48bc07840ff8e8612542478021002a1094210879b21bd031e1b9837d0301030603780dd00f21d0c49e809309c6008435f82610d02030424680c7037203fca5e8101064a525a080c093002a006c0568ce5015503fe1a780e1885a55aa060c0c10c2a01bc06e80790e8613ac13080ff01821a04070910f0ef6024c90780ac81ff037403c80c10b8601bc3a182610d02138c9d18d090e06024a070c0790b8616f40f881030126125400a8493003612443ce817519ee01ec0f291df0159030603780dd00f21d0c340826103e224f404984eb002a06e41968a7b01824c1c1bd860d25aa0adc8ff40c7891a520c210956a8183037449e81b900f2024c24a849301fe1e7424481e30b2501be06e80e1018e030408087450b7a038406e809309d613a4010893d166e01bc0ef81d3163649541fc830b052901be06e80e1127a2cdc0f880c102021d14249806f092a073c34b875d0dbe1c8c3bd96e0839f2cdc049832b015d0386037810101ba024c27581cf03d20ca434d80e1162e1baa0e7c06f01ba024c0e781e3012624f4171832d015d073e081806f069a0304080874501ba1254010801509263414199893d05c607c4391877b039e252c16d869713361b7c02f83a1139a08e43ca89e507f208bca3142db81260cb40f884e3002a0ebc33b8375297e1be43cd86c322a6026405541cf927a0b8c0e787d1128a1c1447388c705b60ebc33b8375148a31444e242db8e0a23c43f488ef106a0e94049832d0d2e264c36f805f138a03ec11c8bdb034e1e544d68489083a27720e7c093127a0b8c196894f13fe0e94382833d11ce23c43f4836d133e073c02f80fb05b6069c896436d929e024c19681f1075e19dc52f8375297e274437c836d0f36260c22991f286eb024c00a801f0e2e18340ee80ce866734142c9810101ba03fe49e80ff05c70ccc53240ff812613a424a8493092207c4196879d091207442f7856106f20e14242406f81ba03fc03780c7837224f2037c1010182024c271801505c6031c03781e30d360c3619680ad061a1222171c101002a006c03d827b28c60a04049801f019e109c8a940ff80ba0d3406081010206037404984e9003616f42b1857b11ba436c14083990cee24f407f81e904c60b8c30b40ff87820dd4534894b147a296c1ca80df0966186407f8807118e434432987b50aa10dd6394839f0fa61d9c5208375129d0f065078a05127e037c1d291230e090e6600d88dd01ba024c27580e10dd60e6459b893c873307a43dd434d8182040406e8a53069a24f21bac8f101be1fa407f434d94ae024c274801b0fa61f445048a4314a20ca42de81e90c2e0cb446e912d22c50d161a28a4d06ea260a1a2c34512f217544bb43458bb2176c51b42db949a253c1a68982848b3ecc2618fa88203037403c40c181ba01e4081825f01ba0b94060809309d600840808b05065a24f43e881c903d20b6a080c7d31279038634d82450d2103761cc810101ba038434d809301fa0d1422a832704c50eae67a9140873303740708122869b0e949ea434581fa0ebc34d433b867613142618e2486773874264902285f7477434d40e1820203743ad84eb09c61dd411e80e105f61d142de8c2f07d61eaa17dc10101ba097e09d810281c3038423280dd041b0dac49e40e18eb61dd411e80dd041a03844f1423d892a124c1f240e18202037408180e1049204ea070c3990e5a0d1c17b837d06e60d1406e810309d6008449e80e112a61212080c0dd0eb604043ba831707b20dcc1be834705ee08344f18399047a283424283d71a7d08f608080dd08ca0c5c1a3837d0eea24f43e3836b08de184c6ab40e186fa1dd41b587c720d217842e98973140a03843b390a711ce23c450190d10fd215442bd84c501fe24fa106c0dd14c1081e372829083570c44148417b80ea024c0f4845506425364205871b106225ac11189fd129a05ec975898082472ca449e410180ea298c06ec75b012607c40d58455065a1c6c49e8075041a0c5c4a68a67040e279c1d3819f07b2440424289fd0eda069c0f481d103ba0f5c525898112d6037409183c10202218c2fc8764840f024c0f88317026213ac010823d0f02081a11ec34b012604c403a89b515fe10e4886899c841b06ac03a8093065a115438d8131047a26d44a68a6714aa1c1447490f504be279c106942284bf024c098832d09d600840cf8294847b024c0d58131046313ac01093b70521) (q (ReplayFast.packedGroup 6 0x1c6058877500e230bc3ad823d0036005400f80fe80e30384038875b0eea08f400d809309c6005408080730d1e040c17b80ab015e02640d381d7038a2fc2081c103002a01c43ad8775047a008400d81010d0e08cc049807309c6053476880ab015e3ff404c815315261c1c09d414d812613ac01081aa82772c0c4f583dd13a5040e00d81010d1e024c03980e100e2040c193820c8207024c2718015015602bc0b48098820301c405887750036024c00a813b02021cec5ad87a7068e2db417b84e101550406038875b0eea08f4058956b02020384275849500421244081413b80e21d6c3ba823d016255ac08080e109d6125401084910df6040e103869282031254247963281c308c4038c0b10eb61dd411e801b012613ac27484e3004201c40f8868d0cfe4edc19282490df20404081813b091a03842e4413b8eb61dd411e8093064a040456b4103802a1d6c3ba823d01260c9418e8419289904060498015085e0234a26407181621dd400d80710e761bec3d3842f0afa160c5eb40718162006c0498101020601c4039813b085e007c00a875b0eea08f4067413b8eb61dd411e809309d61254010801509221ea424687450e861a4ca2686e5011a0a5c5eb82231e9d040e05881010eea024c05780ab011a040c0e881cd217a520c2128ac2820724f43ad8775047a2c6c1b54101927a1d6c3ba823d0036024c00a801f05ee0c841a3836b049203fe2c280d481c3088c82840b189c602c417b86f7068e0c5c96040b1803602c4346868f020203842c280fe8203006c058868d09d6138c34386cf0532024c03984c10a420924a0a837306fe4e7c68682d3050902c600d810109c2006c2bf8249273e12446cb875b0eea08f44fb80b1068e1254249874521ba024c67c8bed0afa4abc12c81b71a1a26244c38935133602341cb8d470945040600d84e901c216242b9858501fe1bc48938bb90bd903fe049893d06d6115438d40e1803e1d6c3ba823d002a0352063c4e1003502c69cf8d66803703fc037801b0b0e007c063801512a201ba00dc01f00de1cec3ac8101104a1dec24881030036031c70f80b10126005407081cf027601b40f181d1068a159c068413b820612440e78e1f018e02c403780930d1619f4339813b03a20d142b381b305ca17640e4413b827607bc2ba83448277069c04981cb073604ec4a28a3713e629144c98a4d00be0e843ab80df156a0cf4225823b20dd04ee24885fd038e079c3ea894f1482297c02f83e881c301bc081809309d22adc2f7856703a201b433e80e0803701bc00a801b027601ec3458685029a0604037414d80de005400d813b00f61a2c275867b0dce024c05880a50e761d6408088250ef60084249826f127a01b4aaf85128277046c0584101816201bc0818491068e0eac08d82f703e20dfc1be84eb002a006c03d867b0dce53ba07fc0c700de031439d80b10eb2040c24a849309221dd45ad90dd047a0df41a383ab275a0bdc08d85d30c2650b407f842522c903fe0f8893d034e12440f781c101fe256c49f89d513d635e450240ff88d628ec4a493d713c5031e03780c50e7602c40818093002a006c24881dd03ae077c49e80c70d0a19f403d806d07562d6a063c93d0162024c0ef81c503ae077403780c50e76040c274801500361244063807b07562d6c2f781cf068a159c070c1c902022c12063c93d00de1cec08184e90d1601b45ad837d275a17b42b3813a818b03f427480b1012607740e881e903c601bc3ac81030036124403a80791496260422a8d6f06860dbc2b38277147e17b42eb81ce816301bc0498075016201e407e8271065a298a058c0e100de024c2758021018e02c41d9862881630384063806f0e7613ac27180b1018a1dd40c386cf047217143d340c5816201bc062893d002a006c0a6868b00f601bc49e80b1029a1a2c33980fe829b070c03740ff8162008407080c7002a08bc081806f0e7603143ac8093092a124c34a81f10e461dec07f8b0502ea0c8c0ed856d0b86185c2e983551456263c187820905fe0c641c540ff80de02c401080e1018e005411784910206024c2748579019a159c2f581b7039e02bc37a850d0489030637b80ae8163038406380c5127a01bc00a801b0d0a19f403d80c101fe01b42bc80b081ff1cec5ad93f30df503063ac842d01824fcc3cd40b1927a01b42e18015003e123405880d4818f24f40378093085e50c407f80c70d8e19f424686fb0b8601b207fc42f127a15e433285c50eea447403640c7812610bca18806f0e7624f40818b05018e2d6c0ba82fd04bd031e31c8346818b01bc0818581018a031c07f86c70d8604ea07fc09300f203f41908270818f031403784eb09c6031c39d873d0da5031e0a680c500de0ed4070810309d6138c2c3857501fe031c2748491084e2d6c24394e5091217ac17c83452696073e0e784c30992386a0e7c1e120410536062806f0b0224f407080fd0e76161c9f98b5b02ea19f403640c580de160407081e5044e031411c81ce818b01bc2c080750eb2040c24a8493018e031439183690e76053211cc06f0eb2040c07e8187047a0da409d42278eb2024c24a8493011a02b417b8321068e03f439d872283cb01bc2c0807501c2040c049871f0e22073c5ad80fd029a09c4062832106d1073e03785870b0224f4070809300f203140ba867d06d2) (ReplayFast.packedGroup 6 0x1086320863f1f2d079e0f3861303221082212c46f0c0e06f2211c7ab251a1c4c68544218de213943bc90c90bda54343de855323ba44fc34a869b0cc658221b0c2bf06c24a742d285a7227d0d860aa8360883f1a7415f83c905c9105e0b492e2881b4b9cac490b088170d2c20343fda1e6516a1fdc0b900450bfe08c82ff23d23d721b5c36b024d0fae05c82f706120114161835f07d658dc31d93ce87f30ab41528ed0842b059c10a43f586be0594a0243f189e2075a1f7c11b0c2a043c0b6847703dd0f76065811507ba02b21f6c543022a034a1f5c3cd1ff655d21abc4891589043e13d803709c2046c822940100a611f41ab810e87d30434ad040f386be01040fd86a9056e48342f4949529160f14a12820d24522bc407180eb01e50f9632083df85764a721ecc03704f60f621eec5432c1d0f6e13d803702360f6627082712c250f2e32081fb05764334ab2945a86531a84194434d857e5202131c4f70a7e595c1a6425f8c7e13cc26d84a900263fdc2a0869d04be098ca5a43c189ee34621dac4db0b290ece17592a8875f042c40743ab875e121a1d2c2810dee0ad417592b92d920cc400c8013089e341a1d1c6f505ee0d1c14080392c522a921d0c5051c610c1618282d90fbe1ecc9b7439f8ab216321cdd30309ee379c1a64399a73e03321cac14b1bf50e2e3c99282870f13e41bad6cf26810dc6011805305e90dbe2468a8086db076c354814c86d70ee4b6443698c0a031a1aac1692ca90d4e0fd813a869f13e401d94d3069b34641a2d63922d65a520d6c2c10d4606b46064343853e0a6ca20423d80764b940b1823c8683587c9b6433f82c649ea19ec1c90f550cce2808eda865b5274921432b8546050c5bd43298b42070a193c163013e0874086803b2936138436d4325a406479a191c48905fe2b02190c4f503ad06060b78180863b4d341c7418184ea0602066c69d0de2503c06642fd8a0238e207cc4f705fa03e218dc7590d160c5e33d912923b9072e27c86a903950c3e05790a8861b1384185c17125fd0bfe1248fd308da3b42105c37704150bf63cf853c81f303e496742fb822a02e40ad919285cb482c14a82f305e20b9217cc0ad044d0b9608f8e0e85c71564ade42458d52072412242db83b6072428d428b891a314a144c79323a10a1629085ba84ef50448d6417f82fe2f9a138c01126e9098e0e6824484c313ec351908a84bf196c34f424988d259fa122d40f2106070a11fc149178108f6057936484771a7497e936f0dd21ef43e0865b227e1c8c3b482fa847314bc043423187960a52117c4dd022a49e48c942278072136c936854323f204547dc8f6509ce49e402880530d0219c406a940f2252313a112c1152b41088e1298f64802b00542cd40ed802a03b2106c015159d082e00a85d081d700540754209802a2ef2103c015047d038e00a80e283cf005497d41e5802a177a0f0c01528f9076e00a91d283af005497941d5802a461a0e6c01527a5072e00a93a6839300549a441c7802a4c2a0e2c01520fd070e00a84ee8047005401140cb89be191c13d81c32aba523406594328387137c83541b984f602b47b241b79efe3df20dac035022a0d7c8bd41b385a251aa0d8c0192411033600a86f10d3a13dc84780cd0c661c4c32d8f910c4106ae00a952c831738fc8f24189859208741398ad9082647b2002c2530009061e0ac925c8303533c24d91de82f7045411041758b3e44fa0a6c783052904ee3518c0c825f5b4468841239e9e5b22081c2c902de45d2080c75d2d3103fe00e809c81fb3adc2fe8ebc81c30b349c940c789fe031a06dc14b2439033600a869d09ee340495940c78a0a3ac2062c0a914e103060a8950e81630cfc1a0800c81270af485240798056128203ac015017200ec097934d03460a2c07640738f9e1f4c57c407187be3f242648e0280df10ac630406d87520894ab44025a5aa467a010c2a91845006e3af858a802b009400d801501f9007e28185051dd9005603a80150036007c533857d0036031200fc01b003e292c00a876100de0084346857f133a253433f8a55036223a447890f50fd201b4066896b0aca06d418d8a3e80db006c4ce8a550e520e8c4f3820b06a500863b08073003f00542bc857700dd0056232801b0126007c22a806d002a062401081e900e2098c2448075136a0e9c5c783d714ce44344f340738036048a010c015003601b40914015803e024c275802103aa115404991650e360052036c01f0036024c27480db065a01d4036867d0d12062a036c075003613ac271806f14ce1a3433f86d30df21b84036407182f61222036c99d1466273c4da83710e562f0a00fc01b00f1005600a801f2345006e00d807100e602c4036893c816302c4213809303ba062424440b1816201cc038801b002a007c49e82e30afa162406840b180361a24058807300e2024c2718015127a0c340dc40b18162138c00a8099058202c4271801501320af443a848c816301cc038801b012624f405881e30b1206e2058c93d00e601c400d8015003e02c4171857d01a102c600d80c700e601c405881ef01260cb405540b1927a024c0e8806d80da1a240dc4073803e01cc00d8585002a15dc068407380e224f400d85c30126077c2c1807309d215ac30b85f305122cdc216848d09c20302039c01b0b0a005400f857701a9))) (q (ReplayFast.packedGroup 6 0x97c0bf80a50a0a4d5c6ec425f8a02097c172817f262a0d5c264850526ae0c141d78eda86af14149ab8ef4860b3b6c91f804712150b960bf85050a024d5c71c42d58a0a36e212fd64f02fd097648580571ff241243b5955282ff029403b817f0766403c3fd87f304ba386477e940d09821324952900484bb403c3fc888f0ff61fcc052807704be0974264940d2c2a3c1212ec077273e14042828ef104ba3bfa0bfc0a500ee0ecc0bf94130002132412fc5051ba505fe03b8501273e05fc7df8fcd04bb1bc412f417fa73e1bcc2828ef104be3bfa052d3cd0149058602a9144829f00d41fd40a5814a01dc0a78fa11df605fc27d869d06e601dc0b0417f80ee3bec0bf81ab02c105fe03b9317200639fc77d8f6d1b32365c80f814727f21ff4413817f09c20e947e480ad204e107c212817d1e8505fe03b8efb262e400c73f8f6d203e051c9fc87fd02c2209c3ff88551b2e046415383a51f9202b417f8489204e528453980e907724de40bb41618a1e40820a7c0a500ee031c17284fb269600cc2828ec31daa053c77f85ff05824b94484813704ba3bf4b1e81610b863b8c750819d053605fa12ec4fb058224243c39641116a20a49558bd11dc6200c750414fa73e13ec378869d0356503c0e1859f04ba0b5408a814e85cb02949cf80770d3a141469584e1074a02b418282bf05ca0f1490896c51ec90c169cf83a51daa031c37883051dc50c5e2878fcc860b11a41ab423b87720ffa0f3c271005a3c8c10b85211055029695693cd0149064e7e98fd511ae3f5a052c39b00ee029498b869d0de20c147e48fa11df639fc80f8d971b32400c14e94270ffe1ff441f909709c2046c22390270a1e40840f386131e8605040b2819304760b6418b85210b72469c2da4317806a13842ca80d1062e09c2223c11b09c201dc73f8fa11f920a74a1387fd212e36646cb86f10232052c81388d70f2240843098193047616e42908e4728490c1603b830508871414761430580ee4c5c05283b3060a108c378939f0a0a34ac782860305c6079c3098ea1028205945e3444181a247dc1298270860b0c14211c5051df90c161d983b70756509c3ff8857107e1bc42828ed51dc63c143018304876f141477843b38a0a38d2052c0a507650eae153829d1da10b8e28085051dfd0416020835f02ca0414a01419383260b8a118c2bf04610d860c691dc835b0afc9fe8360812f13ec16081ad02a6025a0d6c4fb0359079e27081e6867b1d2c34d4077867a13fc03b835086b30d641db40778756142c03b82cb043e13fc2118ef3120a3752211c2f7068e0e96379828109c258a41d243ab8846110403b82f7068e1bcc17582b502025b241d283cf015257cc1d583348883431403b82b52d921bcc879909a8853143c744442380ee108637982b52d923d3c84d43e58222110a1efc1431c890f0e6fd886b29410dce0e1859f078501de03b833d86e64bf41e1414f8d3a13ec0e186f1281e0724270913f029e2dc42ee833d251a1da42c843c38de21a74a0784fb27ea0b0412e437389fe142c74e407780ee13fc1a8c50b1c6d09760e4913f2539053e378869d039244fc21186ca81bf060c0a7407781be01dc96580cc81bf13fc12380df04ba10a427f8351092e0dcc06643afad6a1fc21a8c25d08524e14abf80cc81bf13fc12e842901be37e427b83e481bf0ebc12e8429098a013427b84ff0d3a1abc36b86f118aa0464150942711ee1f94a0a87f70ff6095c39a88830fe64ad41a884b501be4c6a1d7c25d085213fc27b938508420f7c7cb425d89fe54942208447075e1bc427f86af0dae11240fd82bb28b61904ad6946b077204643c3814b04ba11a41e1444989fe56c212ec4c502960a8499b914b11ee57a412e444789fe0a5a12ec4c5009a00bc042941511ee1fdc3fd852304ba220c3f984b506a2141c06f88a888870b441fa801d2b591106a9284ff052e13fc95783af8a1637521aec54506ba03521b9cd8f255e33e203bc07709fe091e2858ed68453143c7eb407780ee00d421484ff022a08a400b801900a2091c1b98299054204640b283f52aee4fb46b494252a410dce28584e1022a4c5c27f8ef31d8a509c320827b195e4c3c3ff8f0f02320d2c42a846b0f220a1e0a58406848f020427f81b92b6108a603b84ff2b8256c203bc429053a4c5c37884ff00ee0a1c00b801900a2091c11482978a163bca123d00f0ffe215414e869d09fe0a4414b82bf0772046422189708453138408a803509fe0bcc123837b06e60a0c3b593110d36188c1148521154e0342143c42909c2045401a86f12b7e23741298287020213fc214900f00ee1ff484b83af0de200d408a84e111ba56fc12982870ffe20b414e850b0881111605c81512599110e0a594a0888356fc129803503aa04540168f09088202dc01181f7041e0d2c067813702ca37fc08c4441a3ba3c3ca79839502310ebeadf826f09c2237401a81d50de21a7422081930ab2503c1c280b7075d0a1e80787fd212e1ffc416829d005a13fc12380b7004607dc143905f041e188c1a586cd019e03543c3813723e101de2708115006a0204378869d09fe02b403e80771c1e0a0c02882472a2e0a4414b82bf0db605dc1e7922920a65a62123c2470a1634ba220c4e10de21a74a0782472a2e08ea123c247284910e60ca90c8885313fc213c50b1e0d) (q (ReplayFast.packedGroup 6 0x4442a191952d6212aa245c2ab0916309a0fac11102ca07d210cc219284d13ae54e8c57152913a66e994a51d85138e129954689b30e0473844c7823618540ab92212b3e44c4b2c8270897f0b5c72c8aa880df5a7429f806e89770a7c1528e62870309ec612437fabb64d720eac38106fe016c0ea44b783f64bc225ac503201112ce8b08f2a894b16542528592896347dc9ae44af95d256ec07984e725e1129628c8450877f10fc1df44a384ce107a250c3050a021132196d34d0659126e0b29194892b052c0a0944107d23d22249c89725e1036e0a5949101b510c60c1959687e710c41f94491804e51a2247c8ad26610cc6374833121cd122e005905e890f2aac7874011803a0042242c29f054a397a23fc02115c911e626c969a88e311c42888ec888e348dc77a85112031101627a809f0809116e01b827b083d113681b85051e35101620292852a3d0a0e141965a889300bc1528df328dd111e08683f4835706ac29b9522882b050479e43e7882a111c03b83e72069111e286841500ee143c7864421a556097a20ac077081f140428183f78a0a3c621cacd1d21320e521f3c5111e110f8e786850f20690f861f08b7718560f8c61843e187c20fdc1f38c6c87c32e9c1f08b9483c7078c20787dd0faa336a207c1e319421f4464e440182ce1854abc811106b60e9215dc4d506ae0ffa116c555096d07767368fe111ae3f92052c391272901de05281dd00ee1904210844728b60aec866819f2ce208b2066c5a901990d4e15d835286db075c1b643a385461002008c01108b50c063ad8300812f51e404b418989be0e8a0a6c4ed02990286050818884631ab411843fd881e4efa1efc53f2c7d0ec697a8d0a85c7501c5b442d189aa3372119c2a10c6106ce0b7854c825b135409641ab89a2129203bc0a5252e01da097c2e32042143c77d410b84f600dca009229021602b48354077836606ac378812f014a51ec0ee80ab00ee11343208b1305a20ebc0208232836701dc22680a528f607741d880ab0de206ca1d8c12f05a3029415d82d0834b03b40d242d1814a1904378946b253a13dc1d88d110cf608b40fd8ab8825f1bc405282d115f6190403b844d08e2112497e86f1014a01dc226947b03ba02ac09781b396260ff41ef412f8de202940d9812f0cf61052097c6f10d3a04ba20ac6f1014a190416881b3045a1054a2d4233a8b62bb41194457a1e6115c3764471a73e365a233c0c71ed9117e1d6810d2801117673a814b2009116e28e845088ab185c0db8acc88a303ac2b0444d88424d5c378869d0cc204ba210c6f1014a0aeca35441f80aa135c87041b7836e107c2108eb51ee1112e02a835709ae19a4a9c44498d3a503c36687a115b9111e207945a836f06dc90d8f76884318042fc8f6e883f18247bf85fd1ef10ffe7fc9359071d0fce1f981188187030c00895b687bf2b1457987d315ed0ebe57a8af30fb22b121d4cd211d49078633481e0832739a40c98fc080e72b2c039958f158d0e960f696bf03e90e8625f856b09750e665e48bb5179a2f721b9c54501a50d9e02080b924a2490a1abc75f2b0108ce0fd82bb04650d3610f81188663118422e86ea86031d14874421fa6fa0f7c74341e3999e332c3e98c9883c354fc7fc84b883bb4f1405241b79d8206da066c6051bdd029606692ab03ba0334052823c83bb108406682cd02fd06b601d84fb22fe562404a417f807605648bf40cd819a05fc03b8fa11d8a4d5cb3740cd82fe01dc0f08d97019a05fc052807703c2385c73f901f03ba3f2477d80ab06020afc0d6821f03c6400a0d6c0771b32365c0a381411eda06b47a141e380ee0a748da82bf04b21fec3f9802928161ff484b87f714e2078c0b28f6c83c7056c7a181e306ce126482f430180ee07840bf80a51c2e39fc80f8efb03ba3f2412c811902960a748da87fb0fe6012410880f50ffe215441f869d204e5284235879106620ee418084070a420b641a595fc86630a748da87fd212e1ffc41f85b90b6a1f6ca6641e3ab5e56a20eec07702fe078473f901f014a1a7477d81dd0596087c80196c905d60d341dc8f4327ca050428787f72042418ca5181271eda05e423f81650222184c0f741dd80ee385c77d80491cfe407c3788119054e052c68e87ff0ff620b43f982b52d920bac945921f08420f4c801820100020d5c129805f2be60cc405481dd03c62c021abc1f7005236646cb820f04220d2c07a8f6128a507860bf80a503c23434378869d0cc244a4a07964f1cd2242c26a80191ff249cc1ab876b0aaa04643488231227d0d5e378869d0cc244a4688940f22fa242c26a8ff924e61dac2aa95530d2244fc3be83a90efe1dd43c094430d9257220f0c1e102fe0294b2780ab06e60a741ab43738de20afc55441e183c205fc08c86f10d3a1984894940f22fa4c54052964f06ae0dcc129825919f23884709814b25d2188c7de84c104fa591c34c43739a3a1ffc41f82a7254d0d5e76b850f26ae3f5a182cf0f0a1e40da172c1652a99098e3c880e908da05e4848840284bf1854131417f873205fa0f0c69d0de21984688912903c105fe052817f04be01dc6fb850126ae37f212fc17f0daa05fc1d0825f02fe01dc17295251f290b9603b82e500ee3eac2649179018e431479786030a2a224c91d42e58a023e9212fc17f0a024d5c2828ec882ff) (ReplayFast.packedGroup 6 0x1600f806906e6007c07d8f871cd2055c15590b3000a41749d2415781f63f2407d8246800b3f547eb8395000a046207dc1cd01f6055c141428b8a0a0bf2141c1cd011603ea0e6c01f00d2046c07d8373054a0734141828b00aa5ae42a184ef22da19c41d0428b89fe110a141c069005a344c280822b21663c4428893cd207d08ae27f821980d2108a0e6c0250f1a1e3c0e640fb890a0dcc00f84dd00d208ac07d8c3d050613743c68219196903ee1b98485003e01a411580fb05073a1c7d6824fa01e1ffc416800589ba046c01c854302ca0fb48b680d10696188c0028270845704643c7802481f70dcc242801f0f1a046c24b81a700ba1334445881100d2009402e80fb163e2d0410cc42f08560fb2012c2d70515007e1938025003e086427f821f9fc63f3a10cc01f04320094282803702360e0427f8ed48433007c10c8025043b14147694219804a007c10c821b89fe399c9e6959a8433009400f850503df48dc75f41e9a84a197200fc01f004a06d40f1d0b30a0a33820dac4ff2385007e012801f0a0a06460c890b3021d064627f8ef0821f140477a401f803e00940878157a79a42cc74a410f803e0094045c4ff0765007e01285010236007c02a90b3279a411423883f6803f0dcc0128501054a509c3fd90ad0ffe45dc27f8157003e022c77e8eff1a5234ac6718ec307de0654087408b8a0a009200fc025003e10cc08d802509fe007c1b9846b0f1e022c01b90450702005cb09848d08ba0302045c3730f1e11ac00f8ff105ae078c62993030919007e012811b003e0a8c1fc8e59006e13fc26c401f804a06d400f8615023613fc0458e7100aa42cc822824f05ae312a045c11b06e611ac3c7819100aa022c82281e283230dcc3c7846b09c2046c10f819107b2078e16b84bf18a630dca3183fd22a60f8200fc37309fe14140f18ee3279a007a0f1c02f0f1e51b20dac02506e612340da81e31ce613fc3c78e8118a6116c16b41e3805e5a4c0e6c5051dcd06d6270811b0c061e340ab8ccd18a632d416b84c3006e5a5c1c08e7103d211ac64f4157805e344a012c0250066027ca4d802509c20872012c02502ae05940868fc11cd23f640da836100de3e1a0dac10d02ca0d8c6bb88b905320aac7c381fb088e06d407980bb0925067e200963a82af0dcc0128fd902321e3c73483f92d0a3f02012c3270049044e129953a80df509c3fd90ad0ffe20b401a923126ba13042908440804b01bc785806f1c6e0a94012811302da185408d95b51de63b1409fc6270431044e0378e37004a0a941b981131de63c1c751802f0f1a05048c24113a18a553c1f48ef31e0e3c2429081ef1d89022e26b811b0c2a341492f808a804b0dcc08c82a308d601bc08986150232059c981969d2af214fc11591ab1d4604fc5bb8bad05ae0e9c012411386e604643c7848d18a60b5c08981570699044e3c7811b02265a5a0abd0c51e123bcc46b8f0680df01bc0cf90b30505022e30a84d70236055c04583a51d2201f2045c59d02ae527426b84c7031e074461b808b09460b5a0cfc06f0236086caa3819f02ca0d8c47f81e3039a0d5e8598428839b0a9428881cc83c7059447f811b2a8e00d426b86152c265a7429f96171c5e341400e879d23561a1433d8620839b07340439427082a402a0e6c25309ae42cc02a87ff107e0f8c18383030972339c334846505b20d5c2aa855b0e46219c37590f30f7e1dd46278434833f086c01a83732166046c08c878f033e0e041a2406f80de34ca0c8c613023606440ab84c703d903060898af480df030430985d30236069c02e81cd03c616a4ada806f090a2c7c625860b01f5078e0f1835186a239fa0f1c373084e1e340f183498a16400a0f1c2a52d090736862803506e6184c08c846b05461e3c0cf92cb1a325a74abc91af0e8e1ea43ba8ab72396065488f81e3186e31142b8845e833f0dcc08c846b091a0d3408981cc818303040cf821f806a046ca94419f8a16407a060c283018216a408d8373034e01743c6819f069204dc1a6821f06c629b457a80fb0f4e201c3ba877b10b62bdc3b98aba86931e342d481cd94fa2bd40b2848c833f1e342d4954f0a8a2bd4085c48d079a1e9a060c10b0b5213f41b083730b5203040b2811b06c600d40d3805d0692067c1cb81cd0f4d0e5e242878d07ae314c5a080fb100e202442d90f5077a034c0678c7d0a4200441cb8cc72a122b9c9eb43bd87ae10742088c9f192610fc1de814108510d2658680fb100e216c1a443618236411400b844686930f5c2d48283090a1e345bb8bd9290610643d38bad174e1db41df42838a1e40ca0f7c62715cd067e68b8e8a8183059447f811b06c600d41e6954f01722d7c3d3908127da1f1c0608cd90eb215e42be940106c207ba060c1d1033e0302085c3730216046423587910b52123410f811386922f62085c11b2a9e02e40a88a750a8a1384141904504f6044c029962902160cb4aac95730af218dc5a54283806a2d7c22294e3050511f6866839129b511de23e8477071d0dce1b984a109fe42cc569452782f249da28dc51b0282109e213901e8a3b14442848efa852f0a5c801451b9e86142c7514373894242cc243436386c60dca04bc09f012d146676f850f1fc9145e03e8e0f25e1141eb158fd889e7141476c421d813e058c08686db043913be26781650086))))) (q (q (q (ReplayFast.packedGroup 6 0xbbe3c9836e83c7140c0f142e184020a4216dd57324a9097e78b83951e3d065626891a90aae184c2a3805904be0654b6683fe85a748f4761426f80324cea0f1c50503c5097e30991a90aae44cc00791712d79047608e962484bb050494c41e383ce078c9b184ff04ba093cb27825e84bb097471d802704de04dc0a0918f1d5109be14b8f2081b70ab406d425d89fe09bc013825d05a604dc0a0918f1d410b4e27f8f05052f180c3c69298850f4f14761426f89fe0d1c0648e3483c7078c282826e850b094c9b4426f89fe093c12f84ff04ba093a0f1c50526c6078c1378e3b1d76009c0a0828484df4d8c0f184ff04ba38d41b48027028209ba142c60525321e34790426fa5321e34782425d868e032626785470dea1984064912904b9078e27f81e31c763aa475d8f030c0a4e340a380430ffa425c268826f1d9a0aac1428eed0f2616ec9159600850b38ec155815b05620312137cd3d07d64c9c1428eec83c713fcb278e351d42009c9e28ec30556078c27f95511dc5097e9e88f1c849f3c0c123c0771e01090675c80771d7504ae15996c906ea04ac0ed422989aa151a113c6f50cc2242c12e801705de115c89486ed09da518210fc50509fe593c778421b98765a0a10ad34f2335081626a85470f3107ce2828dd083cf140c27f83b72c9e077e2828ef883bb07eca1684ae832700c4931419186be10f4861934d29163d641c7413f891212348dc411b8f264fc49ae40ff889e114ca8c40c18b464762052c2d325ce00dc86681fb014a0e440618370804b13fc7404005803e4c5c00286f9003e001426e811b044e47e4340867d04e20c7c0ef9192803f007c0128085843a3f0200fc327004a007c042807702ae42cc2818518810b009476b82471f9242cc114406f855604fa00fc01f004a086c08d801f004a081400f8085004a13fc0378f8521660bf2037c4ff0236059410f82ab00dd007e0128e69010a007c1b08f86803f046c0128fd90556007a042c08500ee03fc55180ff004a0214060929704bd030608d8fd300ee030402a90b30322411417e41919da20eac28181dc81ff00940428ed7252e3e1c12f80251cd23b441d581932166079a042c08503e6009407f821507b60094282819081ff046c04281f3004a03fc10ac5051c6503fe07f8205806e0e040ab408583e6130c0028025040a0214733420583e6009408d84c3040a00dc1c09412840b130c76880051f02509c3ff91771fa61be49e68fcf2d023e120f9c025000a3b5c37c93cd03cf142c7e441e3829652220ecc5031dbd064675f92311db903fe7688f810a0a3b7475f8ae51db1009607f827b042a0092086c5011e3103fe01280ff073607ca07fc0ff004a1aa430a83df1dca55e400e8b9681ff0094912807705ae1aa401a93032c2603fcb4e4025864e009204bc4ff20090096012809703c6064204fc5052b05025e04b802503b2079c03b8005006a07c427095e1083e09bc33b84bd0ebe156c8ee8477021a059401a82052262158c068801d013d081612094f283cf076401280050df213fc9e683b283b307640f381f38df200120f3c09706c2009404b850509fe059408693cd1e023b0c7d3806e83c714140124097812e076601a8025000a13840e0841f0cee529a0e0c0770183141427f80c0836b42bc83d4097800a001c042d3cd0df1009619380251cee3bcc042807720224a5c7cb953b04a6025c14b4085804a3bcc00286f9279a0d22012c0251c6e142c1ab8e7e804b021494b8024812f00d420f4025804a0a74762850b1f4242ccb37402589c2021403b80251e1a025c02a88f4812f01dc28e8f0c804b509c3ff883f010a01dc01290b32a8e0b841f14085800a1be49e68427036a001404b86f9279a070408d84e104f600bc152878d010a41843ff862310aa4c3c1a581d906c204620ecc46b050d06d600286f9279a109c00280970df24f340da81c19a663c2a0dac78d2d0a121414e8fb0812f3a3c04b80771e1e40f494b8fb52a76138c2434097800a1be427e811b000a0c14309809703e22bec2708d05039203cc1d8848d2bd60b6a04bd0131d1e046c818903b1f6a12ec31384492cfa007e0b2806e800b001400f90b307cd007e002801f00ee3f4400f82471f91007e0029317000a0f9c1e0801f09fe001403b80970183140c78140978a0a007e00f92970009007e00f80970009027e35182bf25e1007e1a8800506e6046c270809f1de63b14783900f0ffe20fc4168855053a0f9c862851b003e00d414e846b0f220c1c2038253286e08140f3409f800a009628880770a16409200fc11902ca0afc5bb4005803e00140128fe31fb100960028507003f007c012800503c5009600f80050369007e00f8069000a369400f8373205a009404f8339288212343c8846b03b2327a012c005205a007c7458025092a0f74002902d06e65104246879108d60302012c0051d1640b400f83731f620a740128e8b053a093a012d4410f220092002c005265a007a002c373003e001404f922506721234afb840509ba491c8278685038245541d741c189ba413c04f92470d0a046c682859303b233640e081f283b357dc0ec809f214a0ce493584dd248e15042998e0f2ce21b141be844f0a2507363c6802d01f70aac8cb4005839a001407d90b305050bf62808f8a8507141419941cd800a03ec0abc4ff2825) (ReplayFast.packedGroup 6 0xfe01f8503000e077a01fc03f01fa134427a84a90c6a151c253939f03923fea0bac149231503f604f80fd09fe3a1407e800709fe4d8c25a40fd813e13fc1d9800709fe0edc27f803f03aa4d7c2828d2a813f011c0038025054a0c1400384ff076e001c032850326ae077a032c505021d011e27f80470a06141412740478a0a011c03b8240808f011c821804727a2001ca474047a73e599402390d509a218fca9185a10a8e5ab2023c5031df2001e28280071bb2001c27f8dd30a064d5c6ee40078a0a070404f82f709fe01940578007025e132426a8ad10df2242c3309273008e07b407e81750c123c6a0f6c02b0992145468d8acd1122188c2b687f325861a5a003c1ed013e0b1c17b81c100ca02bc281860f045a13fc8548e3511c6001c3c383de845b183c2cb91ad294a4e7c9ab84d51d9a08f445e41ed813e0bdc0e08065015e1324116828705ee13240f6422d813e0b1c17b81c100ca02bc27f8efd09d20c6471a95d7000d07b69ab95d280cb01940f6816b09f2140c04f81c1058e0b4420784ff066608b20f6c503099200ac04f81c1058e01941688329081d059e30a8167219614fc088963b008203440f690b7003a114c0d243298c2a0ca4199c90b002e003cb0942d18c2a13fc01584c905a2072c9ab832989fe38d41529415232e001c290964485a318542cb91ad1e0634ec168422da3ce13a2058c4f903b501961948ddb065213fc09785030652103c01584c909aa1984485906d24e6151c116804706661454ab88d1b111a224429185250c461fcc032825325d21a5c0f8856d0ed232a443380b11a8a188484643338bee180c78d432989fe140c19983350a06027c27f82c706524d5c27484ff218a3a8478284ff00561324b0a878d0c06223c44885b323c21fcc290960d2bf63b8a199c2c7013e13fc2818333066b118c78a433389fe0ca418c93571c690c6601584c906310ca627f8f031a7634f43cc4319a27a0a943fc946d282a223c2d58514858f070467081c10a0613fc12793571e3909069ab8ce0847b14fc2ce815d017201049a6925126d642dcad3838e80b30afc02c40cd9bde033439041c180ee070410440598d46006402c829525de54820e0c1c1013e0bdc11e41c18482070427f80771d090906281809f05ee0904057807703823f742828e3a84834e7c10283e6838309040e042898a0a3c0a120c09f05ee01dc1448503058e140c26480770d5e46d43fc888f0a0a0c64b058240863314142818077081e01dc69e939f05a10a2604f82f700ee140c14482c785320a8414e85051d9a59a435184b6851301dc2828f1509921414357828922f20902144c2c7099201dc28285010fca188c14483e51d990b1e03b91b50a0a1ff484b8eed029639547904289a36a1fec3f984c9282a1484a99940d01ea373c78c428789aa11520d1d0b500b2003c00b85470a3e056c1e393ed07fd039601d80b902b24d04272938f269a33540d180e526b603b2141c2d908ca0cd2130c5051bb104ee95c83190275082628186b683c700840ecc62706fd01d601d8159298a02442728074813f027c141809f0357076427f850526ae3b520c0d0cd06320d4a04fc1ab0566027c9c981aa82eb17fc07e40f989ee165c26a80f92ca222f204fc09f0a0a05d427f86d72c9e093a0bac50502ea027c0d5802524b613fcb278369050e00ac26481e282eb027c28284ff2c9e3bf204fc09f035600941a38505081e140c0c08f1d1a7a1bdc0ba41818992496c75d860504c23b340c0888f041106068f088790512060477642618992496c75d86050056078a104d6151e4105d627d832904c205d4104421d882e4a820d5c025099200040d541e38c4e346a0d5c4ff0356593c1d941ab804a13240008aa2812f0b1c13a919b0c8247ba012c097004a078c7038e01035600fc10e41ab804a025c27f8e031c02078c7039545004a025c27f8e031c0233a40f18e07068e37c419981ab1c110cce01280971b7a38040f18ae31c0d087627f93471c05025e012809704390c5e577944f0a72567217ec76b0769025e04b933d004a078c04b84ff268a3f2a04bc097004a13fc17e8ed51c66551475f8317270a3b7218bc4ff1daa0aac9bf862310450bf617e8097004a13fc8a7831685fb025c01284ff0a0a588c76a416d82da552a04bc02503c613ca012c02503e6078c0128097247213fc70c4097804a078c8a7809685a747f48ac40978a0a375a012c1e3004a0b4c1999363012e13e417e4333ac9e0b4a17ec17106e90b4e01281e305a64d8c9c0809685a700949a282d2843f00ec0519256804b009417e821e864f13fc1db42fd804a078c1a3923909fe03242114025804a0b4e28181de81f3183c8d680f8852f183ca5b402583c60bf40128505052e13fc9458f00852f141404584ff052e0b4a012c02509fe0c9c9459028864f13fc91e8fa305560c16902937e85fb078c20785052c46560a14bc2ab2a2a4dfa0f3c4f10a92595a0f1c1e703c614146e641e783c6079c17e89c326c613fc03b8e671f9e009c14b8305018d0a5e733802700ee3f3c1938f3302820a5a193d0c52bb10bf60f18fd103cf079c0f1821c83cf078c9b181e703b201dc17e80270a0a3b747568305828e0a5e14b8fd285fb38cc28793571cd5079e1a381950505076628281d883c7078ca9881e703c60d1c28180c90d6d)) (q (ReplayFast.packedGroup 6 0x113e17f8a8488970a2cb0d8b1288930edc1b9961b089900961ee8b57023211a447c802507c1111e08c848d09120adc8dc40f39aae0fdc07940df878e0a7c3b140d981b2037a1dec2b90f5a2dea172c4b308d62392142c16300560b3c24e88810fea4bdc142940a856f1e3c3c983bc84f3003c00b82e51ff10406273810083d3010408281fb056e09e40f44443807602e407f8159243110f62ce815d01724d3453891fb0906501416b443582fa109609e9001115a10921f9c0d726d653c21e6c50b074d0e2628583188417056419280b927fe0bd41c4820a879302bc854826a871b04f40a3840e81b305f41f9401385620f249f0815b09da4dcc14a8013056202e49f09473079a056c1e484ed0b4a0ba4623950f052a0e3406c41798a160f92060c1790772030210dc041055e07ec8ff821b07f50eae00283aa8663189c9ae82a92bb50c5e21a8416850b03d414241dd862e18dca27410182020cc2050c0a103b904ee15a813a844f4d5c113437da67210f210ad35704290cb60ff92da84c7052413141a9820206a20dcc005037105460a8832c826b0df409a44418c464644a278118887f4624359443d8d460ad4a9092db24a5037e06f83b2886b0fac24083aa87e7060c19c414f829e30ec9144007800e0fca1a6c00706990bfe00382fe81bb001c06e4433800e475a217c007207110ae0038cfa8853001c6d24427800e367208cc0070231108e0038e8c883f001c745441d800e3dd220cc0071b59105e0038dc2882b001c729440f800e3912202c0071d1d10060038dae87ff001c6d543fd800e36821fbc0071ab10fbe0038d2e87d7001c71243e9800e3ec21f2c00720450f8e003903287c3001c81d43dd800e3f621edc00709950f660038fda878f001c7ea43c5800e3a1a1dfc0071b350ef60039030876f001c81543b5800e3a221d9c0071ee10ebe0038e228757001c70943a7800e400a1d2c00720150e86003900c8737001c8094397800e3bca1cac00720210e4600390348703001c713437f800e40ba1bac00720790dce0038fd686e3001c7ae436d800e3dda1b4c0071edd0d860038f3c86af001c7514353800e3d221a8c0071e950d260038f308673001c7a34335800e3d12199c0071e990ca60038f42864f001c79a4319800e4092182c00720410b560038e1685a3001c7d042c7800e39fa145c007203d0a260038fc8850f001c6cc426b800e3882130c0071c51097e0038dea849f001c7024247800e3e5a120c0071f5d08f60038f868473001c7da422d800e37e2115c0071cbd08660038fb28413001c73b41ef800e39a20d5c0071a1d06460038f0c8313001c7594175800e3c220abc0071d8904fe0038f06821b001c69640cd800e3bea063c0071ba902c60038e36813f001c785408b800e3c3a023c0071dad007e00380051eb9001e27f80070a06141400f80770d5e093c859810c807f05bc01993910172168c9a6819727de5b52012c791027d007e00384ff003e141478090b319c1007e003803f01021414023801f004a0bdc0568501011611e485992371d91022e012803f008e007c04082f7015a13fc0038505246e51747614025807e011c00f80070a0a0204012808b08f25a7c056408b89fe3b5428193c51e05009601f80470a0a009406681ee804b00fc27f80470a0a48dc761401f804a001c240801e808f022c00390b3008d00fe282803f000e13fc281850111f501960ad8190808f0094032403f800e011c0588005273e055c85980c7007e06ac27f818902ea1414695809f1dc6140c0798f02813f181404f4175800e001485980c709fe00cc27085051d860a7cadc81751dc60c4caa1852111a6416c08a816f088105d630281748313001c85984ff0845055e00390b3011502c6003855d007d022e012832680ab1c3c38c864f270d011e2cb8047016200fe01f808a808f47d400390b32bc1009611684ff008e00942828246804b08b40c4800700aa00140638157004a08aa0abc05502ad06260039371011503260fd82b906d90156023807703120324a2080070a0a13fc780805509a612e469c82088193011c9e28007008e01dc2828189019213fc78082191d9642cc12f4209953e00e40f982088433011c00393cd043106260c48047267607fc00c81f3000e2a7c01c84df05021bd4b1495c283130624116c007279a011a104c55b0411062627f82190192001c02393c50a0a3b8c761814b1ec606243fe836923a9086627f8219000d0826135844a83e70ac41e296c88193001c54f8047267e03240454025854a00920f6d2350009011e281804709fe0a220efc47b2c9103f683a8004819b001c02a82812b7e001a012c6050049011e207803fa166001a012c0070072535c0a3852e800f001c01f81f3007e13fc2828dd3004a2a6c0ef4025807e009402380cc804b00fc012804783da0982012c03f04c2141407e803f2352375c6e4800f028e001c01280fd008e0a9411c41ed807e337c0ca40cd807e03320efc03f041103f607e803f09fe37040ef8007004a0bdc04941df808e001c920802481fb03f401f826081270d5404940fd807e0b5427a81c9273e134482792dd0a8e49ba049c0af0125027e1518174807f00fc04f80fd0515043e0b494bc81fb4d8c01f8505000e043a01fc09f01fa00fc9ab8aa2807f03f49ab803e838305a415e95ed0131) (q (ReplayFast.packedGroup 6 0x86240833b0001007e285812e802b04dc290929a801b007c0888077002a00fc087955b020a0034064811923ea058c00290c500ee00841d5808506c2091c1d2814304b21e4c0428119091a0e6c5408b6708d63ff48f98bae80430444aad8205004204648fa8163000a184c86281510f2605ec19e8187028604c41689087023613042908d428263046403b84c520f208e4246846b15022dec5db8bd9175e1a240988398830f0d2483c832882f70464002823d00e211fa064c00d0222556c0b18613218a1aa4064925d1002483c27291af05e60bc47a785eb0bde0d042ac953f0ace074411a961c801b0034088955b040a0f32006c1112ab601dc0068105840a05e2006c1050222058c1b1955b23ea001497e8613040a0544006808f0a160b445898627053e0964843927d11a6416c85684b0801b00ec127842b045a098416a88670c4e00c414f927d009e233c469905b215a0af40c9935d001a14840fb80d3172e2d820a8c005078e09ac3b190790515041608881632ab6184ca5e810504d213948d784390469043e00f803f000a005497e8077041207bc20f81ab1542105c0558205058e41e41158afb0202067c27e81c902f61c8a080d2fd00ee04440b283632b6a1c8c27e81c8807f007c19f801f05ee0d1c00a820501c9005600f803f070e00940b1803b00ee04040878015030e03cc08c800502220084091879302a2143c1b982410c4e0964ad5846b089905461d7824f19d608b40a881430c4e02cc169907a830f01dc079811902c6048c3c986a905721eb4287833906560dca00ac1112ab6058c01d95790c2a14fc27c834f1c5e0d9497a8afb0029043e03b80f30222556c01d8005021e04cc287837307fa090484384c1039e19a4485906d04f20bcc0e04133800a04ca0a8c22d0c4e093c14f83af01a214845738260821f001408883f5002e04cc14284c5021d04ce28783ae8247143c1db410f921604ba080c07701e6057c08c8111044214d4290803b02c602e496c96132ab600140808021088a0de41bd8377258a1c8c10083fb00b6199c57e8623056e078c120876315ce08e2080c03b0222058caad8005100207ec8f3925d05e20fec272815124aa52743af875903a6016c26a8592807f007c19f8386803f007c012850b26ae0e9a012c50f0741007e03b801f0202043c091803f004a017405791f5030e04cc0d8c03b2b89061e012805d015e47d4285815f01ba1234244935708ce0a2c8de8b1281bb4d5c144403f804a017405791f52bae046406e83dd11f22d5c0a4846903620d4c0be803f294620544028186836305642218a7281bb009402e80af01b9061ea61941e81bb575c08c91f526ae061c06e40df8232037606e80df0546023e2858288804b4d5c0bc8025011e06ea099c0dd0042037e17f84468043046401082a30479023e9ab91f50a160ca41458289086a2c4a01fc3b915b100969ab81b1076605649b991f5011e0f7447c83eb07d210a408a84e1007e04641a181490049023e9ab833d0b4602e40ac8133007647d408a92d9019e057c221811903ae157c96882b71eca0bfc5d7808f1872052406f41b1a722065c0cc815926e63fac133822504be0fdc0d8426787d610a40d8d45d09c2023c0d8422582b24dcc11280af24b908967f59391032e06642d180b902b204cc8fa8115044a517427096210886046404781b10abe0adc21382ff02922eba076d41d01da066a0d8c1150082099c86d81b12801040600f810f06d60404091d35702f10406080812303774d5c1d941238dea06ec0b7812283774d5c8fa850b05160ca409e803b05ee0d1c0dd81190f264f141688627023614841e4830181ae4dac1f9956917a506ee9ab91f5051604f40be86f500764bf4164809909ce2c4c3039001115622d483290631052507c09294a3037606f416c80b3077203d423286eb0dd2034421b865b06010f2600e927482034d5c0bc935702020ece285846682031bd49ab9391032e02e40ac91f505ee0d1c1d9850b050e040408c81490f2612345ec43b3a6ae47d41d8c50b05150dae087836b003d048e84d82b302450dae9ab855d067b142c16a41018dea00ec16493ed013257d408041b79e720ec20c1c5452aea05ee24695ea821f007c085d35701c9041e0e385450ed20cf406a40758a1e0eca00fc387003e017403a850f2c9e042a03ac0af020e01d406c410b8a160c12083c0af215201d40ce83b481cb142c163401f80ee043c1c380e5003e097c1f583af079202bc1278183086201d408c819d19d605bc09e8a6e803f007c079c50f07c5007e083819d01b2042c00f8617036e0bfc2448c06803f007c08a803b02de0d8c07982bd2b16189c14f8be917d619fc33e81b30c3a4f3430b84a48217041c06c850f06720dcc1db84250899041e0bd8521020e0f8c5ab83dd11f2060c2fd815f023205242479498820f045405c803b02b24b6430b81b70216057c08c82ff09120adc64d40e58aba097c1f583af04d6060c2fd80e5033a33ac1b5811902de185c083436b827a51d4455906305660daa072c01301c90ed630b81b715110e1e28783b4863718042378c06821f043c185d0a902e20e1c05784e102e24c0400e803b022a38bc29f80d32b9e4a249c9830b0e122efc9e6831b08a21642087c4170a164f3416340c9821e032222bd3570f1a387a22ac2a31515) (ReplayFast.packedGroup 6 0x16a40bb84330152046403b82ee810b42cc1f28329055a05f461380b3022a464a039c00d00ee02f400682ad010e1fdc832906300e6142c042817d011e507c16c8127077203048d991a881834f8c145408f84d6588c16a4075801a013c03b808f0a1601d41f2408f809e00fc03f80c90a16023c0608003001a01d458940c199d603049c640c9809e00fc03f808f2166142c1948b130007051c303878d2c964a64455800320c62a5a060c7fd212e592c19940bd91f2588c0bc408f801a142c04780750515023e307859702e6431a042c3352c460ca203fc03f001a013c03b85a300fe554408c808f0a1602141f583e5271a46a43ff87fd002e006442a882707c2555c1314085809e554408c803f00fe051c2d48081055a535c3ff87fd10aa209c04284010a16003417b8309044e2c4a047c04f2aa2046401f807f028e16a404080772166142c1f282ad29ae1ffc3fe8855104e2c4c042ccfd018203a203fc00d009e0bdc184807f084e142c113828a80ff0fc40064073a16601a41d8403f801a013c17b8309007e0fdc02ed35f082900fe006936300e601742d48077083e0e3403f811902ee1e4c01f80a906dd00fe006803909ba150c08a83ed22da00fc068407f801a013c28582c700eb09bc8d4407380e6003427a812a80e701cc02e8077001a013c0d580a90086150c03a841f02321e4c0a480b90b521014246860708da2bac5408ac901fe50ecb5540758172150c02185a305ee0c2428f815b218611649b5919301ae065cafa92f908121044103832e80e7003402790b309ba4e6c072405d801a0bdc184804f00ba01c602793e3001901be30781e680bb0f14213935e809f01d4006804300aa0204287805d0152013c0ce80d90a160c149a383b480d7188c5aa404f80aa143c02e83af001a010c2a1804f076e4e343fe909700ee0f8cb25844c80bb143c03b83e300aa00342a1808100d245b41db8623028e017406c83390a160c140b09547015a094c139848b048101762a1916d0c460bec5aa811880ab00349b18386804b13d408180af2c5d007e91c800d803e4d5c012801f26ae01dc079805500d60174006808100de02ac0b381230a1e0dcc67f82a50ffe5814226406f801a01dc02a848101e501ae03b8055003e0034040813300fe0c5a02ac01f00aa01dc287935707c5015600f84d5003e4d5c035806f00aa003404080a9033a03641da406b80de007c45e807100ea007c45e80d9033a14fc02a800d010202a44859273002e003c02b806b02e61224227406b8e2a034406b833906660c9c2b7806b063501c6b27801e80df007c26a8077001a020400f806f09fa151c33480710b46155cb289265216a1b8c00780570be606640398419068e0efcb0d8d5680e74bf405c81c7071e4be41ae4071801a007c037807100ea143c22440718a8e0bdc1a3822680df13540ae859d269a4dcc8e4853f0a8e19a405e81e125f20a5c2c783ad25a501569e6801f803e0f32017c0ab1a99007e285800d00ee02041f2801f09020a2400280ab05aa2c4c6a6828b0f1a238a00fc50b050e007c03b83e5001a00bc0f8846700de0b5437a8289054a51bc3ff883f10aa2c4c2379561299a0b6416891eb077201c402a81dd023101c60a28cfc80df142c006801f0a1e0c1404086f5015a1bd403b8115037213847b292791c1e01bc27e86a903921a2c340867725fa07c431080711a0a06da038c1c925fa01dc0f881c30c422d3c0f285dd0b221514617872300e61002037cee50109013e85b81091859007e03b801e807f01b413840218ed619bc69b401f879a00340408021007e0014055801f0c2609dc6a684fd009e04640bc83f900de054416b838a80df2bec020848d2bd60754122404f801a020400280ab0c2607d4232808f009e01bc67f87ff107e142c16a94cd05a101be038806e811f05940208afb2aee0402027c3e506760fa41ee83eb009e4af2037d231047900fe1e68021001a00fc0bc808f0a1601562258466807f007c010800d02f2015401f860f02e6142c03782d080ab183c2cb91ad25fa010457d803f02e60f7c0d0879c807f0204056848905fe2b12010c00d007e48d401083cc807f0f349e2800d01020004260801f007e0cec0648119055a509c3fd87f300aa041c129860f0a7e142c16a82d10092084407a952b0b290156006800101024f14260801f007e0cec06480a905ee0d1c02a8105020f13f40eb810e820b4bf42cb860f0a7e041408481172bea0cdca1d94e5219104162ca858d0ed61da42ac88672bea493c60b40c9801a000404093c50982007c01f833b05ee0d1c082827f04da032427e810f0b46056c86181c5269a065c352904920a61c3ca2840c9a5fa165c307853f02e60f7c8d691ab0f3a196c374912901910416006800101024f14260801f007e0cec97e82f7068e015408284fd021e168c0ad81c7269a041c3b4940925f1043e28582d108ce0a2c19482ab0c4e051c22b817d22a21ae2083d2fd02b60d8c0e3410580aa4bf4307853f02e60f7c8d596610f3a1dac32d86e922520bb4064d5f525f20e7a01fd2fd05ee0d1c01a8115050209c402a803f010a13f4064810702ed032696c80cf29c6596a042c115006a183c29f95ff2c2d00fe14095bf00a2015408a81df007e0d64afa403fab7e01440298055022a09c401a81a901aa151409a968f2cb5)))) (q (q (ReplayFast.packedGroup 6 0x440378219009210740be813d0242017401d83ff153200c415e816f01222d148ad809d215a424c28584c1063242d485987ef00325504057409d8022012420e806f115e025e8008374806301bc08c87930062234c03140318232004401c804900de1abc02e85a900620e04859855d01bd00c603790ad2126130482d87930022012420e803906a200c4313805d0ba6142c18c8557216a4b8400b8019012e205c8bb8062812f05f401d801107fe2a646d394772946002c05a83b90776084c10b825904aa096c1a583d901ce03541598be5022e2afc14740398022012420e806f00ba057c08c8793029200e410c809d012e148408d84db00a9025e0088219007602e40ac910b0602189c1ca403980ba00441ff8a99014a07ec15c8c3b007a4e4401c83fb012e065c17382650436016a052c05d007a00441ff8a99041502760088049083a01740af8119029201bc10c81190f2600ec9cd80b902b20e5408d86270a420c0204bc2b30b464bf401d95e5017205649a683d32682025c27392d9065a4be204bc89705c21c8a037c01100de347a03fc4c5093d01be288806e80fb0c448f6406f80ba4aac008806f00ba0b0427d817f007606b49b2813b0032466c1c44073a6960292037c011018101b605c815b27da0c72024c0110006012400dc5110035018e154964c8037004400d925b07b1006e00885111532081417b80050022018c00d8511063243140b184c500da086484393cb085d01b61a8816305ee1034142842f02320a8c0a18793057207ec8f38b7b09ce0272031c07326c60176001801100931444211401b8a220e02006c60f0a7e006c2cb8205226622f40cc800c80871dac80e40038a22000a006c55725c21fbc97c9624800700441c4807f0022000c1bf860f0a7e0ffc54c8557052e090c23084d525c24be42c6400380220e24006807f00220e04024804300aa01740a38081034e02a49fc87fb0fe601b421784d52336005c00780630ffa425c3ff9177000604641568793028e16e424c86b88007004402e806d085e01fc26a8a990346000c1a8406d802200341c0804300aa01749fc87fd104e1fdc8328081034e02a40a38a9900fe135403786f700da0b2c0d1837506a2181c0be81bd0506507a036c01100ba051c037800d00fe01b410c8081034e16a408c82a72336006405482b50d460a540c580c502520852037c011001a01fc1c0805d00da08648cd83d904b20164119811880db004426a806ba4ca025c23e4063834e009c000914b00c60f6429080f5247e035410c835f064501760088a9900fe107428582050631010e03f80110ba6010c20e850b00b9010e008804306fe453c1c440438022010c1a8850b06324f44217800380060dd2021c0110a86010c1ff8a9900fe01bc1bf81470a160c6405384cf034610bc255806b0231003600885110712590c006403985ee0d1c15781fb2412053a006c0050072125c0068081015a0584285851106310056067801501a900e60408005015a00e40b083cc8073001404080ad0192143c26e803906e60454065807d0226090201cc005010202b401c84dd022a150c117928f25fa01f493c92b722da035427284e70d0a01b4209842d0b2a16443af85e10f0a190a064c0110a1e0e44060d0b3071102f6add8118811f008c12582f4803b0074978407f8a2201fa042c7a507bd01fe00880758a1e0e42039c51100a901c6174953c80bb0c641c88a99032901560068394809f052c56f403f9e561e4c234802111aa094c3f0840b23d9008679584691079004601f800d003e01dc079803f001a004400fc5430c26044497a80432baa136c17e96750b1a15642a180430222575430992f525fa136c93691f90b2a1394321867d08721ef41d44011803e0154040804f007e0034010834d00ba143c1db811901b617d40888543008647e400882fd2dad008600f8055007e003424d807100420edc0a08011802e03f41d780270222150c26d9181089a00443c6858d0bea4a62010c071030a003401f849b002e03f405b801d0a86010c08895d500aa020402784db24da47e48c084e7002216443ac867d0cde008489480ab034a2a32038c04f0a1e0ce202ac05526c6003202ac10b00a90176996800c809f00fcb52800c807f013c285803f26ae119a01fc50b00ee013c01f935707c900fe285804f007e017403880dd2c36013c9ab8b1280e3142c027800d26ae030202ec04f001a0174006807109b601d2038c073007e01dc038841f03de103c0be8425080901ce027800d064200fc03980af00ee013c006841f03de105c996822b053e09640f5811905ae11a42754073801a13740398075a7360032039c00d007e0be202ec3f71aae0172038c04f001a01c41e28427077e4d7a01fc07300ea2b840388369007e050403b8b5700fe023c04080a900ee2d5c9e282b106da562cb64878d0556031420d8aac80ff01cc03a8ae1001a01c41b4803f028201dc5ab83f701024f141b6958b0f1a00b415592990bea01fc0bb83ed29c60c7a03fc2eb0d52137417b830903e64cec15882e303ee00640ff90e5023e188c83e919c80eb01cc006804f007e0fc41b4807716ae0db43c69551231a0462039c03f01020034027807705ee0c2403f8075023210cc03985a902ee142c04280a9011e10a41a983e50e2a133c8d4915b03c20064a0e408f8102) (q (ReplayFast.packedGroup 6 0xe003803509f60b3400180a3043a4ea2001c007006a001462092ab000601bc0324003802200140038035188213ec166803b012a4aac034800300fa00a493680810dee1a8c09d80190026011c26288b10c0e00ca009c4d511e9004600380350036038400d8007006a00442108005061d004600296ba800f004403280070136006a003c01100ca004c13a801100ca004c162801d2cba001a00ec01100ca57ac003c005002201942d48013000e04643c98c3300d2052400e8159058a030c01e8051010e07ec8f6805b2522008c1ad9555065a0f4475280570a12011a00ecc3300d20b1401e8051010e4e8c94384e7003a49140fd832d23da0c54174835b175e4be41068b11035e2d4a00ec051010e1abcb2e87af0abe1c7402440078022019400982c500a2021c1af816f04ea533c13494970c8a045c08481f903fa325c1c7853508ea1c8c003877b0875004e36b801100ca004c0888021059e2ba41fa826909ce0072010c6d7002604440b1802d0022019401e800500fa014404381190042050c03d80b92d4a493496c80810a4214d403c862323320ae40fd8492804304643c9802d0546004c0b1801100ca00f436b91e705720c942738b7b241e1eb405c8038802700b40088065000a02bc03495d7007e0462008d36301020044016803b2702006c02e811928fe0b240b7809909ce01a43138051010e004c038832d00f64be409e80310a42008202ec011005a001403e936301024e0400d803b0c4e080c1eb87930552018c0ec968d11aa148426084c5212e011c159821f00d20524b208067216a005c180815900f64004019402180ba00ca008d3630022024408c8f2b11a6416c0108069000a01f412c829f01020c4cadc8163022247da048c02100d2001403e8259053e05a40488081062656e4aa1809791a6044482d91f681230bdc002809280230084034800505ee006c27c801102320244049808081230c4c290816d011d0046010806900364cf40408011011f1434033402185ee00140d380af004242a400d4021800a01f417b81a7015e096414f80210362046201fc2a3029200fa046c6450f465aca03cc1b500f1022e002807c8007000c11f408780060fba040c003072d01ee001835680eb000c0c8407380063aba034c0030311019e001817480cb000c0ab405380063502028c0030219011e00180cc806f000c05840358006027a019c003011500b60018046802b057421e8a72800b000c0458003006a00cc058802d013e00540028189008e11bc028813f0f1a00dc08c848d09120a8c0a48baf187202347b240378006014409f802d013e00d401980b109c2000c01b8623012246640ab4051800600d4019830d016100de0018015000a062402383ef02be0af41ab9001116645dc93e829f0142055a01ac003005a027c2708033016209ec0ab8091002a011c14f8253000a062435a88d9108256640454033800600cc1cb802d013e00540238005031201a409f961b011500ce0018015005a027c02382a5284e1ffc8bb80332a86055a019c015010206e2016c003005a046400a8047006602c400280750312088c1194033800600540238005031200b408c846900ee00cc16092e5026e05c409f807302ae0a6c04584890c0e1e4461b8c390b6e1afc4598c35107e2154a1b8306805b01dc00a86a3057e1384955811500ea145a00ac003005a027c98b8003005a027c37b8281002a188c2ae80b1072e0004260869b0ed60fbc9f5801900a20df200ac0030aba02c41cb8001098200b404f86f7050201dc1f78035022a4facaa382710032014c02880f1002a0eb41be402d806e000c016815700ce1ffc032855d010e02c201bc0030aba02c40168157006e09cc1f7810d05320ab408c94a903f647fc2f49541245201ec1c782e724020944204866d2ca501ee001855d016200b40ab81fb006e043415681190bd20fbcaa0922900462bbca54827301c602fc03d864d0982023a033c003005a055c139855d0162019c15680bc80cf000c8bb802d02ae019ca54408f80020e5a032c0030aba02c404783ef021a04e40a2814706ae046409f859d05860192016c02d0006157405887ff27490226158832d00e20e3a016c0030aba02c4155802d26ee0e5a016c003005a01a409f402d80061574058802d0556023c0a380890ffa425c468808a8123000c3118627209e0e5a047c003246a062203ec003018d006e001813e802313e40b593c9011e21ea001c5110022000c211801b0022143c8fa83908037004400d807c811f14843c3833080fb14441bf4075815a0014055406fa16213ec0c0405d887e4d5202dc8970d5a053429a80bb257e52bc075855500b60e0c1ea8b6280ab0de41c28057057500e61e7828d011d00c606880d3016e5a2a00dc5110022006c1a8850f00720e4200dc0110036107428783910a160c6485992fd00de00c41ff8a990006108c02483b92946418c455809680930ae49078ad92402225c057836500f9006e00880030846006c03a4031802201d40088219153201bc02e803b00720d440188299053e0aa41ec811902de0264273850b0632466c26a80170032015c93293ed05225504126403180ba00c49b1805480630044024841d027a4bf410c83ff153201bc02e8627006214842a2935d0236225c43b811920c60af40b794a316ea0ee494f81b28063) (ReplayFast.packedGroup 6 0xd12000c077006a022c000802d227a1ffc42a883f22ee0a94019800300360144043800d00ca01040ee81190f1e11ac22a86bb060e0b64311825323d639741dc834b07450006008803300ce000c00d800124720202000c077006a0aac04580270902189c000800f00d201ec3008701220e002c02f905e801f0144043808b120a089c023400d80ee00d4001801b011600b400686230c4e4714040400d895a44f2001c0330026003c03d800d00d2001c0338005000601dc01a8051010e005c01686a90032019490783b9003a07a408c401d82860a8c1e14019802600340348163000a000c03b8035002e00b414f808b04b20034034800700ce1e3400c80810c4e5a3493e809715cd0066002800300ee00d400b802d053e022c12c801301260b9408c4017802600340348005067e000a009c00f00f60034034800700ce17e4002800300ee00d43c68030801f0034034800700ce17e4002800300ee00d4045800f02a6055401b8119004e013a007c00d00d2003cb528080801f0034034800700ce00140018077006a022c007887d1102425c0df8ca30a4204441108037227a1204016400f801a01a40078065000a000c045807715f600ac00680690b52014404381110082060c92682db0a4206340c7916906ce011a007c08b000a000c03b80350056189c9ae909300fe148426080470172044413e800f01a10036006801302be00140018077006a069c009800d004a020400b80650c4e022c015816f0c0e16a403d813d200222bc856807f008e4d5c0338617033a492a00bc08b000a069c009800d004a0204015816f0076000c03b803500a2021c57482cf2bae1394057801700f6400445790ad093a131437a8275025a011a00bc35f21864d347ac826511da07e403640138c0e00140018077006a1e340458491006d0036002800300ee16a4246800d000a000c03b85a9091a069c01a802d015e12248de4011a78a0192006c1190292181c002800300ee00d43c6808b001a00dc0139298801b046423681490c0e069c002800300ee00d43c685a90076003403d80b902b22f2c5d786170b4603fcaf2943b046e033a006c149000a000c03b80352c1a22cc42a93c505661aa4175829300ca0ee415484028013000c03a807d0036004401b8009001a00d40288007270a03e400e400d801201f403a8003002200dc013801b00a2004c0408001120a13040068046802713c429d8021260a01943c380fa801301f403a8003002200dc0038023003600240408013006a00dc01682a5227a1ffc8bb86b50c46550c032883f004e183c01a802d006e0a948cb8787000e01a4020853f07be172c9828119026e139c409846904660b641298e5d23420d2c11d4013805a001c03484f70c1e021429f81190492122498282a12959002603a80030022006c004938500690026016803700fa44f4152909480070064019801700ce004c03e8003006e009c9ef878d0012005c00f81470c0e4a6200fc007003e00bcb4383708033004c0018037039a00ca004c0750026000c01b807d004e44f41529191232e1ffc3fd878d22ee20fc41687f30d6a00e401e95432306533412c830305be014c01f820f00124694030839d008a006487888850085011689e87ff107e533412c87fb0fe6009c030839d234a0a9418182df22ee550c8cb878d232211cc4398887008714241ed403f804e0e4c01f8019297100fe1c9847310e6211ca84403d8026000c01b82a500fa009c8cb878d047200dc03e913d0ffe0a948bb84410d6900e616e8257060500be12080072b15007e774800700e5006607b804a802f143403a4013806a004c2e983e6802700d4009850900e9004e0338047000e01f400180a909aa004c0358064802700dc8cd805700321354028822900264bf400b801f053a00b437b86a304625504044913f0085007e028822900ae006402c82b12a82412454a401784a6096401686f71a060df2009c03702320a9c013800700d24e2c3fe88270ffe21542d4801303160ad401682590465004e08c919b002e001c03485a304c600ca001c00300e9001e0038037003e02040098481007a00d2009c013023200bc0038037003e00b40f6807d004e59b403d814101061fec8568039008e01441024039810207b403e802722d24abc290961100c9007e0288195008e142400f8074802700e401a80132516004c01c8035000e00dc017814b03da01f4013802d010600cc3ff846b0c9620fca668064802700e401a807700a2020401e8013040a011a01ec6a3000e00dc30981ed00fa014404382b5065a241400080470982155c8cd8055023a00641be4039805e001c8c88036800f0144043800300ea001c9af8080800f00bc0038035007204643c9800300ea1aa430981ed00fa496c01682a326ae011c26290c5022200ec0b1807b028600f429080d101a602cc1a5803f21260ef4032403f90fe21dc42a9063080e149c092403d80564fc48b44039800601d40b4927b005a0d540408007006a07b403e8051010e4d5c0f4804720f20192018c07d006e009c12e402f803600a401b81ed078200d4b188081090200ba00ec01d008d00a600d8011039601d2011c0050151008632380452545007648280808027001403e84c500ea000c01b804d005a4af41e58064800f000c03b80748007001c01a82c10006001400381ad0069))) (q (ReplayFast.packedGroup 3 0x2c01682a5000e008c00780690006006c2cb8119028a11a400a848914e62a740ed85c105ae17bc02081fb01d9004600080030051003e0078001000e000c0148022801f0014000800900661ef403b8035000e01a4001801b00a2021c04590a9006e009c0068081001600b4237946f054a1ffc41f94cd060e0194129804115f64bf4391808d2bd5003600280010012000c9f1801a801700140008009011624149ab80468003000404780748003000c00d8001006e0c2c00080370006006c0b584f923ce000401b80030036002c99e80808017000401b8003003601949c9808b24b600b403b803520f2011c35482bd2ac6) (q (ReplayFast.packedGroup 1 0xc00d85970bde17ac077800502e6004401b8007004601a403d819b0272114c5418a7914e61f540194005802200dc0028001001201dc01a800d0102) (ReplayFast.packedGroup 0 0x2000c00d80050c1e001a002c00503d60002003c00f0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38556 : (runProg 6 (evenMask 217) (s38556,get4 s38556 0) p38556).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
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
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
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
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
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
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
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
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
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
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [58] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 45] [58] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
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
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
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
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h38 h39 h56 h71 h74 h85 h104 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u33 := (R u39 (R u37 Z1878 37) 39)
  have u45 := (R u39 (R u37 Z1879 37) 39)
  have u53 := (R u39 (R u37 Z1880 37) 39)
  have u5 := (R u39 (R u37 Z1881 37) 39)
  have u103 := (R u39 Z1958 39)
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s38556 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3380,Z7721,(R u1 Z3 1)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4516,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1522,Z5253,Z1522,Z1522⟩,⟨Z2445,Z6819,Z2445,Z2445⟩⟩,⟨⟨Z247,Z3641,Z247,Z247⟩,⟨(R u116 Z1034 116),(R Z4766 u8 8),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1649,Z5666,Z1649,Z1649⟩,⟨(R u116 Z2686 116),Z7003,(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨(R Z590 u44 44),Z3877,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1222 u8 8),Z4906,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u39 (R u37 Z1960 37) 39),Z6038,(R u39 (R u37 Z1960 37) 39),(R u39 (R u37 Z1960 37) 39)⟩,⟨(R u57 Z2917 57),(R Z7142 u71 71),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z729,Z4248,Z729,Z729⟩,⟨(R u91 Z1385 91),Z5105,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2265 108),Z6495,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z3144 121),Z7501,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3463,(R Z7771 u104 104),(R u65 Z33 65)⟩,⟨Z920,Z4580,Z920,Z920⟩,⟨Z1539,Z5383,Z1539,Z1539⟩,⟨Z2537,(R Z6857 u104 104),Z2537,Z2537⟩⟩,⟨⟨Z391,Z3718,Z391,Z391⟩,⟨Z1109,(R Z4804 u8 8),Z1109,Z1109⟩,⟨(R (R Z1737 u33 33) u38 38),(R Z5749 u56 56),(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,⟨(R u101 Z2734 101),(R Z7059 u71 71),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z618,(R Z4016 u8 8),Z618,Z618⟩,⟨Z1241,Z4967,Z1241,Z1241⟩,⟨Z2117,(R Z6122 u71 71),Z2117,Z2117⟩,⟨(R u121 Z2943 121),(R (R Z7172 u71 71) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z774 u71 71),Z4320,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨(R u27 Z1402 27),Z5131,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2316 101),(R Z6612 u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3202,(R Z7531 u104 104),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3551,(R Z7836 u128 128),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u91 Z967 91),Z4648,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u27 Z1558 27),Z5474,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u116 Z2580 116),Z6922,(R u116 Z2580 116),(R u116 Z2580 116)⟩⟩,⟨⟨(R u74 Z488 74),Z3776,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u85 Z1131 85),(R Z4849 u8 8),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z1818,Z5805,Z1818,Z1818⟩,⟨Z2792,(R Z7084 u71 71),Z2792,Z2792⟩⟩,⟨⟨Z680,Z4084,Z680,Z680⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5052 u56 56),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2157 108),(R (R Z6167 u71 71) u128 128),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2976 121),Z7359,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z803 u8 8),Z4388,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1470,Z5165,Z1470,Z1470⟩,⟨Z2370,Z6722,Z2370,Z2370⟩,⟨Z3257,(R Z7644 u104 104),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3594,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1013 u52 52),(R Z4712 u56 56),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u91 Z1598 91),Z5587,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u116 Z2626 116),Z6953,(R u116 Z2626 116),(R u116 Z2626 116)⟩⟩,⟨⟨(R u27 Z531 27),Z3835,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1158,(R Z4875 u8 8),Z1158,Z1158⟩,⟨(R u116 (R u108 Z1864 108) 116),Z5968,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨Z2841,(R Z7118 u71 71),Z2841,Z2841⟩⟩,⟨⟨Z706,Z4160,Z706,Z706⟩,⟨Z1351,Z5079,Z1351,Z1351⟩,⟨Z2222,Z6354,Z2222,Z2222⟩,⟨Z3052,Z7438,Z3052,Z3052⟩⟩,⟨⟨Z819,Z4452,Z819,Z819⟩,⟨Z1505,Z5192,Z1505,Z1505⟩,⟨Z2414,Z6765,Z2414,Z2414⟩,⟨(R Z3290 u56 56),Z7676,(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3433,Z7739,(R u1 Z10 1)⟩,⟨Z896,Z4532,Z896,Z896⟩,⟨Z1527,Z5276,Z1527,Z1527⟩,⟨Z2455,Z6826,Z2455,Z2455⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3656,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u85 Z1070 85),(R Z4777 u8 8),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R Z1656 u128 128),Z5690,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u116 Z2690 116),(R Z7011 u104 104),(R u116 Z2690 116),(R u116 Z2690 116)⟩⟩,⟨⟨(R u108 (R u74 Z595 74) 108),Z3888,(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,⟨Z1228,Z4914,Z1228,Z1228⟩,⟨(R u39 (R u37 Z1970 37) 39),Z6060,(R u39 (R u37 Z1970 37) 39),(R u39 (R u37 Z1970 37) 39)⟩,⟨(R u57 Z2925 57),(R (R Z7147 u71 71) u104 104),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z747,Z4268,Z747,Z747⟩,⟨(R u91 Z1390 91),Z5113,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2269 108),Z6512,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3160,Z7506,Z3160,Z3160⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3475,Z7784,(R u1 Z38 1)⟩,⟨Z929,Z4596,Z929,Z929⟩,⟨Z1543,Z5432,Z1543,Z1543⟩,⟨(R Z2562 u52 52),(R (R Z6862 u104 104) u128 128),(R Z2562 u52 52),(R Z2562 u52 52)⟩⟩,⟨⟨(R (R Z401 u71 71) u104 104),Z3724,(R (R Z401 u71 71) u104 104),(R (R Z401 u71 71) u104 104)⟩,⟨Z1113,(R (R Z4809 u8 8) u56 56),Z1113,Z1113⟩,⟨Z1761,Z5769,Z1761,Z1761⟩,⟨(R u101 (R u85 Z2742 85) 101),(R Z7066 u71 71),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨Z647,(R Z4032 u8 8),Z647,Z647⟩,⟨Z1245,Z4992,Z1245,Z1245⟩,⟨(R (R Z2139 u10 10) u44 44),(R Z6134 u71 71),(R (R Z2139 u10 10) u44 44),(R (R Z2139 u10 10) u44 44)⟩,⟨(R u57 Z2948 57),(R Z7299 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z778,Z4336,Z778,Z778⟩,⟨(R u91 Z1422 91),Z5135,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2329,(R Z6622 u104 104),Z2329,Z2329⟩,⟨(R Z3206 u128 128),Z7537,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3568,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u91 Z977 91),Z4664,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u27 Z1565 27),Z5487,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2584,Z6927,Z2584,Z2584⟩⟩,⟨⟨(R u74 Z499 74),Z3786,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨Z1135,(R Z4857 u8 8),Z1135,Z1135⟩,⟨Z1831,Z5841,Z1831,Z1831⟩,⟨Z2798,(R Z7090 u71 71),Z2798,Z2798⟩⟩,⟨⟨Z687,(R Z4108 u56 56),Z687,Z687⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5061,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u74 Z2161 74),Z6272,(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨(R u121 Z2980 121),(R Z7374 u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z807,Z4404,Z807,Z807⟩,⟨(R u85 Z1481 85),Z5175,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2377,(R Z6733 u71 71),Z2377,Z2377⟩,⟨(R Z3262 u128 128),(R Z7652 u104 104),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3603,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u116 Z1019 116),Z4728,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1620,Z5592,Z1620,Z1620⟩,⟨Z2639,(R Z6974 u104 104),Z2639,Z2639⟩⟩,⟨⟨(R u91 Z550 91),Z3859,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u85 Z1176 85),(R Z4886 u8 8),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u101 Z1898 101),Z5984,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2855 u103 103),(R Z7123 u71 71),(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨Z711,Z4180,Z711,Z711⟩,⟨(R u27 Z1363 27),Z5089,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2253 108),(R Z6372 u104 104),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u116 (R u108 Z3092 108) 116),Z7447,(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨Z823,Z4468,Z823,Z823⟩,⟨Z1509,Z5216,Z1509,Z1509⟩,⟨Z2427,Z6783,Z2427,Z2427⟩,⟨Z3337,(R Z7686 u128 128),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3439,(R Z7746 u104 104),(R u65 Z21 65)⟩,⟨Z905,Z4548,Z905,Z905⟩,⟨Z1531,(R Z5308 u56 56),Z1531,Z1531⟩,⟨Z2465,Z6839,Z2465,Z2465⟩⟩,⟨⟨(R Z294 u69 69),Z3691,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z4782 u8 8),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5700,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u116 Z2694 116),Z7022,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u108 (R u74 Z604 74) 108),(R Z3984 u8 8),(R u108 (R u74 Z604 74) 108),(R u108 (R u74 Z604 74) 108)⟩,⟨Z1233,Z4919,Z1233,Z1233⟩,⟨(R u39 (R u37 Z1974 37) 39),Z6080,(R u39 (R u37 Z1974 37) 39),(R u39 (R u37 Z1974 37) 39)⟩,⟨(R u121 Z2931 121),(R Z7158 u71 71),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z754,Z4284,Z754,Z754⟩,⟨Z1394,Z5121,Z1394,Z1394⟩,⟨(R u108 Z2273 108),Z6548,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3174,Z7519,Z3174,Z3174⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3509,(R (R Z7807 u104 104) u128 128),(R u1 Z45 1)⟩,⟨Z933,Z4612,Z933,Z933⟩,⟨Z1547,(R Z5450 u56 56),Z1547,Z1547⟩,⟨(R Z2567 u52 52),(R Z6887 u71 71),(R Z2567 u52 52),(R Z2567 u52 52)⟩⟩,⟨⟨(R Z405 u104 104),Z3746,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R u85 Z1123 85),(R Z4828 u8 8),(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u39 Z1771 39),Z5778,(R u39 Z1771 39),(R u39 Z1771 39)⟩,⟨Z2771,(R Z7073 u71 71),Z2771,Z2771⟩⟩,⟨⟨(R Z668 u69 69),(R Z4048 u8 8),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1249,Z4996,Z1249,Z1249⟩,⟨(R u108 Z2144 108),(R Z6146 u71 71),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u57 Z2952 57),(R Z7312 u104 104),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z784,(R Z4356 u56 56),Z784,Z784⟩,⟨(R u91 Z1426 91),Z5151,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2348,Z6656,Z2348,Z2348⟩,⟨(R Z3210 u128 128),(R Z7543 u104 104),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3574,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z985,(R Z4680 u56 56),Z985,Z985⟩,⟨(R u91 Z1584 91),(R Z5503 u56 56),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2594,Z6936,Z2594,Z2594⟩⟩,⟨⟨(R u74 Z507 74),Z3811,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨Z1139,(R (R Z4864 u8 8) u56 56),Z1139,Z1139⟩,⟨(R u116 Z1847 116),Z5850,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2803,(R Z7107 u71 71),Z2803,Z2803⟩⟩,⟨⟨(R u74 Z698 74),Z4124,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R Z1330 u10 10),Z5070,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R Z2195 u44 44),Z6306,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7385,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z811,Z4420,Z811,Z811⟩,⟨(R u85 Z1488 85),(R Z5179 u56 56),(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨Z2381,(R Z6738 u71 71),Z2381,Z2381⟩,⟨Z3270,Z7658,Z3270,Z3270⟩⟩⟩,⟨⟨⟨Z185,Z3615,Z185,Z185⟩,⟨Z1026,(R Z4753 u8 8),Z1026,Z1026⟩,⟨Z1627,Z5596,Z1627,Z1627⟩,⟨(R u116 Z2677 116),Z6983,(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨(R u91 Z558 91),Z3863,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u85 Z1187 85),(R Z4892 u8 8),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u101 Z1936 101),Z5992,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u116 Z2886 116),(R Z7128 u71 71),(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R u74 Z715 74),Z4208,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u27 Z1377 27),Z5093,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2257 108),Z6454,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u57 Z3112 57),(R Z7463 u104 104),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z827,Z4484,Z827,Z827⟩,⟨Z1513,Z5228,Z1513,Z1513⟩,⟨(R Z2433 u103 103),Z6794,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3352,Z7694,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3452,Z7761,(R u65 Z26 65)⟩,⟨Z909,Z4564,Z909,Z909⟩,⟨Z1535,Z5357,Z1535,Z1535⟩,⟨(R u57 Z2490 57),Z6850,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R Z298 u69 69),Z3712,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1095,(R Z4797 u8 8),Z1095,Z1095⟩,⟨Z1726,(R Z5734 u56 56),Z1726,Z1726⟩,⟨(R u116 Z2698 116),Z7034,(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨Z608,(R Z4000 u8 8),Z608,Z608⟩,⟨Z1237,Z4934,Z1237,Z1237⟩,⟨(R u121 Z2093 121),(R Z6110 u71 71),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2936 121),(R Z7165 u71 71),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z766,(R Z4300 u56 56),Z766,Z766⟩,⟨(R u27 Z1398 27),Z5125,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2307 101),(R Z6572 u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3192,Z7525,Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3538,(R Z7815 u104 104),(R u65 Z65 65)⟩,⟨(R u27 Z941 27),Z4628,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1551,Z5462,Z1551,Z1551⟩,⟨Z2573,(R Z6896 u71 71),Z2573,Z2573⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3760,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u85 Z1127 85),(R Z4843 u8 8),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R Z1813 u103 103),Z5788,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R (R Z2778 u38 38) u53 53),(R Z7079 u71 71),(R (R Z2778 u38 38) u53 53),(R (R Z2778 u38 38) u53 53)⟩⟩,⟨⟨Z673,Z4068,Z673,Z673⟩,⟨Z1253,Z5020,Z1253,Z1253⟩,⟨(R u74 Z2150 74),(R Z6160 u71 71),(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u57 Z2956 57),Z7347,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z798 u8 8),Z4372,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1447,Z5156,Z1447,Z1447⟩,⟨(R (R Z2354 u38 38) u45 45),(R Z6713 u71 71),(R (R Z2354 u38 38) u45 45),(R (R Z2354 u38 38) u45 45)⟩,⟨Z3221,(R Z7566 u128 128),Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3579,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1001,(R Z4696 u56 56),Z1001,Z1001⟩,⟨(R u91 Z1591 91),Z5509,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2619 u52 52),Z6948,(R Z2619 u52 52),(R Z2619 u52 52)⟩⟩,⟨⟨(R u74 Z511 74),Z3817,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨Z1148,(R Z4869 u8 8),Z1148,Z1148⟩,⟨(R u116 Z1854 116),(R Z5869 u56 56),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2824,(R Z7112 u71 71),Z2824,Z2824⟩⟩,⟨⟨(R u74 Z702 74),Z4144,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u74 Z1345 74),Z5074,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u108 Z2203 108),(R Z6320 u104 104),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7405,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z815,Z4436,Z815,Z815⟩,⟨Z1501,(R Z5188 u56 56),Z1501,Z1501⟩,⟨Z2392,(R Z6743 u71 71),Z2392,Z2392⟩,⟨Z3277,(R Z7664 u104 104),Z3277,Z3277⟩⟩⟩,⟨⟨⟨Z190,Z3633,Z190,Z190⟩,⟨(R u116 Z1030 116),(R Z4761 u8 8),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1640,Z5641,Z1640,Z1640⟩,⟨(R u116 Z2681 116),Z6995,(R u116 Z2681 116),(R u116 Z2681 116)⟩⟩,⟨⟨(R Z586 u10 10),Z3873,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨Z1202,(R Z4901 u8 8),Z1202,Z1202⟩,⟨(R u101 Z1940 101),(R Z5998 u104 104),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R (R Z2909 u104 104) u128 128),(R Z7135 u71 71),(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨Z724,Z4228,Z724,Z724⟩,⟨(R u91 Z1381 91),Z5099,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2261 108),Z6472,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 Z3137 121),Z7474,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u65 Z859 65),(R Z4500 u56 56),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1518,Z5245,Z1518,Z1518⟩,⟨Z2438,(R Z6798 u104 104),Z2438,Z2438⟩,⟨Z3373,(R Z7707 u104 104),Z3373,Z3373⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3382,(R Z7733 u104 104),(R u1 Z5 1)⟩,⟨Z883,Z4520,Z883,Z883⟩,⟨Z1524,Z5255,Z1524,Z1524⟩,⟨Z2449,Z6820,Z2449,Z2449⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3642,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u116 Z1035 116),(R Z4767 u8 8),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1653,Z5667,Z1653,Z1653⟩,⟨(R u116 Z2687 116),Z7006,(R u116 Z2687 116),(R u116 Z2687 116)⟩⟩,⟨⟨(R (R Z591 u10 10) u44 44),Z3879,(R (R Z591 u10 10) u44 44),(R (R Z591 u10 10) u44 44)⟩,⟨(R (R Z1224 u8 8) u56 56),Z4907,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u39 (R u37 Z1961 37) 39),Z6040,(R u39 (R u37 Z1961 37) 39),(R u39 (R u37 Z1961 37) 39)⟩,⟨(R u57 Z2919 57),(R Z7143 u71 71),(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨Z733,Z4252,Z733,Z733⟩,⟨(R u91 Z1387 91),Z5109,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2266 108),Z6496,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 Z3150 121),Z7502,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3465,(R Z7773 u104 104),(R (R u65 Z34 65) u69 69)⟩,⟨Z922,Z4584,Z922,Z922⟩,⟨Z1540,Z5388,Z1540,Z1540⟩,⟨Z2541,(R Z6858 u104 104),Z2541,Z2541⟩⟩,⟨⟨Z393,Z3719,Z393,Z393⟩,⟨Z1110,(R Z4805 u8 8),Z1110,Z1110⟩,⟨Z1755,Z5755,Z1755,Z1755⟩,⟨(R u101 (R u85 Z2736 85) 101),(R (R Z7060 u71 71) u104 104),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨Z621,(R Z4020 u8 8),Z621,Z621⟩,⟨Z1242,Z4979,Z1242,Z1242⟩,⟨Z2122,(R Z6126 u71 71),Z2122,Z2122⟩,⟨(R u121 Z2945 121),Z7293,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z775 u71 71),Z4324,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨(R u27 Z1403 27),Z5132,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2317 101),(R Z6618 u104 104),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3203,Z7533,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3563,Z7846,(R u74 (R u65 Z70 65) 74)⟩,⟨(R u91 Z970 91),Z4652,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u27 Z1559 27),Z5479,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u116 Z2581 116),Z6923,(R u116 Z2581 116),(R u116 Z2581 116)⟩⟩,⟨⟨(R u74 Z491 74),Z3780,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1132,(R Z4852 u8 8),Z1132,Z1132⟩,⟨Z1819,Z5814,Z1819,Z1819⟩,⟨Z2794,(R Z7086 u71 71),Z2794,Z2794⟩⟩,⟨⟨Z681,Z4088,Z681,Z681⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5054,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 (R u74 Z2158 74) 108),(R (R Z6168 u71 71) u128 128),(R u108 (R u74 Z2158 74) 108),(R u108 (R u74 Z2158 74) 108)⟩,⟨(R u121 Z2977 121),(R Z7362 u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z804,Z4392,Z804,Z804⟩,⟨(R Z1473 u21 21),Z5171,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2371,(R Z6723 u104 104),Z2371,Z2371⟩,⟨(R Z3258 u128 128),Z7646,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3595,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R Z1014 u52 52),(R Z4716 u56 56),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1603,Z5588,Z1603,Z1603⟩,⟨(R u116 Z2627 116),(R Z6958 u128 128),(R u116 Z2627 116),(R u116 Z2627 116)⟩⟩,⟨⟨(R u91 Z541 91),Z3841,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1169 u21 21),(R Z4876 u8 8),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u101 Z1890 101),Z5974,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2843,(R Z7119 u71 71),Z2843,Z2843⟩⟩,⟨⟨(R u74 Z708 74),Z4164,(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R u74 Z1352 74),Z5081,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u108 Z2250 108),Z6362,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R (R Z3073 u44 44) u52 52),Z7439,(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨Z820,(R Z4456 u56 56),Z820,Z820⟩,⟨Z1506,Z5196,Z1506,Z1506⟩,⟨Z2415,Z6769,Z2415,Z2415⟩,⟨Z3317,Z7679,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3434,(R Z7742 u104 104),(R u1 Z15 1)⟩,⟨Z898,Z4536,Z898,Z898⟩,⟨Z1528,Z5285,Z1528,Z1528⟩,⟨(R Z2457 u44 44),Z6829,(R Z2457 u44 44),(R Z2457 u44 44)⟩⟩,⟨⟨Z285,Z3660,Z285,Z285⟩,⟨(R u85 Z1073 85),(R Z4778 u8 8),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R Z1657 u128 128),Z5693,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u116 Z2691 116),(R Z7013 u104 104),(R u116 Z2691 116),(R u116 Z2691 116)⟩⟩,⟨⟨Z596,Z3891,Z596,Z596⟩,⟨Z1229,Z4916,Z1229,Z1229⟩,⟨(R u39 (R u37 Z1971 37) 39),Z6064,(R u39 (R u37 Z1971 37) 39),(R u39 (R u37 Z1971 37) 39)⟩,⟨(R u57 Z2926 57),(R (R Z7149 u71 71) u104 104),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z749,Z4272,Z749,Z749⟩,⟨(R u91 Z1391 91),Z5115,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2270 108),Z6534,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3169,Z7507,Z3169,Z3169⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3491,(R Z7803 u104 104),(R u1 Z39 1)⟩,⟨Z930,Z4600,Z930,Z930⟩,⟨Z1544,(R Z5439 u56 56),Z1544,Z1544⟩,⟨(R Z2563 u52 52),Z6871,(R Z2563 u52 52),(R Z2563 u52 52)⟩⟩,⟨⟨(R (R Z402 u71 71) u104 104),Z3742,(R (R Z402 u71 71) u104 104),(R (R Z402 u71 71) u104 104)⟩,⟨Z1114,(R Z4810 u8 8),Z1114,Z1114⟩,⟨Z1762,Z5772,Z1762,Z1762⟩,⟨(R u101 (R u85 Z2745 85) 101),(R Z7068 u71 71),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z654,(R (R Z4036 u8 8) u56 56),Z654,Z654⟩,⟨Z1246,Z4993,Z1246,Z1246⟩,⟨(R (R Z2140 u10 10) u44 44),(R Z6136 u71 71),(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,⟨(R u57 Z2949 57),Z7301,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z780,Z4340,Z780,Z780⟩,⟨(R u91 Z1423 91),Z5136,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2341,(R Z6624 u104 104),Z2341,Z2341⟩,⟨(R Z3207 u128 128),(R Z7538 u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3569,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u91 Z979 91),Z4668,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u27 Z1566 27),(R Z5490 u56 56),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2586,Z6929,Z2586,Z2586⟩⟩,⟨⟨(R u74 Z501 74),Z3789,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1136,(R Z4858 u8 8),Z1136,Z1136⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z5847 u56 56),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2800,(R Z7092 u71 71),Z2800,Z2800⟩⟩,⟨⟨Z691,Z4112,Z691,Z691⟩,⟨Z1307,Z5065,Z1307,Z1307⟩,⟨Z2170,Z6276,Z2170,Z2170⟩,⟨(R u121 Z2981 121),(R Z7375 u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z808,(R Z4408 u56 56),Z808,Z808⟩,⟨(R u85 Z1482 85),Z5176,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2378,(R Z6734 u71 71),Z2378,Z2378⟩,⟨Z3265,Z7654,Z3265,Z3265⟩⟩⟩,⟨⟨⟨Z172,Z3604,Z172,Z172⟩,⟨Z1021,Z4732,Z1021,Z1021⟩,⟨Z1621,Z5593,Z1621,Z1621⟩,⟨Z2646,Z6977,Z2646,Z2646⟩⟩,⟨⟨(R u91 Z554 91),Z3860,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u85 Z1178 85),(R Z4887 u8 8),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u101 Z1899 101),Z5986,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z2856 u103 103),(R Z7125 u71 71),(R Z2856 u103 103),(R Z2856 u103 103)⟩⟩,⟨⟨Z712,Z4184,Z712,Z712⟩,⟨(R u27 Z1364 27),Z5090,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u108 Z2254 108),Z6380,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u116 (R u108 Z3098 108) 116),Z7450,(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨Z824,Z4472,Z824,Z824⟩,⟨Z1510,(R Z5218 u56 56),Z1510,Z1510⟩,⟨(R Z2429 u103 103),(R Z6785 u104 104),(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3339,(R Z7687 u128 128),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3441,(R (R Z7747 u104 104) u128 128),(R u65 Z22 65)⟩,⟨Z906,Z4552,Z906,Z906⟩,⟨Z1532,Z5310,Z1532,Z1532⟩,⟨(R u108 Z2468 108),(R Z6840 u104 104),(R u108 Z2468 108),(R u108 Z2468 108)⟩⟩,⟨⟨(R Z295 u69 69),Z3696,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z4783 u8 8),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5703 u56 56),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u116 Z2695 116),Z7024,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u74 Z605 74),(R Z3988 u8 8),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1234,Z4924,Z1234,Z1234⟩,⟨(R u39 Z2016 39),Z6092,(R u39 Z2016 39),(R u39 Z2016 39)⟩,⟨(R u121 Z2932 121),(R Z7160 u71 71),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z757,Z4288,Z757,Z757⟩,⟨(R u27 Z1395 27),Z5122,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2274 108),Z6552,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3178,Z7520,Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3510,(R Z7809 u104 104),(R u65 Z62 65)⟩,⟨Z934,Z4616,Z934,Z934⟩,⟨Z1548,Z5452,Z1548,Z1548⟩,⟨(R u116 Z2568 116),(R Z6889 u71 71),(R u116 Z2568 116),(R u116 Z2568 116)⟩⟩,⟨⟨Z406,Z3747,Z406,Z406⟩,⟨(R u85 Z1124 85),(R Z4839 u8 8),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1773,Z5782,Z1773,Z1773⟩,⟨(R (R (R Z2774 u38 38) u53 53) u56 56),(R (R Z7074 u71 71) u104 104),(R (R (R Z2774 u38 38) u53 53) u56 56),(R (R (R Z2774 u38 38) u53 53) u56 56)⟩⟩,⟨⟨(R Z669 u69 69),Z4052,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1250,Z4997,Z1250,Z1250⟩,⟨(R u108 Z2145 108),(R Z6148 u71 71),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u57 Z2953 57),Z7334,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z789,Z4360,Z789,Z789⟩,⟨(R u91 Z1427 91),Z5152,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R (R Z2350 u38 38) u45 45),Z6664,(R (R Z2350 u38 38) u45 45),(R (R Z2350 u38 38) u45 45)⟩,⟨Z3211,(R Z7544 u104 104),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3575,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z989,Z4684,Z989,Z989⟩,⟨(R u91 Z1585 91),(R Z5504 u56 56),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2615 u52 52),(R Z6938 u104 104),(R Z2615 u52 52),(R Z2615 u52 52)⟩⟩,⟨⟨(R u74 Z508 74),Z3813,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨Z1140,(R Z4865 u8 8),Z1140,Z1140⟩,⟨Z1848,(R Z5857 u56 56),Z1848,Z1848⟩,⟨Z2804,(R Z7108 u71 71),Z2804,Z2804⟩⟩,⟨⟨Z699,Z4128,Z699,Z699⟩,⟨(R Z1331 u10 10),Z5071,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u108 Z2197 108),Z6310,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7387 u128 128),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z812,Z4424,Z812,Z812⟩,⟨(R u85 Z1493 85),Z5181,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2382,(R Z6739 u71 71),Z2382,Z2382⟩,⟨Z3271,(R Z7659 u128 128),Z3271,Z3271⟩⟩⟩,⟨⟨⟨Z186,Z3616,Z186,Z186⟩,⟨Z1027,(R Z4757 u8 8),Z1027,Z1027⟩,⟨Z1629,Z5616,Z1629,Z1629⟩,⟨(R u116 Z2678 116),Z6986,(R u116 Z2678 116),(R u116 Z2678 116)⟩⟩,⟨⟨Z560,Z3864,Z560,Z560⟩,⟨(R u85 Z1189 85),(R (R Z4898 u8 8) u56 56),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u101 Z1937 101),Z5993,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2889,(R (R Z7129 u71 71) u104 104),Z2889,Z2889⟩⟩,⟨⟨(R u74 Z716 74),Z4212,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u91 Z1378 91),Z5095,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2258 108),Z6456,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u57 Z3118 57),(R Z7465 u104 104),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z828,Z4488,Z828,Z828⟩,⟨Z1514,Z5235,Z1514,Z1514⟩,⟨(R Z2434 u103 103),Z6795,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3353,Z7695,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3456,(R Z7762 u128 128),(R u65 Z27 65)⟩,⟨Z911,Z4568,Z911,Z911⟩,⟨Z1536,Z5358,Z1536,Z1536⟩,⟨(R u121 Z2516 121),Z6851,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R u39 Z320 39),Z3713,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1106,(R Z4801 u8 8),Z1106,Z1106⟩,⟨(R (R Z1733 u33 33) u38 38),Z5736,(R (R Z1733 u33 33) u38 38),(R (R Z1733 u33 33) u38 38)⟩,⟨(R u116 Z2699 116),(R Z7053 u71 71),(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨(R u108 Z609 108),(R Z4004 u8 8),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1238,Z4940,Z1238,Z1238⟩,⟨(R u121 Z2096 121),(R Z6112 u71 71),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2939 121),(R (R Z7166 u71 71) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z771 u71 71),Z4304,(R Z771 u71 71),(R Z771 u71 71)⟩,⟨(R u27 Z1399 27),Z5127,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2310 101),(R Z6606 u104 104),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3193,Z7526,Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3540,(R (R Z7816 u104 104) u128 128),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u27 Z945 27),(R Z4636 u56 56),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1552,Z5466,Z1552,Z1552⟩,⟨Z2577,(R Z6899 u71 71),Z2577,Z2577⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3763,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u85 Z1128 85),(R (R Z4845 u8 8) u56 56),(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R Z1814 u103 103),Z5796,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R (R Z2779 u38 38) u56 56),(R Z7080 u71 71),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨Z674,Z4072,Z674,Z674⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5036,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2154 108),(R Z6162 u71 71),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 Z2973 121),Z7350,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z799 u8 8),Z4376,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1450,Z5159,Z1450,Z1450⟩,⟨(R Z2355 u38 38),Z6716,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3234,Z7633,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3589,(R Z139 u71 71),(R Z139 u71 71)⟩,⟨Z1003,Z4700,Z1003,Z1003⟩,⟨(R u91 Z1592 91),Z5518,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u116 Z2621 116),Z6949,(R u116 Z2621 116),(R u116 Z2621 116)⟩⟩,⟨⟨Z512,Z3823,Z512,Z512⟩,⟨Z1154,(R Z4870 u8 8),Z1154,Z1154⟩,⟨(R u116 (R u108 Z1858 108) 116),(R Z5870 u56 56),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨Z2834,(R Z7113 u71 71),Z2834,Z2834⟩⟩,⟨⟨(R u74 Z703 74),Z4148,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u74 Z1347 74),Z5075,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u108 Z2205 108),Z6328,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7424,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z816,Z4440,Z816,Z816⟩,⟨Z1502,(R Z5189 u56 56),Z1502,Z1502⟩,⟨Z2401,(R Z6745 u71 71),Z2401,Z2401⟩,⟨Z3280,(R Z7665 u104 104),Z3280,Z3280⟩⟩⟩,⟨⟨⟨Z191,Z3635,Z191,Z191⟩,⟨(R u116 Z1031 116),(R Z4762 u8 8),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1643,Z5644,Z1643,Z1643⟩,⟨(R u116 Z2682 116),Z6998,(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨(R (R Z587 u10 10) u44 44),Z3874,(R (R Z587 u10 10) u44 44),(R (R Z587 u10 10) u44 44)⟩,⟨Z1203,(R Z4902 u8 8),Z1203,Z1203⟩,⟨(R u101 Z1941 101),(R Z6000 u104 104),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u57 Z2914 57),(R (R Z7137 u71 71) u104 104),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z725,Z4232,Z725,Z725⟩,⟨(R u91 Z1382 91),Z5100,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2262 108),Z6474,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z3138 121),Z7476,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4504,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1519,Z5248,Z1519,Z1519⟩,⟨Z2439,Z6800,Z2439,Z2439⟩,⟨Z3375,(R Z7710 u104 104),Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3386,Z7735,(R u1 Z6 1)⟩,⟨Z885,Z4524,Z885,Z885⟩,⟨Z1525,Z5256,Z1525,Z1525⟩,⟨Z2450,(R Z6821 u104 104),Z2450,Z2450⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3652,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1036,(R Z4773 u8 8),Z1036,Z1036⟩,⟨(R Z1654 u128 128),Z5671,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u116 Z2688 116),Z7007,(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨(R u74 Z592 74),Z3880,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R (R Z1225 u8 8) u56 56),Z4908,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u39 (R u37 Z1962 37) 39),Z6044,(R u39 (R u37 Z1962 37) 39),(R u39 (R u37 Z1962 37) 39)⟩,⟨(R u57 Z2923 57),(R (R Z7144 u71 71) u128 128),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z739,Z4256,Z739,Z739⟩,⟨(R u91 Z1388 91),Z5110,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2267 108),Z6509,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨Z3155,Z7503,Z3155,Z3155⟩⟩⟩,⟨⟨⟨Z35,Z3470,(R Z7774 u104 104),Z35⟩,⟨Z924,Z4588,Z924,Z924⟩,⟨Z1541,Z5401,Z1541,Z1541⟩,⟨Z2548,(R Z6860 u104 104),Z2548,Z2548⟩⟩,⟨⟨Z396,Z3721,Z396,Z396⟩,⟨Z1111,(R Z4806 u8 8),Z1111,Z1111⟩,⟨Z1759,Z5760,Z1759,Z1759⟩,⟨(R u101 Z2738 101),(R Z7062 u71 71),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R (R Z640 u5 5) u45 45),(R Z4024 u8 8),(R (R Z640 u5 5) u45 45),(R (R Z640 u5 5) u45 45)⟩,⟨Z1243,Z4984,Z1243,Z1243⟩,⟨Z2134,(R Z6128 u71 71),Z2134,Z2134⟩,⟨Z2946,Z7296,Z2946,Z2946⟩⟩,⟨⟨(R Z776 u71 71),Z4328,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R u27 Z1404 27),Z5133,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2320 101),(R Z6620 u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3204,Z7534,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3564,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u91 Z971 91),Z4656,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u27 Z1560 27),Z5481,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u116 Z2582 116),(R Z6924 u104 104),(R u116 Z2582 116),(R u116 Z2582 116)⟩⟩,⟨⟨(R u74 Z497 74),Z3783,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1133,(R (R Z4855 u8 8) u56 56),Z1133,Z1133⟩,⟨Z1822,Z5829,Z1822,Z1822⟩,⟨Z2795,(R (R Z7087 u71 71) u104 104),Z2795,Z2795⟩⟩,⟨⟨Z685,Z4096,Z685,Z685⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5058,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 (R u74 Z2159 74) 108),Z6252,(R u108 (R u74 Z2159 74) 108),(R u108 (R u74 Z2159 74) 108)⟩,⟨(R u121 Z2978 121),(R Z7371 u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z805,Z4396,Z805,Z805⟩,⟨(R u85 Z1475 85),Z5172,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2374,Z6725,Z2374,Z2374⟩,⟨(R Z3259 u128 128),Z7649,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3596,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1016,(R Z4720 u56 56),Z1016,Z1016⟩,⟨Z1606,Z5590,Z1606,Z1606⟩,⟨(R u116 Z2630 116),Z6972,(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨(R u91 Z544 91),Z3854,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1170 u21 21),(R Z4882 u8 8),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 Z1891 101),Z5976,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2850,(R (R Z7120 u71 71) u104 104),Z2850,Z2850⟩⟩,⟨⟨(R u74 Z709 74),Z4168,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R u74 Z1353 74),Z5083,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u108 Z2251 108),Z6364,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R Z3074 u52 52),Z7442,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z821,Z4460,Z821,Z821⟩,⟨Z1507,Z5214,Z1507,Z1507⟩,⟨Z2418,(R Z6771 u104 104),Z2418,Z2418⟩,⟨Z3322,Z7680,Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3436,(R Z7743 u104 104),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z901,(R Z4540 u56 56),Z901,Z901⟩,⟨Z1529,Z5295,Z1529,Z1529⟩,⟨(R Z2458 u44 44),Z6830,(R Z2458 u44 44),(R Z2458 u44 44)⟩⟩,⟨⟨Z287,Z3689,Z287,Z287⟩,⟨(R u85 Z1079 85),(R (R Z4780 u8 8) u56 56),(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R Z1658 u128 128),Z5696,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u116 Z2692 116),(R Z7014 u104 104),(R u116 Z2692 116),(R u116 Z2692 116)⟩⟩,⟨⟨(R u74 Z602 74),(R Z3976 u8 8),(R u74 Z602 74),(R u74 Z602 74)⟩,⟨Z1231,(R Z4917 u56 56),Z1231,Z1231⟩,⟨(R u39 (R u37 Z1972 37) 39),(R Z6070 u104 104),(R u39 (R u37 Z1972 37) 39),(R u39 (R u37 Z1972 37) 39)⟩,⟨(R u57 Z2929 57),(R (R Z7150 u71 71) u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z751,Z4276,Z751,Z751⟩,⟨(R u91 Z1392 91),Z5116,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2271 108),Z6536,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3172,Z7509,Z3172,Z3172⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3495,(R Z7805 u104 104),(R u1 Z41 1)⟩,⟨Z931,Z4604,Z931,Z931⟩,⟨Z1545,Z5441,Z1545,Z1545⟩,⟨(R Z2564 u52 52),Z6872,(R Z2564 u52 52),(R Z2564 u52 52)⟩⟩,⟨⟨(R (R Z403 u71 71) u104 104),Z3743,(R (R Z403 u71 71) u104 104),(R (R Z403 u71 71) u104 104)⟩,⟨Z1115,(R Z4811 u8 8),Z1115,Z1115⟩,⟨Z1763,Z5773,Z1763,Z1763⟩,⟨(R u101 (R u85 Z2746 85) 101),(R Z7070 u71 71),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R Z665 u69 69),(R Z4040 u8 8),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1247,Z4994,Z1247,Z1247⟩,⟨(R (R Z2141 u10 10) u44 44),(R (R Z6138 u71 71) u104 104),(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,⟨(R u57 Z2950 57),Z7304,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z781,Z4344,Z781,Z781⟩,⟨(R u91 Z1424 91),(R Z5144 u56 56),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2342,(R (R Z6626 u104 104) u128 128),Z2342,Z2342⟩,⟨(R Z3208 u128 128),(R Z7540 u104 104),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3570,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u91 Z980 91),Z4672,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u27 Z1570 27),Z5492,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2587,Z6932,Z2587,Z2587⟩⟩,⟨⟨(R u74 Z504 74),Z3792,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1137,(R Z4861 u8 8),Z1137,Z1137⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z5848 u56 56),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2801,(R Z7093 u71 71),Z2801,Z2801⟩⟩,⟨⟨(R Z692 u10 10),Z4116,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R Z1328 u10 10),Z5066,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R Z2193 u44 44),Z6294,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2982 121),(R (R Z7376 u104 104) u128 128),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z809,Z4412,Z809,Z809⟩,⟨Z1483,Z5177,Z1483,Z1483⟩,⟨Z2379,(R Z6736 u71 71),Z2379,Z2379⟩,⟨Z3267,Z7655,Z3267,Z3267⟩⟩⟩,⟨⟨⟨Z176,Z3613,Z176,Z176⟩,⟨(R u116 Z1022 116),(R (R Z4747 u8 8) u56 56),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1622,(R Z5594 u56 56),Z1622,Z1622⟩,⟨(R u116 Z2674 116),Z6980,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨(R u91 Z555 91),Z3861,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1181,(R Z4888 u8 8),Z1181,Z1181⟩,⟨(R u101 Z1901 101),Z5989,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2857 u103 103),(R Z7126 u71 71),(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨Z713,Z4188,Z713,Z713⟩,⟨(R u27 Z1365 27),Z5091,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2255 108),(R Z6400 u128 128),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨Z3105,(R Z7453 u104 104),Z3105,Z3105⟩⟩,⟨⟨Z825,Z4476,Z825,Z825⟩,⟨Z1511,Z5220,Z1511,Z1511⟩,⟨(R Z2430 u103 103),Z6787,(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3341,Z7688,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3446,Z7756,(R u65 Z23 65)⟩,⟨Z907,Z4556,Z907,Z907⟩,⟨Z1533,Z5340,Z1533,Z1533⟩,⟨(R u108 Z2474 108),Z6842,(R u108 Z2474 108),(R u108 Z2474 108)⟩⟩,⟨⟨(R Z296 u69 69),Z3707,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R Z4784 u8 8),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5705,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u116 Z2696 116),Z7029,(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨(R u108 (R u74 Z606 74) 108),(R Z3992 u8 8),(R u108 (R u74 Z606 74) 108),(R u108 (R u74 Z606 74) 108)⟩,⟨Z1235,Z4925,Z1235,Z1235⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),(R Z6100 u128 128),(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2934 121),(R Z7161 u71 71),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z760,Z4292,Z760,Z760⟩,⟨(R u27 Z1396 27),(R Z5123 u56 56),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2275 108),Z6564,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3181,Z7522,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3512,(R Z7810 u104 104),(R u74 (R u65 Z63 65) 74)⟩,⟨Z935,Z4620,Z935,Z935⟩,⟨Z1549,Z5458,Z1549,Z1549⟩,⟨(R u116 Z2570 116),(R Z6892 u71 71),(R u116 Z2570 116),(R u116 Z2570 116)⟩⟩,⟨⟨(R u1 Z417 1),Z3749,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u85 Z1125 85),(R Z4840 u8 8),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R Z1789 u33 33),(R Z5784 u56 56),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R (R (R Z2776 u38 38) u53 53) u56 56),(R Z7076 u71 71),(R (R (R Z2776 u38 38) u53 53) u56 56),(R (R (R Z2776 u38 38) u53 53) u56 56)⟩⟩,⟨⟨(R Z670 u69 69),Z4060,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1251,Z4999,Z1251,Z1251⟩,⟨(R u108 (R u74 Z2147 74) 108),(R Z6150 u71 71),(R u108 (R u74 Z2147 74) 108),(R u108 (R u74 Z2147 74) 108)⟩,⟨(R u57 Z2954 57),(R Z7335 u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z790,Z4364,Z790,Z790⟩,⟨(R u91 Z1430 91),(R Z5153 u56 56),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R (R Z2351 u38 38) u45 45),(R Z6672 u128 128),(R (R Z2351 u38 38) u45 45),(R (R Z2351 u38 38) u45 45)⟩,⟨Z3219,(R (R Z7545 u104 104) u128 128),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3577,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z992,Z4688,Z992,Z992⟩,⟨(R u91 Z1586 91),(R Z5505 u56 56),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2616 u52 52),Z6940,(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨(R u74 Z509 74),Z3814,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨Z1141,(R Z4866 u8 8),Z1141,Z1141⟩,⟨(R u116 (R u108 Z1852 108) 116),(R Z5859 u56 56),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨Z2805,(R Z7109 u71 71),Z2805,Z2805⟩⟩,⟨⟨Z700,Z4132,Z700,Z700⟩,⟨(R Z1332 u10 10),Z5072,(R Z1332 u10 10),(R Z1332 u10 10)⟩,⟨(R u108 Z2198 108),Z6312,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7401,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z813,Z4428,Z813,Z813⟩,⟨Z1496,Z5184,Z1496,Z1496⟩,⟨Z2388,(R (R Z6740 u71 71) u104 104),Z2388,Z2388⟩,⟨Z3274,(R Z7661 u104 104),Z3274,Z3274⟩⟩⟩,⟨⟨⟨Z188,Z3620,Z188,Z188⟩,⟨(R u116 Z1028 116),(R Z4758 u8 8),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1634,Z5636,Z1634,Z1634⟩,⟨(R u116 Z2679 116),Z6992,(R u116 Z2679 116),(R u116 Z2679 116)⟩⟩,⟨⟨Z565,Z3866,Z565,Z565⟩,⟨(R Z1199 u71 71),(R (R Z4899 u8 8) u56 56),(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R u101 Z1938 101),Z5994,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u116 Z2892 116),(R Z7132 u71 71),(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨Z717,Z4220,Z717,Z717⟩,⟨(R u91 Z1379 91),Z5096,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2259 108),(R Z6462 u104 104),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z3132 121),(R Z7466 u104 104),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z829,Z4492,Z829,Z829⟩,⟨Z1516,Z5240,Z1516,Z1516⟩,⟨Z2435,Z6796,Z2435,Z2435⟩,⟨Z3359,(R Z7696 u128 128),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3460,(R Z7767 u128 128),(R u65 Z31 65)⟩,⟨Z914,Z4572,Z914,Z914⟩,⟨Z1537,Z5361,Z1537,Z1537⟩,⟨(R u121 Z2523 121),Z6853,(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3715,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1107,(R Z4802 u8 8),Z1107,Z1107⟩,⟨(R (R Z1734 u33 33) u38 38),(R Z5747 u56 56),(R (R Z1734 u33 33) u38 38),(R (R Z1734 u33 33) u38 38)⟩,⟨(R u101 Z2729 101),(R Z7054 u71 71),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u108 Z610 108),(R Z4008 u8 8),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1239,Z4945,Z1239,Z1239⟩,⟨(R u121 Z2106 121),(R Z6114 u71 71),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2940 121),(R Z7170 u71 71),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z772 u71 71),Z4308,(R Z772 u71 71),(R Z772 u71 71)⟩,⟨(R u27 Z1400 27),Z5128,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2311 101),(R Z6608 u104 104),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3194,Z7528,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3546,(R (R Z7817 u104 104) u128 128),(R u65 Z67 65)⟩,⟨(R u27 Z954 27),Z4640,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1553,(R Z5469 u56 56),Z1553,Z1553⟩,⟨(R u116 Z2578 116),Z6917,(R u116 Z2578 116),(R u116 Z2578 116)⟩⟩,⟨⟨(R u65 Z443 65),Z3764,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u85 Z1129 85),(R Z4846 u8 8),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1815,Z5799,Z1815,Z1815⟩,⟨Z2781,(R (R Z7081 u71 71) u128 128),Z2781,Z2781⟩⟩,⟨⟨Z675,Z4076,Z675,Z675⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5039,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2155 108),(R Z6164 u71 71),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2974 121),(R Z7354 u104 104),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z801 u8 8),Z4380,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R Z1468 u21 21),(R Z5161 u56 56),(R Z1468 u21 21),(R Z1468 u21 21)⟩,⟨Z2367,Z6719,Z2367,Z2367⟩,⟨Z3251,Z7640,Z3251,Z3251⟩⟩⟩,⟨⟨⟨Z141,Z3591,Z141,Z141⟩,⟨Z1006,Z4704,Z1006,Z1006⟩,⟨(R u91 Z1596 91),Z5529,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u116 Z2623 116),Z6950,(R u116 Z2623 116),(R u116 Z2623 116)⟩⟩,⟨⟨(R u27 Z518 27),Z3830,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1155,(R Z4873 u8 8),Z1155,Z1155⟩,⟨(R u108 Z1859 108),(R Z5871 u56 56),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2837,(R Z7115 u71 71),Z2837,Z2837⟩⟩,⟨⟨(R u74 Z704 74),Z4152,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u74 Z1349 74),Z5076,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2207,Z6340,Z2207,Z2207⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7426 u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z817,Z4444,Z817,Z817⟩,⟨Z1503,Z5190,Z1503,Z1503⟩,⟨Z2409,(R Z6746 u71 71),Z2409,Z2409⟩,⟨Z3283,(R (R Z7666 u104 104) u128 128),Z3283,Z3283⟩⟩⟩,⟨⟨⟨Z192,Z3637,Z192,Z192⟩,⟨Z1032,(R (R Z4764 u8 8) u56 56),Z1032,Z1032⟩,⟨Z1644,(R Z5648 u56 56),Z1644,Z1644⟩,⟨(R u116 Z2684 116),(R Z7000 u128 128),(R u116 Z2684 116),(R u116 Z2684 116)⟩⟩,⟨⟨(R (R Z588 u10 10) u44 44),Z3875,(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨Z1206,(R Z4903 u8 8),Z1206,Z1206⟩,⟨(R Z1957 u104 104),Z6008,(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨(R u57 Z2915 57),(R Z7139 u71 71),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z726,(R Z4240 u56 56),Z726,Z726⟩,⟨(R u91 Z1383 91),Z5102,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2263 108),Z6493,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z3142 121),(R Z7478 u128 128),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u65 Z866 65),Z4508,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1520,Z5251,Z1520,Z1520⟩,⟨Z2443,Z6801,Z2443,Z2443⟩,⟨Z3376,(R (R Z7711 u104 104) u128 128),Z3376,Z3376⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3432,Z7738,(R u1 Z9 1)⟩,⟨Z894,Z4528,Z894,Z894⟩,⟨Z1526,Z5261,Z1526,Z1526⟩,⟨Z2451,Z6823,Z2451,Z2451⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3654,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u85 Z1069 85),(R Z4776 u8 8),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R Z1655 u128 128),Z5684,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u116 Z2689 116),(R Z7010 u104 104),(R u116 Z2689 116),(R u116 Z2689 116)⟩⟩,⟨⟨(R u74 Z593 74),Z3881,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R (R Z1227 u8 8) u56 56),Z4909,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u39 (R u37 Z1969 37) 39),Z6048,(R u39 (R u37 Z1969 37) 39),(R u39 (R u37 Z1969 37) 39)⟩,⟨(R u57 Z2924 57),(R (R Z7146 u71 71) u104 104),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z745,Z4264,Z745,Z745⟩,⟨(R u91 Z1389 91),Z5112,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2268 108),Z6511,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨Z3158,(R Z7504 u104 104),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3472,(R (R Z7775 u104 104) u128 128),(R u1 Z36 1)⟩,⟨Z927,Z4592,Z927,Z927⟩,⟨Z1542,Z5431,Z1542,Z1542⟩,⟨Z2560,(R Z6861 u104 104),Z2560,Z2560⟩⟩,⟨⟨(R Z400 u71 71),Z3722,(R Z400 u71 71),(R Z400 u71 71)⟩,⟨Z1112,(R Z4807 u8 8),Z1112,Z1112⟩,⟨Z1760,Z5767,Z1760,Z1760⟩,⟨(R u101 Z2740 101),(R Z7065 u71 71),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R (R Z642 u5 5) u45 45),(R Z4028 u8 8),(R (R Z642 u5 5) u45 45),(R (R Z642 u5 5) u45 45)⟩,⟨Z1244,Z4989,Z1244,Z1244⟩,⟨(R Z2138 u44 44),(R Z6130 u71 71),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u57 Z2947 57),Z7297,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z777,Z4332,Z777,Z777⟩,⟨(R u91 Z1421 91),(R Z5134 u56 56),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2322 101),(R Z6621 u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R Z3205 u128 128),Z7536,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨Z88,Z3566,Z88,Z88⟩,⟨(R u91 Z973 91),(R Z4660 u56 56),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u27 Z1564 27),(R Z5484 u56 56),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u116 Z2583 116),Z6926,(R u116 Z2583 116),(R u116 Z2583 116)⟩⟩,⟨⟨(R u74 Z498 74),Z3784,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1134,(R Z4856 u8 8),Z1134,Z1134⟩,⟨Z1825,(R Z5833 u56 56),Z1825,Z1825⟩,⟨Z2797,(R Z7089 u71 71),Z2797,Z2797⟩⟩,⟨⟨Z686,Z4100,Z686,Z686⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5060,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2160,(R Z6262 u104 104),Z2160,Z2160⟩,⟨(R u121 Z2979 121),(R Z7372 u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z806,Z4400,Z806,Z806⟩,⟨Z1476,(R Z5174 u56 56),Z1476,Z1476⟩,⟨Z2376,(R Z6732 u71 71),Z2376,Z2376⟩,⟨(R Z3260 u128 128),Z7650,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3602,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1018,Z4724,Z1018,Z1018⟩,⟨Z1615,Z5591,Z1615,Z1615⟩,⟨Z2632,Z6973,Z2632,Z2632⟩⟩,⟨⟨(R u91 Z546 91),Z3858,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u85 Z1175 85),(R Z4883 u8 8),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u101 Z1892 101),Z5982,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R Z2853 u103 103),(R Z7122 u71 71),(R Z2853 u103 103),(R Z2853 u103 103)⟩⟩,⟨⟨(R u74 Z710 74),(R Z4176 u56 56),(R u74 Z710 74),(R u74 Z710 74)⟩,⟨Z1355,Z5086,Z1355,Z1355⟩,⟨(R u108 Z2252 108),(R Z6370 u104 104),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R (R Z3076 u44 44) u52 52),(R Z7445 u104 104),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨Z822,Z4464,Z822,Z822⟩,⟨Z1508,Z5215,Z1508,Z1508⟩,⟨Z2424,Z6777,Z2424,Z2424⟩,⟨Z3331,(R Z7681 u128 128),Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3437,(R Z7745 u104 104),(R u65 Z19 65)⟩,⟨Z904,Z4544,Z904,Z904⟩,⟨Z1530,Z5296,Z1530,Z1530⟩,⟨(R u108 Z2462 108),Z6837,(R u108 Z2462 108),(R u108 Z2462 108)⟩⟩,⟨⟨Z289,Z3690,Z289,Z289⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z4781 u8 8),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5699,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u116 Z2693 116),(R (R Z7015 u104 104) u128 128),(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u74 Z603 74),(R Z3980 u8 8),(R u74 Z603 74),(R u74 Z603 74)⟩,⟨Z1232,Z4918,Z1232,Z1232⟩,⟨(R u39 (R u37 Z1973 37) 39),(R Z6072 u104 104),(R u39 (R u37 Z1973 37) 39),(R u39 (R u37 Z1973 37) 39)⟩,⟨(R u121 Z2930 121),(R (R (R Z7151 u71 71) u104 104) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z753,Z4280,Z753,Z753⟩,⟨(R u91 Z1393 91),Z5120,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2272 108),(R Z6538 u104 104),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3173,Z7512,Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3508,(R Z7806 u104 104),(R u1 Z42 1)⟩,⟨Z932,(R Z4608 u56 56),Z932,Z932⟩,⟨Z1546,Z5443,Z1546,Z1546⟩,⟨(R Z2565 u52 52),(R Z6873 u128 128),(R Z2565 u52 52),(R Z2565 u52 52)⟩⟩,⟨⟨(R (R Z404 u71 71) u104 104),Z3745,(R (R Z404 u71 71) u104 104),(R (R Z404 u71 71) u104 104)⟩,⟨(R u85 Z1122 85),(R Z4812 u8 8),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1765,Z5777,Z1765,Z1765⟩,⟨Z2753,(R Z7071 u71 71),Z2753,Z2753⟩⟩,⟨⟨(R Z666 u69 69),(R Z4044 u8 8),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1248,Z4995,Z1248,Z1248⟩,⟨(R (R Z2143 u10 10) u44 44),(R (R Z6140 u71 71) u104 104),(R (R Z2143 u10 10) u44 44),(R (R Z2143 u10 10) u44 44)⟩,⟨(R u57 Z2951 57),Z7311,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z783,Z4348,Z783,Z783⟩,⟨(R u91 Z1425 91),Z5146,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2345,(R (R Z6628 u104 104) u128 128),Z2345,Z2345⟩,⟨Z3209,(R Z7541 u104 104),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3572,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u91 Z982 91),Z4676,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u91 Z1580 91),Z5493,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2592,Z6935,Z2592,Z2592⟩⟩,⟨⟨(R u74 Z506 74),Z3810,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨Z1138,(R Z4862 u8 8),Z1138,Z1138⟩,⟨(R u108 Z1846 108),(R Z5849 u56 56),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2802,(R (R Z7094 u71 71) u128 128),Z2802,Z2802⟩⟩,⟨⟨(R Z694 u10 10),Z4120,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1329,Z5068,Z1329,Z1329⟩,⟨(R Z2194 u44 44),Z6296,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨Z2998,Z7383,Z2998,Z2998⟩⟩,⟨⟨Z810,Z4416,Z810,Z810⟩,⟨(R u85 Z1487 85),Z5178,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2380,(R Z6737 u71 71),Z2380,Z2380⟩,⟨Z3268,Z7657,Z3268,Z3268⟩⟩⟩,⟨⟨⟨Z184,Z3614,Z184,Z184⟩,⟨(R u116 Z1025 116),(R Z4751 u8 8),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1626,Z5595,Z1626,Z1626⟩,⟨(R u116 Z2675 116),Z6982,(R u116 Z2675 116),(R u116 Z2675 116)⟩⟩,⟨⟨(R u91 Z557 91),Z3862,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1183,(R Z4891 u8 8),Z1183,Z1183⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u103 103),Z5990,(R (R u101 (R Z1904 u69 69) 101) u103 103),(R (R u101 (R Z1904 u69 69) 101) u103 103)⟩,⟨(R Z2858 u103 103),(R (R Z7127 u71 71) u128 128),(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨(R u74 Z714 74),Z4192,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u27 Z1374 27),Z5092,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u108 Z2256 108),Z6450,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u57 Z3106 57),(R Z7462 u104 104),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z826,Z4480,Z826,Z826⟩,⟨Z1512,Z5221,Z1512,Z1512⟩,⟨(R Z2432 u103 103),(R Z6792 u128 128),(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3351,Z7691,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3447,(R Z7758 u128 128),(R u65 Z25 65)⟩,⟨Z908,Z4560,Z908,Z908⟩,⟨Z1534,Z5342,Z1534,Z1534⟩,⟨(R (R Z2485 u104 104) u128 128),(R Z6848 u104 104),(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩⟩,⟨⟨(R Z297 u69 69),Z3708,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z4786 u8 8),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨Z1712,(R Z5713 u56 56),Z1712,Z1712⟩,⟨(R u116 Z2697 116),(R Z7030 u128 128),(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u108 (R u74 Z607 74) 108),(R Z3996 u8 8),(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,⟨Z1236,Z4930,Z1236,Z1236⟩,⟨(R u57 Z2067 57),(R Z6108 u71 71),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2935 121),(R Z7164 u71 71),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z763,Z4296,Z763,Z763⟩,⟨(R u27 Z1397 27),Z5124,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2304 101),(R Z6570 u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3183,(R Z7523 u104 104),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3515,(R (R Z7811 u104 104) u128 128),(R u65 Z64 65)⟩,⟨Z936,Z4624,Z936,Z936⟩,⟨Z1550,(R Z5460 u56 56),Z1550,Z1550⟩,⟨(R u116 Z2571 116),(R (R Z6893 u71 71) u104 104),(R u116 Z2571 116),(R u116 Z2571 116)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3756,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u85 Z1126 85),(R Z4842 u8 8),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R Z1812 u103 103),(R Z5785 u56 56),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R (R (R Z2777 u38 38) u53 53) u56 56),(R Z7077 u71 71),(R (R (R Z2777 u38 38) u53 53) u56 56),(R (R (R Z2777 u38 38) u53 53) u56 56)⟩⟩,⟨⟨Z671,Z4064,Z671,Z671⟩,⟨Z1252,Z5000,Z1252,Z1252⟩,⟨Z2148,(R Z6158 u71 71),Z2148,Z2148⟩,⟨(R u57 Z2955 57),Z7343,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z796,Z4368,Z796,Z796⟩,⟨Z1446,Z5155,Z1446,Z1446⟩,⟨(R (R Z2353 u38 38) u45 45),(R Z6688 u128 128),(R (R Z2353 u38 38) u45 45),(R (R Z2353 u38 38) u45 45)⟩,⟨Z3220,Z7554,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3578,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z995,Z4692,Z995,Z995⟩,⟨(R u91 Z1590 91),Z5507,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2618 u52 52),Z6943,(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨(R u74 Z510 74),Z3816,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨Z1147,(R Z4867 u8 8),Z1147,Z1147⟩,⟨(R u108 Z1853 108),Z5860,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2806,(R (R Z7110 u71 71) u104 104),Z2806,Z2806⟩⟩,⟨⟨Z701,Z4140,Z701,Z701⟩,⟨Z1344,Z5073,Z1344,Z1344⟩,⟨(R u108 Z2201 108),(R Z6318 u104 104),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7403 u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z814,Z4432,Z814,Z814⟩,⟨Z1500,(R Z5187 u56 56),Z1500,Z1500⟩,⟨Z2389,(R Z6742 u71 71),Z2389,Z2389⟩,⟨Z3276,(R Z7662 u104 104),Z3276,Z3276⟩⟩⟩,⟨⟨⟨Z189,Z3632,Z189,Z189⟩,⟨Z1029,(R Z4759 u8 8),Z1029,Z1029⟩,⟨Z1635,Z5640,Z1635,Z1635⟩,⟨(R u116 Z2680 116),(R Z6993 u104 104),(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨Z570,Z3868,Z570,Z570⟩,⟨Z1201,(R (R Z4900 u8 8) u56 56),Z1201,Z1201⟩,⟨(R u101 Z1939 101),Z5996,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u116 Z2898 116),(R Z7134 u71 71),(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨Z721,Z4224,Z721,Z721⟩,⟨(R u91 Z1380 91),(R Z5098 u56 56),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2260 108),(R Z6464 u104 104),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 Z3136 121),(R (R Z7467 u104 104) u128 128),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z830,Z4496,Z830,Z830⟩,⟨Z1517,Z5244,Z1517,Z1517⟩,⟨Z2437,Z6797,Z2437,Z2437⟩,⟨Z3372,(R Z7697 u104 104),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3462,(R Z7770 u104 104),(R u65 Z32 65)⟩,⟨Z918,(R Z4576 u56 56),Z918,Z918⟩,⟨Z1538,Z5381,Z1538,Z1538⟩,⟨(R u121 Z2529 121),(R Z6855 u128 128),(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨Z390,Z3716,Z390,Z390⟩,⟨Z1108,(R Z4803 u8 8),Z1108,Z1108⟩,⟨(R (R Z1735 u33 33) u38 38),(R Z5748 u56 56),(R (R Z1735 u33 33) u38 38),(R (R Z1735 u33 33) u38 38)⟩,⟨(R u101 Z2732 101),(R Z7057 u71 71),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u108 Z611 108),(R Z4012 u8 8),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1240,(R Z4962 u56 56),Z1240,Z1240⟩,⟨Z2112,(R Z6116 u71 71),Z2112,Z2112⟩,⟨(R u121 Z2941 121),(R (R Z7171 u71 71) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z773,Z4312,Z773,Z773⟩,⟨(R u27 Z1401 27),Z5129,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2313 101),(R Z6610 u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3201,Z7529,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3550,Z7835,(R u65 Z68 65)⟩,⟨(R u91 Z964 91),Z4644,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u27 Z1554 27),Z5472,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u116 Z2579 116),Z6921,(R u116 Z2579 116),(R u116 Z2579 116)⟩⟩,⟨⟨(R u65 Z447 65),Z3775,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u85 Z1130 85),(R Z4847 u8 8),(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R Z1817 u103 103),Z5800,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2790,(R Z7083 u71 71),Z2790,Z2790⟩⟩,⟨⟨Z679,Z4080,Z679,Z679⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5040,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 (R u74 Z2156 74) 108),(R (R Z6166 u71 71) u128 128),(R u108 (R u74 Z2156 74) 108),(R u108 (R u74 Z2156 74) 108)⟩,⟨(R u121 Z2975 121),Z7356,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z802 u8 8),Z4384,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R Z1469 u21 21),Z5163,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2368,Z6721,Z2368,Z2368⟩,⟨Z3252,Z7643,Z3252,Z3252⟩⟩⟩,⟨⟨⟨Z161,Z3593,Z161,Z161⟩,⟨(R Z1011 u52 52),Z4708,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u91 Z1597 91),Z5550,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u116 Z2624 116),(R Z6951 u104 104),(R u116 Z2624 116),(R u116 Z2624 116)⟩⟩,⟨⟨(R u27 Z522 27),Z3833,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1157,(R Z4874 u8 8),Z1157,Z1157⟩,⟨(R u116 Z1860 116),(R Z5958 u71 71),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2839,(R Z7116 u71 71),Z2839,Z2839⟩⟩,⟨⟨Z705,Z4156,Z705,Z705⟩,⟨(R u74 Z1350 74),Z5078,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2209,(R Z6348 u128 128),Z2209,Z2209⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7434,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z818,Z4448,Z818,Z818⟩,⟨Z1504,Z5191,Z1504,Z1504⟩,⟨Z2411,(R (R Z6747 u71 71) u128 128),Z2411,Z2411⟩,⟨(R Z3288 u56 56),Z7673,(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩⟩,⟨⟨⟨Z193,Z3639,Z193,Z193⟩,⟨(R u116 Z1033 116),(R Z4765 u8 8),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨Z1646,Z5650,Z1646,Z1646⟩,⟨(R u116 Z2685 116),(R Z7001 u104 104),(R u116 Z2685 116),(R u116 Z2685 116)⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z3876,(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨Z1212,Z4904,Z1212,Z1212⟩,⟨(R u39 (R u37 Z1959 37) 39),(R Z6026 u128 128),(R u39 (R u37 Z1959 37) 39),(R u39 (R u37 Z1959 37) 39)⟩,⟨(R u57 Z2916 57),(R Z7140 u71 71),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z728,Z4244,Z728,Z728⟩,⟨(R u91 Z1384 91),Z5103,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2264 108),Z6494,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z3143 121),(R Z7482 u128 128),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4512,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1521,Z5252,Z1521,Z1521⟩,⟨Z2444,(R Z6805 u128 128),Z2444,Z2444⟩,⟨Z3378,Z7720,Z3378,Z3378⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38556 ok38556)
