import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1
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
private def s39475 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440961) (lf 57349) (lf 57349)) (node (lf 2617548835) (lf 94567664648236) (lf 2617548835) (lf 2617548835)) (node (lf 103916399599773) (lf 135801497763888) (lf 103916399599773) (lf 103916399599773)) (node (lf 1843361) (lf 6051252716781923729434) (lf 1843361) (lf 1843361))) (node (node (lf 1206988890263601156) (lf 3457393) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 101716705222793) (lf 8265096193911231774748) (lf 101716705222793) (lf 101716705222793)) (node (lf 581699) (lf 1112518865097424988) (lf 581699) (lf 581699)) (node (lf 138554371768492) (lf 1062937480237989920) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 10671546515) (lf 878300893853155356) (lf 10671546515) (lf 10671546515)) (node (lf 62125695672361) (lf 1112477078017802248) (lf 62125695672361) (lf 62125695672361)) (node (lf 1008921229322190992) (lf 8707709954294892953608) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 8523849851) (lf 8191291220809935880252) (lf 8523849851) (lf 8523849851))) (node (node (lf 12684894365) (lf 1135014320964337722) (lf 12684894365) (lf 12684894365)) (node (lf 2023591) (lf 114354578415630) (lf 2023591) (lf 2023591)) (node (lf 12839492374438441861204) (lf 8707709956493916209164) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 3383707))) (node (node (node (lf 1335443) (lf 3162443) (lf 1335443) (lf 1335443)) (node (lf 95119098552483) (lf 1135012668878323776) (lf 95119098552483) (lf 95119098552483)) (node (lf 9298023808193998979228) (lf 1112503469786923068) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 125909316706469) (lf 792718201510559770) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 9961593097067773902854) (lf 3187075) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 26941055082509) (lf 6641602572536254922782) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436399685) (lf 738665108095483912) (lf 5436399685) (lf 5436399685)) (node (lf 958547) (lf 8117414159328276348964) (lf 958547) (lf 958547))) (node (node (lf 10805780631) (lf 86868935335966) (lf 10805780631) (lf 10805780631)) (node (lf 106114751766673) (lf 1112511162878771208) (lf 106114751766673) (lf 106114751766673)) (node (lf 14295916741) (lf 693631310173945868) (lf 14295916741) (lf 14295916741)) (node (lf 68727329366109) (lf 1062963868517138502) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 52228882915351) (lf 1026938375871692886) (lf 52228882915351) (lf 52228882915351)) (node (lf 12953526441) (lf 846761396367941658) (lf 12953526441) (lf 12953526441)) (node (lf 53332690034719) (lf 720660604922314766) (lf 53332690034719) (lf 53332690034719)) (lf 3408153))) (node (node (node (lf 11074117765) (lf 3178845) (lf 11074117765) (lf 11074117765)) (node (lf 8412526040113757855876) (lf 6420178592157042720796) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12819325087) (lf 990899682174271556) (lf 12819325087) (lf 12819325087)) (node (lf 1892579) (lf 999883785980395546) (lf 1892579) (lf 1892579))) (node (node (lf 936845490254913676) (lf 107213659177000) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 12684992653) (lf 9297969755648862617644) (lf 12684992653) (lf 12684992653)) (node (lf 1695939) (lf 8117261021547782684680) (lf 1695939) (lf 1695939)) (node (lf 1859795) (lf 8707854084876131860516) (lf 1859795) (lf 1859795))) (node (node (lf 85232590957988797898440714) (lf 878304193461829676) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1482805) (lf 76970511982604) (lf 1482805) (lf 1482805)) (node (lf 14967038163) (lf 7674539165976971395084) (lf 14967038163) (lf 14967038163)) (lf 16980484285)) (node (node (lf 35736342749213) (lf 711654512695427100) (lf 35736342749213) (lf 35736342749213)) (node (lf 9224227824150620029082) (lf 135800424022048) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8265145767599913156766) (lf 882795691481792526) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3195173))) (node (node (node (lf 9740061028098481635332) (lf 3375461) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 26940786647049) (lf 8264916049926136627228) (lf 26940786647049) (lf 26940786647049)) (node (lf 12953575613) (lf 122053777408070) (lf 12953575613) (lf 12953575613)) (node (lf 62129722712109) (lf 7674638256163890004000) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 14295670941) (lf 139651064135806) (lf 14295670941) (lf 14295670941)) (node (lf 34637904994319) (lf 1135030259722092640) (lf 34637904994319) (lf 34637904994319)) (node (lf 5436465223) (lf 7674584199774221926408) (lf 5436465223) (lf 5436465223)) (node (lf 16980549845) (lf 1062946276331012144) (lf 16980549845) (lf 16980549845))) (node (node (lf 33537319477261) (lf 107214061633582) (lf 33537319477261) (lf 33537319477261)) (node (lf 466967) (lf 135800021008398) (lf 466967) (lf 466967)) (node (lf 14967087323) (lf 738667309400621068) (lf 14967087323) (lf 14967087323)) (lf 17114816735)) (node (node (lf 88521223381137) (lf 1026907586123563038) (lf 88521223381137) (lf 88521223381137)) (node (lf 33538661785629) (lf 98417297113124) (lf 33538661785629) (lf 33538661785629)) (node (lf 15101321437) (lf 999902477677985806) (lf 15101321437) (lf 15101321437)) (lf 3391797)))) (node (node (node (node (lf 286727) (lf 3195205) (lf 286727) (lf 286727)) (node (lf 1368227) (lf 95667176210478) (lf 1368227) (lf 1368227)) (node (lf 139101174472885) (lf 990888681219186736) (lf 139101174472885) (lf 139101174472885)) (node (lf 15504023779) (lf 720660607472500762) (lf 15504023779) (lf 15504023779))) (node (node (lf 95118293082253) (lf 3391859) (lf 95118293082253) (lf 95118293082253)) (node (lf 6789194545579406164104) (lf 9371909845535072895004) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1728707) (lf 5903588682303826657288) (lf 1728707) (lf 1728707)) (node (lf 17114652847) (lf 8191345248612301635616) (lf 17114652847) (lf 17114652847))) (node (node (lf 14429642887) (lf 1008892084880637963) (lf 14429642887) (lf 14429642887)) (node (lf 11216124826914795126824) (lf 846751500763291656) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 123159329734800) (lf 8191237149027105013768) (lf 123159329734800) (lf 123159329734800)) (node (lf 8523833403) (lf 936856480001867844) (lf 8523833403) (lf 8523833403))) (node (node (lf 121508719763613) (lf 1026927930309902400) (lf 121508719763613) (lf 121508719763613)) (node (lf 4362543157) (lf 120952453488654) (lf 4362543157) (lf 4362543157)) (node (lf 12839492374438441811996) (lf 8191237151226128269324) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 3195149))) (node (node (node (lf 1089541) (lf 3342667) (lf 1089541) (lf 1089541)) (node (lf 95119098552453) (lf 123154966970464) (lf 95119098552453) (lf 95119098552453)) (node (lf 4362592287) (lf 999902477677985843) (lf 4362592287) (lf 4362592287)) (node (lf 16443547845) (lf 7231970438291049119770) (lf 16443547845) (lf 16443547845))) (node (node (lf 97316510998665) (lf 3416479) (lf 97316510998665) (lf 97316510998665)) (node (lf 59926672416781) (lf 774706005379743774) (lf 59926672416781) (lf 59926672416781)) (node (lf 180324605132808) (lf 74771488423944) (lf 180324605132808) (lf 180324605132808)) (node (lf 1007667) (lf 7674728330355460833316) (lf 1007667) (lf 1007667))) (node (node (lf 1319065) (lf 878296496611885096) (lf 1319065) (lf 1319065)) (node (lf 864788446912544912) (lf 135799081385996) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14832804037) (lf 846753699786244108) (lf 14832804037) (lf 14832804037)) (node (lf 14020088513050675216444) (lf 8191345275000580702288) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 105014166282395) (lf 123158389522528) (lf 105014166282395) (lf 105014166282395)) (node (lf 1531963) (lf 84667093377050) (lf 1531963) (lf 1531963)) (node (lf 52232909938719) (lf 882790193923571726) (lf 52232909938719) (lf 52232909938719)) (lf 3162395))) (node (node (node (lf 13221798021) (lf 3293533) (lf 13221798021) (lf 13221798021)) (node (lf 6912598055) (lf 8264852999531353325596) (lf 6912598055) (lf 6912598055)) (node (lf 17114325151) (lf 1112511166905303108) (lf 17114325151) (lf 17114325151)) (node (lf 1884388) (lf 8707800036183045177370) (lf 1884388) (lf 1884388))) (node (node (lf 1812127763) (lf 107214867136570) (lf 1812127763) (lf 1812127763)) (node (lf 97318390243469) (lf 1008900882047959084) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027432133) (lf 6493974564656153624584) (lf 14027432133) (lf 14027432133)) (node (lf 2007157) (lf 7674692308155511570480) (lf 2007157) (lf 2007157))) (node (node (lf 837756402579759250) (lf 1008913530458210348) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11363716797751741530148) (lf 936825693676134412) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 15101255833) (lf 6051252709085342334988) (lf 15101255833) (lf 15101255833)) (lf 139104664395965)) (node (node (lf 53328528777241) (lf 864776900026302492) (lf 53328528777241) (lf 53328528777241)) (node (lf 35738222026781) (lf 990879885126164512) (lf 35738222026781) (lf 35738222026781)) (node (lf 9371950412022486253726) (lf 999889283538255886) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3424553))) (node (node (node (lf 92919001391241) (lf 3424615) (lf 92919001391241) (lf 92919001391241)) (node (lf 97318121824421) (lf 7895990175650529263644) (lf 97318121824421) (lf 97318121824421)) (node (lf 106115557171377) (lf 990906273405468723) (lf 106115557171377) (lf 106115557171377)) (node (lf 68727060930661) (lf 846764695573987360) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 954862087519273106) (lf 878300893584719896) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 12819243183) (lf 135803645329459) (lf 12819243183) (lf 12819243183)) (node (lf 5302181903) (lf 6936768480020026228744) (lf 5302181903) (lf 5302181903)) (node (lf 16443416757) (lf 8191345257408394657840) (lf 16443416757) (lf 16443416757))) (node (node (lf 10478164998020239958042) (lf 954870335466537012) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 93696104730989123072213014) (lf 98417296834574) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14967070931) (lf 8707601870102859120652) (lf 14967070931) (lf 14967070931)) (lf 17114603713)) (node (node (lf 123708011454621) (lf 774711504548495400) (lf 123708011454621) (lf 123708011454621)) (node (lf 95509714830349899919687724) (lf 1112503468176310308) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 15101321377) (lf 990899676335603726) (lf 15101321377) (lf 15101321377)) (lf 3424567)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342661) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528357437477) (lf 98965711093812) (lf 55528357437477) (lf 55528357437477)) (node (lf 103915996946589) (lf 882808893070671932) (lf 103915996946589) (lf 103915996946589)) (node (lf 55531981545509) (lf 8707583863400931000346) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 774704907479523460) (lf 3252619) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12550791331) (lf 1026906485001322524) (lf 12550791331) (lf 12550791331)) (node (lf 11953940565910645915652) (lf 7231754255613330292744) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 17047339182) (lf 7231916400593078714404) (lf 17047339182) (lf 17047339182))) (node (node (lf 1261038684137005078) (lf 107212853674012) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 97318524526761) (lf 98415418064904) (lf 97318524526761) (lf 97318524526761)) (node (lf 14698586323) (lf 999873890375745544) (lf 14698586323) (lf 14698586323)) (node (lf 16980598971) (lf 8117504248913009967172) (lf 16980598971) (lf 16980598971))) (node (node (lf 121508719730829) (lf 1135014321366990912) (lf 121508719730829) (lf 121508719730829)) (node (lf 4362543129) (lf 122057803939854) (lf 4362543129) (lf 4362543129)) (node (lf 139103053717661) (lf 999876089399001100) (lf 139103053717661) (lf 139103053717661)) (lf 3326221))) (node (node (node (lf 2483134469) (lf 3260753) (lf 2483134469) (lf 2483134469)) (node (lf 125906229502117) (lf 1135032460087623780) (lf 125906229502117) (lf 125906229502117)) (node (lf 4228243487) (lf 107764152582212) (lf 4228243487) (lf 4228243487)) (node (lf 130307497435301) (lf 8707709964190497603610) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 114910844559501) (lf 3383707) (lf 114910844559501) (lf 114910844559501)) (node (lf 59927477723149) (lf 774711502401011752) (lf 59927477723149) (lf 59927477723149)) (node (lf 745551) (lf 1062924286097997832) (lf 745551) (lf 745551)) (node (lf 2056437) (lf 936838887815823396) (lf 2056437) (lf 2056437))) (node (node (lf 101715631349897) (lf 878307491728326696) (lf 101715631349897) (lf 101715631349897)) (node (lf 434227) (lf 1112477078286237708) (lf 434227) (lf 434227)) (node (lf 1745093) (lf 990868890009583628) (lf 1745093) (lf 1745093)) (lf 16980599005)) (node (node (lf 122606218076311) (lf 125357412778084) (lf 122606218076311) (lf 122606218076311)) (node (lf 105016045559963) (lf 990876586591281178) (lf 105016045559963) (lf 105016045559963)) (node (lf 105785658228184424664121374) (lf 846764694902669326) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3326235))) (node (node (node (lf 1543626759) (lf 3277151) (lf 1543626759) (lf 1543626759)) (node (lf 11745419427) (lf 9371657643955939688476) (lf 11745419427) (lf 11745419427)) (node (lf 35738222010401) (lf 114361222430790) (lf 35738222010401) (lf 35738222010401)) (node (lf 1884328) (lf 6936714450018637217824) (lf 1884328) (lf 1884328))) (node (node (lf 1728659) (lf 123158389719136) (lf 1728659) (lf 1728659)) (node (lf 130304007577741) (lf 7084387492795500675124) (lf 130304007577741) (lf 130304007577741)) (node (lf 14832738501) (lf 7674566185375712411656) (lf 14832738501) (lf 14832738501)) (node (lf 8121131061) (lf 882802288686039088) (lf 8121131061) (lf 8121131061))) (node (node (lf 981886983952621714) (lf 1135014320024813612) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12416622757) (lf 990890333708189708) (lf 12416622757) (lf 12416622757)) (node (lf 123159665344664) (lf 720652910891106316) (lf 123159665344664) (lf 123159665344664)) (lf 1720444884832141374)) (node (node (lf 10625756950164884652056) (lf 85771571626012) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 68723570860085) (lf 1112518861070893088) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332689952801) (lf 96761721257998) (lf 53332689952801) (lf 53332689952801)) (lf 3408175))) (node (node (node (lf 756688309476966532) (lf 3178861) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 11879653543) (lf 6862999529118679597084) (lf 11879653543) (lf 11879653543)) (node (lf 12953559217) (lf 999913478498795600) (lf 12953559217) (lf 12953559217)) (node (lf 13429734148749317144620) (lf 882793492593016864) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 1237015) (lf 1026927927625547800) (lf 1237015) (lf 1237015)) (node (lf 1433767) (lf 74770213355528) (lf 1433767) (lf 1433767)) (node (lf 1827023) (lf 8117360100739585015816) (lf 1827023) (lf 1827023)) (node (lf 974935) (lf 8117450201319434911804) (lf 974935) (lf 974935))) (node (node (lf 121506840682651) (lf 107214464221236) (lf 121506840682651) (lf 121506840682651)) (node (lf 2023609) (lf 103358119960590) (lf 2023609) (lf 2023609)) (node (lf 16846119067) (lf 7674638245168773726220) (lf 16846119067) (lf 16846119067)) (lf 139654889996480)) (node (node (lf 123708011454609) (lf 92368641327144) (lf 123708011454609) (lf 123708011454609)) (node (lf 95509714830349899516968988) (lf 1062947929356861476) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 15101305041) (lf 120952453644302) (lf 15101305041) (lf 15101305041)) (lf 3522875)))) (node (node (node (node (lf 1597573) (lf 3293511) (lf 1597573) (lf 1597573)) (node (lf 88255274414894044227608610) (lf 102264245977146) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 7084401006900703232156) (lf 135802303070268) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15906676963) (lf 8191093043734633545754) (lf 15906676963) (lf 15906676963))) (node (node (lf 918828892453707908) (lf 3449251) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12483657890) (lf 1144000075715706908) (lf 12483657890) (lf 12483657890)) (node (lf 1026937276495052932) (lf 8190984947447971807240) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 202317723697200) (lf 8707655926492527198244) (lf 202317723697200) (lf 202317723697200))) (node (node (lf 10805780631) (lf 878297595452440606) (lf 10805780631) (lf 10805780631)) (node (lf 97318524493969) (lf 936847137911209992) (lf 97318524493969) (lf 97318524493969)) (node (lf 64327672045637) (lf 8707800026287440527368) (lf 64327672045637) (lf 64327672045637)) (node (lf 1144052860663316666) (lf 8707854102468317904964) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 52229017165851) (lf 116561319690324) (lf 52229017165851) (lf 52229017165851)) (node (lf 8120639513) (lf 806232304564568090) (lf 8120639513) (lf 8120639513)) (node (lf 9298167940976811278492) (lf 8707800028486463782924) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 3260687))) (node (node (node (lf 1122437) (lf 3391829) (lf 1122437) (lf 1122437)) (node (lf 8412526040113757855906) (lf 6346382606463792283672) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12953575599) (lf 936856486645727300) (lf 12953575599) (lf 12953575599)) (node (lf 1612353544697692230) (lf 8191237158922709663770) (lf 1612353544697692230) (lf 1612353544697692230))) (node (node (lf 114910844690577) (lf 3539327) (lf 114910844690577) (lf 114910844690577)) (node (lf 15906250925) (lf 1134999473396514856) (lf 15906250925) (lf 15906250925)) (node (lf 12175328519692063621130) (lf 6936669400828223897608) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 2056439) (lf 8117504231320823922724) (lf 2056439) (lf 2056439))) (node (node (lf 1269787) (lf 107213658980392) (lf 1269787) (lf 1269787)) (node (lf 1482931) (lf 846775145632071692) (lf 1482931) (lf 1482931)) (node (lf 1761367) (lf 6051225687487578062860) (lf 1761367) (lf 1761367)) (lf 16980549869)) (node (node (lf 999903581619609754) (lf 138551552344176) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 138001394393243) (lf 882803943993278496) (lf 138001394393243) (lf 138001394393243)) (node (lf 140202699612375) (lf 990879885126008846) (lf 140202699612375) (lf 140202699612375)) (lf 3277089))) (node (node (node (lf 11208302727) (lf 3408225) (lf 11208302727) (lf 11208302727)) (node (lf 8486285992611741450374) (lf 756690506821730332) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 11806208975238779502624) (lf 120954265763910) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 1630370142566047842) (lf 8707601881097975398432) (lf 1630370142566047842) (lf 1630370142566047842))) (node (node (lf 12147990681) (lf 9664593987) (lf 12147990681) (lf 12147990681)) (node (lf 130304812884109) (lf 1008905280094470196) (lf 130304812884109) (lf 130304812884109)) (node (lf 14832738445) (lf 6493992579054663139336) (lf 14832738445) (lf 14832738445)) (node (lf 7852564565) (lf 8707746005082144538672) (lf 7852564565) (lf 7852564565))) (node (node (lf 51129505521691) (lf 954870335063883822) (lf 51129505521691) (lf 51129505521691)) (node (lf 16443154597) (lf 1062947927746248716) (lf 16443154597) (lf 16443154597)) (node (lf 1794139) (lf 8707583855704349605900) (lf 1794139) (lf 1794139)) (lf 17114816735)) (node (node (lf 106113677910173) (lf 810734804009386014) (lf 106113677910173) (lf 106113677910173)) (node (lf 35738221977629) (lf 846775147242684452) (lf 35738221977629) (lf 35738221977629)) (node (lf 1585320401457250336) (lf 882808885621522446) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3244337))) (node (node (node (lf 122891) (lf 3309933) (lf 122891) (lf 122891)) (node (lf 11879653541) (lf 837755300651417628) (lf 11879653541) (lf 11879653541)) (node (lf 12953526433) (lf 1062963869255565392) (lf 12953526433) (lf 12953526433)) (node (lf 139104127590605) (lf 8707745996286051516448) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10268893331) (lf 1144021517937393688) (lf 10268893331) (lf 10268893331)) (node (lf 35737416622121) (lf 693629117391912968) (lf 35737416622121) (lf 35737416622121)) (node (lf 1513271053890756686) (lf 846751501434454024) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 206716307161204) (lf 990895278289109052) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 103914386186381) (lf 954870335869190202) (lf 103914386186381) (lf 103914386186381)) (node (lf 1564839) (lf 135802839924750) (lf 1564839) (lf 1564839)) (node (lf 68725987057749) (lf 846753700457709580) (lf 68725987057749) (lf 68725987057749)) (lf 3162371)) (node (node (lf 8265006124671624773776) (lf 954857688666898476) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 139101174472891) (lf 1112496871911751728) (lf 139101174472891) (lf 139101174472891)) (node (lf 123709890896033) (lf 999913472794427406) (lf 123709890896033) (lf 123709890896033)) (lf 3326269))))) (node (node (node (node (node (lf 155653) (lf 3522881) (lf 155653) (lf 155653)) (node (lf 11208532131) (lf 1135001673762045996) (lf 11208532131) (lf 11208532131)) (node (lf 139100906021021) (lf 936845484885434416) (lf 139100906021021) (lf 139100906021021)) (node (lf 15101206689) (lf 6493974574551758274586) (lf 15101206689) (lf 15101206689))) (node (node (lf 1206988891270258698) (lf 3482023) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 12416589993) (lf 8412670146501176623132) (lf 12416589993) (lf 12416589993)) (node (lf 680003) (lf 1112518865231642718) (lf 680003) (lf 680003)) (node (lf 130307430383788) (lf 8117504229121800667168) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 14429642899) (lf 878304192388087836) (lf 14429642899) (lf 14429642899)) (node (lf 62126769446957) (lf 738665109102297096) (lf 62126769446957) (lf 62126769446957)) (node (lf 114912791199888) (lf 882780298453483528) (lf 114912791199888) (lf 114912791199888)) (node (lf 8389615723) (lf 8707800054874742849596) (lf 8389615723) (lf 8389615723))) (node (node (lf 14832378013) (lf 1144021520219095098) (lf 14832378013) (lf 14832378013)) (node (lf 2023575) (lf 114361222430734) (lf 2023575) (lf 2023575)) (node (lf 12839366271999406669852) (lf 882782497476739084) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3211529))) (node (node (node (lf 1597587) (lf 3195211) (lf 1597587) (lf 1597587)) (node (lf 99517145063587) (lf 116557897138260) (lf 99517145063587) (lf 99517145063587)) (node (lf 1564735) (lf 990895278289027123) (lf 1564735) (lf 1564735)) (node (lf 16443613413) (lf 7674638252865355120666) (lf 16443613413) (lf 16443613413))) (node (node (lf 9961593105863866925062) (lf 3219847) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 59926672416805) (lf 8264916051025648255006) (lf 59926672416805) (lf 59926672416805)) (node (lf 4765294601) (lf 792708304429236232) (lf 4765294601) (lf 4765294601)) (node (lf 958515) (lf 8191201135623248773156) (lf 958515) (lf 958515))) (node (node (lf 10268893321) (lf 107212987826206) (lf 10268893321) (lf 10268893321)) (node (lf 106114751733905) (lf 1062947927477813256) (lf 106114751733905) (lf 106114751733905)) (node (lf 1745107) (lf 720652908340822028) (lf 1745107) (lf 1745107)) (node (lf 68726792364093) (lf 999920069864292422) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 52228882915343) (lf 1135024766928781398) (lf 52228882915343) (lf 52228882915343)) (node (lf 12953526425) (lf 846775146571595802) (lf 12953526425) (lf 12953526425)) (node (lf 69825498701911) (lf 738675003700232206) (lf 69825498701911) (lf 69825498701911)) (lf 3424537))) (node (node (node (lf 13221601413) (lf 3195229) (lf 13221601413) (lf 13221601413)) (node (lf 3154452519) (lf 6862900449926877265948) (lf 3154452519) (lf 3154452519)) (node (lf 17114325179) (lf 990899678147739716) (lf 17114325179) (lf 17114325179)) (node (lf 15504007335) (lf 1062934181703106586) (lf 15504007335) (lf 15504007335))) (node (node (lf 936845490254913672) (lf 107213927612460) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 15906349229) (lf 7084387488397454164012) (lf 15906349229) (lf 15906349229)) (node (lf 1794255) (lf 8191047997842755108872) (lf 1794255) (lf 1794255)) (node (lf 1859763) (lf 8707863092075386617892) (lf 1859763) (lf 1859763))) (node (node (lf 85232590957989897410068490) (lf 878307491996762156) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 33538930286629) (lf 98415686500364) (lf 33538930286629) (lf 33538930286629)) (node (lf 14967038103) (lf 8117261023746805940236) (lf 14967038103) (lf 14967038103)) (lf 16980353213)) (node (node (lf 35736342749209) (lf 774704907478728732) (lf 35736342749209) (lf 35736342749209)) (node (lf 1548349) (lf 936836688792412192) (lf 1548349) (lf 1548349)) (node (lf 9371954918371161194654) (lf 90164651393038) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3227941))) (node (node (node (lf 84122371432583) (lf 3391845) (lf 84122371432583) (lf 84122371432583)) (node (lf 10920724719606218145828) (lf 774704905331245084) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 106115691323553) (lf 135804584968262) (lf 106115691323553) (lf 106115691323553)) (node (lf 68726792478821) (lf 8117360113933724549152) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 14295670917) (lf 878287699444989976) (lf 14295670917) (lf 14295670917)) (node (lf 1360121175547961382) (lf 16576307214) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 6376005711) (lf 8117306057544056471560) (lf 6376005711) (lf 6376005711)) (node (lf 16980549813) (lf 8117504237917893689392) (lf 16980549813) (lf 16980549813))) (node (node (lf 51129505521677) (lf 1135014320159031342) (lf 51129505521677) (lf 51129505521677)) (node (lf 516147) (lf 87964353036302) (lf 516147) (lf 516147)) (node (lf 14832853203) (lf 7674584201973245181964) (lf 14832853203) (lf 14832853203)) (lf 17114587327)) (node (node (lf 106113677893785) (lf 86871083188254) (lf 106113677893785) (lf 106113677893785)) (node (lf 68723570810925) (lf 135800692457508) (lf 68723570810925) (lf 68723570810925)) (node (lf 123710025212065) (lf 1062952873400696846) (lf 123710025212065) (lf 123710025212065)) (lf 3506485)))) (node (node (node (node (lf 548871) (lf 3227973) (lf 548871) (lf 548871)) (node (lf 1859747) (lf 864790094165835828) (lf 1859747) (lf 1859747)) (node (lf 106115557073053) (lf 990890336124108848) (lf 106115557073053) (lf 106115557073053)) (node (lf 15369789603) (lf 7674566195271317061658) (lf 15369789603) (lf 15369789603))) (node (node (lf 112710479126669) (lf 3424627) (lf 112710479126669) (lf 112710479126669)) (node (lf 11745468579) (lf 1008892085954936860) (lf 11745468579) (lf 11745468579)) (node (lf 1859779) (lf 6051162634893771505672) (lf 1859779) (lf 1859779)) (node (lf 17047535822) (lf 8707854082677108604960) (lf 17047535822) (lf 17047535822))) (node (node (lf 7895918115861830975622) (lf 1008913529384468508) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11216124835161333678124) (lf 882803942382665736) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1728595) (lf 8707745983091911983112) (lf 1728595) (lf 1728595)) (node (lf 8255266875) (lf 990899676335620164) (lf 8255266875) (lf 8255266875))) (node (node (lf 12684861581) (lf 105560633008192) (lf 12684861581) (lf 12684861581)) (node (lf 3825639449) (lf 120958292295694) (lf 3825639449) (lf 3825639449)) (node (lf 139103053766869) (lf 8707745985290935238668) (lf 139103053766869) (lf 139103053766869)) (lf 3244301))) (node (node (node (lf 872488965) (lf 3178833) (lf 872488965) (lf 872488965)) (node (lf 125905692598437) (lf 1144037460319125600) (lf 125905692598437) (lf 125905692598437)) (node (lf 8523358271) (lf 999902483382517820) (lf 8523358271) (lf 8523358271)) (node (lf 16443547813) (lf 846761397039104026) (lf 16443547813) (lf 16443547813))) (node (node (lf 114908697043081) (lf 3441021) (lf 114908697043081) (lf 114908697043081)) (node (lf 33538124849165) (lf 9297933719155262193694) (lf 33538124849165) (lf 33538124849165)) (node (lf 180325276237832) (lf 936823494652575752) (lf 180325276237832) (lf 180325276237832)) (node (lf 811059) (lf 8117450188125295378468) (lf 811059) (lf 811059))) (node (node (lf 12416393353) (lf 878297596123529256) (lf 12416393353) (lf 12416393353)) (node (lf 864788446912512144) (lf 806229005090111500) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 16443482325) (lf 882782497342078988) (lf 16443482325) (lf 16443482325)) (node (lf 14020088513050138345532) (lf 8707854109065387671632) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 122606352326811) (lf 1135030259721961483) (lf 122606352326811) (lf 122606352326811)) (node (lf 11585104751533025091634) (lf 98416626024474) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 69825364418591) (lf 84667093172238) (lf 69825364418591) (lf 69825364418591)) (lf 3195163))) (node (node (node (lf 1105927) (lf 3342685) (lf 1105927) (lf 1105927)) (node (lf 11342766243) (lf 711654510547943452) (lf 11342766243) (lf 11342766243)) (node (lf 9371810785588751483038) (lf 1062957276212330564) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15436906664) (lf 8191345245313766752282) (lf 15436906664) (lf 15436906664))) (node (node (lf 5570256915) (lf 107215269789760) (lf 5570256915) (lf 5570256915)) (node (lf 130304007577765) (lf 9298167914032467279916) (lf 130304007577765) (lf 130304007577765)) (node (lf 14832771277) (lf 6936696422425988169736) (lf 14832771277) (lf 14832771277)) (node (lf 8389599349) (lf 8117414165925346115632) (lf 8389599349) (lf 8389599349))) (node (node (lf 981871590655615122) (lf 1026927928967725100) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11363716799950764785700) (lf 936847138179645452) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 15101239449) (lf 6493974566855176880140) (lf 15101239449) (lf 15101239449)) (lf 139104127525053)) (node (node (lf 53330676293661) (lf 954848892573876252) (lf 53330676293661) (lf 53330676293661)) (node (lf 68723839311931) (lf 1112510064977739808) (lf 68723839311931) (lf 68723839311931)) (node (lf 1843297) (lf 1062939679260966926) (lf 1843297) (lf 1843297)) (lf 3457321))) (node (node (node (lf 6198790635083801870468) (lf 3457383) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 92919941079177) (lf 8412499009715336232988) (lf 92919941079177) (lf 92919941079177)) (node (lf 106115557171361) (lf 990906279244038224) (lf 106115557171361) (lf 106115557171361)) (node (lf 62129722662957) (lf 7674692299359418548256) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 954862087250788484) (lf 878307490654584856) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 1450159) (lf 630578718045208584) (lf 1450159) (lf 1450159)) (node (lf 6375989263) (lf 7231916385199915925512) (lf 6375989263) (lf 6375989263)) (node (lf 991351) (lf 8707854091473201627184) (lf 991351) (lf 991351))) (node (node (lf 10805813403) (lf 1008913530995081268) (lf 10805813403) (lf 10805813403)) (node (lf 1515699) (lf 135800692178958) (lf 1515699) (lf 1515699)) (node (lf 16846151899) (lf 6936768482219049484300) (lf 16846151899) (lf 16846151899)) (lf 16980385985)) (node (node (lf 106113677861009) (lf 783718703803252776) (lf 106113677861009) (lf 106113677861009)) (node (lf 95509714830349899919687708) (lf 990882084149420068) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 15101321425) (lf 999906875724562446) (lf 15101321425) (lf 15101321425)) (lf 3473719)))) (node (node (node (node (lf 1106053) (lf 3162439) (lf 1106053) (lf 1106053)) (node (lf 55528894308389) (lf 864793392700719162) (lf 55528894308389) (lf 55528894308389)) (node (lf 139100905971885) (lf 1112496872717058108) (lf 139100905971885) (lf 139100905971885)) (node (lf 59930162274341) (lf 7231862351899992031258) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 918820095555379332) (lf 3375481) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 102266259734690) (lf 9298185919634883772444) (lf 102266259734690) (lf 102266259734690)) (node (lf 125908377247941) (lf 630578719320277000) (lf 125908377247941) (lf 125908377247941)) (node (lf 139653413453998) (lf 792723699068698660) (lf 139653413453998) (lf 139653413453998))) (node (node (lf 1261038683667218440) (lf 1135014318951071772) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 106114751783085) (lf 74774777217032) (lf 106114751783085) (lf 106114751783085)) (node (lf 8043744303020015894674) (lf 1062924286098456584) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 17114816731) (lf 8191291225207982391364) (lf 17114816731) (lf 17114816731))) (node (node (lf 8117414157133615939724) (lf 1144021520621748288) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8120705081) (lf 129754385448974) (lf 8120705081) (lf 8120705081)) (node (lf 9298167940976811344076) (lf 1062926485121712140) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 3162383))) (node (node (node (lf 4630618117) (lf 3293521) (lf 4630618117) (lf 4630618117)) (node (lf 125905692565637) (lf 9664659568) (lf 125905692565637) (lf 125905692565637)) (node (lf 8523341871) (lf 107760126050372) (lf 8523341871) (lf 8523341871)) (node (lf 134705543946405) (lf 882790194058133530) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 97317584773257) (lf 3408255) (lf 97317584773257) (lf 97317584773257)) (node (lf 11879686309) (lf 810740299420041256) (lf 11879686309) (lf 11879686309)) (node (lf 876623) (lf 5903651732698609958920) (lf 876623) (lf 876623)) (node (lf 2007267) (lf 990882084149575716) (lf 2007267) (lf 2007267))) (node (node (lf 10805780617) (lf 954870334661230632) (lf 10805780617) (lf 10805780617)) (node (lf 483379) (lf 806234502648332300) (lf 483379) (lf 483379)) (node (lf 2007253) (lf 999876089398542348) (lf 2007253) (lf 2007253)) (lf 16980598973)) (node (node (lf 122608365592731) (lf 1135032463510175844) (lf 122608365592731) (lf 122608365592731)) (node (lf 138001528627387) (lf 806241101060374560) (lf 138001528627387) (lf 138001528627387)) (node (lf 140202833862871) (lf 882793492458504206) (lf 140202833862871) (lf 140202833862871)) (lf 3490077))) (node (node (node (lf 2617368583) (lf 3318163) (lf 2617368583) (lf 2617368583)) (node (lf 15503515811) (lf 6420223628153316507676) (lf 15503515811) (lf 15503515811)) (node (lf 35738221944865) (lf 135803645329478) (lf 35738221944865) (lf 35738221944865)) (node (lf 1867944) (lf 7231862355198526914592) (lf 1867944) (lf 1867944))) (node (node (lf 10403111059) (lf 125357412974692) (lf 10403111059) (lf 10403111059)) (node (lf 103915460010125) (lf 9297996781644673400884) (lf 103915460010125) (lf 103915460010125)) (node (lf 15906480325) (lf 8117288043145546956808) (lf 15906480325) (lf 15906480325)) (node (lf 8389566565) (lf 7674728336952530599984) (lf 8389566565) (lf 8389566565))) (node (node (lf 1286173) (lf 1144021519279570988) (lf 1286173) (lf 1286173)) (node (lf 16443187381) (lf 1112510063635562508) (lf 16443187381) (lf 16443187381)) (node (lf 14363033752) (lf 7674566187574735667212) (lf 14363033752) (lf 14363033752)) (lf 1720444884563509310)) (node (node (lf 10625756967207516225564) (lf 1144000076923781148) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 68723570860077) (lf 792723697793630244) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332555735073) (lf 936845484885409806) (lf 53332555735073) (lf 53332555735073)) (lf 3440943))) (node (node (node (lf 756688309946753158) (lf 3195245) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 11342766217) (lf 8264952078723155656732) (lf 11342766217) (lf 11342766217)) (node (lf 12953559201) (lf 1112511167710609488) (lf 12953559201) (lf 12953559201)) (node (lf 13429788193594314407980) (lf 7674728328156437577760) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 2080579607) (lf 107212585173016) (lf 2080579607) (lf 2080579607)) (node (lf 1564847) (lf 98415417606152) (lf 1564847) (lf 1564847)) (node (lf 1712209) (lf 8191147077034557440008) (lf 1712209) (lf 1712209)) (node (lf 2089207) (lf 8191237177614407335996) (lf 2089207) (lf 2089207))) (node (node (lf 10537361549) (lf 107214464286772) (lf 10537361549) (lf 10537361549)) (node (lf 1564851) (lf 103366105989134) (lf 1564851) (lf 1564851)) (node (lf 9224371956933029675162) (lf 8117360102938608271372) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 139654889996480)) (node (node (lf 7084274890716363292816) (lf 810742500590780460) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 106115557187765) (lf 1112518861339328548) (lf 106115557187765) (lf 106115557187765)) (node (lf 1843421) (lf 122052099489806) (lf 1843421) (lf 1843421)) (lf 3195197)))) (node (node (node (node (lf 1204359) (lf 3375433) (lf 1204359) (lf 1204359)) (node (lf 88255274378863047984037892) (lf 1008911879311720512) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 9298023808194401697964) (lf 936852081955274803) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15369789637) (lf 8707601877799440515098) (lf 15369789637) (lf 15369789637))) (node (node (lf 43433863536647) (lf 3473785) (lf 43433863536647) (lf 43433863536647)) (node (lf 12483674274) (lf 1134992876326813724) (lf 12483674274) (lf 12483674274)) (node (lf 8412670172895966150788) (lf 8707493781512778776584) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 202317723467824) (lf 7231970443788607258660) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 10268893321) (lf 954870333990141982) (lf 10268893321) (lf 10268893321)) (node (lf 106114751783057) (lf 1112503466297262088) (lf 106114751783057) (lf 106114751783057)) (node (lf 1531287651155091538) (lf 8191345235418162102280) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 2072701) (lf 8707863109667572662340) (lf 2072701) (lf 2072701))) (node (node (lf 18144022421519) (lf 116561319755860) (lf 18144022421519) (lf 18144022421519)) (node (lf 12953526453) (lf 1112477079225761818) (lf 12953526453) (lf 12953526453)) (node (lf 9298154428528259072156) (lf 8191345237617185357836) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3293455))) (node (node (node (lf 11074084997) (lf 3490133) (lf 11074084997) (lf 11074084997)) (node (lf 8412490009117514285188) (lf 756688308335345688) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953575583) (lf 936856482619195460) (lf 12953575583) (lf 12953575583)) (node (lf 1612353544697692198) (lf 8707745992987516633114) (lf 1612353544697692198) (lf 1612353544697692198))) (node (node (lf 792721505079361672) (lf 107212585435160) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 12684992677) (lf 6862999537914772619308) (lf 12684992677) (lf 12684992677)) (node (lf 1695949) (lf 7231817306008113594376) (lf 1695949) (lf 1695949)) (node (lf 2023651) (lf 8191291207615796346916) (lf 2023651) (lf 2023651))) (node (node (lf 85231410240267290920763402) (lf 1135014319756378152) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1532083) (lf 1112492471449255948) (lf 1532083) (lf 1532083)) (node (lf 52232641470535) (lf 6936669403027247153164) (lf 52232641470535) (lf 52232641470535)) (lf 16980549853)) (node (node (lf 999903581619609750) (lf 138551552344184) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 12819325083) (lf 1112496870838009888) (lf 12819325083) (lf 12819325083)) (node (lf 140202699612319) (lf 1062937480237678606) (lf 140202699612319) (lf 140202699612319)) (lf 3293473))) (node (node (node (lf 91269532549255) (lf 3440993) (lf 91269532549255) (lf 91269532549255)) (node (lf 1384489) (lf 756690507358601244) (lf 1384489) (lf 1384489)) (node (lf 11806208975238511067168) (lf 135804450734150) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 1941613) (lf 6936768493214165762080) (lf 1941613) (lf 1941613))) (node (node (lf 14295474329) (lf 13087408240) (lf 14295474329) (lf 14295474329)) (node (lf 8707709976289488437388) (lf 8412580091001303466042) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15906480269) (lf 6936714436824497684488) (lf 15906480269) (lf 15906480269)) (node (lf 7852564533) (lf 936845484885590064) (lf 7852564533) (lf 7852564533))) (node (node (lf 33537051025421) (lf 963877534318641198) (lf 33537051025421) (lf 33537051025421)) (node (lf 9002857885867424759972) (lf 1112518859728715788) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6376104027) (lf 6493992581253686394892) (lf 6376104027) (lf 6376104027)) (lf 2089183)) (node (node (lf 88521357598865) (lf 954849992085504030) (lf 88521357598865) (lf 88521357598865)) (node (lf 68723839311925) (lf 882803944261713956) (lf 68723839311925) (lf 68723839311925)) (node (lf 1585320401323032608) (lf 103358791122958) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3309873))) (node (node (node (lf 221195) (lf 3342701) (lf 221195) (lf 221195)) (node (lf 101716168319113) (lf 9297996768450533867548) (lf 101716168319113) (lf 101716168319113)) (node (lf 12953460897) (lf 1112518864292118608) (lf 12953460897) (lf 12953460897)) (node (lf 139104127590573) (lf 936836688792567840) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10671562903) (lf 878288799225069596) (lf 10671562903) (lf 10671562903)) (node (lf 62125695688745) (lf 1112473779482869768) (lf 62125695688745) (lf 62125695688745)) (node (lf 123709085573265) (lf 7674692286165279014920) (lf 123709085573265) (lf 123709085573265)) (node (lf 1693419988264583224) (lf 999902477678067772) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 121506572230797) (lf 1026927929907249210) (lf 121506572230797) (lf 121506572230797)) (node (lf 1564823) (lf 4698038286) (lf 1564823) (lf 1564823)) (node (lf 53332555767837) (lf 7674692288364302270476) (lf 53332555767837) (lf 53332555767837)) (lf 3227907)) (node (node (lf 8265006124671624741008) (lf 1008900884195442732) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 103916399665325) (lf 96761721282608) (lf 103916399665325) (lf 103916399665325)) (node (lf 15101304993) (lf 1062963868517138446) (lf 15101304993) (lf 15101304993)) (lf 3350935))))) (node (node (node (node (node (lf 286725) (lf 3547567) (lf 286725) (lf 286725)) (node (lf 1351843) (lf 1144008873016803372) (lf 1351843) (lf 1351843)) (node (lf 106115557138605) (lf 936847140595564592) (lf 106115557138605) (lf 106115557138605)) (node (lf 6913040483) (lf 6936696432321592819738) (lf 6913040483) (lf 6913040483))) (node (node (lf 9887652997285959254020) (lf 3506545) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11879653513) (lf 954848890963263516) (lf 11879653513) (lf 11879653513)) (node (lf 811075) (lf 630578715562180616) (lf 811075) (lf 811075)) (node (lf 138554371571884) (lf 8191291205416773091360) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 10671546503) (lf 878307490923020316) (lf 10671546503) (lf 10671546503)) (node (lf 62126769446953) (lf 1112479277041090568) (lf 62126769446953) (lf 62126769446953)) (node (lf 1008921229322190992) (lf 7674728314962298044424) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 8389615675) (lf 8707854098070271393852) (lf 8389615675) (lf 8389615675))) (node (node (lf 103914654638221) (lf 954870336271843392) (lf 103914654638221) (lf 103914654638221)) (node (lf 9076653869361316282518) (lf 114357195898894) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 12839492374438441861148) (lf 7674728317161321299980) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 3227913))) (node (node (node (lf 1597603) (lf 3244363) (lf 1597603) (lf 1597603)) (node (lf 125906229436579) (lf 117657408766038) (lf 125906229436579) (lf 125906229436579)) (node (lf 4362592315) (lf 990895284127760444) (lf 4362592315) (lf 4362592315)) (node (lf 15906676933) (lf 8117360110635189665818) (lf 15906676933) (lf 15906676933))) (node (node (lf 9961593105864873598986) (lf 3375485) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 33538393350157) (lf 8412490003615593103390) (lf 33538393350157) (lf 33538393350157)) (node (lf 5436399625) (lf 846751500762988552) (lf 5436399625) (lf 5436399625)) (node (lf 1007715) (lf 8707709969688055742500) (lf 1007715) (lf 1007715))) (node (node (lf 10805780617) (lf 107212987891742) (lf 10805780617) (lf 10805780617)) (node (lf 864788446912544936) (lf 1112518859460280328) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14832804051) (lf 738667307118739468) (lf 14832804051) (lf 14832804051)) (node (lf 14020088513050675347548) (lf 1062970465587003462) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 52228882882575) (lf 1026943873429831776) (lf 52228882882575) (lf 52228882882575)) (node (lf 12416524441) (lf 882803943590625306) (lf 12416524441) (lf 12416524441)) (node (lf 53332690001951) (lf 792718200033984526) (lf 53332690001951) (lf 53332690001951)) (lf 3490073))) (node (node (node (lf 1351813) (lf 3244381) (lf 1351813) (lf 1351813)) (node (lf 6912548903) (lf 7084261378811794538524) (lf 6912548903) (lf 6912548903)) (node (lf 12819226783) (lf 1112510067393658948) (lf 12819226783) (lf 12819226783)) (node (lf 1892519) (lf 8117504225823265783834) (lf 1892519) (lf 1892519))) (node (node (lf 7674638256168252833928) (lf 107214061830190) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 15906218125) (lf 9297996777246626889772) (lf 15906218125) (lf 15906218125)) (node (lf 1794243) (lf 8707556831907562078216) (lf 1794243) (lf 1794243)) (node (lf 1728691) (lf 7231970450385677025328) (lf 1728691) (lf 1728691))) (node (node (lf 102815008792731) (lf 954870334929666092) (lf 102815008792731) (lf 102815008792731)) (node (lf 93091568025198314593337380) (lf 76973800472588) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1108007568553951382) (lf 8191048000041778364428) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 139104664527069)) (node (node (lf 53328528793625) (lf 783712106733486108) (lf 53328528793625) (lf 53328528793625)) (node (lf 35738222026805) (lf 936847139521822752) (lf 35738222026805) (lf 35738222026805)) (node (lf 9371954918371161129118) (lf 936838887815544846) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3309861))) (node (node (node (lf 92918464454791) (lf 3359079) (lf 92918464454791) (lf 92918464454791)) (node (lf 10920688686960707141640) (lf 9297933718055750565916) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 12953575601) (lf 129754385449030) (lf 12953575601) (lf 12953575601)) (node (lf 59930565189677) (lf 8707655924293503942688) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 810733705035399300) (lf 878288798956634136) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 1360121175547961358) (lf 135802302988339) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 5436465167) (lf 8191093033839028895752) (lf 5436465167) (lf 5436465167)) (node (lf 16443547861) (lf 8191291214212866113584) (lf 16443547861) (lf 16443547861))) (node (node (lf 51131384602653) (lf 878304193998700596) (lf 51131384602653) (lf 51131384602653)) (node (lf 417831) (lf 98417028366350) (lf 417831) (lf 417831)) (node (lf 16846135515) (lf 8117306059743079727116) (lf 16846135515) (lf 16846135515)) (lf 17114833121)) (node (node (lf 106113677893777) (lf 86871083253790) (lf 106113677893777) (lf 106113677893777)) (node (lf 68723570810909) (lf 936838887815667748) (lf 68723570810909) (lf 68723570810909)) (node (lf 15101321425) (lf 107756837699598) (lf 15101321425) (lf 15101321425)) (lf 3522869)))) (node (node (node (node (lf 286739) (lf 3260741) (lf 286739) (lf 286739)) (node (lf 1351717) (lf 1026919680751468596) (lf 1351717) (lf 1351717)) (node (lf 139101174472877) (lf 1112510066051481648) (lf 139101174472877) (lf 139101174472877)) (node (lf 1035953273856082082) (lf 8117288053041151606810) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 112711552868493) (lf 3506547) (lf 112711552868493) (lf 112711552868493)) (node (lf 12550791341) (lf 1008892086491807772) (lf 12550791341) (lf 12550791341)) (node (lf 1613893) (lf 6493884492663606050824) (lf 1613893) (lf 1613893)) (node (lf 17047535790) (lf 8707863089876363362336) (lf 17047535790) (lf 17047535790))) (node (node (lf 1253401) (lf 1026927927893983260) (lf 1253401) (lf 1253401)) (node (lf 11216124835161333678120) (lf 1112496869227397128) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 5839167571) (lf 936823494653034504) (lf 5839167571) (lf 5839167571)) (node (lf 17114833147) (lf 999906875724578884) (lf 17114833147) (lf 17114833147))) (node (node (lf 14832345229) (lf 107215269527616) (lf 14832345229) (lf 14832345229)) (node (lf 8120639541) (lf 135804450734094) (lf 8120639541) (lf 8120639541)) (node (lf 139103322218709) (lf 936825693676290060) (lf 139103322218709) (lf 139103322218709)) (lf 3260685))) (node (node (node (lf 2483101701) (lf 3211601) (lf 2483101701) (lf 2483101701)) (node (lf 99517145063557) (lf 125353990160484) (lf 99517145063557) (lf 99517145063557)) (node (lf 4228341791) (lf 1112511166368432188) (lf 4228341791) (lf 4228341791)) (node (lf 15369543845) (lf 7674692296060883664922) (lf 15369543845) (lf 15369543845))) (node (node (lf 97317584773261) (lf 3539325) (lf 97317584773261) (lf 97317584773261)) (node (lf 59927477723173) (lf 7084360459103108497438) (lf 59927477723173) (lf 59927477723173)) (node (lf 180325276221448) (lf 990866690986328072) (lf 180325276221448) (lf 180325276221448)) (node (lf 111830139851395718072385586) (lf 8191237164420267802660) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1253513) (lf 878300894658461736) (lf 1253513) (lf 1253513)) (node (lf 864788446778294416) (lf 1112473779751305228) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1810645) (lf 76970511679500) (lf 1810645) (lf 1810645)) (node (lf 14020088509751603462204) (lf 8707863116264642429008) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 122606352326807) (lf 1135030264486920288) (lf 122606352326807) (lf 122606352326807)) (node (lf 11585104751532957909018) (lf 936833390257528858) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 105785658228184424664186958) (lf 936833390257324046) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3244315))) (node (node (node (lf 1006706695) (lf 3162463) (lf 1006706695) (lf 1006706695)) (node (lf 11745435815) (lf 711654511084814364) (lf 11745435815) (lf 11745435815)) (node (lf 1581121) (lf 1112518863486812228) (lf 1581121) (lf 1581121)) (node (lf 15436906664) (lf 8707854079378573721626) (lf 15436906664) (lf 15436906664))) (node (node (lf 1237139) (lf 116561319952468) (lf 1237139) (lf 1237139)) (node (lf 103915728511117) (lf 94566053969964) (lf 103915728511117) (lf 103915728511117)) (node (lf 15906513101) (lf 7231844327605877866504) (lf 15906513101) (lf 15906513101)) (node (lf 8121131109) (lf 8191201142220318539824) (lf 8121131109) (lf 8121131109))) (node (node (lf 981886983952629915) (lf 107213927350316) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 103916265447589) (lf 936825696293617676) (lf 103916265447589) (lf 103916265447589)) (node (lf 15034138836) (lf 6936696424625011425292) (lf 15034138836) (lf 15034138836)) (lf 9335178535360133824700)) (node (node (lf 53330676293657) (lf 1008892088102420508) (lf 53330676293657) (lf 53330676293657)) (node (lf 33539064504365) (lf 1112511164489383968) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332690051153) (lf 846773490995822606) (lf 53332690051153) (lf 53332690051153)) (lf 3522857))) (node (node (node (lf 684626317392527492) (lf 3359083) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11342766245) (lf 783712105122873372) (lf 11342766245) (lf 11342766245)) (node (lf 12953559225) (lf 1112510068198965328) (lf 12953559225) (lf 12953559225)) (node (lf 68727060930605) (lf 8117414157129253093408) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 954862087519223940) (lf 954870333587488792) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 11879702695) (lf 630578722608611336) (lf 11879702695) (lf 11879702695)) (node (lf 14966989007) (lf 792708305905909768) (lf 14966989007) (lf 14966989007)) (node (lf 1040503) (lf 882808885755805756) (lf 1040503) (lf 1040503))) (node (node (lf 88521223397517) (lf 1026927929504596020) (lf 88521223397517) (lf 88521223397517)) (node (lf 1564857) (lf 96760446189582) (lf 1564857) (lf 1564857)) (node (lf 14967070875) (lf 7231916387398939181068) (lf 14967070875) (lf 14967070875)) (lf 17047716064)) (node (node (lf 123705863905425) (lf 864783497096069160) (lf 123705863905425) (lf 123705863905425)) (node (lf 95509714830349899919622172) (lf 990890335318802468) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 123710025113761) (lf 1062957271447273486) (lf 123710025113761) (lf 123710025113761)) (lf 3522871)))) (node (node (node (node (lf 1204357) (lf 3211591) (lf 1204357) (lf 1204357)) (node (lf 55528894341157) (lf 1008908580776837178) (lf 55528894341157) (lf 55528894341157)) (node (lf 139100905971869) (lf 103358791122995) (lf 139100905971869) (lf 139100905971869)) (node (lf 64328208785445) (lf 738675005982015514) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 918828891648401540) (lf 3408249) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11678351522) (lf 9371972895929856196636) (lf 11678351522) (lf 11678351522)) (node (lf 954875284410613892) (lf 7674476113383164837896) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 62129722499121) (lf 7674638258362913259556) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10330428900450345598984) (lf 1144021518205829148) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 97318524526737) (lf 135798813409288) (lf 97318524526737) (lf 97318524526737)) (node (lf 1744981) (lf 8117504215927661133832) (lf 1744981) (lf 1744981)) (node (lf 17114816699) (lf 8707800059272789360708) (lf 17114816699) (lf 17114816699))) (node (node (lf 1302559) (lf 1008922877850550356) (lf 1302559) (lf 1302559)) (node (lf 3825541145) (lf 135805524606990) (lf 3825541145) (lf 3825541145)) (node (lf 8265136760400524181660) (lf 8117504218126684389388) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3211535))) (node (node (node (lf 4630814725) (lf 3342673) (lf 4630814725) (lf 4630814725)) (node (lf 125906229436549) (lf 138548129792112) (lf 125906229436549) (lf 125906229436549)) (node (lf 8523341855) (lf 135802839941188) (lf 8523341855) (lf 8523341855)) (node (lf 9003074083391570215076) (lf 7674728324857902694426) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 114909770817673) (lf 3441023) (lf 114909770817673) (lf 114909770817673)) (node (lf 12685025453) (lf 837761897184313384) (lf 12685025453) (lf 12685025453)) (node (lf 647179) (lf 6051225685288554807304) (lf 647179) (lf 647179)) (node (lf 2007251) (lf 999889283538534436) (lf 2007251) (lf 2007251))) (node (node (lf 12416458905) (lf 1008913530189774888) (lf 12416458905) (lf 12416458905)) (node (lf 417827) (lf 1112479277309526028) (lf 417827) (lf 417827)) (node (lf 14832804037) (lf 1062926485121253388) (lf 14832804037) (lf 14832804037)) (lf 139105067180253)) (node (node (lf 855771900802187414) (lf 1144039662764933220) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 12685107355) (lf 846764694902824992) (lf 12685107355) (lf 12685107355)) (node (lf 123710025162911) (lf 87965628104718) (lf 123710025162911) (lf 123710025162911)) (lf 3178785))) (node (node (node (lf 4764852231) (lf 3342687) (lf 4764852231) (lf 4764852231)) (node (lf 11745419399) (lf 6862945485923151052828) (lf 11745419399) (lf 11745419399)) (node (lf 11806208975238779568176) (lf 120952453644339) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7315742819) (lf 738678304516898848) (lf 7315742819) (lf 7315742819))) (node (node (lf 14161240211) (lf 126456924602470) (lf 14161240211) (lf 14161240211)) (node (lf 130304812884133) (lf 8412580087702768582708) (lf 130304812884133) (lf 130304812884133)) (node (lf 13758931085) (lf 8191075019440519381000) (lf 13758931085) (lf 13758931085)) (node (lf 8389566549) (lf 8117450194722365145136) (lf 8389566549) (lf 8389566549))) (node (node (lf 18143888236557) (lf 878300895061114926) (lf 18143888236557) (lf 18143888236557)) (node (lf 12685058213) (lf 999897532962947084) (lf 12685058213) (lf 12685058213)) (node (lf 15034138776) (lf 8117288045344570212364) (lf 15034138776) (lf 15034138776)) (lf 14093884496544902398014)) (node (node (lf 10625756967207516209176) (lf 756691608480841758) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 68723570860061) (lf 806241101328810020) (lf 68723570860061) (lf 68723570860061)) (node (lf 1585320401457348640) (lf 990888681219162126) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3178801))) (node (node (node (lf 756688309946753156) (lf 3244397) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 101716705222821) (lf 8412553052910864777244) (lf 101716705222821) (lf 101716705222821)) (node (lf 106115288670369) (lf 1062963868517138483) (lf 106115288670369) (lf 106115288670369)) (node (lf 13429788191944845590572) (lf 8117450185926272122912) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 5838675991) (lf 107212585238552) (lf 5838675991) (lf 5838675991)) (node (lf 1450033) (lf 693629112828510216) (lf 1450033) (lf 1450033)) (node (lf 6510223439) (lf 8707655911099364409352) (lf 6510223439) (lf 6510223439)) (node (lf 2023655) (lf 8707746011679214305340) (lf 2023655) (lf 2023655))) (node (node (lf 12684861595) (lf 1135014320561684532) (lf 12684861595) (lf 12684861595)) (node (lf 1466535) (lf 135802302988302) (lf 1466535) (lf 1466535)) (node (lf 1810525) (lf 8707655913298387664908) (lf 1810525) (lf 1810525)) (lf 17047486656)) (node (node (lf 8264866511433774596240) (lf 837764098355052588) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 106115557187757) (lf 846773490995847216) (lf 106115557187757) (lf 106115557187757)) (node (lf 15101304993) (lf 129749620408334) (lf 15101304993) (lf 15101304993)) (lf 3277117)))) (node (node (node (node (lf 1335431) (lf 3457353) (lf 1335431) (lf 1335431)) (node (lf 88255274414894044026257412) (lf 1026926277821235264) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 9298023808194401697948) (lf 936852088599216188) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15369789605) (lf 6936768489915630878746) (lf 15369789605) (lf 15369789605))) (node (node (lf 43433863667727) (lf 3506553) (lf 43433863667727) (lf 43433863667727)) (node (lf 1417261) (lf 1144000075715772444) (lf 1417261) (lf 1417261)) (node (lf 5839052807) (lf 693629111150690312) (lf 5839052807) (lf 5839052807)) (node (lf 1657386792527724592) (lf 846766894597242916) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 1253527) (lf 1008913529518686238) (lf 1253527) (lf 1253527)) (node (lf 106114751766697) (lf 990866690986631176) (lf 106114751766697) (lf 106114751766697)) (node (lf 1531287650685304900) (lf 8707854069482969071624) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 68727732019293) (lf 990906273405468742) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 34636831121423) (lf 1135023667417153620) (lf 34636831121423) (lf 34636831121423)) (node (lf 12416622761) (lf 738675004706947098) (lf 12416622761) (lf 12416622761)) (node (lf 9298167940976408625308) (lf 8707854071681992327180) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3326223))) (node (node (node (lf 13221568645) (lf 3359063) (lf 13221568645) (lf 13221568645)) (node (lf 8412526037914533249156) (lf 864774699392434200) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 17114341567) (lf 1112503470323793988) (lf 17114341567) (lf 17114341567)) (node (lf 13208400238163494748198) (lf 936833390257684506) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 936836693155217544) (lf 107212853870620) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 11611185293) (lf 7084360466799689891884) (lf 11611185293) (lf 11611185293)) (node (lf 1679555) (lf 693629114103578632) (lf 1679555) (lf 1679555)) (node (lf 2056419) (lf 8707800041680603316260) (lf 2056419) (lf 2056419))) (node (node (lf 85232590831888008332066826) (lf 1144021519011135528) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1466531) (lf 882803942651101196) (lf 1466531) (lf 1466531)) (node (lf 12618104422856248672278) (lf 7231817308207136849932) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 16980549821)) (node (node (lf 999903581552459926) (lf 139651063988344) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 16845889723) (lf 87965628260384) (lf 16845889723) (lf 16845889723)) (node (lf 140202699579551) (lf 792723697592205326) (lf 140202699579551) (lf 140202699579551)) (lf 3326241))) (node (node (node (lf 1122313) (lf 3490145) (lf 1122313) (lf 1122313)) (node (lf 26940786663433) (lf 9371702679952213475356) (lf 26940786663433) (lf 26940786663433)) (node (lf 11806208974138999439392) (lf 122052099489843) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 62129722712165) (lf 7231916398394055458848) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 12147957893) (lf 13087408248) (lf 12147957893) (lf 12147957893)) (node (lf 1433647) (lf 9298023806540972556346) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898083468) (lf 7231862342004387381256) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7852433461) (lf 990888681219342384) (lf 7852433461) (lf 7852433461))) (node (node (lf 51129237069837) (lf 1008913530592428078) (lf 51129237069837) (lf 51129237069837)) (node (lf 516153) (lf 84665818103822) (lf 516153) (lf 516153)) (node (lf 6241869851) (lf 6936714439023520940044) (lf 6241869851) (lf 6241869851)) (lf 2089151)) (node (node (lf 106113677910161) (lf 963857191340261406) (lf 106113677910161) (lf 106113677910161)) (node (lf 68723839311917) (lf 1112496871106445348) (lf 68723839311917) (lf 68723839311917)) (node (lf 15101321437) (lf 936852081955274766) (lf 15101321437) (lf 15101321437)) (lf 3326257))) (node (node (node (lf 1155085) (lf 3285391) (lf 1155085) (lf 1155085)) (node (lf 12416524453) (lf 9371783744745506291740) (lf 12416524453) (lf 12416524453)) (node (lf 7121298999747529801888) (lf 1112511168515915868) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 139104127393965) (lf 990879885126320160) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10268893319) (lf 878294296783290396) (lf 10268893319) (lf 10268893319)) (node (lf 62126769446959) (lf 720650710592782344) (lf 62126769446959) (lf 62126769446959)) (node (lf 123709085556881) (lf 8117414143935113560072) (lf 123709085556881) (lf 123709085556881)) (node (lf 206716307161144) (lf 1062952873400778812) (lf 206716307161144) (lf 206716307161144))) (node (node (lf 121508719730843) (lf 107214866874426) (lf 121508719730843) (lf 121508719730843)) (node (lf 2023615) (lf 12013060110) (lf 2023615) (lf 2023615)) (node (lf 68725987057693) (lf 8117414146134136815628) (lf 68725987057693) (lf 68725987057693)) (lf 3514795)) (node (node (lf 8265006124671490523280) (lf 1035922481959714860) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 103916399665309) (lf 98418102419504) (lf 103916399665309) (lf 103916399665309)) (node (lf 1843409) (lf 1062970465587003406) (lf 1843409) (lf 1843409)) (lf 3375425))))) (node (node (node (node (node (lf 155655) (lf 3178821) (lf 155655) (lf 155655)) (node (lf 15235063971) (lf 864786795630952494) (lf 15235063971) (lf 15235063971)) (node (lf 106115557138589) (lf 1112503468981616688) (lf 106115557138589) (lf 106115557138589)) (node (lf 7181475939) (lf 7231844337501482516506) (lf 7181475939) (lf 7181475939))) (node (node (lf 95117487743109) (lf 3359091) (lf 95117487743109) (lf 95117487743109)) (node (lf 12416524425) (lf 9371900838335818137628) (lf 12416524425) (lf 12416524425)) (node (lf 1614019) (lf 5682227753418909384712) (lf 1614019) (lf 1614019)) (node (lf 1135037413527748780) (lf 8707800039481580060704) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 14429708439) (lf 954870333855924252) (lf 14429708439) (lf 14429708439)) (node (lf 11215908654132681343016) (lf 806241099449761800) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 123159329751184) (lf 8117450172732132589576) (lf 123159329751184) (lf 123159329751184)) (node (lf 8523833451) (lf 8707863105269526151228) (lf 8523833451) (lf 8523833451))) (node (node (lf 121506840682637) (lf 1008913531800387648) (lf 121506840682637) (lf 121506840682637)) (node (lf 1515577) (lf 135803645329422) (lf 1515577) (lf 1515577)) (node (lf 12839492372788973043740) (lf 8117450174931155845132) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 3178765))) (node (node (node (lf 873787397950718084) (lf 3260747) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 99517413531813) (lf 123154966904928) (lf 99517413531813) (lf 99517413531813)) (node (lf 4362592303) (lf 1112510066856788028) (lf 4362592303) (lf 4362592303)) (node (lf 15906676901) (lf 8707655920994969059354) (lf 15906676901) (lf 15906676901))) (node (node (lf 88520417976457) (lf 3391869) (lf 88520417976457) (lf 88520417976457)) (node (lf 59927477755949) (lf 774706004842872862) (lf 59927477755949) (lf 59927477755949)) (node (lf 5436383241) (lf 882780298318823432) (lf 5436383241) (lf 5436383241)) (node (lf 1007699) (lf 882795691616272420) (lf 1007699) (lf 1007699))) (node (node (lf 12416458905) (lf 1135014319085289502) (lf 12416458905) (lf 12416458905)) (node (lf 797232803100295312) (lf 98415686041612) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14295916741) (lf 792710503452491788) (lf 14295916741) (lf 14295916741)) (node (lf 14020088513050675347516) (lf 1062971565098647622) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 88521357615255) (lf 123158389456992) (lf 88521357615255) (lf 88521357615255)) (node (lf 864792845361676440) (lf 1112496870435356698) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 69825498701855) (lf 846761396367736846) (lf 69825498701855) (lf 69825498701855)) (lf 3522841))) (node (node (node (lf 1613957) (lf 3277149) (lf 1613957) (lf 1613957)) (node (lf 3154436131) (lf 7822131141761518780444) (lf 3154436131) (lf 3154436131)) (node (lf 17114325167) (lf 999906881429028932) (lf 17114325167) (lf 17114325167)) (node (lf 15504023721) (lf 8191291202118238208026) (lf 15504023721) (lf 15504023721))) (node (node (lf 1204243) (lf 107214464483380) (lf 1204243) (lf 1204243)) (node (lf 103915728511141) (lf 9298023798844391161900) (lf 103915728511141) (lf 103915728511141)) (node (lf 119860593524930) (lf 6051252706886319079432) (lf 119860593524930) (lf 119860593524930)) (node (lf 9224480056518695862450) (lf 846773491667009584) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 120409073901723) (lf 963877534184423468) (lf 120409073901723) (lf 120409073901723)) (node (lf 11363716799950966136882) (lf 135799081844748) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 15101255893) (lf 8707556834106585333772) (lf 15101255893) (lf 15101255893)) (lf 139104664527037)) (node (node (lf 53330676293663) (lf 837755302262030364) (lf 53330676293663) (lf 53330676293663)) (node (lf 35738222026797) (lf 1112503467907874848) (lf 35738222026797) (lf 35738222026797)) (node (lf 9371954918370892693662) (lf 990882084149297166) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3375401))) (node (node (node (lf 92918464454789) (lf 3408231) (lf 92918464454789) (lf 92918464454789)) (node (lf 10920724719606218145800) (lf 7822203199355556839452) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 12953575585) (lf 135805524607046) (lf 12953575585) (lf 12953575585)) (node (lf 68726792478765) (lf 7231970441589584003104) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 954848893111255172) (lf 878296495538143256) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 11879702695) (lf 16576462899) (lf 11879702695) (lf 11879702695)) (node (lf 6375989319) (lf 8707601867903835865096) (lf 6375989319) (lf 6375989319)) (node (lf 16443547829) (lf 8707800048277673082928) (lf 16443547829) (lf 16443547829))) (node (node (lf 51131384569869) (lf 878307492533633076) (lf 51131384569869) (lf 51131384569869)) (node (lf 516135) (lf 90163376324622) (lf 516135) (lf 516135)) (node (lf 14832853147) (lf 8191093036038052151308) (lf 14832853147) (lf 14832853147)) (lf 17114833089)) (node (node (lf 123705863938193) (lf 1134993977180651550) (lf 123705863938193) (lf 123705863938193)) (node (lf 95507501207548606221221916) (lf 936847139790258212) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 1843423) (lf 936856480001851406) (lf 1843423) (lf 1843423)) (lf 3359031)))) (node (node (node (node (lf 548883) (lf 3293509) (lf 548883) (lf 548883)) (node (lf 29140078370853) (lf 1035926880006225972) (lf 29140078370853) (lf 29140078370853)) (node (lf 139101174472861) (lf 999897535378866224) (lf 139101174472861) (lf 139101174472861)) (node (lf 1876069) (lf 8191075029336124031002) (lf 1876069) (lf 1876069))) (node (node (lf 112711552966797) (lf 3539315) (lf 112711552966797) (lf 112711552966797)) (node (lf 12550774947) (lf 9298167905236374257692) (lf 12550774947) (lf 12550774947)) (node (lf 6778691653) (lf 6936606350433440595976) (lf 6778691653) (lf 6778691653)) (node (lf 15436726446) (lf 6936768495413189017636) (lf 15436726446) (lf 15436726446))) (node (node (lf 1261025489527685128) (lf 107212853608476) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 11216124835161333661736) (lf 74771488727048) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 14430150867) (lf 990866690986786824) (lf 14430150867) (lf 14430150867)) (node (lf 16980599003) (lf 1062957271447289924) (lf 16980599003) (lf 16980599003))) (node (node (lf 14832607389) (lf 107215269593152) (lf 14832607389) (lf 14832607389)) (node (lf 4362543145) (lf 122052099334158) (lf 4362543145) (lf 4362543145)) (node (lf 139103322218653) (lf 990868890010042380) (lf 139103322218653) (lf 139103322218653)) (lf 3293453))) (node (node (node (lf 4630585349) (lf 3244369) (lf 4630585349) (lf 4630585349)) (node (lf 125906229469349) (lf 125353990226020) (lf 125906229469349) (lf 125906229469349)) (node (lf 8523341883) (lf 107756837699635) (lf 8523341883) (lf 8523341883)) (node (lf 134706081079461) (lf 8117414153830718210074) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 114909770817677) (lf 3359103) (lf 114909770817677) (lf 114909770817677)) (node (lf 59926403915789) (lf 1008893185466564638) (lf 59926403915789) (lf 59926403915789)) (node (lf 647235) (lf 999873890375286792) (lf 647235) (lf 647235)) (node (lf 2023669) (lf 8707745998485074772004) (lf 2023669) (lf 2023669))) (node (node (lf 1515673) (lf 878304193193394216) (lf 1515673) (lf 1515673)) (node (lf 1466419) (lf 806232303625043980) (lf 1466419) (lf 1466419)) (node (lf 16443416773) (lf 936825693675831308) (lf 16443416773) (lf 16443416773)) (node (lf 16980599021) (lf 8707863122861712195676) (lf 16980599021) (lf 16980599021))) (node (node (lf 122608365609119) (lf 125357412712548) (lf 122608365609119) (lf 122608365609119)) (node (lf 12819341499) (lf 1112503467505221658) (lf 12819341499) (lf 12819341499)) (node (lf 105784551419033653416149022) (lf 738678302235164686) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3277083))) (node (node (node (lf 4764803079) (lf 3211615) (lf 4764803079) (lf 4764803079)) (node (lf 15503532199) (lf 9297870667660967264284) (lf 15503532199) (lf 15503532199)) (node (lf 35738222010417) (lf 114354578571315) (lf 35738222010417) (lf 35738222010417)) (node (lf 15436906664) (lf 8707863086577828479002) (lf 15436906664) (lf 15436906664))) (node (node (lf 1269907) (lf 117660831580246) (lf 1269907) (lf 1269907)) (node (lf 130304812916909) (lf 1135001672419770412) (lf 130304812916909) (lf 130304812916909)) (node (lf 14027432077) (lf 720650711867850760) (lf 14027432077) (lf 14027432077)) (node (lf 8121131093) (lf 8707709976285125509168) (lf 8121131093) (lf 8121131093))) (node (node (lf 981886983818403986) (lf 107213927415852) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12685090997) (lf 1112503466565697548) (lf 12685090997) (lf 12685090997)) (node (lf 123159665344664) (lf 7231844329804901122060) (lf 123159665344664) (lf 123159665344664)) (lf 2089087)) (node (node (lf 10625612834976808796184) (lf 85771571560476) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 33539064504349) (lf 1062947929088426016) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332690051105) (lf 882802288551657486) (lf 53332690051105) (lf 53332690051105)) (lf 3359023))) (node (node (node (lf 756683911430455428) (lf 3391851) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 97318121824393) (lf 9371729701549977747484) (lf 97318121824393) (lf 97318121824393)) (node (lf 106115557105825) (lf 999913472794427443) (lf 106115557105825) (lf 106115557105825)) (node (lf 68726792429613) (lf 8707709967489032486944) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 954862087519273092) (lf 1008913529116033048) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 12819243183) (lf 1112466082901360648) (lf 12819243183) (lf 12819243183)) (node (lf 1712335) (lf 7674638242969750470664) (lf 1712335) (lf 1712335)) (node (lf 974951) (lf 7674728343549600366652) (lf 974951) (lf 974951))) (node (node (lf 103914654638235) (lf 1035935128759353396) (lf 103914654638235) (lf 103914654638235)) (node (lf 1515671) (lf 98418102239246) (lf 1515671) (lf 1515671)) (node (lf 14698569883) (lf 792710504929165324) (lf 14698569883) (lf 14698569883)) (lf 17047716032)) (node (node (lf 123708011454617) (lf 1035920282936459304) (lf 123708011454617) (lf 123708011454617)) (node (lf 95509714816837451367415836) (lf 1112510065246175268) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 15101321377) (lf 114354578571278) (lf 15101321377) (lf 15101321377)) (lf 3359035)))) (node (node (node (node (lf 1335429) (lf 3227975) (lf 1335429) (lf 1335429)) (node (lf 88253503491431971867082756) (lf 1035930178541109306) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 139100905906333) (lf 103366106071100) (lf 139100905906333) (lf 139100905906333)) (node (lf 13134604257418382426148) (lf 7674584209669826576410) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 918828892453732493) (lf 3424633) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12483674284) (lf 85769960947740) (lf 12483674284) (lf 12483674284)) (node (lf 1026932878448541828) (lf 8117197971152999383048) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 202317723697232) (lf 8117360116132747804708) (lf 202317723697232) (lf 202317723697232))) (node (node (lf 1261038684137005064) (lf 878296495940796446) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 106114751783081) (lf 936823494652878856) (lf 106114751783081) (lf 106114751783081)) (node (lf 51132995625029) (lf 8191291192222633558024) (lf 51132995625029) (lf 51132995625029)) (node (lf 16846119099) (lf 8191345268403510935620) (lf 16846119099) (lf 16846119099))) (node (node (lf 18144022454287) (lf 1026937276360065108) (lf 18144022454287) (lf 18144022454287)) (node (lf 8120639529) (lf 720660606197432346) (lf 8120639529) (lf 8120639529)) (node (lf 9298167940976811344028) (lf 8191291194421656813580) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 3244303))) (node (node (node (lf 9463472261) (lf 3375445) (lf 9463472261) (lf 9463472261)) (node (lf 6641602578041397330052) (lf 139647641436280) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12953575611) (lf 936856480001851443) (lf 12953575611) (lf 12953575611)) (node (lf 1892455) (lf 8117450182627737239578) (lf 1892455) (lf 1892455))) (node (node (lf 114910844559497) (lf 3473791) (lf 114910844559497) (lf 114910844559497)) (node (lf 11879686285) (lf 864783494948585512) (lf 11879686285) (lf 11879686285)) (node (lf 876635) (lf 6493947543058389352456) (lf 876635) (lf 876635)) (node (lf 2007219) (lf 1062939679261245476) (lf 2007219) (lf 2007219))) (node (node (lf 12416393353) (lf 107213658914856) (lf 12416393353) (lf 12416393353)) (node (lf 417811) (lf 806241099718197260) (lf 417811) (lf 417811)) (node (lf 16443416773) (lf 5903651734897633214476) (lf 16443416773) (lf 16443416773)) (lf 139105067049149)) (node (node (lf 999887088878043286) (lf 13087211632) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 16845873339) (lf 1112492472791433248) (lf 16845873339) (lf 16845873339)) (node (lf 140202833862815) (lf 936836688792256526) (lf 140202833862815) (lf 140202833862815)) (lf 3211553))) (node (node (node (lf 10134560903) (lf 3375457) (lf 10134560903) (lf 10134560903)) (node (lf 15503581351) (lf 7822176177757792567324) (lf 15503581351) (lf 15503581351)) (node (lf 11806208975238779568160) (lf 120958292295750) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 8255283307) (lf 7674584212968361459744) (lf 8255283307) (lf 8255283307))) (node (node (lf 12147957907) (lf 9664593931) (lf 12147957907) (lf 12147957907)) (node (lf 130303739076749) (lf 9298023803242437673012) (lf 130303739076749) (lf 130303739076749)) (node (lf 15906611405) (lf 8707583853505326350344) (lf 15906611405) (lf 15906611405)) (node (lf 8389566517) (lf 8191237171017337569328) (lf 8389566517) (lf 8389566517))) (node (node (lf 33537319477275) (lf 878307492130979886) (lf 33537319477275) (lf 33537319477275)) (node (lf 16443220149) (lf 1112511163147206668) (lf 16443220149) (lf 16443220149)) (node (lf 15034122392) (lf 8191075021639542636556) (lf 15034122392) (lf 15034122392)) (lf 2089211)) (node (node (lf 88521357631633) (lf 774706006990356510) (lf 88521357631633) (lf 88521357631633)) (node (lf 35738221977645) (lf 846766893926080548) (lf 35738221977645) (lf 35738221977645)) (node (lf 12986944728738600452128) (lf 1062946276330831886) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3211569))) (node (node (node (lf 106507) (lf 3260781) (lf 106507) (lf 106507)) (node (lf 97318121808009) (lf 837755300114546716) (lf 97318121808009) (lf 97318121808009)) (node (lf 12953526449) (lf 1062963873282097232) (lf 12953526449) (lf 12953526449)) (node (lf 13429788193594314358828) (lf 8191237162221244547104) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 5838725143) (lf 1135014318682636312) (lf 5838725143) (lf 5838725143)) (node (lf 62125695688749) (lf 806229004821676040) (lf 62125695688749) (lf 62125695688749)) (node (lf 7584096337) (lf 7231970428395444469768) (lf 7584096337) (lf 7584096337)) (node (lf 2023639) (lf 936852081955356732) (lf 2023639) (lf 2023639))) (node (node (lf 14832345243) (lf 878307492936286266) (lf 14832345243) (lf 14832345243)) (node (lf 1466519) (lf 107764152565774) (lf 1466519) (lf 1466519)) (node (lf 68725718605909) (lf 7231970430594467725324) (lf 68725718605909) (lf 68725718605909)) (lf 16913268928)) (node (node (lf 8265006124671624773784) (lf 864785696119324716) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 106115557187741) (lf 882803945067020336) (lf 106115557187741) (lf 106115557187741)) (node (lf 15101305041) (lf 990906273405468686) (lf 15101305041) (lf 15101305041)) (lf 3309885)))) (node (node (node (node (lf 1597575) (lf 3490121) (lf 1597575) (lf 1597575)) (node (lf 88255274414894044227608580) (lf 105562780860480) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 9298023808194401632412) (lf 936852084572684348) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 130307497681061) (lf 7231916395095520575514) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 9961448981879698046982) (lf 3539321) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 33538393350181) (lf 9372080982320913285148) (lf 33538393350181) (lf 33538393350181)) (node (lf 98531217821735768159698950) (lf 720650709317566472) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1007733) (lf 7674692301558441803812) (lf 1007733) (lf 1007733))) (node (node (lf 88520954929289) (lf 1026927928028200990) (lf 88520954929289) (lf 88520954929289)) (node (lf 97318390276241) (lf 1112510063367127048) (lf 97318390276241) (lf 97318390276241)) (node (lf 14832804051) (lf 8707863076682223829000) (lf 14832804051) (lf 14832804051)) (node (lf 68727731888189) (lf 999913472794427462) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 52229017165839) (lf 1144030866671910996) (lf 52229017165839) (lf 52229017165839)) (node (lf 12416622745) (lf 806241100657721370) (lf 12416622745) (lf 12416622745)) (node (lf 1826911) (lf 8707863078881247084556) (lf 1826911) (lf 1826911)) (lf 3375385))) (node (node (node (lf 1155205) (lf 3424599) (lf 1155205) (lf 1155205)) (node (lf 8412526040113556504708) (lf 6346391615862070296604) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12819325103) (lf 990899676335603763) (lf 12819325103) (lf 12819325103)) (node (lf 1612353544697462822) (lf 990876586591436826) (lf 1612353544697462822) (lf 1612353544697462822))) (node (node (lf 936845489248239752) (lf 107212988088350) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 15906218149) (lf 810742498443296812) (lf 15906218149) (lf 15906218149)) (node (lf 1794253) (lf 7674539163777948139528) (lf 1794253) (lf 1794253)) (node (lf 2056371) (lf 8191345250811324891172) (lf 2056371) (lf 2056371))) (node (node (lf 85232590957989897477251082) (lf 878300894926897196) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1466515) (lf 1112496869495832588) (lf 1466515) (lf 1466515)) (node (lf 12618104419007622332438) (lf 693631313126834188) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 16980484317)) (node (node (lf 1318945) (lf 1026904287588679704) (lf 1318945) (lf 1318945)) (node (lf 16845856923) (lf 98417028677664) (lf 16845856923) (lf 16845856923)) (node (lf 9371954918371161194702) (lf 846766893925957646) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3178789))) (node (node (node (lf 2751668233) (lf 3514795) (lf 2751668233) (lf 2751668233)) (node (lf 31339370061861) (lf 7084324429206577840156) (lf 31339370061861) (lf 31339370061861)) (node (lf 106115691421873) (lf 122057803939910) (lf 106115691421873) (lf 106115691421873)) (node (lf 68727060930667) (lf 792721500045443104) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 14295670937) (lf 138551552508028) (lf 14295670937) (lf 14295670937)) (node (lf 26941189316623) (lf 123153356292192) (lf 26941189316623) (lf 26941189316623)) (node (lf 1695823) (lf 738665110377365512) (lf 1695823) (lf 1695823)) (node (lf 16980549861) (lf 999895880608301104) (lf 16980549861) (lf 16980549861))) (node (node (lf 51131384569883) (lf 1026927929101942830) (lf 51131384569883) (lf 51131384569883)) (node (lf 466983) (lf 98416625664014) (lf 466983) (lf 466983)) (node (lf 6376087579) (lf 7231862344203410636812) (lf 6376087579) (lf 6376087579)) (lf 17114587327)) (node (node (lf 123705863954577) (lf 1008893187614048286) (lf 123705863954577) (lf 123705863954577)) (node (lf 68723839311901) (lf 90164651515940) (lf 68723839311901) (lf 68723839311901)) (node (lf 123710025212113) (lf 990895278289027086) (lf 123710025212113) (lf 123710025212113)) (lf 3375413))) (node (node (node (lf 1206980094170578948) (lf 3441009) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 11342749833) (lf 8412580074508629049372) (lf 11342749833) (lf 11342749833)) (node (lf 565315) (lf 1062970466325332060) (lf 565315) (lf 565315)) (node (lf 138554371768524) (lf 999887084515278880) (lf 138554371768524) (lf 138554371768524))) (node (node (lf 14429659287) (lf 878296495806578716) (lf 14429659287) (lf 14429659287)) (node (lf 35737416605737) (lf 806232303356608520) (lf 35737416605737) (lf 35737416605737)) (node (lf 123159329751244) (lf 8191201120230085984264) (lf 123159329751244) (lf 123159329751244)) (node (lf 2056315) (lf 8117504244514963456060) (lf 2056315) (lf 2056315))) (node (node (lf 10805813389) (lf 107214866939962) (lf 10805813389) (lf 10805813389)) (node (lf 1368215) (lf 16576462862) (lf 1368215) (lf 1368215)) (node (lf 68725718556701) (lf 8191201122429109239820) (lf 68725718556701) (lf 68725718556701)) (lf 3547567)) (node (node (lf 1335331) (lf 94567664582700) (lf 1335331) (lf 1335331)) (node (lf 139100906021045) (lf 96765009772592) (lf 139100906021045) (lf 139100906021045)) (node (lf 15101206689) (lf 1062971565098647566) (lf 15101206689) (lf 15101206689)) (lf 3408193))))))
set_option maxRecDepth 524288 in
private def p39475 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21c443c88a110a61ea43c7813d00060212857c35101d542b680e81faa1573dec78e50a985ba113418550a79e4e36448308d10a14b137c25885050b9617dc2c28ef8a13305940a984b31e42426478e83e98ce600fc067856710ee053c43e83a90fea0fa41a081b8a14700540a7508f89be423a850c4d902f6159c83d509f90fa211c26f84b10a0a172c2fb85851cf9411625a84b31d02354482290171cfa00cc84ece711fdb121c7f65023896a12cc79090231b19426e2678f82a13339ec0ab8e3ca11f1edc84781d2a12f14542c350959d6241b6020820520d9424e2c2908f8b96141283ac56d02a141ce43e87f4a0d30a9c1528d92a04312d482b90211aa11e463fd879089eb12cc272906920ea37d46ed867310f2214c3c7887710fa211c27284e31be641cc6da81ab1b56423c69684f502be37c42f1856109b23dec7c980a71bca42462538ca889eb13942718df3211637c425884f50b09423e25a815b0105423608680e4a0e7139443b887d108e41cc6f8887910a61e3c82e8d2d09c6422c6f9505d896a4172845c56109b242260c685e120f5421e15e8098a10b1d5c34847b990fa1ee2841c7d7061542060b081571a7d41fe1d4903f853640fc14b507d9146210a83dc52d0b2941e614d8025098d41d6272906909c6137c2598df51be6376c827875b0ce637c44398877114621f43eb884720e636d42f784df20ea0c2c2268774a0e712c48395077861641d616e8690a0e7174c833507190ee3dbc2c2506f89be413a836c2bd046d41ae2f385c4a09f15843ad904ea0d337d41538ddaa0cf05942c25065890e1354021862d092d418e0678f96a0c300ac80b505f87520a6a82ec1610105416e06790598ada052a82ac4b31e4e415477d505789663a047349055854e19ca829c78910e612cc3398d131b2641460158080a09f17742e250178966405a826c6f70de61722825c4bf0976412637b86f30b7d411e1da814ca08b3a048128d50a087039c20380ea8f5f21f43d750418a5a063c2cb503f840a0b6a81ec205053540ee3ad85c4a07300f403850378e661cf43635035876e1c62819c205047540c61758f9a9fe321c443c88a110a61ea43c78ff0a02f405c040502f89c240b627184e51be540ae29880e6a0531c6c3bb50258e464092813c1290a62033c02380e6a04b0ac40b390238ce640867a38082a03f402c424501d88ce11e41c2501b897a406619f833d004d405e7a38672a02b098410b501390a61f6a808c75b0b7d403e26d8098a01b0a1c09580709fdb011c2688feca017214c43c500989aa02622e3c0490931170e2e384c30b85401e01e8498a00b1c043a8c6ed0ea1398e6a5815d1cc5400e1b7836d037920a641484b8a0031e443fd88349f9b22443c248af9f9a22ba7ffc8a310e53ff63ff83469c4b058c7124ffb86de0db40da4ff98ffa3fde45888ae9feb157c0d1813c9fe73fa40404ff180fe000c09e4809914620227f7c071017d3fb629484949fd73d343c34fe98f221fec40842298dde08a27f3c12d00d91fbe45887ee9fcb05746594fe38c321b1a7decfbd068d3f86099806c9fbf04cc0fb4fdd8a3e1b1a7dfc6eb071a3efa7edc12901c93f66223868e9faf04b40754fd581be165241ec6eb0d9e14f437d8fcd10791f961218fc28eff1dfc3f2434786620d1a7e9c8a910713f466a88d4f0942354a7e7cfc502253f3645888929f870e5c3758fc29f973f0413347cb91061f2a7e4c801112f226444b4fc7822a3f163be889c9f87099c37d8fc18f96220c44d420f872e1bac19886d1041e3efe37d83451f7b1f8444a41b98a5a03b20dbc1b706f606e27ddc1d10f12221e45187b690071dfc40147a391321e8a435c88310d51e8645487a08f031e0444386ac9f733e8c3cf47ff8ffe1f8645487e08fcf1e043f383689f6f20043e4c8990f91219645888649103220c4404fb58d7e0e127d9c70d0d8d3ec63478faf8c8a0e127d6c13300e13eae2508b108f4b042c1c2477d8efa1e927d4c33b0de61c54363435b86720d6a7d3c12d00e13e9638283ab86660eaa7d1c8b110793e8664a8f9f992212846494f9d8bea04a40c181fc9f37081414a4f99840609627cbc56702953e56370874c9eb70da47ad87fc9f27060c7c8c5350b293e3e0d58f8d819e052a7c5c1871f13010c0494f8780823d127c2c17f1f0700fc0494f818eba1dd27bfc47708ca0e127bec89110153dee26c803f031a024a79fc0431e7d3de602184d501293dde3c488a30fad3dd61d28f429ee70bac3474f718f1a3dbe43e88469edb14443634f6b84161b1a7b4c2c50d053d9e09280e48f8b214c3e24f658ad21b1a7b1c3b1035205227b0c56d098d14260188509010301dc04040b181623d82051c07901453d8615b8f449ebf007400b8f5d850a01ba409c8a110251f7e1b487df1eb722c43f34f598ab616c27abc05501453d5613f806e9ea71e1c7a8c8a10f253d3e08f83849e9b22843d44f4b813e3d263d588a30f293d1e43c88530f1d3d1626780948a13086c3c588910f85141e28384bb0a11217642f885c8a7b143429e4f438dea093c1c24f4188861c541e04f3f89aa125a79ec429038e116a79dc54501fe155a79cc6050c2d3cde18f808905b53cd61c48331042a0f5c1a24f33850609c41c24f3187120f1422a42298c0a18ea110c2210452009a37cc6eb0df1) (ReplayFast.packedGroup 6 0x19cc43b887d108e42923c9c3e91af2133c25a84b1009a1e4c14e82a31d3a415c1028f9b02a60a6416e83a902e638ac0cb8f4b027d1e4e02683e91af2133c2758efb09be12d425984b10ce621c443b88a110fa1e4c42387f50b0a054c0ac8e2b0ada033c7c9814a8feb137c2e584fe8f0713d404d8ef71bb63bf41f48d79099e12cc3c188a110e219cc1518e9d0fb3063482b478389d63bec26784df096a1e4c0c6904f032a408c04f804d0fb233e21f4c4eb1df6305c60c84df0552405c014803300623bb474e84870992125424b85270a6e1884363809d8ad6131a04dc4f50136027414e829f054e41a47908eb7015e3e1a04ec09b07d20274257c4cf015e3e1204ec3e9013613d42598f211bde19cc27588751e3e2244405809d095e3e1478e84df097e1e0c71e815f02fe273a3c1c1ab207512be25784d9030e178c2b08f8b0b2a024c78485150052010424886131d61027625984f51e4219cc43b887d108e1fd443988a30fae1e0c43888a10f5237bc2758f1f07d2026c26f80a71a1a418483f8f1d013a38f40d5816d0ada052c01184c6813b013425a84b102be161c28a908d0612027409e80c7000601840bf803f211f0434073508d84b6098484a8eb106820af410283ef07520a62840c56d029941fe83084f51bde026c1f480a71a1a01342598f210ce621c4450879309d63c7c0c385e30ac216642ca86e11bde13ac78f85610bc6314462984df096a1cc43ad904f0b7e06540d781ab0a1e027c1e086c705ba41e6105829aa0c313d46f7809b07d2029c686804d09663c84339887111421ea43c984eb1e3e137c25f84d9011a3c74830903b8bde40ea830cdef09d63c7c25a84b1032a06ac04f8e3d05ba057c09f905587520a5a359c7630b89177e35986bd0e990fa604d84f507d2177c829c6030a0d3e4e0ca9023013d177e04d84f507d202d42ef84eb214e414c45187d709be3e4c822c30b20470b74810c75b0d2123ee47d81dd12093e4e27a809b07d2177c27590a70bda11343c2c75b0ee9177e6fa8d2d20c232a21f4c4b509663c846c690231bde405c812815b09d600cc78e8e3d1e3e3c242b385e309a23e4a04dc4f52042026c0a983e9053e0a9c7908eb7099e415a1f4c09b02a6408427a83e9213642aa1f4c09b0f0a05940ab845302a6408427a84df09660fa42759045099e02ac82b90790fae228c439867320aa319c6328e430bbe3c9283cc30b061e0b7483c8b11162a344465e8d0f0bbf15b42ef80cf029e131c2cc8595077e122424586e10d8d41e61308eb31c2a3ad42b380cf0bbe053c26385990b2a1a44244848b0dc23ea282bc041210d411622990988fe7122c36343e9896637d46d583e91be11e1604d8153204213d473d8db520ae133c43988a30fae1e1466787d9806e02ac0494785a08a0c2c18782dd04c242f472a409ba04213d425a809b053a0a7c1538df51e423a0475b84cf08a601047c38205013202ac6898f9b0532013416e83a90fb2228c3f983eb068208dc12d830d0faa22843c987848fb33e6c16e8f870156344c02684cf008202643ca8785813e065c0b98e428137408427a84df096612c404d878520f20b7483f809d2102133c84688a310e6210c3398f7b0fb1423627a902101361e1483c82dd08a641fc04e9081099e423a840c45309663c84339887310ee228c43e87b70fae1fd40e7830f07da0fc4086825b07520d0484a829b04c2007400b806b1a1941fe26f84b3096237bc6fa84cf0ce621dc43e88471ef614046f885cb0b0941e622984b5096612c418587d70faa228c45088730f561e4c3398df51e42133c8468037012605cc7218197027a001c04f47d9a1263c923c2c09b204213d473d9057099e427c43b409ba04213d426f84b320fe114c84084cf0156423416e90bb09d6027404d87850fb2228c43987f30ce641541f68e43075215b483c47d988a612cc3db87d7039e0c3c08690bf0ce621dc43e87f507da0fc41d48341052e0a6c0438089004203923c2c453096a12cc25890c3114621cc3d587f30ce604f409f83f11a2642fc063800307520d04187803f052e1f64044889101ca1e14862c10d00c1430e22984b5096612c43db87d7039e0c3c08690bf0ce621c443b88a110fa1ea43fa813d027e0fc406383a906820a5c04390c18112039285fcd1304c23adc85ec2bd1f3542ee2598df5195219cc4398877114621f43eb87f5061e0fb413083a91b860af485cc2050525423622984df096a12cc18587d70faa228c45088730fe61e4c33983ed1bea344c1d484eb009a3c9c04f8195032e390c2b684c700460542840c45305ea12cc79080c31bde19cc01b887310ee228c43e87b70fae1fd418583ed07e20b7404e83a906820a5c14d81cf01120084846507fa04213d473d8db520ae02ac4398877199e228c43e87d70fea411418783f104b609841a0906d1ca941162758e7f089a1d6c2f58774a04313d426f906920fe4084822816502c2363c6c68d2d099613ac6c885df0a0941fe83482f5018240840a9904502ca42040b08d8f1a5a132c2b384eb1b22177c83d5021a0d20bd4259902108a642e445187d706160b7485d867310ee21f43fa907ea177364c82e878f10a61fdc83fd07f07d942e625a84b310e61e2433980831b2542ae73d8165215542de45187f2a16b0e8c23e50b38682087a858c4b50962)) (q (ReplayFast.packedGroup 6 0x19623e7c8b10f9d1fde42987f68023224400848179122205a3f4c8a10fd11de64508778909b228442646ad911e1ab2413c88d0d59209644586ac8cb321b432c482390de196225cc8270971208641284b88fd7208c25c47e9904212e21b4c7eb06d11dee3f4836880231dec00847798ef200427abc4e900f23d5a803c487200d3cd621990048b8f121c2e345138912144a24ac48709291b6e36d8f348c1b122c306449b890e126a24cc4870931125e24384968a8b1bdc2a24f3f857e3e6a43ec4871e7d214643e8850a2330084147814ea22f0acc7cd5115870a049c1a880e4a2270acc11d511184f208ea887c5f51f2143662b290d8a21b0a74872510ba0c638b2884cc21183a0a7411b823b0dce1874883c3bf0d8d3e462688f90a20b182c01351038976130c2ca51018c3618a4363447588ea43e2874c0b321d143fe3888298a1fb06540fa50f980ae43e287dc46305de0caa326c6370c9943ce05390f2a1f301641c250f78c1e19da3e9c3690fd222643e982e2a1eb13c42b085e30b8143ce26c8187006e024a878c4a319f543be0b88f96a1db068c78050eb85ba0a52874c13300eb0a14039c073002601d2873c48709a214a40248494a1cb0bac14a50e38e461612120c27d070908e612080170471438636f874ca1bf11f486ec39b0746039286dc39d01c943662b186c6a1af064c4e150d5850e0e1283fd0d502c241fa86acd5302b6382a3f6c369100a1fb2869c10d0aad1eae45187aaa1a343440af81651c15434674181571c8943361d0847ca193148c863c5330d8d221e0ea8843910e210a7bac5570ca63dd43244e6d890e132424a4e2f9c5e353469d81591af938be736815502c638ba736ce6d02ba38123c4c8a30f1142c624484c6a0f7179427f50778a2a155a7a0c4870092125a423c33b1e812036423887d101941c68388d9b02be3512838c15b02ce392a837c7230ce5416e7bb830aa02b17f42824873887621cc0dd43c1867611041e04d43a02a05840ab81651a85405680a816702be34da80acd5502b6383243cc4b309621c8c838487786760f02439c36f08f91f6e1a080ea896b114c185409b813613a427084b51bb91f0e0ae905b1c5912d643c809b09d2139c2708df91bf621cc0d58dad096a054c0ad815f1a5e37dc26c87a98bc6158483d44b589c213a42738df9035636b40ca82a7096a12cc25887db20de37dc391867310e221d443b88a1112221f43d487c3108e04fc09e85870752031c00680030a2a05fc01f80ed01ce0d0409290c3195640546e2506f89c213a42738df921161f6e0d58dad032a0a9c2598d2f216219cc3ad84df096a12c4041878f0f0e214c45087db0f5204fc1e5907690e7026c27484e109ce37e426f887302a6413c6fb815f20b636b2439c09b09d213846fd82a709ce37e443c84df096612c48378d2f209e37dc391867310e621dc451887d0fae211c2c290c9218e4332867c12503e943362e5883982fe20e2865c2bd1ef143262b6903aa18f138427480a71956139c6fc84df0eb640ec2b5869117060b74184826105e637141e090c3857a42fe1028298a0df12d4259906f204a37da434c89910d11f763fd87dca10717bc3c250458a1e1b1a43cc09b10f24112838d0710ce5411627084e91bb9222644486ac90f3026c27484e709c237e404d887909c213a46fd487990f2026c8229082a17700fc0b980cf01d9411622982a709d2138426f84b31bee1c8c339887311461f5c82250a7803a08ea841c09b09d213846db48798be621e283fc1571a81417643988a3210521e604d84e909c237ec04d84e909ce138443c908b1bf121e625982a720fe19cc43c88530f1e026c27484e11a5e41746db507f8e36026c27484e709c23e4c6fc43e9a0421a2c0d682572039026e83f83e901361c6c6ed84eb214e3bea83fc3e91dee138c77d85e720fd42ae2c190a9a0fa20b2852c873114620b284dc773212742a4348507f87d23bdc27190a51df53d2e268909a87d3026c38d83e921263d2c275907f214f17ac7c950a581361c6c7c9509f86f611f284dc487098d424e1f485f121260fa284cc535212b121c023849aa127132c26f84fe9f171e343dc81d49f0f225c42d483f913220fa405c20504791e4e105802687d3026c38d83e910163e1c7c58792a11b1d6c3b8507f9e461c8c793506b8e3641863ad85e70ed9202e04d84e510163d2a80bc75b20d5202e1f4809b09b21c6c0c685f310151ef63fd87bc9f271d6c3b64f8b8ac213642f0818d0b310fa604d83e91f0e13947a54f879e421c8c78e4f4b9bea1c8c6f847f588a6074a1f4c09b07d21fd438d85fb0306202e296859c8feb1e8425f83e90136137c4058d8d0fea40ec0d58f4b1c791fd62f184bf0fe9202e40584e5097e137c696903b035636ac7a5c15b0306273a41cc12903e9202e2f184bf01361fd638d84df20761d6c0ee87708f4340b43c9cf1f09d637ba3c1c39b08f913d6243803d092d0fa683484df09ea13942758d8d1cf63c7c82e845307d113d627a8def09c637ca27ac4f51b6a058469644f5a0d2137c25a8db51a5a114c04183e98eb61e3c42987db20ed02be3d088388137137c27a809b1bb63bf477b84eb1df60fa46bc84cf0f0639a42f680af0a091e0e27a809b1dee376c77e83e91af2133c25987831df21e4c67c803701563d14049829d02a6) (q (ReplayFast.packedGroup 6 0x47c60e8c210f0e1e347a888131ede44ac25b865f219e054c0ae8e2d1f1a033c26184c50ade15c40a483bb227633ec01c812501ce039428a86e90b021b1c2e5820b03ee009c23c90f8a2773074610804d1fe20b7434786370c8a049c77b849f0a7244ce3008554a19f197c25b85850b0e1454867913319f544e61758690a267172c0998556a19f145402e804d1fe2433c16e91330d1e3bdc31b85cb226f127c89ac5390a9944ce26184f11e02068c4508e2ca2573bdc03b88a31dfe1e1c240912a914305ac7c647c381660a141954475853a0abc33082a91d3e3b246ee847b04f20cb40598cfb005622840a987c31e02156c23a411f823e3772898c6930b8644be31b912d8a72127a895d12d0fd142362ad8828823f448408f498b8bde262a08fc8a31dfe3c0c60e8c211122047c84681a9a0a233ec01c8081010600cc018815302ba3bbc74f8e2d090e06a40d380cf222a016484dc203004d42360ca87871ea2446a7adc55d027d047e781889111463bfc60e8c21023e14de8288cfb007204940408083006600c40a9815d1dde3a7c71680cf1f1a052407384bf0e2e15bc29b86c70c42125a241c7f11171047e4518eff1e061e3c3c390131ea2047c76482a90906054c0ae8e2d019e3e340a484c3098a1c5c2b783bb0c023b240df8c1d1836307c6108f5b05ba44ac03e8c1d184202fc0fa81270c8a1a3a339c67310b312dc2c244838c02047c7648f0305521e347b787871e9a3d443c790132016228c77f807d037e306c60f84830cee19cc25b86550cae16142c385150db23d6c16e903f0752423401c812510b238b4436c16b1f7d21660df8c1b183e050409f81a3019621b442c85d8a11b01f405f8a35139e1c440b58877108e10dc3ba4483823e3b2478182a90f163df43c38f4d1ea21e3c809879111463bfc03e81bf183a306c60f8c210e363d6c89682dd207e4234331909b02d6033c7c683bf077613142b78483225700e409281f701ce039423c86e921f21e4c363448399f600ac241509b875238b4423813f03463c04278909aa11b01dc89588288c67188431986c69eb7029405183090616014c0288429071e3d6c22b448391463bfc7818ec9055201f405f84831f230b6c4ff448380fa02fc5168a270c5a15e42488eee823f1e3c80588a31dfe3c0c7c882eb222e3a7c08f815302ba38b40678f8d0292130c25f856f090619dc356c6010d59120e30786131dde011c24d86910d1e14dc3208fa8823f047c300847b025207da08fc0771dfe3e4424182eb222e3a7c01884b70f1a3dbc3c38f4d0f1e1f140b58e2d023e172c0f381e90b0a198c2f7832b1e02096c378800d0435047e03b8f9109060bac88b8e9f096e1e347b7878f2016423401c811f0cee161c30786130a2a1264777508d9f221e347b787871ea21e3c80590cf03463c044c586770b0e183c30985151dde011c24c498b8e3611ec846411f81663074610871b08f61dcc0fd832b0eba047c13749218c6e1922356c71b08f61dda242c637093d120e17a878f20161e440df8c1b183e19c433986d30e3a11ec8968829090a120c490898b0d5a10a44018458a25b15642ad885f1e01445602291148ef71dec45a447580ee0a7415784751d3e33ec7cd804d05ba028c3ca87eb2257120477b44758166307461082af1d3e00ec13b812503e6118c23a50eba1d63d5a894cf8d1c59449e015807ea24b05ac71648a39146448e6ee912189d23bda88fc75b0d1540c6268909891473c0c451903111463c0c7c8905121d233ea451c8a3223b1e1c7a88ddd032a446e050910b80aa3bda867ccfb1feb013405048a383063c0c45185fb1fe911d605981f308ea01aa827c2a920a13fd67fa90319d920aa404080331fda3bba7facf9120a23fd467d4f91853a0abc8188e9e824f04640938384914717d46ee8f91100a3c040c1878700fa228c885503b8c3a4086320860c91470bd47a68f511146068c052900d85ba40fa7c8cddd0306442c76487871f223fd605990ce9f233d4467d804d0142068c7808f911ded3fc602680a29f2315842518f911ddd3efe06780e691470ea4451855f0142001c0a14f3b870a096632282589e63020400080a2916309fc03848a983461bc4453c0070141228e0ca81390346211c78082818bc6158427885c484df09bc140838491430a7415782a91d3e3b2423d8279064a0cb416e80b31bba01fc67d8899809a1e1c7a880a291230a7415782a91d3e40c4764488f80f63fc2446c6f71e75222e3688fbe911317f427f488380724032437c4f12041217e278903a8d6713c435946f180f63fd231ec6ef0c7918fe377863e8c731bbc31c463b8dde18ea248c47f09210eb619983ac8a7b1bc429e46fd8dd61bf237dc6eb0df514fe378853e8ea71bb43a947558dda1d5224fc481093d050e03d8142827701ec09d414180f6050209fc07b027d04f603d813c814b01e4052434b86620d2a1a2c33106890d261988348813f01e404f40a180f20282412c4251e6101fe03b807e810701dc041408580ee0212402c4f1209d1fc640287f08f9b20143e647a7900a1e9a3fdc89910491dee44c877a8ff31fec3fc47b18ff61ec23cec7fb0f391fae45187ea8f83228c3e0483b90be20ea40fc85f103d1ece42f87b2903b220c40e486d91522222411c8a91045218e45488a690a722a443146599162) (ReplayFast.packedGroup 6 0x39ac6bd90b11dfe479c716805502c601fc3c38f5121da3c042b684e90142065467d80cf02a246cc0678f010ada307461080470a62126430d86292212441a8fcc12f23ef04741c251f5a1da47ce0e891f18f721e628f7c625212942c68588ef69f4f00e47d34fbf82ee3efa8f6c03b00da01c413b80c0a1e3046c1c250ed89d6067c05050b1823e39ac6bd90ed21e23bbc01991e71c5a42c42518cfb23d7033c8f4c039225314b409680e6a163047c735803323ce38b402a84e9183a30840a9807f0f0e1e2c7a88f7d0142067c780912909ae13c47b0848b216144a62ee856709ae183c3118619092214542c987350d8e0354884c5410a2543c607790ed823e39ac6bd8c1d18423c0c8768fed1dde00cc8f38e2d0ace44a43ca878901020a7415782a9019e3a7c764814f008a08141dd8279221208dc2448351004e43e48785129a1da01542749128a3cf0154274819702aa478e05091b19ea601fa876cd7b00aa13a408f8e6b02a63fb4876464d8c9a127a889c205222543b6777803300fe1e1c7a890ed014144a608f8e6b236202840ca8197225143b60cb81771c591d1626d91e2823f047c876874509b6479c01f8098a3cf047c1628744a3cb136c16b80410131478e1628098a373136c05682d1012d1d168dc81330e89477615080808e8b37746bd811f2372465c77780751d9200cc8ee827f1d3e0a8404087871e9a0a1c87680390e8a3bfc8e68021018e033c716855d02ba05041d48ef71ea23d5c8f0c2dd05351d168dc8d7b023e465c77780751d9200cc8ee827f1d3e0a8404087871ea21e3c3e2828704b614b408f84d71d3e43b4074834106b6085c3a280092362166a8efc20b0c1947768dc80751d9235ec08f91971dde00cc87691dd1d3e0a84040878b1efa00e4038801b01ce1454248860f0ca5477601d86270c6245ac0388eef003a00cc11d8ef7053a476e8e78f5680eb02cc03a42e785ce0a528ecc4eb034602928ebc0e50dd2039a8eac7110781474e29680e8a3a30e741ad51cf8f2a1e2404051cd81ca039c8e5c6e906b5472639f8684a38f0b7431b868ea38b1c6c2c051c3902e21128e0c6e30d0d42ce28a848f216603a28dfc7eb109d46e68dc8ef6a37b15c41df814ea37713ac7f8502b808e40aa8dcccfb023e46de8d991b589a618940238496a367128c777463189a618c28d8c5610ace3c0471691a589d6469284cd16b014518c63188f4081df135c312909881d303bc00a80e8a35f0ae414a51ad826a07f28d5c29d010146a62b786c690cf219c4298616a163135c33f87450e6a436485886c6a34f135c311861921b216642ca87351fb946960d180a0a2870afc34150ed823e450c87691a389b600dc0539199858a02528b7c2b9050a0c9a876cef721da37728b1c2bf224b081413f916ea1db450c8cc8eef1af600cc8b18153010a04cc3c388131ea213a402a8f5705ba43b40f391251e0213c434791a18c6e467e24f919d8a721552892d16302a635ec8cc8eef006602143c38f5109d2015489280a0a1db458c0a98d7b23323bbc01980850f0e3d447ab82dd228613a402a80a1026601cc14390ed233700e403650ed983a308400e90f90536110c1dd86911c5a13c48765199823e450c8cbc4d30c4a13d28cacf531ead464e15c9122a32309bc035518f8e721b1a8c6c6f11c59462e26b873f0cfd46263ca91878f12020a8a1c17f228545fe3008776a28733ec6bd8ef722c6054c01580850f1a3dbc08f84a31dde121c2698625212a14542948eff228645fc33f51858f0e02128c1cf530109456e8ad8eee9fc7188c7f1486b89761a0a1b4c86b06d1460686c84c6a2ff1c6c2c3516382fe458a8bec8770e221a1225cc7af097145ee3078682a2c7458c6ee51778a4214bc36351639af60a748b18eef22ee0a8476482eb22b602cc23d8328a2ef047c01981531d3e45dc03f51798aba05028bbc7871ea23cfc16e8f571ded44960d191249e9f156c2c1413182623d3a8bac81122e71e4403f51719026201a8b7c03b0c4e08ea8b6c6270d0545ae16e8f3ea2d310fc43b5163a2c6047a8b3c03d227545963c4807ea2c70a74891c4d30c4a1a0a08fd123023d45861518e9f21863e6c26382f30ad621da08fc11f1bb9457609491498c02155a0d4c7170781047e08f8d7b0352029c8a48cfaa2a70e148a0c101020a009a0d4cf03023e35ec0d485371dde457467d803701220af474f80350c26454c8859141032a201c8afcf510141457629b9147a28e3bba8acc7af0f3202828a7c4d9008614a424a5141a29e047c6bd81a9228202340949158a28306a408f8d7b007e450404880a722b7451c67d51598c0207d28abc0ad22ab0adc8a580170121454e2488515024a039c8a8c01b00d91b063608634a29f047c6bd914919f645360538f84a2970adc8725149a282451e2518ef6a28345047775145892e125429086e50c361b1a7b0c4f11ec1450e2ac855b098e13c47805141823e35ec89fc4d5227b010c89dc531092944ae16e80a2a23b430c7cd82dd0752028c7a48140a19f184c15e8e9e912301044484f899082160a451d0f900d5224615e80908a6f13547c44475856e3de20d4c11f02fe35ea08fd1231e06228c77f889108ea047c60e8c21035111d688e811f9e06228c77f811f08ea307461090cf0a6d40ee103903aa19f377478188a31dfe)))) (q (q (ReplayFast.packedGroup 6 0x33ee0cb80a0983f1cfc2c9479f9e8e0202303c55d0fd515de8eb86c6833b3d443ea411fa0260c3a031c19d0f3e33ec01b857702a6047c7358ef71bba181c0318e9f183e3bbc096915b09b2136c77f8f0302b238b406780e70a2a446c40391619ea242228adc79f19f63bdc60f8eef025a37740318e9f006a181c2748055033a00dc2bb815301320a7416280a11e061e543e088092236145485980e704b6451e00d8070a27b15b40dd4c1d89aa459a031c19d0f3e33ec01b857702a6047c73591e520ae0af444882051e0612f426c84d51f360a6477f8eef05ba10fc0ac8f571c5a1e540678809004e015c0318c1c8f3f06743cf805d22b544863ce8828a2171b9c91a50cf9ea248ba110c27b04d6088484dc0cd07093c0638888769d93189443e4c2189b6466260fd13f033915de0ce803f023e39ac6ee857709b23bfc60f8ec90f2a1eac83e90cf18423c047a78515025a039c06380cf231930868678ec90f2a202460f819d0aee136c78184d51dde12fc25e910b1c5a033c7c6814f088206c40968c1d833a00fc60e8c2101ce039428a911b1d3e0d4487c909b0709446e01a86130921442e8678ec90f2a41f440487ab183e3774303819d0aee1354777847f09b63c0c26c8eff00f200fc2ae813d018e000c09680e71dee145427485870922198c3f550cf9d921e543d58c1f1bba181c0ce857709b23bfc01f81730116023c716855d027e0ea40968299003a01b2847c2052399422602a84e901413b267648ddd0c0e44840504ec9a216377260fc57719f606743cfc4d5228d181e08f8e6b032e307c71645779bba067401f811f1cd644f4777915b0c0e38b40b980cf0f3e3bfc60f91211d921e543cc907d0f7215dc78085cf1e9e074428a908e8aef181c71691211d921e5483e819d007e05cc04980a90132033c08f8e6b0ada3e340d98577096e3d8409688e301ce039428a8583039a1e0c482457790123ffc14e847f00f206743f59057058a3a7c78180350c2619d42bb84909d93446c60fc19d02e6047c7358195033e3e342b68f008f3f456c0ce803f1bba44f477786071c5a05cc067811f0ace3e5c0a78441211206ec1b780fb20ae4732303c05d08fe01e408f8e6b032e181c78084eb0abe3b2477f85cf183e1e543cc87ab0fd61ee4378813f03a2074c064870b084a0e44089879f0fde0eaa764c6071e02067401f818d183e1e543d586f1018e44a260fc11f1cd6181c780910b21d9181e08f8e6b032e11fc03c8c1b183e422477f855d1dee01542748ec90a2a02848f687950006032c3d5880920fa1fac248813f0b0e1c2c30386630da64802764c4e900aa422477f855d023e39ac0cb8139033a00fc05091ed0f2a031c00680030f561f0409f83a9025a03ac8678ec90112039a764c341033a00fc90f8ec922c23c0c8618299003a220c1ad8623238145860ce90c3053213c474f802522c2184c10e50cf833a00fc04a829d033a00fc09680eb0682433c78182d71d3e085c91bc25b00e5433e14e819d219e087491b515ba27a456a91bd0c31d3d42260ce8561211148d6118835aa27b44f40ce50cfa19e0672919c4d902f6024a918c38d0df5209e42e8826a45f06547fa522d8882053a90ed21d013148ae4318726a45302a4913c2d10129487e0ce80a9243e0252912c19f0b9e47d2911cf4f21da48863ce884aa43f0adc0ce521d856e030a90dc1971fe94866316823ca42f0adc04c52158086135405482b70129484e01c85352062039c07686e702560d6a908c60f0a11483e0ca8f8ca41b0d0410b50d584e64352878c13721e1482e2ae90af0b9e3e267a68f88a413123c4c445c78b8e40e411780e89e9f173c7a7520782ee033c0a752058f2202020cec19d1bb9480e1a0821ca4031e048fdc8a50e4d46de08681d0a3670894013516b8a6242c631685c6a15f06642af813c9af717cc2c94249825e42ba123c3bb02a106766bd8249236e067401991971ddd067677b8d7b21623bfc12491b7023e39ac0b1807f0f0e3d4460e8c2109d201548f38f57014243b4716819503360674780856d007204b406791fb02a23bbc88382470c1e46cc1a9c2870ca5091e6bd90b11dfe047c735816300fe1e2c7be84910a2a46dc124811f22d63a7c6bd90b11dfe39ac0b1807f0f1e1f1460e8c1b183e308401c80cf01d6441c00e82dd07760a5487c829d06a6091a883c06d220e01c28dbcef7049246dc67d51fb89a644ea124c2491ded47b62ae819722b204f2883c28501811f1e09590f8848f0174075834106b6087410f8387050e091c3f380730f8e030417a8266849335ec08f90b1183a30841248029005600cc0188cfb1dde3a7c09685310b8e47b400d801d01ce03ac0c98351046243e41dd829884933c0c02a84e91af6047c73590b11dfe058c8f3807f1c5a1e1c3c58f5110263df47ab80a121da06540cd819d1e0215b488380cf1f1a00e4096815104923bbc8fd851501c2124430786131d3e47b413f91ff803a08f28fdc12d0072033c02e8d7b21623bfc08f8e6b02c601fc3c787c5183a306c60f8c2101d60d048fd8e9f055e184c10e821f048e096c03880730776030487c82f5070e47f63f387c704cd47ee08f8c1d184247b41a891b3877643e2124c12d0072017460d8c1f091a14c424c80eb0dce154c29c849f049212b4316881b06b60e1c3f35107823e) (q (ReplayFast.packedGroup 6 0x17bc0fb53358ba613e2999c2d301314cc61d282888bdb0dfc14445018bda1402961c4cf25854cbe00190aea65b04340ea532b8752430a854d0a90b09066e028819b01414ca60968072a14f065422681d28027004c853485590aa1e7405053278aba065c09f4f45806e3d12992c15100420a4a991c18103f94c8606981a70295447615e911ca63f0b0498ec18501214c6e0b287f4a6330d5411b531785763e6a98ac56d202f13c480b531384d6080c11b531182ba04f2987cf7101054c362e6930b89c613e23f6c4bf0d050d261c68348885b0ccc21687eca6130ed414b44df891203542b7814b098e065426f80a0a60f0afc85f4f4189923d02982c62709b60b5e16b8682a2fb0a5414c82e922f94b0e2f292c2a60715740ac813ca14b05942e7855b21c519c68528670a60308141da8298a5ff0aa404052fda1b2164a97dc4b3055e19c297cc4cb11114bde2f28506a5eb17f428352f38c4e1a02978c5fd0aad4bbe0b191738b0a45cc42552ed81aa144a83dc4cd20f54bae7f5807ea5d31d04340526fa4de020a973c561183f135c60f453d85fa074a1b0c38b0221045e07b853c821f045c1b0810ea5cb008406992e3a55e06ea970c4d5092947960bd91e4a5bf22a43c3510f8ac2443a96ec15b1151126e021849aa5b704b42ab52d9911a153296bc021002e03aa96ac2631f821bea969c205047d4b4640582daa4930d243f09248a59f143428d5249912a4922966c31b05294b2e0aa9254a5930c8c32952c790a62252108c21104260fc2962c01323fd4b0e2768500a583068c7fa52bf80820af404a52bd85560212563c18f01d12b1636786fa958713640c88098958313dc4fd41b986720cfc0dc4abd820a35d255dcabb158e2b041e28ac495772aec56183d115792aee1e583db157503f6423869081f303f407c8026810f04a404352bb8066020295cc4e501454ade3a182daa5670bc41798384a5570624946c7430b2d4a1630d8ecf8c82477a454cf4d1ea213ac4544e99878221dc0fd4d698c3243623c9c6f70aa11a4e0818026810f060c04344218a5a165a20fc6410d1d0a3e26186f50de61a4a119c2b1055e3a3a082c1051d9e0aac74c4105854a0a8475240e3853e35a2043c0870ace158426280e304660414220828f228206f2082c23301c6021c95985670ac2131495581bd07060414080928d0516009a119c0e3010e159c2b0823303520a6414b833d04160bcc0de8383256908ce2b38561098a11cc3a18421083e165c19c86e9088206f41c1810502021e4c86c40e38ace021c00b8233053206a4239874301c61082119c23308e61d0c3bb423384664a1404385610ace005c95781bd07060ddc0d4829b0d12477c95ad0d925671cec29585968467021c2b08567002e4abc0de838306ee130c11992b321b2182430c868f05d60a3495a803f05b54ad62398743083a038e0718596a5671cec3728596a50b021c2b08567002e4abc0de838306ee130c345876d0e764a12958c04d013d4abe22284410535099e21382f90486099a956c52b21b14aae1be84452519162e27280a4810f162c2cb852b010d4aa678981a31bcd4a9e15482a3054e3572950c4bf0cfd021e2c592a1010d4a9625f9282a4631b4491852a3912e21fa950d29b097e19fc2b185610c3243641bb929f8a8a155294ec4e51ba14a6e26192998dea1bcc345529780aa01346765295897e026400b8298a50f056c041408783ee4a1c2c581f5010e1552949c04501c9183606680e4810f1db437985670aca11cc43b847b0ac61584262854506ee042408190d904160a6430680270466021c16d52918f2e4a3e40b849ea50f1bd40fb84730ace159443b858b250e4a327a4cf490de14a3614d9079067a4362943c6890ed9162e0fb84c30b161cec3b3868b250e15425c9cb931eae319284dc04501d2039c19c909aa51743e40385289802a004c08552878dea158c2b0854506ee4a1632090d8a50713bc27f52818d2a13e293fc65f0fd149f6026915fa2be1e1a93dc67124f3183c24c527782de497293ac8a7027949ce0ae855d027949c601b80a700d949be7b885828b3b156c27187ea8b2f165c25f859ca4db05541548082a4d7041407d806ca4d300cc7815229806e48a287ec5cb21f9499e1628298901b20342c347f98ff2212a932c60108e607f23d8c7b11095498e80084f8a4c304ac92fc34f01c946460599190a4bb12fc1da925b829e49660108298a4af057492ac03300fd099e1c78266a4a7033c928c3b5029d48a626d9228a49f1b3437c4fb780be3f0a128c027203209441c2426784ce3edc22d411581e6071408a470f8e1e131a0edc1db037549362198750a497004c00e823ea4931b4437d4877886e21da923c6d50afe1ca2922c6d507220f6c1a344578852115a921c6cf23310f060a283c0a483133427f512180f2068c2af9121014148fe2b0923ea2230124102862d222148fe27884c6a47b00c491dc2af010148e61648098983f17cc60f523580aa0282917c71b0d0948b69168f8ca38317d48e0521f82e247962b38594a38311ec39f8776a3331bec7e484548bc31784777518d807e063404c515b8ada40460b98f8c9f1f031c0754f4780563c0e0b1807e9dff1c6c2e585929def159c0a74eef89e2404274fc16b1f1d39ae008878a9c5b1e7441a4ddd89e2179c3ad81950b89) (ReplayFast.packedGroup 6 0x137e26f8bf50ab201343d78b088ab300cc23f8079066e0cd43bc85590f0e46aa3d7c363184604ec5d087ad82ee47aa3d4c0fb037515661b18c2309ae00cc23f8079066e0cd43bc878723ba1a0c3138bd689bf0d8c611813b1742135c572803308fe01e419b832f066a0ae434186850dbe186439a86c70ab22c2402680111cd61e5c0a984de8ab30d8c6118c150942018c2f883eb816e141a09dc363006611fc03c833706660cd409d815302b6308c1f58c290346157c0a187ad0f5e00443c68799009a2c2401c808123b20a7416e8295004244a21f5c3630276056c61184d702a61ea4574413b866e0ccc92a87871e9a05042ac813b032a22a43c787f700f211fc735804d00aa2ba41b18331182a31545878c5d09ae178c092818303ee1664226871b07d52ba619b833315d22bf40cb92551fd604ea57ec47f00f24efc5de4ae982aa056c5da4ae7a3ba0a84538c78f0f8a4ee2430c4d726c1208613f80728fa3156c2d746a9876a49640a443b1819e3d8c237816b076a0ad49c5829908320a5c0d3801d002e0d3c12843658a2a4f0a1b1c36300f21aa43e893c909de11fc4108e6b24aa012c3c7878d0fee3dbc5d483650072220c5de8861076230541f38bfb104702dc7ae43b195ce05d441183b090c309cc7d34823819e00e408d886101ce042c28a81b110450ec60ba832f07620e143208fd890c3033c07f810701ce3e3428a856d10473d3c62e43b1819e00e41978333066249841c283b1029e29c42b8856f06ae1b1a410c15302ce058c1978ae7175230545de83650072033c7b1926121f11f4635493c906c600cc23f8079066e0cd402a84e9002239ac3cb815302c648d40ca87d10d562e5a3e8c4ef1f1a12fc44446ab816a414a354d3c906c600cc23f8079066e0cd4354805509d20044735879702c648d40ca84a315ea2bf445085ff25491aa69e48363006611fc03c8337066a2ea4587804d0ef239ac3c3815302ce058c0408c15177a0a742ff925d25051a8e097925e87cf0a941f34665855608721b2c0b51fc10d8e9e48ae909422ea457484a100f20d8c1b2847f009639ac0b18bbc86cb2eb401c807d025a441a1b1cbad15d21394019847f00f21aa435186ab024a4f0c74f851506c6012c02a8fe101660d943c5878d0f121e447be8f6f105a124462e85cd0ab64c342c088290b06197432c816723f50d9601c807117f6477413f8bde86c71394019847f00f20cdc354836506c61a8c35583350ef200443c388070f2e020424880a30142065445085591042199432c882310c21f4430b91dd05c52eb657484a727922f0c5d68af497872ba423f8079278a39ac0b184a715f92eb623f8079175a059c9e28e6a975b2ba401993c5175a129c5844bad82d6033c272847f00f20cdc19a80110f2e028458bc19526852ba69e4803308fe01e419b8335175a033c627815302ce058c60d8bc3275a3d8c63784eb15d22c5c026877900221e1c3cb808101460a749de4ae995d200cc1978039024a498407290f925160d547f0825b17ca02cc60191dd05421e3c3e293b2989f11fc03c8e6b00aa313a9e4c15d24ae3fac9e053c785d64c229e2c055009a2c3a9e1c039024a21b29e0c337066645e29dfc0551cd70cdc19a80331cd649527eccfd90d154ef616e9308a777178c2ca5191819e053c7c684410072049499091909ed7494c1da86850d0646f42b782990dbe3daa98cc04526314ee619a83310062087289dc047227540260219008a76f05dc83153b58b0e12dc33a53b3866a0cc4018821687cf0ccc198816108a60f9a9d8c56702fa166a7b1c16f1ec54eb60d593aca75f0ad41d782e905254eb62b6816f02954eae1d782969fc300e47f053a98ada091a9d3c637225a17029d2d0f100e14e8e15493a1a66a40049ac539f804a0a529cec4830b61035e06b8026a737013487653998ab61612165c2cb22d91fce24487f2a72f13648c6818d007e033c2b390bb01ce166c371839f057a0d6a9cad33d1ead3d063168f40a72712042ad84e70fd13a7e2b68e9ea7230b147bc51e58ab6161a0d4c4d923c9051e0a381a890ab067c27585cf0ab621529c7c0cf02a14e3627580a0a3eb067c8fa450189da1402961c0ab2585120e21787090756120c3a8538b819e05229c4c5430b81445e17591169c5f1c143944d439a8638ba9c3c3970df54e161cc8ac4a7070e5c37e536b885e4daa9c0c10703793e963f78fa4a6ff0e3c8ccc6d123314df636586faa6f71b5c1a3537987364dde371835aa6eb03ec0da53738e021d529b8c4e524fb49f489347fd8ffa3fdc3a848b391661f841a2523b9c5a47627f4c03324763fa488d536f9cd60202988c55d26223fac041536d8e121d529b5c7090b4e1d529b3d36702794da613f80baa0e741cc3c65367896202829b2c7410d094d8e7e68060a6c31d2c342535f91a2009a7a2c0ab1e894d76001813c9fcf00e47f34f77861e3ddc041485590aa16ba9adc0a5033a0c2a9acc16301054d5e0c580e6a6ab00ec1a6827b046d4d4e77a82a51b154d461608ac2a69f05ec04c534d854a4d2e0b38082a69300c48ee52518ace49429a3c52d0aad1d263a486c6a08f159c0be9046a68b0984150830ea6870ed40a4525382ea494a9a0c34d04fa08da99fc1731f054cf616e90bca58313ac960533b833a0c2299cc2c1012d4cce0209332a66f))) (q (ReplayFast.packedGroup 6 0x4a1a9bfc52326fd2b1e2968ac68ff31fe41f8537f81a21eba9bcd06b0b093e4e2f3903b1f2640dc2b485411ddd4c9e0209326959b222c566536f8b9a3352819c041057a40ca339c2a70e46059433948678c0a219c31d531185824c420a1c021018e050a9b6c07b26d94aae09592aaa6db157c8df9168916300ec458534f8876102c23e40d381a6009a9a1c339067a08f2993c2d326214c4e19f833901d54c2e3ad930aa623062c048530b8bce1dd2980c0390236033407352fd8a724b960968552a5c314e42a9426b84f609ac1c252d382ea053a956c0fb07094aae1a89292896b0a9c25a5287840a4a1a952c27f1f4d4a5608d80cd02154a1e15d9318a4c3066492e47718b7a1dc288fc03b04f6447a92fc021046d29c615d8a70958f0d54563525d82ae1fd2837d06f1636128c629506f894e128458a505f854e41ba0a1d05f0285481e2ae9206a4b317242a485c49087210c2c45243819a48d606885448fb313643ec520b89b205ec82b520782b2160a8fdc52d272d47b626c934e84b3082412c51eb819e05d407351dd84e647663228650a3670b4c98c424184da09028d5c0d302a146462e592daa31b14540868552a2f719147cc516da01619d28b4c1990abe16ba851c2c1076a05e492e929521460262894c0cf02e6039a892c0cf02ea4a4a0a6c567029941ce2f990728d0f01ec34351218ada4e3a0d4c5f30351447e1a88236a22310ec23e510982e64e2a338c67118d141ee0b285cf214a210c3fa50738b324ab42cb506382c2074a812c567240d3dae11a91b2989f05840b38e82971f4e3c0c94b898aba05742c24b71897e1a125b6c55d0ab6330a5b3c74b0d012d8e167886096bb058c7a74ae389761a12343c55f0fd118be2ae855b1c8d187e2af85f9833204fa26fc48f0b110cbe19f833b029d0046008832f09be0afc5b344df865e0a7401980810f1e1f142fc84df2766183c12d86528bf30cbc00882b916d9156622683e78c0207da197cb5d07ce00445b18b890bf213342ac8b6d189e2dc41528ae3065e00cc040878b1efa1cfc343860f09be12445b385150c5e187c97e4b6396ba13342ac801116da313c5b882a506660cc40198167010a1e3c3fb922f07dd2d762ac8011189e2dc41f38b5d15d22e225aecb6d17020a9403e816727922d740b58e9f13862e3c05f855b0b9a4f0c28a926e87cf15640088b6d16c60f9c6278b7087cf00cc1f34f638ace494a7aec0cf02ea01141aa80ec9e6315c48d44e6b853245a414a4c6f8a2a307a634c5d126153176010814895e320b498643e7854a0f9c839808094e301141aa92d28ab300446278b710ab22e0426686830c1e29c43138b668ab300442ac84a715e1313e0088ae3065e21845c493c916ba30a60ba925d189d308e931807e98370064012823698131b9c1ad4beb8dee041c1c24b7b8dea192a411c64706491566008855915ca2d9a2acc01115c615645b88337065e0cd4019847f00ee0aac5388c1b0102183c0a9815b02c21e1c3f68b5d16c61de402591908ab32184411855900222dc400881671836458c5b348238ab2302461186830c1e29c43138bea8ab330a4008803908fe01dc142855916c6058c735804b10462e042508b7a989f033c0ba8f6a985300445c44c09802211fc03b84bd18122e249e48b7116ba059c06780391cd6012c01381670022306c1028b66983700cc03f878f0fee0ccc19882ab14e20fbc307871b0d0130260088c08982b0d5411c4c09897e2e249e4925316b9300e275912097eb0e4c9214be582b247b25efc30526fd2f5e2728f3097a705749884bc9a5ca06da5e1c15924152ef6278911e976b01dc8124bb182b24c9a5d6c6cd0df52ea6158928684670aa41194ba180724982043c5fb010d076e22281da91170cc44454b9d85864eaa5cbc03b26252c76217936c86931b441a44b0989da41ea581c2bb26012bf62fd92aa95cf0acc88847af8ad2442224dc4d923191026204937886c7010c970413b89aa126a008c13b058621840088363163a128c62a401182760b0c430801089bf00cc573401189be0d8c6048c5506c600cc23f8079066e0cd402a84e90ef200443c382dd23ba1eba26fc13b058621841b184df18a91566059846f0659137e09d82c306c600cc23f805509d2004416e930922de2ec405991e7179104ee26f813b1612156415f8afc8ab32c0c26b916d0ab12c2609d8b0300662c2414e82bf01021e3c3e2829d17be4ee4307918a961344942acc13b1606135c2ac84df00662c24040878f0f8a2c245ef917b27712c2615282ab17a504ee09d8b038ab2137c1b1803308fe01e419b833518120a9404087870ef2015462a401180f20cdc19a80110f2e028a09dc4df027600cc23f8079066e0cd402a84e90ef2004473587870f2e054c0408f5701420aac16e819520c63cfc5ce4afd806611fc03c8337066a2c3c5ef804d05564dba574c4d72391156615c855895cb0a14332c6270ca515662ac866509ae137c341916d0c1e2f7c538c033055629c4040466586c631522acc03308fe01e419b833500aa1de43c391ab09be1284019847f00f20cdc19a80550ef21efc57284d715d21564019833506621a0c8b6860f094619945814ae9866a0cc4341916d0c1e19945f24ae589420d8c634855909462c723d7cf3f17d515662668285016e0cb4283876b0d09) (q (ReplayFast.packedGroup 6 0x2e9619d90251fda2e9425394ef15ed45868b08786a9e30cec19f8195032e067c5d29075188d486619e833b05720a627d5c33d06724862585c53126251c2e3438b0b094a30c2343c4a71f55032e2af81990ba2138c01592eb02aa003c06580c9224e1e1c3c68f4d109a1a1c3dc861f22d216c438581d3084a1d44252883f916a20fc29f54eb97fa12942508b0717ee14c4a7554ef8a5a53aaa76c389078a3ff441254e782fa539aa75c039025a4c4aa74c6d71ff9539e2b3832ea9cb13cc06054e382aa38faa70c75f1ee94b4e25f9252906f1ed40e843b9819e0ee4969477b82ca1dea3c0c781106e1472a6fc4710edd537637386c6a9b7183ca6a54d9a326326aa59d18b296635a63118d68a9af033c0c954d5808e14c424c54d382aa38da242c4850ca15346261859aa3ef0ad46ef82970042005c10483af01da039c1a791f68973157c25c861ea99f129466654cd8b8a151c2e454b9a9721e2aa65c62d0ca5532644b924ea98f00543d754c58a2a47be26991eea44f136c91351c989ae0ae48e454c3819e4b4aa60c39704c51dee391858888a311443bd52bd80624af2a5fd0f100d952f615882af1d3552ee5968b2b070952e67be8490a93f058ca4f54b7831e47a2a5acc0926ee1a02a59c52d183d3ed614b8145261247323a4d0f1246d1cde39b874895832b044ff464f8dea1abc35d864e9bbf0ad414a46b98d723ed26dcd263010136c66d88db902c2377a292c52501a2039a7f2cfe502c605546604f0583021d2c2104e4d87760a6a718ce3102b6059c7264e319c620574782540ba81638c40b08e10a96344f40a74275882203aa134c27504d20e12453c197114e4c0a745d4b102c2059c74554b19cde058c7824ac782522b1aa57c55d0b0d09560b8932084a3094412a8384a95b057445454aba1fe39aaa54c039025a3e9c00d80eb082a039a9ddc56103064eea6d8c16302ce36c2a53c1991b59529623d930aa9470114a1754a189d23bf2a42d2992909440e29685f122064be2a4fc1551c995276067816b01c9526e27484eb1df55266745815d1c21525e10580fb0aed0ffe1ff80eca92b15b4929549380963e9aa48c72f0d8d523e12d847b06493f967f28cd2a91b0ec4662548ba6fe1b1aa44c19f2111521e01c87c780de1f1c0395485870a0bb41959483887a1a42a40c04b254951b65b48f5717c10bb6176946ca8ff05d47c6547d88be43e2a3dc471261551e62388776a8ef0ce419e8236a8eb4edc0ca9088a8e71bd43285471816e51be1429328a8db0bbc1c2546b85d60c9aa34cf5705ba514aa33c28508e2511a928c17d24a151960b0816319f9518e15a9308a8c33ccc32953e986724fa2a2fc2eb053551762f38eeea8b71d6c89c5455869e51541c25459856a514aa2bd1171ca951563b18690a8a711c419247c388f61f0aa28c16702b63912a1ac16b2869513e628944d89462c6296ac39725a91e7e3cf8676a89713ac3f45449858e0c92a23c2eb056a0c92a22c2b521c9193e31a864ea887007400b806ca8830ffc14c543f8de61a32a1ec55b0b010ec692984c5076150ee010801701d950e625b8580a86f130c25f8502a77304a40c1852d27721082a1ac0cf222950ce1598298a863150c0d685c2a85f033c9e74c15858e3052a16c51510d950a63798774a10306ac0b783b521011e7e019879ea84f07f407d81f8a83f43a488b941f2852509aa15c4490ee9509e23d865b091a506c58d8b190c021ddca1387750e1a09c43ae8f33024e155c2aa86e10a1e041c36381fb04160c7c8725429a22e507c2509429055e337aa14c47b00661234040878b1efa50a413886010eea1bcc3ae8cdf1622446c0939076a85311ec32d94278c0250843bb5425824e44caa11cf3102a1507ea0d84a70946507c88b9423055e3ac2a11d117009a00cc828878b1f9a3df425184a708f6196c24686010eee508412d8061021a155c28a911b1d615086a0e86df0ca5507e25184a7283637ba11cc62b0dc608e2a0ec6530ca2182431a541b8c0602e4283541985ba065404f4505898212f42825417825e505629985569fbb14ac7ee45f7899617dc94154138e3615e43bb844d03a944961aa9124a8231184a07c75f0ee946de0ca91b6a733173c9cc540d831e165aa05c15b02aa39ba946c18f251950263008774829b05c40a6540788e605bc0fb44218bea1082a02c1290bea060c2cb81f7081203a29e7c1290a5a4f3a124c04504914bae0aa92eb27f1081e2458207004d500e2a28552a803179c9ffc5430aa94ff65f38be921a94fee90680eaa7f3055485753f78dfa4fd64578750a7e7143c2a253f1825a2b1a8c8c515232213e29a3c12d268d4fbe226930aa7db096c7d353eb85423ada9f4c39b07094f9e20582daa7cb18dc34553e384fe194a9f0c33b067a0a6a7aac03b1ea9413694d904ca63b010498e53df8a2a446a9ebc24127ad178e2f185610d654f760bf80e486b314cc1ac80eaa7b7407c33b50ad8c0242b29ecc35101d14f5e1a883a6a63b0b4c98e53d5854e1c8c33b53d3869e0e9a9e8d0d5026201ca9e7c18301cd4f360c0835501d14f2e2a1901ca793049c2ab53c58ace4c829dfc2bb108d4ef61398beb0aa94ee69bb80e8a75b06649d653b3832a4eda443c5cf214a059444353ad82ae073a9d5c6410d1546ce0c5835523660084949539784b6) (ReplayFast.packedGroup 6 0x5072779c4a11df93b368448efc8fd302b40bf9154801713ac03c8f510fd2002c8764ea380e645448e6822701c9378623c91ac9aff06cc1dd912099ff49bc3c78515201649ea221c44300c63b346bf8de119fe3bec02a93131de6465c78384e529aa459c298812d0c5a12ec751923d0f0e3d444098f5705ba154c897868ea9e714c48a4549b814e04cc4104f67905a3d9c4154ecd9d9a4c4e221806309423bea766d13f1de533fe7668cfea33f11ec8bf4ecd8886018c2528efa985b02ac2814c2b857a3d12221c4ef1112132477984430d564c4a221c4cf1d9a4bd417a80bb099e35fc2668f071d9a1324779803325fe1e1c4098f510bfa12ec17a8c2d185647746f08efb293601547ab82dd207e1a3c34884430c6e43c48cf54f189de2222766cecd29e249b477954f1a5ea02dc989ccff09463bea058c03f016149b602393128be317c4265852d24d94f1e15a93c6a9d700f403653eb85524faa8a8c01522a142fe15d90bea9cf059c95e54bb87ee0a62a5cce1f1dae068c6e74233802a006c037410584660412a36c01d002e01ba8cad1952691516e15082a91d814f762228bea97eb10ac5fa53b19b060154695538d806652e4042533b855e0aa47485175806645d42485339a676028a989c5311cd949b62b381770b2948e65ae81632446212c00092198f223c0a909c2c120110ee62b883b887ff00f406781770a6a484c1ff93b0a3ff067c2e6855b0b0621044258f6f1ea21ef441880a503a60bf498644219f3a060c56d8409084104ee307813aa38b14548e242d985b22b0a8f0c03f0e89474e01f902582fe1d127b3c7ab1ea2229a0c8c191267131960c58f82989713c4a2d46738ba61a5499a882d20fa3ffc3394c2585b24d9260bc5eb250530460ae912697e3065c8444be181061e3c3c6900b1ede216642c867487ff063c06783ff20491ece0bf80a70a6d05a61a381690f661f8a22bc1c308ad2f665ec82a505423a6a5eccec505563a42571cae30d212f5e0228355047d2f3e24384d1247d2efe01d91ff00e10bfe17f8454847700ec11d839d04d643e40694bb982ba01fa5d5c041247127b6026938c93d727c44f682fd13d52e8e0ce8c3895b7060c09491d2827b1eac09e46c3807e05fc5d2421184221b0c56d8ba306764c1c93393e117b62cf49a487871ea20b745bb8f5718612e9619c833f1fb52e8e90c8bf6972713947f84b9180723d9a56dc21115b61c2a5b4c339067e00fc9ee4adb80722b6a5b2c13322652cae26b923e96471b141bb8b0b8a8a44ca56dcadb09422df257fc12526252b6e361926706764c1c0ce81252626145419f833901ca05ac0c1815309422f842508035168601fc3c3878d1ede2eac62b88a90aba317c56ad06b0b0d287628a87d782664522361c19d06720cfc3618b230fae2d6401b817f1ecd1f5e1088c4b006629fc5dc80810f0e3d445c946c38422129c6254211808e06740948b0a833b29fc0ce86c329d6288414e87d716b22f3c5c987950f124d240418bf102c20aec10847d7a9d60bd4510829d0d8613cc06086950fae2b54184825b177e12949948afe8faf1f5c59594eb14420a7434a8a1d15b613e42708b7c965753ac510829d0d2a287456d882d10661e248099349010612d41848b69272e08423ebd4eb14420a7434a8a1d15b6174c2e88b8b17222cac18587d70f1249b45d24b2b86e60ddc2298b7329ce06d44024adb89ca2b6c5eb80a50f1e1e24809882d0616071c27c4adb8f2a1e6c7a88789202620ac041830b039613e250ed4eb0d2a288414e86c306e60ddc5978b2709ca2b6c9ad80a508a63d4459c882b266a13e45a88a1d29e52b6e593819716552b563ea8f510fae1e243618b2f17ae2d9250ed4e70369067656d819c94271a243284a0b89a6189433f419d8d8653ac19e833b260e0a6c16e819d16722f649a487871ea22dcc7ab8c1684230cec0b18155184a40945d1419d95aa1b0c1ba837306d60ddc19d819d02c2055c0b294bb204a2d420ced4eb15aa114c17a837306d611f436184f3033a0304509419d982253ac56a8453067a0cec14d82dd14424c1c17a837306d611f45dc871b0cf61b0ca7582f509e60ce40608a0b143a08440418b33164e084c7ab819d060d08463c7878720261fdc7a88307042251b2608d4eb15aa114c19e833b05360b74510930705ea0dcc1b5847d17721b0c279833916862f840b080830f1e404c183825b0182284ca7e867b14392ee614e8a2095b70b0c5104ad5aa0a46d45dc46c3a4ce44fca7586c31772312c618869509c22ddc51094f100aa0b040508c110f36404c25a8a7f867a0cec8f046c38d861adc89f94eb2a0a541c106863505ea0dcc1b58a21058211f4250833b0672319460b861308a62b5456d8a7f1439541e25094ff17c154162508bbeaa0700dc19e833905a609fc11b55018cf618d2a7fc33b2185288619e833b0531284e19d83391416284c1e88a20a4cf0cf419d926694ff0f3c0448a7ea9fb27b41098a0aa197030c86554eba8be53aaa7dc48700864062a7cd07d09ca01e42e981590aba4cd43f5865f0b0953de27281971fea3d44415879520fa013403c85d302b215745f293350b0a003c32f87eaa9eb0adc24d545f867a0ceca2f54f38ba220145aa4b2b832a0cec19f8b271656067c0a8856d16a944f61b9837706760cfc0a4913d065d))))) (q (q (q (ReplayFast.packedGroup 6 0xa4a06ec0dd01b23e245ca94f30ca554760318cf7094a3bb2a79c39f2216026425d8690a9a3008414d54b1939a27042d389d2a8cb39d42e88f10a4331be483fc8af163913ee7e0843b01ae054c9c584fa9f07136c33f44fb81ae3e2414b839f01ae3c1c5ca8f8920fe07bc3b5921922161a440a984bb1f0613ec06180690ca54d4e0968288a433350c81f918b2216135c34251f58976534283fc1531f8210ec7c480d701be0e7c094938b23ea350c83f8596a22748648898e7502ae38da90ccef11c52056473351f5a3ea2e543b651f5873e4ddc06b90c2a22705940af8e06a1b712ec25f85c4a0e341c4221507fa07a4dda7e0cf07073e0b9a7c4cf07073e10e41734f079e0e0e7c1ad86af06723dfc2328c0901ae3ccc3258b7104a60a6a783c0d71e0d3b2e60981671889309e83f806297971bcc3b6483d81ee16ac41e4bab88761ae25cac6f3087a4fa25b8c4390dea095c9f446b9836a0526a58814881af10dc1cf80d705cf04a423e42cb8afe15f44ca40d7886e0e7c06b835b0d5e4fa460482710c8a192a159d4651999051ea6086cb1f821be206bc43702520b2c0dd81470bce035a0a3c39f086e04a423e82b327d1035e21b81290596051c1c082050376412426080d7025a016a165c2cb073e10dc094847d0567081415982e685970e7c21b812908fa081408693e90d7221dc06c93b71f1a0acc06e84c5097e15b47cd80d717560c5c02591130c1e309c16585cb0ed62dc47658b9516622d4c59d8b2916b6067c3918a4e972b2e545e591f517192e565ca91f517a23e245db4b95972a2dd47c4c2b10e462992765cc2708862d5c63e8c831d8f0ac4762c72317c10b2e37986af0eda0b2c3a64c27984e2cc45a981651675309e7628c2702c22f2a762c16302ce2eda751c71110ed3a3e9a982a7055235da06bc0dd01ad396e09494f28de3157437885cd1f1135ae039915121b63a8a41bc197115220da674cce900c635ac97a4e1da432212a674ce1d19d212947634e1daa3e3b140238d6b025a01cc8a8828704fe14c4a6a8c0901d5373686a87c69ad73b1ca8e8dcd1ad602aca9480629b9b3b1c6e695231d8a00cc70e8ecb2a3a0154a948063016a396c93481630f0e1e2c7a88f7d21da110c27685e524821214a968491269e183c9f18e8eaa5b1794a8e952b8a2a4b6aa94d52309423b12a91d5231cb65474a93c13329e5548ea918d6b037e030470e8ecb1b9a547401e8e6d0a2a48e422195258992305aa91cc1d2a39548632f9398aa3b547405f952324da3b12a8ed13f2a463b1270ed51d1d8a38748a78d6aaa3b548470e8d6b015633a48a7951d1d893876a928fed1c395496a918fed1d89548ea8e8ce89c3b3b14a9180b51cb637340198ec723ce3872a91cec52a43018ca8fc4a11d8d38763d68e1caa3b128c763551b809a2152a8cc4cf1111473e01991cf21d9545e27692f89f173d1c0b18f8aa9f3005c8a5400f89ca065c5f280a1001e1e547a8882b29f154567ab951385ba21ba9e5d30b226647749e5502389e2408c7f8551185d60a5aa87c227245954361e187268ea710cc37d88af0ea5542e13f9328aa1314c496d534f8c264d3aa83c1530e8954167f68ee2a923005400d843721aa01c2915c75f088a1712735c6d12462188e9158894843f1a0c34286230c32524210cc02d00c1001610f800504311c5e38b8e6a90b341f47ff88588d7b1ac435e8634a4f749ec37d54fd8e121d42a50c7510d36220445b543386f20db41445405858a126a9eec18b24254eee29693baa59705544548787259506a629681a8a787015c86a537d808613542788ea4a6c713b427f534f855e4e32752c4871d494b7e2b8856f22014a565dc815d25bd49ee951869aa45b0e749bb472d849a4f72395c72b0d3e1cb222ec339073a0e1222cc45d06ba1162568c3e307a62b428e8c1f108f9471e1df829aa35b1b447decfbd24612b4e1e383dd07ae2b4a716d0ed1c5a31a26f0c6011bc130b62678c2c87ff13441ff44578722115a1acc04506b145ee296940484b30bc412c513184da45ea859c1d9269d1aa616186a8a09b033c9164fab80923eaa57fc03915fd309626d8c249e0f0814a1945e3835e178a77ec4f120993bd602b92949d9b0e5c9be41db81f6076a5e2c19d178931de1088c769b0313c48984d01806a42ca242cefd090a018c6c085ff235a132477a84a31a02378e05a85069b0346b46c08de29cdf02dc97b4d81890a018c2658e6f099e36042648ef51d1649543c38f070886528424280630bca204c7a884bf09763b340ca85c11dfa14e402a8f57238e127a783cf511e0d46b624294f100c545563c4934893bf17f44ef4ef384c200ac9a485090f1600249b14ea5813a45122e3c7570d1512167798ef5090a44fc6c044859dfa45548d68485094a3402242cef31dea3fb401e807d0a6204b480384850326039c074801b0dce01c42e391d0890b3bcc77a8531200e04b401e84e1019e03ac373927b1d4a0d6c0188553073a01fc29c8fa70f0e012c4098484a4f73bcc77a85310c5a401a8d6d1551dfa3bcc77a84a51a0201f46f1805521d246b43c38f5125720b7493d903ea62745dc8a4527b8a62459c9e184bb01f946b6041916b020945568aa8e6f1de63bd48d68fed1c6146b602381290a6221b28aacef31dea06fc7f68e8a9e0f067c7664efb8a56) (q (ReplayFast.packedGroup 6 0x380c2888a970e262e447089163153e38025c8c7130a222a6c70182a3054e380454a8e04953f0a7c6128e04953b062c82b4a978a220a7454d8e031a6e0a8415482a51c0238447028a93840a189c5eb45119c1214447008a971c0e3d047058a93094a32ca54bce091526128c6594a938a2238045498e091856419454b8e06952714447008d3704fe2a4ca658e06952738245498a978942382a549c0330a22380470484ef1b42476c16e8205207a0a549df869094db02ec97a451194da382c27785111c2213344444a6d8a22384470484a5094232cc8cb8e068a23144469b8a6d19662a4c7038a9d152e382a54ec4d529e12a4e5368a9d196529b62888d3714da382c70484a1227e381a536c51114da34da288c5110e2732cc54f8cb3152e49b470545119c12144470386130942382c0968a6b04691446704803117362e64243803d1722382c73684c9152613bc6d080810f0e131c7a885111eae440416e87130d212e467048a9b1c064d2434a84e10f1e1e24809882d1fda13e470685cd1c1e2dbe278875b21264c2a583d20301d52a6e5838a9a966f150c0da4b07960e51c46594b079c1249b42518e0695ff0abc8284a9f9c0e2a762518e089537382c54d8a9719652a6e14282eb1c12128470391671f4e12ec00e91390536377c4234a99850a02a49944a97894a382254ac27f250d2a4e264849695231c8c8b947df80f2512a1a2c33108521f7c1a24a8982223f149184a8787ca1ca2542c44522a52a0e22292ac868b1b5c1ed834491670d7c1b386d707b622cc80246938672035c202837f0706049c85a4361828a06da084c1090d25071607981c506c12a0607a811294fb03d4286853f1f72044a3bfc4031e011ca636a83470fc61dfc41d88ad0a361a9c394413b8a2a04ea53dc0e701d60d540c9406f80de016402b93d080df01b40378273026129e6307823494ef01346014a75833e2702535c51525e1299e2ad85cd22e5295e7a989ec94a7517c05546c38e36425a19fc155032e2702055c33f0156301458384a517f90cfe19e86c317aa00ec19c827f046e0a747d58bf714ce183c0558c05033a2bfc52e851502a605fc9c68b36815713bc0558a770a0502ae5358b0714ea2ecc5fe8a5717ee0dcc1bb833b067e02ac59b8b6f0066479c02a8b9f14a605243ca815322c929de5358b070d862f5401d8a7517662ff452b8bf70996133c80d8c0b166e012c5b78163006646c45294a758bfe29ac6f18b0694af1b0c7a08bd494a713a419d833f21da02845f88a568d872dbc3618b370062288414e833d067602043c38f5105360b745294a57973e065483a8c0e8d87295c361819d180a29b62778c2c94af2c1c5368c0514ae2cdc53a84a717ed29d6a7d837506ee016a52bca6d180a2c1c0168a21053a0cf419d807d14ea0a6c5b7878705ba013452b4a7581022cda537c4cd29e129b65838a6ba9e213245fb84a317f929a60568f789133226482847d18b9e1f42533c03b2685297619c833f1721296e1c691ac94af3d4495c4a55a0ba19da529cf5717f9108e21880f30fcd08d60198ff30921089611a82250dce0ce47b58423148f1c643f94a438ada530a520c487097a1a1431a44fb9d9a0e5c7e540d781ae1184238839f09f64fa41aa935328e513ee06b840507e613ea4e5c6cf0df1271673e94e31b1d0a4e1498d86916f030c37680ba915f00dc0484755a93e5262376c4cf01311b66a2d8d9d054635922ead4c3077246a227dc2090531108e262802686f3194c7a1864885cf00dc8074293a9a639d2132ce891b360554725422391b6231417d88c081af3c1c1cf80d706f20b9a0f7c3d51c5d03de37c8f870ba903767c385d881af036427d8fc10876108c1be8f89172a3c1c06b80df073e0ce407b9377041a1dac06e869f052640740f7822303421b64548822f04c91b6606f81ef0d3e088c14986cf148e2a1c541936b045e22d452b8897270507be54086cf151906864e586cf13a1037678380f70ed6037406c84fb1f8210ec1be8b9501ae0ce40f7901d034204b405d4333a1b64d8a0d0d4b10342271a0f7c4fb01b22a3427d8fc1087603645ca80d71f1203dc2118f0714f20e7c9bb90b9149a2a742d38709073e4ddc106950f03de07ac13242938d9a1b6454240f7972a03dc3b641ef93a2068690c89d281ef0e7c457910b01ba036427d8fc10876108c7c48b951e0e035c06f81ef0eaa03dc5338a4114de29b453586d90342294c9c388931fee4dcc2d5854914d10686113943300d2271207bc39f01be108c885875501ee2a545418a911e6a1bb414940f7873e108c88587550da603dc54b8a7714962a640d08a59044e50cc03489ce83431c1419981a081ef0e7c211910b0eaa03dc45b8a7c81ef1b4c2118333116e2a7452886eb148629741218397270e224c3f380f70a922a22521c227286601a44e948b78cd23cd445a88b7112e220434b869909e60bec92789d114b601a4062475594f62a7c5498a9b0e121d543a848af81ae3e2414b4755a99222d2376c6cf0daa2a6a1d6cff716390a4e45786f884cb293454e8a6d152e296c9b5824305f622d4a5087c909e6099402e80c28447290c53e8a790b4e1d5445a8897249e4e0c53a822f14a9037609680dc8343090c3768397270e224c3f78ff70fce0eb40d0937281bb0e7c7c48f0701ae03741448223044e) (ReplayFast.packedGroup 6 0x555e49683db126155562fe8504aaa735543918d4ca6cf10cca504a47887a291a708c15526cd0d861d28e1083af075c1b0441986361062568c3dd15a1064626c8190aaa313bc9205129807e44a2a2ac33928a93ed67cd8fb4a9d30f44a7451f7a7c247da9dec287277912e603d84b8a7fb09fc9fe554786420a52967c8d3091e23324cad547132920ee0d185108fc74b3c41d87e2aa9f06b49c4554d894e343aaa5d54b03d207c445e554b804a006400f8023121607949af422587e60892523c4c506fa10dc523499f933a123c4d9495f936a123c4cf491f92be123c4ac491b923e123c48d5549853a0a62aa3c48f134955164d7848f1331550e1608846aa8300c4293553f8dce18d211ec02500321b7c11e54838872520aa9ec669129554ee00c802301ca152c0765539935e19bc4dc5441882651027d6c019003e3eb2a9bc4bd09821a3ca9ac6470cfd54ce1fc840d053154c61088c38aa5f10dc14d552d8de61c343f94d5f8af2242a5eccbd91aee35b414f8d5eaa53121c6839523890e3c442528f0aaa3f0574714550f833e478aa7dc65f2725441e00c801f220d496626284c124b118ee1b4863aa9e701548e7423d8dc608f2a71d22d073a442c7c154d392ce0f444bb5209a4122612a64d4bb12860f344b354bb878e0f1449f54b1a93e24fc4ba83d312c9527ea4f894107c62602a4fc3cd07a22542a4cc4bd003202542058092a8b7174c80042d7897a189c16b544b918e0f14464543b9196237c1ed88c6a7b7079c2ab43a7824e0e9a938c13324e1457e01982a522be02029b3c00d00123d347a89366a7a3009414c525b876a0b0c92d53bf8f2a2024248538789ce01540cf80a123e347c43fa5367832e4d9a9c1c1a7235544162459104a6e70bbc437536ba9a2053a9b2c36310fa145430793db0b0d4d56179829b052a0ebc16d5353807a1f1a57dc3a515f54d0e21d81d908f94c6638092469f933f24881530788720c6c9564263860a098c1b3845aa55b07ac85a528d889a0c144f55263840a0aec9aa523b8e221d32069c05701a548be1cc8fcf15892ede07f80fb0b912a0e1d1843915060e1407f85c895033ff422c40af8a1a2a04057851c862f0c5c5db51fd860a11528dfd1bf0b613e967d28892950f15fc54351e18cf643828d8c3930df911060a284410efd46a6209950e9f8f0e647e34d6b807235aa8b2c1e32169454e1d0831d08f9444610a888aa207109c22a50ff8736101423e50fb88721034189847ca19b0e4c22d8fc9175942ae1cc8baca1274354945442d81e610b283ac6f504ae0e1282ecffb22213e6634582570d2109a601882ab0101094e1c282691f32094c11b500189ca3d9c27c4ff3884e090c1c791fc9f971cbc33f425984b24e927bbc45302c23dda7e0c3ad10ad36e637b8554959b48ec9864a718aba057c15693db0b09180e3138a708767054c1d98cbf159a440c6608167197211cc3018129226607dc7e0877495f709345414af780664bfa2b2c5650e1e166a1d9c3b3159b14447f2816119722afe29685f325190ece1d98fcb1982059c7798cb8953711cc8bf43b3876632dc662941f1cb632ea293c4e51b710ece0a98fcb1982059c65c8cc507661a542938cb506aa0aec5668abe8a4f3f2c6608167197211cc662869526921e24416930d2616330a1d9cafb15ee0a7415482af196e32d4a0f8a71153632ec319852707653f2e7f68cbb094232f27e2c1ed00e13f062de844927013ee693193489f134bfc7c3d001250129e628a8a789e8b0b7498b4f078dee1532780c2c310c13bce239874122fd3a2634a82109cdb44048184e59821a39461508ef29c5f0dbc1b681ba82d315ec0b44e1181f611247a146798cf2131a13ac27501cd383e3a08e0d85861a12705d4bb013138260128e07886e10e414d4e05858a087a701c2dd21090ff61fe82989c030b545eb4de394b6263a6efd0ff0d8d368639787390fe534dea1990cc985b136c01f8173267e30b4061483f82f20b3480446a184860beca60469f887606ea29fc53f11261bec34f86a1107e1d4229fcff71f461d44353853e8d5305bc3544cb3a0fa48bc2c24c2d85a2403a615c285016643ec0374c0f82ee159c9db904d0375302e2d882dd0e9e1a42602c2a319d12ff6a55868497ef05cc8f04bd589b6131a17fc38f05fd2ede1d0824d051110660ee80ba87670d54023943b01da2f5c98c80d1019a18cc134845f076610625d9c62d14e12e6e8559280972308ec14e8d591736121414f8b911cb12e6626794f097232e447a28cd71e822e6473c413d827a1e525c8cb9120ca39e25cdc23b1ab24f7473c8b9b053a08ec6ac93dd1cf23d145c84b95852a0a5c10583b722ed2a560c58098847708ec15482a5090a0a8472c8a71055208ec1508e59172a2a547a08e78973f042477a4a95855208ec1508e59054a121454a82a904762e6e66b8b9989463a025cac2a1055208ec72c862d1cf20aa411d8b919d0e12847404a9fa50e03341354a9b876e42fa11dc2a104762a6c3128a9f0c4e395c2508e54953f189c7294a9b84760a7415082a5099a189c9b28e5084770a74340829d05420a943a0823a952f210484b443f876a0a6410585d4847739443408f9b260e10fc1028bb7144252ac54b8e670d0612f42668063008a08fc11d84a719952a5e26986828e27054c45445119536))) (q (ReplayFast.packedGroup 6 0x54ba1c7c06b0ece23821afc06b081e12f499f831d01c21d9c75188e1062f231c08d88c920fe0c5a18ec25d11990766370952c8223128c68b40f383b2078c0df825d119a22ec45f80e101e6231c1c581110f4e227c18bd23111b9097612e825b00d6122c24380250032122400f80230ece1dac46d88e126be23741cb86cf02361d4c90c88c511920cec388828d11860c046d086c70dbe1b8c11e88d3042619ac2478eae8603130494c411b82360d7a12ec8c10742145403584c5097a121c01280190912007c260802311b6382412e868b0c8e140c967876b26be13dc61c8f430a9a155c5db888c84bb1d9c035424586e611f20a3c4a31c19046e2cf85a32a72233a035c11b0916122455e806b028e230446f88db11960e3c3b788dd0dfa226c44f8881100647f44648fa90dce1abc34c4147897a2af40a384050d0a0fcc01184c5080e053ca4c806b063a11cc46f87f1117a39946ba81551c4d051e0a38abd07360c740f4ce0908f9051e0f4939f02362af40f4839b044601ac18e824505b6230446f88c5041a090c0a388dc848b12f47c241e9957a0e6c18e843903d211f2111c4bd0cfe442c34241e980d62af408d88c111be18043b688dd048a1a240a3864b041a3022035c11b1182237c55e811b062e0e6c18e84c5097a006400f88db04460c0421c88c321fe1014885867f2a7a234c14684850da623241ea8705117a552c07090b322ca07a446688bf00d622ec2c98579072a34743928c7f04ba10b44564abd91ba231c52d8abd0236230446d83011186088c46388df07a20a344644abd863a237c46e88c7258e3b3445d8f3507862af4a1d83d122ca10dc4644f3591ba296c4634ecd8236230446f8ecd11263fdc79a8fb69c1b12846774afb8da2492255ec8df118e0f9445e4943aaae24ea109c8c1118e084c46946afaa7a237a1afc5a7117d0c5e46088db060a232a08dc8df06be046c18b86ae90a7214c33489b1111625b2429c971111626da357c35f0fe2237a30bc94d07c625c218bc22b2a79046e1af865b11be122c243811b0d6e18d4a9e411b8c2e3f0c18b843906be196c24584870032007c42986350d5e01b408d90d490a7237ca9e835e8c2f214c46f835f0cb6557430b48539f86237c1af828d0fe3236c33688c28b57122c243953e86bf12f41af867f0d0a1fc42d5839d221516ae7e184bd06be1a1414688df258e16ac30b47f1897a38341af44478916122419c94dc86bf55542d5831d090e0d7c46d88cb11860c0c7708ed909423b9a1afc447078616ac1af88df1f860a3446588c90e0a3e943f888ad2aba1c9a223c447090a16ac1af88df1f860c7425e8019073a1a4c146809501c620064a183db127d111eaaa8c77088d1a4eaac94d2888f007c7e1824d063a0d7c14485ab10a600643b78447297d185e40088ca8b573f0c18e835f07420c5c21c88df097a006400f85ab0d0a23740368693118e185c1e183f51cd61c1446446178872007c7f0847c8b570e8418b8439003e16aca4c927108f916ae2d582db078610141fa88c711921c1473588dc8b570094461829901c60fcc46385ab11b9038e242810501c62af22d5c3e314b50d7e46f820d06be08ac11788dd1186231c1f1888a86bf237c7e185ab06be185c433c6890edd214e379876e8c2f083445d88cb11a623541c886d31e72214c44a8bad11b90d7e7e18439074216ac10688df063a22ec46986d306be1a243b688dd11c21c048558601112a11f4431950c8b57555425e867f18ee083446f8fc3049a131424384c1074a185c57d92992566234c45f80ff119e0d7c344876d150623842d5854b259e3c6a1afc6d311aa3ce446e886710a60d7c44a86fc95f731dc260929915f5185e46f876f0de6555425e867f18ee122c2448fc30eae1b1c3648689041a185c465828d100154f6469866911b54fd638493f524613f0e260869111be3f0c3b4801f004a0064011935f11ba1b2c46d84c10d1e191c37c88d3113613dc33488810d2d4a8e27b86969f87237c46588c511b60bf426088dd0d960e4c34786470df64a8c7e1552f804a54ba924c38d249154e624481070a894d0e262802302a24d0c0a752d587321bea963c6d70d9625ca0e6c0250032007c01188cb26be073445d50159eaa0b6a7d2c705084a0f2c1d5480191ba23241c986fb084a0f2c7d246cd8726116c40088970df61b2c36689b28ee3373c2508dd28cdf122408385450bce1dc230bc8df11aa237446988cb11861b2c1c9866f0c0a1bec96386169df73bec4a8953d12993beea9c866d0cd626ca18ecefb05ea122c24388df11b609e446e86cb0df2226c44f888110063f0c80a865b0cda18d446186e7063a0c4446388cb118a0e241ed9102a02b0bd446f88dd0d961be444d88810d32236a7e1c8db11a619a434c4f3586ce091480288e09df7237c46082f511b62374766889311363fdc4408efb1f861dbc4708f35118a0c4c461866d0d313f0e3b48a13065509161218245118a1a2446a4efb91be1db43bb8471004a008c00c801f26be230446d88dd097a130480a8a1309ee23141218ecd1136220417a869d0cb61b2c7e192d5041a3bec24380630d3a1c8c788955f89463c72aaec48b090e1b2436986cb0c6a26c277dc4c5097a121c77d8d7aaab7083432d8634aab30f6c1e58964a9db25fca768972a3fb0e3c21283cb23f9) (q (ReplayFast.packedGroup 6 0x176a0f7c38f08160fd448089650afa07ba1c7c47308e20f0c4b8806b097a006449f80c10cda026439383f70e0a2592121c6f304860e3c4b34243885a25cc216839507261b2c20086f300d6122c244897108820fcc1ef869312020cec38a8fa9051a3f8c31589551e6e0bf44968243081d0fce4b883930d961bec44987ef00d60fcc18f8ce905fa25541468458888325c425e8685127e19b41ee848488030e54216896712e225cc96383930df6227c401889510c63f4c44d888111261fbc43283c3091612241f9864712de1104352870512ca3ea4372896909f61cac2bf8901080224fc18184550d3a0d9c250863c89f725a4353871d0a3511061e1848b090e110432d866d127e08ac31a86e512d2491c480840108b33e944b243f392e625c44968651060a1a241f9895488831b2c1c986230df510b6379838e881f13ec253927a87e71b2c1c98fc90df50e563798975071f1d5c223431d8dce122c520822f0ca10c5e1b78544862325e4247897a84c7241c247890c84bb1b7ca96423d80d612f400c840f081a11cc04c80c0842b0934328421389120dbc3ad8544839701ac191806903d6030a0b4c487057a507209cc99b091e26c208dc48f11e1036e1158634812708aca80406b812601ac260876527ca036c46e40dd86721b8c36340db91b6235437a80db01ba05a4049806b0eca122c24488e1118e2304215923117be226c1eb944b0f96230c19d8711051a1b1c46286df04261a8206ec0db01ba1bd40b4809300d61d9424584890982191c3488a53206e046c46388d311860f5c888411b82d20a34188944b19d103760b4809300d61d9412e821511c2231c21293f481b7024c035876502d21bd4371848b09120ce43638711065e1bfc06d88931fee1d4447040dba36205a2049c0dd1196024c035873f012601ac09c8591119a122c244873b0e62036c463838902360f14464833b08823ea436388bf11c21bdc467883d11b9046e03580930e621cec3a1811a8273024c03584c5097a22f42ca86e10e861cc439f80db118e0f6408dc31d090a294c28288db0d2a018a071c3d71281036e03580930e621cec245848906721b1c06d852d0f25036e26284bd01b23f5204ac9b529fa25ea049c0db004a008c00c801f26be03740358505285204e406e88cb11b6038c0358019097a02540498417042a0f1408d806281b7036c01280230032007c9af80dd05ea01ac0718139918e0ce4371831681c7037446588dd072601ac918889f10063cf441288bf1192110445e81cb07b2116206dc0dd11960374a148505027201ac071841701b633a403188db02371a5424282111b41036e09c80e301b606fc08d821500d6105c46487110882478445f88d30852433446e42159192236c14682fd1189046e06e942900d60f1411e811b1b420ce4463411b80d604e407184170e9a1c3446d806b0272038c20b82db041a0f1406d81bf004a006400f802326be238408d88c7163a03648d488b5117222ec46087c910060e4413140e381ba50a4035848b0912097452990371b42038c371923b0429038e06d81bf0272097424480dd285201ac2458a53206e33a4a5d8da1004a00643ba952d0dbe08fc1c780e312960e5421490cc81c70f5c07189710cd625b21cac9410882245a1c7c97307ae253a1afc983078e254a197c42b084a260a06dc0db11b90976461830311b5085667488c3078e232206dc21501ba01ac06d825d062f54b43ba41cd854e2e4206dc13901ba073406d80d911a2232c0358393038e23344638ac5117e1b3c44a84410fc223241e28346842b085411ec06b0dc6231a10ac8dd00d61ce439e86df0d9203749189249071a225410687e105b60d1c10a894b07ae262210ac215118504e600c80230272475c06e8139039a07f412e806b098a1304a9688d1117a238411e811b20922f3211ec48b091240dc11e86c684bb14145e2416981ba232a09cc13901ba009400c801f0046232c45e935f039605a42828ba5178905a601280230032007c9af816901ba232c45e81cb00d613142458489098240dca96904911c2046c0948bcc82d31cf4035413981ba01ac26280250032007c011825d02720cbc8de88cb117a4d7c0e58317118e0e241ec831d0d921b840b488cc863b00940118019003e4d7c03584c509161224260952d0d8e2384824811b08850c5e01280230032007c9af806b098a122c24484c101be1b8c466952d0d8e15ec4709049023631f212ec1291a8622f2122c89f0df903ce00c802321b9037612e806b004a006400f8023119a09140df80f301be1d9c45d88e111ba1dac1cc88db26be046c27b80dd0df903ce0798245062700640118fda848b01ac12e88cd0dc203cc45e8313097a006404980252a66122c244823d062e1b1c1b58244862f0dc41be847c862712f400c80f301260974035848b0912130417a847b08e2294c46688bd0dc208f494c86c6847b131401187110e62053c6a140f381e601ac3b588d081e708f4079831d01c20c4c46e88bb118e23244618399079a46b2189c06b063a1b84244848b06761c4418086c6847b097411e40f384ba03cc11ec0db119903ce1c7825d01e60c4c46688bb0236237446280e107321d4c36888c681e701ac20780f306be0e541c7848b0912382423e90ff06e20dac6d082db047a1b1c3888316872b103c1d0915321f6) (ReplayFast.packedGroup 6 0x54e403580930c92194c08a855300d20d84343944e822f045406d84bd098213fc17287770396155a08ac093097a036c33f86f309161224260811709fe1ddc0e2843d05ca0e840e5864906f21a243ab86c70d921ba41a381ef0aaa017408381151352269c4b5895d123a23bc37586f906620e34449889b0846220434b869909420b7c6fa4115869226dc4b9892511ea4a8c1c581150f4621fa1a4c6f911362274440877d254623cc491839902290d1e379811701b60714245848905ca024c3ab86c70d921ddc21e84c1097a13fc0e58efb068e0d244d789b111e2269496a84f7113a21741c7890d08160f4a1a4c3470126036c77d86f3022e071424584890eae1b1c3748777087a130425e84ff0c2619a4429897107860f941e9890e868f024c06d86f3022e071424584890eae1b1c37486c9137626cc4ba861324910b96049865284bb4b24035420f812612f406d867f00d6194c18f8efb03df07bc25184a11a3107be68984a71e41076e86a8652822f024c06d81170de6122c2448757218d075e3918852822f12f433f806b0672294c17a85fd0c0254ec63b80c101123bea06dc76501b61c3404986f3097a122c24484c109fe045c1c481c503b240dcaa28139132a48c427b889d113e018c42e8803078a0f5c1ec831104c60f0448d81c71e7a176417e859f0b4a22344a3828d12b5071626084bd09fe024c243848906ee194c3ad8545038a06745b2870a838b01ac62884a3163201a42aa411781b61bcc38680dd012625b44b8848f12d2076452982fd0c921a244aa40db8de61c3406e811701b61d9c4b340dd8916122406e41178ece263a06dc0930eca1d9c9188987131a262444d889509ee22043f083490c261a5a049c1170126036c3b3898c81b7045c12e833b012625f4379870d088e25c406d86df097a13041e281c503ae1d9427f41c58916121c108955b1115024e06d811704ba294c379870d088e1b7c25e848b090e13040e2830506061d9427f8e8903b624fc049892c83b731442518b190676075c9a383c3078a47844a041d78dbe122c243888b00c608343a08634838b071406d811704ba0cec379870d088e12f4260896712ee1b441c692310eca225427f89870fc213dc62884a316321b7c2458487003e4a941a386350cf653220e2c767022d036e08b825d14a6097419d897f0de61c342238973136e1b7c25e848b090e13043b2876709fe26a44c784f7060a0c0c1e280631272253c3a080da822f01ac262848b091207bc1a081c50ed2045c1e181d703b6263c4dd899b07121b947d4897f083a079c2a588f50bce53a422b94c3036e24920edc11707860e520ebc117078607bc0e287691bc607bc08b86dd07860e240eb8fbd136d075e0f781c5022e0b941e183db14b60e2436e83c303ae23d47fe806b041e11544b08429124a16dc0ed41d787121b741a0806b0e522a04a76857f0386244449285b703ad0f6e0f781c50ed2045c172806b05ea0bf4182830307b6253c4b08939049a08ac1f988f507c21ffc92243f380d24cc21f0c515078623d422b89250cde154a1edc3c314b50b961e18a5b1375083e17e9102822f07bc0e287690916122410783db137226ec4c8838d14b648c41e283d91126227c4c089130f9e3e8c40187151f520a341e086e512c6249c4ce82fd084e116c0e188f705ca045c2a489a285cb067c17243db8ed20d041f0898f07b617f414e860f00d6006401180630942129c67c83f3133608d42a590c11af10fce00c80230a2a3f5a1f0c6d7068201ac52d83db07ca1a4c482828d03ce02244ab85fd018202f417a831f00ba1f944a1420f83de07143b484bd0d0a083c1ef8485072a26dc336894e87bf0d041f18800872b296c0f7424386320a52107c06b137226ec4c8895107260c0c1eb820f233233a449d84270632258a0e2c1ef097a130427f8777048626e44dd89ad09ee1b441c69231112a22743f0877d072a26b421e806b004a018c1ef8951293e0f8438a88771226051414a8927260e071447b43df868201ac00c802306424ab407283d380d60c849568019003e0fca121c777087a130425e84ff03de01ac00c801f048626a41c69231112a1f841e9840106424ab49bd83e51216552c1ef4401934e12f434289490cda0f8c24243d3a46222543f0838d0dae0e52121c1ef0dae0f4c4db838d0dfa22543f0839507a626dc0f7838d0dfa22743be8777068212f412184a1094e1004342894d0c2e1214107888b19f224dc151828519d11006253843d00d60c8495688f3022a248c0ee847d042615521e9c777098212f427f81ef00d613dc1e9840100c60f941f18911129e079404483210181100627b8777098a12f423884730802102c2cc89110afa3c7474184a30392345409688f4880301ac25e8019152a03021e9c1ef0dae48c444a87e1071a13dc44e877d04860e561e1834684871ddc21e84c1097a13fc0f7806b0032007c03183e507a20f8c1218321255a0e541f98902872b122c2448fa90dca155a121c06b004a527c47f871507820a5448b9307038a239a0f7c4bd091612242608395048610f43b484ff085a25c4963896b12e613dc37c889b112a2274440886310ba07bc03184010d0a24fc33683d30d3a259414f8fa90c563af2200c06b0032007c19092ad11d20e3c48083f383ca0f7e044915300e203121c7c57d0392)))) (q (q (ReplayFast.packedGroup 6 0x1fcc00c801f00e212f4245848709124a9444182850c6a1cbc10f8777148e0d1c0f4847304450d1e00c802308fa43fc20580e4822713043ab8112865f1d5c3b643118126121c2fe860117460c0429987f306220cba198c3991f9e1bf2197c4c10eae44e4189c0c300d50c4604984870bfa18045d183010a661fcc2f38547003e130444190852566007c011810b220e06dc0b991bc85ff2c342528c3c84c7098c47b42e580aa2152165c06b03ca0064190840b0112454c96841c98732072454442438eb23f8a11ec06b0032008c11e824284c723cc33488f084bb09744ce89130af626b212ec2cb1abe241a121c019004603ac1218782848b0dbc84f4095897a006404a42438032008c821423d83ca039a112c36b14a60bd423e420f86ee1512071d4c912ee038c4b241f1856e02f20f6c21117cd079e03588fb2a96169c48a41cb822212842538d108223044478f41c593722644182893a8273189c7e54117822e26441ef8966822f045c4ba83d712a1045e1ee880081bb4344031409587ea045a049c09300d6006400f80dd038a07b404a876f0eda07c40e58071027103d647e8905060a243a04ac0f5004a07b4a3980950dbe122c244801903ce51dc6ef41e783da51cc07a848703ce50820f4c1e900d507b604a84c10126044a0f4c1e50625079e5108da0838b0bd452984bd01ea07143428da1004a01ac1219472838b0bd452980f5012a024c245848903d207140f386e70b5651cc10686c70dfe07b43b78711041e0e5c12288030f9a530411283671326254c1af82fe844b0e5ca60836727ed083e4de898f129e25fc19783c70ea23fe417f41ed812601ac260820e838b024c04a81e905ea294c07a806b0916122426081c5127224f437394730d8e07b43b7820f86361a420f6c6ff126e0bd40358711125e07b43b5831b126a24ac27b936683db10bc49482f512620e4c1e387fd08a907a6035848b090e0c8c3b786df04f218d20e2c487004a00644948237127224b4a10893b07c607120f3c0f5012601ac24380250032096c11b9421259a1dba07ac09300d6130407a83150d2103d625e84c1111203d20b4c933130a0be44ac40f5812607a43ba80950916079c36f84870cf618d4115816901e907a604a848b03ce1b7c243867b0c6a08ac06e809300d612f400c801f09821dac19084ff0d224c1c0b48fee83cf0374049806b004a1dbc3b681f103ce381c8a941e780d60374049876f0eda0c840f884bd0032007c26081cb00e2222406141cb80d61304983869081bb025404980dd0982044e323868a81bb024c06e876d0ede0254245801928e6044c35b81cb28ee29020e5c40b067254ea089c09301ba1dbc23884610eda01ac0f88095098a122c2448113081643fc1fa87190d8e1b9400c802301d9044e04980dd0ede025425e848b00321224011821f022616ac52086e527a20fdc07641c5927624f4494892d126e1c043368e6a827301ac2fe80c28227007c01182251835037604a848b090e009400c86df0e8218d408d80dd05ea09e4163945314a651cc9a082ec81bb024c0898775012a1b7c24584870e8218d425e84c11112037208dc48b09120ddc1c1903681bb180403584bd0182030c99982d304fe0372089c4bd09821dac23884ff047903d60358019003e03047e280be81bb105460d40db8066476a04ac4c1012a12f444440958126036c3ba8095012601ac26086010ca61a4418c80c281b7025406e806b097a0064329864907420c8c1278e09047a0a2423e81e5210e02fa04ac0950dea192204ac0db012a0374370806b0916009400c8489003e008c36387111b4240dc4418fa7025a4a948e68f370531036e07a809501ba1c6c28a809300d612f400c84c100460ce41bb837314a6194c034869101b6172c2c680e502a6079c0ce8c6b27fa1624309884b18ee1e44341934901122d2a06dc36b06ee0cec04984c5091213043ba80db00d6009414c81dd21f503d604980dd00d612f400c84c10046046c07a865306460e843488e09047a11f498381e501ca46a404c80be81eb024c04a89b1136a262421583930dfa22743be813911e21dd42a389a101ea14fc25181128273152c3ba411b8126025408d89b113120e4c02e806b0ca61dd403488f10a8e1bf44d0889d01ea1df4089411b803e220c06e806b0032008c329806904fe0c8c7048409047a039408ac1e508f90376049876d00d612f401280190c02045412e86530182072c06e82c11c15045e1fb8098822b024c3b740dd80d6006400f80c300e20e840f440db8b8a4a7a04ac09312be04e4260954501b60454904839308564a643488095091e2eb444988951fee1f843a886ff0e1203741888969051a1b6c4a2409588560e4c4cb89cb11263fdc3a880950dfe0a3406e894b12da0c0c1eb9198822b036c049876b098212f427f806b0d220c6c11e93070aad036e09c899f0d96024c4af87012a8a1db43b7806b0ca60e841918e0923a20f0c06d89970cd21c9c45588a5112e3fdc5d6835d2009036e4cf86cb0e02272c44988951fee218c8028727263210d477d82632166246a049c1170126045409c954501b61bcc035848b0912194c3248689038a246c3b4875724120e4c214891f05fa294c36686c7037e070c364811b24f601a4279820f0185046e08d88ec839707b403480c2838b045c2fe81170b6e) (q (ReplayFast.packedGroup 6 0x2a7471a8063033241ea0e1c093090e12947868f0f09c61a54940867311e6248c419845720260c320e0c9cb0dfa0e64476402581e6045404980950c02072406c86f70a9212242f3854501e203d408b806b0632044ca9c85f3090e070c47988ed11ca272c4498ff7038a23ac0e088e3004a075c044817311ce0c0ca5c41d780d60c6426280c5171e075c14688e683af024c243801f11622f62012c023003203ac012827507f907163b5876911ee23e438084350ea1070e04a80d90912179c2a280f1066203d2089c093090e39c47398113094a26644798fc72709045e04a80d90a9204543008019003e01c4175831281eb122404a85e701b21514a9c85490dee04540e4860101e6249408b80f511ea26dc1bd806b0632044c0e1823d131d044e04984bd090e12247398e5d0d2a39e46d0867f02263f8a08bc09501b2152447a85e72a72249426081170386263c0b4c7690d21045e08a8093012a18042f380d92a7224942a488f501ea045c07984871cee36cc88381a32252144208bc09300d6121c0618323131e070c73894cf1ce503d604a80d90a9223d404985e72a72249430084870032007c038893900be3334684819f194d036604a809301b21da43b280f3022a17cc30081d92a52045c0eb81e701ea18040f8806a81eb01ac062812f011207140b4857f01e9079e035831f0185075e08b80d901e6154c035868903ae0c54328864904560fca08bc115012a024c0ec80d90ed21d94079855300d6122c2438489273e1a240eb86510c920c741d28319022e0a24a8e862b1f52106a097c093090e33ac76980e3894a3b4206cc0f30aa604b40f380f30aa604540e4809509161224097811d03d2084c81b86df0426024c6d0812f090e1dac2f98601098a0094011951d24760364a9d814f221652aa06cc06b01b2038c04480bc8427024c24382ff186907a608a81c9012a180403584c106f21a4417780c283cf04540ec876f012a180403584c10d220c6c06141d981e64b9209cc02b01ff058ca874095812603cc26284bd1e0e130427f81c9027235ec0358487091215342ab87770eda223407f81eb01ae1d6404a952904ba02f40b9818b011221dca58951c83af1a2410a409581e612f426084ff1e0e072409c876d09121534446875f0aae1ddc0358069142601ac0f583a3004a075c23880c1012a0a6a0ebc06b004a551c23e41c981e6024c24383490fae2e8a09cc0f3091204e43f986df0a9a155c44680ff29c2131426087750b8a0e8c21d83788273122424590371b421ac438680f300d6121c00c8489003e15342ab8775111a03fc92c83a303d6035c983843b08fa0c8c19082532839046e0f2917e822b12f4260888881e70c0428a8093097a121c260811b1862222478481150b96179c30085f31e1a39c478584e30ab614cc3f981c91e9e21047a880f31e1e075c3b2869105ba37940cf858a81e7121c04986011ce217cc7858c310fe612240e485e71e1a156c2a585cb0a2a01ac25e80190046087c09c829d24de360c0448c2505a254ec8e694e31da203cc07a41d7812601ac24384c103ae3b443ab908506361dba0e4c093090e05940e441d78126121c3398b9b03933bb40ac83b91c6504560498487023612f426088891e1201ac08a86e10dca14ac3bb867f0ca63c2c787906106463c3476885cd0d2a269a08ac093090e046c25e84c111123c2461883010a2a131424584890fe6045473881c90aaa075c3ac94cd0eda1dd40ca871b206e1cc42268eed1e1605942e9884303a5075e24380931ce254e478685d1123a067c6f241c9890e046c0498c31039104560948093090e046c61883010fe612f4260888900d6131424584890046155408a8347206e076438887312a3a1dd4785844d03ca07740a785c51c663c340af81e6822b024c2aa8487023630c4035801f1f5a02cc45882870446045208dc4bd0982046c2a584ff0126121c0eb81e917463eb41a441e98ca61b942a581c986021fcc035848b091213040e441d7897a130408d854b09fe01ac0348349060214cc3f9848b091207261978757210a40dc98387748237024c03584bd090e009400c84c1062213fc08d8555069207a437086e50dd214ac3bb876d0cfe19243299529087a191410983231e860a24078820d047e0b2c0e48d0b094a3c520e4c26303ae26ec4d689750392244a0f4c4bd09820c4427f811b0692024c243855506021454245802509121fcc1a3871b1b4240dc0ec87110e6254743ba952903d2341478a835d0ca65074aa4820d06be017c49c892915f608c4496435f841a23d44738afb046223a21aec44d012601ac24384c104b60e8419193431da638d4153855d02be161c42490131c060c1a0f4c4bd09820c4427f811b01260c041a487f3090e15541a387312a5207643ba8489091640dca8e8da10e3601ac25284e11a160d741918ceb0d2a0a9c339894d199a46a40f4435d890e024c685844d00d61304329860f210a0b7418d8ceb0d2a0a9c52a434786020d1a1a4c093090e1c2c61c411b897a130418884ff0126122c2438019003e01c42aa88b1050e0a1429981150c6a196ca988222822b024c25e84c109fe0c0403584c5090e12243248347022a1514985875b299a10ec0ee8ba31e850456035801900460ddc1bd811b03b2473408a8774868f12241979061041e1fca111c3010a66) (ReplayFast.packedGroup 6 0x5cc44843b7874a00dc1098c20874b084c16b8ccf19a60e4c23a853702a63de49c88cd7074a0b0466543a599922c040ce83c10ab60e92109c21301520b5c66784a1227e33321d2d37d19a90e4e2508ccc848341cc95a87311fba1652109c4f3018601ac12082131cbe12849ee8e5c8427090427980c3184a4f7485182131ce23a041b08bc1006e067416083931caa42f4931827f05e643e412c43938a221a5427282a307be1c6c83081b71cfe068c5534213a1460f741ae836107b60b0428884e5006e0674279818b013212ec25f84a1177604b41c98f51105613e498685cb0426405c3ad930b1dde3fec7cc846117d50e4e02a819d09e63d5c8d282dd04260a5c14a937f076e00841058576848313cc0618c1d074a0e4c27980c3078e307400c8037033a0d741b084e504822f047388e691d02073434a872307be395413f83a3261a39fc2b690170ca641840d981b123ba18ac9d2923b1ec2006c045814887470e8c41643df8d2a184c33b887520163df441991912235090612083dd8d2a0f6e2508e7887b320ac7a8939484830d8c272819d09422eec73c83d7261a13e473b85cb09e215b480b875b20c24c2c0d981b123ba0f649f4824120d90f663489421260e4ef21ebc723105a20ac83e8fff1ea2417c84484b7032a0f5c2e693151ced0f5e1eb858086c30d846da43d78a2a0f4e0969128878f2fdc1c9c4f3018630741c943c18d2a0a9c391936487270e4c1d2ce5f0733128472e439387260d741cc8e711d02075e2888e69054e1c8c34a83a51caa184c0eb86770b9a21ec73f87dd16dd0e967348723054e1a5415e820529562b3a1d1cfff21ee40ca1ccc4f301860d8428884a122260e5673c86951cce39e43918399261a39dc3ad84f117760154270855d033a0e5498590610d220914a1082f321a90e6602a84e10aba20b4415907d1ea2204c454858521123d5c73b85cb072f065416e875b1b010e5600c8bbb057a09fc85e8205223a40cc83682f3018e3dac88f90f886bb0d7473e439389e6030c1c98e711cd24c1472a829f006a4c1426d8037058a1a1434194ab0c1e04b40ff801d00e2096c916821b25ae1f1428a880f09210e4e27980c306ba0d8401b874502a60064162805509b614440ce868309422eec1c78e7709e22f5404e85691fc50e3e2ae85cd234a32cc3ca43678942394a1b1c4a11ccd0d862508db286bf006479f8205223e0bc49598a85173d0d762508e7486931c5c14c4347a2b23d6a19bc55b0b9a161219ac2af055a3532198c2cd29f22b0a197c2cd03164022191c6f5287d0c861668ac285af129416b431d8ac21782189c0c31ef50bfe313918a85af129c73882d71fda39f216bc31d05fe395416b8313005a0c8415a8e811aa239a40b3872305d6299c4378e7e86430c746a882d71d020bfc72a82af247a1e347b787871ea20c4c02e84f31b6a02f4272804d014627fc56082dd09ee179c1948e7f08e2156c734831f82ce438a16bc4a705ad0c76253913f1ce10c4e17f8e55005a2f040ce8e5f094e39c41898d51269208ec3c787892016404c41691b51d021a549a2844d062a39f426890310a52183c314861b25f619dc86c8eff1f110c5634a930d261639fa189c4a71ce2397c5e0805d033a13cc7648363229e3a0428a8e7d26fa39fc27185cd0ab62e6c0a98311818614da181c5690eb64eac181430da6fe0c0e830872f231d0c062ab81e70aa90bfe8b584a71ce10b5e8da8e70859702f44e1426389e244e212ec16b2715094e19a83370ef108f620993768447104c88542159fda37aa109cf0d1e2e39dc7898055001d07c60d184eb02ba478a0f4c23b2575079e372904483b3063424d85670389075e3918a70805f00bc24841c98a2a401a0e2c019019e00fc0a5904d037644648a04147828e3b6c0e1c4a719d9070616680c2825f01542748be50006479a08fc39d045e302208bc155022b46245f841138226055471241139cc6144207ac2dd23b503ce3c3923c81e30ed40b78c5d053503664378d08812b0ab4602409382c20ac4041406b8be64d1a012c5e7268d008e2528fa0803f17cc73a4019812601ac24380190912007c0798095022a179c30085f30392036429c86f70a92151407880f50382226c40e8025022e008c666910700e202a40894023822a024c04a85e70c0217cc06c853901e6152407a81c111362074a9c801f0046009408b84a909c2227c40186f70392172c0358487003204bc78b8d091162441c0388ead0152096c76b811f1e363684a9b412f822a024c04a85e70c0217cc06c85392a72008c079854901ea070444d881d004a045c44986eb09121514078806b090e04bc61f8d071bd2441c0cf80a911ca246476a839905be0b843f3412f822a024c04a85e70c0217cc06c853901e6152407a81c111362074a9c801f004a045c25484e1113e200c37b81c90b9601ac25e8487003212241728ca71162441c0388dc10152096c3b8811f1c0a37b208fc69525020a8c33988f3124620cc22b811e822f024c2439523094a3c34738951b1bc9009604984871e2239cc78984ad2a36379a011c0f3012a03642a480f50382227c40184890126179c2a2837f06de03c4a9c86f7022a07242f986010b9601ac24382dd022e096c18c8113004a0174a9180c5025e0a2416b81c31e263c5404984bd090e006401180e702e6))) (q (ReplayFast.packedGroup 6 0x67432d91971ce208ec95d87871ea20f7c34c865310fe183c0968fa723ba225c3d182350096015c7bf89cb021e028c51e826714751226278937f0d221d843b184299fc6076a1efc01f05ae333c8cb8e7103ae35440f492bb0f1220b45e0819d261a39fc18ac4f126e60d7211dc2850476199472a423b853a0a145e082ab1cd20f7ca2341e9803e13cc0eb80c105ae333c11d950b03d108ee00f83151fda39c40eb8d511cbe08ec5e0819d0d2a10a20f4c01f1caa075c6a88e5f062a3fb473881e90f163df43c7900b006636d427980c10476149c2e584891d02184c88d86770a2a1c6c2cb877727ce27fa244c1d7003e354472f823b062a3fb47388bc1033a0cd2214c3351d01106e102926b255e09ac3e3439589e2027218ac01f1cfa36d427284f303ae03046a88e5f04760b5c66783951ce2465c74080df1caa00c49a48f890f12172c2e6882d158239fc18a82db081a41821cac01f1cfa075c6a88e5f047607a43c78789202620b41ca8e810d2a0c54986844d1cfe544c1854395803e075c6a88e5f03d21e1c7a88db509ca13cc06082d7199e0674994827f178200e4994812d1fce0a1ca219151009643e405182dd05362e741dd839486bb477487890610606500420d81da866b462c3078d6918de08d200fc35d003e10a419a848789c2117222dc07708b511d63918a6688bb0a140968fa706ce006c025829d205611640a991871029116e53393930cbe4c3222cd1670a6204b425d8f7308af44bc2a943dd853a0aaca8890e507ba121222ac03d29aa14c4096860f160d10a61ae9117003e3fb419a82d7198e00c41ae801f227610a4223c4bb1ee510a616b835d003e464c66b82eb16020cd4a6a85310c8e10a46659447056a47dc1fb95108853334c0b3872314ce21bc66a433586ba007c0eb82d719120a14a65833486570bbc703832a866b075c00f82d719120d74270833487bb0ebc00e83dc866b3fb46aa8d491a4601548cb8d59050a53548b38531025a3e9ca33860f0976006c19a95531ee640aca8485530c6e054c2e5853910b2205424f435d86ba0b5c664801f09e6075c207c0c108690d761ae81d7003e0b5c21484f30182037c27980c10c62111c316804909c2103c25d8496888f037c66b442f832a0b746c04429803e3fb4217835d09e6075c060801f09c20b5c21a8428888341ac33b443d9bba422221ac03d227614c4a6a812d1fce4ca425d915100ae016432380eb25323f6422e44298d2a196c11d8cc7085200c47c4442f89e6075c060801f05ae06748da913b29aa335c5e884bb1fce4ca402b90d50c8e3f62216c5bb0ee9103e8b58b010d2a08ec32d819d198e00c47c4842909a240c4314861b081d10a627980c519a6173466a842393fe4184985841d881a0b6a1edc12d2249034e27083da80330064069441b803219e220ac0190ac9103e00c9180881300648a0440180322a12128c01904a1042600c810881f3006407c43fd803240621fac0190e1d0f9600c923e813b006404e4221803208821f1c0191ec10f8600c84c6804f006401343db80620e4c7c443c782ba14421c9c5cb2a110d7600f81d705ae13cc644835d01820e4c06fc62d04fe3d54410900701be4b121c9c65b007a2cc40ce8fe7003a015c1b1d3551b990d760eb8d5903ae0b5c6449197003f075c16b835d078e007c1b184a128ce33321b1c2d703ae0d741e3801f033a13cc2508bbb199a0d8c01d827f01821f1c1d782f3057642e21b1c1d706ba0f1c16b801f0942397434a823b09c2394c01893491f121e3c2e5901306c6096c187844d0eee4c2c3a18e770b9a39d21b1c35d0cb60f1c2508e5d09c2394c0188f890b96194ca0e94210d6a1b9483092d8803f0e4c2508e6706c6445c6d98055050a196c2708e5304d21e1c3c68f5110263dbc8448f5705ba194c4378651283a39dc31b86e5093e14e42d285a90a9a0c7c00f436389e60d8c1ebc27f01824ca21b1c4a11cba1a5432d84f31cce0ac416d80c113fd0d761ed82d7094233341ae836307ae0f1a1efc45f08d243e41eec28521ca005c12c43d79b660b3c0ce828507ae1e54a3443d787ae2b9472943d78f122eec167803116c639d45dc8c290a210d761ed83c703ae0d8c16b8393058612843a08e5d07ae394c9a4878f0f8a08ec1e192e90c1e13cc0608a012652296c1ae43d785aa4bca1e3c1d709e63f421b1c2d706c6128466691631cf10ede00e911e86c70d8c2508e7905ae33341d2c2b906cd0e8e00c8b2a87333d5c16e82851f4e00748d74367850a3e9c00e90e486c70d8c0ce84a1177652cc73c436383ae0b5c0ce84f306ce0d8c14e8393007212847e88bbb0062020409687871ea203046d98fe71ad6510c7ab805703260b747268dcc872b064c8e6436383ae0d9c16b8363072a13cc1c984a11fa200c4040812d0f0e3d440608db3288643aa1cac2ab053e352a109cd4321ad075e1098f7b03ad0d867a491a486bb096c00241d7878e075c109946f0749075e0eb83a504260b040c588ae83af0edc1b084e5074a00dc109819d06ba2f0472f8e711cd239f474081cd0d2a1c8c0eb83df1caa09fc1d187c7261a35fc73f435d87320edc1b083a506ba0d8c1ca8511039a13942508e790d2a0f5c9868e7709e215b43ad930b202e1a44226819505ba4d6a1cac36302be12841ca436186c20f1e60e83a48783) (q (ReplayFast.packedGroup 6 0x348430f8d2709c234942e9819d0c4634cc19682eb028620544279169093a11620a1c1990aba056483e87ab0f82161485781430cce00340018454865b174c270848126da14e4096832c8c4700f4594828509e244e494287610ec645dc12c900700361ebc880461f89c215740ac85d32502187c4168d3320fa4de2303c5e72a11176e16b808f0b571284695459785ae023c2528c84865b14c42a9431185ae023c69841b385ae34d4047c5db0b2e007c0d983110c0e023c2d584a10c46428c33485a3055a059439185d30cde0a14196466f9dae15b443782dd1eae1e6480b930b0f72429a334ca9919d118f6a1090608c47007c3038055001e2a6470f432d81520cb22d5c4a115323a42047c055003e174c27086950ce64a04716882b1ea242247ab819505ba128431185ab214615b401b819d18260f8c31e8669011e44649b5905900320eec86a82328cd3067414b829507760824325d0f1288518f6046808b052a008482c4623803e174c270928110563d447ab82dd00aa1a54716800f10de38e230bc5431de9181e3038616865b0adc50189fb0ed60cb230bc4a11532373a303c4e10ce6128430390a31bb1181e30384a10546138433986951b5205646ec818b0582298a303c5d309c24a0430384e10ce6185c30fc4e10ba64a04416855b105621343d5867302b206649ce861e8c0f138433986070c2f368c8518dbe8c0f20b483e85d302b215742c2871b20c23722147c28f25bd165e2cb85db983a0c422cbc1b30bb60c442cb84a115323b622cbc01f0942174c2f08e3b0b7611b60b293870b2e065423690888bc301542e9803709c22fc40cb8be50f2a1e64063907d0f7204b4903931b0a2a4d5c24245dba27e15222ddd0a3090916de1dc91008a9312846f641b38622007c2a48c1d036516ae8518442813b13c41f0809d1ed906ce2d581b309422a6476a41b380aa138434a8e2d0b6e0a8c2508f170366428c71b8197261611342dd41b38b6e128402a86951c5a3c5c62282a305ea06742ed856d2616418480b8245284206cc86a45db9de2114c2708e37032e16eea89935a8b6f128475545ab983a169a232c465281d169e2508f188b2312846f4431189420e3c2ca84a50afa44fc2c84179907e05e41884591803e16446758055001e32ec17590a319ee21bc68485a3a9124884852459180aa003c65d84e10b21165e71d915b1e35165625084a5227e329a2c9c72320cd1646339858da14633da2bed13f1a1515ee89f8ed8871f1284252838e8af313c494d90488aef17145f585be8a93128489f8de8898321bc78b438fa27e341a18ac19915450b5e16b84c1071e48a400f919709424ec48cb9229094234ac2e984e1033a0c546c4855b033e522417287950f3214e483e88510b6215242b2c51525c915263a7855b244616040b2871b29be35da18ad19724522cfc18a45479ea2204c8448f57032a0b7424dc68f0c6e127c29c849a8a7f00548a3449b9dea12221c7c2d709820e3c250849a871f136c168819d1d9212842528b0d043e329c02a84db09e63094616937f1976444c1c78d0889830b5c2609229232e146e2508d868983122c2508ec9097b129468343f589e20fd4281446d8f321ee498d439f8586448a16bc4a109c2007c0ce84f305ae465c1cf8b3f1b0e174c25e80c11a564ec43a0906123ba3624876819f0ab61e6442885b10e9e1dbc236846121e243e48cd44bd803e0b5c8cb839f1b0e174c6b6819d09e635dc0b280c11a564e1c6c49197167e3f9c9948057050e4acc244439fa32e12f42608dcf073e3094674439f80aa06740b2839f1dae141642a84c5a44a1314911439f97f20e7a281c4f125323d941f044c782ca1fe49cc44c58a724632260c4bd0ba6067401b84db232e04b461284c1098e05942819387098a2fdc0ce8e39174e0e7a281c19d232e174c5bc839f1bd6140c5fb8da88a07059426d855d24c213ee3db82c519650e7e26d839e898f309409680371bb2541c02a8c2509b6131471483e32252110c28a9222898b01542e984e10aba40045f28bf1032e031c00680030f2a1e6483e87c119661ee4903829d03a6145418293fa8983174c5ee8dc11d3605949c3839f1d5912f60ce9197098a37a476a84db184a130425e8ef0898b311426d85d1073e3c5a260c0372a0d12f69c38f1707c638dc5f8819723e10b5e16b849ba36a1294648448b894a325a218c03f04cd0f7e33e9060873f13c418183e085c705940ac8cb885af00fc27982678186308211dd12921760e7c9bb41d789b63da203dc07b0c0d007e00f823b213a07a488b801f03ae35440f482e31d02099c16b8ccf25761e2c7be848d04760a145e0819d1caa446c28a85f323ba50843bb855702463dfa171c1e9003e08ec16b8ccf050a075c6a88db5232e2b947388e5505c64aec3c38f51074639fc3d68fa70a22012c8d242e385562d8c734423b803e08ec74082d7199e07a414281d71aa236d427282f504ce0f7c73886530c5a3954018923d09521e3c3c3881b0f8a3d443e78fa70036012c22a80a30142080421882e287bf007c0eb8d5103d23a0413382d7199e0a146da84e51782067424692bb0f0e3d44329860f007204b47d391dd046a006c02580570a2a028c7bf80eb05ba1b9c19282312839099e15794568477007c73e82d7199e07a414281d71aa236d427282f51782) (ReplayFast.packedGroup 6 0x21bc67947018dea129437f81530cb613cc0d480bf00aa1384154869501061e1c3c48f51105a028c844928105ba065438080310e161c2400f91e71c5a330498a8d1a8e1313cc0d480bf0e111c368bb85568e1706a42e9801f0e1327fc16d87058816105c8bf470199c64c344378ce48dff13cc0d480bf011e323434a8181191a322c151865b1f211bd60d484e10dea129466e8c9119d6341c91e80310f123e242e585cd0df70e5c68446f58cb613cc0d4805509c2129472d801f033a0b2437a8cf119b204bc0b182af006232dc16591e3019e2c5c16d46f580aa138415486951c5a4e846718b1f1a3648f4018913b29aa4dfc3c391e7097e44047a886c9198118ee23982da8b43204c02a84810b4216940d287df0c76127a375ce5b003d1ba6239930a8dcf1364371d4f9242d1b6e3a6847b0e1a502236bc06f229242b489981af27e50e5e02a84e10f2a20541cb46d38ab61734854930c8d9b05b405685368d930efc18846af89e20d241f046a7a44e005c168917c8d4b0ea4a8846a18ba6007a349c185242518ee32a863a871f129465d436180aa0d820d4c38f03521a4a34ece9f003d1a4e1c784d9031a1a4c1c7818d09b2415c34e838e8d27415c349469d89b200fc9a8867a8d2701f40474687a3f619ee9dd85aba2f6169e80193b88b2b0baca8888470d19163601f82678e8a05fc133457d807e42f410282bd05e60bc488f838508023bd225ad3d921350e3e01f807d059205fc1c78125014e169c457438f871e128425284b50af90e3e03e82c90b5601f4164817f22ae01f4164817f007e44fc5d2838f0b2a015425084a519d604a434a86871a121734986882d105641f47ff8f51234a163433d8cba8d0f2c3433ed133261611e4437854325650e5e84483971ead19eea1685e08cdf4c84a1a44bd894212f22f0c7232872417a2d5c17f014e22bc092803f0b4f4c7c6b544b5807e01f481282c9811e0b242d384b5222e539406f44b58b4e007c25a808f0592174c27085ab0942178488b8d6c8bc309fc94086651b1516ae2d5882b1ea242240ca948909c23d9c2508d3d262a36222d3c08f059245ac011c4f3004512d604782c9094a325c13f84a12996361a236c4dd07c50f66985831b10dd0b2688b82c9003e11b425a85a704fe419402a800f0cb601041ec84a11c3e2fe48518205217a430c836903300320bc417983bf0dce4fa4328874d10cd0f662e984e107b24a022d3c4f321960f642e984e1094a12849408cea896b445c832801f059211b425084b50b2312942508ca68a930af410290bd223e0bc4959840102123bd225acdcf04fe138433992871bb10b2600f846d0a924194020819d094212946228d0704fe12d476a80a905920bbc3e344b584fe1a546228041217a0b7417882f31eae43c43cd928b2026498c25a4549a0ca164225ac4b51de111b68329305003e15242d3866f094211b22bdc56d28b911b613f85d3025a2a642bd91b30bc211b424242c984fe0b2405483268cdf12842528d0a8b4f419498285a68a93419498285488c3f367c8cb8c988b1b163465d450d8a1a161436a87808b671d3c346408f811e16cc30f801f011e16cc250866f1fda196c2798d89276234ac71684a51f421a546b682850cf317cca0e86b50a564b62337c08f0b6612842528bcf0ac213c42ee90490cb6067464890171dde4c2c8308543087619a22d1c5a320c1122e268848a8cd34354a10461f89420cb430f431da6160c74437862388ee150c176461f9fda362a30cc2c316cd16ce047908b031a3dec01f84d909e64874121c52d0485168e1429420891715841f0432d833a0b5e39f85f31796462c3b686191ad21d5c7ee8c1e848704b498085252805050e2ee873f25ce2f2c3b6851f0486462a047c01f0286122c16b808f065a188c25284a1033a19a43378c4b003e12849e3867905d6129427085a30c3e007c25093c70cf2129417585a3050a174c2708443055a1c8c0b286530c1e216440a84548b4701540078c990b4616ca33ccd770b463622337c2eb00aa003c69e8c87165a0a142ed8d450b46516469d466985ae023c0a1832d0916129425080550cd2007c02a84a10cde13cc06084a50cf210d46468c990d2a38b233cc01f00aa128433784f3018212942b684350ba6138464686732502323c41583b51ea20c42337c4f309ba35b41f186951c5a3622334c4f30182007c0078d3d086a321a311c055001e34e43118d5b05d64f1c6ae85a30c9721bc6b3462380aa003c69c85d309c21a5433992811c5a35744158d67076a3d442b683108b67321ca318c8e8a370ad41da93248917007c16b808f02860cb428d8b5309c2067424585b30bb6366c30fd4890f2e205c22a45b3803e015427980c11ae61b6434a8e2d0846366a196c14305ae023c2508d8b065a35d400f8d9d094a326c5ad805509c206742d98d47278e12140b285db1b3e131626282e48bb70bac94282630ec2165e8bb85968b6701545f88797102e11622cbc4f10d1e1a44322876321e2154c2d98556893b04b406781752055103ea6a937f22420efc880432d894a0cb464d4311a1123d5c0ca82dd29a205420d9c29705320bcc178864a82870b5c04781b30622165c2ed814309c2007c2078d33065a349c9e38d29214a21044098455850a524c22c440f865a312c693432d89e60bd42074143803e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a542528cdd26921e1c7a880a305ba0364844819509e606a405f8055234a0e3c8238f90841f034c04784f30352078e05f842081a70d8c18581e301a63b5475593490f0e3d44270805501460b741078f1909823d4484488131882311402a84e1234a522471b801f0d9204cc2a385a5093e44cc8a486370a1e3f8c32445479ea2522400f81332112204c6208c4500aa13842d99133229216a4287849f1fc62482107d3490f0e3d44270805501460b743c79013054200c47c484c10b961a547a89089032a138402a80a305c20b7c61f8c4309e646942d094651c6e097c099830f280e113c77840d3a32e034c7758e97247a1e1c7a89089032a138402a80a305ba204c60680ab041e1724774420f80aa1384a44820e89270ed418840d3a32e0154270854709264d243c38f5101460b74069886f1e5d034e06984938a8e06a427084f317de3afc5f684928a8f06a402a84e10a8e4d243c38f511026028ca4482dd041f083c00f45478b3e465c36c8ec117de2fb434a8e2d0c3e007a1b1c3630616078c32684351d223b5c278803117f202ac02a84e10e3a3b6434e85470f0d1a765dc8f030d3a387a1aec4f106060d7238ec05509c248f438cc7871ea2544c05145c989e21d6c842868d0c7618dc89685c88b2f1a4434787610c82165a107c601026636e41074717a3ae10fa2d9c05509c216ca38ac539250a1b248bb8716886b06a421a45b39ea2028c16e85b2886b13cc21a46f5a9f61e1a21ac4351cb603022d9c05509c23d44409884d291216cc37a801e86c7078c185864d06c61c5438e93490f0e3d44270805501460b7443793490f0e3d44270805501460b743c687b910260a8410881a909e6312438c801f018204bc2e98163274238e417e81d5021a01cca2182870e4b0a6c1dd90f91fcd1c760f1830b0c9a0d8c38a82111d5a3abc5ee871d003e04bc709856d06bb13c42f3886f24560d7238ecbdd0422192a38ac4e105521a549d0801f00aa04cc38a934900621e1c7c48f511026172c0518db905ba1c6609991492266143c29c849f0c6e1a343288bbd0c921d743ab8287188e15140f390f9020600e4882471597b63ab45ee864a86c71c54108919703521384279836305ba3d5c3ca878926922fcc7618493a9aa10d430d849301810d8e02a81a909c213cc38c801f0182174c0b18211007a465c38e934900621e1c3c68c231ea21ee405182fd03aa0434a75944300ae21bc64183628e3b21bc7614719842201542708133232e18046dc864b1d864d243c38813041d1c5e80392df25da440238ac4e105521a5437fd3a10dd51b262b886c8841f44cc8a485390a1e127c31b868d0c922ef43ab820f22011a2628a81670b05193618581e300aa1a242e6855b0b3e04cc3268841007244cc8a4850f0a8a14541b781030b02160c38d815322fe11cc8e6464d8ab61734099805509c23d44409884d01460b743264689803e058c282464da26614e42d9430b8352023c1858e5b1ad9192e09993ca8617023c0f181a909c20c2c6c38b5116a6465c36c92850c96366c249c4f1007a015409985e91d4a1c3425f876121b616fc0ca81af277a14e484487970aae205c249864c8c9706a48cb8d9d0d2a2d4c5a8805509c2167c30fc133250a00f48cb86012266452428785450a5e45dc1b7837b0eae4a2c3b6825b206e48ec80693388617078c185808f0c9608440d4861f1b121c5409984f10eb61a2230fc05d0c3e13c4985875b02661a2623c84670d221a2ca0090748c97023c2e6855b0b3e084402a81a909c2396c6c581330c0244cc8a485390a1e151428a864b108241f47a8912b09e9192e59f85810b061c6c0a987770eda11cc3ab8d771fc6057c95093211a7913d640a884f0b650c2e047830b03c510be02a8f511026028c217908886171bfc18541c98c1e0722185c69500aa06a4270864b054613d416e80a326721e6c12d9013061611343444715a6163622344c6510d12502227ac86f1b122d5c5aa803d250a04cc89991490a1e15148bb836f06f642143ab928b09761a3432384f48c972ccc59a8d670c9604cca00930b0e1f0bc480e46ff8d2a138402a930d10563d4405182dd109a204c2e6855b0b661bd629c8b648b67127c2d686370b6518ee25f8569220213d20f1c6f5094a078c675839fa36a33d20f1c6ff094a1bd4108805509c2078c6718b1f1a0e34749a484d30c4a1e1c33f8f5101460b749429095092e45dc00b87110535078e37f84a50dea084427981a9017e0e7c27b863b00aa1384290934900620a843c3878d1ea23dbc05182dd05fa078c8da80d883c742240ca80550ab607c4a44801f0e1232ec30086a9143633dc0b3926f139a14540f191488e13134c3128a0b238a4252290cb0519ba134c31285208c7713cc0d480bf00aa1384673934905421e1c7a880a305ba0bf44378d1f2912007c30089fb0c76286a1cfc6f5094a1bfc1cf84e1266a4c3427c801f0b96084427981a9017e1c243858d0919ba45541cb470b89a618945059095092e1b8400b902107ea2c8439791768e13339c68f82a10dd21c0616d8ac0873f20b43c4934919ce33741cf912319b60a749a546ff894a1bd410881a9193606a4648862509a62bbc290ca0b1f961ce494286c70a4247ba37ac05509c21bd40a984a50dfe1c046788cd9247a00c43c387891ea220b4051845b05ba) (ReplayFast.packedGroup 6 0x58c2e991e7291221bc68482851c72194c9e3860f1d8a110a1cbd23d0f1a3dbc3c4803121d20ec468485e9072d0ec6586805503e217342ad8cbb063e0ec467b439f85ea294c0188c451a0e43a400f91e71c6e165c78c85b304d201fc0408ef102a60a7401c812d073d16ce874801f188a0bd4529805509c21e1c7a8881329123d5c8448f1705ba065424dc4f10935165e874801f00aa138432d923d0f0e3d4440994891e2e153e2f385a288b7464c68e4255894a0952068c0d1227612fc289425584aa46d4069821504aa116c375454789e2165a243c2850b65116e018848702c63c0c3c4882d0f0e151c658845b0a9d16ce9b9886f26160c6c3e34547850a51cc17a8a530bb60a1401881630ba60bac2a38dff055e194c3078be10e465164221454789c2174c1429473007a3c0c3c68f6f0f0e213417a8a5316ba156c28a8495083a12ec89c4487890e32b2196c4090375095610a80d304aa129419682f514a62de46538521850a0ae41758259a35e5444192801d002e10dc12c432d806237b491e87870f1220b46f4816305d621bc22d8dea84ab034c00f90e904a9085629080d3042a0aac157829d033a007c018832d094a479c7f685b309ae4d842a38c131c520a1417590e5052e007400b83bb04b116ce1578c4d07ba342a196c29d065a13442948495002e4392196cded16c6376210ac2150a420cb210acfed0a42007c0698215006202043c38f511eae0b74a4484a500aa03643c3881309c216a62f985a3850a194c328941d0c6e1b9489b42158a42067406985a90b22168c10a45a98b3e16441428b790ca617cc32886bd0c8250747ee86b525b1151e4308cf68a43034c8e080d30a423fb42a345a185ea294c142803d28e630aa1dec3bd0535167615782ab0909151e25290e91a16151c91e454f989632ba290c4a501a643a47f68ca681a71284069449384220b5a227c5430a9d10d62ce8af0873f033c38b438f8c0204cc8a485550a72143c24f86370ca21924143860f1fc6142439781ff00721ddc0848467212505363d684d71e0a19ea09bc5d302c6308a069c14d026e034c1cf8dcf035213842798b771b8200c4150838f003e030421a82150bba050c83092b7158110d65bb85d11f120b5c6f6438f871e09521cfc14d01a6373c0698137029a09540d484e1073d108e30781da884317341b1439f89e62de46f48b771b8200c49a482a10f1e1e1c3c68789202621343dc8f6f105a47741cf86951bda0d746f585cd0ab60d8c00f80c102c62d7453385150e3610743b7844d03aa108408686910d1a01cc25d95348843113416e84390e920c1a20ed1dd0e9e1d742d690f125c10d8e2ad81330c020d8a1cfcb7716f24e84986801f0c9637aa1b1d133229214e428a85ad0b021d3c38d876c84ab1294653420f84b60c149968070829b3fb409b80d3029a083c12a91971bad0956252839e8487448c384829d240a212a107c43501a604dc0a6820f094a08443858cb0841f034c09b814d048617342ad8e5b003e12940b1820f054249bc28a91ef1961083e108820e84871294656420f8a42339a0c4c02b236a339a0a6c14d086a06a42798e5b003e03140c4865b0352129466c8cf3055e4c2c83085e7083a2b020c4c1890ba201dc27084a502c63364018923d14ce1bd46114189894a33c20a6c435094a1a54154865b03521384279814d006248f47c48789105a396c00f80c50ba631a42118d1a829b129434a82a909c21bfc671413781a606a46958e5b011d034e10780d31fda172409b814d03123b5c1d18ed8831305341088fed035213cc0c4801f01820b5c0d48eaf1e364d2401882a10ac217743c391e715823d4471d849305b506260a682111fda138416b8eaf1e3609549a4414d84223fb42cf81891d223b64018814d003e479c3d68e1e829b3fb4748803117f206a409985f50b662f6404087871ea242240ca94b90ace05c4877814d2642090a0c4c2111fda062400f94890f2a1e249a48362831308447f681330bea36e416b80551d5e4d243c38f51211246940ca84211c7504de2e480d31fda062409b8e911dae48f42b0843d8f0e3d4421e413783121724069820f1fda4cec32d81a909c213cc34a844f003e067406085a1269200c43c787871f12404c7a89089038e0c3c12d864f00e651b409b812326aa16a22d0cead13fe0b6c3a19060889f17240c480d3041e113c9a485478f0e3d4484484c1832a45ea227c4e11fda2f6c75685e309824bfc12ac5470f0d06262e480d3041e3fb499d859f031202ac5fc8e91247a1e1c7a8908929120654a5c801f0ace05c4877814d264204cc2fa8243a9223f7a0c4cfed00aa01e427084810d2a38b400f85f504864d24018878f0f0e3e248098f511026094c0519089234a0b7c17081950b4a127c37785a104be0c3c226844f1fbe05c40c48e2884871a54716801f0266167c7f6824325fe1e1c7a891a5010e45248998e130a3e09542a245c981a6083c1c7808e8b67135c2fa874b0312469c33f45a9a56643e479d454789e201547a888130146422416e81950d1e44bc87a44c18bea04cc01493cf22f64ef429f44218ace05c4877814d264214fc1dd90d4871f17d49a3430b8e862a6a121c0290306090a107c0d3041e0c2c7f684a519d50c2e7f6830b0422129416b8d0a86c70b5c757430b9fda0154270865b0552)) (q (ReplayFast.packedGroup 6 0x15360b3815d1c524acc1dd903c822b045401182a901061e1c7a88f5705ba023c09292a500ae151e3eb91330a4621bc2a2452f811e0e9c8b5808f04fe008c08a8695094206a49438dd904fe2de45bb81250cb600ec279853f06b24f3c6f484dd02ce1c8c3698deb20760e54a45445986aa060494943a7811e06a427983d686cf13441f1422f82a604b411783671de21eb47144367825a4fc48928292845f14c48158367200e08bc29f439982ce33a208ac4f5011e45ac08a43678a6204b40744247877245dc7ae41158422023c01d8023035209fc1cc84a106ce3b6462683a7090a3a3c22b8ded189a0844279801f01820584a3682330f8e045471d92af0ace091a1d3cc4d08b10d3613f803b026622c4945805908d60d341d34459842203e21ccc2110046023c0d484a106ce3b6478c8c4d1bda0e6407c8e8f01061e1c7a88f5705ba21bc22b8f1b2912007a1ccc16702c60574242801f1c76042e09291248047042c1cc810b035201ac01142c990de188c98540fd81fa40fa085c459037e0b2207cc355008a081415d90bf24c64c5c5cb83af2566100487c8a9f01f20424085450d8f5641f403d865702b2481c2ae93c10a19146e77a838489eb445c04744c58b9a50f222cc4a5072e116222ec05707e911660d4801f011e116401d827f026601c402b84a1167e2cf41fac13307e911660d48f9e88af00ec13f813300e2015c1fac7d72266192c9f943dd8a624f321afc03b057e0d7a1ccd0e7011d0e5e8b5808e86cf458c047425585fe023a0c4c2c32611050e26983e2827b04f484441318c4a134c24b801723de14bc81083f51415023e25284a1011d0366175916e81a704c43d2408f81a603640478143035243a4a6c8c908287050c06980d9011e06a48748c91190a062464780d3056a06a406c808f21d22bbc17a8a5305d608565ca818123ed06260d490e9192e0f0c10a82550312326212ad0e915de196c2f48396842b054c0af9027190d06260d490e9192e156c2e682eb0e460f0c02a865b09c20cdc420907d1ea222a427a8c870a72467c30086c91f2a15320a1c0d301b2023c0d490e91fda324206cc4a1094a034c06c821502863fb41b3818904aa06fc0ce91971d822fcc097845b1c360f74298812d2a12154c2da840e83130364069821502860d9c7f681bf033a371c1cc818919ce3c0c3c68f6f0a9d0e668cb8dca86cf3fb41cc8459037e067422b81630ba604bc1b38b05196a53549bf860f0c52186c36383b91d8e336a1b3c28506ce01540df819d09c21e1c7a88813211206542d9445780aa338c22b809328ce3a8222bc28509c21e1c409845688b30e6465081bf033a00f45b5848687333fb41cc845919ca3afc0b185d3025e3864a6a849d0c1e3b1c22144599fda52243cb881700aa138422d845919c5116e0b1845488af1944298812d08ad0e66270845d1941050e2528dc119ba050c755845b1d5e0e643ca878906cf4d6414e836688b737040a18eab025e384c0b184551d5a15b422d935924a652f222dc5e708b5115602a84c4828733746e081bf033a1154757851b02863ab228dd4890f2a1eac3d68e1302aa4cbc8f3445599ba0a1422a8ead0ac2177422d80931d36410429694a888b7196c66e8dc100aa13843c388130b45115632d8cdd1b82015427094890f2e205c2d442158dd608521eecce5232e3b0a12ad19319cd085600f80d901a612948748cdc8393058c391877b03922f8206cc4a501b2034c12a8055042a00c42708455053a0abc1558547003e479c1ee81630ba63c0c8f187870f1a06540cf8f510f723d5c16e845b232612146628d1f0ada146a22dc2f514a6465c142803d090a51cc192844d08be11a40ea810d25150f7615782f514a6116c8cb8c8107b9151e874845b232643a417a8a5300aa2c9424285471a3e17a48408cc517721e1c7a88f5705ba0a5c14a8b95075e08249e44547964a07c4a46445581b2034c12a82150b2e151c8c985d302c600c404087871ea252248f38f5705ba034c22a886f1a3e330c9e384430e46536c5f04455806202043c3881309c211522d9c651225e51cc32985e70c36170c2a6875922ed151e01880810f0e3d44a4491e72112065417a8a530a8e2c7c660840f1a35151e01880810f0e3d4484481951eae0b7417a8a530b663bf42a345b3850a00c404087871ea252248f3881305ea294c02a84e11c9631f432886370e2a127a2cbc6eb01b1153e38584658b9a156c384439f82ce1ab4533439785ea294c23d919f2812119436d85df0eb21b8436f870d02423dd212cd3a70d1d036625280d304aa0854018839f072e036414e82ab04b10ec62b6947e84b30bd4529805509c20baca8890e504b20ea41048b0d19ee4f1c5ce8cbb02ba04bc0f88347003e34240ca846f024e17a40c081f684b30a148749473003e3c0c3c38f511eae0b7412c40d9806202043c38f511eae0b742a7801f29120bd452982b9235e0a5c00e801704120ec406c454f806202043c38f511eae0b74409878921d22c3417a8a5300aa138415c91af052e08242a78d090bd2098c27887631ee6049c8d0454f961a015427081f10b9a156c65d84f5077614e4a1243b1850a51cc192843727490e5e1cb839f00aa00c42708d0b21d2007c0b18f0323c61e1c0cf88130a9e3c6a1cbc39f00620abc91e87871ea23d5c16e8397003e) (q (ReplayFast.packedGroup 6 0x5a601180f504ce05a417f8ce082d3128c07a82670046135c077842922863aa207ac023236a05a407a81f3094632ac6708cd109d20154148926883e7008c6828ea91bce39cc02784e905223d1a07ac169236a008c09481f300660b546558ce10516018c79f82a501e90b560b491b50252128c0f9c0231a0a10a47548de7009e00ac0f984e900c6059c03f82918f0e3d4484c428b8c4e07ce16a845900422f5a0b4d1b500fa008c9a487871ea202fc145812903e6379c7ab908905220b740ca92a902d238d20f9c28b025201f405f802326921e1c7a88031094632ac02a8f5721120b740ca82911a2e07c465f816982d622840fa81f3098605a2148cf512a290a2e9a487871ea246d4011828b1bce01547ab951304e50a2e9a487871ea200c401184a31956334427480551eae03fc16e886f1a2d0976a268c3881a7008c0698c07015612f4011919701a63b4c60380ab0072099c106825d257609a492b829d00c60e5c711425d81a6008c6e98c070156099c3c38f511eae0b741c7845d0046374c7a89089032a015409691971da600cc60380ab0072220c1458ee503e2388c12e83b505210e3e06980231ba6301c055826700fa3984060845b1fce3b9402b848883db4d6495d8e7281a7034c01c919704ce008c09681ed003600740258057071e0e9c14e82a500c6060422c8ba50d462fa49598294874f465c011851b074e1e1c7a88f5705ba29fc19183f4874f4aec04184291d52059c1d3451b80462e0c5c383f4871f01f401180c107ae4ca46e28ea91cae4ff4274854f006603fc6bf8eba83db04b40698039232e01f4133865b00463f9c9528883018237140f68ea917d20154019838f053a0a9403183971c2e495c0f8878705163aea1c7c023232e3aa4019805517d2196c0f680392576476c3c382dd05163aec0f88e1703120a42145cf51211206547ab82dd00aa13a440984f10d1e1a4431b86450ec6127c44185390a3509ce73990ed1e25034e9a487871ea20a848cb80230b82034c00d805705160b741398f571bcd0a2e096854684e704b401c802305e616cc1b8836b050e3734329860f046a14549ed80e681a7099c2e0812d00723e9c441825b05160c8c011826726921e1c7a885c10f1a3dbc06980391f4e096c1fe88130f1e1f14150827309d201541c74291819e05ac8e642739f4e096c7f3803907fa04b40188df90ab60fd4066802703fe085c1a080e501d6054c0f285150b0e1c6c8bf40d39f4e09cc441803907fa13c42da81ad0a864a641bd80cd01a50a2e9a4878d1ede1e1c7a8878f0f8a0a84018802305ba16cc7ab80cd004e07fc148828b0a12085c30783410fda1a0407280eb27061c6c0a98515295e36b22e0c12d26921e1c7a8803900fa008c060807300da510c14380570b664f8414a829b058635ac0c983bb21f23d0ca1f45b385ba16cc7ab8b868b6b13c494c85b327c212222d9c2dd25663d5c5c1449b86be3aa2133c0231dc6126c6ca803f04ce008c6fb93051d723094031829f09b6465c8a68f111d0600d41628bf703ae2ff4722860f03fe00745f887950f824fb410d449b80463b8c6fb80230936345425191b51e21126e02a802318da31ac8cb8f1100660d7c75c82a12692476c3c382dd1ea2204c844819509363ca40d191cf1c8a3a0c0c483bd824a18041de449ba32e3c440198c6b18da0d7c75c82a123b60b7402a84e90935150638d94c50b0d10a631386251d5106ae1f185e9035613c425f90db0d6617049c487610a8210a22d4c2c30b521a0c2b785711fc516a60b7925a8b470b0c1da81b28b2f0d746cb45918062479a09ccce11cae04e475d457397723c0c288454f8046395c0978e168a9b068c1a3452f80aa008c8768bf11c8d13d626d91b9015a05b435344bd86be3a52252c197068d10fe0cf931a87bb0a5434181ff24210ef601c80cf02d64734072839b03ed0e5e929843f077215b42998396874f380403143978d6a0d5c2b980cf02ea03b21a8c0cf004d095602280eb29ae12d2123c6a5027d008e1cb8022840f04a41ee41a9819e0bd45298049058e0d5412382070c42492a08ac2b1055233a2011c4a509ea04542508ceb09e60ef40d480bf00aa0d4401184e1074e33dc12a8d0b0d2a12f427c852f0f0e3d447ab908905ba06542a6801f010e21bc68491a50b4a32ec5128171264248d4877454d9c5a2014684452fa5fe2ea40498029197650bc00f44bd877a12841a88115004620b441587891ea22ea484493b319750e9e08a84a119d612f41de805506a2023c27083a71a161a5415d8f9b05ba4e5c99c44bd89420d4408a8023011e0a941548cf71a160e9e313861884ab09541a8c4a5022a12f41d381150942023c1a8911719d50d460478023022a12841a884e10a5e342c34a82a901061e244169281261a172c37d435182ce05740b18cf719760d4400f452f89420454011808f1e7e0afc16e8f570f2a1e2404182a5152633da1dec4a1022a329a1d3c1150b210d460949124822b023c88b81148393024c3c68f6f0562174c0e44115811e45ac08a84a117f20e9c04780ab08ad0456047803b04fe0e9c092852f022a18b47d58071200e2dec5df801d00ae0d4487c903b25660ef48bb411580460494047827f094200ec952853f00b2015c9e78459022a3b2c0a98a5d255644542a68ef102b64acc81e83bb1c6d) (ReplayFast.packedGroup 6 0x1d400f865b04222d1c29080c106f60b0c43085a31b1e34fc0ac835d06c90dee03a8b470cb608446bc82d706ba007c6c7816506c90db60cf87f486d3067c2e887f486cb363c00f8d910a0a0d0e0258fe6865300c49c6821d0a2a1f6a037d1a300dd053616e905482370b74081c1950b1501be0a6806e81b30c9c74982a51d3902ce32d849280df01d4059919700de37bc78e8f091de601d46c6806302ce3ac476d82a125761e347b7878708fe314c628805d0cb61f5c1ae85151e3e08d42ad91e5095618443ef871f0cb2206a037c0750166465c32d821101b20ca40378be31d26370c75984e50206495c9a68e1501a63a72081cbe30cb608441ae835f1d6901be03a919701663bcc03740e781ce340412d853e80df0364194865b04220c9c08d8df118b64aec3c3813322660fd41ae836f02063c8c01c806f239a1c4c71f411b81b20ca419392bb02362dfc32d821106ba40b41af8df282370c9c27292bb0f1a3dbc099865b04221f5c30091330a2a36e41fa835d06de015c08191cb06860d7c8388e410aba161c01c8fe70e36046c072435f8f1a3dbc3c3884d08410d0e099865b042218046dc806e865337947538f0b1da213949a487870f1a21347b78c350cb608441ae84211e1903666968ef31b1e2d1c32d82111af201bc69f815f01b215742e688a9108228742c140d986ba3642059c0b301b10c9e15582a119d10bbe1b28e3c823301141aa818102321832173c2ef08c60ca216ac16702ba369a0e2c1ad0c2d034e16192770b5101d603a8c2500ea034c91481c5185a06aa0e2c07509ea034a03ac0d3222e008c16a8d2f05aa008c0698075059e448c6c281c505aa008c1738d9701a62d3c17a8a5306b90b9e16a802305ce354c069807516c6365422a8159278e350216ac0d300ea4f1c03a832701a60b3c891802305a90c9e17380d300ea2d8c16782f514a613a402a83430a9e00c42b987871ea2204c8448f5705ba0d6c0ca832309e21a3c34886370c8a19043b08763093e14e41af80bd064e191c340874729150d7e14290f1064a11a4945928907090d6e84480f5004614bc742434380463a0c75c85911c890b9e779807581a601d48c980231b0a07140118b4f05ce034a19ac16508a901d6069919300e90b9e17a8a530a4101d6011807501a60b561d28de7094632aa09cc28528e6148203ac2e700460b5403a805509d204e4069430d9d0643b4794413980c60bd452982eb05720c8c29080bd28d60ca41d094b510de0c3415581391d710c364ff89f314021b441c6927a80eb034c8c9807483c3189426991ef092e005400b90210dc245dc388942280eb008c03180d305ea294c17582b9235e544410483bb03c2059c6368f110946049c03a8d1483c3034c01181e11d52128c8748ce083c3034c15c82eb235e008402a84e90046018c01882ab257a478c3c3819510260bfc25d84bf1ee6052c31b849f08f614e419481e122650bfe15c82eb291e0f72173d1c901a50b560d580d284cf13a402a84a483570bac15c85952a22211c89c8ae3035621aa0f9c3611152000c8c241ab9d46208a069c1ab260a034a0efc15f1a81034e0d580d3004607cc64a863103bd07ce069802316962d3c1af81ab83e6474c0d5843103e7034c01181ab192a46d40efc4a31b09075ea898306838b128c64a41ab83e606ac01180d31ae23094031826709b6453473081650156374c22a82911dc906ae0d584db184a45340eb817307c644f417381c50ae215bc94d8fe31f0608ec37081de851713c41f085690515075e0d581d726fe0a2a148c4f125320d72145c4f12532136c93382c50521075e0d581f30046136c8a68c2501ba018c133862f03ae36b46db8df90332173c27d931a83af06ac0f984db229a008c133862f025a309406e806303ae31c46398e471d0a2fc40cb87990f72497416285cb043e148c2ab41d789b6453407a90890f2a41f409684db184a0b140eb8bfd0d0a007438d8fa7023e425c96b41ab81a607cc133828b00462d2c5a7806f05aa06ac2cb42d5825a033c01c83b902ea475c07385231fc6077e76786c68357354c2e7806302ca4e1c697406f83563bcc067812d007205ac4368523239a0dbc1b681db0a8a01bc7f185550ae2077c450428b80460a2c6a98d411a5e05640118b4b169e11542cb428b9de60a2a148c3951fc61a0a145c02316962d3c1ae80231a82018c0af8b4b169e34bc02a84e9024a157401c8d97034622a41b083471082031c3eb83f522661454299836f06f64e042c391cd06b601bc1e883cb03ca2ab212ec56709ae17d40b8921f234e166428f852b0d061cd43639119204107ce069802303e508961b9822483e72ba416b82c5169503d60cf883a81a703d48b180f503e6053406942298dde085c284834306d208a20f9c0f501a609740f9820d00463fb461e865b2a62126a0f9c25d03e603d406984d700463fb47398ea91bce00c415080551c1e0f94031827302c2460a12ec25d006603d4069802322c6395c6e291e70f5a385a12ec25d03e60a8407a80d300460a2c5e38bc506690a2e150802329e62e1c5c1833484bb03d4069802304ba31c416b425d81ea0e8c06941f381ea034c52982d682d3190418640f5804603d467791b509463b4a07ac169054203d4133802303e61234251825d16360cd20f9c0f504ce196c077953105ad)))) (q (q (ReplayFast.packedGroup 6 0x448c784951105d606241d48e3d24ae05740f887871e3e3d345d88f5b1cf60654237818102524cda0f5c0751a1a37bc0268d8d1e3a018c155816704d21e3c3c587c51f9a0ae4a8882eb21ca06ac1df820b042e096c02f946b064a02f40f281eb1471085e0ff802d18a6314410b82190682043486492d6840309a43c7901305560b741788309060e1a5c43f8869040227bc4fe8289073a0a3450783c5142d080631f863904021814284410393ea0f144fb40b389a619fc3619094802302cc03780750022337c00880751d66004403a81031ac107a60b581e88207004403a81031d6a129c7539123053a41443c68f6f08c9040e08184a71d4d0a7e0949264852f4f1c22141e988f60f9a0f0c4e51ea22134605858a8287057c45441318a2a4572081c65b042204c2008c06f00ea00440a181031a1e129c8da8f0a820701bc03a8103094e01d403781030cb608440f081e91bca04c46f941e9a6921e1c7a884e51fe20b748da886f1e1907869a4878d1ede07842328de483c34d242e6855b04c21e347b7878b1f9a1e1c7a8804d25824e6c4f68219003e065408684651c661aa48a486891dd9040e9a48789105a1e343dc87871ea20a8432d8211162a32a40f481e11a2213c4437830305ba040c80b41e183c24c320f4c16302ce007c7798cf883c3156c2e682f524de14548ae83a503d1050e6968d8f19260a5c0a18d3f0cb6084409881e11b21050e25381431b050786960879520fa11920a1ca0b09a613945a3865b04220f8c6c884651082433c0f0401180de01d40088d0f1dba464c2538f0a802301bc03a829f0022050c16c8147094e072c65e8ca924ae13943c38f511e9a229ca52801e85b301bc03a829f0022050c03a865b04220b6417b8c1102ba15743c68f6f062a0d440988de486a330443c38f51064f139481143159e1a150450542f79c6604c472042d98cb6084468881311a05050e03a82d92a9a00c4253814285b3138c03a803105b2343c6f88edd1c7e3c2c02681a323c6056c77c82cf22450b6603a80310286156c2e682d9182205743c3878d11523dbc3848de485b346d47194143997a4a546544011828600440a38075094e0b640e583e3094e01d40e180bd07be179c56041c39d3e3442008c075038601d4aa68075094e32a400882d985560b5a008c075094e2c4c01885cd09c6004404087870f1a3d443dc82d9003e48e40cf816301fe066c1bd42d9806201d4253839f05af4f1c67c42438a2a123c90180e8828701d412182d71da2050c76f42d780ea00c48c98de51a060b5c78684e501021e1c7a89022858b17a49e4424380ea00c41628edd1da217342ad8242858b138c03a803105ee0b64162801f1bca340c17fc04d01fd0bde8c98f0a85b301d401882c51bca340c16b80810f0e3d444f68195114212fc17f42d785564f1c77642c58ab617340188242853f35bc6499193052f129c6c14291825a0ca2145c7b70f6a1eac7a89274836713940cf85d10b5d053600391e282730a8429340d980720d42037c06f00ea03646f7814d280a136c145807524523b6c09c8c2500c504e678e8e7b1e3e173c0cf816526361edc3da907d109a04e20a6c07518a20b5c03a8def232e3c246c68e7b1e3a058c9348787109a1e347b7813918a631441ae41399e3a39ec78f819f09d63d3c3e8851525f903660378075003e036426d9229006e04e46e18dd1029a37cc2e882c50e8a1a140a981b31be20b648f6858f1bb636ac0db829f062906ce26d82c50d0a1c6c9cc884b0f7a30945fb8ddb24c236aa0a6c65b04220a4209cc0d9006e48a426d806f003e196c108807509ca0a4409c8e931d6a067c2e8814d0b160b741628745052e1a140a983a908061c6c74e84530fea1edc3dc90b710620fb417b84f8829b196c10887990f72309416b8e9d26363aca09cc65b04220b5c06c84db00de196c1088291058a1a1401b874502a648a403a8c25003e1c6c0a682c503663c8c22185d30272065c5fb8e4083670b140cf85d102723be49cc884111522fdc715414d9dbe3b749cc884111522fdc7104139853e114c3fa87b70f6a42dc7a883ed029a162a06cc06f0cb6084403a80d916fe04e40608327058606cc1d78fe727864ca2193c65b042204e46e882d7003e376c2298d2d02c2370c9a4878d0f721e3c80982a116fe37c42e981d5021a4544039944304b60a1c18382dd00723f9c14d91cd21f20eec0c940d980ea01bc00f865b0422465c1938be31ac23a9c09c80c101b20b0c43085a303663acc70a83a906d9036674991971d4e00cc5f1865b0422036474e80810f1a1ee416b835d1d663ad42e9843e864f01d432d8211232e0d9409c80c1064e0a441b4436da4d23fac5d843698586007c32d821100ea0da41508e0f09764a642d181b713ae065c0cf8e4086d330047688edf0b464b2c71043278cb6084400f82910cb6084409c82d700620c9c040878d0f72196c108919700ba0db4008838d071e3be4791816106d10e3e01880810f1a1ee43c38f4d1ea21e3c80984e50ba6058c9d088a7071e110c1d2c19f0a7a162a1c7c453263607540cf810d18c63904039944304b60a1c18382dd0e490e362728031064e02043c38f5103361e347b787b917fe33a476f8edd02c2067c2e891cf1e9e0dee0e9858b0012123c7f9850886db3b447768f0b1e1a05842e9836c86cb) (q (ReplayFast.packedGroup 6 0xc14130805f1f16358a1cdc3651b2a3c7475c8d15209e013c130878f0f161f147e68219021a011ca6a85310c1e0e662a9800524861f6a036cc1d00d90e365c18be718a229fc8ca43878d1e05a47d7406d825a549ca6a80c100e6191c298806c86d32e0c5e28c6b09d603fa036c03d00da015ca2184950aa612ec37b82010d8a3f646e641118c8e0442111d24f0dfa1be491886cb145a0e1c508822314690d9615182a91ac5036e3918442811302241b480da820711cc1cc408981b60d940448103071a43cc1ce43659fda022606d836501120e3408180db07360e7601181cb1e190e6e0118037014e49c4099805900ae317c63186d681130e3408180db00461ecc02184d50d2a40bc62f8c631a2237cc02690650c02451475a887d0d620a8c130933905ba1d5c349876d0d1a110c91d864701110e6681b917e871b036c1cc80231a220e342538f0c8733036c1b2810301b60e340118c5f1b22318c78682a925761e2c7be837b08ae3ad21c6ce5b0207036c1b4838d02060e3e0358312871b040c06d801f205e008c7918f271be619cc34a844328b6428c720410381b6040c1b4c0231dbd040e06d810306cb008c793410381b60d9408180231e1a01ac0e543659fda040e06d8023020504462e3910082071a5400f8f231b2240bc9d140db82063c4c06d836506d243cc08843699e5a3b946cb8111055200cc040878b1efa0da21bdca1d22350d9606d8f1306ca0dec189438b8a2a44d21bdc06b01b50d967728f2d1b2e0aa46fc8d97006602043c38f511e3e51d41ad40db9e26036c1b281cb18e631c422e927086cb3b9478980db039637e47948f2d1e3e0dec75d93950f2a1e5c40b838b054e0d94031438b84fe3c7c02a84e91d0a3ca43298651025a183c31b91b3093e110c29c872302ca15542e5885886f737e478f84e91d0a3cb410682a3025a0dec221872308a605941c48e470c5e0d6c0cb87950516074c83e85cb20ee161a1c4c03702e6033c8e691d7050e50721bdce851bf20b04851818b1c8e06dc0ac8197147d036e7898f2d1dca365c01992ff0f163df406d836902210db653c864886d331cc63887d708ae145488d8eba81b73c4c08880c11bf23b946cb8f2d00664bfc3c38f51055231cc6388f1f01b60d6c16e83691d7600ec13f903d07761f1a1b4cc7318e20834188cfe72652007402b935521a9040e7f6913f02050a3e26a815181863192081ce5b051e45ac0608ee51d0a110c2298f291b2e058c79682a926b21e3c3fb872307da0ea41f88c7318e20b6c1098a030206033c2ef88732846054431486e1097e4252147cf291b2e3b947428f2d05524d643c38f511bf20a3c68b831117663aea188c78704c244eca6a84bf0c1e494c2848e111c8d0a3e638803d1e3e3d5c29782dd076a0c4425f828f092d0d966398c7101f10d7685181de86a300cc97743458182289a192c62f0abe391218ac02319d90c260118ed086070a9482d92ba827300c409c42f794ae414216cc57f139d0b460a38ed2859f00ac0198d04857f27ac15f928d059d0afe50f82f91411069e0d388a084cf056413342b98ad618ea13ec3e30d5d044e03e811281df1bcc07740d18a620342091c1232801079e37b81e6811f0834047427b87f23a8a136c52d281908b6278945483d7033c7da4189808a29ea084c2f91fe503de1528f7681c30e241a240d58d9e03da03ac38b14f900460f5872f0e720ae400880752076189c32d827b05a209f41368205057e3cfca5587ed10d64a6436392b30312035411684010212052c070851283130044313804503110b463328010859f0bec50341bd881206f215cc603002109a6134816705710b0e78e954d1e150ae60af8d3e84f7084462842699af238ac0ae8ef8844309ec87c822084bb007c73d423f88ce11e4099928a842f35bc1cc8edc840304242a241eb80220afc97941df81ea529c6db41d783ae37ac73b81971c71075e07a8db3033236a20d5c01524bd03a629980e8829f033c798814e8313081415f823e81a7034c03141698892111434840ef8dc23eca069d45103be3652037c06f15762b4456b83cd15b901be2268ad3157500460088c2500dd02ce8518e3280df02cc008806f0b1902ce0d5801105a202ca044c9f115622ad40448a59079e0f241ea8ab3156e2ae41cd823c816700fc0b9900e813b174c9b7401180ea0044758809d1e0201d4008809d016603bc78440b3802201bc03a8d0d1b1a018c1558c51013a37bc62992bb0f0e3d441d18f1f27364b0473d825d1c790276008806f00ea34346c68f1d03123b6c6f780bf013a0b0c069912301663c22069c07518a631440b1815d1cf6034c71e40b380ea0a8482882c304c21e347b78787138602cc7798e7a816705d471e81eb1c22123c284409d802201bc03a8d0d03123b6c6c68f1d054241443c68f6f18a63144031816702d23c242698a0b0c4a4a1484a80b30dc202742ad8f1e82d301d4008806f1a1a363478e8def03123b6c130806302ce0a84828878b1f9a013410c810d005a02fc3c68f6f0f0e3d443c787c518a631440eb82171c7a07c478f84f102d2196c100868e842f05ac74f8d011e3e156c4f690fd0b05075e03780751a1a3b6c8288063009a1e3c8098e7b239e114c0eb8f1e83d73d3c78f855d15a9062603a80111b1a3c740378d0d005a37bc02681eb059e) (ReplayFast.packedGroup 6 0xb3e2c9901f27a909d623f827500f2139c2ad82c1214606dc0ef835b154e1e54151907d0fd6395c70b866702b24e6213ac063054e0cd472b861300c61c8c33b88711ea20d6c096838884e745c488d42298052069605380370c0204cc3eb8555288604c628782008053004c0448131005206940f684e300463c2c68185cd0749069601481310112008c0d284a7192506962718033094e3e242e68d0e805304c40098089034a00a40f6c0231b0500a634a84e30552008c78585cd0ab64c349d08fb91f120e64416801f1d4e00a47768789024a0d54a4e808302ba38ca0d2c1310112069434a84e30046363c69685cd261a20b4415907d109a0d8c00f80c1068638b20d2c4e3055200cc01192bb1f121e2c2e685d11efa316c62b801f0266452428a911b08ae3aca098c089026206940f68d950ab63634697805509d62d3c5a582291aa6173c0cf90ed20f61e543cc80630f56202442885b1090600e407c812d1762358c6a0911b072e033c28a8274845334bc6c68229169e2d2c22b42299ac608a4403837a845301547a891a51eae42246a080f185ba065407883bc83db0aa40d2813125761e1c3c58f511efa07b46368c6b1bee3c7402a830d08ae1f5c9ef8eb883db0aa40d292bb0f221e1c03b847f026202241e284b303da0f5c0608033045237bc12e824f868603fa114c0c1055208a45c18b87062108a6060803300aa473c1b48bc7062107b60d2808905524aec23f80770f0e1e441e284b30f163df409881ed04520aa495d878d1ede1e1c426836305524aec3c38f510f163df4127908900aa204c2d2849f0c6e0aa41b687d6849f0dec6e242299d6237bc88d94ad05dd07b6154855b04520e64031860103d908a615492bb0ab61e347b785cb03da018c0b38723143a161a0f6c473217e50a419d8456834b04c400980891e2236141548f091bce01540d282731ea607b20d2cd851e12139c6f380550ab60aa461b82cf1d5200c49a4878f0f0e1e343e287f71ea2204c1278f6f1eae422403182db05ba0b8416f81a502ce1c8c18f903f052a16941d481ff093e0fb417c8228849f3d44a568f572112093c71a42cf987230f422b4131859e04c4111cc9509463632098c2cf017e11fc044807705524aec3c3878d0f223dbc113855b078a04c432b838d063e088c32f835106f1088e03189ff1466088c52d889314221fbc1fd84051432287c21283aa871b173c1bcccd1047b128c12e4227aabe3452098c2a9059e4aec3c8878700ee02fc23f8089078a089c1cf808905524aec3c3807708fe1e441e2838d0f1e402c09885cb017e27fc16d823d0e0a11cc33b8de1281207e4a13860f08920de2113c2cf011202fc113439f82620e7a113c47f00ee0aa495d87870f22089c1e2c55b27261e844144227a5761e3c8058227026319740988234844f08344ff823d146619dc57d860f1422089c32942cf802602246c28f111a0a3c2416783c51b0a0aa482887870ab61e347b7878b1f9a3d443c787f7009e08f46f38f57211252b416e81951c6a03c4031903f02ce0ea42c383ed0a2a0be48629148878b36146828de71ce60e6e27582fe80db34146f3939b1ce5009e3c3878d0fbe3dbc33191e480273fb41e28c1d078a02240368027002600f463b84e300463c946c98c671d6e17342ad93eb26921e1c3c6884d1ede0e6c00f816305b24e6428a871b092a401c25d841d23ba1a44345876f0872191c87880c100e50e6e42680231e4a17342718362802742c428a8013003e008c7928d93247237d2009d0b10a2a09fc31680231e4a364c2e6855b024a40e45df801306aa0a741cd8484878b009c03683c5229e008c6c98d1321ce3adc29490310be6155c3078e58878b44fc1e243c980463c921e2c027011201b427180231e4a364c6898e5b003e37d417fc02b05fd0e7e3008a26804f44fc013422f81ea06dc4f1413ba7aa04ec2f0402780da1a5404484e3073e396c117801f0ba231a4011882b109a009c6b082a3018234b44ff819f05b6278c1e181b717920ed49288a191b1e120c7ac4027803e1a54011803d018234b40cf8e2d13c6012c1028bc9004d08be72d839f00da1a5404484e30552008c117801f0ba231a49d08fb91f1220b475980030f564fe41ff8e14845f01b41548e5b073e1a5404484e3003e174463493a11f1220b400187890f564fe40418093091a08ba1d3c0231fda363a1cfc06d0112396c1cf80230d2a007c6498c6910563d449cd8d2c873f01b472d80c5073e02221d2c02b1f110e7e15480230d2a138c00f85d127423e24513802b0be6343a1ced04d0cdd01b689f8fed011201b472d8f211b323a1c795845b1bf50e660b383988737059c9374399a61e0c7a1b7c60b04010c5e0cf907a860b06dc55342d98ab6058c2e7926e829f0efc0a7406da27e01b2127c2dd032a03c2036ce5b00d908f638d872322fe11cc031413586de04d458541118c92194c12783f305120c5c899406da2d614c4a6a806d1fda0e6c1b2860f008e04446688d531cae413c72882610f1e04343e2839882230b64062848d227602242e784bb253212fc11e8a2113f228044e586cf1136225440e8fd3095a1474182850b022227a211ec2db0786494c0ef81b713b6279452d89d9069e08f420889e70afe270216cc0c513fe288c51982db0786296c508834f047a104416c8a34860b))) (q (ReplayFast.packedGroup 6 0x10601480891bf613ac0348e870b9e067c06e80b3267a02943cc87b9263612141699327031603c402088b681e3062c7908355025a44949498e49018e05641b040b39b3200cc05940dd811200a403481ef1bf63a1c75e8f21006a067c2e784eb00f231e463a855b08fe0b9484485390a761e543cc907d10121fac3dc8851263616c4383812d0aa6145424885810c2a184490040b39d0e37ec2758d9901fe01d602a8f2080d300a403481a503dd01a6014806903de31ec63b845680d300a403a80691a3101d62518f2080d300a40448f211bf6366475e93490f0e52b47248f51211203c47ab4029802601a403a802900f7008c785402980ea01a40098029011201ec011869509c6007c6f2867328b6028e0598eec80f701ec044806900ea004c01480dd09c61a54986882b1ea2008c681810f009a4cf405140dd8d2a029c46c81b280f702240348075002600a403d802309c6007c06e86731dd901ee0348075002601ec087c0231bc901ee03480890d2a4c344178fcd10563d444199013004601d400984e3005201ec6818ea7009a4b047fa82a304c208647198195061e04340b6855880f700dc053931f014e1a54986882d1ffe41f441580230b9a3bb439181430bc228d47198515047501d60348089005201d403d810f004637c434a802309c639f4634819f10563d4499e80a4821f01ec03a80690052043c01180a7263a1a5415e89ff054e3be203dc07b00d2022434a807508fe00a409880c30367235c21a82bd112227fc0a986670da504c6034808900f600a403a802321221a54986882b1ea2008c2e682bd217a0b7495c8acd009a04c48518cbc826333e41538601159101ee0348089005201d4a4d84e30d2a007c339827f00464a1c6ed94811c5901d6034807b00ea043a088c0231d65043e011954c80eb01ec03480890052008c0d28eb300ba184c01a82a300461a5473e8df10ba231a4716819f0ce220b44158835001212dc7ff87c1101221343de821b043a06cc33b911b04be01d454381d080f701a4044802900f6044406e810e822301ec03480890052173434a8023261a20b47ff8809021e061408886950546184c88d86770c0215fc545410f8d2a4c344168fff0046043c088c4a719bd043e34a84a70c264f5467c407b80d20224009802904521a54271801f0ce6008c03d80dd803e008c34a82c1214606dc06e8dc31b560a8c0cc8aa681bb008c34a945b033e38541518aa680f7376ca2d812d071238aa034c069002603747888029011201ec0878e7301860b82087c089002600a403480dd00f608140208c39187a0b3a081c5570262155203dcde71e22040c03d8f088207040c01f817f263e043a081cc39187a00fc0bf812922ba043c899852302060804305811081bb0374034822681bb01a406e81bc85c322440c5817300c6077c83d40dd80d20374061808900520b8423f82ef19a20c5c993806285c3030c23f82e105df08f427580790ab64e6c18b819f0f2a018c3f582c1214606dc4f1866113ad0b866708cd105460c5c0cf80630582428c0db89d681bb0374034802929fe0814020906f059f42f417982f1024e44cc098914881bb01a406e81bd9956128c6f740dd80d200a4167806301120b84851818508e6502415181bd0946098471e92c10f2a1f0440480dc837b180401a8d0d197e01543ae91a50f2a00fc09487c1101207dc88d81bd03fe090a167c2cf00510b8667084a31d610b3e1e18275807e05fc087c12922ba44cc2919243026a473206ec1291a02446a034c0290026022403481a51e123c446f3807b89ce120473985cf0ab630ec03c805505ca0c5c87680630f2a428c3f58e350caa1432034c029011201a46fb8f1d00aa06941868797102e01ec75c8df700aa13ac6358c6d04fe194431b849f0a7215f203dcdf700aa0c343cc87b90f2a20243e08e83033e13ac03c847f0546184c88d851500f6018c16090a3064a06dc3f58aa71552197c52d8aab000a096ca54407b833e04b489485571c8a172c92e4069805202240348def034a09740cf831700c601ec7588c5318a203e203dc25d05460b048518e3d036e0372034c0890052004c114806900f6043c0318b87170603e2139c12d2365043e6db85cf0ab60a9c391859302ca114c83d8849032a077c3fb83ed0752442203dc4e70ab6015403d80632a06043c2e7819f05ca43b429c879910a216c424182672146498c85e81b7175e3bd4959410f978e03e203dc037062e2f1c5e2854880d301a46db8dc5054601ec1ae82c1214606dc6d680dd82b2062c51f407b9b6e018c229907b110e077c086838880d309d401b807b00c601a41538723062e2f1c5e28e570c26477406e85cb021e1af416790f121c20b7a087c05d1462194c517922d141a48c444e812d0efa043c4df407b80aa01e4273855b08fe01ec2e782e521da14e43ca907d0fd6197c2b2858080f70f0c273847f1cae0b0485182a3006a184c0db81df06b61444554879500f6296c3e0865f1542087455581ff288101a602a84e7006e018c1538317178e2f1472b91dd01ba172c13986bd059e01a4878942105bf1d743b642cf8aaa155c180850f06dd09ce329864900d218dc2aa85570a721454139849e81bb395c30980630e4604b41c480dd06b621643ca427584ea156c6db8dc50b9e0a8c30982cf00c60b04851835d0609) (q (ReplayFast.packedGroup 6 0xd7c91e8e92808300a400980891ae201040628cef00be1d0c0858ed309a2301c52990310a6a063c2cd91f5082a158c880410b9cc2374c02692cb239e388c157817d1d29017e0208089002600a40628ee31ae23984677805f1e8d03160608abf1cc235c477180c51da63b8c7308d711db6374c097849d1c4503162e781630ab600cc9348dd322e61e1c965800b1c46197c0ba89ce8083004c01480890082031206bc129264503166b88cef005602fc6e9804d018a0c2c77140c583e2388c0b7829e8083004c01480891ae20104a828d7100823b6c30081331ba603141038e94818b015491e80310f0e07c47a88e2321120654a03404186163b4c6e98ee31db600cc02a81f11c4618040999407032a42243ca8789247a042c74a4029802602240148041018a3fb418440c580823fb4769405f8f0e3d449cd8dd28083010406b810119d2008c0628edc8083010402f8101804635ba02fc04119d2031472d8ed48083396c76940298026022401480410182017c0118d6f022a008c0808e5f1ba24a5c8e74101822a008c72f8dd1239e17cc02590151581017e6b88dd31cc20454a798eda808300a400980890082008c6b78147004633a402f8dd10452388202fc1710ace4c842fd81330fae155428f8544808302240098029091a0b446e98d71022a4aec3c58f7d0f0e17ec0a180408053004c044802900be035e6748ee31ae239842ad81150b9e0e62062c11500db156c2e6839880530224009802900bf008c67482171ade3b740198474805333a47718d710ab61c8c0b38033022a02143c68f6f063e161c2e585150252155a009c01300be03c4014813100da0c4c014806d01ae0c2c0c384d920ae16aa036c089002600a402f813100da077c34a81f90d2a03141158191055227fc15d810083231a540c8817a843b007c0b08eec8323081434a8191045507e66a78c91043a34aa0efc029061604c405f806d0052077c05f8695294605ea036c13100be00a4009806d0111021e4fb8d3713d101b66828d85055241443c38f51187230f46f380bf00da13ac7fa92c1237617ec0ca8e3505ba021c82390ef02e24c8400d802103f20a5480e913105b508be6f28eed045238ca115c1b703ae278a113c227208d06460c893b684534b743c38ba880bf017c09881ee844f2f249284075993e066464e405f80ea04c402f80978046424203ac131005201d426c805f0d2a022404b818720ae00a403a808900be1a540988227012f030c04b822e844f00a403a830b09b21a1a10ec04d1c5901d602f80750d2a00a404485f3068a174400f41b3804634b203ac1b3017e01d401494a303bf17ec0c1852d02523e742a881f508ce4e020d9c075036600a20dec01b116101d602f8695005201d405f830b02f70b6c95389fe80eb1eb418582db0d2a4a9c26085a7154d017e014808900be01d41c7817a812f030c04b417b9bf63a1c6cc92cb1c9206f475e817d02f6018a0bec56702fa088c9db417b854a05ea0decd99054205eea798f2080eb022402f802900ea13640c3817b20ae0c2c33d417b80be00a4044807501af17ec85040759bf6366401980751c92035c75e817b054a2b1c242417b834613ac04087871ea24b740528f450909035e0d193490f0e3d4406b40759b3237ec275817b276e065403a8b03090901d603a915e82f736646fd8ebd26921e1c7a893b7032a035e8448f2080bf04c402f81bc812f482c04b405f81ae04c40618029011205ec02f84d9257d017e044802901ae04c40bd80c308fe08740db81df13c6017c1548661192a29dc6a0405f88fe08ec11489d725963254026939b0576300c3cc80630cba1ee422989e1275a08ac02f89d4843b022401480d7026205ec10e93b6844741343d49124843b08140c8c567008a05dc826832c82f7030c7bd8226812f1364919817b002a025c77b8f971c5e088c1bf8289032221cc10e4227818611fc1b28227036e077c4eb89e305b61d0c4f3865f045208ec9658c03009a325211dcd4105ee32fa114ccd105ee354a113c3650186089c0cf82290203411c111810124a1088e0dd869f2866088a114c06305b6114c4fb887313ad089e1b28cd11aa64ecc17b4223888a0afa10ec28d057d078e7c6904d260206ea06bc131037a00a406b818709b2415c0f1405b86ee0dd402d83fc83c700a406b830b04e9035e0448029026202fc0f182230616018c153820d0bf600cc04087870f163d4496e8fcd043a0bdc02684a32376065406b81711c79035e0fc81f5021a048406b806105f628cc57d8a10843b17ec58d8b19197e05c42b393211bc240ec959824126d612ec1dd8fb0836717ec0a1c03b026622c400e8102826301ac01440418bf60c2c09987d70aaa018c28a851f25ba446c2a28e1702e24f12014c01300520104078cf150167008c787404180520104034c3c91e550106014804100d202ca06ec0231be901a60208023005237d40348089008200a406e8023003e04c40cf80230b9a138c41680f1261904c609685cd09c641f43d581310a2a47fc90381650b76390a098c19f0aa644a429c8e4310aa001c98140f18f2a1edc052931b05fa12140e990a302b2390a06ec0c10046138c00f8d930066093a034c041005201a4059c023094e344a034c1a5008200a463b80690046319c22b406980520224020802309c6364c75b835f2691) (ReplayFast.packedGroup 6 0x13cc0118dd11ade01340158011045608fc7108719177108fe2b68e9f003e058c6ee93708457008c0bcc1791dbd070e0b2815f0a2105e62cf80ca821f13cc06f40cb89e600a2062c10f019603140118ca902f232f40e1832f19f1070e2ae84f30022344c15b951114d20ea400f86a117621ec42c94179995213cc0088d1316262c3c26a86cd02f2007c67c805f07c63442062c1c30046324c65480c50b9a092a062ccbd0aba13cc0088d1301a233e412584e5034652b4062822a8387008c11f86a10b9a070a11fc4f3002232a411d823f003e0904125cc4b1a2109066898b13161e017c16b423f89e600446898e9f1a22156c06882d6840f081c67c423b8046324a005d521001503160928841018908ae986882d10561e24a56923d278e445c65a4223856201b203ac0f500e908863a791388197043c72d80ca8243180423d942928121d743ab82210c360c0409081271e664762110c47b28121d5c3ae86012852518432481210c824c4a068c2b10731032e89f8a530196034400f84f3002201342728023044200ac17f8f4702c61e1c8f18f51032a065c7f882dd0646390c2078f26844313cc00882178046364a068c4f30046077a065c0cb009a139489f802314a6007c35094f701a200ac17f8f4702c61e1c8f18f51032a3fc416e832315ce085c4378e40842f21bc75a94d5055e183c96f8be128fe036a068d4f700462d1c69f80d11b220b242bd40d1a9aa2d145a08b472a36017c29c8d7901a216da0fec5e720c24c2c4378ac108ee43ea065d13f03fa008c696801f0196312c6f941fd804634b400f86a11b563d1c0b180470f1a3dbc88b8dc3055e07f4391877b17c2145493c41fd80464f1c6ed41e58022319c9be8f2683bf00446fa416d897e483a087c10f03ed002e2ad800a821f13cc00880b303be043c05681f9004605b40f28eed0e460ab415b951122ae0b9c3bf8a02821f07f400f81df021e008ca7b8c4b1c66008c7868c2f1866017c8518eec83fb008c27980111e1d07e688b81f883cb06148ab416d82da455a0efc1ed222e077c0f28cf719ba059c95e878d1ede13cc0088d0b0e460cdc6258d0883cb077c88b84f30022008c0f2801f1e1e008ca5e8eed294a01b478641f980463a9a0efc1df03ef008c68141df83be07967a387871ea2008c6f281e1a7362e4ca898f0c83bf008c88b84f3003e3a9c6f2846f09ca0044787923d0f0e1e347a8884d1ede2e4c16e886f0c02467ca048f0d0e361d3c2e6855b0b5a0e2c26241c5944203e20d7c22328fd06b652f808b13ed069639181918c26446c0c8880f096e45b20c8c80d223505ee15282a71b3105c621b843b224105360118d8e828f2ed425b83988287138494e4133854a0aa42424131855208d208dd069090a0aa46bc40e7a5664c5a053c51501cd0246053809101bd029e09980df0bde04c4053865b042200e40e2937f1b72051c3978fe303b61d7c2339408815713c43ad880502361a42053c0a701be04c401180ab038a30041fa40a781be029c2f49508824b05745e980030299029e05380df024a17bc0c0847303ee06bc0d6942914ba03a41a690d52839029e0538125026205c40a1848482e3029c06f85ef024a04c40b880231b260a94410870082e304c409280a702871a54410817a814f037c0e285ef1d3e13c42bc814301fa1e1452e870e812317bc053812502fe07f42398090826304c40538037263e04c406f8091826617bc053803710722da47c28e9f038a05fc0d7904b03fa3784048901d11460934125829b2a8647543b64147a2fe0b7c86a823e8263004409880df09e21d6c4378f9905e6051c40294ef02e1051e6358146830f13a42174171835a17a42bc816fa03a420a0a3c5e90af21d6c3c2847928620e12098c5750261050e0f287848263037c2f4950901be17a42bc84dd0262050c0c08a5d01f1050e06f84dd0262081427883e11d3e17a41a481430f0a0794a85414381be13c474f80fd05e60bc40e285e90af204cc52e82210a7e4452074c35701d104c6098818114ba13c41f081c50bd215e443792b308d610b47ef4131872a17a409982db144209f410594150a0503ce2ae855b1c81038e0718ef102b638da071c1672a3d037e008802881af4584041408982ee078a014c01300520146773804180463b82014c029227e004c014804100a202240118ed11dba129c0358cec81130e3c771405f89d6173c06b405180be004c0288023094e3b42028c04100be02240148013003e1734271802317f62ffc6e8819f01ae33a485181b71c4205640078837000e01445e1818b245e293206bc19f0ab642940b2884110963d44426800b0f7a43b40cd80a50b62195c0e98053249a10cc228405f808200a400980891cc23b6c6e9819f09ce173c2ad90890f2a1e6483e8851214a16c403184832146099c7114041805244fc02f8013005201040a380e319d5017e0d28028808344fc0d282d08053004c020810100be022402080290026035c01180df157e3b7206fc02319da007c27182ff1ba1035e02f8041011200a400980230182007c6e885d1033e035c01e8fed1dba156c91c8515092a12ec06f81e101e63a4a06bc02309c62afc7688033049e3b7202fc60100be00a423980bf01ad017e044801300520104080830b00bd042e1579540818b19b45c4405f8046138c76e86010286))))) (q (q (q (ReplayFast.packedGroup 6 0x8c88b823f001201f4021823b018a16843c3878d003e3dbc0b180750016312c221423b83fa010c115c1c90b42007a004c0230012025e7f68df0801307f40fb801f0046445c11f804328be00f402e84e51fda3acc77c8c5b18b23154142923d02c21e1c3c68f510f72066c32984870c1e3c8c2e8819f21da162c0e98009012d07f60fe8227a8ce010a111d45b004634fa103c2b5075e54420fed11703ee3fb402184f30022485400f814d011e085c0118b41168a34b402f8c4b1b21023e6ae808f1af107de2d08042828f1a541548074827713cc0218091003e35bc6bc86731b25049e02184f3003e04268748090818b35e491e8e9c813711a4a3e40978212142203ad3590f1220b42e984f9096212cc021803d26b2058c67f404380ea010c0fb80430046025c2728ca8812f01d40628023012e010c17a865b09e6026c6878bcf0051026e03a80c50136008c021809705521a549d0801f02761734688812703fa020a09dc09700ea031434a809b05524e8400f802300863ee40a3820719bd049e0a98127221e343a093c15d1d3e0eca087c5c50ad2043a04dc0430046324c04d914f1a1d026e0218023162a2c4404d85cd26fa344204dc09b00ea031417a84f3024d026e0118043012e01d406286950cb613cc67c809b0275049e349828e821f15ac1154081854e0202021c4f3012e196c03a80c505ea010c01440a3830a4cca040c67302ca21e2021c0430ac213c40408f4b021d020684580438102008c0218b471686363c0938075018a008c69684e5009a025c6a8800f0ce634fca4a8d78808701d401180431bca3c2c02680a300ea008c6188c35024d028e03a8de509ca031404b84f304ba003c33980a2808701d406282f50086419402d937d06e20e0414494728277025c03a80c50d2a4a04416907d1ffe04ea055d0b1207645da040c0ab00ea031404b82a9005602040fec78f2026025c03a80c50d2a2dba0f2cc691e4502ae03a80c50156025a087c075018a008c04b8d83209e1e1c7a880ab064e3792055c65b0025025e0fe8075018a008c13a8f0f012e008c10884f303ca167c009409780ea008c13a8f0f22d609d403a80c50046364c9f590510f0e3d4427981df05ea13cc5c982dd10de00a203ac07505ea09d42798029021e422c03a82f504ea13cc0148223012e01d4011810f094e324c57b87871ea202aa03ac0750502043c19884a7012e043c03a823b0046090c688829b19264b2c1138cbc8487043c845810f09e6129c11180230bba0a6c05e8c9300ea0a0488b82b519be0abc560423b8536007a087c4a70496093c087809705020a7c03a823b059a093c250824d033a088c27284a708fe4f1c8a582eb222e544465e81ff04120c8c1d483af1a22337ca2d800f02b200d400388a909721bc40c591f90f7e1984121429f849a007a127c29f04461a5404b84a1049a08ec27284a7003e19cca2d8cbd214633e2126c29b021e129c0118b151622049e278875b261619f434884391f32049a11dc24d0476008c11184a71a1e008c2538c93012e139401986a11f11093604b823b0046088c27284a7050201d400f8c9304961a840b1803318460784238930b1a2108ee126823b021f0bd4087424d89e208ec01182230d2a0bd424684f304ea13742538c9307c64c2c37480fd089a33e416e83028447129c0fec27504990786019807708fe058c781855b14ce49fc3c3409da17a3aca009c2f509e6004a03ac28100ea53d404e802300ea0a6c140824f1926008c67c801f004613cc0088d1301261e343dc8161189634442e885f303c10276140807529ea008c14d824f018a0a7c00f8cbd192632a49658d1080eb027403a829b05020a7c07d41bb87b207f207dc03f019e05cc90b84bf2022413471781bb01f6423c204409d849e027412541c38e46137c5f0409d80ea0a6c12780c5004633e424684f3002213741f1801f013a2bb45758c991936017c642409d89e60044011824d0446344203ac24f05360a04062829f091a13cc0118275058601d401182b7038602745b695110752007c65482a519722be457a8cc300be3312152c4f317623d34420858519f21c8c0f74075838613cc0c980bd036e270403a8cd51986065c65741c3838633f466981571981070e0e182e319950a7e625828085370a043f4823b84ea0a0412780c509e608ec14ad41f03dd0a0612783148227044c92a427589e6004212fc0231b21093e25380c482430f8c69f40c582420c2409080c509e600445e780ca818b048406280231db9048609081f7018a04847f6824a849b008c689424b8046343a085c5d1021507e61588cda82430314090913f29ea01ea0f6c19723e6486a0f0c52d276e46dc2ab41a98a5213448a294c71cd904860f68023018a294c09081a91bca007c0fc87871ea207820d4c0231e16008c6f284e503f21e1c7a88ff5032a30d40d48f0d25824edc719422f845e3c320fcc4f30022008c787923d03f106a62f1856109e213942fa8ff5032a0a049c487611e6619442f186410c8a3f74162412183da03145298fed09e6048401180111be23c9462d801f0496449c049923d138a3be40d48eb28497008c3c38f5117264e6c16e886f1e4507b606283a703d909063af844a847f0abc1588e9c828703d44f640c58286031418a422b809218cc24b4143818a0c2489f80c50286) (q (ReplayFast.packedGroup 6 0x2466840dd801233ba065c0091d5103160048eba8167002474a40a980123382052c0091cad02860048eb8813b00246c2409780122d3a047c0091b6d02060048df880f700246e24075801237da029c0091705010e0048b80808300246f7403d801232aa011c0091a5d007e0048dfa802700246e9400f8a8606c477a400984ea13cc021801f05ea024401e807d0182003c01182110026002401d827f18ce4c2c06e87c6807b010c004827f00a609cc021827f003e1f6400990610ca61b7c91d90c28013007c009800f0086008c0968c670422002409185e70aae14cca0e90d509e2520c985401f803e003c020401f807a003c2508df509ca010c279803d00f6128400f803300fa01d413b800f001204b4952853f0096020426e83c902c603fc8f18f27032e0f8c7214081837e1eb4a5b940b1c86065c8f1407b808601d402980a92a1501d600780231dc201d400f807b008600f40118033001e37d42728285025a3e9c29f804b296e0f240b180ff23c63c9c0ca81970762390a03dc023001e37d401e800f090a010c01181bf1d6e0aac1428fa70096473c0dd8f2680eb003c02080431532014e0078216803f007c02190e9001e010c27980911cc900f600480b3001f020434a807b001e014c57b8789105a31a43c7900b09e601d403e82f501820aa40118043007a37cc047950b1b85023e3098440810300f40408023222e3742040c00f00f6008c0298075008600f46e18dd1055e48f41428789105a06ec0478df3205e37c40f08c6880f7003c029801f00eb010c279941f012101b6091866920c1014e01e80230012379201ec00f00a601b401e8af70f0e3d44021807d05ea13cc04880c11eaa012c95c82dd10de032a01ec00f00a601b417a86950552139427980430122007c9d0807b00fa030409693f1007a48dc07b406d801e014c0368af70f0e3d443c7901309ca00cc7c4807d05ea13cc021809101820aa434a801f1fce4ca4025825b021d01b6029800f09e6010c17a8091033a1a5400f812700e9014e007802300a601b40bc804304fe01f42798091018200240118ed11cbe300401d8a5309ca020495d87871ea23d543e38233009633ec0508e21032a4ea2040c04304fe4a1c08a406da22e014e52984f300a6049c01440539896010c142800f00a601b4040808f801219e2040d23d0f1220b43c68f6f0f0e3d347a882af283e007c019802309ca010c04084f7011e058c0f088a703860a5c720408f850a3c8ca4991ce8103008c272813703c901b60078043050a507c00f802300123ad49658e15278e08fc74e806d0cf20442029c043004613940048ea71e1a30bc6198031247a1e1c3c68f510f720bac3e1801f033e17440cd90ed014a001c02992eb1c664f1c01e821d20c6074421383910fa501d601180091d4e042c786400f801e032c03a8a99008501d600780cb222e089c0d9808100ea025c011808f029a2d045a2805e812f010c1428009001e19e2045d0f106010206007825e80eb025c00f400f808613cc03a800f0122067400f80c50202008c04e813901162dfc04080f91bb502062e986950101022e02184f30122007c0118695033a1394a2d867304fe4a1c13f90330c3a18ac60c800b1c560484a85857d0116053c0f3413989e6010c048819d024d04861e98e2a813b13cc0218091033a049c021827f041a008c091930b0ca2048404e412789e2010c004812320c24c2c4378bbd28420e84a4190748203010c080827f09e2048c985875b0ca21a44090cb7120d9040602184f300463004048819d0012048c830930b2842435406ec43910dd03162798043001e024400f8075001213740a6810100461a5469683e30445003e0218a99001d01ee004807a801f010c03a800909e613740118097018a09dc00f814d1a5a3e9c025800f0241031604b80231ac20314a3d8d78818b0ab40dd4097a1d2010a049cd27054e34a203ac06b008500f600480231dd900260118009007a13cc0ef400980ea13cc02180090122007c0498147004600f404b40938012008c01e8dd080eb010c60e80231a5a00f603a84f300860024048819d002200f40118ee118ce0374060801305724c2c09190170876373203ac4f300860024048807500fa03040938023033a00f40498fed018a0aa40a38c5b02723acc15d8b030836275c0cb8e3e8273049c0118fed00ea13cc0218009012201f406080c5028e316c34a8093033a00f409c85cb0ba23c8c09194111b99043e18781c7014103160118009180213cc0218091033a004401e80cb2616048c27894831b99024e27980430012024403a807d0182049c01184e5033a004409d80c50d2a3fb462d8ef9012603dc2e585d104b63c8ca3693530eb613c4957935521b6043a09dc0090086051c0e48ce88127008c77c8edd1f0e024a03ac0dd00ea0f0c093802309e6010c0048091002203046b783a70d2a174c11183b500521d6c2f38a2b0906285203ac02300ea037660e8042818b3fb476e407589ca0024279801102760e9a005c205057a09f2004c4f30022002c00480dc8017445c02184f3002207f401180091d6e139400581f7003e00c40b186a118460bd4246805d0952207c44286988017008c00484f300223fb4792400980125114104801d040e010ca2f803d050a51cc9d24009804600240fe8043001608ac6ed400b83fa) (ReplayFast.packedGroup 6 0x3d6010801905d2017407a40f98946363a010c019157e0f0c026821105360a0410e90ed09d6067c2ad85cf0f2a1e6442885b1004209f4182848305c90086108818d01bd0066051838509de54641c28021070e006464d80bb193232246468c97033e0cdc2e780f5036e277a07ac0bb286e494a00cc4ef025a082c6ac8b311aae35542ad80190a2203d40a580f91a86064caa980fd05e60bc44548a970969052e6ac812d1a92184c01a92f106b6354200cc20b1aaa356406781491a9a00640ca81cd1a9217f4a7884bf0296054ca9581a4839b06540678b31165e04b41ac838a8033082c1b18d59029235340e6955316622cbc277801905b6352430985fd03d62a9455586df0bbe18d20f5c12d007238bc0b481eb25161cb42aa4019819e2cc4597801884170c5c0bd820b1b3a351c6cf85cf0ab60564275833d91520a2c42081d32732113438d832b8bfa1dda105c317025a00e41058d450bfa0cac1028102865704b46b38613006a4bc46c88515277e2fc2105c31702f606dc096820b1a86064c19585cf0bfa2922195c1931a8613bc5a98b511ae635f422982a7148a0cac12282db01fa520c959826b0a7e4aaa105c12d007213bc94c85fd29e24bc425f85230a66040c19e820b0d8e40dc3ab9034871b4a6407c4317862e36746ba8d9f0b9e05242428165270e364a18bc12d02920c5c6cd844302ca0e346b38a6b03490e365aa8b5707190c5e0a4812d033e0e3c1cc8317073a35741cb8d78873b2cec59c838c8733067c67490a510823d448448d6e871f0e3c6b2819f025a363c1cbd0890f2a2024535911a871f2d445a9838d819e00660968039040a0d6400c92e3071713bc410903b28463cc41df83e127c613f41734149819e04b401c817502910e1e1c284ef004211fc03c8387193632646448c9709d6067c2e7855b071621048528c8f05d206dc643815927321c6c2fe8471155e1dcc32f874f237d0e2e2758389909a08821c3c2f514a609da1c2c021070a037c54c80f70486081c07f819f0b9e156c07d81b7027605641c3806303160b3451f88a9108216143368a4a870f05642ad90a510823d34123c2b7048d03ee17480fa870b008410e829b01be0844140830b20fa4294031847f09d6156c03c87eb033e06340db830527320ad432f8667154d0c2e0cf87952112043a0c6c28120fa429418540218bee0e147bd818d0dce030c0c691e9004200fc09685250a5a08042a9438580d60a221c1cb090021028e53780108017028c0054381a22e52f21bfc1b127110df627888050eb60dee1f4930a86f34bdc60b84cf0175088611085b086eb01745364371832a4c521b7d39d17610db63ad84f11f323dfc98543698c6e1e5c29c928e804f156c013425989e2158412c4365897e12ec12cc5dd00aa13a47a8881321123d5c0ca82dd04b10d8e3558d4a86bf2a0c2ab435d88a61c8c1f6435b8a2a4efc84442d7a1f24e92167c2cf05ad0d4605c8500863f0abc18f434d8d6a1b02073c0450232081415d934101cd0d2696e9184868b120c4e34149a3ae03660678175174244f41da814927161aec1059079088a03620b8c03f019e05c40b990de82ef159c0bb80cf209a270c85a90ff25260b6a1a1d05d10090cfe3b184ef09fa05a486d433799320c5c647432d867e0cb2160c18b007e0b0219ace4f025e3c9a198c12f1c7503e685f833b01f10cb61d98a7519850cae52f905d147d0c9e0aa8146864b067408b81f68647422409c430f8bd61d6c4379419066509de13b830e863f445c05443158056479a189cfbb010509de13b80b709de3d54410805900ae04aca42430f816e0a147af864f0656521a186cf6300c50c2e174806281b343e406c42c185821bb20a4c0cf02ea0ed489e85d507060df40a4430981863dec07f430582b2058c13e42cf832e0b3a181c02b009a3fd48f1879502aa1e2457f8e1285d30ad41da8175227a0a6400b82b5019e494ca3183b902ea0ed42b782e902924e2c14c8383292d0c067a9923c83f316740fc41ed82b207b217ec09103f90b4e169828885f7189c8a142f986460e1a0d7c175035d069615681a485ef15bc97642efaaa20042116c32304590b9e6dc830085cb13ac2a642e381220f5a0b5c16b073909a62ba826883b717ac199875f03b50b8625f84fe85af03d410442d38486507c0fe41f983f2339a168c2b101090b3e0cf814c82f7067c0cb8d44801300240bd40d38012034a164c0090c5d0b160048c2685870024a5042bf8012313a15ec00925510ae60048c7a80c7002403142ab80122d2a152c00916910a7e0048b4c853700246cc4297801231c2147c00917090a260048c94850300246a9427d8012350213ac00918e5097e0048b86849f002434d424d8012175a125c0090bb1090e0048d1884770024790423380123cb2115c0091d0d089e0048ed284470024771421d8012365210bc0091e5108460048d968413002474242078012345a0fec0091a0907de0048f0883cf002478841e580123c4a0f0c0091ce5077e0048de68393002461c41c3801230f20ddc0091cc106ce0048e82833b002471a419b801236b20bcc0091c91053e0048e16829b002472341478012391209dc009197d04e60048e3c826f0024711412780123c7a090c0091a1904460048eb0821f00246c6410b80123c72080c0091db503fe0048d1481ef))) (q (ReplayFast.packedGroup 6 0x7bc04d80b389ba0f8c01980b30242044412e810b02720134157861302c641ac0cb855d23c6223c25986748167128c07b831f022e04ea04dc5dd284209b202bc2ed23f2113a00cc2f514a600e409682850a7e006401284dd00ae01661f1819280af475ca0e4019850a3e9c02b864f025a026c00c93d305d900667d3805700b204b429f8039045a03ac299941c801f002c88b801903de072c007804d0946044412e82af239d006688b82851f4e007409680390ca619441a686090c6a08042998552801f03dc090831f29e5002e007800b095e006404acc17097e414c355886f2616106442f40198032003c00585ff0d5612bc1778d8b1936128c6c9408d8252023200cc019001e002c04a865b0d5604a497891330a4614cca0e809d8a8a04d42f64095808a003c00585ff040a04a4081408d9b72039a00cc00f2836002e0078011011a0064048809d001607bc078400b8dd2002c04a85e901660bf411380cb03ee09843ad930b10de061c22682dd0faa0c1a059c12900c6422c04885e91d3e02cc07c80fb02be128c07a811081f7128c09c40f980c604ec054815f01eb41dc0d2400b8dd204a45b4817f0bd23a7c278800b112242f486184bf20960bcc17888470b7e17142a18beb03ba4f5a059c09101ea03fa04ec00f0032024404e810f051102c627883e104c616e42a8408d81be006600780190fd2027200cc00f0fd2004400790e90031008632b86550ff621fc1274019821e0b4a007c0a30042023405880b301620234010814b0032008404680b106f22cf459f800f1b0502c60468b99011a13bc01080191b16353c6b68d89033e02c46bb907b25f2361a058c0191a9e36240cf84eb011a02c469e855f0bee361c2e78159067902c6010808d02ea0ed49c5925309de05a43d480e901b202eca1b408d8042006407881e1013a089c01f80292116079c0588063054e114c0b2808d03ce018c0f08165033a065c2ae875b0bce13c40e481c310de1a2c7cc82f323f206d42b58785048a2dc43b681f71f2a3e3c09e408d87c605c40b9808d035902c6014803f0316428c11040219896006401080b11a9e362407c85f70162362c6bb819f09d613bc6c385cf0ab642941c4884081f3006401080b11a9e36240cf84eb07860ba469e855f01f232449cd87950f321eac42885f71b0e173c1b740f981622cf413b409fa24a3d740d7854b05c1008600c81e1013a008484581e7013e06740c6826703ed027e0e481c322b606c41b64021807e078407881e509d62a640fe804d27361e5483e80fb033a53d40f385cf214a07b45f2920700c60434063851526ad006600c8383003203e4010809f00ba0de40ec809f00ba030c0f59061261634dca1041eb807e4c420b9c17302e227220ecc09f00ba030c1e09061261609ec861409f813e02ce9618378813f13c404f81eb0166090c15c8c770bce4c2c091948302f502ce04f81eb016603dc06e8309024202a409d8bf109d20154309803505461e545f287c1001a086c830825b284102ce096908b044a179ca0a81d8812b018c04a82a70165089601f818b04434184985840d08c2026425f81b483d707ac10580f683d7422c0f58309024204ec99582668417422c0f5c12d04fe14fc8d9835903b34184985874d20ba15ac80b409fa146027a0e6c3db013f05c4985402181f20064010805d06f2043c010c0f9003200840a5809e836b517459b901682970de4096803925ee305c19f84bf0bca15e42fb81b5039a09fc0a5853f2516064c95541b586ee06d480b41cd825a4bdc60b833f0bca15e49ff817a82970de4278838c813f030414482ab012e542c18840218032008414d8c9b16b62d646c9800f80aa003c0968c1725ee0cfc86a81cc80df04b4022826b1f4e0edc9454021804200642b680f909e2052c2f28379182e4bdc2bc837f067e027c0ab82db02f60ce419d86b70d7e2ce4112874d00dd05ee096803921aa4a2ca0b941c82af00e42b680cf09e2290c0ba947f17420cec12882f8813f305c97b833f06f204b42f28579019e4dfc1ed903b04fe4a941ac801d009601640ab817b053a4f8c307823104aa4a4c28a8153039a2d0c6bc86c707161c8c8e3819505ba027c3ca907d1ffe4ed20e6c4e90bca19442aa8369061d05ee9528059003a09fc01c8a21223e0b5a0abd2a50096033c096835904fe40ec5a88d8f0d8e13a42aa86510a7218dc94886c88297008423640f998960062010c7ad0be20a2200cc0a30032008407c8157016208f207cc021003203e40a581579732037a0a5c0b1029601740e5414b8162018c0cf939b0f2a41f43d5814b02f605e42af8157048d06361d482b72a2105ee058806327361e5483e90a529ea03d20a5c0b100ba07640f790a501e903e607c814b00ba02c40e540f981f2052e16080de81f3062c01f80b106420b3404c84bb27361e64428819f09d6052c07ac4a30215008600c817b0032017401080f501764bd406f40f581ea06340db810f27361e6442887b90f2a41f43ce819f09d60bd403c85f71a86064c52580f90ab6173c0f593990b62074c381842b0585063608785f109de4e6c3cc8851033e13ac0c6410f8946043a010c019004205ee2518d508043006401080f589463642010c0f502f600640108abf039a0dd20f5c47f211907369cd879910a213ac277818d81f2052e2ad85cf0441) (q (ReplayFast.packedGroup 6 0xc1413e805d0b9e156c0cf84eb00121234454828b106e0c2c42081d30f56481c9cc839126061b540038059815e215202ac2ab012e004414d8281001214c402380cf00aa0a249cd951b0f2a14e483e82f7214a018c1dc817501da0d5c363861b09310156008829b0012127403190a520fa0c2a028cfed0011009e84487950f56479c0aa935c8007057402a81f100060d82010cfbf023a303a007c6ab0121002605180088017058c1e34009801601f4004800f012a002400792f7182e0cfc25f85e50af2002c03e930b202e21bc5de81b503620c6c20c8b71019e055c956803925b611f4072853306d60e844418153283a01bc025829d23120c3a007c0090bee002c007802100a204a435585ff250612fc8a491330a2a148c2a28377034e016c2fb800b022a009c07180830f0e016411740278bee01f423f823525761e1c3c680591ede01e40798269004e036c2c3405b9c62016c76c8f1b1e1e38ec09981f280b7121403e803324aa1e1c02d8ee11c863c9c08d834880f33be479182291c7d01460078009001601f4536800b00fa00242fb802100a2064c007812d007217f402292f10206490c00e80e5254a220c8e54051801e0024005807d14da002c004800f004217dc277807d025a17f4444804525e212fc29185330a8a091408391ab24761dda010c02102522c8c00480210252060407486ab001e01448a49133283a148c04e405b9ea2128c8448cc50346347a02bcfe904c23402028c5ff011900860078009001601f401083770d8a1514022c5fd25ea02ec09685548043003c00485f709de002c03e80210bfa222497a84bf01764b6c01c812d0aaa145429181030a8a007408392a528fe011473c8f1b24723c62022c1d7008a4cec7388f0d05b23c2a022d0890f2a1e2491e838d2676394c08b8e12804301f453685f709de00e409685fd1112155497884bf02061454291801d0a8a4a94083947f008a1d5401092550f0e01644548e42808b17dc7f480450f0e016470a8e5525963ad2022c03325fe044a010ce8d066a3cba007c0090bee002c17a941b004251c402d84e914a6003c02880590f0e0e0402240519cf23c6c78c82ff1a15011682882b30105003e004941b09de003c04f8056801f002c00485f728360084a38805b001e39e41988f18801f506c0eb800b0bee51c402d807d00a2011428a800e80b739c47868f0b0736340a028c4e921121e543c4923d1ca60c0c66e400fa83617dc13c9473001d01160228e711e1a48e4785404583ae01f4274805521121e543c48045005649f42b98292808b33346848d071fca488a010c00905ea002c5298277008a0bd4529941b0bee008474592550f0e3d4402c8e811a264e6c7934021a22e0bd4529803308fe506c2fb807900a20134251823f25761e3c3c3900b04a6016c6308f2308863ad43918fe90c261e7c33a85190a2e008202dcf5109de4a6417a8a5328364e6c72a8f7322723fa4322875d0a2a47e497840518bee07e495d80510f0e01646888b0f1626333c02f8cf880b3204c7a884ef253217f427480551eae0b7434786910c6e19143ae849f23f24672022c00b00120bd45298277008a015e27785fd08e21dd43bb94290eba508413891f925e2148c07792f50632107a028cd1b19a653cc687404585ea294c019941b0bee13bc03e8279013e3054a39860f001e14542489175100e20447f28f510f22050c2b98264801f0b1c1aa8045046e080c0d58249031204748fc82ed08be5122004c00b00fa003c0048129012202fc02b84f11d3e17a42bc805100b203c417e822703ee079c0ce804d00560aa4274815d23c622640ca82dd03ea060407e4059801601f40078009012202fc02b85e90af2014426e8e9f0b3e04a40df86e901a649543c787f703de045402c82db138627ec1ca8e99049627d43ad8857075a281202cc11500c6167c03e80bf041a1d6c9859061089a1c6c1f883ed15f628a451b8fc10495014656d833906f90026007800b00fa015c00481e101e2089c0fb82a9064a0f8c26e83650f5a1e1c82781fc8013015c007800b00fa030404d84dd0012014416d810507c6084a028d37f0bce4c2c8308579081a2ef43208a21206d002603e80c1041a016c03182bf24aa1e3c3fb930b20c2113438d805900120ac4028405987e22bec02c89d080b740ec03e82e3008a4dfc2f390610af2016c81b409b80ae167c007800b00fa03042ba85dd0a5a026c55f806305b604144fd89f9261628041a1817702c2035204dc4f10bba1584824852d26fe011481d809b100a4c2c21d8343216a3efa04dc18f04da06e439b4057801e00a200cc52d0aea011410683c306aa05f40c781b7059e03b44ed89d924861b744ee87e30695003e005807d222e003c09490e9052a03c406581f7247a1e1c3c68f511ede42240ca917b09ba079c00c8e9f0bd2262c0ce855d02ba425c0584019832a04a415e81e90339003e88b800b001e078407880cb03ee48f402a87871ea243b47ab951303c9003e88b800b00fa003c00c81ef00ae018c15892bb0f0e1e2c7e6809b0166096c2ee852d04b20484088804d21a6086204dc00b00fa445c007801903de0bd4529864f063a02ca02bc00b00fa445c007801903de0bd4529809b050609c4059937f09e215842ee852d04da412439b86410d1e3f6402b409b801601f488b800f0032) (ReplayFast.packedGroup 6 0x46e3407f800237a203cc0011b9101d6000807480e700045b9406f80022bca035c001171901a60008b8a80a7000402940438002010a020c0010081008e0008022806f0004593401f8002007a009c001002500960ff920d25ad00363ad8028800b00040128023001a00dc1398001001a00940118011000a097c029802926fa18f201bc001006e01ac03a403780c60004008801f0e4600140098091011e114c153800d004a008c01b812d0a7e01a428a855701d6179c1a084c7010101a60008025004644fc0ef80050122023c0b28011003e069403d8029039a082a012c00500fa017c994800d80020a1c008800500a600a45de886f02460bcc7a1400580020014008801e800b0004002911700f5001600280011532008c3c7923c800b1f14002812d00022a64037802303be0abc006815300f23fa2006c00100722a64037865b09ba008c0ef861300620abc9a780850a2a1e1c7df8f4d033600340128080800b00043e28a99004601bc0ef8031055e01a40df80730aea058c9a780850f1a3dbc0968079000a064c03190a507c60202002c0011532008c03781df0c260abc0348163269e04b401880850f0e3d3401c851504be014c8f5819b08e201fc075832906820d3c0ff800504b64ebc945407f800201a454c802302c6097c02980c7019a14fc8a890af22f249cc137831901020ea40ca824080f300e4053407380022a64011806900ea01cc0aa8161061a066a006c0011532008c006806880e7000454c8023055e00c404287871e9a01bc0ef80750f8a184c03483e5010201cc0cd800da15e031c0068039052101ce0008a99004601bc0ef934f0a2a01a40df8567011101be000806f1fda01d2037c0011532008c01882af00d2058c042878d1ede01bc03190a518960202037c0011532008c157803100d2058c04287871e9a000e00093c70006312c0cd82c9075217e40404069800243a4047403d800200f202fc0c1001e02fa02dc5390089012623d940880130124004405985521c8c00c85870a2e123c28c86750cae1954413824a80af0454007814880a30aa402b404d899a0bea013d2f526d2194a010c10d25e100660b38a90801318b440540078a6204a42f485568003000472d800880070ad4a88400180b6001c12e80590022001c1158003037601bc07b904f0f0e3d44a8a8000800f0044010823b0042001c03780590002009c154801926b21e1c7a881210272065c026401980420062013c02100060402010c00700de0164008800109e20024274802102f2065c0aa812f0916009a010c4e9000e01bc00180590002008415481170276544c44c4021826e0c5406e4007800e097400380110476001c000856d00de000c02c802102020aa49ac87871ea2405c0ca8121009b544c9584021800e006600080510011001e000856d00de01640018011000e08ac0dd80f7087a413a003c4e9000215b403780590022001c0b1804d00b2001c0b180010ada0084154801880430164003816309d200042b6806f0006008406e40078022017c003806880bf01cc000806f00b200245e780ff00be413a003c007000101ce0018001000e088a037c0010c0e002202fc7871ea20dc4844405980b2016e00495250001016602c800109e2002404b82ab0a62179c3ad913b0d224c2c5de84bf04ae0d7a02cd13f00110146278848b0215013612180219bba49f200ccddd01ad001e1b380088007312c000c00924da0064003800104120084288800304b9008600080091fda06ca00cc007002200041158209001214c402380cf004206cc00c80f7009a054c15f80ed00c60d54052923d0f0e3d444f6816d22750136000825d000e000400480110456011c29880210366006407b820909d649f42ad802b00fe1e1c02d806301a21694409804d093e18dc89d844700510066067812d2056054c00c4001800e00040288207005601640a691e7024d01660008051040e0a5c008823304ea001c0048531008e033c010821702c63d1c3c787f700b2065402f80630e460ac4a6a861b0c52183ca118ec70752071c1f6405f819e01f40ba8f5d271603b406283fb055e0b2a02cc007000201441038009008e14c401082171e8e1e1c7a88ff521121e82028c001002208cc00380091fda085c0b18019029a04bc09340198a62401c307849d00c60e4c7634001800e01f40088009033e000405e8059036e017c028815302aa0b141968179028e4e6c3ca80190f1248f40a7405189d60144013405f833e13ac008839b048604ec09282a9063e037202cc531008e033c010805902a60afc0b180ed00c603fc034835527360c040504059819e067c2758531004e0e6c2ad85cf0486034403181751eba40ac054810d055e0c4a013d27d01fd0006003807d00123fb402f802700020c14193402780123fb4008817900d204bc11d400180123fb402e819f091a009c2e7923900de1e1c3da88410ae607440e9939900020e44390805880df3d44a568322804f067c0a3855f004e042a02fc00922ce12fc2989007025a001c023807d019e12740f180eb02a6047c7d38073003a012c06090ed0f2a1e24886808280b700449e38028800f002489f800680ab13541978150800f0144008828104220a6c14f82a5043a13ac0cf855b0b9e015413e8305000e0a24026939b068e1e64428805f2739001e140821d00aa)))) (q (q (ReplayFast.packedGroup 6 0x93442d88970a5a01340d092d513a10136084803d0082013c251806102260984858807a8097042401e852902260116251804080770e8c01cc0750bde4d8c3ad807509da01ac03485ef06f6436a01bc033005602ba01ad08b00e9008e00280bc803b4d647b893988037006c60b945f0036133c00e809506f1007600d85e52a4a13b435b837306d60cec73792f70d5613fc920801d283a4c2c85f847c803b019c032901a803713bc00d95190001006e079926d0222006c35584a300dd006e03e86c506ee151452982f50089005e27784f1002e02042e7808e802f0044278801f002e000400d8113283e00a200dc4bb2275005e25d8f85015a00a2007c0ff011e02040db8199147d000601185fd002e035401192830a0e0fac007903b007213bc01b80cd004e4774025800129063e02000c023001e009c13f803b027600d4062801b022e00dc06693a521e2007417381030e660002025d1dd0eda0b7c3ab808a802f008c02e8039001e005c283403981ea008c35580d5001e3d0425180ca806b008c026800e803717dc0114017a22e02ea007c023001e49b4065400f801e008c00b947101a9003e00780d5002f128c07a400f801e028c0628023091a00dc066801701820de497b8c17067e01b200bc0230bee045c277813b25ea22242fe80bb002e4b6c0ac81650a66042c06c80f6800303dc0b28000802b4b6c05d4001899e00dc09d80cd01a602ec27e84cb097e03dc000872308a600540c98039019e35fc00d8b8f032a06c486a80f5006a402c3fb83f1068200e427e84bf1dde21bc5de853904a218dc1a9812b1106183c075804b0cea145425984b7093e470c2c3403588a61eec40c8849039e0434038804b25e2155432885150a7218dc2c384b1093d006e0a28034802b133c06980f70e46000401b80bb00ae13f426684c9099612fc25d80150f76006c777875b10de0cfc7cc90db051a2fac5328287247608e4a10401b81ee006c01ac75b0665006e09d84530e4606540e7810d25e2155409185150b7a06443ba809b037a2eaa00ac4cf01ee04ec0698001006e033405d84fd097e12ec3fb835d07523bbc3ad833f21b63e642bb81070d720a1c00a801b2749005e267813b01a612fc00b80f70002429483d8849032a06643fb810b06ba0ea49c74017899e13f409d85cf0786005c545890901ea2a3401a9399151e21049c9866114c2296c2098a72806b2a34545871b0cda1ddc16f8a6121fe296c5394017899e13f409d85cf01a602ec02b80170e3600d41e1877715be102c2038ac915b20a8c44540358276173c23f865f02ea03d408584e700b64db200bc5cf27322124420884b0f8a1ef402880f5002e26ac9c986610eee102c56540178806105c14c90bf03fe007400b809b041e184c1518035043501465708403082e2b2485f82a30135002e26584bf00a2002c929814680a305740b384bf017202d403980510202494c072407385520454929810480a302e40b3815300ae13f425f90510f1e1f140418ce9029201cc09e8129019e01442ab91bd01c6148c29986c702d6187432191de810741443c787c502ba054c96980fd01f20414094805101ce03ea02bc4c90996133c25f807f0196015c0b3815d0162494c0874057899a1324092808301ae02d405784cf019602e4054904f0f1a3dbc02b84cb00fe02dc05092f10a2a479438d872322fe11cc05840b7899e0252041c4c9099e132c03f81bf01a2173c050808307b202ea041c4c9099e032c2668125016e02a415480830f1a3dbc3c7900b099601fc06885cf0142015c0a1811125e2048c28a906b0b0e12dc19f84230ce9034602b84c9099e032c265807f099a049427e80d10e361c8c058814f016e02a497885150299053e0df94790175034602b84c9099e032c265807f099a049427e80d1015e3d1c3c68f6f20ee1622068c0b701520aa4041878d1ede29ac2c440578992133c06584cb00fe015c050855b029e04a406b85cf01a245cc015812d015d034626484cb00fe015c050855b099a049426780cb09fa04a406b85cf01a202c40a7810d0e361ddc226847103aa02a43db82a9230d053e0b1812901ad015e09484c9099e032c265807f099a049425f930b202e113406b8163021a065421d9375039e1edc3c48f4726b202bc05b8056829b1c8c058871b055241843bb80a108e60b6406b414b9c3a2d72049c0050079000600080928293000416a4147800236c20a1c00116f104f60008b74827700046914139800232c209bc0011bf904d6000828e825f000412f4127800237d2092c0011bd904860008dd6823f00046dd411d8002375208dc0011945045e0008d30822700040ef411180022dda087c0011b51042e0008d20820b00046d241018002327207fc001033503f60008b5e81f700046d140f980022d8207bc0011a5103d60008d2c81e700045be40f1800232a2077c0011be103b60008dbc81d3000465640e580023292071c0011b7d03760008ca081b7000464f40d7800236ca06ac0011909034e0008d26819b000459440cb800234aa062c0011a6903060008d32816700046ed40b180023762047c001011d02be0008ca6815300046e740a7800237ca040c001010102960008cae814300046f5409f800237fa04ec0011b6901ee000807a8137000469240978002372a048c0011b5d02360008dc28113) (q (ReplayFast.packedGroup 5 0x1402a40098056445c031802b007200240a98011003e1c8c03d802d0002005c00e808e805b006489f8112805700640898063000a004400f8053025e024c00982a70052001c01580c308a600b403d8261010e4df416d402d803245ac08940098012044c00cc045012500260318019011e0594008801f0e46002401c802d0002007600e8c4b010100b600484d50dc500260318019011e05940028011003e004c06182a708a6270c29b89c905b6081470390ff22a6002200cc01100c6001c01d807b0052005c8ab8000802f024c01680070102156c008801f0e460064a7381670b96005c3c3878d10263dbc8f285151ee618dc02084e7009e44da01dc0070022445c01440398022007c156911700f500d615482d88063141c02b84fe8057001c047952501ad0096012803d006200ac97a92f1025202ea018c0350a2a024c01c8031014a49b405785f701d2156c01d8077046a4aec3c3878d29e24bd47b7800b0b0e198c9c980f08077028c09c4039814604e401282a9023500d601580008063001c0498025005602ec97b4025814604e401d80311896029401a80db0b9e156c012809308e200e497a802b000200dc0b1809309fa40a48b94039a9e2024a018c02b000200d406d8163004a024c62580a51e8203741578031010a1e347b793990e3611c41954035a836024a012cc4b014a00ac000809301ca009406e8031007203a42ad81671522173c01a4025805600040728c4b014a024c0518f41006e009406d816105a21e347b790a5007703a401cc5f7012500d6a0d80da80572e640494007800e12bc04a40258272507c0574007800e1ba40314007800e004400f40078072000401a8167021200f40158043026a06fc2cf82d10f1e1e348058f6f1d3e03fc2ae80070226507c02c8012800f00ec01a85e900723a7c07f8025075200040b38109007a00ac168878d1ede1c8c2ae85870a2a1e3c3e282b10786001a012c00102ce042401e802b05a21e347b787230aba161c28a81290f0e3d343c787f705620fbc1f681411eb60d0422680c7032a03ac0fd804700be507c089400780f604a432d8109007a00e4000802b000e004c16d8261004a0a62003c0390002507c0038112807713c42f48053025e02ac2b587611f32553c0b7403980a604bc01c937d022500e60848045007900d601c8001009600d201cc03b00720124026801f2392004a026c03b0072132c1a88b090241012601d8a530072012c0978013283e012408987590351012ea8b8038807700e4a8b80390076012c57e403b8076007c084803d209e1e2c7e6802b00fa0bd405f80631d3e03fc0ad81bf0b3e17bc01c8183139a) (ReplayFast.packedGroup 4 0x17dc0014009801a000c355802524da002403f400d800600345cc8000801b003408e80a3026e01f4001926d00fe003c098851525ea17f400a400f801a028c09b807d000649b403f860f0c26009c044400d800649b403f9471004a002625180ee800b000c27685eb0061000e049800300ea01042518fed0225000e0068005001e00040498017011e3d1c3c38f4d02c6008c004813500221d6c001820d16060aec85f835501fe28141d483f7080627cc2ae9179027e27dc50188b301920382001c0110012003c0008017011e058c0498f470f0e3d340018013001a1e3c809807b04c221bc16e93ef060d0046004800f0002005c047816301263d1c3c38f4d0006037a006c00f0002024c00b808f1e8e1e1c7a681630012004400f82a90006004a002c00f0002024c00b808f1e8e1e1c7a68163000a008c00483c300220b2c0018029001a21bc4e9828d0689005e00b800900a604bc00c811305d60ad410a400f8012003c0c29157001e005e00380de801f002400e84bf24a6002400e84bf0316005c089808f0786004400f809301fe05642ae802b010206dc2e78199149200b417a8471059a292c522800f0cd619b42c28a4f108a1d947be8a4d14a22fd4017402d800a030c4e0402b801206d4230930a803b00fc0c5800518ca070404c40178012))) (q (ReplayFast.packedGroup 3 0xca38865b002200042fe92db1b7214540028fe900160a7408a81c50019002e00185fd25b614540968db928e21aac0088001001249b400d82350c1e009c04882d900f2048c0ed817b087650aa002c003000e51c435580110002002493680050152035c01a80a0800f00240088001000649b401b80130bfa4bd4007800b24aa1e343dc8f6f002a001c05d83d9013a029c0a593990a2a0084a094007800617f40078011000249543c68f6f0012001c0949149014e155428a8523269e47942a2808d0e4604640594015800617f400784a30049004ea78800280232e64001400f800613bc018400d85520abc07640098012) (q (ReplayFast.packedGroup 2 0x4004926d0036049408f941d006608d40a582870c1e027c32481231e86076c3af843b0ee9002e003800324da08348b1800b0249001e00185fd25b6148c28a812d1b7251c4355801100020024936801b053a0034092811f0242001c019814b02663e4c04f400d899a087a003c1210542025a002c007025a) (ReplayFast.packedGroup 1 0x324da001400080250026133409284a3024d000600280030bfa0bbc0058007000617f496d85330a2a04b46dc86ab0022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39475 : (runProg 6 (evenMask 217) (s39475,get4 s39475 0) p39475).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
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
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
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
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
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
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [24, 58] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 12] [58] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 46] [58] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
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
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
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
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  intro h8 h36 h38 h55 h71 h74 h85 h99 h108 h116 h119 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u117 := (R u119 (R u101 (R u85 Z2742 85) 101) 119)
  have u120 := (R u128 (R u119 (R u116 Z2890 116) 119) 128)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s39475 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3616,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u1 Z833 1),(R (R Z4810 u8 8) u124 124),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1534,(R Z6460 u99 99),Z1534,Z1534⟩,⟨(R u128 (R u108 Z2480 108) 128),Z7293,(R u128 (R u108 Z2480 108) 128),(R u128 (R u108 Z2480 108) 128)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3829,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1032,Z5158,Z1032,Z1032⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6664,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R (R Z2801 u117 117) u120 120),(R Z7458 u99 99),(R (R Z2801 u117 117) u120 120),(R (R Z2801 u117 117) u120 120)⟩⟩,⟨⟨(R u91 Z550 91),Z4140,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1214,Z5972,Z1214,Z1214⟩,⟨(R Z2059 u100 100),Z6836,(R Z2059 u100 100),(R Z2059 u100 100)⟩,⟨(R u57 Z3106 57),Z7707,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u74 Z709 74),Z4508,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R u91 Z1391 91),(R Z6137 u71 71),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2350 u38 38),Z6989,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3661,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z910,(R Z4857 u8 8),Z910,Z910⟩,⟨Z1552,Z6504,Z1552,Z1552⟩,⟨Z2577,(R Z7334 u99 99),Z2577,Z2577⟩⟩,⟨⟨(R Z322 u8 8),Z3866,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1107,Z5209,Z1107,Z1107⟩,⟨(R u36 Z1819 36),(R Z6734 u71 71),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u57 Z2917 57),Z7516,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u108 Z598 108),(R Z4239 u120 120),(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1241,Z6012,Z1241,Z1241⟩,⟨(R u108 Z2145 108),(R Z6885 u71 71),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨Z3175,(R Z7773 u99 99),Z3175,Z3175⟩⟩,⟨⟨Z737,Z4628,Z737,Z737⟩,⟨(R u91 Z1425 91),Z6249,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2386,(R Z7053 u71 71),Z2386,Z2386⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3742,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z935,Z5059,Z935,Z935⟩,⟨(R u91 Z1591 91),Z6546,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u119 (R u116 Z2621 116) 119),(R Z7365 u99 99),(R u119 (R u116 Z2621 116) 119),(R u119 (R u116 Z2621 116) 119)⟩⟩,⟨⟨(R Z403 u71 71),(R Z3988 u8 8),(R Z403 u71 71),(R Z403 u71 71)⟩,⟨(R u85 Z1129 85),Z5441,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u101 Z1894 101),Z6773,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u121 Z2942 121),Z7554,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z643,Z4324,Z643,Z643⟩,⟨Z1307,(R Z6065 u99 99),Z1307,Z1307⟩,⟨(R u108 Z2197 108),Z6924,(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u128 Z3199 128)⟩,⟨⟨Z780,(R Z4751 u8 8),Z780,Z780⟩,⟨Z1496,(R Z6316 u99 99),Z1496,Z1496⟩,⟨Z2430,(R Z7085 u71 71),Z2430,Z2430⟩,Z3489⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3775,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1001,Z5095,Z1001,Z1001⟩,⟨(R u128 Z1636 128),(R Z6583 u99 99),(R u128 Z1636 128),(R u128 Z1636 128)⟩,⟨Z2757,Z7426,Z2757,Z2757⟩⟩,⟨⟨(R u74 Z504 74),(R Z4048 u8 8),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1156,(R Z5848 u120 120),Z1156,Z1156⟩,⟨(R u37 Z1959 37),Z6798,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u121 Z2978 121),(R Z7657 u99 99),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z685,(R Z4412 u124 124),Z685,Z685⟩,⟨(R u27 Z1365 27),(R Z6108 u71 71),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u101 Z2304 101),(R Z6950 u99 99),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u119 Z3251 119)⟩,⟨⟨Z814,(R Z4778 u8 8),Z814,Z814⟩,⟨Z1517,(R Z6366 u99 99),Z1517,Z1517⟩,⟨(R u128 Z2464 128),(R Z7123 u71 71),(R u128 Z2464 128),(R u128 Z2464 128)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3633,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R Z4822 u8 8) u120 120),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1539,Z6469,Z1539,Z1539⟩,⟨(R u121 Z2516 121),(R Z7298 u99 99),(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨Z287,Z3835,Z287,Z287⟩,⟨Z1036,Z5171,Z1036,Z1036⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6716,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u119 Z2850 119),Z7474,(R u119 Z2850 119),(R u119 Z2850 119)⟩⟩,⟨⟨(R u91 Z558 91),Z4161,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1224 u8 8),Z5985,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R (R Z2063 u100 100) u120 120),Z6843,(R (R Z2063 u100 100) u120 120),(R (R Z2063 u100 100) u120 120)⟩,⟨(R u57 Z3118 57),(R Z7733 u99 99),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z713,Z4532,Z713,Z713⟩,⟨(R u27 Z1395 27),(R Z6145 u71 71),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2355 u38 38),Z6996,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3373⟩⟩,⟨⟨⟨Z35,Z3670,Z35,Z35⟩,⟨Z921,(R (R Z4886 u8 8) u124 124),Z921,Z921⟩,⟨(R u27 Z1559 27),Z6513,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u116 Z2581 116),Z7343,(R u116 Z2581 116),(R u116 Z2581 116)⟩⟩,⟨⟨Z391,Z3875,Z391,Z391⟩,⟨Z1111,(R Z5219 u124 124),Z1111,Z1111⟩,⟨(R (R (R u36 Z1842 36) u44 44) u52 52),(R (R Z6739 u71 71) u99 99),(R (R (R u36 Z1842 36) u44 44) u52 52),(R (R (R u36 Z1842 36) u44 44) u52 52)⟩,⟨(R u57 Z2925 57),Z7523,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u108 (R u74 Z604 74) 108),Z4256,(R u108 (R u74 Z604 74) 108),(R u108 (R u74 Z604 74) 108)⟩,⟨(R Z1251 u120 120),(R Z6032 u71 71),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u108 Z2154 108),(R Z6890 u71 71),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R Z3181 u64 64),Z7803,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z753,(R Z4664 u124 124),Z753,Z753⟩,⟨Z1447,(R Z6257 u99 99),Z1447,Z1447⟩,⟨Z2395,(R Z7058 u71 71),Z2395,Z2395⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3747,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u27 Z954 27),Z5066,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u91 Z1598 91),Z6552,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R (R (R u116 (R Z2694 u100 100) 116) u120 120) u124 124),Z7374,(R (R (R u116 (R Z2694 u100 100) 116) u120 120) u124 124),(R (R (R u116 (R Z2694 u100 100) 116) u120 120) u124 124)⟩⟩,⟨⟨(R u1 Z417 1),(R Z4004 u8 8),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1133,(R Z5490 u120 120),Z1133,Z1133⟩,⟨(R u101 Z1932 101),Z6781,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨Z2946,Z7635,Z2946,Z2946⟩⟩,⟨⟨(R Z665 u69 69),Z4344,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R Z1331 u10 10),Z6069,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u108 Z2256 108),Z6932,(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z3203⟩,⟨⟨Z790,(R Z4757 u8 8),Z790,Z790⟩,⟨Z1503,Z6325,Z1503,Z1503⟩,⟨Z2434,(R Z7090 u71 71),Z2434,Z2434⟩,Z3510⟩⟩,⟨⟨⟨Z184,Z3787,Z184,Z184⟩,⟨Z1016,Z5107,Z1016,Z1016⟩,⟨Z1643,Z6605,Z1643,Z1643⟩,⟨Z2764,(R Z7435 u99 99),Z2764,Z2764⟩⟩,⟨⟨(R u74 Z508 74),Z4072,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u85 Z1176 85),Z5922,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u37 Z1971 37),Z6818,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2982 121),Z7673,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z694 u10 10),Z4436,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u27 Z1377 27),(R Z6114 u71 71),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2313 101),Z6956,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u128 Z3300 128)⟩,⟨⟨Z819,(R Z4784 u8 8),Z819,Z819⟩,⟨Z1522,Z6372,Z1522,Z1522⟩,⟨(R u108 Z2468 108),(R Z7131 u71 71),(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3641,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z896,(R (R Z4834 u8 8) u120 120),Z896,Z896⟩,⟨Z1543,Z6494,Z1543,Z1543⟩,⟨Z2551,Z7304,Z2551,Z2551⟩⟩,⟨⟨(R Z294 u69 69),Z3854,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u85 Z1079 85),(R Z5180 u124 124),(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R Z1737 u38 38),Z6721,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R (R u119 (R Z2856 u117 117) 119) u120 120),Z7502,(R (R u119 (R Z2856 u117 117) 119) u120 120),(R (R u119 (R Z2856 u117 117) 119) u120 120)⟩⟩,⟨⟨(R (R Z588 u10 10) u44 44),(R Z4180 u124 124),(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨Z1228,(R Z5994 u99 99),Z1228,Z1228⟩,⟨(R u121 Z2096 121),(R Z6851 u99 99),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z3138 121),Z7742,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z717,Z4548,Z717,Z717⟩,⟨(R u27 Z1400 27),(R Z6150 u71 71),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2374,(R Z7004 u99 99),Z2374,Z2374⟩,Z3380⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3692,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z927,(R Z4892 u8 8),Z927,Z927⟩,⟨(R u27 Z1570 27),(R Z6534 u99 99),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2586,Z7350,Z2586,Z2586⟩⟩,⟨⟨Z395,Z3881,Z395,Z395⟩,⟨Z1115,(R Z5323 u120 120),Z1115,Z1115⟩,⟨(R u37 Z1879 37),(R Z6745 u71 71),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u121 Z2931 121),(R Z7531 u99 99),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z608,Z4272,Z608,Z608⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6044,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 (R u74 Z2158 74) 108),(R Z6895 u71 71),(R u108 (R u74 Z2158 74) 108),(R u108 (R u74 Z2158 74) 108)⟩,(R u128 Z3187 128)⟩,⟨⟨Z763,(R Z4684 u124 124),Z763,Z763⟩,⟨Z1476,Z6269,Z1476,Z1476⟩,⟨Z2406,(R Z7071 u71 71),Z2406,Z2406⟩,Z3449⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3754,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u91 Z973 91),Z5072,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1618,(R Z6570 u99 99),Z1618,Z1618⟩,⟨(R (R (R u116 (R Z2698 u100 100) 116) u120 120) u124 124),Z7400,(R (R (R u116 (R Z2698 u100 100) 116) u120 120) u124 124),(R (R (R u116 (R Z2698 u100 100) 116) u120 120) u124 124)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z4024 u8 8),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1137,Z5587,Z1137,Z1137⟩,⟨(R u101 Z1936 101),Z6785,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u57 Z2950 57),(R Z7643 u99 99),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z670 u69 69),Z4364,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u74 Z1347 74),Z6078,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R (R u108 Z2272 108) u124 124),(R Z6937 u99 99),(R (R u108 Z2272 108) u124 124),(R (R u108 Z2272 108) u124 124)⟩,(R (R Z3233 u55 55) u64 64)⟩,⟨⟨(R Z799 u8 8),(R (R Z4765 u8 8) u124 124),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1507,Z6340,Z1507,Z1507⟩,⟨Z2444,(R (R Z7109 u71 71) u99 99),Z2444,Z2444⟩,Z3538⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3810,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R u116 Z1022 116),Z5115,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u128 Z1647 128),Z6610,(R u128 Z1647 128),(R u128 Z1647 128)⟩,⟨(R Z2776 u38 38),(R Z7444 u99 99),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z512,Z4100,Z512,Z512⟩,⟨(R u119 (R u85 Z1187 85) 119),(R Z5957 u71 71),(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨(R u119 (R u101 Z1998 101) 119),Z6823,(R u119 (R u101 Z1998 101) 119),(R u119 (R u101 Z1998 101) 119)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7691,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z701,(R Z4456 u120 120),Z701,Z701⟩,⟨(R u91 Z1382 91),(R Z6125 u71 71),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2322 101),Z6974,(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u128 (R Z3313 u124 124) 128)⟩,⟨⟨Z823,(R (R Z4795 u8 8) u120 120),Z823,Z823⟩,⟨Z1526,Z6390,Z1526,Z1526⟩,⟨(R u108 Z2472 108),(R (R Z7139 u71 71) u99 99),(R u108 Z2472 108),(R u108 Z2472 108)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3649,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z905,(R (R Z4845 u8 8) u120 120),Z905,Z905⟩,⟨Z1547,(R Z6500 u99 99),Z1547,Z1547⟩,⟨(R u116 Z2568 116),Z7315,(R u116 Z2568 116),(R u116 Z2568 116)⟩⟩,⟨⟨(R Z298 u69 69),Z3861,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u117 117),(R Z5189 u120 120),(R (R u85 (R Z1093 u69 69) 85) u117 117),(R (R u85 (R Z1093 u69 69) 85) u117 117)⟩,⟨(R Z1762 u100 100),Z6726,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R (R Z2881 u52 52) u55 55) u64 64),Z7509,(R (R (R Z2881 u52 52) u55 55) u64 64),(R (R (R Z2881 u52 52) u55 55) u64 64)⟩⟩,⟨⟨(R u74 Z592 74),Z4200,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨Z1233,Z5998,Z1233,Z1233⟩,⟨Z2134,Z6860,Z2134,Z2134⟩,⟨(R Z3155 u117 117),Z7756,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z728,(R Z4608 u120 120),Z728,Z728⟩,⟨(R u27 Z1404 27),Z6234,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2379,Z7013,Z2379,Z2379⟩,Z3386⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3708,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z931,Z4906,Z931,Z931⟩,⟨(R u91 Z1584 91),Z6538,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R (R Z2615 u52 52) u55 55),Z7357,(R (R Z2615 u52 52) u55 55),(R (R Z2615 u52 52) u55 55)⟩⟩,⟨⟨Z399,Z3886,Z399,Z399⟩,⟨(R u85 Z1125 85),(R Z5413 u120 120),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R (R u37 Z1888 37) u38 38),Z6768,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u121 Z2935 121),Z7540,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z618,(R Z4304 u124 124),Z618,Z618⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6058,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2170,Z6918,Z2170,Z2170⟩,(R u128 Z3195 128)⟩,⟨⟨(R Z774 u71 71),(R Z4716 u120 120),(R Z774 u71 71),(R Z774 u71 71)⟩,⟨Z1483,Z6310,Z1483,Z1483⟩,⟨Z2420,(R Z7076 u71 71),Z2420,Z2420⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3759,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z985,(R Z5084 u120 120),Z985,Z985⟩,⟨(R Z1630 u64 64),(R Z6579 u99 99),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R (R Z2722 u21 21) u55 55),Z7408,(R (R Z2722 u21 21) u55 55),(R (R Z2722 u21 21) u55 55)⟩⟩,⟨⟨(R u74 Z497 74),(R (R Z4035 u8 8) u120 120),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1141,(R Z5634 u120 120),Z1141,Z1141⟩,⟨(R u101 Z1940 101),Z6794,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u57 Z2954 57),Z7649,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z675,Z4388,Z675,Z675⟩,⟨(R u74 Z1353 74),Z6090,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2276,Z6943,Z2276,Z2276⟩,(R u128 Z3240 128)⟩,⟨⟨Z806,(R Z4771 u8 8),Z806,Z806⟩,⟨Z1512,Z6358,Z1512,Z1512⟩,⟨(R (R Z2460 u44 44) u64 64),(R Z7118 u71 71),(R (R Z2460 u44 44) u64 64),(R (R Z2460 u44 44) u64 64)⟩,Z3547⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3816,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u116 Z1028 116),(R Z5135 u124 124),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u128 Z1651 128),Z6619,(R u128 Z1651 128),(R u128 Z1651 128)⟩,⟨Z2796,Z7450,Z2796,Z2796⟩⟩,⟨⟨(R u91 Z541 91),Z4120,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1206,Z5967,Z1206,Z1206⟩,⟨(R (R Z2035 u8 8) u38 38),(R Z6830 u99 99),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R (R (R Z3073 u44 44) u52 52) u64 64),(R Z7699 u99 99),(R (R (R Z3073 u44 44) u52 52) u64 64),(R (R (R Z3073 u44 44) u52 52) u64 64)⟩⟩,⟨⟨Z705,Z4480,Z705,Z705⟩,⟨(R u91 Z1387 91),(R Z6132 u71 71),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2341,(R Z6983 u99 99),Z2341,Z2341⟩,Z3317⟩,⟨⟨Z827,(R Z4804 u8 8),Z827,Z827⟩,⟨Z1530,Z6456,Z1530,Z1530⟩,⟨Z2476,(R Z7147 u71 71),Z2476,Z2476⟩,Z3604⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3619,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z859 65),(R Z4811 u8 8),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1536,Z6461,Z1536,Z1536⟩,⟨(R u128 Z2481 128),Z7295,(R u128 Z2481 128),(R u128 Z2481 128)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3830,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u116 Z1033 116),Z5159,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6680,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R (R Z2802 u117 117) u120 120),Z7462,(R (R Z2802 u117 117) u120 120),(R (R Z2802 u117 117) u120 120)⟩⟩,⟨⟨(R u91 Z554 91),Z4144,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1216,Z5973,Z1216,Z1216⟩,⟨(R (R Z2060 u100 100) u120 120),(R Z6839 u99 99),(R (R Z2060 u100 100) u120 120),(R (R Z2060 u100 100) u120 120)⟩,⟨(R u57 Z3110 57),Z7709,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u74 Z710 74),Z4512,(R u74 Z710 74),(R u74 Z710 74)⟩,⟨(R u91 Z1392 91),(R Z6138 u71 71),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2351 u38 38),(R Z6992 u99 99),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3663,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z911,(R (R Z4872 u8 8) u120 120),Z911,Z911⟩,⟨Z1553,Z6509,Z1553,Z1553⟩,⟨(R u116 Z2578 116),Z7335,(R u116 Z2578 116),(R u116 Z2578 116)⟩⟩,⟨⟨(R Z323 u8 8),Z3868,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1108,Z5215,Z1108,Z1108⟩,⟨(R u36 Z1822 36),(R Z6736 u71 71),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u57 Z2918 57),Z7517,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u108 Z600 108),(R Z4240 u120 120),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1244,Z6018,Z1244,Z1244⟩,⟨(R u108 (R u74 Z2147 74) 108),(R Z6886 u71 71),(R u108 (R u74 Z2147 74) 108),(R u108 (R u74 Z2147 74) 108)⟩,⟨Z3178,(R Z7782 u99 99),Z3178,Z3178⟩⟩,⟨⟨Z739,Z4644,Z739,Z739⟩,⟨(R u91 Z1426 91),Z6250,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2388,(R Z7054 u71 71),Z2388,Z2388⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3743,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u27 Z941 27),Z5061,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u91 Z1592 91),Z6547,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u116 Z2624 116),(R Z7367 u99 99),(R u116 Z2624 116),(R u116 Z2624 116)⟩⟩,⟨⟨(R Z404 u71 71),(R Z3992 u8 8),(R Z404 u71 71),(R Z404 u71 71)⟩,⟨(R u85 Z1130 85),Z5443,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u101 Z1895 101),Z6774,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u121 Z2943 121),Z7558,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z644,Z4328,Z644,Z644⟩,⟨Z1318,(R Z6066 u99 99),Z1318,Z1318⟩,⟨(R u108 Z2203 108),Z6926,(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R u128 Z3200 128)⟩,⟨⟨Z783,(R Z4753 u8 8),Z783,Z783⟩,⟨Z1500,Z6317,Z1500,Z1500⟩,⟨Z2431,(R (R Z7086 u71 71) u99 99),Z2431,Z2431⟩,Z3491⟩⟩,⟨⟨⟨Z172,Z3776,Z172,Z172⟩,⟨(R Z1011 u52 52),(R Z5098 u120 120),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1640,(R Z6584 u99 99),Z1640,Z1640⟩,⟨Z2758,Z7428,Z2758,Z2758⟩⟩,⟨⟨(R u74 Z505 74),Z4052,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨(R (R Z1170 u21 21) u55 55),(R Z5882 u71 71),(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,⟨(R u37 Z1960 37),Z6800,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u121 Z2979 121),Z7661,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z686,Z4416,Z686,Z686⟩,⟨(R u27 Z1367 27),(R Z6109 u71 71),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u101 Z2307 101),Z6951,(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u119 Z3257 119)⟩,⟨⟨Z815,(R (R Z4780 u8 8) u120 120),Z815,Z815⟩,⟨Z1518,(R Z6368 u99 99),Z1518,Z1518⟩,⟨Z2465,(R Z7125 u71 71),Z2465,Z2465⟩,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3635,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z4827 u8 8),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1540,Z6470,Z1540,Z1540⟩,⟨(R u121 Z2523 121),Z7299,(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨Z288,Z3837,Z288,Z288⟩,⟨(R u85 Z1069 85),(R Z5174 u120 120),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6717,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R (R u119 (R Z2853 u117 117) 119) u120 120),Z7476,(R (R u119 (R Z2853 u117 117) 119) u120 120),(R (R u119 (R Z2853 u117 117) 119) u120 120)⟩⟩,⟨⟨Z560,Z4164,Z560,Z560⟩,⟨(R Z1225 u8 8),Z5990,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2064,Z6845,Z2064,Z2064⟩,⟨(R u57 Z3123 57),(R Z7735 u99 99),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R u74 Z714 74),(R Z4539 u120 120),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u27 Z1397 27),(R Z6146 u71 71),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2361,Z6998,Z2361,Z2361⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3689,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z922,(R Z4888 u8 8),Z922,Z922⟩,⟨(R u27 Z1560 27),Z6514,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u116 Z2582 116),(R Z7344 u99 99),(R u116 Z2582 116),(R u116 Z2582 116)⟩⟩,⟨⟨Z392,Z3876,Z392,Z392⟩,⟨Z1112,Z5220,Z1112,Z1112⟩,⟨(R (R (R u36 Z1843 36) u44 44) u52 52),(R Z6740 u71 71),(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R (R u36 Z1843 36) u44 44) u52 52)⟩,⟨(R u57 Z2927 57),Z7525,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u74 Z605 74),Z4260,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R Z1252 u120 120),Z6038,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u108 Z2155 108),(R Z6891 u71 71),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R Z3182 u64 64),Z7805,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z754,Z4665,Z754,Z754⟩,⟨(R Z1469 u21 21),(R Z6258 u99 99),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2401,(R (R Z7059 u71 71) u99 99),Z2401,Z2401⟩,Z3443⟩⟩,⟨⟨⟨Z88,Z3749,Z88,Z88⟩,⟨(R u91 Z964 91),(R Z5069 u120 120),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1603,Z6558,Z1603,Z1603⟩,⟨(R (R (R u116 Z2695 116) u120 120) u124 124),Z7383,(R (R (R u116 Z2695 116) u120 120) u124 124),(R (R (R u116 Z2695 116) u120 120) u124 124)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4008 u8 8),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1134,Z5492,Z1134,Z1134⟩,⟨(R u101 Z1933 101),Z6782,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R u57 Z2947 57),Z7637,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z666 u69 69),Z4348,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R Z1332 u10 10),Z6070,(R Z1332 u10 10),(R Z1332 u10 10)⟩,⟨(R u108 Z2262 108),Z6934,(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3204⟩,⟨⟨Z793,(R Z4759 u8 8),Z793,Z793⟩,⟨Z1504,Z6328,Z1504,Z1504⟩,⟨Z2435,(R Z7092 u71 71),Z2435,Z2435⟩,Z3512⟩⟩,⟨⟨⟨Z188,Z3789,Z188,Z188⟩,⟨Z1018,Z5109,Z1018,Z1018⟩,⟨Z1644,Z6606,Z1644,Z1644⟩,⟨Z2766,Z7436,Z2766,Z2766⟩⟩,⟨⟨(R u74 Z509 74),Z4080,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u119 (R u85 Z1178 85) 119),Z5953,(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨(R u37 Z1973 37),Z6819,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7675,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u74 Z698 74),Z4444,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R u91 Z1378 91),(R Z6116 u71 71),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2316 101),Z6971,(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u128 Z3306 128)⟩,⟨⟨Z820,(R Z4785 u8 8),Z820,Z820⟩,⟨Z1523,Z6377,Z1523,Z1523⟩,⟨(R u128 Z2469 128),(R Z7132 u71 71),(R u128 Z2469 128),(R u128 Z2469 128)⟩,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3642,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z898,(R Z4838 u8 8),Z898,Z898⟩,⟨Z1544,Z6496,Z1544,Z1544⟩,⟨Z2560,Z7310,Z2560,Z2560⟩⟩,⟨⟨(R Z295 u69 69),Z3858,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5181,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z1755,(R Z6722 u99 99),Z1755,Z1755⟩,⟨(R u119 (R Z2858 u117 117) 119),(R Z7503 u99 99),(R u119 (R Z2858 u117 117) 119),(R u119 (R Z2858 u117 117) 119)⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z4184,(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨Z1229,(R Z5995 u99 99),Z1229,Z1229⟩,⟨Z2112,(R Z6853 u99 99),Z2112,Z2112⟩,⟨(R u121 Z3143 121),Z7743,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z721,Z4552,Z721,Z721⟩,⟨(R u27 Z1401 27),(R Z6158 u71 71),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2376,(R Z7006 u99 99),Z2376,Z2376⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3694,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z928,(R (R (R Z4898 u8 8) u120 120) u124 124),Z928,Z928⟩,⟨(R u27 Z1571 27),(R Z6535 u99 99),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2587,(R Z7353 u99 99),Z2587,Z2587⟩⟩,⟨⟨Z396,Z3882,Z396,Z396⟩,⟨(R u85 Z1122 85),(R Z5348 u120 120),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u37 Z1880 37),Z6764,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u121 Z2932 121),(R Z7533 u99 99),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u108 Z609 108),Z4280,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6046,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 (R u74 Z2159 74) 108),(R Z6896 u71 71),(R u108 (R u74 Z2159 74) 108),(R u108 (R u74 Z2159 74) 108)⟩,(R u128 Z3188 128)⟩,⟨⟨Z766,Z4688,Z766,Z766⟩,⟨Z1477,Z6302,Z1477,Z1477⟩,⟨Z2414,(R Z7072 u71 71),Z2414,Z2414⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3756,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u91 Z977 91),Z5074,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1620,(R Z6572 u99 99),Z1620,Z1620⟩,⟨(R (R (R u116 (R Z2699 u100 100) 116) u120 120) u124 124),Z7401,(R (R (R u116 (R Z2699 u100 100) 116) u120 120) u124 124),(R (R (R u116 (R Z2699 u100 100) 116) u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z443 65),(R Z4028 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1138,Z5596,Z1138,Z1138⟩,⟨(R u101 Z1937 101),Z6787,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u57 Z2951 57),Z7644,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z671,Z4368,Z671,Z671⟩,⟨(R u74 Z1349 74),Z6080,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R (R u108 (R Z2273 u100 100) 108) u124 124),Z6938,(R (R u108 (R Z2273 u100 100) 108) u124 124),(R (R u108 (R Z2273 u100 100) 108) u124 124)⟩,(R (R Z3236 u55 55) u64 64)⟩,⟨⟨(R Z801 u8 8),(R Z4767 u8 8),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1509,Z6353,Z1509,Z1509⟩,⟨Z2450,(R Z7110 u71 71),Z2450,Z2450⟩,Z3539⟩⟩,⟨⟨⟨(R Z192 u100 100),Z3811,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R u116 Z1025 116),Z5120,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u128 Z1648 128),Z6612,(R u128 Z1648 128),(R u128 Z1648 128)⟩,⟨(R Z2777 u38 38),Z7445,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4108 u120 120),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u119 (R u85 Z1189 85) 119),(R Z5958 u71 71),(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨Z2011,Z6824,Z2011,Z2011⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7692,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u74 Z702 74),(R Z4460 u124 124),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u91 Z1383 91),(R Z6126 u71 71),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2325,Z6976,Z2325,Z2325⟩,(R u128 (R Z3314 u120 120) 128)⟩,⟨⟨Z824,(R Z4800 u8 8),Z824,Z824⟩,⟨Z1527,Z6392,Z1527,Z1527⟩,⟨(R u128 (R u108 Z2473 108) 128),(R (R Z7140 u71 71) u99 99),(R u128 (R u108 Z2473 108) 128),(R u128 (R u108 Z2473 108) 128)⟩,Z3599⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3652,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z906,(R Z4852 u8 8),Z906,Z906⟩,⟨Z1548,Z6501,Z1548,Z1548⟩,⟨(R u116 Z2570 116),Z7317,(R u116 Z2570 116),(R u116 Z2570 116)⟩⟩,⟨⟨Z319,Z3862,Z319,Z319⟩,⟨(R (R u85 (R Z1094 u69 69) 85) u117 117),(R Z5190 u124 124),(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R u85 (R Z1094 u69 69) 85) u117 117)⟩,⟨Z1763,Z6728,Z1763,Z1763⟩,⟨(R (R (R Z2884 u52 52) u55 55) u64 64),Z7512,(R (R (R Z2884 u52 52) u55 55) u64 64),(R (R (R Z2884 u52 52) u55 55) u64 64)⟩⟩,⟨⟨(R u74 Z593 74),Z4220,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1235,Z6000,Z1235,Z1235⟩,⟨(R (R Z2140 u10 10) u44 44),Z6869,(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,⟨Z3158,Z7760,Z3158,Z3158⟩⟩,⟨⟨Z729,(R Z4612 u124 124),Z729,Z729⟩,⟨(R u91 Z1421 91),Z6236,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2380,Z7022,Z2380,Z2380⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3713,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z932,(R Z4949 u124 124),Z932,Z932⟩,⟨(R u91 Z1585 91),Z6539,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R Z2616 u52 52) u55 55),Z7359,(R (R Z2616 u52 52) u55 55),(R (R Z2616 u52 52) u55 55)⟩⟩,⟨⟨(R Z400 u71 71),(R Z3976 u8 8),(R Z400 u71 71),(R Z400 u71 71)⟩,⟨(R u85 Z1126 85),Z5431,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u101 Z1889 101),Z6769,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u121 Z2936 121),Z7541,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z639,Z4308,Z639,Z639⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6060,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2181,Z6921,Z2181,Z2181⟩,(R u128 Z3196 128)⟩,⟨⟨(R Z775 u71 71),(R Z4724 u124 124),(R Z775 u71 71),(R Z775 u71 71)⟩,⟨(R u85 Z1487 85),Z6312,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2424,(R Z7079 u71 71),Z2424,Z2424⟩,Z3473⟩⟩,⟨⟨⟨(R (R Z139 u71 71) u99 99),Z3760,(R (R Z139 u71 71) u99 99),(R (R Z139 u71 71) u99 99)⟩,⟨Z989,(R Z5085 u124 124),Z989,Z989⟩,⟨(R Z1631 u64 64),(R Z6580 u99 99),(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨Z2753,Z7423,Z2753,Z2753⟩⟩,⟨⟨(R u74 Z498 74),(R (R Z4036 u8 8) u120 120),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1147,Z5657,Z1147,Z1147⟩,⟨(R u101 Z1941 101),Z6795,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u57 Z2955 57),(R Z7652 u99 99),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z679,Z4392,Z679,Z679⟩,⟨Z1355,Z6092,Z1355,Z1355⟩,⟨(R u37 Z2278 37),Z6947,(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u128 (R u119 Z3245 119) 128)⟩,⟨⟨Z808,(R Z4775 u8 8),Z808,Z808⟩,⟨Z1513,Z6362,Z1513,Z1513⟩,⟨(R (R Z2461 u44 44) u64 64),(R (R Z7119 u71 71) u99 99),(R (R Z2461 u44 44) u64 64),(R (R Z2461 u44 44) u64 64)⟩,Z3550⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3817,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1029,Z5136,Z1029,Z1029⟩,⟨(R u128 Z1652 128),Z6620,(R u128 Z1652 128),(R u128 Z1652 128)⟩,⟨Z2797,(R Z7453 u99 99),Z2797,Z2797⟩⟩,⟨⟨(R u91 Z544 91),Z4124,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1208,Z5968,Z1208,Z1208⟩,⟨Z2046,Z6831,Z2046,Z2046⟩,⟨(R (R Z3076 u44 44) u52 52),(R Z7700 u99 99),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨Z706,Z4492,Z706,Z706⟩,⟨(R u91 Z1388 91),(R (R Z6133 u71 71) u99 99),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2342,Z6984,Z2342,Z2342⟩,Z3321⟩,⟨⟨Z828,(R Z4806 u8 8),Z828,Z828⟩,⟨Z1531,(R Z6457 u99 99),Z1531,Z1531⟩,⟨(R u128 Z2477 128),(R Z7149 u71 71),(R u128 Z2477 128),(R u128 Z2477 128)⟩,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3620,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z4812 u8 8),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1537,Z6462,Z1537,Z1537⟩,⟨(R u57 Z2490 57),Z7296,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R Z272 u38 38),Z3831,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u116 Z1034 116),(R Z5162 u124 124),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z6713 u71 71),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R (R Z2803 u117 117) u120 120),Z7463,(R (R Z2803 u117 117) u120 120),(R (R Z2803 u117 117) u120 120)⟩⟩,⟨⟨(R u91 Z555 91),Z4148,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1219,Z5976,Z1219,Z1219⟩,⟨(R Z2061 u120 120),Z6840,(R Z2061 u120 120),(R Z2061 u120 120)⟩,⟨(R u57 Z3112 57),Z7720,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z711,Z4520,Z711,Z711⟩,⟨(R u91 Z1393 91),(R Z6139 u71 71),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2353 u38 38),Z6993,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3665,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z918,(R (R Z4879 u8 8) u120 120),Z918,Z918⟩,⟨(R u27 Z1554 27),Z6510,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u116 Z2579 116),Z7337,(R u116 Z2579 116),(R u116 Z2579 116)⟩⟩,⟨⟨(R Z324 u8 8),Z3873,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1109,Z5216,Z1109,Z1109⟩,⟨(R u36 Z1825 36),(R Z6737 u71 71),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u57 Z2923 57),Z7519,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u74 Z602 74),(R Z4244 u124 124),(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R Z1249 u120 120),Z6020,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u74 Z2150 74),(R Z6887 u71 71),(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R Z3179 u64 64),(R Z7784 u99 99),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z742,Z4652,Z742,Z742⟩,⟨(R u91 Z1428 91),Z6254,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2389,(R Z7056 u71 71),Z2389,Z2389⟩,Z3437⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3745,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u27 Z945 27),Z5062,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u91 Z1596 91),Z6548,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u119 (R u116 Z2627 116) 119),Z7371,(R u119 (R u116 Z2627 116) 119),(R u119 (R u116 Z2627 116) 119)⟩⟩,⟨⟨Z405,(R Z3996 u8 8),Z405,Z405⟩,⟨(R u85 Z1131 85),Z5452,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u101 Z1898 101),Z6776,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2944 121),Z7633,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z647,Z4336,Z647,Z647⟩,⟨Z1329,(R Z6067 u99 99),Z1329,Z1329⟩,⟨(R Z2222 u99 99),Z6927,(R Z2222 u99 99),(R Z2222 u99 99)⟩,Z3201⟩,⟨⟨Z784,(R Z4754 u8 8),Z784,Z784⟩,⟨Z1501,Z6318,Z1501,Z1501⟩,⟨Z2432,(R Z7087 u71 71),Z2432,Z2432⟩,Z3495⟩⟩,⟨⟨⟨Z173,Z3784,Z173,Z173⟩,⟨(R Z1012 u52 52),Z5100,(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨(R u128 Z1641 128),(R Z6590 u99 99),(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨Z2760,Z7431,Z2760,Z2760⟩⟩,⟨⟨(R u74 Z506 74),Z4056,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R (R Z1172 u21 21) u55 55),Z5910,(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨(R u37 Z1962 37),Z6801,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u121 Z2980 121),Z7662,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z687,Z4424,Z687,Z687⟩,⟨(R u27 Z1368 27),(R Z6110 u71 71),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u101 Z2310 101),Z6953,(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u128 Z3293 128)⟩,⟨⟨Z817,(R (R Z4781 u8 8) u124 124),Z817,Z817⟩,⟨Z1519,Z6369,Z1519,Z1519⟩,⟨(R u108 Z2466 108),(R (R Z7128 u71 71) u99 99),(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3637,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z883,(R Z4832 u8 8),Z883,Z883⟩,⟨Z1541,Z6472,Z1541,Z1541⟩,⟨(R Z2537 u117 117),Z7301,(R Z2537 u117 117),(R Z2537 u117 117)⟩⟩,⟨⟨Z289,Z3840,Z289,Z289⟩,⟨(R u85 Z1070 85),(R Z5175 u124 124),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1712,Z6719,Z1712,Z1712⟩,⟨(R (R u119 (R Z2854 u117 117) 119) u120 120),Z7480,(R (R u119 (R Z2854 u117 117) 119) u120 120),(R (R u119 (R Z2854 u117 117) 119) u120 120)⟩⟩,⟨⟨Z565,Z4168,Z565,Z565⟩,⟨(R Z1226 u8 8),Z5992,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u57 Z2067 57),(R Z6848 u99 99),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z3132 121),(R Z7736 u99 99),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u74 Z715 74),(R Z4540 u120 120),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u27 Z1398 27),(R Z6148 u71 71),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2367,(R Z7001 u99 99),Z2367,Z2367⟩,Z3376⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3690,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z923,(R (R Z4890 u8 8) u120 120),Z923,Z923⟩,⟨(R u27 Z1565 27),Z6516,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u116 Z2583 116),Z7345,(R u116 Z2583 116),(R u116 Z2583 116)⟩⟩,⟨⟨Z393,Z3879,Z393,Z393⟩,⟨Z1113,Z5236,Z1113,Z1113⟩,⟨(R (R (R u36 Z1844 36) u44 44) u52 52),(R Z6742 u71 71),(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R (R u36 Z1844 36) u44 44) u52 52)⟩,⟨(R u57 Z2929 57),Z7526,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u108 (R u74 Z606 74) 108),Z4264,(R u108 (R u74 Z606 74) 108),(R u108 (R u74 Z606 74) 108)⟩,⟨(R Z1253 u120 120),Z6040,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u108 (R u74 Z2156 74) 108),(R (R Z6892 u71 71) u99 99),(R u108 (R u74 Z2156 74) 108),(R u108 (R u74 Z2156 74) 108)⟩,⟨(R Z3184 u64 64),Z7809,(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨Z757,Z4668,Z757,Z757⟩,⟨(R Z1473 u21 21),Z6261,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2403,(R Z7060 u71 71),Z2403,Z2403⟩,Z3445⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3750,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u91 Z967 91),(R Z5070 u124 124),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1606,Z6560,Z1606,Z1606⟩,⟨(R (R u116 (R Z2696 u100 100) 116) u120 120),Z7385,(R (R u116 (R Z2696 u100 100) 116) u120 120),(R (R u116 (R Z2696 u100 100) 116) u120 120)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z4016 u8 8),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1135,(R (R Z5503 u120 120) u124 124),Z1135,Z1135⟩,⟨(R u101 Z1934 101),Z6783,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R u57 Z2948 57),Z7638,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z668 u69 69),(R Z4356 u120 120),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1344,Z6071,Z1344,Z1344⟩,⟨(R (R u108 (R Z2270 u100 100) 108) u124 124),Z6935,(R (R u108 (R Z2270 u100 100) 108) u124 124),(R (R u108 (R Z2270 u100 100) 108) u124 124)⟩,Z3209⟩,⟨⟨Z796,(R Z4761 u8 8),Z796,Z796⟩,⟨Z1505,Z6332,Z1505,Z1505⟩,⟨Z2437,(R Z7107 u71 71),Z2437,Z2437⟩,Z3515⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3801,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u116 Z1019 116),(R Z5112 u124 124),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u128 Z1645 128),Z6608,(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨Z2768,Z7438,Z2768,Z2768⟩⟩,⟨⟨(R u74 Z510 74),Z4088,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u119 Z1181 119),Z5955,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u101 Z1986 101),(R Z6820 u99 99),(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7688 u99 99),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z699,Z4448,Z699,Z699⟩,⟨(R u91 Z1379 91),(R Z6121 u71 71),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2317 101),Z6972,(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u128 (R (R Z3311 u120 120) u124 124) 128)⟩,⟨⟨Z821,(R Z4788 u8 8),Z821,Z821⟩,⟨Z1524,Z6378,Z1524,Z1524⟩,⟨Z2470,(R Z7134 u71 71),Z2470,Z2470⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3644,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z901,(R Z4842 u8 8),Z901,Z901⟩,⟨Z1545,(R Z6497 u99 99),Z1545,Z1545⟩,⟨Z2561,(R Z7311 u99 99),Z2561,Z2561⟩⟩,⟨⟨(R Z296 u69 69),Z3859,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u117 117),Z5182,(R (R u85 (R Z1091 u69 69) 85) u117 117),(R (R u85 (R Z1091 u69 69) 85) u117 117)⟩,⟨(R Z1760 u100 100),Z6723,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2875,Z7504,Z2875,Z2875⟩⟩,⟨⟨(R Z590 u44 44),Z4188,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1230,(R Z5996 u99 99),Z1230,Z1230⟩,⟨Z2117,Z6857,Z2117,Z2117⟩,⟨(R u121 Z3144 121),Z7745,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z724,Z4596,Z724,Z724⟩,⟨(R u27 Z1402 27),(R Z6160 u71 71),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2377,Z7010,Z2377,Z2377⟩,Z3384⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3696,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z929,(R (R Z4899 u8 8) u120 120),Z929,Z929⟩,⟨(R u27 Z1572 27),(R Z6536 u99 99),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2592,Z7354,Z2592,Z2592⟩⟩,⟨⟨Z397,Z3883,Z397,Z397⟩,⟨(R u85 Z1123 85),(R Z5359 u120 120),(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u37 Z1881 37),Z6765,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u121 Z2933 121),(R Z7534 u99 99),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u108 Z610 108),Z4288,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6048,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u74 Z2161 74),(R Z6898 u71 71),(R u74 Z2161 74),(R u74 Z2161 74)⟩,Z3192⟩,⟨⟨(R Z771 u71 71),Z4692,(R Z771 u71 71),(R Z771 u71 71)⟩,⟨(R u85 Z1481 85),Z6305,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2415,(R (R Z7073 u71 71) u99 99),Z2415,Z2415⟩,Z3469⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3757,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u91 Z979 91),Z5076,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1628 u64 64),(R Z6577 u99 99),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u37 Z2706 37),(R Z7402 u99 99),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4032 u8 8),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1139,Z5602,Z1139,Z1139⟩,⟨(R u101 Z1938 101),Z6788,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u57 Z2952 57),Z7646,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z673,Z4372,Z673,Z673⟩,⟨(R u74 Z1350 74),Z6082,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R (R u108 (R Z2274 u100 100) 108) u124 124),Z6940,(R (R u108 (R Z2274 u100 100) 108) u124 124),(R (R u108 (R Z2274 u100 100) 108) u124 124)⟩,(R Z3237 u55 55)⟩,⟨⟨(R Z803 u8 8),(R Z4768 u8 8),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1510,Z6354,Z1510,Z1510⟩,⟨(R (R Z2458 u44 44) u64 64),(R Z7112 u71 71),(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩,Z3545⟩⟩,⟨⟨⟨(R Z193 u100 100),Z3813,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨Z1026,Z5132,Z1026,Z1026⟩,⟨Z1649,Z6617,Z1649,Z1649⟩,⟨(R Z2778 u38 38),Z7447,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u27 Z522 27),(R Z4112 u124 124),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1201,Z5965,Z1201,Z1201⟩,⟨(R u36 Z2016 36),Z6826,(R u36 Z2016 36),(R u36 Z2016 36)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7694,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u74 Z703 74),Z4464,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u91 Z1384 91),(R Z6128 u71 71),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2329,Z6979,Z2329,Z2329⟩,(R u128 (R (R Z3315 u120 120) u124 124) 128)⟩,⟨⟨Z825,(R Z4801 u8 8),Z825,Z825⟩,⟨Z1528,Z6449,Z1528,Z1528⟩,⟨(R u108 Z2474 108),(R (R Z7142 u71 71) u99 99),(R u108 Z2474 108),(R u108 Z2474 108)⟩,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3656,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z908,(R Z4853 u8 8),Z908,Z908⟩,⟨Z1549,Z6502,Z1549,Z1549⟩,⟨(R u116 Z2571 116),Z7332,(R u116 Z2571 116),(R u116 Z2571 116)⟩⟩,⟨⟨Z320,Z3863,Z320,Z320⟩,⟨Z1095,(R Z5191 u124 124),Z1095,Z1095⟩,⟨(R u36 Z1774 36),(R Z6732 u71 71),(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R (R Z2885 u52 52) u64 64),(R Z7513 u99 99),(R (R Z2885 u52 52) u64 64),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨(R u108 (R u74 Z595 74) 108),Z4228,(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,⟨Z1238,Z6005,Z1238,Z1238⟩,⟨(R (R Z2141 u10 10) u44 44),Z6871,(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,⟨Z3166,(R Z7770 u99 99),Z3166,Z3166⟩⟩,⟨⟨Z732,Z4616,Z732,Z732⟩,⟨(R u91 Z1422 91),Z6237,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2381,Z7024,Z2381,Z2381⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3716,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z933,(R Z5009 u124 124),Z933,Z933⟩,⟨(R u91 Z1586 91),Z6540,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2618 u52 52),(R Z7362 u99 99),(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨(R Z401 u71 71),(R Z3980 u8 8),(R Z401 u71 71),(R Z401 u71 71)⟩,⟨(R u85 Z1127 85),Z5432,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u101 Z1890 101),(R Z6770 u99 99),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u121 Z2939 121),Z7543,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z640,Z4312,Z640,Z640⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6062,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2193 u44 44),Z6922,(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u128 Z3197 128)⟩,⟨⟨(R Z776 u71 71),(R Z4728 u124 124),(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R u85 Z1488 85),(R Z6313 u99 99),(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨Z2427,(R Z7083 u71 71),Z2427,Z2427⟩,Z3475⟩⟩,⟨⟨⟨Z141,Z3762,Z141,Z141⟩,⟨Z995,Z5087,Z995,Z995⟩,⟨(R Z1632 u64 64),(R Z6581 u99 99),(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨Z2754,Z7424,Z2754,Z2754⟩⟩,⟨⟨(R u74 Z499 74),(R (R Z4040 u8 8) u124 124),(R u74 Z499 74),(R u74 Z499 74)⟩,⟨Z1148,Z5661,Z1148,Z1148⟩,⟨Z1957,Z6796,Z1957,Z1957⟩,⟨(R u57 Z2956 57),(R Z7654 u99 99),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z680,Z4396,Z680,Z680⟩,⟨(R u27 Z1363 27),(R Z6105 u71 71),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u37 Z2285 37),Z6948,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u128 (R u119 Z3246 119) 128)⟩,⟨⟨Z811,(R Z4776 u8 8),Z811,Z811⟩,⟨Z1515,Z6364,Z1515,Z1515⟩,⟨(R u108 Z2462 108),(R Z7120 u71 71),(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3551⟩⟩,⟨⟨⟨Z247,Z3823,Z247,Z247⟩,⟨(R u116 Z1030 116),Z5137,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1653,Z6656,Z1653,Z1653⟩,⟨Z2799,(R Z7455 u99 99),Z2799,Z2799⟩⟩,⟨⟨(R u91 Z546 91),Z4128,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1210,Z5969,Z1210,Z1210⟩,⟨Z2052,Z6833,Z2052,Z2052⟩,⟨(R (R (R Z3077 u44 44) u52 52) u64 64),(R Z7702 u99 99),(R (R (R Z3077 u44 44) u52 52) u64 64),(R (R (R Z3077 u44 44) u52 52) u64 64)⟩⟩,⟨⟨Z707,(R Z4500 u120 120),Z707,Z707⟩,⟨(R u91 Z1389 91),(R (R Z6134 u71 71) u99 99),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2345,Z6986,Z2345,Z2345⟩,Z3337⟩,⟨⟨Z829,(R Z4808 u8 8),Z829,Z829⟩,⟨Z1532,(R Z6458 u99 99),Z1532,Z1532⟩,⟨(R u128 (R u108 Z2478 108) 128),(R Z7160 u71 71),(R u128 (R u108 Z2478 108) 128),(R u128 (R u108 Z2478 108) 128)⟩,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3632,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z866 65),(R Z4815 u8 8),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1538,Z6464,Z1538,Z1538⟩,⟨(R u57 Z2493 57),Z7297,(R u57 Z2493 57),(R u57 Z2493 57)⟩⟩,⟨⟨Z285,Z3833,Z285,Z285⟩,⟨(R u116 Z1035 116),Z5164,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6715,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R Z2804 u117 117),Z7465,(R Z2804 u117 117),(R Z2804 u117 117)⟩⟩,⟨⟨(R u91 Z557 91),Z4156,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1222 u8 8),Z5982,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R (R Z2062 u100 100) u120 120),Z6842,(R (R Z2062 u100 100) u120 120),(R (R Z2062 u100 100) u120 120)⟩,⟨(R u57 Z3116 57),Z7724,(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨Z712,Z4528,Z712,Z712⟩,⟨Z1394,(R Z6140 u71 71),Z1394,Z1394⟩,⟨(R Z2354 u38 38),Z6995,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3372⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3666,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z920,(R (R Z4885 u8 8) u120 120),Z920,Z920⟩,⟨(R u27 Z1558 27),Z6512,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u116 Z2580 116),Z7340,(R u116 Z2580 116),(R u116 Z2580 116)⟩⟩,⟨⟨Z390,Z3874,Z390,Z390⟩,⟨Z1110,(R Z5218 u120 120),Z1110,Z1110⟩,⟨(R u36 Z1831 36),(R Z6738 u71 71),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u57 Z2924 57),(R Z7522 u99 99),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u74 Z603 74),Z4248,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R Z1250 u120 120),(R Z6030 u71 71),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R u74 Z2152 74),(R Z6889 u71 71),(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R Z3180 u64 64),(R Z7788 u99 99),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z751,(R Z4660 u120 120),Z751,Z751⟩,⟨(R Z1446 u124 124),Z6256,(R Z1446 u124 124),(R Z1446 u124 124)⟩,⟨Z2392,(R Z7057 u71 71),Z2392,Z2392⟩,Z3439⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3746,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u27 Z947 27),Z5064,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R u91 Z1597 91),Z6550,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u116 Z2677 116),Z7372,(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨Z406,(R Z4000 u8 8),Z406,Z406⟩,⟨Z1132,Z5462,Z1132,Z1132⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u117 117),Z6779,(R (R u101 (R Z1904 u69 69) 101) u117 117),(R (R u101 (R Z1904 u69 69) 101) u117 117)⟩,⟨(R u121 Z2945 121),(R Z7634 u99 99),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z660,Z4340,Z660,Z660⟩,⟨(R Z1330 u10 10),(R Z6068 u99 99),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u108 Z2250 108),Z6929,(R u108 Z2250 108),(R u108 Z2250 108)⟩,Z3202⟩,⟨⟨Z787,(R Z4756 u8 8),Z787,Z787⟩,⟨Z1502,Z6320,Z1502,Z1502⟩,⟨Z2433,(R Z7089 u71 71),Z2433,Z2433⟩,Z3508⟩⟩,⟨⟨⟨Z179,Z3786,Z179,Z179⟩,⟨(R Z1014 u52 52),Z5106,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u128 Z1642 128),(R Z6592 u99 99),(R u128 Z1642 128),(R u128 Z1642 128)⟩,⟨Z2762,Z7434,Z2762,Z2762⟩⟩,⟨⟨(R u74 Z507 74),Z4064,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u85 Z1175 85),(R Z5918 u99 99),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u37 Z1969 37),Z6803,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2981 121),Z7664,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z691,Z4428,Z691,Z691⟩,⟨(R u27 Z1371 27),(R Z6113 u71 71),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u101 Z2311 101),Z6954,(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u128 Z3294 128)⟩,⟨⟨Z818,(R Z4782 u8 8),Z818,Z818⟩,⟨Z1521,Z6370,Z1521,Z1521⟩,⟨(R u128 (R u108 Z2467 108) 128),(R Z7129 u71 71),(R u128 (R u108 Z2467 108) 128),(R u128 (R u108 Z2467 108) 128)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3639,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z894,(R Z4833 u8 8),Z894,Z894⟩,⟨Z1542,Z6474,Z1542,Z1542⟩,⟨Z2541,Z7302,Z2541,Z2541⟩⟩,⟨⟨Z293,Z3841,Z293,Z293⟩,⟨(R u85 Z1073 85),Z5176,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u36 Z1726 36),Z6720,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R (R u119 (R Z2855 u117 117) 119) u120 120),Z7501,(R (R u119 (R Z2855 u117 117) 119) u120 120),(R (R u119 (R Z2855 u117 117) 119) u120 120)⟩⟩,⟨⟨(R (R Z587 u10 10) u44 44),(R Z4176 u120 120),(R (R Z587 u10 10) u44 44),(R (R Z587 u10 10) u44 44)⟩,⟨(R Z1227 u8 8),(R Z5993 u99 99),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u121 Z2093 121),(R Z6850 u99 99),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z3137 121),(R Z7738 u99 99),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u74 Z716 74),(R Z4544 u124 124),(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u27 Z1399 27),(R Z6149 u71 71),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2371,(R Z7003 u99 99),Z2371,Z2371⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3691,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z924,(R (R Z4891 u8 8) u124 124),Z924,Z924⟩,⟨(R u27 Z1566 27),(R Z6533 u99 99),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2585,Z7347,Z2585,Z2585⟩⟩,⟨⟨Z394,Z3880,Z394,Z394⟩,⟨Z1114,(R Z5294 u120 120),Z1114,Z1114⟩,⟨(R u37 Z1878 37),(R Z6743 u71 71),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u121 Z2930 121),Z7528,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u108 (R u74 Z607 74) 108),Z4268,(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,⟨Z1254,Z6042,Z1254,Z1254⟩,⟨(R u108 Z2157 108),(R Z6893 u71 71),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u128 Z3186 128),Z7834,(R u128 Z3186 128),(R u128 Z3186 128)⟩⟩,⟨⟨Z760,(R Z4680 u120 120),Z760,Z760⟩,⟨(R u85 Z1475 85),Z6264,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2404,(R Z7068 u71 71),Z2404,Z2404⟩,Z3446⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3752,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u91 Z971 91),Z5071,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1617,(R Z6569 u99 99),Z1617,Z1617⟩,⟨(R (R u116 (R Z2697 u100 100) 116) u124 124),Z7389,(R (R u116 (R Z2697 u100 100) 116) u124 124),(R (R u116 (R Z2697 u100 100) 116) u124 124)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z4020 u8 8),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1136,(R Z5504 u120 120),Z1136,Z1136⟩,⟨(R u101 Z1935 101),(R Z6784 u99 99),(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R u57 Z2949 57),Z7640,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z669 u69 69),(R Z4360 u124 124),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u74 Z1345 74),Z6072,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u108 (R Z2271 u100 100) 108),Z6936,(R u108 (R Z2271 u100 100) 108),(R u108 (R Z2271 u100 100) 108)⟩,Z3211⟩,⟨⟨(R Z798 u8 8),(R (R Z4764 u8 8) u120 120),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1506,Z6338,Z1506,Z1506⟩,⟨Z2439,(R Z7108 u71 71),Z2439,Z2439⟩,Z3536⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3803,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1021,Z5114,Z1021,Z1021⟩,⟨Z1646,Z6609,Z1646,Z1646⟩,⟨Z2771,Z7441,Z2771,Z2771⟩⟩,⟨⟨(R u74 Z511 74),Z4096,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u119 Z1183 119),Z5956,(R u119 Z1183 119),(R u119 Z1183 119)⟩,⟨(R u119 (R u101 Z1987 101) 119),Z6821,(R u119 (R u101 Z1987 101) 119),(R u119 (R u101 Z1987 101) 119)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7689,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z700,Z4452,Z700,Z700⟩,⟨(R u91 Z1381 91),(R Z6122 u71 71),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2320 101),(R Z6973 u99 99),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u128 (R (R Z3312 u120 120) u124 124) 128)⟩,⟨⟨Z822,(R Z4794 u8 8),Z822,Z822⟩,⟨Z1525,Z6380,Z1525,Z1525⟩,⟨(R u128 Z2471 128),(R (R Z7137 u71 71) u99 99),(R u128 Z2471 128),(R u128 Z2471 128)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3645,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z904,(R Z4844 u8 8),Z904,Z904⟩,⟨Z1546,(R Z6498 u99 99),Z1546,Z1546⟩,⟨(R Z2563 u52 52),Z7312,(R Z2563 u52 52),(R Z2563 u52 52)⟩⟩,⟨⟨(R Z297 u69 69),Z3860,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u117 117),(R (R Z5187 u120 120) u124 124),(R (R u85 (R Z1092 u69 69) 85) u117 117),(R (R u85 (R Z1092 u69 69) 85) u117 117)⟩,⟨(R Z1761 u100 100),Z6725,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R (R Z2880 u52 52) u55 55) u64 64),Z7506,(R (R (R Z2880 u52 52) u55 55) u64 64),(R (R (R Z2880 u52 52) u55 55) u64 64)⟩⟩,⟨⟨(R (R Z591 u10 10) u44 44),Z4196,(R (R Z591 u10 10) u44 44),(R (R Z591 u10 10) u44 44)⟩,⟨Z1232,Z5997,Z1232,Z1232⟩,⟨Z2122,Z6858,Z2122,Z2122⟩,⟨(R u121 Z3150 121),Z7754,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z726,Z4600,Z726,Z726⟩,⟨(R u27 Z1403 27),Z6233,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2378,Z7011,Z2378,Z2378⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3707,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z930,(R (R Z4902 u8 8) u124 124),Z930,Z930⟩,⟨(R u91 Z1580 91),Z6537,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2594,Z7356,Z2594,Z2594⟩⟩,⟨⟨Z398,Z3884,Z398,Z398⟩,⟨(R u85 Z1124 85),(R Z5369 u120 120),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u37 Z1885 37),Z6767,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 Z2934 121),(R Z7536 u99 99),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u108 Z611 108),(R Z4300 u120 120),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6054,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u74 Z2163 74),Z6917,(R u74 Z2163 74),(R u74 Z2163 74)⟩,Z3194⟩,⟨⟨(R Z772 u71 71),(R (R Z4712 u120 120) u124 124),(R Z772 u71 71),(R Z772 u71 71)⟩,⟨(R u85 Z1482 85),Z6308,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2418,(R Z7074 u71 71),Z2418,Z2418⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3758,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u91 Z980 91),Z5079,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1629 u64 64),(R Z6578 u99 99),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u37 Z2708 37),Z7403,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u74 Z488 74),(R (R Z4033 u8 8) u120 120),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1140,Z5606,Z1140,Z1140⟩,⟨(R u101 Z1939 101),Z6790,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u57 Z2953 57),Z7647,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z674,Z4380,Z674,Z674⟩,⟨(R u74 Z1352 74),Z6084,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R (R u108 (R Z2275 u100 100) 108) u124 124),Z6941,(R (R u108 (R Z2275 u100 100) 108) u124 124),(R (R u108 (R Z2275 u100 100) 108) u124 124)⟩,(R u128 (R u119 Z3239 119) 128)⟩,⟨⟨Z805,(R Z4769 u8 8),Z805,Z805⟩,⟨Z1511,Z6357,Z1511,Z1511⟩,⟨(R Z2459 u64 64),(R Z7115 u71 71),(R Z2459 u64 64),(R Z2459 u64 64)⟩,Z3546⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3814,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1027,(R Z5134 u120 120),Z1027,Z1027⟩,⟨(R u128 Z1650 128),Z6618,(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R Z2779 u38 38),Z7448,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u27 Z531 27),Z4116,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1205,Z5966,Z1205,Z1205⟩,⟨(R u36 Z2028 36),Z6829,(R u36 Z2028 36),(R u36 Z2028 36)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7697 u99 99),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u74 Z704 74),Z4472,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u91 Z1385 91),(R Z6130 u71 71),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2335,Z6982,Z2335,Z2335⟩,(R u128 (R (R Z3316 u120 120) u124 124) 128)⟩,⟨⟨Z826,(R Z4802 u8 8),Z826,Z826⟩,⟨Z1529,Z6454,Z1529,Z1529⟩,⟨(R u128 Z2475 128),(R Z7146 u71 71),(R u128 Z2475 128),(R u128 Z2475 128)⟩,Z3603⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3658,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z909,(R (R Z4855 u8 8) u120 120),Z909,Z909⟩,⟨Z1550,Z6503,Z1550,Z1550⟩,⟨Z2574,Z7333,Z2574,Z2574⟩⟩,⟨⟨(R Z321 u8 8),Z3864,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1106,Z5192,Z1106,Z1106⟩,⟨Z1791,(R Z6733 u71 71),Z1791,Z1791⟩,⟨(R u57 Z2915 57),Z7514,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z596,Z4232,Z596,Z596⟩,⟨Z1239,Z6008,Z1239,Z1239⟩,⟨(R u108 Z2144 108),Z6875,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨Z3168,(R Z7771 u99 99),Z3168,Z3168⟩⟩,⟨⟨Z733,Z4620,Z733,Z733⟩,⟨(R u91 Z1423 91),Z6246,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2382,Z7028,Z2382,Z2382⟩,Z3432⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3719,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z934,Z5058,Z934,Z934⟩,⟨(R u91 Z1590 91),Z6545,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R Z2619 u52 52) u55 55),(R Z7364 u99 99),(R (R Z2619 u52 52) u55 55),(R (R Z2619 u52 52) u55 55)⟩⟩,⟨⟨(R Z402 u71 71),(R Z3984 u8 8),(R Z402 u71 71),(R Z402 u71 71)⟩,⟨(R u85 Z1128 85),(R Z5439 u120 120),(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u101 Z1891 101),Z6771,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u121 Z2941 121),Z7552,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z642,Z4320,Z642,Z642⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6064,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2194 u44 44),(R Z6923 u99 99),(R Z2194 u44 44),(R Z2194 u44 44)⟩,(R u128 Z3198 128)⟩,⟨⟨Z777,(R Z4745 u8 8),Z777,Z777⟩,⟨(R u85 Z1493 85),(R Z6314 u99 99),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2429,(R Z7084 u71 71),Z2429,Z2429⟩,Z3488⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3763,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1000,Z5091,Z1000,Z1000⟩,⟨Z1634,(R Z6582 u99 99),Z1634,Z1634⟩,⟨Z2755,(R Z7425 u99 99),Z2755,Z2755⟩⟩,⟨⟨(R u74 Z501 74),(R Z4044 u8 8),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1154,(R (R Z5847 u120 120) u124 124),Z1154,Z1154⟩,⟨Z1958,(R Z6797 u99 99),Z1958,Z1958⟩,⟨(R u121 Z2977 121),(R Z7655 u99 99),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z681,Z4400,Z681,Z681⟩,⟨(R u27 Z1364 27),(R Z6106 u71 71),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u37 Z2291 37),Z6949,(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u128 Z3247 128)⟩,⟨⟨Z812,(R Z4777 u8 8),Z812,Z812⟩,⟨Z1516,(R Z6365 u99 99),Z1516,Z1516⟩,⟨Z2463,(R Z7122 u71 71),Z2463,Z2463⟩,Z3563⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z3828,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u116 Z1031 116),Z5142,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6663,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R (R Z2800 u117 117) u120 120),(R Z7456 u99 99),(R (R Z2800 u117 117) u120 120),(R (R Z2800 u117 117) u120 120)⟩⟩,⟨⟨(R u91 Z548 91),Z4132,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1212,Z5970,Z1212,Z1212⟩,⟨(R (R Z2058 u100 100) u120 120),Z6834,(R (R Z2058 u100 100) u120 120),(R (R Z2058 u100 100) u120 120)⟩,⟨Z3105,Z7706,Z3105,Z3105⟩⟩,⟨⟨(R u74 Z708 74),(R Z4504 u124 124),(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R u91 Z1390 91),(R (R Z6136 u71 71) u99 99),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2348,Z6987,Z2348,Z2348⟩,Z3339⟩,⟨⟨Z830,(R (R Z4809 u8 8) u120 120),Z830,Z830⟩,⟨Z1533,(R Z6459 u99 99),Z1533,Z1533⟩,⟨(R u108 Z2479 108),(R Z7164 u71 71),(R u108 Z2479 108),(R u108 Z2479 108)⟩,Z3615⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39475 ok39475)
