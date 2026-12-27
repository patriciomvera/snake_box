import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1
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
private def s37371 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9445872510601273245884) (lf 8117261023746805940236) (lf 57349)) (node (lf 35736342749209) (lf 878288799225069596) (lf 1062970465587003434) (lf 35736342749209)) (node (lf 12953575583) (lf 8486457120597125791768) (lf 12953575583) (lf 12953575583)) (node (lf 53332555800609) (lf 9298023803242437673012) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 110511187370119) (lf 3293453) (lf 84671925010446) (lf 110511187370119)) (node (lf 1384489) (lf 963877533915988008) (lf 1384489) (lf 1384489)) (node (lf 745551) (lf 9298023790048298139676) (lf 745551) (lf 745551)) (node (lf 57731273269289) (lf 9298185950421209350228) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 99516071190675) (lf 3473723) (lf 846758097832902676) (lf 99516071190675)) (node (lf 93091568025198314593337364) (lf 954870335869190202) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1744981) (lf 8412490009113151242280) (lf 1744981) (lf 1744981)) (node (lf 17114718439) (lf 140754065293344) (lf 17114718439) (lf 17114718439))) (node (node (lf 1286173) (lf 3244397) (lf 1062939679260966944) (lf 1286173)) (node (lf 1126004373065261234) (lf 1135030260728823904) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 14698569883) (lf 9150449846254446313516) (lf 14698569883) (lf 14698569883)) (node (lf 974951) (lf 74772696530952) (lf 974951) (lf 974951)))) (node (node (node (lf 1204363) (lf 70927023841401) (lf 90169349013516) (lf 1204363)) (node (lf 2885984291) (lf 963877533110681628) (lf 14764703832) (lf 2885984291)) (node (lf 141300197744829) (lf 9297870667660967264284) (lf 141300197744829) (lf 141300197744829)) (node (lf 7181492323) (lf 7896107289032050409536) (lf 7181492323) (lf 7181492323))) (node (node (lf 1171595) (lf 3408153) (lf 1152999578522615822) (lf 1171595)) (node (lf 32438747504683) (lf 954870334929666092) (lf 32438747504683) (lf 32438747504683)) (node (lf 1925339) (lf 8412724189696705167388) (lf 1925339) (lf 1925339)) (node (lf 15638241449) (lf 135799081689100) (lf 15638241449) (lf 15638241449))) (node (node (lf 7822230220957683957892) (lf 3342661) (lf 129752305074196) (lf 7822230220957683957892)) (node (lf 466967) (lf 963875882702389312) (lf 466967) (lf 466967)) (node (lf 103367511405016791359471638) (lf 9150449844055423057960) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1941737) (lf 16577708126) (lf 1941737) (lf 1941737))) (node (node (lf 51131384602653) (lf 3424633) (lf 17180917792) (lf 51131384602653)) (node (lf 35738221977629) (lf 1144050654123114616) (lf 35738221977629) (lf 35738221977629)) (node (lf 123709890977949) (lf 9371900847131911159852) (lf 123709890977949) (lf 123709890977949)) (node (lf 1121531563521933496) (lf 120955406614536) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 172037) (lf 141304358969537) (lf 129751768203276) (lf 172037)) (node (lf 125905424130211) (lf 783713205909569566) (lf 130857453863016) (lf 125905424130211)) (node (lf 1630279) (lf 7084324429206577840156) (lf 1630279) (lf 1630279)) (node (lf 7315693605) (lf 9371954901322555981888) (lf 7315693605) (lf 7315693605))) (node (node (lf 927828394254614662) (lf 3227941) (lf 122055320911886) (lf 927828394254614662)) (node (lf 59927477723149) (lf 900815592314437678) (lf 59927477723149) (lf 59927477723149)) (node (lf 15906480269) (lf 9297915704756752678942) (lf 15906480269) (lf 15906480269)) (node (lf 16846282987) (lf 846775145632071692) (lf 16846282987) (lf 16846282987))) (node (node (lf 18143619751945) (lf 3424599) (lf 846761396367786010) (lf 18143619751945)) (node (lf 1368215) (lf 1026930675532202056) (lf 1368215) (lf 1368215)) (node (lf 66526963769431) (lf 9371954888128416448552) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056419) (lf 135805256138840) (lf 2056419) (lf 2056419))) (node (node (lf 121508719730837) (lf 3441023) (lf 1044956066809085984) (lf 121508719730837)) (node (lf 139100906021045) (lf 8412471985918548705304) (lf 139100906021045) (lf 139100906021045)) (node (lf 69825498701911) (lf 7379508373079091216430) (lf 69825498701911) (lf 69825498701911)) (node (lf 2072701) (lf 1062924286098604040) (lf 2072701) (lf 2072701)))) (node (node (node (lf 11208302727) (lf 3227907) (lf 8707908114877520871436) (lf 11208302727)) (node (lf 8412526040113757855876) (lf 1026907585788018718) (lf 9445732885811436437596) (lf 8412526040113757855876)) (node (lf 4899528713) (lf 9371729701549977747484) (lf 4899528713) (lf 4899528713)) (node (lf 108203214782563847118798886) (lf 8486529204579442917448) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 10403094675) (lf 3457327) (lf 8781641049076476379150) (lf 10403094675)) (node (lf 104465350049934) (lf 1144021519413788718) (lf 104465350049934) (lf 104465350049934)) (node (lf 14966972559) (lf 8486403080700132130846) (lf 14966972559) (lf 14966972559)) (node (lf 15906676941) (lf 12013699092) (lf 15906676941) (lf 15906676941))) (node (node (lf 101165338624136) (lf 3293535) (lf 130852219371546) (lf 101165338624136)) (node (lf 12416622761) (lf 1144030862913814612) (lf 12416622761) (lf 12416622761)) (node (lf 103971162662587912732344344) (lf 9297969755648862617644) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 7852564533) (lf 6051198663690790535176) (lf 7852564533) (lf 7852564533))) (node (node (lf 122606218076311) (lf 900827138058944536) (lf 8781541981979301953572) (lf 122606218076311)) (node (lf 9298023808194401697948) (lf 9297996766251510611992) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 140202699612319) (lf 8265096203806836424750) (lf 140202699612319) (lf 140202699612319)) (node (lf 139105067049149) (lf 6051198665889813790732) (lf 139105067049149) (lf 139105067049149))))) (node (node (node (node (lf 286727) (lf 115457138711704186634747966) (lf 8781343810401557757964) (lf 286727)) (node (lf 53330676293663) (lf 878296495806578716) (lf 122058407919676) (lf 53330676293663)) (node (lf 17114325179) (lf 8265105198911463276568) (lf 17114325179) (lf 17114325179)) (node (lf 12986944728738600517664) (lf 7822284280641524072506) (lf 12986944728738600517664) (lf 12986944728738600517664))) (node (node (lf 110512261243017) (lf 3326223) (lf 8707556835206096961550) (lf 110512261243017)) (node (lf 10920940888539839889416) (lf 1035935127954047016) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 12175328519692063703050) (lf 8486403079600620503068) (lf 12175328519692063703050) (lf 12175328519692063703050)) (node (lf 66527500509225) (lf 8412724221582542372950) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 86321931657349) (lf 3350935) (lf 999880487445200916) (lf 86321931657349)) (node (lf 101716973625493) (lf 1026922978950807610) (lf 101716973625493) (lf 101716973625493)) (node (lf 6241820693) (lf 8412499016312405999656) (lf 6241820693) (lf 6241820693)) (node (lf 140203773485287) (lf 1466410) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 51129505521691) (lf 3211631) (lf 103358119886880) (lf 51129505521691)) (node (lf 1548349) (lf 1035953271707844708) (lf 1548349) (lf 1548349)) (node (lf 68725718605909) (lf 7896107278036934131756) (lf 68725718605909) (lf 68725718605909)) (node (lf 2023655) (lf 1152996279987732488) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1597587) (lf 70927023808577) (lf 9395585036) (lf 1597587)) (node (lf 1017911383462019235) (lf 1026927927893983260) (lf 15972810840) (lf 1017911383462019235)) (node (lf 140750441922748) (lf 6862945485923151052828) (lf 140750441922748) (lf 140750441922748)) (node (lf 15772475619) (lf 9298059838636526469184) (lf 15772475619) (lf 15772475619))) (node (node (lf 81000834017453136196747268) (lf 3522841) (lf 8191093037137563779086) (lf 81000834017453136196747268)) (node (lf 90068884532266470469812234) (lf 1026915282369413164) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1679437) (lf 8486529180390187106332) (lf 1679437) (lf 1679437)) (node (lf 16712016041) (lf 74774776905736) (lf 16712016041) (lf 16712016041))) (node (node (lf 5838675991) (lf 3260743) (lf 8117414150532183326740) (lf 5838675991)) (node (lf 93696104730989123072213014) (lf 1026926277485690944) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 118211661586583) (lf 8486403086197690269736) (lf 118211661586583) (lf 118211661586583)) (node (lf 958563) (lf 16577822828) (lf 958563) (lf 958563))) (node (node (lf 51131384569869) (lf 3539321) (lf 108857557303328) (lf 51131384569869)) (node (lf 68723839311901) (lf 6346382606463792283672) (lf 68723839311901) (lf 68723839311901)) (node (lf 139103322218709) (lf 9371909854331165917228) (lf 139103322218709) (lf 139103322218709)) (node (lf 8389615675) (lf 130851011411976) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 11074084997) (lf 17249050873) (lf 891789697939456012) (lf 11074084997)) (node (lf 95119098552453) (lf 837756401438113822) (lf 140753461313646) (lf 95119098552453)) (node (lf 12027736546106405347334) (lf 8412490002516081475612) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 130307766132901) (lf 9372081002112122585152) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1006739465) (lf 3408169) (lf 140747018862606) (lf 1006739465)) (node (lf 130304812884109) (lf 963877534318641198) (lf 130304812884109) (lf 130304812884109)) (node (lf 5302181903) (lf 7895981169550786134046) (lf 5302181903) (lf 5302181903)) (node (lf 13429788191944845590604) (lf 1112510063635562508) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 84626873552489231146975240) (lf 3211609) (lf 1062934181702795290) (lf 84626873552489231146975240)) (node (lf 1515577) (lf 1135017070347386952) (lf 1515577) (lf 1515577)) (node (lf 66526426882073) (lf 9371972902526925963304) (lf 66526426882073) (lf 66526426882073)) (node (lf 1859763) (lf 1153057309057876060) (lf 1859763) (lf 1859763))) (node (node (lf 990895282651873428) (lf 711652313336627224) (lf 11006197796) (lf 990895282651873428)) (node (lf 106115557138605) (lf 7895981166252251250712) (lf 106115557138605) (lf 106115557138605)) (node (lf 69825364418591) (lf 7379562416274619760686) (lf 69825364418591) (lf 69825364418591)) (node (lf 70926889492541) (lf 8707854069482969071624) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 13355835527) (lf 3318163) (lf 666610812324053006) (lf 13355835527)) (node (lf 6912548903) (lf 1116999920575774750) (lf 9445795942803289505896) (lf 6912548903)) (node (lf 7047159881) (lf 9297969746852769595420) (lf 7047159881) (lf 7047159881)) (node (lf 131407143297191) (lf 9371981927318366765128) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7748434236364146507923) (lf 3473717) (lf 9445777878926756741134) (lf 7748434236364146507923)) (node (lf 1071961176664227982) (lf 954870335466537012) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 15101173961) (lf 8412670147600688250910) (lf 15101173961) (lf 15101173961)) (node (lf 139104127590573) (lf 16577151002) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 85232590831888008332066826) (lf 3490145) (lf 990876586591584282) (lf 85232590831888008332066826)) (node (lf 12953526425) (lf 1026938372113596502) (lf 12953526425) (lf 12953526425)) (node (lf 6376104027) (lf 7822257251347178405932) (lf 6376104027) (lf 6376104027)) (node (lf 16712114389) (lf 8191020976244990836744) (lf 16712114389) (lf 16712114389))) (node (node (lf 122606218043535) (lf 1008889888743620632) (lf 9445795905419894161444) (lf 122606218043535)) (node (lf 4362592315) (lf 9298023787849274884120) (lf 4362592315) (lf 4362592315)) (node (lf 9371954918371161194654) (lf 9298167915131978907694) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 141304224653533) (lf 666609716570521612) (lf 141304224653533) (lf 141304224653533))))) (node (node (node (node (lf 1138821) (lf 141304358756543) (lf 846753699786391564) (lf 1138821)) (node (lf 6509830173) (lf 837755301926486044) (lf 140750105870396) (lf 6509830173)) (node (lf 1581121) (lf 9371954879332323426328) (lf 1581121) (lf 1581121)) (node (lf 12987084341976316444704) (lf 7896107285733515526202) (lf 12987084341976316444704) (lf 12987084341976316444704))) (node (node (lf 7379454317793297612932) (lf 3522833) (lf 78068144406542) (lf 7379454317793297612932)) (node (lf 92919941079177) (lf 878297596391964716) (lf 92919941079177) (lf 92919941079177)) (node (lf 1925325) (lf 7896161312436369653788) (lf 1925325) (lf 1925325)) (node (lf 13282196222757233557544) (lf 9150621006130030886998) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 117108257235077) (lf 3473729) (lf 90169885884436) (lf 117108257235077)) (node (lf 134702322458773) (lf 1135009370007896122) (lf 134702322458773) (lf 134702322458773)) (node (lf 120960574963860) (lf 8486340035802906968104) (lf 120960574963860) (lf 120960574963860)) (node (lf 140203773255855) (lf 16577429564) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 33537051025421) (lf 3342703) (lf 12616957984) (lf 33537051025421)) (node (lf 68723839311931) (lf 1135032463510175844) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725987057693) (lf 9150485875051465343020) (lf 68725987057693) (lf 68725987057693)) (node (lf 113643749955258445950943320) (lf 9127149576) (lf 113643749955258445950943320) (lf 113643749955258445950943320)))) (node (node (node (lf 872488965) (lf 70926889394241) (lf 1062926485121482764) (lf 872488965)) (node (lf 55528357437477) (lf 1116999920441557020) (lf 129757136912476) (lf 55528357437477)) (node (lf 1728707) (lf 8412471988117571960860) (lf 1728707) (lf 1728707)) (node (lf 1876069) (lf 9298113881832055013440) (lf 1876069) (lf 1876069))) (node (node (lf 918828891447050372) (lf 3277083) (lf 9529802766) (lf 918828891447050372)) (node (lf 24741897609229) (lf 1116999921515298860) (lf 24741897609229) (lf 24741897609229)) (node (lf 7315628109) (lf 9298194926834138529820) (lf 7315628109) (lf 7315628109)) (node (lf 1925227) (lf 135799081533452) (lf 1925227) (lf 1925227))) (node (node (lf 10268893319) (lf 3195211) (lf 990873288056700948) (lf 10268893319)) (node (lf 1515671) (lf 1116999922857476160) (lf 1515671) (lf 1515671)) (node (lf 1108003719927611542) (lf 8265096200508301541416) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2056437) (lf 17180917879) (lf 2056437) (lf 2056437))) (node (node (lf 86322065875085) (lf 3391869) (lf 1153030364848504864) (lf 86322065875085)) (node (lf 68723570745373) (lf 7895909108658213191704) (lf 68723570745373) (lf 68723570745373)) (node (lf 139103053717661) (lf 9371954890327439704108) (lf 139103053717661) (lf 139103053717661)) (node (lf 16980599003) (lf 8117459179931387346952) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 1105927) (lf 17249050817) (lf 990868890010189836) (lf 1105927)) (node (lf 99517413499013) (lf 900806796221415454) (lf 990900775847395398) (lf 99517413499013)) (node (lf 127008023044231) (lf 9371720694350722990108) (lf 127008023044231) (lf 127008023044231)) (node (lf 1062977070778040484) (lf 8486457146985404858440) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 1224996691770441736) (lf 3162411) (lf 8707754993589701623822) (lf 1224996691770441736)) (node (lf 129754989961356) (lf 1026927929101942830) (lf 129754989961356) (lf 129754989961356)) (node (lf 1695943) (lf 9371720695450234617886) (lf 1695943) (lf 1695943)) (node (lf 110016824868412175078228012) (lf 1112518859728715788) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 84628054252200188107210760) (lf 3244381) (lf 1071941381091835930) (lf 84628054252200188107210760)) (node (lf 8120639541) (lf 1008922877850550356) (lf 8120639541) (lf 8120639541)) (node (lf 66526426865737) (lf 7379481350381815316524) (lf 66526426865737) (lf 66526426865737)) (node (lf 8389599349) (lf 7305541231908302716936) (lf 8389599349) (lf 8389599349))) (node (node (lf 18144022454287) (lf 878296495538143256) (lf 108862657576996) (lf 18144022454287)) (node (lf 139101174472877) (lf 9371720692151699734552) (lf 139101174472877) (lf 139101174472877)) (node (lf 105785658228184424395685918) (lf 9298023799943902789678) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 114852675792889672658288700) (lf 8781713103371979554824) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1122313) (lf 3383707) (lf 666610816082149390) (lf 1122313)) (node (lf 11342766215) (lf 1144021518340046878) (lf 11342766215) (lf 11342766215)) (node (lf 15638012103) (lf 8264979100320919928860) (lf 15638012103) (lf 15638012103)) (node (lf 9076870068535266164902) (lf 8265105231896812109908) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 46732801155093) (lf 3408183) (lf 693635708623208468) (lf 46732801155093)) (node (lf 1482931) (lf 1026927929504596020) (lf 1482931) (lf 1482931)) (node (lf 123159128408264) (lf 9150620975343705309214) (lf 123159128408264) (lf 123159128408264)) (node (lf 69826438324271) (lf 974880) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 102815008792731) (lf 3457381) (lf 8560280126788628873242) (lf 102815008792731)) (node (lf 16711622809) (lf 1135024766928781398) (lf 16711622809) (lf 16711622809)) (node (lf 6376087579) (lf 9150422824656682041388) (lf 6376087579) (lf 6376087579)) (node (lf 16980549813) (lf 9445399573259522048008) (lf 16980549813) (lf 16980549813))) (node (node (lf 999903581552459926) (lf 1035935126880305176) (lf 14764703786) (lf 999903581552459926)) (node (lf 4228341807) (lf 8265042148516679974936) (lf 4228341807) (lf 4228341807)) (node (lf 1843297) (lf 9371972905825460846638) (lf 1843297) (lf 1843297)) (node (lf 139104664527037) (lf 8707529812508821061644) (lf 139104664527037) (lf 139104664527037))))) (node (node (node (node (lf 1138823) (lf 9445881521099733975230) (lf 1044912086343483404) (lf 1138823)) (node (lf 53330676293657) (lf 900805696709787676) (lf 127556637229126) (lf 53330676293657)) (node (lf 96718788228421268288241696) (lf 7895918118056491204636) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 17248821469) (lf 9298113878533520130106) (lf 17248821469) (lf 17248821469))) (node (node (lf 122891) (lf 3277077) (lf 78071231414286) (lf 122891)) (node (lf 1044936279962468516) (lf 864785695783780396) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1925327) (lf 9298113862040845713436) (lf 1925327) (lf 1925327)) (node (lf 15638257865) (lf 9372063005305799114848) (lf 15638257865) (lf 15638257865))) (node (node (lf 6641530511650192507012) (lf 3195205) (lf 9932832788) (lf 6641530511650192507012)) (node (lf 9002839869819446395028) (lf 900825487919087680) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1761367) (lf 7822284270745919422504) (lf 1761367) (lf 1761367)) (node (lf 1958125) (lf 2023512) (lf 1958125) (lf 1958125))) (node (node (lf 33537319477269) (lf 3539315) (lf 14898937888) (lf 33537319477269)) (node (lf 33539064438813) (lf 1135033563021803622) (lf 33539064438813) (lf 33539064438813)) (node (lf 105181121531399715726983196) (lf 8265096202707324796972) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 113643749955258445145505848) (lf 1071931485487185928) (lf 113643749955258445145505848) (lf 113643749955258445145505848)))) (node (node (node (lf 1409392645) (lf 17249067261) (lf 9395961868) (lf 1409392645)) (node (lf 88255274414894044026257412) (lf 1144021518205829148) (lf 129757271130206) (lf 88255274414894044026257412)) (node (lf 1459212463857270788) (lf 9371702679952213475356) (lf 1459212463857270788) (lf 1459212463857270788)) (node (lf 7315726437) (lf 9150548936441364922432) (lf 7315726437) (lf 7315726437))) (node (node (lf 3154370575) (lf 3473695) (lf 103363622961166) (lf 3154370575)) (node (lf 59926403964941) (lf 1144021519279570988) (lf 59926403964941) (lf 59926403964941)) (node (lf 1941709) (lf 6346436652957855711262) (lf 1941709) (lf 1941709)) (node (lf 16040960235) (lf 9395658764) (lf 16040960235) (lf 16040960235))) (node (node (lf 10671546503) (lf 3342667) (lf 8560280123490093989908) (lf 10671546503)) (node (lf 1466519) (lf 1144021520621748288) (lf 1466519) (lf 1466519)) (node (lf 48934106603593) (lf 9150548923247225389096) (lf 48934106603593) (lf 48934106603593)) (node (lf 2056439) (lf 1112518863621029958) (lf 2056439) (lf 2056439))) (node (node (lf 121506572230797) (lf 3539325) (lf 129749620555808) (lf 121506572230797)) (node (lf 106115557187741) (lf 6346436649659320827928) (lf 106115557187741) (lf 106115557187741)) (node (lf 9298167940976811278492) (lf 9371972904725949218860) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 17114816699) (lf 9445624753240890982408) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 4764917767) (lf 141303956119745) (lf 8707854071681992327180) (lf 4764917767)) (node (lf 8412526040113757855906) (lf 963857191004717086) (lf 1153030364848652358) (lf 8412526040113757855906)) (node (lf 8486466157489704943750) (lf 7822203199355556839452) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1892455) (lf 8486466154184659615816) (lf 1892455) (lf 1892455))) (node (node (lf 1204243) (lf 3309867) (lf 1044913185855569934) (lf 1204243)) (node (lf 11142112669538808283150) (lf 1116999921649516590) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 14966972615) (lf 9298023791147809767454) (lf 14966972615) (lf 14966972615)) (node (lf 15906726061) (lf 12013649934) (lf 15906726061) (lf 15906726061))) (node (node (lf 828746454143238280) (lf 3162463) (lf 120956614574106) (lf 828746454143238280)) (node (lf 3825541145) (lf 1117009265149542484) (lf 3825541145) (lf 3825541145)) (node (lf 53332287234073) (lf 9297942734051098345516) (lf 53332287234073) (lf 53332287234073)) (node (lf 8389566565) (lf 8707502788712033533960) (lf 8389566565) (lf 8389566565))) (node (node (lf 52228882915343) (lf 837753102903230488) (lf 127554355527716) (lf 52228882915343)) (node (lf 139100905971869) (lf 9150395792063801491480) (lf 139100905971869) (lf 139100905971869)) (node (lf 140202833862871) (lf 8486403089496225153070) (lf 140202833862871) (lf 140202833862871)) (node (lf 141304224768221) (lf 78074720927756) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 4899282953) (lf 3178765) (lf 8707529813608332689422) (lf 4899282953)) (node (lf 11745419399) (lf 878304193193394216) (lf 11745419399) (lf 11745419399)) (node (lf 127556839325832) (lf 9297996768450533867548) (lf 127556839325832) (lf 127556839325832)) (node (lf 57731273498697) (lf 9150593983432754987092) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 83418980840616371656237074) (lf 3522871) (lf 8117261028144852451348) (lf 83418980840616371656237074)) (node (lf 1482805) (lf 1144021519816441908) (lf 1482805) (lf 1482805)) (node (lf 14698586323) (lf 6862963506918730334248) (lf 14698586323) (lf 14698586323)) (node (lf 13503584176538449985582) (lf 16576610336) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 8043492070650799079562) (lf 3539303) (lf 846766893925957664) (lf 8043492070650799079562)) (node (lf 94905178124558541550665754) (lf 1026943873429831776) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14832853147) (lf 7822284272944942678060) (lf 14832853147) (lf 14832853147)) (node (lf 9298276040562678857908) (lf 738665108095631368) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 18144022470681) (lf 1135014318682636312) (lf 15972810794) (lf 18144022470681)) (node (lf 8523341871) (lf 9371846792941266337816) (lf 8523341871) (lf 8523341871)) (node (lf 70925010329689) (lf 7084387492795500675124) (lf 70925010329689) (lf 70925010329689)) (node (lf 9445872513900345131196) (lf 84671790792716) (lf 9445872513900345131196) (lf 9445872513900345131196)))))) (node (node (node (node (node (lf 155653) (lf 2089087) (lf 8191048000041778364428) (lf 155653)) (node (lf 53328528793625) (lf 756690508633669660) (lf 108864268189756) (lf 53328528793625)) (node (lf 17114341567) (lf 9150539907251877609496) (lf 17114341567) (lf 17114341567)) (node (lf 70925010313249) (lf 9150539922645040398388) (lf 70925010313249) (lf 70925010313249))) (node (node (lf 110512261111943) (lf 3326221) (lf 693632413846421518) (lf 110512261111943)) (node (lf 57727112224777) (lf 1008913530189774888) (lf 57727112224777) (lf 57727112224777)) (node (lf 876623) (lf 7822320292945868685340) (lf 876623) (lf 876623)) (node (lf 66527500738633) (lf 9371972926716181774420) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 117108257235091) (lf 3506491) (lf 891794094777696276) (lf 117108257235091)) (node (lf 93091568007182266614972436) (lf 963877535123947578) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 6241853525) (lf 9371720700947792756776) (lf 6241853525) (lf 6241853525)) (node (lf 16040911023) (lf 12013830180) (lf 16040911023) (lf 16040911023))) (node (node (lf 18143888236565) (lf 3309933) (lf 1071946878649925664) (lf 18143888236565)) (node (lf 9224227824150620029082) (lf 1135030264486920288) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16846119067) (lf 9298023798844391161900) (lf 16846119067) (lf 16846119067)) (node (lf 974935) (lf 990866690986475528) (lf 974935) (lf 974935)))) (node (node (node (lf 1335435) (lf 70927023841377) (lf 8117306059743079727116) (lf 1335435)) (node (lf 11208532131) (lf 1008892087766876188) (lf 14898937944) (lf 11208532131)) (node (lf 106115624304824) (lf 9371657643955939688476) (lf 106115624304824) (lf 106115624304824)) (node (lf 15504023779) (lf 8265042170506912530496) (lf 15504023779) (lf 15504023779))) (node (node (lf 1269899) (lf 3424537) (lf 90169483231246) (lf 1269899)) (node (lf 90067113590792198824411146) (lf 963877534184423468) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1794187) (lf 9150593952646429409308) (lf 1794187) (lf 1794187)) (node (lf 136904835899593) (lf 135805524607027) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 7822230220957885309060) (lf 3162439) (lf 130851816718356) (lf 7822230220957885309060)) (node (lf 516135) (lf 963877535526600768) (lf 516135) (lf 516135)) (node (lf 103367511432038939215052822) (lf 9298023796645367906344) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2105581) (lf 15570722920) (lf 2105581) (lf 2105581))) (node (node (lf 33537050976269) (lf 3449251) (lf 990895278289027104) (lf 33537050976269)) (node (lf 68723839311925) (lf 1144050657881211000) (lf 68723839311925) (lf 68723839311925)) (node (lf 139103053766869) (lf 8265105209906579554348) (lf 139103053766869) (lf 139103053766869)) (node (lf 1153058410315186360) (lf 122054918258696) (lf 1153058410315186360) (lf 1153058410315186360)))) (node (node (node (lf 303109) (lf 17249067233) (lf 130851279847436) (lf 303109)) (node (lf 99517413499043) (lf 878297595452440606) (lf 140753058660456) (lf 99517413499043)) (node (lf 56630687899719) (lf 7379472334386467536924) (lf 56630687899719) (lf 56630687899719)) (node (lf 107598678076773038304280612) (lf 9298185939426093072448) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 927837190347636870) (lf 3309861) (lf 127552879132686) (lf 927837190347636870)) (node (lf 103915460010125) (lf 900827139535339566) (lf 103915460010125) (lf 103915460010125)) (node (lf 1695823) (lf 9371702681051725103134) (lf 1695823) (lf 1695823)) (node (lf 1126030764565946594) (lf 1112492471449255948) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 48930482233365) (lf 3473751) (lf 84668301180954) (lf 48930482233365)) (node (lf 2023591) (lf 1026930679290298440) (lf 2023591) (lf 2023591)) (node (lf 53332287348761) (lf 8486529186987256873000) (lf 53332287348761) (lf 53332287348761)) (node (lf 2056403) (lf 135805524607064) (lf 2056403) (lf 2056403))) (node (node (lf 121508719730829) (lf 3211649) (lf 1062970465587003424) (lf 121508719730829)) (node (lf 103916399599773) (lf 7084324427007554584600) (lf 103916399599773) (lf 103916399599773)) (node (lf 53332690001951) (lf 8412526041208705155118) (lf 53332690001951) (lf 53332690001951)) (node (lf 68727732019293) (lf 1071931485487562760) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 13355786375) (lf 3252619) (lf 9445777877827245113356) (lf 13355786375)) (node (lf 1368103) (lf 1026927928028200990) (lf 8707908158857985982556) (lf 1368103)) (node (lf 57730333745223) (lf 6862999529118679597084) (lf 57730333745223) (lf 57730333745223)) (node (lf 108203214755541699262988326) (lf 9150611991234194735176) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 14161191059) (lf 3375413) (lf 8707863079980758712334) (lf 14161191059)) (node (lf 130854635823270) (lf 878304193998700596) (lf 130854635823270) (lf 130854635823270)) (node (lf 16040714383) (lf 9150485867354883948574) (lf 16040714383) (lf 16040714383)) (node (lf 15906676909) (lf 135799618863124) (lf 15906676909) (lf 15906676909))) (node (node (lf 1269787) (lf 3318163) (lf 140747824168986) (lf 1269787)) (node (lf 12416622745) (lf 1144030866671910996) (lf 12416622745) (lf 12416622745)) (node (lf 103972048137830297584173080) (lf 9371756731943835041836) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 7852433461) (lf 81372987424776) (lf 7852433461) (lf 7852433461))) (node (node (lf 105014032031887) (lf 954870333587488792) (lf 1062939679261392932) (lf 105014032031887)) (node (lf 9298023808194401632412) (lf 7822284261949826400280) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 140202699579551) (lf 9298113871936450363438) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304224719085) (lf 81373255860236) (lf 141304224719085) (lf 141304224719085))))) (node (node (node (node (lf 286739) (lf 115457138711704186634616894) (lf 738667307118886924) (lf 286739)) (node (lf 2214830105) (lf 783712106397941788) (lf 127555966140476) (lf 2214830105)) (node (lf 12819226783) (lf 9150548914451132366872) (lf 12819226783) (lf 12819226783)) (node (lf 106390194929471084095537184) (lf 9150449853951027707962) (lf 106390194929471084095537184) (lf 106390194929471084095537184))) (node (node (lf 756688309476966532) (lf 3375377) (lf 8781343811501069385742) (lf 756688309476966532)) (node (lf 89464347826474012186542088) (lf 1116999921246863400) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1695949) (lf 9150485866255372320796) (lf 1695949) (lf 1695949)) (node (lf 13282196222757368004680) (lf 9150593984532266614870) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 99516339658901) (lf 3375425) (lf 1044916484389994516) (lf 99516339658901)) (node (lf 103915996881045) (lf 1026927929907249210) (lf 103915996881045) (lf 103915996881045)) (node (lf 121510330785941) (lf 9150368779262130241576) (lf 121510330785941) (lf 121510330785941)) (node (lf 131407411994799) (lf 974890) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 15944730714125) (lf 3244399) (lf 127550328487968) (lf 15944730714125)) (node (lf 35738222026805) (lf 1117018061242564708) (lf 35738222026805) (lf 35738222026805)) (node (lf 68725718605853) (lf 8265042159511796252716) (lf 68725718605853) (lf 68725718605853)) (node (lf 2023639) (lf 90169080578056) (lf 2023639) (lf 2023639)))) (node (node (node (lf 1597603) (lf 70927023611969) (lf 846753699786473484) (lf 1597603)) (node (lf 1351717) (lf 1035913685531148316) (lf 17180917848) (lf 1351717)) (node (lf 140750441922744) (lf 7379454319987958022172) (lf 140750441922744) (lf 140750441922744)) (node (lf 15504007331) (lf 8265096213702441074752) (lf 15504007331) (lf 15504007331))) (node (node (lf 95118293049477) (lf 3162395) (lf 8560027918612425900046) (lf 95118293049477)) (node (lf 90068884532267569981440010) (lf 1026927928967725100) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 761933) (lf 9150611967044938924060) (lf 761933) (lf 761933)) (node (lf 15638012073) (lf 12013600776) (lf 15638012073) (lf 15638012073))) (node (node (lf 5838725143) (lf 3293511) (lf 891794095985967124) (lf 5838725143)) (node (lf 1515699) (lf 1026927930309902400) (lf 1515699) (lf 1515699)) (node (lf 122609976533143) (lf 9150485872852442087464) (lf 122609976533143) (lf 122609976533143)) (node (lf 958547) (lf 15973376110) (lf 958547) (lf 958547))) (node (node (lf 85837127663781805736280084) (lf 3187075) (lf 999907975236206624) (lf 85837127663781805736280084)) (node (lf 33538661785629) (lf 6641530511643681980440) (lf 33538661785629) (lf 33538661785629)) (node (lf 123709890928797) (lf 8412724198492798189612) (lf 123709890928797) (lf 123709890928797)) (node (lf 8523833403) (lf 140746616209416) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 10000375941) (lf 141304224751841) (lf 8117459182130410602508) (lf 10000375941)) (node (lf 125905692598437) (lf 878304192522305566) (lf 1044938474623008828) (lf 125905692598437)) (node (lf 127008023060679) (lf 8486276978811053899804) (lf 127008023060679) (lf 127008023060679)) (node (lf 134706081079461) (lf 7896161336625625464904) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 2214715405) (lf 3424553) (lf 8781496933888400261134) (lf 2214715405)) (node (lf 103365704188044) (lf 1008901983371526190) (lf 103365704188044) (lf 103365704188044)) (node (lf 7449862223) (lf 8264916051025648255006) (lf 7449862223) (lf 7449862223)) (node (lf 13429788191944845590572) (lf 1112516660705427468) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 84628054144109948558278664) (lf 3277145) (lf 90170288537626) (lf 84628054144109948558278664)) (node (lf 4362543157) (lf 1144024269602144328) (lf 4362543157) (lf 4362543157)) (node (lf 53332287332425) (lf 9150620980841263448104) (lf 53332287332425) (lf 53332287332425)) (node (lf 1728691) (lf 1153049059969204328) (lf 1728691) (lf 1728691))) (node (node (lf 990895282651873420) (lf 878288798956634136) (lf 846766893926006820) (lf 990895282651873420)) (node (lf 106115557138589) (lf 8264916047727113371672) (lf 106115557138589) (lf 106115557138589)) (node (lf 105785658228184424664186958) (lf 7822284274044454305838) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 70926889361469) (lf 8781641045777941495816) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 13355901063) (lf 3326211) (lf 6051198666989325418510) (lf 13355901063)) (node (lf 6912598055) (lf 1134993976845107230) (lf 6912598055) (lf 6912598055)) (node (lf 5973286921) (lf 7084387479601361141788) (lf 5973286921) (lf 5973286921)) (node (lf 9076870068535266394310) (lf 9298276015816687157320) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1220629) (lf 3506485) (lf 8781713106670514438158) (lf 1220629)) (node (lf 1071961176664227982) (lf 963877534721294388) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1679561) (lf 9298113863140357341214) (lf 1679561) (lf 1679561)) (node (lf 9298226494919463764140) (lf 1153057304628690970) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 85232590957989897477251082) (lf 3514795) (lf 999883785980543002) (lf 85232590957989897477251082)) (node (lf 16711688377) (lf 1026938375871692886) (lf 16711688377) (lf 16711688377)) (node (lf 6241869907) (lf 7896044227642150830124) (lf 6241869907) (lf 6241869907)) (node (lf 16712114357) (lf 8559955857719852957704) (lf 16712114357) (lf 16712114357))) (node (node (lf 122608365592719) (lf 1008913529116033048) (lf 12616957994) (lf 122608365592719)) (node (lf 4362592303) (lf 9371810764144247308312) (lf 4362592303) (lf 4362592303)) (node (lf 9371954918371161129118) (lf 8486529190285791756334) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 141304224653501) (lf 8117234002149041668108) (lf 141304224653501) (lf 141304224653501))))) (node (node (node (node (lf 1204357) (lf 140203773386943) (lf 891789696731185164) (lf 1204357)) (node (lf 53330676293661) (lf 878304192388087836) (lf 13288276038) (lf 53330676293661)) (node (lf 70922862567457) (lf 9372080980121890029592) (lf 70922862567457) (lf 70922862567457)) (node (lf 15101321437) (lf 8486403096093294919738) (lf 15101321437) (lf 15101321437))) (node (node (lf 900812294652502150) (lf 3178773) (lf 9529720846) (lf 900812294652502150)) (node (lf 128104447402121) (lf 878300894926897196) (lf 128104447402121) (lf 128104447402121)) (node (lf 1679499) (lf 8265096193911231774748) (lf 1679499) (lf 1679499)) (node (lf 15638257893) (lf 9298185957018279116896) (lf 15638257893) (lf 15638257893))) (node (node (lf 117110136316053) (lf 3522881) (lf 9932455956) (lf 117110136316053)) (node (lf 6936804533563976614036) (lf 1135014320964337722) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134154714497172) (lf 9150422822457658785832) (lf 134154714497172) (lf 134154714497172)) (node (lf 9372022478413690945710) (lf 13289021510) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 51129237069837) (lf 3482023) (lf 13288128544) (lf 51129237069837)) (node (lf 33539064504365) (lf 1144039659006836836) (lf 33539064504365) (lf 33539064504365)) (node (lf 68725718556701) (lf 9298059827641410191404) (lf 68725718556701) (lf 68725718556701)) (node (lf 113643749955258445950943288) (lf 74772696612872) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 1409359877) (lf 70926620958785) (lf 1152998479011069964) (lf 1409359877)) (node (lf 55528894308389) (lf 1134992877333479452) (lf 130856648556636) (lf 55528894308389)) (node (lf 1859779) (lf 8486258964412544385052) (lf 1859779) (lf 1859779)) (node (lf 7047258211) (lf 9371900858127027437632) (lf 7047258211) (lf 7047258211))) (node (node (lf 918828892453707914) (lf 3293467) (lf 78071231496206) (lf 918828892453707914)) (node (lf 59926403964965) (lf 1135001673426501676) (lf 59926403964965) (lf 59926403964965)) (node (lf 6241755149) (lf 9298275991627431346204) (lf 6241755149) (lf 6241755149)) (node (lf 7449976939) (lf 1112479277309526028) (lf 7449976939) (lf 7449976939))) (node (node (lf 14429659287) (lf 3244363) (lf 1044916484390453268) (lf 14429659287)) (node (lf 2023609) (lf 1135012668542779456) (lf 2023609) (lf 2023609)) (node (lf 1108007568553853078) (lf 8412670153098246389800) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2007267) (lf 17181892736) (lf 2007267) (lf 2007267))) (node (node (lf 103914386186389) (lf 3416479) (lf 120952453791776) (lf 103914386186389)) (node (lf 95507501207548606221221916) (lf 8412417942723020161048) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 9298167940976811344076) (lf 8486529189186280128556) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 16980598971) (lf 8191246156226359771144) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1006706695) (lf 141304224555201) (lf 1044912086343942156) (lf 1006706695)) (node (lf 125906229502117) (lf 900827138461597726) (lf 999907975236354118) (lf 125906229502117)) (node (lf 8486466157489772093634) (lf 6862972507520915324956) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1099005867797004452) (lf 9150539933640156676168) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 149534520999944) (lf 3195179) (lf 8781541969884674048014) (lf 149534520999944)) (node (lf 1062952877763625100) (lf 1035923581135798318) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1827023) (lf 7379481342685233922078) (lf 1827023) (lf 1827023)) (node (lf 13429788191944442740780) (lf 666610813599121422) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 84628054252200188107194376) (lf 3277149) (lf 103364428267546) (lf 84628054252200188107194376)) (node (lf 4362543145) (lf 1026937272601968724) (lf 4362543145) (lf 4362543145)) (node (lf 48933972287513) (lf 7822203208151649861676) (lf 48933972287513) (lf 48933972287513)) (node (lf 8121131109) (lf 630578720528236552) (lf 8121131109) (lf 8121131109))) (node (node (lf 52229017165851) (lf 783709907374686232) (lf 11006574628) (lf 52229017165851)) (node (lf 139101174472861) (lf 7822203197156533583896) (lf 139101174472861) (lf 139101174472861)) (node (lf 123710025195735) (lf 7822320302841473335342) (lf 123710025195735) (lf 123710025195735)) (node (lf 114852565098911132447113276) (lf 9445795890026731372552) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 2751537157) (lf 3211529) (lf 8117234003248553295886) (lf 2751537157)) (node (lf 15503532199) (lf 878296496611885096) (lf 15503532199) (lf 15503532199)) (node (lf 13490512009) (lf 8412553052910864777244) (lf 13490512009) (lf 13490512009)) (node (lf 9076870067985174806694) (lf 9150548947436481200212) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 46732801187861) (lf 3424567) (lf 84672327663636) (lf 46732801187861)) (node (lf 1532083) (lf 1035935128759353396) (lf 1532083) (lf 1532083)) (node (lf 5839167571) (lf 9298275992726942973982) (lf 5839167571) (lf 5839167571)) (node (lf 69826438291503) (lf 2023456) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 120407194837147) (lf 3359079) (lf 8707854079378573721626) (lf 120407194837147)) (node (lf 1531963) (lf 1144031962425442390) (lf 1531963) (lf 1531963)) (node (lf 14967087323) (lf 9297996777246626889772) (lf 14967087323) (lf 14967087323)) (node (lf 16443547861) (lf 84671522357256) (lf 16443547861) (lf 16443547861))) (node (node (lf 999903581552459918) (lf 1116976279800709144) (lf 14898937898) (lf 999903581552459918)) (node (lf 4228341791) (lf 8486403077401597247512) (lf 4228341791) (lf 4228341791)) (node (lf 53332690051161) (lf 9150620984139798331438) (lf 53332690051161) (lf 53332690051161)) (node (lf 139104664395965) (lf 693631310576697356) (lf 139104664395965) (lf 139104664395965))))) (node (node (node (node (lf 1204359) (lf 9445881518900173848766) (lf 1062926485121400844) (lf 1204359)) (node (lf 6510092321) (lf 900827138327379996) (lf 129755660517446) (lf 6510092321)) (node (lf 11806492703664705601568) (lf 8264852999531353325596) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 140752589668572) (lf 9298167921729048674362) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 221195) (lf 3293461) (lf 1044913185855111182) (lf 221195)) (node (lf 1044928033423917192) (lf 878307491996762156) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1695883) (lf 9371900838335818137628) (lf 1695883) (lf 1695883)) (node (lf 15638257833) (lf 9372081019704308629600) (lf 15638257833) (lf 15638257833))) (node (node (lf 7822122132367603810436) (lf 3227973) (lf 120956211920916) (lf 7822122132367603810436)) (node (lf 9002857884217955877012) (lf 900827140743299136) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 52232775721031) (lf 7896071247040891846696) (lf 52232775721031) (lf 52232775721031)) (node (lf 1958121) (lf 14765416540) (lf 1958121) (lf 1958121))) (node (node (lf 51129505521685) (lf 3252619) (lf 15570108448) (lf 51129505521685)) (node (lf 68723570860077) (lf 1144040762276560998) (lf 68723570860077) (lf 68723570860077)) (node (lf 105181121531399715726917660) (lf 8412670155297269645356) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 1153058410315284712) (lf 103363220307976) (lf 1153058410315284712) (lf 1153058410315284712)))) (node (node (node (lf 2483134469) (lf 141304359002337) (lf 120955675049996) (lf 2483134469)) (node (lf 88255274414894044227608580) (lf 756691608145297438) (lf 130856782774366) (lf 88255274414894044227608580)) (node (lf 1459221259950292996) (lf 6420241642551826022428) (lf 1459221259950292996) (lf 1459221259950292996)) (node (lf 59930430971941) (lf 9371909865326282195008) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 81605370723245044522893318) (lf 3490079) (lf 108861181181966) (lf 81605370723245044522893318)) (node (lf 33538124849165) (lf 878300895061114926) (lf 33538124849165) (lf 33538124849165)) (node (lf 1679501) (lf 6420223629252828135454) (lf 1679501) (lf 1679501)) (node (lf 15906726115) (lf 12013633548) (lf 15906726115) (lf 15906726115))) (node (node (lf 14429708439) (lf 3162451) (lf 738675003700281370) (lf 14429708439)) (node (lf 1564839) (lf 954873085252239432) (lf 1564839) (lf 1564839)) (node (lf 66526426882133) (lf 8412724196293774934056) (lf 66526426882133) (lf 66526426882133)) (node (lf 2023651) (lf 120952453791795) (lf 2023651) (lf 2023651))) (node (node (lf 121508719730843) (lf 3359103) (lf 130849266401312) (lf 121508719730843)) (node (lf 139101174472891) (lf 7822176175558769311768) (lf 139101174472891) (lf 139101174472891)) (node (lf 9298154428528259072156) (lf 9298276000423524368428) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 16846250171) (lf 990866690986934280) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 4765048839) (lf 17248821441) (lf 8781641047976964751372) (lf 4765048839)) (node (lf 8412490009117514285188) (lf 963877533244899358) (lf 8560280150977884684358) (lf 8412490009117514285188)) (node (lf 1646665) (lf 8412499009715336232988) (lf 1646665) (lf 1646665)) (node (lf 57731273482311) (lf 9150548940839411433544) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 1543675923) (lf 3326251) (lf 1062927584633487374) (lf 1543675923)) (node (lf 11142328850567594852390) (lf 1135002772938129454) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 16040714439) (lf 7896107270340352737310) (lf 16040714439) (lf 16040714439)) (node (lf 139104127639781) (lf 16577052686) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 84122707067016) (lf 3211615) (lf 122056126218266) (lf 84122707067016)) (node (lf 8120639529) (lf 1117009268907638868) (lf 8120639529) (lf 8120639529)) (node (lf 66526963769369) (lf 6862999537914772619308) (lf 66526963769369) (lf 66526963769369)) (node (lf 8389566549) (lf 8781289765007005958152) (lf 8389566549) (lf 8389566549))) (node (node (lf 86441664369572614550798358) (lf 878304192119652376) (lf 129753378816036) (lf 86441664369572614550798358)) (node (lf 139100905906333) (lf 9297969744653746339864) (lf 139100905906333) (lf 139100905906333)) (node (lf 123710025162911) (lf 9150485876150976970798) (lf 123710025162911) (lf 123710025162911)) (node (lf 141304224768189) (lf 639588118806249484) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 40134926082057) (lf 3195149) (lf 8781316789903305113614) (lf 40134926082057)) (node (lf 15503581351) (lf 878307491728326696) (lf 15503581351) (lf 15503581351)) (node (lf 647245) (lf 9371783744745506291740) (lf 647245) (lf 647245)) (node (lf 57731273498665) (lf 9298167936022699835476) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 83418980840616371454885892) (lf 3359035) (lf 8559982885914686996500) (lf 83418980840616371454885892)) (node (lf 33538661720085) (lf 864793392365174842) (lf 33538661720085) (lf 33538661720085)) (node (lf 14698602707) (lf 7084324435803647606824) (lf 14698602707) (lf 14698602707)) (node (lf 16040943847) (lf 135804450734112) (lf 16040943847) (lf 16040943847))) (node (node (lf 8043618172539944263818) (lf 3309929) (lf 891802890870751264) (lf 8043618172539944263818)) (node (lf 105016045559963) (lf 1035951072684589152) (lf 105016045559963) (lf 105016045559963)) (node (lf 14967070931) (lf 7896071249239915102252) (lf 14967070931) (lf 14967070931)) (node (lf 2023543) (lf 9127067656) (lf 2023543) (lf 2023543))) (node (node (lf 2214846493) (lf 1143997877564981272) (lf 17180917802) (lf 2214846493)) (node (lf 8523341855) (lf 7896161310237346398232) (lf 8523341855) (lf 8523341855)) (node (lf 53332690018337) (lf 9297996781644673400884) (lf 53332690018337) (lf 53332690018337)) (node (lf 9445872513900345000124) (lf 6936669403027247153164) (lf 9445872513900345000124) (lf 9445872513900345000124)))))) (node (node (node (node (node (lf 90119) (lf 70927023726687) (lf 8559982881516640485388) (lf 90119)) (node (lf 4362346527) (lf 878294296783290396) (lf 12617187388) (lf 4362346527)) (node (lf 12819325103) (lf 9298113859841822457880) (lf 12819325103) (lf 12819325103)) (node (lf 70925010280481) (lf 8265105214304626065460) (lf 70925010280481) (lf 70925010280481))) (node (node (lf 92919001325701) (lf 3162383) (lf 8191048001141289992206) (lf 92919001325701)) (node (lf 10920724715757726105608) (lf 1026913083346157608) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 647179) (lf 8265042150715703230492) (lf 647179) (lf 647179)) (node (lf 66527500738601) (lf 9298276022413756923988) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 99516339626131) (lf 3522875) (lf 81369766297620) (lf 99516339626131)) (node (lf 103916265447589) (lf 1008908580441292858) (lf 103916265447589) (lf 103916265447589)) (node (lf 51133264076821) (lf 6641611585233067819048) (lf 51133264076821) (lf 51133264076821)) (node (lf 17114718415) (lf 16577232932) (lf 17114718415) (lf 17114718415))) (node (node (lf 18143888236557) (lf 3342701) (lf 1153011673150554144) (lf 18143888236557)) (node (lf 1126003273486450842) (lf 1144037459983581280) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 9224371956933029675162) (lf 9371810775139363586092) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2040055) (lf 999873890375434248) (lf 2040055) (lf 2040055)))) (node (node (node (lf 1597579) (lf 70927023841345) (lf 8560027917512914272268) (lf 1597579)) (node (lf 15235063971) (lf 1008913529384468508) (lf 15570108504) (lf 15235063971)) (node (lf 1153027620231151800) (lf 6346436651858344083484) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15772459235) (lf 8486403099391829803072) (lf 15772459235) (lf 15772459235))) (node (node (lf 1155085) (lf 3473689) (lf 7305649321597894688782) (lf 1155085)) (node (lf 90068884478223274941366282) (lf 1008900883859898412) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1925259) (lf 9298167905236374257692) (lf 1925259) (lf 1925259)) (node (lf 136904835899561) (lf 1112466082901360648) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1237015) (lf 3211591) (lf 140747421515796) (lf 1237015)) (node (lf 516119) (lf 1008911878976176192) (lf 516119) (lf 516119)) (node (lf 103367511432038389123694614) (lf 9371810772940340330536) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2105577) (lf 16577790056) (lf 2105577) (lf 2105577))) (node (node (lf 51129237020685) (lf 3473785) (lf 1044938474622779424) (lf 51129237020685)) (node (lf 35738221912093) (lf 1144052853146370172) (lf 35738221912093) (lf 35738221912093)) (node (lf 121510733455517) (lf 8412679162496524402732) (lf 121510733455517) (lf 121510733455517)) (node (lf 2056315) (lf 127552476479496) (lf 2056315) (lf 2056315)))) (node (node (node (lf 9463472261) (lf 17249067201) (lf 140746884644876) (lf 9463472261)) (node (lf 125906229436579) (lf 810734803673841694) (lf 130857722298476) (lf 125906229436579)) (node (lf 12027736550504854519879) (lf 7822194192156302082076) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 130307766132963) (lf 9298276011418640646208) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 927837191354310794) (lf 3326245) (lf 129751902421006) (lf 927837191354310794)) (node (lf 130304812884133) (lf 954858787842981934) (lf 130304812884133) (lf 130304812884133)) (node (lf 6375989319) (lf 7379472335485979164702) (lf 6375989319) (lf 6375989319)) (node (lf 1941613) (lf 1112497969007476748) (lf 1941613) (lf 1941613))) (node (node (lf 48929945329673) (lf 3490135) (lf 990876586591125530) (lf 48929945329673)) (node (lf 2023575) (lf 1035937878545055816) (lf 2023575) (lf 2023575)) (node (lf 66526426882121) (lf 9150611973642008690728) (lf 66526426882121) (lf 66526426882121)) (node (lf 2056371) (lf 140754065293400) (lf 2056371) (lf 2056371))) (node (node (lf 846763051944411276) (lf 702645114081869848) (lf 1071977664975962144) (lf 846763051944411276)) (node (lf 139100906021037) (lf 7379472332187444281368) (lf 139100906021037) (lf 139100906021037)) (node (lf 69825498701855) (lf 8486313017503677579310) (lf 69825498701855) (lf 69825498701855)) (node (lf 70926889558109) (lf 1152996279988191240) (lf 70926889558109) (lf 70926889558109)))) (node (node (node (lf 10134610055) (lf 3260675) (lf 8781713105571002810380) (lf 10134610055)) (node (lf 2751782947) (lf 1035935127282958366) (lf 8781695135152958406748) (lf 2751782947)) (node (lf 48933166964745) (lf 7084360458003596869660) (lf 48933166964745) (lf 48933166964745)) (node (lf 108203214782563847118569510) (lf 9150620998433449492552) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 10403111059) (lf 3391797) (lf 8781650056275731136526) (lf 10403111059)) (node (lf 130853629116558) (lf 878307492533633076) (lf 130853629116558) (lf 130853629116558)) (node (lf 1695945) (lf 9371846796239801221150) (lf 1695945) (lf 1695945)) (node (lf 16980484301) (lf 135800021057562) (lf 16980484301) (lf 16980484301))) (node (node (lf 32437673631771) (lf 3375457) (lf 8117414153830718210074) (lf 32437673631771)) (node (lf 16711622837) (lf 1008923973604081750) (lf 16711622837) (lf 16711622837)) (node (lf 103972048137830297449857048) (lf 7084387488397454164012) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 16980582645) (lf 7305577260705321746440) (lf 16980582645) (lf 16980582645))) (node (node (lf 122606218076303) (lf 963853892469833752) (lf 8707854084876131860516) (lf 122606218076303)) (node (lf 9298010295745849426076) (lf 8265006119719660945432) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 9371954918371161194702) (lf 8412724199592309817390) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 141304224719069) (lf 6936642381429482881036) (lf 141304224719069) (lf 141304224719069))))) (node (node (node (node (lf 9518673074317735018500) (lf 115457101795695841518534718) (lf 76968632778764) (lf 9518673074317735018500)) (node (lf 35736342732825) (lf 878297595318222876) (lf 129754989428796) (lf 35736342732825)) (node (lf 17114325167) (lf 9150593950447406153752) (lf 17114325167) (lf 17114325167)) (node (lf 12987084341976450695200) (lf 9298023806540972556346) (lf 12987084341976450695200) (lf 12987084341976450695200))) (node (node (lf 900803497552822404) (lf 3440913) (lf 9445426598155821203470) (lf 900803497552822404)) (node (lf 10920940896786378440712) (lf 1135014319756378152) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1679555) (lf 9298059818845317169180) (lf 1679555) (lf 1679555)) (node (lf 13282128667113555558440) (lf 9298167937122211463254) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 117108525703317) (lf 3408193) (lf 1062930883167911956) (lf 117108525703317)) (node (lf 134702859460773) (lf 1116994971498381370) (lf 134702859460773) (lf 134702859460773)) (node (lf 134705007206549) (lf 9297969753449839362088) (lf 134705007206549) (lf 134705007206549)) (node (lf 140203773485231) (lf 2023466) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 33537051025429) (lf 3285391) (lf 129749620178976) (lf 33537051025429)) (node (lf 35738222026797) (lf 1117018065000661092) (lf 35738222026797) (lf 35738222026797)) (node (lf 68725987057749) (lf 8412616112101741101100) (lf 68725987057749) (lf 68725987057749)) (node (lf 2039929) (lf 7305649318299359805448) (lf 2039929) (lf 2039929)))) (node (node (node (lf 7158066364012550996100) (lf 70926889590881) (lf 990868890009813004) (lf 7158066364012550996100)) (node (lf 55528088969251) (lf 1035935127148740636) (lf 122060555403356) (lf 55528088969251)) (node (lf 140750441906360) (lf 7822176177757792567324) (lf 140750441906360) (lf 140750441906360)) (node (lf 15772442787) (lf 8412670166292385923136) (lf 15772442787) (lf 15772442787))) (node (node (lf 774704907278172292) (lf 3195163) (lf 8707601871202370748430) (lf 774704907278172292)) (node (lf 1417261) (lf 1035935128222482476) (lf 1417261) (lf 1417261)) (node (lf 893005) (lf 9298185919634883772444) (lf 893005) (lf 893005)) (node (lf 136904835670185) (lf 16577003528) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 10268893331) (lf 3342663) (lf 8117459186528457113620) (lf 10268893331)) (node (lf 1564857) (lf 1035935129564659776) (lf 1564857) (lf 1564857)) (node (lf 1108007568553951430) (lf 9298059825442386935848) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 111830139851395718072385586) (lf 17180917811) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 85837127663781805736280076) (lf 3219847) (lf 1044943972181000224) (lf 85837127663781805736280076)) (node (lf 68723570810925) (lf 7379400274593406222360) (lf 68723570810925) (lf 68723570810925)) (node (lf 123709890863261) (lf 9150593961442522431532) (lf 123709890863261) (lf 123709890863261)) (node (lf 17114833147) (lf 8117414143935113560072) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 11074117765) (lf 141304224751809) (lf 8560181039900245147660) (lf 11074117765)) (node (lf 125906229469349) (lf 864777999202385950) (lf 8560280145480326545468) (lf 125906229469349)) (node (lf 118210990497927) (lf 9150359765465805717532) (lf 118210990497927) (lf 118210990497927)) (node (lf 1099008067021611234) (lf 8265096218100487585864) (lf 1099008067021611234) (lf 1099008067021611234))) (node (node (lf 2214715401) (lf 3457321) (lf 891790797451083790) (lf 2214715401)) (node (lf 129754989961380) (lf 1008913530592428078) (lf 129754989961380) (lf 129754989961380)) (node (lf 6375989263) (lf 9150359766565317345310) (lf 6375989263) (lf 6375989263)) (node (lf 13429720636300764741676) (lf 1062926485121556492) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 84628054252200188107210772) (lf 3178845) (lf 7305649328194964455450) (lf 84628054252200188107210772)) (node (lf 3825639465) (lf 963886881576763476) (lf 3825639465) (lf 3825639465)) (node (lf 66526963769429) (lf 9298275998224501112872) (lf 66526963769429) (lf 66526963769429)) (node (lf 9224480056518695862450) (lf 630578716770140168) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 990895282651824268) (lf 878294296514854936) (lf 990882084149346340) (lf 990895282651824268)) (node (lf 139101174472885) (lf 9150359763266782461976) (lf 139101174472885) (lf 139101174472885)) (node (lf 105784551419033653416149022) (lf 8412580084404233699374) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 68726792364093) (lf 8560289124092278980616) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 13356032135) (lf 3514795) (lf 81373390077966) (lf 13356032135)) (node (lf 11342766243) (lf 1135014319085289502) (lf 11342766243) (lf 11342766243)) (node (lf 7047028745) (lf 7379535384781250838556) (lf 7047028745) (lf 7047028745)) (node (lf 9076870068535266394278) (lf 9372062992111659581512) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 29139004497941) (lf 3522869) (lf 9445795893325266255886) (lf 29139004497941)) (node (lf 434227) (lf 1008913530995081268) (lf 434227) (lf 434227)) (node (lf 1843405) (lf 9298167906335885885470) (lf 1843405) (lf 1843405)) (node (lf 1957999) (lf 417824) (lf 1957999) (lf 1957999))) (node (node (lf 85232590957988797898440714) (lf 3539297) (lf 1044919782925336602) (lf 85232590957988797898440714)) (node (lf 12416524441) (lf 1035945575126450262) (lf 12416524441) (lf 12416524441)) (node (lf 8255152219) (lf 8412553061706957799468) (lf 8255152219) (lf 8255152219)) (node (lf 16980549861) (lf 8707529810309797806088) (lf 16980549861) (lf 16980549861))) (node (node (lf 855771350710796430) (lf 1026904287253135384) (lf 13288128554) (lf 855771350710796430)) (node (lf 4362592287) (lf 7822320290746845429784) (lf 4362592287) (lf 4362592287)) (node (lf 9371954918370892693662) (lf 9150611976940543574062) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 141304224522429) (lf 8191020978444014092300) (lf 141304224522429) (lf 141304224522429))))) (node (node (node (node (lf 1335429) (lf 9445881521099734106334) (lf 76971719786508) (lf 1335429)) (node (lf 4362346521) (lf 864776899690758172) (lf 120959567364166) (lf 4362346521)) (node (lf 11806208975238779568160) (lf 6198817663272125448220) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 141302345490653) (lf 8265096210403906191418) (lf 141302345490653) (lf 141302345490653))) (node (node (lf 900812294652502148) (lf 3195157) (lf 846754799298019342) (lf 900812294652502148)) (node (lf 101716168319113) (lf 837764098019508268) (lf 101716168319113) (lf 101716168319113)) (node (lf 1695939) (lf 8412670146501176623132) (lf 1695939) (lf 1695939)) (node (lf 128108608659657) (lf 9150621011627589025888) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 117108525670533) (lf 3547567) (lf 103364025614356) (lf 117108525670533)) (node (lf 9002857885867424759972) (lf 1144016569262653498) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1098999269653364884) (lf 9297996775047603634216) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16040960233) (lf 16577511494) (lf 16040960233) (lf 16040960233))) (node (node (lf 51131384569883) (lf 3359091) (lf 720928) (lf 51131384569883)) (node (lf 33539064504349) (lf 1144039662764933220) (lf 33539064504349) (lf 33539064504349)) (node (lf 105181121531399715726983244) (lf 9371846803936382615596) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 113643749955258445950812216) (lf 999873890375516168) (lf 113643749955258445950812216) (lf 113643749955258445950812216)))) (node (node (node (lf 2483101701) (lf 14167680481138641207360) (lf 103363488743436) (lf 2483101701)) (node (lf 55528894341157) (lf 1135014318951071772) (lf 140752253354076) (lf 55528894341157)) (node (lf 6778691657) (lf 9150341751067296202780) (lf 6778691657) (lf 6778691657)) (node (lf 7315693667) (lf 8265105220901695832128) (lf 7315693667) (lf 7315693667))) (node (node (lf 7527046286980775231620) (lf 3326235) (lf 1062927584633110542) (lf 7527046286980775231620)) (node (lf 33538124898317) (lf 1135014320024813612) (lf 33538124898317) (lf 33538124898317)) (node (lf 7315496973) (lf 9372062967922403770396) (lf 7315496973) (lf 7315496973)) (node (lf 7315742763) (lf 98415686270988) (lf 7315742763) (lf 7315742763))) (node (node (lf 10671546515) (lf 3260747) (lf 1062930883168370708) (lf 10671546515)) (node (lf 1564851) (lf 1135014321366990912) (lf 1564851) (lf 1564851)) (node (lf 9076798001593970114710) (lf 9150539916047970631720) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2007251) (lf 1112510066856788028) (lf 2007251) (lf 2007251))) (node (node (lf 121506572230805) (lf 3441021) (lf 122052099637280) (lf 121506572230805)) (node (lf 106115557187765) (lf 9371648634557661675544) (lf 106115557187765) (lf 106115557187765)) (node (lf 8265136760400524181660) (lf 9150611975841031946284) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 17114816747) (lf 8560181037701221892104) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 4764803079) (lf 17249018081) (lf 8191345237617185357836) (lf 4764803079)) (node (lf 125906229436549) (lf 954849991749959710) (lf 1044943972181147718) (lf 125906229436549)) (node (lf 7896134315035445444742) (lf 7084333436405832597532) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1099008066820260004) (lf 9298113886230101524552) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 149535728975884) (lf 3244331) (lf 9445624756539425865742) (lf 149535728975884)) (node (lf 1433647) (lf 1035935128356700206) (lf 1433647) (lf 1433647)) (node (lf 1958095) (lf 9150368773764572102686) (lf 1958095) (lf 1958095)) (node (lf 15906726117) (lf 666610818162524174) (lf 15906726117) (lf 15906726117))) (node (node (lf 84122774184073) (lf 3293533) (lf 108861986488346) (lf 84122774184073)) (node (lf 4362543129) (lf 1026937276360065108) (lf 4362543129) (lf 4362543129)) (node (lf 66526426865689) (lf 8486285994806401679404) (lf 66526426865689) (lf 66526426865689)) (node (lf 8121131093) (lf 78074452492296) (lf 8121131093) (lf 8121131093))) (node (node (lf 18144022421519) (lf 878297595049787416) (lf 120957285662756) (lf 18144022421519)) (node (lf 103915996946589) (lf 7822230218754297856024) (lf 103915996946589) (lf 103915996946589)) (node (lf 140202833862875) (lf 8265042160611307880494) (lf 140202833862875) (lf 140202833862875)) (node (lf 114852675792886373586534460) (lf 9445804897225986129928) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 2751668233) (lf 3260681) (lf 8191020979543525720078) (lf 2751668233)) (node (lf 11745419427) (lf 878297596123529256) (lf 11745419427) (lf 11745419427)) (node (lf 128106595147913) (lf 8486340029205837201436) (lf 128106595147913) (lf 128106595147913)) (node (lf 1908841) (lf 8412724220483030745172) (lf 1908841) (lf 1908841))) (node (node (lf 83417800140907063963435012) (lf 3473719) (lf 7305604288900155785236) (lf 83417800140907063963435012)) (node (lf 1466531) (lf 1116999922052169780) (lf 1466531) (lf 1466531)) (node (lf 12470404365078758055954) (lf 9372062969021915398174) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 13503584176538450182222) (lf 135802302988320) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 102814874558611) (lf 3408231) (lf 90162772344864) (lf 102814874558611)) (node (lf 33539064422427) (lf 1144031966183538774) (lf 33539064422427) (lf 33539064422427)) (node (lf 14832853203) (lf 9371783753541599313964) (lf 14832853203) (lf 14832853203)) (node (lf 16443547829) (lf 6936669400828223897608) (lf 16443547829) (lf 16443547829))) (node (node (lf 999903581552427150) (lf 1116999920173121560) (lf 15570108458) (lf 999903581552427150)) (node (lf 8523341883) (lf 9150485864056349065240) (lf 8523341883) (lf 8523341883)) (node (lf 70925010329693) (lf 9298194936729743179822) (lf 70925010329693) (lf 70925010329693)) (node (lf 139104127525053) (lf 6051225687487578062860) (lf 139104127525053) (lf 139104127525053))))) (node (node (node (node (lf 1335431) (lf 9408965512754617893054) (lf 1071933684510359564) (lf 1335431)) (node (lf 87046201075363972919820312) (lf 954848892238331932) (lf 130855172161606) (lf 87046201075363972919820312)) (node (lf 11806492703664705568800) (lf 8412426952121298173980) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 6913040483) (lf 9298185936127558189114) (lf 6913040483) (lf 6913040483))) (node (node (lf 352267) (lf 3326229) (lf 1062927584633028622) (lf 352267)) (node (lf 1044936279962468488) (lf 900827139401121836) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1794243) (lf 8265105201110486532124) (lf 1794243) (lf 1794243)) (node (lf 16712016101) (lf 9150621013826612281444) (lf 16712016101) (lf 16712016101))) (node (node (lf 7822230220957885309074) (lf 3260741) (lf 122055723565076) (lf 7822230220957885309074)) (node (lf 516153) (lf 954868683447631936) (lf 516153) (lf 516153)) (node (lf 48934106488855) (lf 8265006128515753967656) (lf 48934106488855) (lf 48934106488855)) (node (lf 2105583) (lf 16577691740) (lf 2105583) (lf 2105583))) (node (node (lf 33537319477261) (lf 3375481) (lf 15838576672) (lf 33537319477261)) (node (lf 68723570860061) (lf 1135043454868357240) (lf 68723570860061) (lf 68723570860061)) (node (lf 105181121517887267174711324) (lf 9150539918246993887276) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 9445854497302812360888) (lf 108860778528776) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 106501) (lf 141304359002305) (lf 122055186694156) (lf 106501)) (node (lf 95119098552483) (lf 878294296917508126) (lf 140752387571806) (lf 95119098552483)) (node (lf 1459221260487163908) (lf 6641602571436743295004) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 7047258149) (lf 9150593972437638709312) (lf 7047258149) (lf 7047258149))) (node (node (lf 96217938911367) (lf 3277089) (lf 9530179598) (lf 96217938911367)) (node (lf 59927477723173) (lf 864786795295408174) (lf 59927477723173) (lf 59927477723173)) (node (lf 15906611405) (lf 6862945487022662680606) (lf 15906611405) (lf 15906611405)) (node (lf 16846266603) (lf 9396215820) (lf 16846266603) (lf 16846266603))) (node (node (lf 14429642887) (lf 3359063) (lf 84665214173210) (lf 14429642887)) (node (lf 1564823) (lf 963880284506996808) (lf 1564823) (lf 1564823)) (node (lf 48934106603545) (lf 9150593959243499175976) (lf 48934106603545) (lf 48934106603545)) (node (lf 2023635) (lf 135804450734168) (lf 2023635) (lf 2023635))) (node (node (lf 103914386137229) (lf 3383707) (lf 140746079010848) (lf 103914386137229)) (node (lf 103916399665325) (lf 7895963151853741735960) (lf 103916399665325) (lf 103916399665325)) (node (lf 9298167940976408625308) (lf 9372062976718496792620) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 16846119099) (lf 999873890375893000) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 9597689991) (lf 9482770506747171569856) (lf 8560289126291302236172) (lf 9597689991)) (node (lf 8412526037914533249156) (lf 1008893187278503966) (lf 999920069864292440) (lf 8412526037914533249156)) (node (lf 5973286983) (lf 9150368772665060474908) (lf 5973286983) (lf 5973286983)) (node (lf 57731273482279) (lf 9371909869724328706120) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 1812111379) (lf 3359023) (lf 1071934784022446094) (lf 1812111379)) (node (lf 131403384938639) (lf 1135014320159031342) (lf 131403384938639) (lf 131403384938639)) (node (lf 13893165199) (lf 8265042151815214858270) (lf 13893165199) (lf 13893165199)) (node (lf 139104127639725) (lf 806234503185203220) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 101165338640532) (lf 3244383) (lf 127553684439066) (lf 101165338640532)) (node (lf 8120639513) (lf 1135023663659057236) (lf 8120639513) (lf 8120639513)) (node (lf 66526426767385) (lf 7084360466799689891884) (lf 66526426767385) (lf 66526426767385)) (node (lf 8389566517) (lf 5682263782215928414216) (lf 8389566517) (lf 8389566517))) (node (node (lf 86441664369572614550765582) (lf 864774700667502616) (lf 130852890460196) (lf 86441664369572614550765582)) (node (lf 7084401006900703232156) (lf 7084387477402337886232) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 140202833862815) (lf 9298059828740921819182) (lf 140202833862815) (lf 140202833862815)) (node (lf 139105067180253) (lf 5682263784414951669772) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 79791760605869319544422404) (lf 3244301) (lf 9445399576558056931342) (lf 79791760605869319544422404)) (node (lf 15503515783) (lf 900827139132686376) (lf 15503515783) (lf 15503515783)) (node (lf 745549) (lf 7822284264148849655836) (lf 745549) (lf 745549)) (node (lf 66527500755017) (lf 9371954912317672259668) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 83418980840616371656237060) (lf 3391803) (lf 738671705165398036) (lf 83418980840616371656237060)) (node (lf 93089501971846011145191444) (lf 878307492936286266) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14430134419) (lf 7379472340983537303592) (lf 14430134419) (lf 14430134419)) (node (lf 17114718443) (lf 135804584968224) (lf 17114718443) (lf 17114718443))) (node (node (lf 8043618171440365453450) (lf 3178861) (lf 990882084149297184) (lf 8043618171440365453450)) (node (lf 138001394393243) (lf 1117015862219309152) (lf 138001394393243) (lf 138001394393243)) (node (lf 16846151899) (lf 8265006130714777223212) (lf 16846151899) (lf 16846151899)) (node (lf 991351) (lf 846751500763136008) (lf 991351) (lf 991351))) (node (node (lf 35736342749213) (lf 1144021517937393688) (lf 1062952873400696874) (lf 35736342749213)) (node (lf 12953575611) (lf 8265096191712208519192) (lf 12953575611) (lf 12953575611)) (node (lf 70925010329633) (lf 7822284277342989189172) (lf 70925010329633) (lf 70925010329633)) (node (lf 9445872513899808129212) (lf 7305604284502109274124) (lf 9445872513899808129212) (lf 9445872513899808129212)))))) (node (node (node (node (node (lf 155655) (lf 115457138711704186634747998) (lf 8707556834106585333772) (lf 155655)) (node (lf 6509830175) (lf 774704907143184412) (lf 120958896275516) (lf 6509830175)) (node (lf 12819325087) (lf 9371900836136794882072) (lf 12819325087) (lf 12819325087)) (node (lf 12987084341976450695256) (lf 9298185932829023305780) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 110511187370117) (lf 3211535) (lf 8559982882616152113166) (lf 110511187370117)) (node (lf 10920940896786378440740) (lf 1026927928699289640) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 876635) (lf 8412616103305648078876) (lf 876635) (lf 876635)) (node (lf 57731139051561) (lf 9372081013107238862932) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 117108525670547) (lf 3277117) (lf 990873288056242196) (lf 117108525670547)) (node (lf 103916265447573) (lf 1008913531397734458) (lf 103916265447573) (lf 103916265447573)) (node (lf 5973385237) (lf 6862972514117985091624) (lf 5973385237) (lf 5973385237)) (node (lf 17114718383) (lf 417834) (lf 17114718383) (lf 17114718383))) (node (node (lf 33537319477275) (lf 3162479) (lf 344096) (lf 33537319477275)) (node (lf 1126004372998078618) (lf 1144037463741677664) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1810525) (lf 7822320301741961707564) (lf 1810525) (lf 1810525)) (node (lf 2089207) (lf 1062924286098145288) (lf 2089207) (lf 2089207)))) (node (node (node (lf 1335443) (lf 70927023808609) (lf 8707601870102859120652) (lf 1335443)) (node (lf 15235080355) (lf 1026906486276390940) (lf 15838576728) (lf 15235080355)) (node (lf 1153027620231151800) (lf 6420223628153316507676) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15369789603) (lf 9150485886046581620800) (lf 15369789603) (lf 15369789603))) (node (node (lf 3020136461) (lf 3490073) (lf 738668410120208398) (lf 3020136461)) (node (lf 90068884532267570048622602) (lf 1008913530458210348) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8634058124478226382986) (lf 9371954881531346681884) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 16712016073) (lf 74770213502984) (lf 16712016073) (lf 16712016073))) (node (node (lf 2080579607) (lf 3227975) (lf 846758099712180244) (lf 2080579607)) (node (lf 319511) (lf 1008913531800387648) (lf 319511) (lf 319511)) (node (lf 122609976631495) (lf 8412616109902717845544) (lf 122609976631495) (lf 122609976631495)) (node (lf 140753462198504) (lf 15839158380) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 51131384569877) (lf 3506553) (lf 1062952873400696864) (lf 51131384569877)) (node (lf 68723839311917) (lf 1144052856904466556) (lf 68723839311917) (lf 68723839311917)) (node (lf 139103053766813) (lf 9150548925446248644652) (lf 139103053766813) (lf 139103053766813)) (node (lf 8523849851) (lf 129751499767816) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 10000343173) (lf 141304358772929) (lf 8117414146134136815628) (lf 10000343173)) (node (lf 99517413531813) (lf 878300893987373086) (lf 140753327095916) (lf 99517413531813)) (node (lf 12027664488512367419398) (lf 8264916049926136627228) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 130307497681061) (lf 9372062987713613070400) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 7600842271574514024582) (lf 3375401) (lf 130851414065166) (lf 7600842271574514024582)) (node (lf 130303739076749) (lf 954870335063883822) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449731143) (lf 7822194193255813709854) (lf 7449731143) (lf 7449731143)) (node (lf 68726792429613) (lf 135799081992204) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 48930482233353) (lf 3539287) (lf 1044919782924877850) (lf 48930482233353)) (node (lf 9076653869361316282518) (lf 1117002671837872200) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 48934106505241) (lf 9298185926231953539112) (lf 48934106505241) (lf 48934106505241)) (node (lf 1859795) (lf 1112518865097424988) (lf 1859795) (lf 1859795))) (node (node (lf 990878240020267148) (lf 878287699444989976) (lf 1062977062656868384) (lf 990878240020267148)) (node (lf 139100906021021) (lf 7822194189957278826520) (lf 139100906021021) (lf 139100906021021)) (node (lf 69825364451415) (lf 9150422825756193669166) (lf 69825364451415) (lf 69825364451415)) (node (lf 70926889492573) (lf 8560280116893024223240) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 11208351879) (lf 3293443) (lf 5682263785514463297550) (lf 11208351879)) (node (lf 3154452519) (lf 1116979578335592478) (lf 8781695136252470034526) (lf 3154452519)) (node (lf 57729259986953) (lf 8264952078723155656732) (lf 57729259986953) (lf 57729259986953)) (node (lf 131407277777095) (lf 9298194951023394340936) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 14161240211) (lf 3424565) (lf 8707908115977032499214) (lf 14161240211)) (node (lf 130854635823246) (lf 900827139937992756) (lf 130854635823246) (lf 130854635823246)) (node (lf 1843407) (lf 8265096195010743402526) (lf 1843407) (lf 1843407)) (node (lf 16980484269) (lf 12013748250) (lf 16980484269) (lf 16980484269))) (node (node (lf 85231410240267290920763402) (lf 3440993) (lf 8560136011600552755226) (lf 85231410240267290920763402)) (node (lf 12953526441) (lf 1008923977362178134) (lf 12953526441) (lf 12953526441)) (node (lf 1794139) (lf 7379535393577343860780) (lf 1794139) (lf 1794139)) (node (lf 16712114405) (lf 666607517547266056) (lf 16712114405) (lf 16712114405))) (node (node (lf 122608365592731) (lf 963877532842246168) (lf 9445777891021384646692) (lf 122608365592731)) (node (lf 9298023808193998979228) (lf 9150449835259330035736) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 8265145767599913156766) (lf 8486511175887282241582) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 141304224719037) (lf 7305577262904345001996) (lf 141304224719037) (lf 141304224719037))))) (node (node (node (node (lf 1106053) (lf 141304358887647) (lf 9395503116) (lf 1106053)) (node (lf 4362346525) (lf 878300893853155356) (lf 130854501072956) (lf 4362346525)) (node (lf 17114325151) (lf 9298167903037351002136) (lf 17114325151) (lf 17114325151)) (node (lf 12987084341976450662432) (lf 7822320309438543102010) (lf 12987084341976450662432) (lf 12987084341976450662432))) (node (node (lf 900812293645844612) (lf 3457297) (lf 738668406630514702) (lf 900812293645844612)) (node (lf 10920940896786378424328) (lf 1144021519011135528) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1794253) (lf 9371846795140289593372) (lf 1794253) (lf 1794253)) (node (lf 13282196222757367775272) (lf 9371954913417183887446) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 99516071190661) (lf 3440961) (lf 1153002877057499156) (lf 99516071190661)) (node (lf 134702859460757) (lf 1116999922454822970) (lf 134702859460757) (lf 134702859460757)) (node (lf 134155184283858) (lf 7379535391378320605224) (lf 134155184283858) (lf 134155184283858)) (node (lf 140203773452463) (lf 12617932860) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 51129237069845) (lf 3309935) (lf 130849266024480) (lf 51129237069845)) (node (lf 35738222026781) (lf 1135032459752079460) (lf 35738222026781) (lf 35738222026781)) (node (lf 53332555767837) (lf 8486403088396713525292) (lf 53332555767837) (lf 53332555767837)) (node (lf 70926621024345) (lf 738665111585325064) (lf 70926621024345) (lf 70926621024345)))) (node (node (node (lf 1089541) (lf 70926889590849) (lf 1044912086343565324) (lf 1089541)) (node (lf 29140078370853) (lf 1116978478823964700) (lf 127558113624156) (lf 29140078370853)) (node (lf 1630403) (lf 8264898035527627112476) (lf 1630403) (lf 1630403)) (node (lf 8634112179769926238370) (lf 9150539929242110165056) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 918820095354028164) (lf 3244315) (lf 9445471634152094990350) (lf 918820095354028164)) (node (lf 33538124898341) (lf 1116987274916986924) (lf 33538124898341) (lf 33538124898341)) (node (lf 630797) (lf 9150620974244193681436) (lf 630797) (lf 630797)) (node (lf 9150634525732254580904) (lf 806229005090111500) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 10671562903) (lf 3162443) (lf 8560181044298291658772) (lf 10671562903)) (node (lf 1515687) (lf 1116998270033264704) (lf 1515687) (lf 1515687)) (node (lf 1108007568553951382) (lf 7896161319033439420456) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2023669) (lf 17181335680) (lf 2023669) (lf 2023669))) (node (node (lf 85837127663780156267462668) (lf 3375485) (lf 1062958370958917664) (lf 85837127663780156267462668)) (node (lf 68723570810909) (lf 7822122132363240767512) (lf 68723570810909) (lf 68723570810909)) (node (lf 139103322218653) (lf 9298167914032467279916) (lf 139103322218653) (lf 139103322218653)) (node (lf 16980599019) (lf 891787498916200456) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 11074183301) (lf 17249050849) (lf 8707754992490189996044) (lf 11074183301)) (node (lf 125905424130181) (lf 878307491057238046) (lf 8707908141265799938108) (lf 125905424130181)) (node (lf 127007083520135) (lf 9297933718055750565916) (lf 127007083520135) (lf 127007083520135)) (node (lf 9003074085041039229092) (lf 8412670170690432434248) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 2214699017) (lf 3522857) (lf 8560181040999756775438) (lf 2214699017)) (node (lf 129753983254668) (lf 1026916381881040942) (lf 129753983254668) (lf 129753983254668)) (node (lf 7449731087) (lf 9297933719155262193694) (lf 7449731087) (lf 7449731087)) (node (lf 13429788191944845393964) (lf 1062926485860220940) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 84628054252196339615170568) (lf 3195229) (lf 10335109146) (lf 84628054252196339615170568)) (node (lf 3825639449) (lf 1008922874092453972) (lf 3825639449) (lf 3825639449)) (node (lf 53332287332377) (lf 9372080988917983051816) (lf 53332287332377) (lf 53332287332377)) (node (lf 2007157) (lf 76974940848136) (lf 2007157) (lf 2007157))) (node (node (lf 1302559) (lf 774702708119928856) (lf 103365099356196) (lf 1302559)) (node (lf 106115557073053) (lf 9297933715856727310360) (lf 106115557073053) (lf 106115557073053)) (node (lf 105785658228184424664121374) (lf 8486367060699206123566) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 114852675792889672658419772) (lf 8707863076682223829000) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 7305658333200028598407) (lf 3547567) (lf 7305577264003856629774) (lf 7305658333200028598407)) (node (lf 11745435815) (lf 1144001176099864606) (lf 11745435815) (lf 11745435815)) (node (lf 57730333745161) (lf 7822257242551085383708) (lf 57730333745161) (lf 57730333745161)) (node (lf 9076843046387410583718) (lf 9372081006510169096264) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 46731190542357) (lf 3359031) (lf 9445804900524521013262) (lf 46731190542357)) (node (lf 483379) (lf 1026919680415924276) (lf 483379) (lf 483379)) (node (lf 1843401) (lf 9371954882630858309662) (lf 1843401) (lf 1843401)) (node (lf 61030076833839) (lf 1466400) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 87421711769747) (lf 3391845) (lf 8191345245313766752282) (lf 87421711769747)) (node (lf 16711622825) (lf 1117010368419266646) (lf 16711622825) (lf 16711622825)) (node (lf 6241869851) (lf 8486340038001930223660) (lf 6241869851) (lf 6241869851)) (node (lf 16980549845) (lf 8781316786604770230280) (lf 16980549845) (lf 16980549845))) (node (node (lf 999886538786652302) (lf 1026927927625547800) (lf 720938) (lf 999886538786652302)) (node (lf 8523358271) (lf 7896107267041817853976) (lf 8523358271) (lf 8523358271)) (node (lf 9371950412022486253726) (lf 9298185929530488422446) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 139104664527069) (lf 8559955859918876213260) (lf 139104664527069) (lf 139104664527069))))) (node (node (node (node (lf 1597573) (lf 9445881521099734106302) (lf 990868890009731084) (lf 1597573)) (node (lf 6509830169) (lf 878307490923020316) (lf 122059079008326) (lf 6509830169)) (node (lf 11806492703664705601592) (lf 7379409283991684235292) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 17248821471) (lf 8412670162993851039802) (lf 17248821471) (lf 17248821471))) (node (node (lf 106507) (lf 3227925) (lf 891790796242812942) (lf 106507)) (node (lf 128104447385737) (lf 878304193461829676) (lf 128104447385737) (lf 128104447385737)) (node (lf 1794255) (lf 9150539909450900865052) (lf 1794255) (lf 1794255)) (node (lf 16712016103) (lf 9298276029010826690656) (lf 16712016103) (lf 16712016103))) (node (node (lf 117110136348821) (lf 3178821) (lf 108861583835156) (lf 117110136348821)) (node (lf 9002857885867424759956) (lf 1144021520219095098) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134155184283796) (lf 9371783751342576058408) (lf 134155184283796) (lf 134155184283796)) (node (lf 17248936173) (lf 1466456) (lf 17248936173) (lf 17248936173))) (node (node (lf 18143888187405) (lf 3391859) (lf 14764703776) (lf 18143888187405)) (node (lf 68723570860085) (lf 1117019164512288870) (lf 68723570860085) (lf 68723570860085)) (node (lf 105180088500219139439820828) (lf 7896161321232462676012) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 113643491687329514818043960) (lf 1062924286098227208) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 73733) (lf 141304359002361) (lf 108861046964236) (lf 73733)) (node (lf 88255274378863047984037892) (lf 1144000076588236828) (lf 127558247841886) (lf 88255274378863047984037892)) (node (lf 1459221260487196744) (lf 9297915703657241051164) (lf 1459221260487196744) (lf 1459221260487196744)) (node (lf 6778806309) (lf 8412679173491640680512) (lf 6778806309) (lf 6778806309))) (node (node (lf 1171471) (lf 3490077) (lf 1071934784022069262) (lf 1171471)) (node (lf 59927477723179) (lf 1144008872681259052) (lf 59927477723179) (lf 59927477723179)) (node (lf 1810637) (lf 9372080982320913285148) (lf 1810637) (lf 1810637)) (node (lf 7449960491) (lf 135799081615372) (lf 7449960491) (lf 7449960491))) (node (node (lf 14429642899) (lf 3293515) (lf 1153002877057957908) (lf 14429642899)) (node (lf 1466535) (lf 1144019867797536832) (lf 1466535) (lf 1466535)) (node (lf 53332287348821) (lf 8265105207707556298792) (lf 53332287348821) (lf 53332287348821)) (node (lf 2007219) (lf 135802974306374) (lf 2007219) (lf 2007219))) (node (node (lf 103914386186381) (lf 3506557) (lf 127550328864800) (lf 103914386186381)) (node (lf 106115557187757) (lf 7822131139562495524888) (lf 106115557187757) (lf 106115557187757)) (node (lf 9298167940976811344028) (lf 9298185928430976794668) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 17114816731) (lf 8781541966586139164680) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 4764852231) (lf 17249018049) (lf 8560280119092047478796) (lf 4764852231)) (node (lf 6641602578041397330052) (lf 954870333990141982) (lf 1071965570348023878) (lf 6641602578041397330052)) (node (lf 8486430125394151096454) (lf 7379481341585722294300) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1099008067021611172) (lf 8265105225299742343240) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 149535728975880) (lf 3260715) (lf 999877188910776334) (lf 149535728975880)) (node (lf 61026049810447) (lf 1116988374428614702) (lf 61026049810447) (lf 61026049810447)) (node (lf 1695887) (lf 9150422816960100646942) (lf 1695887) (lf 1695887)) (node (lf 16980484331) (lf 135799215751182) (lf 16980484331) (lf 16980484331))) (node (node (lf 101715094446217) (lf 3342685) (lf 10335485978) (lf 101715094446217)) (node (lf 8120705081) (lf 1035944475614822484) (lf 8120705081) (lf 8120705081)) (node (lf 66526963769417) (lf 9150368781461153497132) (lf 66526963769417) (lf 66526963769417)) (node (lf 8121131061) (lf 639585919782993928) (lf 8121131061) (lf 8121131061))) (node (node (lf 52229017165839) (lf 878300893584719896) (lf 122056797306916) (lf 52229017165839)) (node (lf 139100905971885) (lf 7896017195049270280216) (lf 139100905971885) (lf 139100905971885)) (node (lf 123710025195679) (lf 8412616113201252728878) (lf 123710025195679) (lf 123710025195679)) (node (lf 141304224768237) (lf 5682236762817187397644) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 4899151881) (lf 3326217) (lf 8559955861018387841038) (lf 4899151881)) (node (lf 15503515811) (lf 878300894658461736) (lf 15503515811) (lf 15503515811)) (node (lf 15638012041) (lf 9150422815860589019164) (lf 15638012041) (lf 15638012041)) (node (lf 66527500755045) (lf 8486511196778003169364) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 83418980732527781374738436) (lf 3506487) (lf 693635712381304852) (lf 83418980732527781374738436)) (node (lf 1466515) (lf 1135014320561684532) (lf 1466515) (lf 1466515)) (node (lf 14430150867) (lf 6641602578033813061672) (lf 14430150867) (lf 14430150867)) (node (lf 13503516619794991923246) (lf 135802974158880) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 6862900449933387776138) (lf 3457383) (lf 11006148640) (lf 6862900449933387776138)) (node (lf 94905178124558541550665770) (lf 1026943869671735392) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16846135515) (lf 7379562415175108132908) (lf 16846135515) (lf 16846135515)) (node (lf 16443416757) (lf 8117261021547782684680) (lf 16443416757) (lf 16443416757))) (node (node (lf 8191210140077751713934) (lf 1134990678310223896) (lf 15838576682) (lf 8191210140077751713934)) (node (lf 4228243487) (lf 9298059816646293913624) (lf 4228243487) (lf 4228243487)) (node (lf 53332690051105) (lf 9371981913024715604014) (lf 53332690051105) (lf 53332690051105)) (node (lf 9445872513900345131228) (lf 693631311247785996) (lf 9445872513900345131228) (lf 9445872513900345131228))))) (node (node (node (node (lf 1597575) (lf 2105473) (lf 1152998479010988044) (lf 1597575)) (node (lf 1335331) (lf 954870333855924252) (lf 140750776959046) (lf 1335331)) (node (lf 11806492703664571351072) (lf 9150296715071022415900) (lf 11806492703664571351072) (lf 11806492703664571351072)) (node (lf 6778806307) (lf 7822320312737077985344) (lf 6778806307) (lf 6778806307))) (node (node (lf 1155211) (lf 3375385) (lf 1071934784021987342) (lf 1155211)) (node (lf 1044936279962452104) (lf 954857688331354156) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1925315) (lf 9371909845535072895004) (lf 1925315) (lf 1925315)) (node (lf 15638241481) (lf 9372081032898448162936) (lf 15638241481) (lf 15638241481))) (node (node (lf 7822230218758660702340) (lf 3293509) (lf 127553281785876) (lf 7822230218758660702340)) (node (lf 466983) (lf 954870336271843392) (lf 466983) (lf 466983)) (node (lf 103367511432038939215151126) (lf 8412580081105698816040) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17248919785) (lf 14899634270) (lf 17248919785) (lf 17248919785))) (node (node (lf 51129505521677) (lf 3408249) (lf 15972810784) (lf 51129505521677)) (node (lf 35738221977645) (lf 1135043458626453624) (lf 35738221977645) (lf 35738221977645)) (node (lf 105181121531399715324264476) (lf 9298113870836938735660) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 1153058410315284664) (lf 9127526408) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 2483200005) (lf 17249067257) (lf 127552744914956) (lf 2483200005)) (node (lf 99517145063587) (lf 774706006654812190) (lf 129757942218856) (lf 99517145063587)) (node (lf 1459221260487196676) (lf 6862963500321660567580) (lf 1459221260487196676) (lf 1459221260487196676)) (node (lf 7852630117) (lf 9298167925027583557696) (lf 7852630117) (lf 7852630117))) (node (node (lf 783713206178758790) (lf 3178789) (lf 120955809267726) (lf 783713206178758790)) (node (lf 59926403915789) (lf 878307492130979886) (lf 59926403915789) (lf 59926403915789)) (node (lf 14832738445) (lf 9150341752166807830558) (lf 14832738445) (lf 14832738445)) (node (lf 16040943843) (lf 16577036300) (lf 16040943843) (lf 16040943843))) (node (node (lf 1253401) (lf 3408215) (lf 10335027226) (lf 1253401)) (node (lf 2023615) (lf 1008916280780783688) (lf 2023615) (lf 2023615)) (node (lf 53332287348809) (lf 9298167911833444024360) (lf 53332287348809) (lf 53332287348809)) (node (lf 2023603) (lf 135804584968280) (lf 2023603) (lf 2023603))) (node (node (lf 121506572181645) (lf 3408255) (lf 999920069864292384) (lf 121506572181645)) (node (lf 103916399665309) (lf 8264898033328603856920) (lf 103916399665309) (lf 103916399665309)) (node (lf 1826911) (lf 9372080991117006307372) (lf 1826911) (lf 1826911)) (node (lf 9372081034554964132026) (lf 1044909887320686600) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 10134560903) (lf 3162371) (lf 8707863078881247084556) (lf 10134560903)) (node (lf 8412526040113556504708) (lf 1008913529518686238) (lf 1044956066809086040) (lf 8412526040113556504708)) (node (lf 7047028807) (lf 9297942725255005323292) (lf 7047028807) (lf 7047028807)) (node (lf 61029942616135) (lf 9150593976835685220424) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 10134659219) (lf 3408175) (lf 1152999578523074574) (lf 10134659219)) (node (lf 131404458745999) (lf 1144009972192886830) (lf 131404458745999) (lf 131404458745999)) (node (lf 16040845519) (lf 8412616104405159706654) (lf 16040845519) (lf 16040845519)) (node (lf 16980484325) (lf 1112479277846396948) (lf 16980484325) (lf 16980484325))) (node (node (lf 101165338640520) (lf 3277151) (lf 129752707727386) (lf 101165338640520)) (node (lf 12953526453) (lf 1135023667417153620) (lf 12953526453) (lf 12953526453)) (node (lf 103972048137830297584173128) (lf 7822230229749414133804) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 7852564565) (lf 666607513789169672) (lf 7852564565) (lf 7852564565))) (node (node (lf 87421577519247) (lf 878307490654584856) (lf 140748495257636) (lf 87421577519247)) (node (lf 9298023808194401697964) (lf 7822257240352062128152) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 122610245099679) (lf 9371846805035894243374) (lf 122610245099679) (lf 122610245099679)) (node (lf 139105067180221) (lf 666609712812425228) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 92919001325703) (lf 3260685) (lf 693632410088325134) (lf 92919001325703)) (node (lf 8486285992611741450374) (lf 954870334661230632) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 876621) (lf 7896071240443822080028) (lf 876621) (lf 876621)) (node (lf 66527500754985) (lf 9150611997831264501844) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 86321931657363) (lf 3440955) (lf 9932374036) (lf 86321931657363)) (node (lf 93091568025198314593337380) (lf 900827140340645946) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8043744303020015894674) (lf 7822194198753371848744) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16040943791) (lf 135805524607008) (lf 16040943791) (lf 16040943791))) (node (node (lf 8043618172539877081226) (lf 3195245) (lf 1044925280483049504) (lf 8043618172539877081226)) (node (lf 855787295844221082) (lf 1117015865977405536) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14967070875) (lf 8412580083304722071596) (lf 14967070875) (lf 14967070875)) (node (lf 1040503) (lf 891787497707929608) (lf 1040503) (lf 1040503))) (node (node (lf 2214846489) (lf 711654512359882780) (lf 127550328864810) (lf 2214846489)) (node (lf 12953575599) (lf 8412670144302153367576) (lf 12953575599) (lf 12953575599)) (node (lf 70925010313305) (lf 7896071253637961613364) (lf 70925010313305) (lf 70925010313305)) (node (lf 9335178535360133824700) (lf 693631314334793740) (lf 9335178535360133824700) (lf 9335178535360133824700)))))))
set_option maxRecDepth 524288 in
private def p37371 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10aa9ddcacb05422a929dcc79f0a2d24664d68918a76f0284864809f276b411406591a0a7671004215833103d94ec60b493afa51221e2966c6ad25994eb627b8530a75710e49d4c883121224829d3c40b05c20d040f653a581964322961c0a3004a008c0088019093602849d181ef0bc6103c0f692c3042a086c4f453a3840a086c52e53a1840a08544e4539f9346239a9cec0f1060123ee4de88faa73708244e453998402086452e5397970208644fb539593e620a44fd5391a722285410289fea6771a8499d53938d3609ca9c8c1fb041e29329c7c0a307824bd2139c2730cdd4e061ff9380a71b04ac2798520a7174d0c18053218f0a0dbc990538987b6072a9c3c7850d4a1e729c2c76d0dbe1fda9c1c40108554e0613782e0a68b1df41a89344a6ff103438382eb84de0baa9bec78506de1d94354879ca6931db49a45357813e4d2a28bd3570a2d4dee08985b4a6cf1df43aa927f0f2e24f69b6893ca6c70fac20a5357a6ae4d8a476c40926cd21be43788ec86030bb418053798f0e1eb440a4b6196c220a458e5377814602840f7812f0bba07b451b8401105228529bac26726e301e49a8533781d6028c04f93370146027c9b853738146027c1e581c4829f4d6c0a7531f8b5e4c7a9b8c1970306066c800536f85e20f341af8771062d4c7e051809f263d4db64de899ca6a30d6c3be9350919b264c466536b88560cbc1705369814602842ee81eea6cf028c17987b9070d3fde806902d03123fda9b2c6e70ff94d8e59b883317094d86487935f934626829aac0a126a94d761018a4ca6b721b44d3431b85e20c6a9acc0f100ea3d829abc82710522c929aac70705c94cc605182f326614d4e3d687f8a6a30a343cb934f919a264c4d2534d85e20d7c18b534b8dce0b429a4c6df0ff14d1e1ad877d05da1d5c11793458f2e0bfc9a1c8e5133d4d069a08b81105e2c929a0c82d10662cca99fc12f081e07b20f9c12f080207b20f7c1ef067a07ca99bd337034a4cf60c78ff2a6771db436f864d0e821fda0fbc40f03ed4ce64378912a66f028c04f9017220e062c8a25335a2e2415c0c291c0a667188c32648a39346228a998c3fd06fd07de05180a1027607da4bbc99312ed26563c2876b06ca1e72438c871132a1cb2997c8e511414cb607882331ec14cae311866e9a430ca46908414a6532434472c9b311c94c9e3dc881891df21c447783289197268c4654973937a25ca992c27b0e0619c2991c8a31346243a990c7650f3943c60cf90f0a63f0f4c0e5531d8e8a0d1a98dc7750631229e0c98185220d21b643688a683ef178c0fb531985e61e1c3dc874ca62f0bc418a431985e20c6298ac09f0046004412e825b07ae0b42989c0a11eaa3e4416b8fa8a623064c7b95307813e4c1c987d30f23ee0afc814530f85620acc820530d973a2e844128b2ea6170b048f5530987e20a843d4837785de0dda983c09f260b476c810930385724722980c83117394bfe4de893c85cf1eb440b42e585ca0cec17352fda5f203da97dcbcd0a9a2f1a97cc91d1133263444c52f789ee144a400c57902f10c4e17883128ffb200439887fca5eb0bcc3d98384a5e31e143b392c4a5230bcc1bf50738f0a4bc269ec76f0ffd3486948890a9a331e1469e46578f1209dc315866c8ca3348468d853b1a3110b632887330cad0586281850720e5056e0b0833102b510a6216832d08514bce6928d1d104e3482978c36f0ed21e82977cda50a8236aa976c7730c994bae6be88291b614ba6423840310314b9e1b6829ca5cb013494152e3821a4b8604f804b015d4b7e1b4815e92f7247c346886990d225ea96ec09f058e130402680b0a5b7260448dc99b1235148e3c18522a5b312fc02581bf015d4b5e1b587a2a5ab1594969c919135a2522968c42f08ad4b3e3c292cd86de1e8a28bcba116fa20ac597429f853e0cf440d45118a221cd428b52cb8e621d0c28752c99fb2033c84948e193262382963c13302bd0a7e3c3852f0e86205214dc29b065e0a7a962c36f0f414b0e097812d0bce128c01652bba576300c605853718194b060898512a57f0dc43d14d3d86e21e8269cd2bd1a7234f429b8d34a57b4af469b853b1a614af62a0854d1a5d4aee95c8c090a762ff295cc5410a9a2fea95bc0a101854ad63b3879aa507027c94148638876246c43189810d990a9604e82a4a56726ac46852b1895a18e401b843aa55f12b431c86cca55b0d7c21352ab90fe4aa64c68952a54f190421d52a5895a1904021843a91b321a446c52a38d72129a950c043087608e494fc91f1187258c46148d3935a234a943d28711a54a762bf84a6a5371d943cf52999366265a491c9ab12454a5e00e8015011d4a5635a86cca5270ca44719291937a23ba92cc46124b14a3e440886913061b32946c40b05c54a2e14b808ea4fb103c3d6927c910b26ac4425289935622aa943c9ad110d4a164c1896311014a0e25d80b09183266c460528189ae030a4b4c96b12d149fe279851ea4fb1e1c2ee883b1031042607f8109005949ee3c48273068d49e620487b90705093e27180c684830904127802ca4ef0da40ae527587da082420e470f8f0e1c3c939c27b0ce549c6139866ca4df04cc2974e918f021e0c7484dc787d20fac6e3526d86960e2c20b526b8c3a1982124c23d049200b23c8c77d0f212f661a5835517b1) (ReplayFast.packedGroup 6 0x2e840f7820903e6004400c8617276e057c4f28ba510522e7427793c7257d279605180a1134207bc30993db0c2e4edc09781ed080e0cfc4e789c90412027c0fb93e113ca20a49bb8adf162a072c15083db156d2796051809f15ae2c3451782a103960f6c55749cf9342272405180a103de07cc04f8b33157a273c4ee812f03da101c57d93e10c260a849ed8a99271228524e7c9a113922af40f98b33014602840f7809f27c2082c3098a1503960f6c1e38a9905422bea4e4c0a301424e9a4d0c20903e6128c051809f093626849db89c913ca2ccc52693c9139e17bc309878b27b628540e381ff13ba07dc0868b2f16c2154458c49e5a76e07cc1028a6f14d620a4533878503ee4e824e4c9a1276e0824251849b0bd64f2452e8a4d105629ba4d0c2090946126c4d085eb27924e8c52649a19342293430b93c893434e8440f81f30146027c30b861927924f6c9e88a6b279e27fc42581c70396299c075810d02160e2452a8a45082e1d5422bd32906010b869e48a6a841307cc05180a105c220e44218b33170208249cb933f14d50b861708b5926d24e844ee81ff14990b869db935511da0b849b4845708264e440f9820527c229ac5208a49054216bc51f83db27ad115e17093690f0e07cc5998a4d03ee4f244e78b2f0bb22c842a28b1885c34edc40182e10c0a4b0c4e489e485c34b0c59241f786e24a6a0f9c9a105c207cc59292c305c226840f98b2503ee1f0425180a3004a006424d80a1170a27cc41281ef174204bc0f693b70bca0cfc19d845683e707dc05180a113d221140f989f385c22684251849b14ba17ac9e449e993e607da170c1f705c227a44f9c3690856100c51d49e983ee0b849db88311046272430289e5939e29324e4c0a3014204bc4fd81ed081e2cda170c1f713421f0425180a3004a006424d80a105c207bc5d0812f03da0cfc19d88110802179422bc85d0e3a1c940af87a10e6a1ccc298866d08e6115a170c9a10936128c17085eb040e028438e93e105ca29049d985fb24760b5c86042e1840e26849618845149907de4d089c905c207dc9ae884513ca27244d082e103ee4d7420193b7085620b4302836b139e299a4f2c9c913420b840fb89e903fe29724e9c22f239121068fa90c305ae4902170c9c913421f0405180a1163a103c0f6834105c2274c4f48b6515962794592939913f621049d9854916f927964d092c31391274e4e48b1d13421f0410b89e52586028420780a303da0d0417089d313ba4e644fd8841276615044f953b381424eca9cccba1014602840f78787101e4edc4fd93c30e361e8a58ec9a10946126c2f38b1c9393268425180a3093602849cc85e503de4f2452c8a5d139229bc2a185c124454e669cc89a10946126c9cd85eb16394ece8f790bd05ae48a29cdc0a30142100409d81eca73326843e084a30926028c04f801109360084050935d03de2e842f2878b02764e6442e87250f421da43b585b3023e4f6c0e38a23043628529ccc78b004a006424d93b70a2e4ee43d187350a6211c434b8456a6bb4d74592939913d14d769ae939b13b94d7610c935ca5931aa49e04b59a5862c9410b89dc963b028c05081ef2792297410b89c894772684251849b276e27ec2f593c914ba208c5374a378806211421549c58b724f6a4d0c9c514764f249ee89a10146027c30993db142a071c4e781ff13ba043458e8a37163313bc58c4a378aa22cbc1b893b293b3043458e49cf8146028485e81d122ad27169ee92c908560ff4201833f067a4dac2148a3b2792028c04f93e103f607fc30989c502ba273c0e880cb1ff1273e9db80a1217e1f1c86289cf146e2084517872125ad273e05090bd276e043439087a321861e3c2818b58938b27144e989d9079e0a844e752c9a7ba4dac51d809f00220064050836906ce07fc04589d301724b247aa4a3ba7a64f744d08a4d26d6290421493b70f82128c24993e1147610ac19e833f08060ff45378a4910420a845338a3f079e27fc10593db139216ec3cf850d02b928ee04f8011003202841b48367139228ec04580751e9e032c7aa536b81420ffc9b553e1813e028485893df819640a29eed3d31342185c9e4885b14994f6e051809f279b4f347fc93d9833e45629ebc0a3013e072c81a9153030a27fa1bcc2ef02ca0de29eac2ef06f14f4e05180a103de185c5d0936913424edc4fd8b3710422cbc9d9c78509de2c643d1879f0d3a1da4594843516392e8605180a114a30cc419681ec93f7028c05093b2934326849db8825105e29449b48ba10f0a4da4008801909de08544fd812f06e24afc0af93c78d52023a528c9a1276e20bc4128205002200645378a6709de4d543c393a114a2290495f86a90e3628ec04780792625268610293c70146027c050881f0c2e07bc9e7884314de26849e8841707120ea40e589fea7a3028c050861703de0d5c42a8a6693431dfc05180a10c2e07bc40f8411013e243c4d189a110aa13bc53393a1272229441ab87510f2a071c2a8810d14a94f3e1f483ef149223b453753cd830a062481d53cb937a26ea9e3c613278a4f2430c93c6a793028c05093c922b6074486053c9814602840e981d721014f1e9db8825105e29bc533878727420dc495f879f0e361cc440a53c58146028430981eea7874d0459753c18f0a0dbc3ce53bf8ae207640b453bd867a)) (q (ReplayFast.packedGroup 6 0xda41af811ea723236445948f98652245447c48ad935a22b29c4c027023d4dde1b38422a5b3012414b8260a2cb02842bf81e525b145068a090111ff606248235141a28206140cf9164a283468c0c9914090f726b443d536d8862129a535c0a314d549e61799278a6d72c9c59c882716614da621c895392a6263448e535d8ae616d296cd2d902f14d5e9ab9055032a400a9abc191035245ba9a0c7b710314cfe3e686ce96fb353469f88271a9d23465be88d0a64f0174023808aa63f2c542dc40c58142031295fd2bf033a061c0d09000a57f4afc0d481951fe54afe80b819122892f9e3c292be9633085c5f5882717cd031606080c5003e2c621c1c2f307050e061798380966f1d3459b8433094d14c63c584310a6122ae45580f71356224a989c78b0a614c3614a81570115265e4cb872ca603007412d52d98036030245dc96b11754b3604f92d8a58718042cb529b825e281a947c01f094d22564d68894a50b04bc96f47798ef21d325d2c26f05c52e862f2878b027614c244bc99b112d259e9af8966973b22ac5bec9ab122d25064d1894096c3017495b4b598f164eb259bc6c10d7e1d32599c0a10189120e241837511ae22c40b54b2f81ba03d2592c029094d2c8640985ea963b1ccc3a087fe96331bfc2534b158f660e02586c4330e992c161b4842295b717d42cd4483890a120c56d4afba56625f2483c98d120d220e4848882917b263445e494f935a253a56fd2a90b352b6e1ba82a695af1dbc3fc4a99813e2a62565c1a10b352af605180e110012ade0508a9980ba0302535c0e10afe05e2533c48f091629563c587870bc9293619b87490cd925ee4bd843a9163263445847db8fb61f9c3a64a458d9e28fe2f68954942b0bdc17a802c94174a143674a07811e02341b6815c93ff09a49354983896a00e494780a88bdb258c4c145e98bda125c2f449fb893212842f345d58f6e1e1c42185d510291c1638286fd094d27de09b852e92271e1c204932690331e1c40c437f878a1ecc3fc431585e60ef418b831506fe013c12180e10059239e178810b06c60c5a3cfc2f313ed00860f9809f00220084050818113f6281c3cf83070232055c80789c521251e7e50a879f11ce282c533885503e627fc0c084a30926027c4894a0b8f3e27fc0c081f30946124c04f8a55122716e451d48e78f3e28544ff82090f1a282c4738a4d02ca29544898afa94171e7c50a89ff041229ac0b28a551622244e476885c91cf1e7c40f89fb071207cc1ab841f122624544dc890f1346239c3c68a15140e03ac4ff82090ea20c0450588ed10ba29545228a6f06160ef43d38a3f0f9e1b149834a5583e6027c05090931476076430a919894171e7c40f8a0713fe27ec1c48181041207cc04f83e307c20c2c16786c50faa161c51d479f942a27fc10493b70f3e282c0b28a5511da2bec588882f161929569868a551666208459b479f940e27ec0c0801100421e143cf830f0ed2048250ac09f03e627fc50a8a3a94ab20a44178ba494931c8c1674a41a7864d049808b7c9477403c0c99196942b06042518493278a16e2508c0a3014207ba503c1f3013e281c8074a0b949a29ac4178a66940f27fc0f9818b21fd27fe0f980a3227d24e649c848893f707cc051913f03e6027c8078191232127de203837e93e71e143cf49e58f0a4b324eec075262527663c286a725ad1e8e3c287a2939f02e415090b085c30b84508839b140d0b861ce83b115290826104885b0412273c0f98ef30142424c8c393b713f64dac17089d914d629bc520882105ae299c8cf871b25ad27660f980a121264edc77980a3227e076405c919915be2b6c3098821232e2b5c3e387a30e424672170c1f30142424c04f82e1201d273e0f980a12126027c8078403108e10ac170c2e1138b03247bd420983e6028484980a3227e027c807820903b246644dd80c91ef60b8451b420983e63bcc0509093013e403c2518493093603247bd84f108e646548c9820914ba0b8451b89bb233217cc28d919714b216cc27b852c85c3004400c836906ce022a104c0a3014227740f741f383e608244e789d9138a0b8453589dd93762e8451b49c5938a08241e989dd085127164ec89cf041227144ee89fb14ba08444ff49dd90a208224e2c9d903e6128c24989c5146527664e7820903e627641708a6b0c2e27ea4ecc9cf0412214c4fd842926d60f441dd8a4127c228fc1508a48939f27640fd89ce93b34f2410481f313ba276430b936a93bb26ec4ee83d3107a10a24eec2071701276610481f3263e2b6c9f0861708520f3c1dc8ab305422c424e7c20903e628cc10393e11446214c214936b07a20eec5058a07054228424ddc4a3093617ac9cd85e485c307cc05180a103de0b82104c1f3139e0824599821b170126869b689ba92ff26b44bf484181422102104c20913422e844e789e5276e27cc05180a1094607bc24d85e5027607b420389c927c21c744ec8b25160a083c9dd8a2307b64d5a4ecc9a10946028c05081ef0412126c4e785e5027627245d0821b042e084455e8b2f13ba28549d9815d0a9a27624f9c20913422e844e789e510924eda4f2c81f13d2145a4e7c9cf03e627944f9821513ed27ce4f289cf1342028c05081ef174208244f98617276d27ce40f89e9042a4e524f4c785253527964d080a3014204bc0f6833f139e) (q (ReplayFast.packedGroup 6 0x24a2a3cc2d7250d51de9548488a5374a6c0465475924e22ba961c503258551ce44180a8a8e304ec29952d388724b4c2b0546f8ade512c2fb9289278d51b626588f4a8d706142b881d30b9a256c4ae88ad124e05a40038446a8d30d8c18b54678a0e50e497c8438a83f507c0545465913a255aa31c4050701518616e82df068d517e285941ca8bb07a40f58346a8b713f498953f18bee4fc2a2cc2d5256d515e0da945581c205f2a29c4a702fa1eec1c054518ae616caa27c2450059513619681f0a897074c2b88168a8931adc152544780ca019c1a352c1898e4b029ccc1e32731511620487b90701510e0ab8876a883007412e543f91de231c14654398a0e50e2a1ec2ad054950ee06e80f6a873050c07b54378d661b3294ec6b901464a72a1ac36302bd2c8626d8b20a86717d42ca5431808a02baa17c8d910cd50b626082c7009a02d2a15c897115d502e3b5940aa843146ca1054298cbe3962a13c23f0059509608c87770235508e1b09316a843131c32f8444a83f4ea421d541d8d7a1aec3a6541b85624eeaa0cc92712a1505e28d8446a7771adc11093baa82b4e5c3a686bd094d504e19e82e6a8231a0c61a540f925e256aa06c7470a5d4fa626393e8a8170d944f94123804e096a08ec12300260472a04c5810e994db63f787dd272e4db43a65407880a245244dc8d911354fee25593faa80b137495b54038a1203daa00c50708714ffe22f93fd8c7a10ea9fdc50908714fe620487b910394fde311866ca7eb13dc29753f3916212229f8c5690b2d4f462b493d0a7df111c9f6d3eb08714fa631e845f27d14fae4918916a7d310ec32f8917124611229f3c5cd0d1f257c494468b8d1e08c434547fb8ede1fea9eed3dd27c52bee32082210da22bec15253c580824f129f2c80f0bc94f8e06e818f02d14f8609a813900594a1e05d928705494f765ce938ca7b7006c04653d784420a929e9c66708a54f462f98596a53b137c94e53cf80c600b2435c6b5044221ac49c53c9a77e0a929e3c94d0b2d4f1636692db27194f0e44e8984a77f236c49c53bb85ae0a929dcc8fd12194ece2b48938a763140c21c53ad844600b29d3c1a5007202a29c6c509087d4d9e2b788f4a68b15bc98fc0dd02d94b0632f8448a573112493fc6f724db258c495526b81c205e28b2c4e316652c8633392d09633141c21f4b1589ba01a406049ff85e64c7a4dec12f02bd26ce10d8b189307025c4c149b180724e9a062c4e3018926b63ab9344935714ec9b349a389be2c824cdc7832719266604d93be932f1e044ff48a78316229a4c9c77725810a7e3c3829e931b156c95c42a3813a0a8a154c09d0551261e3c0926a8cc71e0433146658f021992330c7810cc10aae04e82aa854f027415345258f06149228fc7830a3d25c63c1927e8f2b1df43ca47998efa1e623c9c77d0f251e5e3be87968a431e0c290480b8efe202a403c77f100d20363bf880c90131dfc40441678136059a0b6c09b02d905ae04d816a82d3026c0b442fd85da0bf217fc2ed05fd0c0e17683028177026405d496b87d249b2054c097015124561798b14921313848b24905922a2412467c915119d22a648a88a89123245444848f1934623c2435c90910d5236e48488da918b242446248b5921222d244ec909113922264848888925f26b4497494592d6251245bc96b116d25be4c98970911f264c44749599366265a4a5c9b3136124ee4d9896e91fb26cc47e48dd937a237249bc98d129521864cd8860924f266c49344f5935613d247ac9ab11e9217e4d5885e926b26ac4c3493393562562396c9990e5913d649d84f4891324d4244493192661222497c931091123de49b848891eb24bc244432991ee0ca2479c8f5065123c6479832890cb23c4194400d90ca0032435c86b0019219e433800c90c32184006485f90be00329c9c46d0c7200dc431c4ad10c507de3c281f693b3215c4ec42738f1209ca9c3c789272527de27e89f685cf1e1c173532b86de4e1a992c78926494ba63c4932aa5af1e1c97448018146200295ac78525694b163c292d6a5631e14962417b814605ea0bbc0a302ed05f6051817c82ff028c0bf528188da4ac222cc42f08b1114e2178452817f028405f424f8142093a063c0a1018d20563c3881497b30d5c5ec438785e60e1a1c2c2f3070920763c3881c902f1e1c40b4179814605e227fc43109fd02ce04f80b2816b027c05a40ad813e02b23d0c7850f411e763c2879c8f371e143cd481b8f0e206a074c2f701d10c5e17883168cdf1e2433752738f1249ca339c7890ce519ae3c4866aa4e31e24938466d8f1219b2338c7890ce1115621784548c5f10cc317422985ea08a2060c0a1018149be05092808163027c05840af813e02ba526c78b24dd14b63c5852c8a6b1e2c29a452f8f1614ba299c78b0a65030e27180c28e7f1cfc5264ab789ae2ada9bec84926f94bc61f693ce8d4b1a949784e918efa3a424afc98d12bd4e9e04b818b01ba4ec40544873923221ca9cbc577272d263e28d8489088e24c44d6892492c7258c4c753a3812e1ad415c8982a533201437c487780be01841a34095921221da049c093001e0252242c7cd0b35120e194872d253223c2130c4850902120a12cc261002a0962061c0a100ce0b7406153a18eda1ffa9cdc35f06d204629ccc1df068d4e5e2ba874ca72b) (ReplayFast.packedGroup 6 0xa441118256ab67037c0aa811eab63192c323874cab5f0d6403a8284ab5b0bbc1f988f8ab5709a4331c61d0cc52c96051858306fa2c92ad4c46b2761569e35a9392861b096c12c8225061a1d3247bc09b0d6a0adc1ba848911ee22c446c816d0016542a953c043254e247c46c85ed0c8212b411082b30d6a4a84a8586d105f20dcc3e083e4ab4b130416480b2ab47017494d8ab6ab43119402a851b27ce111aacfc56f031205a2acec1a10bee15a42588484a9974a24959816b0546073ca65559b895e00f421c5599897a128436b85baab2f015422455958c2613c2ac9c43912a61652ac8c3ff05c5563e48f958d8bda1b22ac5c19f26d1562627b9587827614baac2c4bb2a3d281e239808d08aa04cc50345278afe149cac1c0e709fd56064a88d29923610da4b8c2ad01610c861a78d2882a704ac4b8414b82a60c840a5557f86a21e52abec4bb286124ee0dc893aaaf707940bf4d6586ea3592abcc9a90f2d55de2638446a713013c9c4825eaaeb0a1cab9d34f0f2d55c6a708302aadf1a149a84bab85f62eaa241c61d090555b603484dd08a94f4e26d93d2aad704cc9895569867a0cb40af4b25964a05f2a20c00f2881559e9a18302aacb009c12e5563a882022aa58c0472962022aab0c6ab0535549e2649526aabf146c22e8e4aaabb18f4899555b8bba42b6207881aa157556c85586392159556e31e864121cd530625f81c30169357698994c10a5d356e3be835d024e23c2088c111020600b2620c52f13190e961d283ab073237e261ecd5b071e30f41c58c40871f356c1c783951ab94ebe06e803902da4ebc0544d5b987e356c1d08d64aab30ad498591f6aaab5554aabd30b206a0adc814555598124102a9ed53d206d554e15f82b923953586aa98d831ac20e2c6b95553aaa635941cb8d5caaa70e441d18d5aa6170ae49855551825626aa605c1131815553e22192548da704c4096802c8d971b2c23f86d2a53f1c0c96850258fda16da72fd3a90151395e94f823a981b12b421d4c0b8eee0c62604d20d0576476a5fad0250c8241825f8cc09181630345f8854117e930362a485431cbd302e6048e5717de156c72d4c09981a553c60485571815553e2ae85591d15303629f85450a8e3032aa6c86f0e59552e2e08970aa93015c26480baa91f1d5ca4747d58eba0ebc18087d510de26e2aa3c75d0f9d551647d89aeaa87015c0298f9caa8301ac968553f809e046295dcf171e46118c789498da5762634a9f85430a7a39e2a9fce730a9e3a2a4c6c555131a152473846958d2a4ba2a9ed03d0a3640e22dec1e5156d16de2db848f0b7954ee25d80aeaa7304e4097808caa6f060408c5535a552167aa99c17d29ba05e2a98c4d709e154be40285ceaa5b22cc46c82a6aa5724cc48b4a0b896a282c05455298a36549e02b8446a68b4d1407d83970b3954963e6859ca7c715bc9f155238a0a4f42a90c9530b39547e23984f0aa3b012c9419511037a0b32a8dc8b512ad546643c80a8aa2f10e44a98596aa2b0604a88551389824b82a88c4bb25c1543e0ab950d860e0462a85c6b50551542602a8446922b003c00d8579037205f440080b50b72101c1e28914aa0f00dc2359400aa0b095c12d869d13294ac635692b0aa071d4c3c855018e0653fe13d866ca9fb01ec344855d26a11cae3d685d925ad183e0a8860f115225b228fc129069e053444f88a125fe239428f872b060120262ec92d70e8629323d8c02d142a09d41a347af8f5e1ec425343f987f22022a7dc677130d53e6007801d04bd53de23a8063164153d63ab8796a9e71eac9ea54f18eb6164c3e8540580d25012a77c7a7101153b641c840d0e0e0b9a9adc7550aaa05349ad8794a9d70fbc20c54e98e621cd42ec852f067a2062a73c7011035398e38288169cc314ec4b848e787b2239a695c54d0f2934a6078814c9a4f39846958d290cee349a730ce630d0a19fc7304e639cca19ec73154e58f5a206256dc56915b524ae2b984df094d1a3634688691255538e207881c93f712644fd85e5081e205aa70c8cd11d15206a40926a91930a1c4648642a9bf05f42dd94dd880e245249dc5790b69232649d88c8a9b712842da54d9809606fc05a54d78afe53560d8926aa9a715e40be53e589be4f92a68c489255216528fec2bf23f9533e9e8856928ed53363a386c2a9970b5459954c9828a03da435c0dd0ade21aa462c8c5130908de1108236a98f13842f354c592fe1b32a61c04311a24a9aa60c4d925a152fe2bf81f4a54f12b49534a6b83ca29aaa52c775294952f61c087bb094d52eea0785cca973140c22e949287071ecc1c154b7a53e08daa5ac02d020a097a9b4c0370956140c2359369258552ce0f480c0a963006c08f549b915a234ca4d8168a95f138406054ad8086190421f54ab8d6a23d2a54c9271261529e02581b1015d52961299316a9472a642058b60a94313840f58a988a5714ac503549f8d6a0a92a4ec1c9015d524e25594930871525e0229496a937002c1525499897e525e0dc80aea92b12ac28493fb2927254c9f854918f8e180c2cf548f86a21e4aa46c63910c5522e06e80412872519c449847d251205a2a44c4ad08712ed64028bb4a90f16e42da876f0f5e1d32a42c0dd2895520e3dc84098812205aa40c40702f94fee02093faa8ff13840f28a98a8fb252c3e7547b926e)))) (q (q (ReplayFast.packedGroup 6 0x6d455e53ad8af206ec2dd53a3833652529c7c2c901614a6e02e8ab7253657124ffc4b70c2627fa9c0c5fb0a3613142e653738a0e52b29aacab7251a5712945c04925154d0e1b889f2a66f24644c453318cbe25ea994c56f258712ac961530789a21152978d35f11fd4afe32f82d71bb1281e022806309a2281a958c8c111a947f628193d0a39704040165189894e2c362188b0ca28306e42bc84bb013e135ca9d8013002e20040f19452a12b060ca425091836229aa815c18328752e4e3b4879a971f15a426288f49717177440c493b897e24ea5bbd4b7087502d602580b496d313dc2964b418ad251b2594c03905725232584c3c5280d2bbe4e49343291d2b3e26080b4955303840bb4a85885e01b49d64a61898a505a388c13302b91c363868711094d289e3d487d08f9f1d643e74a11a57e45024f6c777022651a24eec7530d0a273e1ad87928f9f1b1c3d4839b0f9d052e03a814a92970fd4b0a4841a1e6064c7f147d580f60a3238bc7692561008e133828680431d74180401180461c8c0108011171500860118021171e0824594882f0e2d0086010802301421b9c55487d5165221449db87210e3258ac1729617159e1e3c42047d58dce2aa44e787178e464eda010c023142227745c580210dce2e3c38b8b29105e4eda38bc6e70411008636284a30926207c3f58b8f0e2e008459483cf10b60f2451385b916ee2bbc99b859106a21f52010c0a105ca2b3c5c7875107120d5c1f5841700422434513894b07861f3c3d48b0893bb28441c480230d8a004440f87eb171e215c42a883f16522ddc5c9821b07de1e9c010841b144e24341ea894b2a8e2bba008c01100331aa496740118022006454289dd0116425404749dd80460284390871917ce0b944f689dd159d284601184a509261bac3f587f114222e2c390879a94232aa401184a509261bac3f593b7013e02844e78b2907a60eec5138b09014e40a4b1582a10e2a58ba4e7c0a1106620a45bb8b9311da4d5493e8b09159e273c53049c98eae0bfa2a5c771262d0efe426836b13d1008e983809f077e008c1678b411652028c05081f3232a403c89f909301923dec14b854b16ee272453092f103b24ca430b9198939307cc50889c90c2e2b3c1f593288047008c0088b6896830efc011801116822da6b148aa896830efcb1980a127022b3c04f933116120b44577809f00460044554825f05420e4c8e591fd20550efe0508361077e2ca49c08acf168242445308b538802108a5a0c3cd079658b21dfc09f077e2aa412382ce877f0efc513836126e6027c053900e877f0d849b991890712581c1df83d916122e3c5b4830f0216045c4f68b530aaa154c5c58b410d5a582a5b4c7a907d2060404f8b6913da0d5420a890b11f60ddc807919d274643fa5b4c09f0146071c1b0960702b60574044813316822da429f853916ee16ac5a95373840a08541078a6113da289c09791a7821605728c4c0a3013e580c55491a72312085410789ed144e4c5608581c4a34f0e9c1c68b8f271e2c228c4c09f2022469c15c9188a60f4c5498350958d4e2f9a848d601161202e484881ff03f64dcc4f6509181460284848909506ea41fab1fc0b903f6059483f5373944e042c9b9501b8566406a2a5c54b168202244f6855b0a9e58fa2a5c5570a9658fe5c5907316a555fe3ab957eac7b1d943cd563b8f524f52b1cc40d103558de41296358f4e202ab19c3d104114c1e55480230022096c9835631880a0e1a994d6330456027c011801115de0d2cb18825f05a20e2420a932905fd58ce04f9307059e2aa2b18c74f0eae4b245c5562f85ca2b3a98ac09f059e0b44011801104ba4c541ea962d8042289ab15c09f207e4edc3c79038ac53097c9835627807a5232435c03f10d558963d383ef11c6239443793cb121a26e440584190bee1f42b11d2b325120a9c1518487001605b2991d323029558864a5899eac3f1c7c4f94a2b8cfe28aab03c09f2c0e40e2b0ec40d29c9586e3d5880aa2d7075c8b556198eee4bdab0bd1ef056a4812b0ac7ab0b8a202ab09c471164158463b5960aac1f1004213560d86ca0c5ab05c3650f4158261b2876b262d581e05090bd2c0b032c8ca5603813e091c165534d8eee045c9a65169a2d2450c0c991b2a2d306140cf9168ac030ed49984b81970206140c59104970343dc0cb914296bb2d745c08593169d57fe277808eabfb57f484c81d321ad57f60ec81d1236957ee15c95f9896a02a25aed5f90b1e16445ae55f9943a16345194a598b82171452c55f7885e10c4ab5529b8816023404795392536055c1378346abeb1da468c55f397ce4b3c04955f186820b8aaf7c9e517ce022aaf6c3cf085157ae0e195e08fe71fcc3a655e98ae6134c30985eaabc30134af055e7809a0b0c05855e5809a54eaa65c56f06ea56fc00594caabc7127c38955e1858602d2aefc1cf166557761b18312abb7018c04755d980ae4b021d9c16704020ecaaebc5050ac1575634f842caba7127c01655d1a84a143c08d5301801e4c0200ec01d0cae4b42ae7c4c72b2d49fe263927f2b2d264637b88db1321573626884732b97018c96855c98f1e394aae3c56f03a205aaae2c05d24dd570e0229282916722ccae0c8d9055156fe1ba819502d9525e25f9496ab7b0d8418955bb8616095aadcc069164156de0d98a6aab6b) (ReplayFast.packedGroup 6 0x122624492a90b3953463e386b3095e025c2fa8569168253444be84352e555cc62aa8796ae5f1f1c364572d8c8218e48ec572b8d661b22b32c03d095e5992b79c6392de55ca63e096e6ae4f1acc9c957258a3652122c5c097123e245c49085ed11ea220c368858b01515c8e23a95da9cbf00f4257943b0352397ab90d3eb2911588e1ba81912c4654627d9cfbd08ba3eca7d8cfbb08ba3ec2b8fc03d0b6616e4280818127555c768828503220d5c6e2bc81bb0b715c66023929aacef0c2cb3b5681836a5a02a28c4b70c265142b8bc18b2dfa5462b8ac5fb2d315c4e1ba9622849f15fc1275711836a29aab87c63d23c540960e09024a55f1acc95753318c724cc2b0dc4af007a18e4b0d5331895e00f422f9330aa4b14242b49524ad8b037cb62565b898a596ab86c05d25150896219822500595536aa682fea8970614a25570b8d6a1b42b84c35f068d4c0e15f9302ae0f18f45bb570592324a92b81c2b923d94f762b793dcae0301a426e92d12dff501413d928cadfb132cb2d540180825002b7dc145031e03dab7cc0e30a1d5bdea2285eaaa375bc4a8d93e2ad530514b5456f5a7f6254cb7856f38d6a218ab78c56f0a12063c2cb56ef85aa530aa55d22f242a197c919496f813a52aa321c96f0c8520f641e82e6addb27dc22c56eb84de0a62b74c3ff08492cbe0c3814105f62cbab73c4ad08764b6c36856e580aa2982b71c6b316815b86456944aadbf1acc26388f4adbb1acc263892eab5312acad456db8a0e40aab6cc56f26d15b5e9fd92f92d195b5642d8428ada7070c05954cb832a532ab68c2d52d9f5a4c7c856cd8a365af2b65d3fb0a12066ca9ad53512395b26a4c8f72ad8f1eec1c251b38a12141c8d956c581c207c2963c9f70242046c1b192c6a8db0274a3656c3a59a3d7aa2ac6b30d9d185630a85b2932f06c4a2a497592b225d44cb54c3a9865a4ab60c1e516295afe04d96be8613055c18456bf8ae2503c2e656bd82865aa2b5dc0dd0306519ab5cc3d504b9567e00192892b3d57c619e95f0ad6f19045bb56b588020f3c211517f8c8218e48bf4afb8d6a2beab59c3a315dd54b6a968166ad634d3c3c956af85e20bd412e56ad8d6a1acc8fc56ab8a06524ab54c0410a0e4b4ab53c1c305994ff602193fcad4b0bc417a87370e92193412e56a3808e055406f811aad430cec0f8569f852a0a441a3569d8a1a1d32b4dc1b302f95a6628d85ccaa7f04bc1a34309861254fab4bc92325815a560e085b4ad271ad415993d6ad231acc431568f8ade065447b530d880a0b8a0f4c04900ba07a4986567f80920a54b3f530da61a0d1aaccc4dd2b315a360c4803702820374a01564d89c20794b26817ead1315bcb44568b809a5262b44c1890b2d5a1e4a6959ca78f2e3c2b485f7033614249e35685897e5a0e0dc96818af216eab3fc30904ad59f60a088aba12a060c06e88aaacf717b436845cd83a615c42e65679813615c49f9909490cb23f44325675833659d2b3bc0e1036654fab3ac50927e159ce2bc817aa97715a42fb94baacb7026cb2d56338afe58ca946cb15251a5012b38c2d5280959be0dd817aa8af06dc0f8544f83622aa28a2c57928ad43e6050805d00922852878c05d00d211e2453c8a721e2065c0d29144a1e3229c87890f884ab0954a2741238026048ab36c2f105ea097ab35c1cd2c66072ab34c4af007a064cb3492ab015152ce03294b2acd315bc0c9859a849f0794127801b02fd56663c4878b00d211628d1c4bd2b321baa0d1c1a30352069488041a3a346068c883566789ee143ab32c1a30a0e4eae9d580a8973b4fec5ce93e2acc74fec9d493a6acc318f41108b76acbf47040d2910aa8930884a245415897a5052b2ec4c72a11462e8bf82b12315596e2b888f4a8db15a435b946cacb319ecacb565780aa56eab2ac57103a605aab29c2f705e605f2b28c135025e54fa89dd17d032644eab27c4e103ca0302b26c01b0181592e07081b3009e0c2c09056498b065022b23c48f2c8b128437556438f1e159293fc65f24fd590600b802b04ad58de98985eeac6703840bf562f8916126437553178eea4c5ab16c7310e82194ab15c78b02760d1ab14c3df02e20f9ab12c35f2c1d4a662659298ac37117c21d5617825e0572294c1370a512dde0218b76ab43208cb1253dd80824f72a33c04128cd2bee1598afaa8d71314a3553c589624f129b3c09b26cd245626295a0874b12fc48a438f874a0e3a9d7c18b275d4d6e1ae935aa7d3010c9f45439808250e2a37c18928dd522e0c1948aa6e712b49b951fd895647f2577c35115dd56fe2b795beab8f0624ae34b5d83022d72a94c4c92a5156a601b95a8aa9714dcaa5555987125562a87c0472a1d554e16095529a571d5469553ff80864ffa9c6c041271926b617689aca71f13049c755b3808e56ca4e4c351139156d602495b4ac2b0fbcb1b560b87ea586aac2c4d12b0956ae33d95aaac0712ec05954ad895a52b2a7ac35129e953ce1fa94f2a74f12cc9d349978cf6265aa6cc4bf29b157ae25f95eaa69b0f2c9a6484b909607da605c3631815239e3b888e6ac0304cc5ac49f78f1627da995c7672655574635b82a8ab77117c9605547825e07d2a5bc3ff05d1525614b8092a90b15a42e64529826614a4ae8543b8a061174acd54178eea19329e8c04f2b75003644c800c957b)) (q (ReplayFast.packedGroup 6 0x1d241a34f4188ba40da739c34d2fdd39c67388f411c96155c7394f418a7e15047294e798a0e140c88d4e719ce239342a28e789e7b5fa41714ee38a0e140c7f54ec79dc63d0c79e8ec71e8218e47da580f8e8e2932c06c40b05d1602e205962a9c7f20844138e3eaf1748842849118aceb00f4b3a4bf5a04e2fd2b3ad78b0151409e31c863d204d54062559674a81b55b403484d725a22c54937813b281a5402c04c579036a16d2385c70b04f619b2a95c51b0be650eca959484ad37160cb4d580794c21a3c9c05527aa4e4eb2c02c2c929815a563099694b00706dc4845801837a4b82bffd64f03ca593403397fda61a2ccaacac4d32b295fee3b487a0aff307942f557f7808a4e3abfacb152a62176cab645318c2615cca5980a12b8a1c1c37f85e50a6224aabf9c6130ae61fd40e085b8afe306dcaf0575f84ee18ac337552783820384baf9144a7cf133428d93e72a4d55e6093855d2b5a55e2b59c82f2d651c461b48710afdf0bfca70828aafdb0d3c0788302afaf1a7495a49758f0218744ba56558a22038418480a30e7a5f5c965804910ee59540898155068e5a7c111825d005a1dcc58656558a22038496594252cee143c27c96548e7b1cbc39e4c3d819e46421c7cc3d071e5fb4631838d18c95fb61cf839318d55fae15d82b123d504c6097813101815fa695b840b0181597ebf4965f20315fa6bf49057032e44e2bf4c19b033e3fbabf3c7ab06ed236e27e813701d122d63b489f282db22d446d816cafcb017419b833521f20b8c24a92b6afc701a426e92d0afc3144c2d957df85063aaabeec2d71e115f6e15a8f08afb31ae425e892aaee718f478156539e060ac478455a18eba4b66ad082fe8c930b1432492d8a97f088401f9772a79f0cd419c82f305ee05dca5f965285eb0bd417b842f279d59362bf964cafaf1cdc3a5850e990332041cb8c6aafa706ecbe957d585922b3abe9c5792ca55f4608d836302415cee15a973aad3703841be969aaf570684bd557cf8a02592a9d4c4b505824ea2a66c74329995f369fa85ba8cdb18a433657cba9c20bfabe4d73f255e0004b4b897caf8f15044d657c5892e16eab2ac38102f94fce1ba857127e65952483c221013a241ab9ad73508715d0e0f29742af8720145fc57c1a88a17babc5d78b10f95efe46c949ea98f15fc0f294c6ae3712f4b8d46158ae61852bc9c1d3212a15c4bc957bd8f824eb25ebd47117ad5eee263851b2dca2014bd7c92912be172a483c0dd06ea218446a979887670abcbd740f585f603741ba979911aa235c44b88b1120e0ecc07a57b988c218f432f82830d195ede2bf81e502f15ed606e800caf670794b1957b181c25a6abd7c3752f315eb64be86cca8e751cc4c2573789625cdaae7d28127d6595a346c68d2b9d21ae258809d10d50a1e1ad8286af571f342cf57a98c4a1b0abd3d41d2eb55e960008a60aea700e4ba957a3834a4e9c9559522af43131c40285f90a361742bc6c5fb2f194d9e9b3894caf3f022c1979616a843118ca1049918d6e2644a24579d952608cc555579b8e861fe207ac03f03320bec07a4133826614cabccc2212ba122ce2b8818d06ea088435b82af11664c7abb9c2fb047116262c484368b9b146c0e985cd0ae2061c4ad895d115a249cbb98168ae8326244c58919124e10ec00092c0a7230adcba04167a722059a931c63d24c552ce27094b2af2f5e5c826846920915e5e22f845d20a55e561598862af2722b44ad85ceaf231cec114578f8a3652eabc6c51b2d7d5e2e48d843eaf1317ecb664db39b66340433f8db49caf4ff431e8e56aec7067cbb1513b833e44eab8ec3751ad946ce8d9971caf0f04bc0f8571b8fea5c6a4c1c6b3032e260a3f9c7ed2e351f863f087f2a63b1ce498e57858ff2302639986c28553554c604416b82ce05ac005848705515e0e97687470a255e06a5f817ca5df4bbc6da577f80ea2fdabbec5ff2c855dee3c7860525a95de6277898caeef249c46a530780c611cc983577586820cbc0ae5773800e2982bb8c0e70a255dbe3d88279068d5d9ebb39400aedb05142838becaed7209463e4265845a0992bb4c00702cd3a3e2aa854f1b5905b60b6800b0551232628d85f9100a3a3a30fc4a10b750996132861f11915d9e9f59528aecb1f2c2cf535d8c264d72bb1c18522e55d868e1819322915d7e1e08120a403480415891e4aebb11d422a575b8fea12f4375473d8e7a143aa97c4cf0ae20764a9751a38fea468aa21c047011e510c049575986e20572babd40b13e61d9c12e5755880e07d2ba9c19701515d460d9926aae9f0d14199815cae9b0bc417a8256abb711ccaed574b83a25d027ccc6b51f3108de1418236ae9327a44f987690b755d1e55e914529ba5a02b84c2f12e115d16110950aae871384599574186ea542c0058166ae7f1acca46573d8b0a129ab9dd46d03525462abad72d2d214ea63e49454a4a70d6caba4fb788d611747db4fb39f6611ac2309252a4bf1904b734fb19f6211ac2309250a4b70cec33951e78c8218e48f35259a4b23f1422e8fb8a4b311ac92c4fb5895e4e9c9d4938c9f5f3ebc234845f24a13ebe92f845d24b53e3e7c78fb508d2117c7d74fb59f1e3efc22e8fb49f1f11b4235846124a93e367c7845d1f195ce626688f4a9a3132ca6857378f8e5152b9ac91d113203f2b99c1f71b59) (q (ReplayFast.packedGroup 6 0x4494966923509761c648d09801248e567490846ef896a5b7216ec72108f108ee26284410b7e03148928f2f276e3ccc8d080cf01963eac8648047156e571494d805d039e102c22d84772d8a48aca3892430a3617eca95946b246a458c0da81df0476543c16e87b11e86492432f8b6c847746840678fab0196432402e80c5224a011c9db8f33242210a40ce8c7f144208543d881571761031611d8fab018a432406691a08c7f03740c680f6818b03148d0463581ba01040c592fd2b35031631a823b1f56050406292350082135c915850708d618fc8b196db304259f444a81cf040e48f44a48b330ac2184c28c8df88c7f52648a081b928b60134ad2926f23be47ecb7792468477031491a80eb234218d4815949722c648aca4581cf03a208ea261c45d2a5111260e7823b956e4322062c23b018a48f47988f2d208a01142b484ab01d63cbc79991a12536281ca8085f72746432490f894d0132075c266845f278e221449985cf2a92490c378871b249108ee062923d1e623cb482284bb1f5615a4255863f27f6245c48e92a908925bc48b1823b24861c6c8fd946d2491112649188850be254c427890c90986135426880992a8623d4924921f088e112437785c30175031631a80eb018a40ac9fd891d255224dc93489232342066c28484ab2b86281c156921f271611dc915924328ce4b0c0a186010016001c24084870aca112433f86772e0e4f148ef82c7248d4e2e062957d2b8657b426984bb01d640ac9fd891d255246840cd85090956161c02084f1245614442f881432d76387c2cf973522c60e8c0db9210818b46847d584bb09a618fcb6b80cd22c643242bf81e52c9e593459980c504f24c32934c4ab01d6245c9fd902b1f56541c915502b940e487c22e922a9e63116c9d191a09e5b029431a48ab857e59d231ad045008246840cb88ab246a142431a923d292654042b480cb08b648ac4a89369219211a40a197a3112e246c7d5805d248603f49c6928b046a477a31ac8ab246a41148d0902b245611ac234845d1f56490c90f902b08b6134c03184551e623cb4065928b0e4243248ef9247162a16f4bfa82bf0bb618d48b1502b8196033c8648fab156e16f40e78b9d22c522ae82291a1205646848228041271648f49d7922b24d2141c0a188ab22c54ebe25780cb219248ac2fd96bd2d9a146490f84732ad94e2e82291a1260a48ac25796bb22c6032c2de90c8a60b116caca5269a08a49a42bc91a1274a12dc22d80eb276e135cae295a32456005c22e84a7243e1bfcb805269a08a479e8d0902b819e3eaa435c14320551f0e02b886a8c7f11ac915463581ba15bc28481a50072123c24584b3274e59d49d789b110f221f443f863f0c8218d40e788972552179c07b80fb0b3a14641cb834f0f8613d4aa640b589820b2405a4e57819e411211dce57248e130496e823b0506477a72bc46d095a4a0472b891d05064aa48ef804d293248d4af281b1036e449490891a127460334284923d21925eac270857f03ca59342f896f69caf12ec11dc23b23be4b7402697f1248e02c4a4c9211095a4a0431c82ad246a247c8fd87cd0bda5c2a11dd4a7224a00dc23691e7016602bc1568013047656948fd9247044212b4b5b423b855a18f490882fb0476395c46184ab123e48d421e857910021404a6f51e7806e06040dc81b7246a48448d084ab0a120bec0a097349bf74b348924df98bce17a42be981085bb0b749cc4da38d0a08ccb594b8584ce01e4146454b86c2152a5b9d1e724d1107e137980a88370bc41b08346863b107c18e841a88af0d2c22b94ea87572dcc1c983ad075631e25b9cb7318c60ec46fd4b7387360e646344b65875a0e6c6fc4a6f999a36f42e48da694bb1d5c9c5948e882f105c9b0948e94b329645c28b650b92297252cca5916e6170c5374ccba61e4c12664ccc91b46332c2e48db09993610c66485c119a1610e2e185c51b5161061c683a7073e37eac1fc32f0682057ac12c2a9206944a60cf81972251546e255951aaab35564c124e3f905238fab3ac4af2ce95f2622f97c8af4712ccbd156f189565bc2b7ac4ab2de959f6019967ca7bb12ac9ee548181c25202bf6c7632fd95f9e1fa97e6ab2b12dcaca570d88ee5c32a2dc00f29314e36255938c925f04ec4974137826e516a4ffc57313fd514e0519452a79302749e4430dad5e0c32a5ac04f2969521e2509486b07b1adca549656b0771ed42535839aab658e459956e588ca5b92c1bd5cd008a1a6caed583588e65c62c19c1d12b3f180428184ab0ade4b0ca8b959f12995376a6e8ab6b0630384a409654b05f1314a95582d83a2522aa14c4632851575e2f995d6a49f18f4320924eb057184cc14d64f0391609e30b9208b04b4c2c9065823852e5c8ac10c46b291553760e7948a81cf15e407394dd02f9039e268806b0036039c2978454a9bb13440359821096e5372c10c06b2ada115400d9755100153762bc93f513ee16eca6e880080d701ac072845502762002a11c4532a824fd24bfc23f284524be2ed93f48b1318e435984ad12fe246449785892e55607e3e387cd242160760c0957ca7b7004c9ed581b9b0e364429d8d88b0331f1cb3443dd87ba0f9c3d98386b02f502c08c526dabb249b4c0ac65f0d66131c37b5813a19a117c86c56b9ad72096ac08c707081a205a7a1d27304f6) (ReplayFast.packedGroup 6 0x245490f9202922b48142b485f726d207ec48a521f88b611c4902920b006e033c90f93a3206a0604a889114a9ab03348c854bd8e42015c90594bd206a4b74ae191cf055a47acadd9777277552f6905805708be4b0449289192b36586c9068e95240e140c9024c3d9e223c3c61e8f9b129e5c62a47d141259a2c548a99115039e522c902524f819a42e274ace952172032c8c84e95888212e47888f0f0142135c39095c524164814a14865f0ae6184c8c88723264a1f7490894510c0a1e3c5c98e94917f4b3488a8f9b240a141c2308037097e110445f920909a65654309857308f21c8438d8725241a483ca4489171246597428c85e50bce103c40b82e70e861cc4bf048bf9f36118401b96e5117e2494905891929121c8490648bf9f3622fc906867523d6523c02691cf053610b4166924f05060acc680548f88ce0154a4c91532322074c2b89807240922fe8f5948f058e473c45f82ad292718f411b48bf917e248cb729204a91f523ca6c9115096e249445680b30372464484a9152a91f595ca3ec719241d51ce257843aa853482490192050a36253c3908ab72b8a482ca38932528513cc67988f9aa83b12bc01e9209283a481c073920b0c7251cc43e891b087611a490254798af23cbaa39d191095e3c447879473222a60d406590b8a8e74c2cba940e7a322482423984d100c6115428c95cd0cb253dc392920f2422132c35988050bfa5afc37a91531312039c43d818101524a2caa9541d895e00f404b8473232251cca0e920b10f253dcb71920e929f11cc4a75473807a067c90f9204a83b067c7888f0f0152032caa990b900924a6a94ac639095a25f448b961b206a570c156929523d505a60f984d31e223c3c9018ab70b7a073c8a9948b222a5074acf8169240e245c9668573206a586cacd920d0a021f74a28541d83020614abe903482d324d494485bd22a6571416a8ab7039e134c901959f240e14c490784c72582197c00386f7090e05a24a7d203240a116c904851b098a253c25484b70976481c81a85f30ad2140ca95803d25a6545c0fc9190929f48249018477129e2494a39941c929f482423b920b240648144a7891928f240d4abe818123fa481c0dc919122a6479e2fd91e6a8f3481490192090a36116c257943b2b3650049038501222a46442fd946b2e8e454aa39d20908ee482c902845b28f240d4a3989251232586c38c920ca8f31c7490885f9232255f40c091e722a6525ca53920727464452a39d4730e325562a39d20508b629848f5800108ee482c38c96f324195076902920324165084907454b848e152a136c26d00594fce3da8814a34707048d153c78a0617fca8b53b78a3617e42af48ab8c8222aa9dac4ab28d94ebe01e81a9283d4e9601e84b528e64aba951c0a109c64a8a9c5c49129b545ae58a80c100ca14ca8a1d5fd228645ac841528f9226103c0f781f5268204d40be52698e621d0c9708512a4bf16bc1e987fca4931d5ca479247a8fa267a921d1d5245e0a0c7d0523daa524fac95252358d6e51e22e6c4c50b99487e23496aaa3f70b5c93651e78ae2074c23184c52d32601c4ad80072dc1477e217847899b3336405c8dd0a38f176ca384237806a08da8bfd17f1e66471a8d0c4ab0a0656042cf4adf895a4a948c4891d090e2b7a8c4c04324bd11463988450a2c700ac11487470e8218b4b9e51258e8e1ccc28750c9825e40ae2ee81f09f57135c947926e9e5f10bc7974f438d0a166a799c6390c7a4602797c4d1094d11463a08654827b27dc0168451027a14ca796c2770c5608a272bc6870b3708cc8ec40b5837a02d2224c16d130908ee0628e571f550316224845b176208ec91e91a1018a17c426984bb09e10316224845b018a44945d8804b1e5e3cccabe95c32536060415690c92456166c923872108d2490a2cdc0c5224a2ec425d94a722c6112422d823b247a565491a856f3002484425887cd0b3625544a688d925125d2c8fd495782da255a378c57f29aa265c0f397f1297911263789235018a44945d891a11e5a06040d891631cae3eac91598330892567a798c1cf156d395e3789235018a44945d88f2d0362458c2b781811cae4682796c0c5224a54445d84e57a6d248aa6fdc2832cc11bc63788bb1a08a12bc11d923d018a449479793b71e66134c5d892350ae6184c25b8e571bf63eac023983525360174ae2845b08ee5fa4a5985310e4e1f74a2885b92e3e142c286810d16b20ab4a0e93270bca1bacb4f962d30211f763ee86d70fde46226fdcdfb20892ec65d88e57a76a43225d8cbb1243e411406291251e5e3cccc1a91e697634ed48649045176208ec91e922b2876247495491a1019e4b0c7d5856f0b7a458a5d8c19f234108ee9158bb1246a15a42df80c5224a468430d823b1f56562c9b49515208908ee11d921f018a44947978f33306a561486480cb208937ee06791a097632ec48d04c7f957a45140da806b2ea92ec6062912518fe3ccc79780c5224a2ec40678fab2e324e925d8c23b243e11cc7d58e570de303146fd423b97620314892823b208a468425d86f12492012c26280af294e60040c091632422026c8fd86b727e537e60b6893898ff4b348224bb1847641140629125259a12ac91a46f1818a449411d9045234212ec378895b098a4b34a53923522c617dcb4c922a8de3253c11d9045018a))))) (q (q (q (ReplayFast.packedGroup 6 0x4592245c48b2f8945960c09171080226c44f684291d3a2aa48d29165142145268b9920d034206548a44e939d26163c2c88e809d2739d42c98e92a2e748348e1818722e50c461888101021e0bc41388225093a127cafb84fea34b0604a888e9ca323122c24785eaa2e30d8c211516786c60ffc211516590a216da8a9c2b52c45445620081f084f30ffc13c970881d30d8c08080e8943b28bc50e9606a1730e6c62350b3904e32da653cca3194a20846534a23941a099c5024a1d943a153451150ab81720a8485950918446096a81ac48d093a16d2813c10102b93e6e13392529e6b099c143835b0eaa55ca30fc4910c3d3cce6268c3b184a15449ba4f31988a31bc1cd8c9882a717240a94c8f991e20846454c29983a02e462d43bf93e60efc42c85b697ef3cc41cd8c7718a62fdc6144f31984a30ec6268bf784ce2fda642cc83191a16346424f119e2246948b3818924993c467889147032a4702788c1a1030e45c2588cc8d18da0e6c6214a33880205da1ccc5e911be4822170c2e115662c441cc8a32985730ac33e8689186530ae615867f1911343e709867f1a1d13fe27f87bf0e993bd636f864c9d931e1c201970883db0204227806f22ca19c20bbc17703d932be6458c350d0232ba74ec36302b9352e08592769a8b35146148c37073630926a2c5e926ae33241d883991a29350e61586851915349e6a18d2681d30c5c39a80e885b71bcc16d4d439a8619e434386831a95350e6a1867d0d0235126a1cd430d123a7274ace951b6a34043448d8c9d2b19d48138f33019642aa64ecc4d0cee312a639ccaf0cf630d20bbd78102ed30f66568c730736312260cc2771831306e2c9859116a1306613e827095bf068415e87cd15bd2fde1438751269e1e424d8c36307fa108a4a7c94f1d623b240d08ec2929f253c79a819d1df5253e0cf81a91de9237e46f894f193a1724653494f8b8a170c64f48df983630642e08c22917f18e488f48738f9a069c2848c9886ef311c627858d1889095612a931684e3043c8e5426d84e209b216dc3f105420b6c1bb88fd11bd115622e91fd283229820b4c0330a0a5bea073c2830c7a01f4439843c8157464490280ab240e05a422d8455240622fc81a846b08d212bc01e8f9b2416565439080e7241922fe22a920302d202ac90392cd08d6281c7cd445588ba05a622a90b902d23e6c06790350156481ca4788bf240505a622a90b90156481c0b49035292e4b348a994dd222905a622a90b90156481c25b84d7129e56542398477240614c4905920f02d23a5449192952419253e257845521724824a148c3d0bf6483488a941d2d9a480a22ac0cd1f36537c0559207292e4b348a9982d222902ae05590b908aa116c4a7847308ee480c905920517ee245c49195d9241e1c7422a894f240a180428184ab08ee482c22d80ab217248443c789b1222a537c22a894f09d6481422d80ab217255f4a5381813066454a5fbc503095650ec21b93ff206a18e4ac591ce936350040a192d4929f02aca6d90b8922b12c4a484455815642e4a6d80ab2172545448a920909a6253c901806308aa57340f980ab1362483421784f10c2e174c90884a70f8e1ac437d8727306e1a6c94590352bb660940cf802f141526c690290b90e461c643909211241e482ca6a878f1f3657cc8f582e505ae11a46ed494f815642e44d8894f29aa3e6a4d8d20d122a482426989b109e2185c90887c70b0e1ff421485f1240a12c405590b90a061174b658e551c52032c88a8215206a4b8c5fb49b18156545485c4915815642e4a8a89151f3602ac85c81d70bee13342df80990b0e48144d8920309a2018c27884550c361c7428c87230e4a483ca42920d2416256c23485889363481448a8f9b015642e40eb85f70ad202649c093e7129e256c231920d241612c438d96dd241d253ea5e947c922b493c055c9b1206a55340558915136240d40cf84b324123c44787929b2e3200bc0249115239e1424a8088ab12a2483448d8721087e18f49054915a41224544a78f9a93633c4478789b108b63cc490184611f36011494d4f31a53e5c024d8c4bb015648249d19115294e4b848a9818103a6554a055c4d703e626c481a84bb015613c422d90910302487c8a9856f240a4da4798959ea43f4c34b27509189ae26c481a84bb015613c422d957d25c224247cd91152dae454a055c9b1206a17c4afe80ab2afa544c4848f9b222a454c90f96f4815726c481a95fd25ba473c02192050c2e484425585872a863c447878181015642449b493c71f36116c94d5091936240d425d84d703e615bc848915330564c3600f930cabfb48142818617242212ac2c389b1206a550c15691eb241a0b3435a87c7009a54ec0c08a452921567636e87fcab174b7490655818e0e0b8a986d64f03ca59342bf806716664c3420283810d82129a4d8c19f1362033c7cd8ab70b7a073c8a99553ab3e48124d8c4b31e223c3c22d921f1f362adc94d85bd2e32073c0249153222a473c2b797eb1361487e22d8461243e480aaa6c0cf1f35550e25d80b32506003c0259828aa57185c3934adb8f8e2b6a848c5690ade4824848915296ef18f41418b76a853253c390940d285251f2a8ac4bb29bf032c81a54db819a3e6a94fc06909a24a7ca02521fa40a12ac01b81470c02140c23592d30a320334ab690b8922b) (ReplayFast.packedGroup 6 0x30c605f82938ed61e14042836305e258444f9842102ba057cb848293288502fe1b180bf2c2211dc0af4967a0b20acc81644a5ae5a476a05fc36302be129404283c907960f3405f84ef044d082681090a3019645da05fc081010e082403f836312ce10ac8cb840107fe032c05f90be92cf02141e483cb015a01fc81d461f8c3e0afc900461fa3ca0ae48e64591a46213fe15c91f0894b05ec04283c907960d8c0ae810f061602b466543779d26259a113c377044e13fc6d742278b2616446cc420980fe05ec042836302ba057c08781010112216c1e483cb015a0c3c1858421076a0f3417884a50412187c665837716ba067c0c98227227e5ec4b4d94088c3f40e4807860119960ddc6cc85931b5d13fe2c78d9e841302b481d80ad094a08248ea92310e4a1c7423982270c820afc917866b1b65129625284771e4912963c482551e3a3a4c252863b1e091296768819f1dfd124e25295d2877f128c24e802c80ff30c442d8363186219b4a1a8e9d010a0f2c18783bf0616124c2bc8573222a15dc96b8575149a01fc1e484ff079a05ec23b8ab71996314c30f8c872456450c62d4c878aa215146cb4c738172424a62dccd11042333a629ccc53036450a617cf412071211e02e80c707fe1ec2315d01b2015187e6ce8d91086a36d2249c085079a19b41e584b70b7501fe1b19027186202141e583cd00fe184c25b8a4d09f65f3203fcc3106c601fc19f8619085501fe618866d010a0f2c1e6807f0806211c30984b7268216ea03fc08506c6124c03f44ff808a5302249c30f02b901fe04283cd079619b424994350916187c0bd83c9076a0d8c17884ff086601fc18c810f29b20efc617822708020ffc210862b156e02040318c5319963a52315c433005a18ac389872698a747645019061205e5e5c953422788660bc4b848877044e00b2617c26d0531124e2498c5280ff1d04219874700920c34617807f18a7128c2dd44ffa72e13fa618c08507960f3433685b6985f1234249807f809201fca134a27a66a289c802819f228d19b61b1811302b905ee1b18085079a0f240bd8a19080258bc1ff8b330796216ca058c31286a1c6425c872109de1bac35d866d2b9a30bc625c30b02b930bead2836305324694501903e944f314c99a4a03a336032c861417b810a0f2c1b183cd076a0f246188ec9286a591c6258c2f2c5e280c200817b144e3a74089830b234612e42789163010209c2629c1890326406260ac0671829312e24984a50dd5305619d8343182930ce8df9055030a45ba618c3630676280a617c48d093e1baa60ac0a10f624ada517c0a72a7928ae03380c0944f58bc8c896450bd5286642d842a94071c8c21549ed93da16442c78e1919d6367c6f18e71215527b64f68e151b32378473890ab19cd27b62c98e971c3633b46d78de91d1a26c629d90aa92cf32b464a858d194102161b180850676108a305c16329e50de61f98378889b17141fd963487330e7451342e192ce182a0f6c9a712d21842042c2e10cea58448b28ca301d232bc98a82e103da19d41b1829925ce021403f8089049a08fc12283110d0628c4517802c862328a4008802c848b286450d802c83db31c41708675194632bc98a916522e210048b389ed2daa16dc12291cf185e321c12a81ed017e0c442268c27186e30541cc8c2c889b1a146568c5b183a32541ccc58d017242fa188cc971966307c2c690be84ab09546398caa84ab095461886771865095633f8685195109166518caf262a31c44f696d50b6e0b8433a80e922ca45c4200833f22ce3b244d88363294a3cc412a8a03048a02042728b3300de11341cc8c531a8a19fc63a8cb10736312a122c3630eea0c5c98b824513da0c42501ca2f1456280a227c4952bc509563ba82f125d2188c9fb842f089e112c37d8255094613fa798c77505c219d46518caf262a459461593330e324fda170c2e118e321442144c3d80ba02fa61dc85308512fde649882d192d0b865fb89b11d9245c48b28ca3195e0b84b6a94351d3a30ec1698723085130ee4f6833f04864c5450e831100c610a498a840111be30ec2f492370e3e0b4261dc4012ad604cc27d84d30bd5237e2df813311bd3086038815e85c3328c657931522ca45c420091671d9226c417080ab2daa27b4798875f187616dc6388c210b1a40ec8ac8c3d187e350e1ba91f0987b0ad48f84c2186c631e465b8c21189e30f41508cb30ed640a48fa961f2ab130f62a688271a852fde1b1876b10ae27ca170c0ab194632bc98a9165136230f41b193170eea0c5c12682450852215c1704b118d465842170c429045627b44d89165194632bc98a8f3105c245c419f91671d920d8c6a58bf702be0c4462980810aa22c42629cc7719660e6c6264bf798762fdc6598f9b186d2fde40f8bf69877314c62f839b1875352e3aa875b196532be6a58caea3974d3c8d3c35b04ce0a2a657ccaf097e4b348e550b986b634aa65ac821047532964168823196930866528c210b8a32da638cc7121723292657c363234e057a615cc2b195d469e65191a72af9307e60f80b918b9473e8e786872821473e65586891861472eaee91c1809a02ba8d3c10b0391328e1b191a71945469633a866f1a4d45ce2bc85b29a871e444d0960a990f350c6434ca3936245c4200836315520572617cca319421a146175165adaa)) (q (ReplayFast.packedGroup 6 0x10ac20086e108961d1c31186450c3e122c2dd8b330ae62934229886512ce2384bcb818523152386470914302ca383c29d8e1091c328bc66d48658d1219fc6878ce11bb239444d88e588c3f289c5fb86890cfe187c6878ce102ca3fe2315c36302ba18ac42d839904f202141e483cb076a043c18580ad0c36139c423c57f2f6118ae13c808507923a7418594d91995164623b842c80c30d8c030815e89cf164430f8ff70c5606247fa82b3200d01862778e9d021e02141e483cb06c60f3442d844b015a04040d7839904f20ed4047806100ba3b245198aa9014e3fe427388471a2e345465e882103f6407a423c1650542330466188212065139e6838165197506be1b1815d108e0a4c04283cd1a9a09e41c4866d1a6a0ed468983990b26139c6859309120622dc42d836301d6029c0d78165270632fa423c07f0eea021442386230d263a741858652908f0e6413c80a706c60574273839904f2216c149808507920f2c1da83cd07120d8c08780ad085628dc200900f03f633cc66a8cf519ae33c413382db8f4e0b6a404c0b508591c461b1885b0d2b0cfc21544e786c6216c225439990b60d8c225808507960e6461384e709de315a273c66d010a0f2c62c829318ba0f3462f87510aa21a2442d836309ce30849a844e7879a0f2c62f82631d9232d4630439984f20a4c04283cb076a0f341c48363073232cc63b8c3507e20a8498482671202238416c80b7183e28cc009801b020213bc0478158873309e404283cd076a0f2c149866d10b631bc27384ef07120e6411d44e798de02141e683cb10b630dc65a8c3887330e6463c8c99191a32dc1508d4b1762316a1cccc8f0ea2208464d8c7b18b64bc49844279810a0f2c1e482790cda3114149885b06c6112c1cc84ef18850e66626875507323092225c3ff08550e663448f3284f3216c1b18399270602141e683c9076a35cc667816503f602141e683c9199e2ad455983cb076a0d8c0ae815f09ce043c0808aa91dca211c13c907f017235621ccc85b052602141e483cb076a0d8c1788399155e2ac42258da70f161c44273810f020209e46ab8d71182a4e0c6668b332c7d112e149808507920d8c42d83b51ae21ea451b8389270614646de83f514de33340b283790256240c45d81fb03b50e66432808507920ed41cc8cf9089631bc6ba444b86b602141da83c9152a2a5c3ad807f07120d8c41087a729e226d49af8c5b139e1e546b3867f02ba14ec6b78d6b1832112c34a439990ca1d6c2c9808507920ed41c483630f520e6451b8d03104230f4a7889af11f64f2c58843998f520bbc3be875b0b2602141e4838906b631241f9837911fe24149af89b907321f4c41086c518b63214764880904c623c409584ef1b11321603f808507920d8c6ca815d0616575262dc35b0aa21a243cb4c4990b602141e483cd07120d8c63793830f52316c66894f12a8a3122637c85b06c6100c2154c538d124dc2624c7a90eb62084a7889b5135e4d7c9e589cf16221a242778cc490cb216c3368293010a0f241da838906c633fc6ce8d6906b61ea44328da11042314c2c38c4911fa26fcb0585bf0c3521963368085076a0f246b482ef052636743be885b07120d8c76488092706098c6cb8cc707e60de4095886498a719b404283b5079235a43d482931b3a1d4442d838906c60e644d788fb18930de49c18cc6987b33e46298cb8983b06240c98eb0962353ccb0581630b7e4452149c07f16220a4a5fbd03b23aa0ac48f849679ff2453c158914a8c3f44ec0cf8193056244f21bbc5bf06ee33222c8c61f12ce408a1bbc403103109e61ff82790f6105ee4538c3d20023fac0c19016817f41143e3904080ff19b404283cb079205ec2c88e9d0616043c056807f20821904810407f810a0f341e5807f06ee3a7408783c9015a02fc0808591076a0d8c178815f17ee28cc5548c1d202a3fcc2818c9519d2059470b4c1d989230742818ffe989332540fd8ce8983b062464a8c1d0a0607447ed407f9d3a02142c8807f1891305655497b114664e6424b849d1829312608783c9079602b481d4c3d987a4cf47ef4c3d833606247ee4c31831e3fe2614c04501592ec64ce88fb2fcd26debb197608b230d8c2c8815c8c2310041ff8c3c8b23164405f8611021e50d41788363010a04041858bf710b60ed41e58a33155217c40bd83c908560ffc5d880a7136e032c85182bf218926de4db8c2922ee19048ce4bb1814a30c45d8919d303244fa618c0cb033e311428190bc97ef216c215833f253526de847909d214241fc15f98188c23164403f83630c221f468cb80cf1f411846308805d09ae5fa450c4611a32e032c85f4591810a0f2c1e483cd0b22089c61880bf076a1f446c68db71b3635b46da8dab189220b43ad855104220e643088969136d1f4604283cb07920f342c88227186202fc1da838906c60bc45fb8d8b1886359c6c38d931b221ea43af882d0a9a1f444da89af26be23ec3c890b906f219dc67e8cc51b1e100493d4bf7810a0f2c1e483cd0b2230c41da8bf7086a089c6cc8d9f1ad236742ab882d0eb2540c9af8c45136a0e625fbc6830f9f10d46ce4591986202fc04283cb076a0f342c88377014e321421a8c93193231bc64b855717ee1a0c3e796212a05164603f817b0b21314e3d483792a8a0e62627c227188e313c628882324c1) (q (ReplayFast.packedGroup 6 0xab417184b924de003c0588eba8bd33c9c00882b31e1116de3a4873705e2193412c459b82e607c2273c67b0b35122e19587370f3a34246e68ded1be237ac414867f1e950dde9798b7d104a20bc4188e9885eb00f4b9f42e98bee5212041c1d3100a17f4677403192fa24d4c0a40118106004419b833505ea020c00880311d760cdc75582e906ee1c8496e8f23251a3c0cbef84e686ef0044041848b00623aec1748eab1e4e0ddc78180350b6e218a1bbcf2709763cac26b80a10e921d1419b8335009a579c17186c31e124a34a9d8f0f16663eac78981810ace05cc2638ee7095a23da174c4bb09ae02843a48745066e0cd43a585e91e4e0ba427886411e06013417186c32a762ccc7d585d70b4205cc2c242e986ee18c435582e88bd31c8496e97731e45122e79586b71e1100c60418011066e0cd401882f585c65712018c2f500223cac755803109161c8479396910b6f11ac78b448b9d560bd4008808309163c8a273cf2b1e26145c233868c891700c4795833708da12bc21d89171246595c9468f1285eb020c0088337066a0cac31882f51e4e1c84791848b053a18f478196af001e0b8c937448bafca5dca17ac08306ee122cb8682f489173aac0678eee86ef18e479142e986ee0bd2041c5e90022189c0088f2b05d23c9c3598ed9099e020c19a874509ce3c8c39288170c563c4cae686590d261bdc24589890b6e3c0a315c23b1e4e1acc256862b12fa1b34318864109163c0a315c6b301320bcc17b8885126a5b7caa492990ace073c78f817f2bd23b9c2b78f1a8b6f234ca248f0889cf3cac79386750e7e573478992bb24d90ba676c80111e56133c04187210e7e3c8c3138f0905d23c0c96e8ebb01923aac024848b0dc65d32174cf2b1322512428b88d52b9a2304a498eaa818b233c4d489ce810716dc791801109ce0cac19b85b7053a573414c8049066a0ba406280830c4e191428bcf2b0cbe3c4a062c0c5066e16dc008833505d2145c313cf2b2fba3b6228bc32b066e0a6400884e70e6e145c39386270c5635446ed8dd90496193a315c62b0cda19f46ab824b1bd919b66aa824b1bd518ae33c86831be5189e1c4822b05e60bc442b8849107e21541ef824b0c56189c33c8dc51b9e37dc6fa8de706961d8496c46279b9a37bc6f28df10c4e370a315cdc11b92377c6ee8dd50c4f0d2cad045178e464f0431340c58022139c19583370b6e0a74ae680c50a2e3c8a313c6270c5635446ed86e30c9f19dc6eb462b8cf219f46ab86e31bd9189e6ec8d551be61b8c3418dea8a2f0cdc19a82e91e563b647898f0908be4afa062c32b066a189c39184250b6e1cdc9e087450022205c19b829909ce0a74ae6804905d213bc0418f2b018a3b647918f131e12145c32f82d70c551916569862b95aa2852313c0110b6e0cac19b829d09ce57347918f2b1e4e5f247894623809a0b0cb3645b780221c842db82970bd1187e25d95e68bd33b6475580cd1ddd16de7958f031db23c9c25686410d661b344be92b327763c22273c69b0e7d122e02496ae85eb1904781429384560b32008c7191e4e1c6424582930e36139c7848f231e0601243a487370c9a16dc17a8639002116de35a8ebb1e26117cb1344e78e360cac39b871d0f3a1c6424587490456193c25682cf04565cb478486b506560cdc11582990d9a36d4680898112363c8c34493fc89171c64245449b8cfa2e32245c71d05261c6c3a4873704763c8c793957d0976193431c848b015660040e18ee11e123c6c35a93c4892713243e1448b8e8a1cdc19a832b05e60bc41c487c9084a1fe47218e07071638721dfce8b09de396a1bbc04d2d5d0a4e755871b1e463c2438c95a71e4d09fe2f1840f027620643a18534844f0fdc09388ee80c30184a1a41af8fa240ea087d1d3056247ba080cf8b05623e42042d2f10f2d01fe0d28f6280c302141b18c4b044e02140d7842100c20a4c03f877507920f2c1e6836305e24c6c605902504fe0ddc08088770e76043a1bbca1d2c0e2d745fb8a9f154a1534557427f8866043e329871f0ca904061b1807f263604040878775005a189c13f808f0d42194a13fc4770ca509e63ba8652844f02141e483cb185106be1b18085189601fc3ba82270ca602141da83c900fe0d8c225822707964c6c4048101021e302c0d7806105260f34178873b0e8e10cc3a086230c4e30549c18279080609fc040805d00c655ac2f483771856237c91b43778b6e0ddc4f68bf684ff02141e583cd00c216dc149802d143a2d744dd8a4d14b230ca13cc2f12e1221dc13f422780fe06bc34f929706c610ac308836300fe4c6c080810f00c210ac2008a370eea089c2f489bb2bee00b4031956b0e8e1c8432a422785e20d8c04283b5079601fc98d8101021e0f341e48061035e302c34f842b067e30542008a370d2616dc3ba8279077e018c05681330916089c6648c3289170f2c1e685b70e42139a1bbc5b7044e0ddc61943bf877e124c3df8b0d005a126c04f8b5d25a22fdc619813306ed09e6605827887331efc58642798b6e02b4b9188df189e082481e82b123e506be03f8363035d018603f836310b601840d7c24d0d4210ac19d829880c302141e583b506c60bc474e810f02021c442778c1506c602141e683cb0cda216c74e862b016a0c2c1da807f00c206bc1cc82790eea122c39086528917) (ReplayFast.packedGroup 6 0x364e24f849505fa0d9c22587128937364c24d8b429b2719e46c94dc1967619e45aa4dbb8cfe1a045a34d9f968e2d244108b4a926324c455f4d8d9b1a2a326cac4330056005ca8287670ca5364e33b8b469b17362c5cc4d8f95622ab433f8a729b1b29ec4178a8a9b172e5c4178b2c9b132c6c5a3882f169135d6576882b15f135ae45688d32721359e1ba816a9aaf0d9c2254d55893a1254afb85ee9a9b19d48ef4d4b8ee209726a2c48d002e02c4af680ae9a6b16ac086851096e75cb45b944178696105a1c6cd35071a0e4455a4d3595360e6c59a4d299a2e2a6c1c98ae49a2f0e341c58a929a27123400b80b1079e02ba5b9cb730c7a47a2687c7770a25342e2df85349a13123424a8d07a3be13c252cc18d14b134165a88d0116b52966255804114b1340e00b801f2bdd3406218842f0ab615044f1956b169933f63b6864c99eb12bcb8f4cf38e320b42678c503143d33b650b8afd073a2cd20a7c12906ba15240a7879499d70cc49de4ce980c65d72640d47b0ac131e6640838b074631e2673c7352f3517362fd85cc99af16cc08b85b899ab0474b7c811899a312acac9468789565b2a0d1c1a30d0e06740d081991fd5333e255952127192136426874a999b3dac230912e9993032485f4cc786aa4c8c20e4cc5ac2241cc08f4cc38dce21243fe4cc1898e4ae2613c36d184d20de3d68765106e1fe265fc5c127964bfcb1a83252a9530c60c58c3120751fee2d887fa997b0d643ae822f2f9656ba17ec367146d0a161a6828529c20bf20d1c1a30d0e3f7c0d3901699771ecc3ff4cb9a5f6153c2ad8d9c996f3f8c0cd903a987b1dccbc1493195ba20bc56c4309acfe009c184476190720b9a343c687225230f4823468783464042336d6b1051d13e62bf84e12ff10c9e6948930860713e42874149869e1d841198687060619b4475832710da052265ac0751ef532c620083ff166532be3aa9730995b0d643a986851891054610b815099571d44416879480471d7411782ff29c2008a654c86f128d173ea0785ce864314f4094832099470d2c1198740992b0f6c64a4ca18dfe501264ac5af109e4d92374c6e92741323e2d88d3c991b215400c438382e2101c1c1454b8a8255fa1ebc3d70a95321e1f5841c86470c7c191841d26c22772642c2690d020a2a63dc5730b7106aeb1d81ab116e240a63bc783065225142914c6fb076398a0d6c1ab031606b20edc16503b53186a2380c698bf01ec6274c5d869e008262bc0f301de275a627c76104665fba170c2e10f29312e09395ac9893156c3cb4c4386be0f242124c3d833606847f2466faebe19bc219802c98730fac1338353287d30de3019764966f142c2868b36986b01540a2807c986757141379354985715bc8ad4c29855a570c6654ad595ae2b52613c26f0815309622d9530983f0b14bd34b2196424f4c00792c698331174a0046718ce24c9413e926e88a71e2c3c484528317065c0c5913e982b1c848ae4c0b9d323a6c4178e4097630cc419681f496fb03cc1804b5d8c4a1932588c3df1ac202aa56bcad71b0620846c04ad7905220946dd4ad59b7e36144178dbc95a706f4af04ab386be0d9c12e4aaf8d6a0acc3664a5d86a22972552c76f0a1d1f5e3eb87e316192a7e3ef87f116192a562b487c7286529be3b8831694b303742b7850927f6245c48e928911324aa49a24a338982529a517c7af15ad287619d832d053927b62ef9586939f09ac379898691771d4cab741db87e64f540ed88bb120526ee20081f49373050c2b2479d8d6a1e720b4c0dd02d126d60dc8579097e526400988012a6605f42dd840724d20e024d8c57f02f12646a62898892f706d42bc8abd290207d24b3c7a906f12416071890492733b5cacc8ef6920b013c0e0830b0a1604822bdc4d30af6129a480c46928012386bf481f080db01b433492d091bf0b1ca6c48c1895a1f34ad485032a692216024982290cb199ca1148098da605723e8c6b5056e4cfa3e1c96325311e7604c97388ed75fd4a0641538eaa14ec0a9893d0f291d2e1b5879c8e8b1d5427989588817102ca9f47418eba0e8c17f473f8ed24d0a307d7ed265e0c8210cc21700ee183a0a6c21907de20ac0a6880b2796227a39bc04701191c7e09481508e230f2cb12414980f60522370c76b2c191ab63b5836506311a6e3a9855d0f2d1a3635696108cdb1d84119957105150e0e1e383828c9f070cad24645802605e22f4c5f90bd116a62d4850e8c57027435b84c71271189e16b94c28c474fac26145e988ca5eea17bc2f305ee15fcabd45b7900a5e4a245c7c71ca90cde19b832b053a5a92008c5b71e4e122c7918011055a17a47818f0905720adc75d80ab009a188c350974c8bd317a42dbc48b0e423c8a28bc011055a0124ba682971e46122e00882ad0b6e122cb2997db0cea0cdc19a832b05e60bc405587230a2e0a7412c86df08560f7a28bc6750b6e1c6439f848b00220ab4b2984af007a0124ae6974d2cda3c4c28b82810c62117c4bd45b78916004479382b91e11122e33a848b0c4e0044156833706563aec78185b72b860a72313c48b1d764b74781448b8916004478782af1e11122e33a832b0bd21c8c19a87450e32205c00882ad066e0b8c39f822b05320bcc178842b07be1b7c245862b0c4d122e178848b046208d4682462b8bd21c6419b83350022)))) (q (q (ReplayFast.packedGroup 6 0x7c24a80c726560dbc45a87c58c86383c5688435158d190e531843514ad105600f8495018e2b0c7078a528403007c24a80c7082a2b844ea8a431c86080403b8ac90a8e3e0220ac42f1c1e29c44e58a3d1c86085403b8a5b1d523a9c7bf812908be30e21f5c0b91ea90ea6219842f168a4e1c53e420d878651120c7c18f047620bc11d83a9041a007c24a80c105c908365348411003e125410643a994d23794208801f092a1c1c106c931018e383a0fec1fd0e021c1c6c5826b126107f6131823b086610bc3398d8b04d609a44988d8d081a2e920c7c23b1bca3764208882f085e103c6ef8df10bba09fca738707161e2dbc6c58e911262371c177839104d6063c4fa8355025223c447f963b02c606ae70b81ee831f08ec6ec8de50bba103c0978e1703e9044e11d882f0822005c01481810752063c07586431bb2379474e8113023227d4a12811b1d56083458783e9035629a420785dd29ce0faa0d5c43102ca06ac2c3850e8227060411d86431bb2379474e80eb075220bc2048a6903fa1f141f6811315ea0d2c01088e5121a10523e2c1fd01d60ea40c08017005204845ad8eab0b262c3c1f481650355190e0c080170052190c39f940b0241190e0c080170052605a1f5cd8b07d61e040c0823b1bb2379474e841101d60ea441784330862161c2869319161e0bbc1f48643022627d41aa820d035605945348ddf125e1c1c5b78931025209ac690464381d60ea40c0801700522bd408c834b0042238c47d896714d2102620790c887d71e0411d8de51bb2104441784310a1e4b2c3bb94e930222bd45b7893105da0d2c01083eb04d6238c477812b14d20c862078b8a831f063c1908643047620bc28887c508122bd23e2c181047637646f28e9d08220ea44178433086210bc176834b0042238c3e28dd72c022dbc28987830e621dccc088b8d12620fac7208d8d270e0db46c58ed704d623ba3e2c3a906960084472890d047637942088431041a144c398981126c624c2321c181047620bc24e848d0b762d6c2c9911a8643063c3e983210cea502c0c08ebb0a220ea411d86970d521a744d787c70f8a164c5748b5714fe2d541a580210c3a08cc32188e8935f123400b80af1fd523ae5a8869d086a2de2190c7d3031e502c0c08ebb0a2210bc4758321135e3fbcabe8ccc935f117c2368fe72afa3d923e9c18f2816060475d8511085e1f4c4d7912d2272117c19088eb9a06477a190c3a9047620c459f8ae716762d2c5f3834b0042390c4f088eb167a08344368320935f06042178c1b0b26064c5b184ef1d3a2cec87a845f21f51f4e0c781811d76144421787d31836164c0c98b630d2e1a9c74e8e4316ae2cec87a844316991f4e0c08ebb2235063e0c7940b030208ec41784111bb2379474e818b08121f4c5ad850901de375c4d78775171a343e21a8eb0935f0d8c0c0848d28d20c64af0903a8fa710c43a0c7770a2910260c0849d091a10c4687418f8752060411d882f082212742468433086210bc0c785870b7216ec75d8de515ea3a74176834b0eba03b46eb960116de144c3c187310ee660445c6893107d639046c6938706da362c1358ed711de23e447189af12f21d04320863d0fa6261c3d486ed08122c3a76bc12502b939061f5878306960bb411982670e82238c4778125025629a4207902a831f0ea40c0823b106200ac00b842f1dae3b642888c5706e23b8474e8e4309de4d0c5f38e410ece0064bab86970b26063c5a68b5515d22cec53f8b570466110c8a64ee195da03cc5a84e4198ae10bc277934317ce1d3c3b380190cea1a5c770850701e639049284ee1885e2d545748b3b14fe2d5c1a58fb1046609a403897ee9db320bc57a80f30a222d6a62bcc5715d203b44f14ed78a223a4a764cdeb16722cd44118b269d77127424684310b761da42894eb189de362272cce5926d53aae219843124f20c3c98c4e9d893a00a40be8df102f137966f2882f10522e9a687cd0f0b753a6e3c387ad1d3300445864e958ede10c42874e9396c603cc57c4e718ee21ecc1e087f89cc710cca0b4e118866384272dc23b0b5e0f643b893531cb339645c3882916fd3966419882b17453956541882b151d394601580170d3a1aa4b5c4e43886210bc6e64e41886210bc5768af915e62b9c2218dcd15d5387620687071749386e219822f04622bdc5c88e198eea195270bc01f092a030495b87072ab538563b4850e9c231d9c34e864c9c1f08146394e07847612742468017086200a451a85bb105e28c439f940b0ed237de08c85129a9700ac00b876d1a9537d61e692ac884f06c40d981b5084e583c1fe966a9be728d4518882d144937c62ee89129bab10cc2178dd49bdf2a345a48b911cae2bda18fc31f1bde2e1c4108b829bdf209c4168ba6863f2e7c5d1882316fd0a3e219842f0e0649ca144c28f063e0a226f6d79d045e08c45784deb9bd62e9c4158b829bd720c44128b869bb337645cf8833170537a629d8b669bcf0d7434d45a98ede16a26f2cba3104a2e7a173c40f05cd377e11d8dd9105e2094aad8ba29bbb08ec59a8b31104220b459c955b164d376e37380b09bb320bc4188b7e9baf27d441789de9bab1c043354273886610bc596827314f5373e219842f171209cc5434dcd8bb214b26e4c7870f5a2c326e2cb310cee2caa3a0c34b0e81370e5c886791691) (q (ReplayFast.packedGroup 6 0x154c5af8b9f063e005c00f84ef1b3e19f47c7808d2c021d6c331461d889e08ec401831f0c3a13bc6cf8661802e007c21786608c3b154c5af844f15ee08ec401831f0c3a13bc5468b910cea2e7c1a88d9f0d5e0e3414789a515ba23345c2461d8aa62d7c2278b9f02262cd411d8803063e127c00b8431092a00a421786930d3e1dcc5cc8d9f0a26143c2d5811906d258042258b7115ba1c4c2a284430de6495a2a9c44f173e08ec401831f0866005c00f842f0aa64e1c30e84ef0d26367c330c08f1f1d1876219842f270e2a3457b802b002e2e4412e84350d0a08cc5a4869923b1154e11d844f10060c7c5cc85530c3a2e4421a84ef169118762278b9f0476200c18f8017003e10bc27786a11b3e3e3c2a8867d0cc602322a9cb9915ee08ec2278803063e2a342778d9f00f2113c5cf875718b6267c47289a5119a0d440898b35190a08bc55a85530cca0c022a9c113166a03ccaf68a34889f19844ec8415089e2e44330836b169210d445a8b5e889f1054330836b100608ec24f8495085e208c2278b7906ca13bca058b551686154c5f3844b2bee1a5c568871316d62e2437985390886495a2a9c41515e213bc5a1836516aa005c00f802913de047c2a980f1258a1aa40488a8700f63d9a227c66113b208ec411866106d61874339844f116a2d42227c66106d6200c0158017085e0d94a058ae90d362f9c22580192bee5d5c34b844f158e29fc5a68b570de608cc22191e08d370d941b58ae913c600ac00b801f085e0064bab8a7f012208cc03d8f8c8ce72cfc1b28b3a8c3b08ec411866106d61dfc218842f086a2cfc96286750d2e1aa45a28a7d04d2502c57382ed069a08cc30e8b3d262657dc8e3812513c2294cbf683fb25251876119834d0476208c21a8b3f0eb21e9c279861d10de0bfc1c496d48c3b18743bf89790e5a273c17682ef15862b9c57f83b52dd119961c484288cc3200c089823b1d920fae1b28b1f082a0dbe2778b2b040310d458d4113847610440898803104a3b246f284ef06ca10545a48b5f086a2e42089c113174e08ec1008dd908222e7c1ab836f17223ac45cf823b086210bc341843516be0e344ce89a912e64bfc1f5955b14da520c58986611b9a2dc2330c77d0a8a04acad683ed847610cc21782630ce6362c13584431262148c2df963887d71bb438387011262362c1358986871b1a0c3a9842f0d361e5c4fc85452c022dc21b7c3eb047610441008113174e1c3c6c58dd9173e0d5c1b7838d1b1a139c6c4840d0e0e604440d955b0f7216fc2ec8a6d16262dc41f682ef0a8a110c0958c7687d708ec208820102262e9c3878d8b1bb22e7c1ab836f071a36342738d890d12007c24a893100f20a3433086ed2ab629b406383ea8cc3233c4d488c712e61984332872908ba1e5a3c1c9f92bee2dc21f5c017003e023c03c83ea8e1f1a4c6ea44e784d2099c6c5828f12610e3611d8433085e4e1c6c5838d04d63874498438d973e08ec6c48433085e4e1c6c5867d0d42139c3878b5f2c020e343adc54516e11c3e33e85510cc710bcafb866289cf2e7c11d8d89086610bc9c38d8b0cfa1a843be89f90aba0e345af8caf1352139c331d54f16e1139e21785d904fe244c5368c4b16250e36350843308621dcc97693190ca61b8c589822b049a0e344d68af686df080411d84ef1bb1080620a820086cb005c21880290e7e1da445a836f06ca37da100c113174e120c5cc8b91086610c427386a90d4e2a345a4843516be1da498c82011625139e0898ba709062e644ca86631692279457b8b910056005c546825d09cd198e4ca8b910056005c22d843516be1da4964825d1bdd120e34b8dd4862f1a9c5c942018e7e27e41aa807b0402502c57b42018cf609a41c58c4e831f1da418b8994822708ec219842f1062044c0c78201090628946f5870f302210545bd87310f722de49648b0715061f4c1c8835304d219ec3538b3f11d61cfc4f5807b189e2bb418bc365022e0c5c728831889070804089818f11d21054277828f0d3a390c20687073022556c40d87310f4a1ee42df93432592120c32183ed0eb629fc5ab89e3169a2c041a982690252151c331475b886a2a1c5c489ef16d62c2c1a98269025214f4331c44305de31da241ca7d16762d0c4f08b3d15fe2d141a982690eb604a43c184f305de0fa424142018226063c100866311d21f5449784ef082a1a72497ce431be2556c19087310f4a4d0c27784150dda24bc53e8b3b16862cf457f87010eb613cc1778975168924be3808967086a2b445438b8913de2dac58587810d0224ba4b3cac714fe2d5c4f18dc1169a2c043c0892f80f604a44b347d5a656279434e83210e624b2234ecb4b172a10d45b14663847620c42178deb159a09fc5b38019047637ac54187d306a6099c33a86970d3a1a9c5bd8b79167e23ac221873f0cc627ac4bc88cf0fa908060c7823b106208046f58acd14be006454189af0fa724bc5bc8415882a1f4a4d7c23b1bd610cc21886750d2e1a9c5bd8b3f0f0223ac39f876913d64c64093807b160e259e1778c38925f18c4541802b002e26546ea825d15da139c5bd48e988621da41b78e070a1d1f4e995869d1b2908060c784ef040110563718e1086df10c42d58e148403007c24a80c7002e10541b7808f04021cfc9a18be70e621d9cab4871b0c86205c7078ae086df) (ReplayFast.packedGroup 6 0x2b82048c085029210a41c48017003e28dc1b48091086610bc19791a500562acc1af81ab15162a1c53b8a7d139a379c03b899f1f16239411a8c5d14e603b41e78a04835710a40d68f8b035637b457a89d715ce0f3c2ae8a0f04163e020d6c07500f227820d5c02b002e007c0148f8b1bda08cc1e789ef02320c44076820b1ebd0526042812706d605241b2841509de28dc34e41599bda2a1c53b823514e505261f98085824e044c2198431167205645728085082a120c2278b2b165a277c1a78149086a19e458f876926324b2457e8a7b072e09a462f4149822602140d58b27089e277c0ac849d091a2c6c18b85b3042e05220d5c08502260faa042c113086210bc0d680850a5a2c8a042c23b0226049c59c815915ca1d745988351105a2c9c0d6891315fa0e5c2778d890f5215140fc81ab1bba1024383870102c624c46c583f10cfa02149ea41ab83f2044c598823b024e2ce40ac8ae50eba0d444168b27035a244c57e84ef1b12151452781ab1a6a2c7c21a8b2b0e1e362c221867d133624f43cb41f98476044c0938b3902b22cc44168b2709de36240fc8b1f0226049c59c81ad12262bf411d8b31105a2c9c30d85ab1c2e4a3c0d541f993be2cc42a28ae5002e00a4217850101e210d408f912b1656110c3878b2c835b044c11d8b31105a2c9c0ac8ae506a21d741768127167216fc2ec85dd1646293c0fc8afd0f5206b44ef8eb102262cc42a482ed06a207e457e812b0efa08ec1008947128a56b44d384e729ea19d433e82728403044c598854902561df40938b390a46110c22f8b2d2af21c041f641f98256044c598877d0476049c59c843308621ee498c948330221bb438089311b160fdc13588f3065225dc4a294fb1cc22cac3b98b1e835b044c0938b3904762cc44168b270bb22c8c2ee8a4f025616fc0ac8ae506a21df417681ab1a6a2c7c73089ab127e251c33a87452b5a375432e8d8a83570dcc0898a4f16620a2c50b4159824e044c59c8787047610cc21882f128162cc43a8882d164e056450b8201161a4c643d28afd19da09fc59181ab0b7e177452781ad06f204ac0fc88ff13be25042a98e61163d06ae08981271672502c5988751047620b459381591d3a0c640d58a4e863310c4219812702262ce4100931928162cc43a8823b105a2c9c0ac8a17039e0a2e0fd81ac84ff10c4219812702262ce4100931928162cc43a8823b105a2c9c0ac8a17085e176413f8a4d149e06b40fc89de8403044ca058b31047620b459387770eea2c7c6878b2a82b308ec758811304022c7c219845b086a056459587750ca6093433042018862045c2d5874082b319d40898b3104760bc40938b390f0e10cc21884350aa22cac38787750d42362c58693191b1a2bf41ad8c5b134a233410089df02160d8c18c822b1f36321455f80710e0e57c40ac420184761a846c684e702262cc41ad86750efa01ecabc828b149e08ac6ee871508a1063e4ca84150d4e063c5958201163d113e20a8b2b06e21cfc58f843516361a9c3d1414995ca005c01489df02922c7c08f858d0a9e03c48984149882a2cac2188769062e14549648b1b01d629ec03d8148884b03cc88d43f3891a12544ec84f083fb25dca7d41ad805212740bf8113149e2bf43d48a1719da0de40b288ff12064e7c45b81ad0b0e164c58f81fd13be154c572851106a203ac01041fd87e60bbc0938113167208ec0fe8d5a871b059405c8fd70316419a0edc2671979049e089823b1006113c18f838d10422cc4093823b1042076c1fe8af50056005c014842908560edc1dc836706d22ac45188a8b04ae27d408c822f01da44420edc23b10422bd43d3877f093a10cc014842f161e0fd421481db079e28c40be842515160d9c9c38d93089610ac5cb8ad908021bcc534816522c1109667583970eba0bb4217834d0b922b64133842508561004534837902ca23fc89f939f11e207e45be812b13ea2d6cb008b6e884b0bb4196836913ea03b401088e3044e109447745c9869a0e5c17683ff051e112c5cb836904d227d4076802111c623ec4778379084b04a45348b6f076b176c0f841db847620845878ceb15ea0e5c1fa875d05da1e9c3bf8431085e2ac41da8ad907fe0a3c2258b97065e0d241b3836903b60b8c54589f511c61bb413493cb101a23bc2df81290a6a2dba1dac23b10422ac45878af5072e0fd43ae87a7093a10cc014842f26120a8447f88fd273e26fc0ed842b080229a40bf83b5270e364c5cb86f3231e20340e99150876b2ac457a802b002e2a2c12b89d283b70d241b382ff045e2a2a093c44f022608ec1c688211662049c1e58428824f0d7c1ce823b10422c3c518842b19d610040308a6913ea049c0fc81da873b0d7c1fe861c83b71e9c218842f073a076c2df85c90a5a2dba1c6c23b089e200c18f84ef076a2d7c0898b35071a0d7c11d844f1006004418f8d9f086a2e443ba839914310ed6401823b089e00440898b35071a1ddc1cc831f09de367c2a989f9269a28d41af849f093a123400b801f084a310c1da8ab5016202343df80a700ee3a945864399893e127419f83fd073118761da84248aa710c44c9438d889e2e7c0898b350476200c219842f15ee0d442a98b5f0c3a0d9c9c38b990cc619d435086ab1722367c1c6899d12e6273c2258adc8cc708ec2278803086610bc30e93871732))) (q (ReplayFast.packedGroup 6 0x27ac2c989f487970a4438b8397872e279c1fc89e2872f0e5c1fc854316a10e5e5b3854f16990b6e42b884504f20a46148841f16ce156c5b7429193d627d42a089e684f312742188495085e14b4126d313027617aa125c431085e107c10b855b21262b645b780b9262604ec534414f8ce6008c0938433085e4e1c008801f092a1d74389836710ae21140a78a1d053a108c131826f07124adc126873f042e0ee41e78b7b170e2b3455382db160d053e01186730eba1c4c422885706ce125438e8723024e10cc21793870022127400f802900e20e5c1258291029e108c20097e907fa17ac0bf914314d2299452f827914e10a460388023108a215c1b38723086610bc9c38011003e1254b7592b718522ac45538aad04f22ae20a7c6730eba1c4c0118421024e1c8c38e848d092a10cc217938710ae21141cb824b00e21ca41b3881f002212740158017003e00a414886f3256e093439f83cb0772097c97685b3023e071c0bf962b042e2dfc5b38b5115da03c40a7473f842e082c51246f380461084171424b908a215c0088367093e127424686f308460f3c1db85b90f7e0b3c1568433002e10c4014824b048e04642888ec70ef11bce21082d0872f0d9c2468495093a005c00f80af0162344cb5a8423018217ac19d83ff07fa1cfc14c87410496091c8a186f3072e297c53885c124111d7624680230e3a1c8c0938281002e10bc8db91bb235246e499897c912e240523adc42f2336464c7bd919d2b9e467a339c48d092a13c409386728eb30d44ab3957e8e8b16340d74535886210bc09d85348e8312740148b5302fd1cfe218842f0a591bce5b68b7516ce2dbc5648b6b14b61bcc33b85c524cd1ca6219874f0ea21d643268b8c8e2b2e8c2e08b7e849b27c44fe89eb049a27d2387c07108f1107e2a4854316fd0fe629e853713d50ebe2e0858d24b90c9624d8dcf168a1a0c5cb427986ce093410b8324849b1d44011881f08660ebc4e0935f0f2255fc33b89d713de093413c43af8f4e008c40f83af13960fe44ea870f083e1bb44f385c1100d0fe637983f8864b1e9c011881f086210bc1ae8cab133a269c9e5886d02a21c7c0928325101653bc2df86ed0de614d4564826f296d1c4e3898215042e2c9a389c9df043627aa093c71306ce1c940118127146e2e9a389c72502251c3e137980c8d534d8420e469b885e190490d46979e7a4ada089c11300462cd2340c023024e2e9a33cd1df168919ce04491de872f292c1cb8a468ccb29dc1d18a7a8cc708ac70d465d894227ea30ec45d2f1108060d382008bb31034ac045c99086385a2c9c54d1a01162e4118cbe8af712c454a453186ba3122291c76316f9139e218857a890712c43e8445189622b6a1d3c3a716c911362629714829315cc0a44085828602121f9c4ad15f50fb601e9472875f208c226439986ba32ba096c3692c2d03a609680e886f31d5462d4365896e4d721afc85324bd0d3e3b2884c865313ec4f6406d89b601b2190c4031079008e3e080228633135c29843118962162a0f4c1eb03d10bf604e983c851f0abc48340f5830603d2145c0392e2d09fe94494ca84e70104b9a42678956545a113c4b32e750806258952483f31244a4341db831260ca0d5c1892b3d052625b969481db12c4bd5409188d65db201ac035165d021602096da804708ec042814900460c7c03d808508520e2411d814900460c7c51b835f065e024417e84032b02005c00f808b01da20b44fa8a8b042e32d2076ca8315da27ac55381db15990246042823b0292008c18f8403093a123400b80292bda310c51b84291be616e46a28369076e04640be817a804713bc0a48085024e08ec24e8431003e1254014842f00460d9c17e844b19d610ac5d18d9f08020ff453880c702fe58dc29a8b750a8a450a011c149010a02440d5870f00462a2c53e8a890cfa1d443be8403086228dc675842903f20d241b4835f071229d44e68a7704d615741768797133a267c11388e5147a31749ce85dd064203ac0768a7f03e21cc450281bb0a29008e3878023168e2d143a88dbb086210bc1008a3719d60da498989e10a922cf2100c70f168a09a41ad8797134a233451b8369035a0a32011c02300f70da451b40238e1e08045cb89f50d020d6403d870f172e09a451b842903f20d7c1c48ad915ea1d7401197ef156208ac3718d45059d08063a8835b0d1208041338a37085253f41c4835f002e00a44eb802313a20edc1e789db1d3a04644e38d451c2e29441c689ca84031a241ad8751146e10a41af838903f22aec4ea855d0f2e4d1c4cf8a9111ca0f3c62e80ed141907e651b832f0e0e385ca5b41ab81220524042812704762e8c6cf8a8f0ea20d6c34481ab15f207e4570844b08520da41c489fd0aba1e5c9a3899f157223941e78c5d01da28e20fcc127012208ec0a48d9f151e2e8c3a88011010a099c0fc836908560d6c3be843108020ff41cc8a711aaa2c5c3b98a4d16c62dd462d812b2b5a26a20fcca8f04ce53f44fe41ab802202141af8775040102460088149010a049c11d809117461a745ca8d9f151e06ac2258ae103f22be43bb8201873210aa0fcc683085e08cc0fc89fd2c0234d45ba8a390a8a0ebc4d641f98d06379c03d91ca83572e545d18683151e00ac00b836906be2acc4fe8af91bce01ec72b8233134a1abc466828f234e) (q (ReplayFast.packedGroup 6 0x215c09386a72bea584468c85b30e9e1c7411881dd0b1a52aa0eeca8316f22bb459382690cf608cc0ee42318042005c00f80230116023c03986a71a321d3cb0895f5024e01ec42b822f0e46044c0388a7f163e2d5457482690cf60c7c0eec3a31ce501ce12981dd0042005c00f8023011e01ec391808b2bee10cc5b7807309de1a7c5bf92ed0a6e2d6a039c1dd0042005c00f8023011657dc5b78a8b04a608bc089807b00e200ac2188b8d0cf601cc115825d13262d6c1448537118e2dfc4b993cb10b6210cad58b311746146cb0a4073845e00840ee8a8b0cf6044c1348017003e008c04595f716de094c03d872300e210c41d782330d3608c457a851b1562264c0398b5b166214dc1a98b7f051a210c4638ba3279658521d7c72523b1094e03d872504a50e66913864123a5094e117807b085e1c7490992250cbe48a2117c1dd0042005c00f8023011e01ec1d7872300562e5c09386a71712584418f825d094907760108017003e008c047807b075e1c8c04595f70226207c0388751045e07741ad80c50732489c12986750d3e19b43208b8884a71c8c38e8252875f10cc21786990e3a19aa062c35b04d219fc062828c87332dec2a08b6c84a710bc219866b0056005c9099227244a48a433f86852f922e2415695d51cc6095a0eec22f0042005c00f8023011657dc089807b011e2a04541854104a6077491242538e4a01ea0eec42f08661c743358a8915062a042a0878d0e46207c24e848d092a19dc0ee8a87108a4bb42f28a8f14fe16cc1d7422f8042005c00f95ff0045044e0108017003e008c04784ef1706044c59a821b004201ec00b801f0046022c117883f173e4654afb854116e108be5c18113166a086c24e8495174e094c13c85e52331044e5c18021151a01ec40f8017003e008c045884510ae0da45d38b9f04a60e64089842307120f24097806115ee55fc4ce899f27962394b0589c9162608bc1db8ab4879301ec4228857173e0e645c18ba704a6127424a85eb14da081c8da4113970601ec4228ba704a6127400f849507fe5fa42008add0bd629b405c90c080f7008400b801f0046022c089807b0d01077653d8a8d0cea2a2c39483570cee1e54543899f2baa398c472822b14ee077417f43a99f1e29f21cccb830a8209e45b842538b7e17142e08a6d0a6a2dc2039c3c90599008e0108433085e01cc39187190e42008c08986810cd62a342018b99102e1cc43a58b9f0cfe3e9403c91df169101ce010807304a50c7e31e8641247d094e129822b004210bc01181130d022a343318403156a310c57b8233172257541758b4884a7008412980230d022a3418f86751baa2e6433d867f172210545cf431f8042094c0118a8d022610bc1758b4909de477c4ec8b830d321a7c5cf8b99172209a43a992530a82156c3c142eb80f20b6e7ce845d1f3d094e010807380e6094c217872524323e9423091df14f9094e01086751a9a198453e407380e619d48ef842f086619d438e866b091a125427888551b762d143448b9680e710cc21787250e3a48647d2866b08c219e4392848d092a01cc42d8d0680e71c947d28073085e4864230871d04a613bc30b861916361d6c91292372956083ca5c42538e4a3422092c2530249092e01e941e83bb1994546415195b22cc47078a68829f10cc32992dd0c99049e3b38017003e023c04586a31a3104962198e188217579c0e44021821600840938431085e477c038808909de27e45c18217029e2dc42969313027609e42df8125296629b49bf8add07ee02e40ee88b9111e035a0a7c0210216049c21784ef1706477c04489f9042e01c42199387173204a42a1814f173e0d740a8889f114222a497f89a904960bac16d91a885d72e0c24e848d086214c4a7a874f15ee144c66b850e85b710cc32f867717224bb438c91ba84972e7c1ae8b830a8604a43c0849d091a16cc5af875509e634ac73083990a42207c18f85bf0bea196c089840310323cec3d28958829f477c04489f9002e00a438b868d0d4a33145af8af71722183c078955c821700840938433085e4e1c5a4810b029e2dc42a385450a7227e45cf95f516bd053e00b8431003e053a085c021169210cc21793871732049c00b8431003e042c2218b71029f57dc6ae808d0495042e5a4842f24aa370c33e86a5173d00860938433085e4e1c14080170862007c0118723029e13bc42a885b0c32185c29682db004202341758f8f163608548ca4021885e10c429687290046207c1b683a9083e0f2c58d919506ae0814107879514a6286c4cf961711ca03ac085802115cd107e011881f165a46541ab8205041e1e545328a2d133e585c47280eb02162bcc010c3a300410f2e33e9224875310bc5cb8b4716de110c90942db8046216c42a8433085e0b6c17583a9172e2d1c5988b6f0a72110c5ad8d3525da28c424d820f23590ea6011885b10aa207c219841f07522c6c59e853b1676154c976851115ce126c1e5441f8046207c2a2855116462db45a6867d0aa6144457583cb81d60e8c52e42eb802e007c217808d1f1e278216dc2db168e151c5b742db8a92157459e424b86620d0414e414f80461c742468431092a10bc2788673029e0b6c1e5852d262604ec13c8811296620fc175841f0496277c4e58e0f13a9107e5938acd1c1e297a1fccd0507f215542a78b7e87f3) (ReplayFast.packedGroup 6 0x1dbc077801700521f9c0e6811f029a03cc68295f702ca068e5bf853716dd05962a68de8829b00843f187e70ee21db4015801702ca097c54982a9201d03ce01087e7039a1f8c3b887650eda00ac00b814d171a03cc0b2825f22ed05963f387e305a1053607580210fc61f9c40f876d0e9e0184abf875906a2267c11588e505a60c040798aab073e2caa079c641237103be0308021002e00a4079871301de207c0a6874f0ede1f9c3b687650ee250943f183f90346271c50f8a291462283c078910d0c821d620a6c25500c203cc389801100423724077881f093a10cc218802902ca285c4e38a3904ae1f6c3eb874d19761e940be913f04f20d5451c849d092a17945108543025217040a69209043229648df4257893a12543c58a551dfa1704510416584aa03bc03080f30e260044010843302ca1e2c3c4833306861e144a78efb183a1fac392913f0c9a0a320b2c43308621f6c0b2425581de01840798713002200842198431144a0c844a7816584ae1d32077c06101e61c4c0088021093a10cc218802904760a840778a2502ca1d343d9817d045f28ec89f4165944a008400b80290ede1d943b8942505da0e240d140ef8476018407987130042005c01480ef045e046c0b287650ee20cd20b2c82b00c20a84008802105b2372412a8a3916c63a4c0b24255893e12342198431092a0bc43708dc90e9a2c940bd8a3881df0184079871300423a544ef8a17002e00a408d8b1f0b1e03bc88341658b1e441a079c0610042005c0148165071209543b787e70eca1dc411d812105da0cd450b8b1f16622b942c7854d01e50cd600b8029024220cc5ad8a3115ea163c21242ed80c239640108b27144a2d445bf8aed041e0d5c29188e529da24349b18acc84ab0594030802104aa2c9c512820f05da0c860308b27071200842198431103e1fac00887db1b921e2c3c48785170e2d9c5bd8b7f07de0d5c20c890f26be0c845bc864d0cea1a7c3cc8545167d0c863a986770f250956010825505db08ec0fb82d980c2008474d8e5885431e143c38e5884ab0594010848d086610c424a87eb00221f6c3c5878906660d0c3c284f10e4a1934146825501124b9a12ac7850f123ba478e8ebf1e4a064c12a428d871212740158017005205f41e083c504be332c14c8a9315622a8c6c781592f8d05960b2802900421274a9940f381e644c20fdc7250e421ff20c5cb230b822ce20b2c0610042284450b8a250436008c8ca8e9519e1018616c81fb08020ff419a833f091a005c0c580af00c20084219843107a21f840b241fb891a005c0c580af00421274219843100520b641dd83d102fa07ec215833306560a8414687e102f628220b2caa5005212740be8a1f14ae2c045508165014e3fe216ccc7100410a8600b802927350a361e883cd06660d9c54f96411995095e24e80290f661f640be8a1084a70084118c4310b5108be74a802083f7214401041dd821a1dbc039c4310b621452030c06100420f34638406183ba008442880170a0200a40c5812100c240d40398281005608bc1e881fa845f0a04010802b002e4d940fdc257045e44420eec509004221442808061031640d403982810056005c0fd936503b907ee140802b002e0f440eec257045e47520eac0c920d9062e0108851004205de1e9842880c31404010849d002e00a4429806107a616bc0fd8d4503964e5421340618a02008400b802902ee4dbc0ee811b067a01820bbc0211876005c280802902421234057802110a601cc140849d086600ac218838907760f440be8257045e08c4425817702f607540c580111d661f820eac43308623b7476f87e082ef01cc010822f04620da40158281002e095c00f84950052283c5098a091462112c176834d0efa272495b8a0d1446238c0bb83f1054223bc46e8a0105b207548ba4231850200ac00b82570a0200a4090848d015e007c0458231141e4d644e34231850200ac00b825718ae3d847f08075014e2742117c2810056005c12b843302b21db40fec6df0ca907ee010885307a616bc6a281cc83bb214c6fa412b8aaa27f429d95f716e9049e15a80aa80e7049c219842f270e01cc40f8d93004201cc0938367103e077434a812a83bb1a8436f8726825701cc093881f004207741e6812a83bb207c214412b8022008401580171a260f4454f825f0e4e332c3558aab086a2a72093c021086610c40938a8f0f0e1eb4190812b1506004438081dd0e9a2a244b9876d0eca1dc44ce8a87151629dc33b854d29e9077637687ad0f0e10cc218801129da1c043a68a7515121db43b2826b150e53ec545412b8042049c547840300e6207ca7285bf06421bb43d68787086610c493e872b147a2a040958011022653b4380874d151629d4544876d1cc209ac54381fd1285049e0108073024e2a0c0ee8017003e10bc277808f075107760398021024e2a0c27781dc82ef1004097817683bb19d4039881f02262a2c010843314fa10d42a88a870eda1b7c1af8655140a08ac0ee84011bea29dcb2089ad072a0dfc53c41dd940a008424e8029147a05e40fd913f02ca10a41dd8a78822710542778113150d049e40f8827151610541a78a870d4e044e21a8a7c80f72de45bf8aed0ea61d62039c02110a208ea011c21b232d0086089807b0042005c00f80230116023c038849d091a10bc117807310aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5c01180af01620f6c03982f10ee2239c0a683d71b921c4c176807b01e20cd465d82a901e62e1c4fe8b63151e0d5403a841d198e243c075935f0dc234ac5d140f381e201cc17880210ee2372400b848d004602c405783db00f60cd465d82a9024a239c17680610e260f5c07989eb15062c1c5bc807502520c8c45d40f38042005c2468023016202bc1ed80730ee201ec078833505e2372465d82a9024a239c17680610e260f5c0a6814f06aa052c0798b0116aa29fc6568128829f276c4e68353083a242c9e5894b2c16272c2df85c10a6a279a0a5c021002e123401180b1015e0f6c039877100f603c419a82f11b9232ec15488e705da0184389835501e634ac0a580750252331c0a78b0e82970084039848d002e008c05780b107ae0f6c6618a8a82530d54218842f00ea1074663890f121603ac45193cb14de1b8438f960b0662342c5b740f180f6008403982f10ee237242468017004602bc47382ed00c21c4c05883d7029a0f6c59380f113be2c7c53d8b3915fa0d6409489c126be228c695814b1662053e07586e080e701840398017091a008c0588021015e0f6c0a78b39066a20e43fe414f802e123401180b100421b9c401806100e603c457e8ae5164e008400b848d004602c405783db0ffa207c09489c126be09e4591834f0a962cc2094c7ab07ea200c4a5880b0642293a078c061164e008400b848d004602c4057801f092a0e0c58480c1149e2afc1038c7280e7008400b848d004602c405783db01e22bb41a5807b066a330c5bf875700e6323c12b8795133e26a4472933902522c1c1c18b0914be2b341028c8682530d2c1c5829305fd01ce078807b047600845768839170e0fbc00b848d004602c405783db19862dfc3ab834b0e621e943d98b07071601cc12b814f133a267c47d88e527aa0c040b180eb039101ce030802100e60774075871308ad01ee0108017091a008c058807b015d03c60108017091a008c05880af01e201ee40f807a81e3008411d88390436008c010815101e21cc43d287b305520bb41a78bd90252053c4ce89a927964ce420c834d07162be4405894b0b7e1704523853515d50d3658b880b0b7e17142e0834d14950d3e0108017091a008c05880af07b6330a176c2791d2a0e5a0a7c7952afe1e643a98675029e2bc2078c151066a008400b848d004602c405783db191e1ba43ff874f0eca2f641fc821b01e22c24154841d121e4d7c3ca812881e32f6400b8029023e0bb4487939f26be1e545ad8af5171a27d407897ed0c824482176c41d190e0fbc570412995ea04a45874151866a0bb40a843358042005c2468ddb00450bb610d8021002e123401180b1015e0f6c66182ed066a04a457a43358f660aa410d83570d520b62176c021002e123401180b1015e0f6c66187b305521e942188b0f15c60bb458b957f133a4f2c40585bf0b82293458141518436008400b848d004602c405783db00c2007c24a87ff0eca0cd457a8129161e0e0c58480c102a104a61a58ba3071653ac48593cb2c16252c2df8715025229a219ac0210eca1d3c2468017004602bc0ee821b06ae095c3ca89a926720cd4154841c866b0d5c10d8021091a005c01180af03ba095c3ca89a92672321c0588383161249d452142ed84f23a54581853716010b660ee81652afe1e543aa8ae885530fbc1f48b16851b1c9423c41fd886607f20a6c11700e503ce1f786a881df00840308e5900223724079883315ea03bc55840f380422a9c57680ef99960e7c3f880aa80f70f6c9b2402381de0184010807b01e6207c0088dc91cb2008c0fb87128047008440f80610022372472c82d926fa0a3472a84150552053401142a980420aa45bc42d9882a4df401580172a0a5ae49b242a9a2ee08cc57683d92c110a3620a802126fa01840158017003e063c572844f14f62cac12e871313be022c03a82331ef103ce079823b05b200840088849051a0aa216cc23b01e600840088849051a0bb49a58ab0825314d45b740f380f6008412a823b01e6004415482ed02524d2c553412981de01ec12a823b01e600440108dc905b20bb41a78129152e1c8c65d412995720fbc0e680eb0396058c1ab8021093a0dcc3d5966b066a23f4a798d1711ce045c4e88aa126b634ac094899d15464f2c29a85bf10150d3e9a58020866b0d5c4df8335162e0fbc40585bf0b820d3629a8b02866b24341f4841c85b3008411d806105b20bb49a58a9a864316fc29a818a85db3bcc80780ab0fae0b048ce42d980420aa621984311de61f6a12ac78d05b103ce01080ef00c21c4c0ee878d02ca239c40f80f304362c7c57282070eaa0d44abf8a4f133e0e0c4728afd04aa07340758759060208ac1658d2884ab0184010838907b61fac4e4930f153503ce01080610e2607743c6816511ce2c9c57682052afe297c4d48383267225ac583407b81de0184010874f0ede1db43b2877101e61c4c146816504aa207c3f387e3039a03ac154821b16f22bb403d822b046a0b4c55342a996562b943ac822b046a0b4c54d428d80c22cc410d8b7e84ab08ec07980210ede1d94030871302ca03bc12a86032441095601087710eda01840158017164e2de420980ab07b61fc412f839881e700843b2876f01e609548ca825787f2059668295f702c9095611d8b7f0433465c0a6c5ff232903ce01087710eca) (ReplayFast.packedGroup 6 0x265c0bc948103ea2ec40978139284a0c5408c414b9cf25e2a07ec0fd029638f429f8e388297155c2a28e3481fb389c71185411c4103e607e800301f104ae28c9306825312f4ba387f52d01049600b94832fb2244a089c01704ee09f401640f3802e4d04c1d881881e315a44c7407b88d23e7a018c03100f503be117818527b101ee25a943680e70af405540618ea20d5c3c989a12c2900ae8dc8141226900a601e8a0a804b441487b8187224d008e2fb85fb20a100860db97d4803f1d441ab92470f25005e2198431085e008401180250022018403980290f0a13bc3b2884b26fa10544f4874d1b92053419883490f4a1ecc34e811301de4c4c3bf81ad042a005c59e8b430a7a03c200bc025004600a4010937d09de05340898017003e212c046842f05d500a60398061004a08ec092807b00521a74414814b16b500a60398125004a123400b8021004603cc2d780af002210cc0158431003e00a43c3927d29da17246e48e9d0fc21dc493c81210252294c5618245071a2bfa094c0230b920084a76927d00e6054c03dc12500c20044012823b0042007c217876d03fa01ec3508dc9251604a41758a8b10522a3a079c073024a0094010801f085e03cc5a38b5b02961db40fe807b26764a2c1758a8a81e701cc0928061004a08ec414814f0d3a2d8c09580f2829f01841ab8073024a0044012802300421eb493e94ed0b923724a749385029e19d40a885bf02b201cc0a9c7c500c1054638d9378829f053c1408151024a009401087ad270a00446e4802329d21724a76927d064a186c039806106ae16fc0a9815996762cf4aa88a5282a701cc030864302a6383c5634153885e10d42a8981301722b420a7c151004a00843d69385002237240928d4b0d5e349c0a791d882a30084219842f0e02496c3b0414f804a00843d69385002237246a580170ee2008c2468159192a1b9c05782ce829b005c00f808f00e610bc53f82eb167504a60308025025208ea079c01100421db46e48025082a03ca0a5cb47086a2e32079c0f3169504a65a38829169503ce010876d00f61a4c35080111b922e8c5478b9b0eaa09a462940f1886a1d7c57f8b3d05de13cc38f889f114a21c446686330c6e0a22077c9e1086a27ba030c02300c20084077876f163e1db41b740ef804613bc07980610046008458d80ef14f61a8407840ef80c203cc58d8129165a009401183eb16620084140835b00f21abc0fe822b190a233c4d4837901dd04a6030802300421a4c078c0f1165503ce079812589de008a079c06100f62cac0118021163603c621a80ef84622c7a03dc02108663bd2039c25300450096010884f004701840108073004a08ec4248b3100c201cc012823b0042008c3ec87e5164e12742198431092a004441c874d0f162954591818b029500960308073004600842198431103e0a8400887e1004a396459887ad1b9253b49a4876f0ee22afc5958b1f04ae2b9403d8a7b0d0a08cc79a407b80e6018440f80210022009472c8dc90ede10cc01182a108621f843d6934916561dc45728b3104ae53b455f8b270b0e10bc9c38b2d1b8a09aca7a899d134e25cc4b494fb0dda0b9c9bc8a4f0b7e081c3044025903e00843b2807b01de0184039825516620a8440f8025164e008c01084330056005c2188a17042200443f0940b26fa3844572825d14f62cac119917881df018403982551662207c01280230042123400b801f00520e243fc87b326fa113c53d87130116277c03a807b015e285ca698f4d032244fa03dc06100e600849be8a7b089e277c03a8017003e022c0128e111656008c01580290b62063c58f8ae504ba047c996402580460184010849f091a10cc01284950fd208ec150801126d901ce01180610042127c24e848d0866005c2188025092a01cc40f82a100f60e24008936d01de02bc2da876f1b921d3472c87b328160b441c740ef804a10cc24f802300c201cc1508495091a008403d801126da03bc0dc8413227e0e248c392f506ea2c1c4158833162e20dc58740ef804a10cc24f802300c201cc1508495091a008403d801126da0e2440f802b002e03bc0788e5b1cb21eb49a482d104bd03c6010848d0056005c24a937d1c2209744ca86a709e103be0128433093e008c030807305421254246802100f600449b68389103e10c416980f101de34a43b288370e9a35d43d9839f152d03c6b048e5a80f701cc03082a100460084219843100221f84055407380460084219843104761fb43f287d900e600446e4874d00f616c407880ab093a125452a87850f16161c079812907422bac57a81250297150479f41299462283c51c8a2106ae1d5c2e0854105c1049657c85c115d503ce57683a1144903c6107821b144901ee0119035047601ec0398021093a12543c58345067e1e143c38a5501e203cc5768b51170e2d9c5bf834b2afe054c4ce8a5f11f60e0c58381f10716182a079c23b0f0a01ec03980230b0e008410d80f306ae07b416c40f3893a125452a87870f0a1e2c5d18b6f0b823bf2078c7850f1605940d18d0480f701ec078878b0f0a263403087131df103c601080230fb21f9474c407b80e6008c01087e5002e10c401485b11bed01ce01080230fb21f943f68061086610c4178874d066629bc03987130f0a1e2c1488ef880e7127424688e726f5008e0308021091a)) (q (ReplayFast.packedGroup 6 0xb5c8fa47098e12116201ac03511360eca395d3c301f11ca63b792f68e3f051438bd6e50a36320238ac3412d411c4e0f2964d30062ccc20285508e1b456c0c791f2869706242b782b706951c162c38c3110811c060d08195227d190e3218637028a43fa379c28322ed170e4fb852f0b0205e20c9c1930ade025c35b82b506ea37e22cec6b305ae0acc11093c8883b1eec20e402b8056051c2e1455187021eec2a8411b82365f444de43338afe0cca0d6c1ad11a90d2e2ce834a8de315bc35b809d277e0eca2cec37512ad10763de824886f70c2c162964b03661274b2a91252c920dec3f883e484070374020856f031210749c693dd04064bf224ec30b09390c2618583092ea25204ada9651068d0d3602e834d0b3a022a23ac7cd09561904a568475123e121cb3d447589565484a56442589b211d4ae5806308491ba622e93b08dc3138402e80a1098251fca508b6128620e341718ba5264e09d408446d392de21e4afd416b82d62492360d52928ea2662354c7c90f9648c2352c31129591a8e27b85b281d303a41dd46a1805a1d1c114469f8ade400a181d4250606046a34ecbe728164b3c95a95628d371cbc3fb4695895a563c9c644198c721062117c65f045e40a2349c52304b11a3628184888d030104234948c8cfb118c936467988d219ce31c824a8cdf12ac0c7466da7d65762335c92d11125522332c1b70155198e84a942b0109115600084548cc315c447b91f08cb7140c668465592de245a329c4690781190e0a38637a32a3e7c0a091188c6753dc81f4623a45e53dc9194611837215e425f893b0b721f94bb895328c1f06ec2bc860e844b038411283c88c1f2af4a4095472ced182e9f58c188c1349aca4096a303e917ae26294a92dc917463118c188b9312ac28184c308ba4fb227ec45d247913ee27d84fd02f917167b68fc102863e1a2e1c145221916ee03484dd251a5bfcb768a848b5351c48b5426184c215321f7c3ef02d116763088b048b2f06645d54593a8ca16722c7c1b70165156e15a8d668aaf4fcc40a87b70491154e4af85d083fb06949d392ab03f9145665c85148aa3126c94880a3049107f625581fc878312c41e043af8c020eba1e4d7d307910d2e258834a82a712c40a9454d89625a3a077c0a501dd007e417801e85fb131c17e4521a56a1482279c4af09e50dbe270836e80c320a4030454b88ca152a092c8ed024908c604f84bb04a61c74271870704622cca148c0110fb907a614881e881eb0abc07a454b806630d229fc46d16ed0b8605182e08a73133c91a453589664eba298c3bb020a1b82296cdb11afa20946d745238b66335cb0c4521932a4b3c12c451597963a3c6cc450f98a231344138c46872331e46318c6907223192286c40f01e513ce01e93aa894f329c65290b3196512966058e3f1d2e209471e43a7893e35841d38e010726383224fc4113082358224ec0e1009e60c4090449b8f7a0e0224ac23b245e1e3c910448d9f4202ac0d38f628887110c68e448581560bec8364457809606c4567444f881e5392221cd3f104a3502219c8e1018110c623481da885f15bc213c46907fd1076255841c884b3cb420fc04707e900860228020883b4e344a981fc8833142466744158a120104133424b895e092a201c26d05310e1604e8384872b12f42bc82a885770aecb324385807e08841ba82af070a03741ca4401ab524facb7243ff8c020fc21fec45d0b990fe625e831b0eee1fbc2dd43f7898a146c2f9948487eb028c070802c87e3140c13343efa8564f8a1f5cee320a214247f443d7901e185c2f54127824e3e421e6c2ed18c10f2e286945e87932414b25969b2d390f062818639086d0eee009956486f31af41bc4113822619ba1dbc4fb0a590ebe28289b881f703740c680fa875315dc12443a3a17a140c85f43a1ad9e3e2a1cfc65f045d0e5e91892dd23a90e5643384872b810e3602284c1271e52721c2c18d01ba026c110837510c222bc98f437fa41a42d4adf908886bf137c1af43798afa09220c7c195031d0dbeadb97b30afe0794be0435f8afa1b0412443599ff22af47f1416b915a234c0b5435789be15cc52a84bf013e09dc36081bf166e4e2a1aac23b082602aa1a9c045013e528427092cd00ba2d841718ba5065e09d4175808a86a32a645b094a32be207c21a7c57309c209221a6c61126ed0a3e01f828e86971f34565433581c20ccea408256864b17acb1585e486470bec282814301f10c860d08c36862b06840c48f74845f015c1174301831a44fa00bc01718dd0bfe00b8a2e85df005c9f042ed802e5dba175c01710110b8600b86f084db005c13642d9802e1b4a138c01704e10aa600b92a2827b005c09e42a1802e4a72149c0172fb10a4600b90f88513005ca0a4281802e1c32088c017022109f600b8a1484f3005c3d74277802e24aa135c0170f61095e00b945284ab005ca5a4253802e1c12120c0170481092600b84a68213005c0844245802e0922016c017005908ce0c9913e8463103c2f080f2845f0b5c35b8cc084230abc9dd41fd8a12165a0f6c37501ba54b20eec7bd070906b644b80f883470794b2684e114565ff20c7c6b70ade0dd40b6862a8317170ca844165855e52fa0acd45d18c1054e0d4848482a3073c0f293e3227d053ea53913e829b06fca6c809f0af204e600b80e10096) (q (ReplayFast.packedGroup 6 0xec623495eb01563d541d892dd21890ec601b9281095a18e4b9f891f055a17b4a6c972b076241b2313c04d013e1bb4ae192dd0c4e0ab485d97c921890a3e3f187d90fc61f94026949925ba4b3406692e51ec60ab414747e3809a027c37695c3292e4b3496e8627055a1f8c3f892248fc71f8c14791172f924482147c469008260b4b9f915e82cb059486190bd21460a3c14d8f55028e0a0c237863d259a056c8368bc10fd610b43f9c64f01550a3e8618045013e1bb4abe92cd0c4e070c85e90a3217641b405584630c7a1faa0b2c1650fb20a3c3f2c0cd1f3d0a3e14787b9019a4b343278f63015618f423487ea851f0a3c3dc474b85062f02147c4bf019a3e9c3a582ad2da601ca0b2c09f0dda01143f29805292e189c966816523b21fc492a924b22da44cc14791fe8fe3486488f915d0fdf1174c1641658fde1fc488c80ab02ca47ba3f8c0ab0fe2445c0b291ec8fe3118c295892511a60844889982d229d1fbe8e991d122964444231982c8fd7010c0a1819905f6141c21e92f901f11f96abe96a72b851f8e91397c924251f660668fa48f7303347c547af8156445c90b915502861ee23a5c04308d255d2335c469291504f6335852a803b40ec1fc801d1fb204f401f468f8c0a590a2b1c3a7242104f67ec813d110a158c81c46578c321fca2b1c13d08ee40dc61787250476565481e81d70d1e54a209ec13d1fb108be5608626827b0124376822f260e573432b856303e604f22b1c4732b2908bebcb9037045e40fa2b0c4ad0c3900761fc801d1fb200fe0668f4e803b0fe47ec801d0e42133c00e8477208240e4810803f09a24c1cae687250a32196411d84ad0ac23f8caca903d18fe1d2c7fc45618c0a190425686b30286141c9b9891f123a17b44b189372e561bd44108562807f408481c9041003a11dc81b84fd2b2a40f200ecfd920721bb43d787d9007e011c25b80111d7e07cc81b84d1260e5734239801d027a15cc37983cb0522514201fd03f1fc6408481b8143007e141c234863d260e10f428c891d126e1584302872304751f663d786ed206e1f4625b84d108e613c430c87268f5f1ebc81f47c58c2631ea39bc047260e573403184732bb61cdcaca86c1b01e49c2313c4d1260e5734239801d2b2a04f2295c4632bb106b60cc82fb035a08421c9c1990a0e247c48e88d9113250e407c800b054a0e4c15543f981ce465a07bc45d0c4d039e073900f01ee4b341fc44d98c260d9417f8c7a87f311c42688725306e12fc04f86ed2b2a155c0ad91951ef608ec321919908d65f0a09fc4d90a5633a207bd00f212603dcaca813f232a1f641fc413f81ee5654966809f2afa0114a4b8181227e46543928721027e11748d791ab0f8a46c209fc6c1052e4a2ca4a9297027e0bac1b194410c621efc8869109221e1f16256874a8f7f010428380dd25fa10f2360c6c12206443488484fd21f91b0606e91930d8246623dcc03f0f890fe6966815b0f723dec87f803725ba193c9668507028a464c8cc80ab22ee1f1428d82fb227e06e42bc864507f22f5a3dcc7b921fe464c8ce87bf23311ee67bf8f5f1f0a1f447c340f788ee116c3909195259a43fc25f80410a0e1ee402695eb25ca4704a4c82ad030244fc06e8f7b028a02ac8c380f705ae5c4c44947b9808212fc8bb919d0f721904055969103860ab405947dd8fb23e0423091a88fb311742358f7e8faf1f5c7a9846120911f5e235845d1ea11ede7cf8fa71f3a3e8c27e8f8a8bcf1edc2f347d58e4a08ea3e9d03720825c84a9447d1895a5d9a3e2c0dd031a18fca1589988f7f54a401985072e411eee28d8e5c8f73190415e96908d1f1a3cbd047ab811a007408440e7a32e039c3afd2cd201d1d2e26785f90ebd1bce26c85730491039e07387aa87630eb41d8874a81cf403c50390ff1ef6466c84991950082190c23780530a0e1bcc8ce92dd01ce45da379d2812e7e2484156809525ca1bcc03e47b785ce17923d9c4d30bc91eae3d591968f630dd481647ab8f564b3481c903f1fb240dc3d7c463045d1eb616b90288f571eac8c987af23364b7422f90ff212646548bb80410a0e1eb4aec47afaf2e40fc1178fd88f5b249431e87ac8f57464c8cd845f21fe467484987ab23291eb648c843c8f5712b433647a98c7212b4ba0466d8cda5002147c057051d1e9623c95948efb1df488b4799ab323b1220fc01d083d059631e8164844b028c11246a981561aa411d430983660c223afc5710ebd1e5e15e8509034e11d21e0d039078240fa3cac6392341080e28482028f27140c2b0449d83661272292cca90a491d065fa842d07d61d023c8c8c5155d1e0e1ba82b70d6a234c6b580b9054d1e0602e94af09c207ac95b8ba52f3e0b8a3bfd1ef23a6446491188b322ad1df688e85cd21e51de68a585cd23ad059610892b102c91dd646d8a848ee70dd40b6476d8afe0922333d5f10865136e33384db27a6550429747698f820f9a322c1b90af21914a4c4635828a18d23b1c1851ee51d7e04c86b3281e54ba3acd2b30eb10cd62bc81b506691d769da894d2a010c5618a8fad1f06061c7bb43158e020c547be475b83223dca3acc97d155d1d5e260809f09c20de40f298032c9a518c59947558d6e40a23a7c04b013e06c4a5380ad091e04e23a5c507028a09ca1a5c6b506951d062888e4e81eb03d47c8473fa482) (ReplayFast.packedGroup 6 0x55f47b140f7899e180435984ad0176052c40380db0a22014c04c94cf01ee046cae182ad0586126c055411b8c0212ec7d18f7302b63d8cbf8814301562ff43e686170ffa301207bc4cf029612b43598601100e014c0398a072b8655f4156811b015606dc8a7914b01ee455208dc4ad093501ce0a585111ee6056c7b18f8b028619045d781b700e502ee06d92cd01b6014c05d81812afa3e84281811a81771acc06d8053099e1b242818fa12b8655f415681b1037a456405d80aa8d93036c25686b3099e046cae1957d055a06c40de80ab0936456405dc1d123e20b5c1ba8783054e221c46b80bb0d8322c4bb4449b8d6618043e68a4501d9046e06d849b09a612ec02584ad0d6607cc02984cf0dda3e8430088071ee606c4a6b80e10afe046c1248661a5964494361449b8096126c0c0953a893702dc3a792cd009612b43598053099e1bb404c84bb25066004055849b0d821984281922d22b25e3490a4661855a12b435984cf01321b24916866122b11b26a67870c89373e84281849a8d8360dc360449b9f46533c7d040db816e036c2c3807c81b7203405b80cb003a410430085030d66202481e880f0a223f8c65b849b07121b2411580db08d230bc442903e8d93032c4078fe30286410405b801d0a0612ac81087410d921f52407c0cb099e02dc00e86010956140c82086b3100e3fe44068809207a20544079020902b15fc28186012082127405587cd01da254448d8653207e11dc392888508520d543fe8c2f1c51126e0e680ab1926126c439480fa95a247c46c90290f5a5a4a404c0b7003a12ac267809903ae2024a5d812b825640da406c05301963d3a3b6c14b035904fe031813e866702d4108c1b101c20cca0d3c8df01e9053e26982e0819308441ba88d71162571a04ac4d30ed901f6065801c80a702dc029803708d6053c06681a70c8603241fc900f2b52248404a807d25ba45dc14186a58e42466a0d3c0cd029e02dc35280a5016a0fe405595a9123e236496e81a722ed053e03886ed016e03340a7815b21fe190c28380c907f2161c28882e5230e1cae16b8bd2829f03342678099016e467435984ad0d4a029425d83f92b52245c47a856f029d069e108918680e712c405580730f9a069c17d872b0da11a9606680c9201d126e30b87fc82f306c407081790936513a2cbc4d30d4915aeb248f2e8a4b5d6c1e591a2876306a43e685972bf501be051806f07e90e6e2bf96f72c65036e04c84cf016e007435985030956533c300814328021a1cb5e841528ce09cc48e87c70ad6036c49b83af15de27241d88524855713bc64142a5923e247446c92a9054a0aac1cd847c901703b415b97bf12a91be60cd814300821804255850308ba1b943438273123a1f1c3e6893715de0eba2b6c45d03b50876c139210803f066c0a180430956140c30084cf087210543438273123e2474243856d05f6258c45e8937075e007c9248821043a02e437c4741816e00742c3851100761804216850317ea39d425584cf01321acc3a0965f23b23fbca67814320ba1b2430b90628e8311a42778740857b140cb9687cd057a468423491d8901302640eb978e900f4d9cb4446c983361acc3e3891512aa25442f688972e6e1b2411a80f88fff245cacd470d8e1a485a3f5c049110a1b023f1c7c704751ebe234845d24311ea623b94948d8311cc03193072b9a576c360808c8d1b12ac26780990d661f34346477f85723e4226cc4d309b10d361e7834c8b3b133c2ce4139836204e223ac03329910c8e0d38322832712cc0c942bd857a11d22e2c02b0b891a76024869c8c8701c43214779898a5c922adc1910ab50c6625b83188dd3117c3d446e589561ba2336c5812b050aa625c82a8854312e415040f1898a03c209cc0a302710566270815885231b94148460b88d2374a2e4d11b245e48547d7866c8b134fac2954463a43648fc890860b0a550ec6295892512320ec48fd8ff1095630621d8c4cf0132162481842d984f21fda037c2d900dd0e7e231839e863717248c9403b87620c6c8078721099e45dc8cb803b23390c6e1d8900f22ee465c259831b140500ee281803a8d4b54ac278403b80761acc15f86410d491dc6234846b1f491a2e02b862789564fa22cfc4ab0ba1166628d8929126e575a2cbd2ab08fb167c23e859889fb1e3c34543b18b0e039c06483b10b0e039c8bb8721007a12bc2678f7b233a1acc15f864109fa464cae687250cb208ec366897d1302261449a891b11061bd4a5695f9100a14040c08365233113f632082bf007a117443143c58e423e9a1d8c58701ce45dc501858701ce12bc18dc46927fa247c46c941b230d0a3e16095f8829b0fe400e80f50fca059423b957d292e56540e192cd0efe481207ac3f9003a12fc1d880f5037215e414794d9029a265ca40861318f60f144ff428f819a056c3dc81b9097e3d8c1478f9101660ab4ad28fa7277623449b9428f83720c6c27e80aa81eb0ec496680f503861ee406695a51ee63d8c1478fa681eb1ee40668f631ee603d4055431b897e0c6c3b887772d0513f60a1859687630594c1b84772afa525c966959503861c8405583b109fa486c8af83fd247113f6055864109fa141c3f5845d0f5d13f688e84fd222d0ec68e8845d0ef10a3e9b992f9010905960b2828f217a0a3c861828f0c4e0ec23ecc4ad2d75)))) (q (q (ReplayFast.packedGroup 6 0x40ec0ed8ff901c203347a780470a061804810826d008616042bf8303207a293498387d284db410481092a515be247c05588d92f620dcc8148ccb2e8906b661784690c6502fe7f18041028603f4281860127461a1c9698415207a02fc28c8567035908be35a863900865e5210eca3f122908460668fa683c303347d441d98e3a08ea0d6c61727c9069e3e687c70439064e26f821082f30d7c09fc57901462cdcc04413d84ee1becae64139893a02aa07ac0cd1ee501f638e861a80c706ec05540538286190c7b1403b896e0cd200fc6010761007603e8063003a02dc00f83f9014a00ec02986ed1ef643fc8cb8049095e1c848cd84691202245c491852b232611cc172918705ae08ba03ec0b7003a007c1fc803d233a01f48cd84692e7e02e615c918680fb007403190ff016e007c1fc80a5095e465c0298f7b007611dc44291930ba256548cc406380a6007400f80630dda3dec8cb918700fa464c05c839f233502e6390806280fb1c8439b4063803a02dc00f83f900a6029401d8f7b233a465c031919308ba01f48cd85892c3501f68ce80a50dda02dc23b82e5230e0b5c15c8d5105a2565430781ef233244fc0ec8cd280c7007c00e919700a63dec376873700a6007405b801f07f2029401d88851ef5007e00e801f00c602e403e8a0725ba03d48c991770d16466a07ac7210173018c25d807d0172579c00f8a070dda02dc1728587003a43fc8ce9187232602ac28282d70cfa1f34288919b1bc61c943fe40b9803a007c03e8063140e55f4ae182cd036e44fc87f919d230e464c249917680c701f403186ed016e0b9400e803b003e161c267809921fe403c8c381a50a0a12cc35b82d70a2231640e681c7299e466405c91931832117448b8dd3124611dc295919a81732b1425c84d306f20b147798011009211cc2938dd32b6211a41868297233501f600e80531ef5018e00e80b70076014c00f8f7b009243fc807919d230e00e40d282b92bf65e8c440887d233217b448d92af28764fec8cd919308b604fa02fd57d0096027cc1b84d108e6018c3d5402189a211cc031841e803f007402984cf1ef6007cabe81b1037a44fc0558021233a4b748bb918709561bc2010c01d003e014c7bd957d036244fc2b781bd01560604346401f803a014c7bd8587099e026405b803b201e12cc8c386b7003e44fc077856f032602ac1858021233a19248cd850308d223d43ff4021899e0ae401e896f2a31007e00e9187201e02dc01d80531ef63bcc0088587003e0dec055850303520ad472f84f3232611a44428a02803f00748c382d70dda02dc172900f0076014c7bd8587233a0ae4281803d003e12742bf91990fd60c6a00fc58705a202ac6a987cd259634f46ac401d803e017c02980b701960074010807d0d8a3e84022938f02f101f696e80f48043007c05b80cb003a01f402f86c500a602e488d814b1f4247c40a18021072e06b405540b9803e02dc00e805f01ea06e4a16401f8a0612ac300858700fa017c029801f02720e3405c401f8dda02dc172807d0b0e1444281805f00a6133c04c80b9003e1adc16b813d2b86281cc0e86010b0e14442818de1098207cc2558c59299e06dc05581a7012a185c36e823b0f96378a0d3d217223a30640a18392827b056c7b1814317a5007e05c84ab00fa017c362805322263e4450392dd23da472402b845d27d2007a05cc6ed016e0b9403e85870a22140c300805f01723784065872109de182c81f40fd8b0e067c65b40b985ae4f7a03ec05f0d8a01f402580b501fa02e409e8179899e02ac8f8915925060e5c35b82d706ea07440c382ad04424f5c94386c111ad04f605280b7034d02e628184ab0c0203f402f807d016a014c26780ab034204e405c817903a206ac403846908ba1adc09e91f482f34b7428184ab229e452c35b804304420a9421c8469182902e603e805f00a603f430084ab0a0604e496e80b50156068437682d70172453c8e4856f0356010c213845d0e7e04f6c1b91ec8273133c7b982c31f2103f602f8a3300f903de22b81b1259a02d4260957d01ee134c19940f781c206c40258139060655a4aa3817881b712aca3b92c280fb02dc03e86010956140c06580f701fa032c75f880d008e07cc00880e103661eb406d950f1362211c0e7840703c221dc1a3826d2bb6023c81b8477027a40fa07ec0cb00be12e428184ab03e6133c3768099016e02ac0d082e520521eb435b94cf01f903de26780f685871adc40340fda07a134c1bc8723047610a41aa87cb1b9631543fd8dd081ef3fe43aa880681b7203481e87551011017e02980db00be3e9c05d80f7259a525c890982d22bd03de06d805f00a63e9c05d957d2462180425581db22be06c40db9121140e1a1c23187250d5102ee234845d247e60dc90d405f81b602940f986ed016e02ec07b858702ca03d402695eb01560b0c503957d292e11dc14b82e52b2a5254945929703de04cc02f82eb0e4a49dc1b8823b06aa1f2407e85af19b10b0e06d80bb01ee161c05280b701ea12b435981f300a63d8c1618fa30b923dcc982982c8b93184caf584bf0372126e30884d88587161c05280b701ea013402984cf2cf25b2207bc0bb095a036c02980f71f42446c50395c32afa48542e482ad08ba3064b5d891f22b21c942f681b70d52515207bc0db0176014c07b81810336) (ReplayFast.packedGroup 6 0x12ac03595c3055a11a425d803f233a461c32986390d6a08bc48f91770bda579c38e86a90da101f625d813f08e601f2036c719007e01b44e2821080db00fc108806d0e36466a036c03d00d600fc05b84690132140cacd8921110646748c386392bf60ae435a853506223ed407780ab099243fc0369192813301ac01f919680d7007401f919f00d64b3438d803f013201ac04f82a500e20a4c30980e5227e15cc26f84bf2b2a116c12985e500e606048ce90ff0c86466c31c87be854b01ac04c803f1ef609b6309809f052615cc26f84bf2afa281c0e181e78e3a094c02985e519ce13dca2840998132046e38d803f2335026603592cd0e3200fc03581e7023644fc237803f013246648c390ff233a13342b886b50a0e18e425683268237135433a84bf037207d435f811b00e2056c33a8643233a18e48e0829b0e9645da0f3c06b007e09b423481e71f0a3dfc38e84c31f1224a43c78937276e141cb6141e780d655f40df803f0e3209b401f919d095a079a136cf7b047355f40df8a0680d7007401f806b233d07d60518579049101ae38c871b042201ac25b85730c2600fc01e919d2336461c23486390d6a0ae4b7387c119e901ae01f81f5042201ac257803f227e46748cd91990c7213342b883ed122e25bc8c34211807e403a0fac469233501ae05b80a30af2135425b82490d7203d438d806a83cf00fc87f91990ba2464a07ac0f5025501ae2bc84d5014612dc12486b90d6200fc807919b08d200fc8ce9187165243fa01fc1e7042200fc0fa806b0e4200749209161086248ca035d2cd00d5078625c97f280d7079c11c81f503c2084401f806b2fee07220f0c01d03ce07d4abe81e0842307d401f80b701ee079c1088239803a0782108c03f03ea13040f380a300d6570c50382110db20252108c01d243a48cc91d859f224501ae0fa81e700d504a62bc80a304920f2c09441f583ce0074065904283cf1c6401f41d78ae6184c26985e700a6504c5ac41ad896e195a09fc4bb013e5614ae693070ba61bec797412b896e135419a406d88e601b426a8453260e03840d993cf2a1e04ac09f834703ce26c203ec4d500fa13c20bcc71b0f4904fe02395cd260e1e2433485290a5e0d1c2c0948081eb13542bc97d3027e03d40bc412b808e0554b5194252ccd03b6051947880e712dc1b287290f89014e3098573174257a201fc01d00e600fc02981e100d70074abe9497037e45848918a070fde4872029c073007e014c076806a81eb184c52a40ed8022184c1ab406b8e36014c076803f03e601cc3b880e500d604aa072c4bf04ee06e40728613093503960dc815b09be15cc25f861306ca1f141d287ed0ede1e6c97b8bf10bca1c2423c4053807e01cc96680ed0256014c035871b0ee101aec1680f480a703b401f84d500e612fc0f980b7037215e412486b10d7e014c03591c101c901ae26a847109b64f4c03584fb2eaa170a072c0cd0f6d014e039803f037204ac0ad8053042212fc072811b015606645d991c12e5904ae0668f62823730f467e968481cb084401f80732bd602dca4c802f019a1ee47b180e51f2103b6039803f0e3655f4ae19497037e070c50387f101da184c38e823b2bda0d5416686050f1e1a7471e40ed80e600fcabe81c3015606fc503949702361df4c16915f22b6455425685d0807f032c01f80cb00e604ac00e9043096e1c6c81f84d50ae640a40f982770d7e0d7c75f9041002212b431c80ed1fc605e459b8ff928a2052467e92f501560b44aab971c81db007482181ad0e3640fc0a1850701da2402095c073019612dc00e904309aa410400880b7207a17ec0eb81ad02563f8c11c8ff903de15c49f3903708e653dc38e903f047618e43c78cdf2fae338a095c5fb003a410c25681ad0ba204acb5e41dbaef624020dac47103b62c8209fc4b709aa028c2bc81b501c22af48a2948104ae07d41be9547068a2cdc09f811d2d0218647384239814615e40da80e1157a4514304948104ae07d41be8345166d08de15b87c92dcd076e26a847110c9039625681bb0af219049b982b30442247c2f688c311b21b4411c950b0f820be41b9967302fa0f8407289ba82f3184c25b84d5014605e205fc63b056608da039c0cb003a01cc9229233208612ec0668fa9017e017ca53921d0ada458205fc01d019a3ea4abe86012246281c90e845d03b61a1c8b087cd0cc901ce06580bf00e648c425d84ad019a3e84abe871b030248bc31c826d294e60048ac80ab03a247c46b589c30e3a08ec24a83550d52181441a426d8e3648bc234814b223610dc0a180ed923a24dc05dc68f03b101ce06580bf00e603b413680bb2afa076c0d8915e84db09b423486012afa1c6c0de81b1015645741a591f484db18040ed957d0e3606040de81b1015645743e6879481db01cc30080cb017e046c0ed80ed22be4484abe8687036e1c74354411b8e36281c3d740ed83b6180425d957d0e36060407695e701561f3434388bf234103b6abe8181057a02ac0db914f22ba08bc8a54073819a032c05f807301da03340ed8f730976529a039c0cb017e033403980ed88d21c6c7d24073819a3d8c0cd85111f4e140c30081db2746105408d848700e502fe81d9041095a180406685031e9e06b40ed80bf1ff21c6c1e08917123a4aa407680ab036609b424e85670afe40a43ce903c84db)) (q (ReplayFast.packedGroup 6 0x7486090bb0a36424c214814306aa2fac0998e3a83a3007455e906d0af242ec28d8805103e1bb40dd966f1002520c09b8c9f032e424a031c4b700ba135c55b95c52b2a54c40e782d50c3208ec03183452b323c547908f1908665e840fa89610d621f0a031c4b72a62186411d95c505aa5654008929b2e3200bc022804900c6074411481e9233245dc0ff919c8453448488e8fe322221acc25a8427057e19044c841e9896e54c430c823b2b8a0b54aca81e9207a408482081ff884e4cdc9b941e98dda12dca9895950c3208ecae282d503d248e4257861d2e02486a0f4c197260657e4440887d12c6246c213937323ad07461cc92272072465488c82291305018e0089719096e54c430c823b09ae5654ae286ed0e4257cc0319225232a446491184cb077a455c0fa86d50e1630cc6934063896e54c430c87212be6004494d8049008a5c6437684d72b2a60e411d8ab7039e5714031903f223e466c91b84af0c3a132c1de921922ba573438580ec80c71e3c2348e6d100a466488e903d23ae522c0cb82bb22b6018c645405f803a3e8400890bf1e3a48840e892310e4248bc234805f2e321c8caf9806a80bf007491090bf1e3a07449188721245e11a4ae282d5156e1bb4239921500be40ec0ff84af1312262c4698919124e4ff4acd83ed28424b048ea814b0c6248b4004804903d247c461990910d6e50f20ffc01d08e6485426390bf03a248c439086ed2956571416a86f70d6e47c20e8c01d217e571416a814d08ee11cc917841f2429053600e90bf1e3a004494d9719008a012488d814b207647544558197232d03de28d97af14c1017e370805e816f13bc72e405f8972017426b97e92b8a011461982e306a2017c045407d88d20bd202fd4a72ee9015e02f8248803b015c00e922107260af407b84bf016e007491184d30c2601f4066c47709e102de00e80b7019a465205bc0b700ae007491082bd037e55f47cf410b835a184205bc057056602dc1c983f9057a0074085957d0fc9042e08584ad099a0c0c1c986b32cf2074415e801d0372455a085c1d1021608ac02b82b3016e05341c941d180ae0c32085c2c3057a4b7417c40f780ae0acc05b80c982ca0fe204ac7470e66191c60f406f85b209e4604405f8cba053c2f240578726015c02f82a5057a12ec00e91d300de600490280c923dd01be00e805f054a474c15e87e500ae15bc0b18587071a489c258806e80af017c15282bd0976161c00e809523a6455c3f297f7294e570c503920522320ab48f792130442015c29c81ff0ed9025600e8293244e017c00e91d3057a007404a9205019601f204ac2bd003a12eca538797223101be2ce91ee80bf01f4037801d24520af4085806f01ee55f40c095c3055a017c04a82a5003a1adc16b82930ade0744a4d88872a92484a149c01d22ad042e04a82bd0976161c03e810b2af909363a1857d029e09342f2414f8afa1ed412440958956025407bc01d23dd025615e84bb2fe202dc0a780f70129053e25d814f0e9d02562c38511016e01bc17282a5057a12ec04f801d2452489c0a5920505ae0a4c3e692231bc6134c1e0809481ef02dc03782bd05ca161c00e82c701ee570c288815b2452052c7cf86430e5510c602f8a06882b105496d9280857b0acc15e44278d664a6220fc6e93029105631c972a87832c741e043cd8c824e321cdc57f2ea20e6a1e0c2790d85028e051856a877b17f42db43b180720694a0143a58a124e341cfc95308f90e5e25b85b286af0d5c914439380de007491440e5835203921bdc46b0c690d7e2b885ea851f051423285992dc90396072828e86970f0cb2681c6810b066c042946526510b8605083cc84db06a40ec4229857e474a0c9c6b512de5eb2065c1b72af901be159806f00fb00743f2919480df01f403740ad8146135407a84b70af21ae4124406f803a4654065835f057a09b425d980106964b3405b806f003a484c9109157240a13242a691ee80df12ec025809f09aa06c4070857f05c202540c9957d015a05f435f83bd023260fc114806e86970d2c1afc01d06af1c64913434b857a12ec13692cd300212b400e9195244647bc14992208467067c119416d895a3e847c88fa51ee602ac35a82b706ea18e42b787cd02da2614368433389766002193c4ab27650c6e8209281207d0a4e2b484cd12de5a1c055426d8e3209b213bc4ad04ee10e2136c26d019a0a92136c29304da0a92188c2b90ce50a9600e919484db032c181801d244e0a9415e826d003a4654ae182ad2afa060438d830d0a121c74256823b0f8e24544aa85ed0d961b3c31c86b523e90c3600e922084db09b4181c01d223109b600e91950082007415e871b292e09b48ab92232426489484a845f115e246c91383018c72303211bc6b5046d0be600e9226858700748e9413d896e04f215ec01d207106660cc8300854b0a94159c01d2c090a9603e8293803a3e7a03ec293003a161c03e90388527007481c8239244109de4a98914845f1d0c108c7470d86139a0eec8390bc9076628184f282a7350c8ac413fad8e0774124411b8a0a164c0b440e5a556054a035c5110476052cae4403f896e09da00ec03f003a01ac8cf40999cd6399c33f8d2c80d7046c38c806b013212ac01f8f7b233a461cad486390d6a247c2f6972f03b101b67c48145221d01ae38c806d0132) (q (ReplayFast.packedGroup 6 0x4a345d287230dae0cbc9c187a304760ddc25292431366115a225c01d271e003c93783932b4a06dcb18801d271e003c93786bb0d7249cc24c80c1039e5fa4ad281b72fee02d416492dd0942130404f8697174a0cbc36a87230e421b5c00b844b07be1ab41fc8f8f091608ec21386031a4e13bc252448b839e115a1c9c01d0982027c26b82490726139c2c0848b01550a4e03482928917007426b938f001e10cc1a084d70e321a5a1c9c01d0982027c26b82490e3202ac00e84d709825fdcad2938f036e003c2c280c10bae177ca988721072611e222bd13f173a43fa213d11f173a45721fcd233242a475491797b91f410ece02f8fca8727007426b8293adfe116200ec719003a126a0c3c09f0142133a0b2cd251046348a01ac4291c49007600e92dd0a51007600e80350c9e179a01ac01d016a167426d8165097600d404285d0806b163c2b5401d886e02ac15784db04560594ae185d3006a15ac22b859d003a0504390829b0a720a0c67b95dd177100d626d843702ca570c2e98187006a0ecc2ce88d729b24aa42f3856f258617420d8c7210a7103262c380a501910596149807109b606c42f3806308ee05920d8c6ed08620f0421b82c9058e14a41568721036214e216bd1e70ad506c611080ab0c7a06c4255845f003a4a82149c2c70a520ab426d85d30e4214e421b82210a7e12ac0b285e6836312ec96694a70bce19bc2b540db83620a4c06d85d309b606fc2b581890ade4da42e8429381b6174c26d81bf097614a4bf880ab0342174410ec601118106fe06d85d3014a0fe42f381b10a52174423584ad009a4b34a4c859d2d7615aa0d8c0db0ba6174423592a5123e17b432084ad155e10da06dc071037e017c06d81b12b860ab42ce86b3278906c606d821d08ee0af206dc071037e017cabe81810dda10c40d885d109b61acc2b580db098e0f0206dc09b0ade036a10ec071037e017cabe81812b860ab425d86ed0862011404f829309a613c464a861705ae19041c984bf046a142410e43938c6201c402f863902c2087416184f505f10b5e288839309aa137c0b0845d09150a4e1498631008a027c31c864105ae13d417242938c621bb42188045013e190414984f5057b18e429c41bfab860ab4abe86ed0862011404f80a50b0e06fc0dc83f902ca11dcaca8427057a18c427a8641052513d623b82970f524a2c94b82eb06c65102213c6b30a5612fc2138615095a131cb3c42bd8d6612b4a1b897d1302246c15e85350b5e596c2d042bd80822c62149c2bd052613ec2b08526837b06f4abe44459d2e13bc73543fb8ede0b621aec9530ca5016e5c9963d28a1016632f84fc800b146c262845d0a0617cc2b484ab122e24744918933126e4aa453084450ef2172c2af87930b2a0014003805900b60fec3d3875106ba2e3c27a88f90c421cb222ac56908aa099a292c4ab031251bc0018266890b136c9f8841e89070ae421b421d843a5cda144c3432f21025604a8525120a192c144434f81420d3a224c6b5090615bc224401d803a12121d1c01d07450dfe00e837e8c67007449c4161803a058230ac01d2105184600e908c8c1f00747ac460b803a3d6a06ac01d01a9182600e90d08c0b007486245eb803a42722f3c01d217d174e00e8f548ba3007485e45c9803a3b6a2e1c01d20f916de00e90788b5f007483a45a1803a419a2cfc01d20d1167600e906c8b3300747694593803a3b522c4c01d21a515f600e90ca8adb0074845456b803a42022aac01d210d153600e90848a7300748614535803a41ba295c01d219914a600e90a281a700740694527803a429a27dc01d20d5035e00e80d681a3007406844df803a428226dc01d2125135600e9098899f00747ec44cd803a4222264c01d20ed130e00e907a897f0074838449d803a439224dc01d218d124e00e90ee88fb007485b446f803a427a231c01d21b9114e00e90e0886f00748584427803a435a20fc01d21810fb600e90e28783007485d43bd803a433a1c9c01d212d0d4600e90d4861b00748754303803a436217cc01d21d10b9600e909a85af007484742c3803a42ba15ec01d21490aee00e90da8567007487642a5803a439a14fc01d1ead0a4e00e90a8846b007486f422984522f246d385551b2d08a61148bc70a923672114c53d0a762f320ffc1370d424c4a0f4c7bd2c6107461a28341067a0cc4af8815882671fb49d6861503e103e640284cb0bfa5e4a076c4051665039e00d800f0231018e02f80632b2a0074073823b01f203b439290c281db00740d680ab292e3f64849819d003a1c8c07640f9803a039c11d90bd0c321c94861801d2182420484981ef0bf6074c2348cdc81db431498593a481cf007485e801d2182201440f84cb096e1bb42fc80e708621344ae693071fb2196428c829f212612bc01e813301da31fc358906d0dea050c0cb8507131221ec44a8919015203e421f82350fd6428a099c01d212607cc86081ef210206140e996bf184633bc35885a10491039e00e90c10bf2201440f84cb0dda42ec28d81d10266420404d85710b96256c4ae89272842430c0f480e70e421bbc86241e9803a430428d81d308ba336c14f8ce483a3007486090bb0a36201440f86ed215a51c422e8e5c82670074a4b8fd90af24304402881f0dda2af483681d10266206c9fc833d065a05fc0ae93da8267) (ReplayFast.packedGroup 6 0x922057c03d033e0ffa01ac5d309ae00d405780fb85425ffa057c0991e9e00f407d80af1f4212cc01a8f911f463dec0cf87191f5251b43ae8879129a3d8c05493f12f9e040207dc0ab0e3202bc7d080991e9e00d47c885d309ae3ea4bff8fa3007a089a076c55103c603b2057c0350ba6135c25c80111d5a1c8c1ca81291ef602bc214835501f60494b2640fb9ec6174c7bd8fa90476028426b8fa30aae20147cf815b02862faa057c0991e9e12e42e984d700223ab40948f631ef6065c1ca8fa904765c6c0dd8f9f02b6184c26a8143176a3e8a01acf910d8a02bc07d8fa10216116c01a8f7a82171c642e98723047602647a784af1ee6025c7d486b702163d8c0f08f9f1f4617e42b884cb100a173c27381cf0a362c547ce410b81323d3c257810b1ee503ee7bd8f730ade02647a79311007a1b1401a845b07fe3e7a057cf731f22174c26b80991e9e02ac093875b013f00f425780a922a6220443c82d511b24a2427d40998ba6026425d84d71f4e02d496e83891f16027c7d08f91055e02bc7b194a71ef60c547b9827f1f3d02be2e980991f4e4b747c580b505f6027c7d080fb1ee61d5c7bd8fa30eba1c647d4409f81323e9c2e992dd1f1602d41c484d7259a45047b18f731f22063406e8375070a08841578051256e030416a81cf02ce0a8a04cc5d3013e12ec26b80af0132116c0b680ab2bce070c7c5953b1f22003ca2c94c2813302647bd416d8ba602bc1c491411ee602bc9668f63095a042e7bd96bb1f3d02be25d8fa1015e3d8c19994a7009602ac18a8f7301620ab42248f90815f02bc7d085d327f6247c48e88d92552042c055820114b23e8c27e8f728217174c26b84bb2bce3e2c320810b001e5b4495b40af8ba6116c04f970105b5027e2e984e3097616ac05580af256e03047c882d5039e0adc04f8f63294e4b347b9831504c23e8204fcf910d6a174c05582b7039e12ec04f80eb02da12347d087970a123e2c8e0804d03da3dcc27e816f1ef63e8c01685f7043e202a0b6cf910ba602ac8a08f73033207b2057c5d30b5612ec0078069016202bc15681811f221ad47ce871b1f4a18e422f816d1ec60104431416da94e4b340b645ab9f2212ecaf38f8b0ba6138c25686410216003c95b82d50eb25a4a085c4bb300202bc0e181b71ef63e847b182031ee503d600e80f5021516862888bae8b2b4a343ba829284ff09fc4a693288b1f11ccbfa406b85064742010c5d1003a133c01e85870b1612cc33a850308d210e448e92a90ba6136c1e0819f265211cc2b587232be60084035458b803a16162678525819e136a1d8c559112e0ec208dc56f023513463928538880f12dc2698573080e015a209c4b709a615cc02b8471080f0934108841309a24c4a0fcc57309a629541b284f703f1049625b84d3024a154420395e889a30cf440b441389a65654393847100a5102667386a287a73454686838b1a450df62c685c10b162594303406d80e201b40a08147226d01b603691bc86031b8caea429f8be60fc2102c04d037302842dd416589a2547a07cc165106220ac6a74099896e161c14f84d7040a02647b981f50af245040dc945b2932193c95b97e900261c9c34b8ba502fa0cbc13d837d2e925ea43574099896e0a7ca98809f2b2a135c2ab92cd02b6058c1da85a901323ef47d98f690306141c0a18bed0b562eb204cc1d3013203e4a458f711ede3d9440287ba81f3496422e8fb701f23d9214fc59501b6182a04cc4bb014a16fc0b1829f2a620c0430d8fbb0e4a0262180c163053e135c25d9531076a18649668fc51ece010407c90951f8622bc38d891b006a3e3c1808fbe878b146c22e946a840b1c741d984b70c3254c204ccf4f0bee3dcc0e9951b0312174c26b84bb2a620ed404c858f1ecd02662e984d7097654c41da85bf06663e3c2c24035878a00d42e98fa51f4e135c22f84b909e20ed47ce40358a4a3dcc2e981f31e9e3e947d384d7030a12e4391871909e208ec7d483b51f3a19c432f8c89006a02ac04c8e25042a08145f98ce108122f9c73488291cc9026638c8cb108560dac1b383d31a4e399404c86d5104209242ea8e68806b0e2420980348a4b3dcc25d859509ae54c41da85251f3a3e947d3823b016a1c641c484130ce23ea4214865f1c4914962f886190e461c7430b83b31f823f3c2b785030a49165600e860e876b01a458a956d2fd204ec1da458f9eca3d748f38f6a8b0b3e7c7d18f731f3a1734055439789ae028414883968b0301a4b09455f814200fc37f940502f1156e1a080650d2d15065db820517c514fe5e58bc90a822f32293c1bb0aa113f625d84d70e250f5e26b857f03ca0f5a27dd5df0ab50dde002943a8467205c0f5837680ff06041198a6b00fd139ea0785ca89ab135cc1c44c7803a036c1f644c1886e0adc15a8605003a133a224c375089103ee06e80410a1256fca1580fa881b0cbc34b40f7898a03da05ed5f1017a10cc34b816f04ea00b2079c40d01e502d605a80ab0d7a130416487df0dd64b74390962c891713841bc40c7ac620e1c20380c6816b1fcc05a444b89ae199c93740b5816a02aa1c9d4e3103a0dde2068b32816b00741c986b9093256949c781b7001e49bc3338393093200749c7800f0182073cad281b724de5fa4bfb80b525ba1aec35c84c108961c84bfa94ff02b6116c22c85db0bc6))))) (q (q (q (ReplayFast.packedGroup 6 0x24741e08519126e159407a823b0f1e14e423893d281eb186407a4165819e133c00e846b030e198c2b540c9800e03242e8871902ca133ca4b82390e361c740ed845d08d20ef20edc1870cc613342aa8611095a02ea0c3c3ed0fb215320b2c41f02ca12bc30e85fb2d7a146498383c082cb11a438d85388193001c06485d1003a133c0b2818708e60f020c3c58700c503262c38007019211dc03140c98192133c3e885d107820596257861d083d032611c80c90b120c3424e856108c502ee283814303b5018e03880630935001e26d861309a612dc0038187099e007405d844102ca0334a4b957d0192070caca845b03ce118c18684c30fb215b20f3c6130ae6134c25b81e682cb15cc25b84d3000e061c01480bb0882133c00e86130e3a094c2f2805300e6070c20440bb800e133c30984d3096e02ec13f8165005109fe50380cd0779059638d85390177167400384cf003a18142b984b709a6001c0c382490d62133c06d80bb005210c42c440bb82ca02ec0044165940e570c29582ad0d0102ee2369281028224742e889370a0e02ea003c0cf001209fc145859d019e00240cb84af0c2612dcaca816508b614e42e883c109362404a338917000e5a5a145c59d032e1c6c38c959508b614e421b83110c0909fe23b959484c317e438f421d8c761e4405f420b834208720fec29f083d078e1e082d7083d06d62fd83c4832707cc26d412588d20a7a090c7650f4103c63a387330a25039602f845280f71494004402980521614004403989a208ea01ac58b001100a600e849b01b61812005d2cd099d00262e9807b001600240d98f7b0072049401480351f463e9c05585690bee00f40724099afd209ac937400980f6002c070800901e25f4409082f1013103c601c812500f63dec0cf84b304c200d4007802f009e49bc05482d5110223641d08fa68133002c00484d700f63ab404c81e303be00e40928f7b033e03842598261014200a49cc80c300ce49bc135802f015221e47d18f9128da3ea204cc0e101822ccc554800f00ca0bcc20297d105c1002e7c880291f46049401c9311006a3e9c0058879007a57ea005c0351f4e1ad401c8f7b1ee604942598261012e4a249598b8f28963e740059671293d00e601c8fa080f700e40928261005200d4257807b1f9e3f247cb8f6d0ad24e9c0fe88790bea51b47e9871d1fa101ee01c807b01321c6c1d940999ec604942578261005206949d3887f255202647ca95231f2502660928f6304c24e9c43f92a92cc6116c43c81a500f612bc04b86b50e4a0c545a08451171e3ee4adc8fd480f73d8c09284af007209840148f7b2ea621fc954807b1f8e54047e6407b8072049413086391f6a3e8201cc0391ec63e4403d81930132070401484b7036a03c435a8f7b001204941308fa31f3e3e74105845d1ee65a04b2587c123123e2a03dc0f10d6a04941308fa5007a18e403d88628133135c05084b700125d1c09f8099006a0b440c9812504c21c747bd842906aa3dcc7c88d650155064e01a8fa71f5209fc1458f91024a12d401c826109ae00240148fa31ec6132c0c986cd0ae225f47b992b300764514b2583732f323e2a145c125007a3e4425a8039096e135c00480290c823e8c7b18f8b0996013c16d8f730ae21b4c3b18f7a84ff1acc7cc403985f60c5401c812504c200d47d396ad1f523dcc25a828a807300d47d381251ef6065c075815b062a0bec01c84b704c2002401a8099096a57e444085ed1f3e3ea42fd814304fe08ec9d494552f7a02aa13fc61904fd0c560148fa285f73e7c7bd80351f4e00a47d18125095e09840cb861d0cf23e742c08fa484ff06b413f42dbaa4e0cd2157d2db0ca50a9e1ae91fc853f15a414f420b8bf60f147ce40b7816e2322004c20b0a0200a401a80991f463d3c7d38fa900120ecc151819f1ef50a8e2b484cb0d6612d404b803d064e5b8c2448883122e02a4363843e801300a47d1820b1f52132c01a8fa701323d3c25a803d1ef600243b18f730ae21b4c7c84009854612dc2e984d703ea002422d820b006a3e7c22e8f9d2ada089c97b42a38012116c2e98029157a3e7c0ef845d27ea55b47ce40098a0200d47d3820b1f521acc0148fa31ef602647a784b50ba6566c48f89171242236449196fd11063dcc1518f63228a3e7c1b982611f225744153800905aa2984a028f9c854700d47d380991e9e12d4130975284ff0b445e5420b9ef6049413085010e3a1c6c7cf823b0ee23e94acd84f3123a082c49b868e84c33e4401a82b91f4d000622e800500021b92113c731181100a604c80291e9d0766238970080ff184c3928406805303c43bf8f7b0ba600a40c081970ec629ac7b140299ef600a422d8f9f00fa3e8425b85730c2633d43e085d3069e1ac401e8a0b01e101f60cf81d8805301f4392807d1ef61c6c078823b1f521accaca83b3033e1f1c014407d9f4a174c03e8f9f01e2026433c807f035d01f62e9807d096e0d3c650807d096e0d3c35f80a11f3e1c7402d85730c26134c01a801104a6089c2f2805303f22d6420481c102b6184ca2883db0a2901f67cf80f11f5201f47d2422786620cf41a08017064903c601a8fa680030004078421f800a194a100cdad2c7a14b20c6c41d070d05b635e810082cf11a48d0412786520a4a092c0991e9d042e25c834f0dba1f12080c0a109ae) (ReplayFast.packedGroup 6 0xa43e082790ff200840c88725003d00a60018007096e0d3c35886130ae633d400f81d900fd007e3af801e8043001c0018071096e0d3c35884e10ae6184c52a8021003e4b341688c3f1ae609e436187490c4a18b40e88d6d22fe013c12a825f04b6019c50e841a8043001c30995950e4a104a00ed197003a466200fd10b2726443200ec0030abe000c003813d0631002e00182b5013d001e050800380061c8400f85d100061c64010807101ca002c00e84cf28762474954850300521c8c008853908be12bc00384db0b9208ec057807d0c025a241908567055a15ac18480aa8053000c3918719001614e422f801d099e174411d943b123e21a426d807d09360164104402180061c6401084ef0b0e0074267806300f5008600187230e32004400584410972001c01084d303c215cc02d842914aa08ec014850b03ae0f2c52082488053000c01084d30ae62954a2881930521008600f80350106000c39184b9000e00e42788029062e0082041c00b0882000c25c80070a660edc5b485232b6500a600184b9007200d40038083005216e408685b28053000c3918719000e007c0aa897b093612e425185570051020e005844100061c8c38c80390ba2117401a801d099e12e44c685012b36245c49980ad094615e42ab8029010502b6001801d099e12e400385b919ea07040644039806a007c00187230016110425c8007092e13942dc85b32be604345b48bf10ba100d600187230e324de436b801f006a00a424d4035800e011c00184b9157a07d44bd84e52a7100864f2961117ce52c2005c00b0362000a005c00b09361c64001400b8016000c00e84cf0042332402f40218dda0084001401f806a000a005c6ed0cea000c00e84cf000e01ec39b83c08007174400380390016007c001807b0a7211dc38d8062810711bc2c4856d089a1272040c109022216d201cc0030bcd007e26d84690006001c00f8039099e020c2f38605083e07040408163030a074c0f7852503c6305c044c47300110206003856b015a120c17a849a8073000c01c8006803f000c003801f0102020e30280ab26160674339401f8006001c00f8081899e00e696685e6803f134c0018007007a179c0f98605096e15cc0e082490c721f140ed86b12e51000e30285d10102000c004801f099e136c940891f1186001c25d820b01562b4c29480bf086d000e04085d1000e007c26784bb007255f4a538181010617ac26684690ade4ca41ff894d00064a241bf4083803e133cae182ad007202042e880db01061f34c0f871d0af9020e31c82af0d950206302801f099e036c29c871b0935007e26d819f03b6007c2e885390cf2181200fc03d033e12cc2c38007015221f443f891b255217441d18605086e56a437293292586121400f8009078215ac2b38139084900e60de8006805307bc2b584db083e020c11d400784a6001c01487190e3a0024066859d09b6066c01986050a7208ec284846d04ed001e26d859d000e03343918719003a133c25985390476008422f80bb0ba1001e2ce85d1000e144409280f50c2e207c0668039037e136c2558901123a24dc23485050c02050ca3396bd075e2d3c7268bfd01b2146423980870102022495e81130cfe39da092c0cd024a05840c38165054a17ac23486010d0d05960668125030e06fc0b285ff057a0e920b2c2f909be05943008166830f061c25587e3054a0acc0eac4690175058609280cd02c20aec3e38234830f17ac3e384de82c306fc0b082e50bd6106431c84870d2905860b082bb0c720c0a0b2c2f90c720aca0b0c1bf02c2180c17c82b30d2a121c20c4161837e0e92092c0cd0992167c2db85c30c721f1c301812502ce12fa092c181033e061a066c27f0b3a07f40df80cd099e049428488ab09b619d439282c300920a5c11a86f92e460d42092c0cd099e136c2ce81fd037e1424455891512a2246c9c686310a5207cc02484f4819b007438d80cd08de036c2f540cd83fa03d426984bb019a185c503871b003a16740df80410a12181406d84630b12124c22e827681eb0494267801d02c203d42db80db0e36130a07ac161024a133c00e82530956174402081d50472548c14f894d08d61174004871b140e03d40b24239837e07f638d802883ab131c38d849c82c3001c2e8816104a6049426781d503fa007429c841f054e18120fec1bf001200a4ad4846b028a247449b871d047214e20eac125099e007412980070ba205842d784c90b6e194c06d891d09864aa42bd871d0b85049612985d1024a0024ad4891d255212ac0ea81a52a46107a0eac12503aa0022092c28b024a174412985af0b2616641bb853503fa53dc26187250e42170ca6885b6851704942e882530b5e164c2cc83770a6a07f4a7b84c3012e12ac00381612b36245cb7187210b6d07f609285d104a616bc2b484c908d202bc2cf412584a61744003816103fa069401e8539024a107a0fec1fd08ba06941e0841f29ee126c151827f8e4218120fec1a5007a07f2129c0070bcd08e6bbe823a83b7120c30241bf830206940c3d57d099d032e06581b702b62eba0b2c4ab0ad20c342c484c512de11f207ac0db0c11032626080aa800f136c2ce858701920024003849b019e133c00e81bf0c09001e2e880c90012050400380cf08d6133c0b2801d0a0e0104302841f095a52242fd861d2d7a)) (q (ReplayFast.packedGroup 6 0x1b42778d3880db1444069814b047622349cf806d092a1e3c213406d9c063a146518e7e80c3144432880611c5e14dc2778e3c80c314ec6fe8f431c59016600180452b4611dcabe95c3069a52cc02c815d06e20db40308e391a3637fc7a18e3680c3086c2778d391d163a247028da31d190166001805d0057022c4f29778801b000c04880bf09c200240ad802b0182003ca9d928303920f3c321800d0a22052c2a04033af6a21aa006c003017e0244004802b162a138459982d50182003c941953b0392187c164818100a244fc04d90ff0066037402c91c3230246340b482210019016602c917d22ea45ec2b781690962227408d862b0f8e460c38e918480b3461c06e803301360884a1796928057000c0048091097602fc02c8147028a0184a988511236601b41c4861f016a43f4ab0802b2baa190403a8d3280db46cc28891070012072488091c10e02558403a8c2c80c3002402c8147028a441c05f80910006002430b806d0be2051c89f814509c213bc1da910308ca15bc004803707e2196c0ca87c7016a171202cc00303d6056c004809109761384030953b0a22003c95b80590bae040427786ff174a052c5dd807917d90166001809109c2018406284bb238202cc05f9531060201640728479021a1b6438c812702010436788851102b645240a5863917fd039639082cc80b3000c04884bb00c24704a98956101660c04288815b296656940a58bfd17762ffc07284710e361a9c02c9313131903d629b8bbc80c3056c28880610bb6052c0048bfb01ea13bc6468bed0a8a300a07acbbb00f213bc5f640618006001c2888091017e07241c480b50c3e07ac0ad84bb09c216fca9895d502962ff45ff956117760394238871b0e4a1a9c1268c03102e301c413806081cb45fc300924280c31a144ee899d2796582c5ef8383077230140308be2819b06341ef40c582b6052c2d04091810a3b8c0018091019a185ca5980bf038e05ec0428511018a056c0ae927706e22adc63e8c970bba326c06cc8290475024600180cd017e071c0bd80850122002455b85db0a223b8c64885470555033600194b3017e071c0bd808501b203340488009156e073c2888ee31926085c2ac913f1fbe2e7480b40d9a4ee14447718c9318fa086c80740cd817e071c0bd8085018b14447718bae8123051c0a28fde810b000c0528511012200242de88a7038e0314042805f2236000c55b81cf0b7a12bc8ac92332d7619ac38c845b08ba188c0a6921a810b000c55b81cf296616f428186011926185c2ee85db0476326c98380cd010a050c8aa8baf08ba49dcbb58686819b43cc88b845d035503160018091001216f455b913f018a43fc00181cf02a2546c5ce80dd076222ba062c5bf00be00748e24091814a01c40d7846b019e12bc01e91b30872247444c8917251243fc001815102d22c5489f8091014102fe04f80a18346000a04fc0030afe079415085bd0142018c048809f0976031405f80c92ea2056c28880cd02962edc5f684e9040e2ff2064d5592aae4102062c003013e12ec03180910b7a00241eb82a103ca138406295b7073610a4168835509d235dc06787d6818b000c04f84bb01420a8406282d106962422062c0030b7a0284066851102b6052c5e3409f800603142bf80d88123000c2de87dd0006031416f857f03ca0244064813702fe027cadb83810e86036ea599312813f000c062857f013e036637f8100813f000c1508091014a031406481372f6e02840e680b903ca15fc0bf83c30a2216f40ad809f09da03345e58bcf0e8a2f1a066c643001103260038003014a03142de8009054215fc0f284e1298e17bc1b7828102b613a4b268909041a02e43218bc48123000c00380c5014216f4004857f03ca138406494c70bde0dbc140815b0a2212ec274901501223f7a064c003014216f400483d70afe079428c81372f6e0324ba881b71fbe407c80b9015095617fcb5440c9800603140f2857f02fe0b7c2708551288a13b427c40c5ae86000a05fc009017711ac230921281734674056c0b9201d028600380030afe0bdc0f284e1096e184caf4803f298e268c14086bf049e149c0fc409f878e501a041c0032c9a24240ba80032f6e06ec0f2857f02fe138407694450b5a464203dd64f0005018eb60800280b716fc2c3801f232a000c25b834f0c2615cc23586d719e9007e00f918680a7141c1bd40398006184c25b84e10ae607143e2807303b900a600180072966565430984b709c215cc238872500ae1024989401f803a007c0018007096e0d3c30984e10052014c05581c100721f12029c003096e01641a782270a2651441b2805303890166003822e80a7000c00384b7069e184c270803984f21fb436184070c525f8c20987268043000c0038613096e13842b980208053000c0038613096e13842b992cd0156070c010c7c500e61fb402b401f800e000c25b834f0d6244fc270801d07120dd409f80210052007c0758199006a2c54a0281cf05aa07b201ac007000612dc1a7861309c2093420386c3042203c4029945110221d82014c003000e12dc1a782270c261384004805d2b8a163c619869706a60934203807f065e09ec16886c3103e1e846b78cf90c4a35c46b687530189007e00180210c2612dc612801e80430adc8ce401f800e000c1ba8389096e0d3c11386b109c2) (q (ReplayFast.packedGroup 6 0x48a20d3c5bf0976064c39280f304761c6c914880502b630420cdc725047617f48ca418b88c2141c13040cb800a062c0659220831712ec23080710a0e051438b84790be20782065c0eb019505d68ec92a5247d05068bb97b9233d032e0c980710976131423085bf0c6e0a040ad8479244a2fbc0f08619047603cc5fc85c7100a0d5c25692810caa47ba002c0bb0b0e03ac0078509006e00148cc819b058a099c240858701d6003c0c580052332066c2558509028209cc9fd80cf207a485c1628687123a226449b8917124601c4a8485190a22488c0ad80cb075e2ff4055878d034e0c8c1d6822902ea0b1c8eb42c58b0e003c8cc8601244500169fd891d255254048c98ef11dda00148ca418ba7f624749548899122e248c07582c52a02115c8c9913f098a062cb7842c5a2b65a348cc42c38dfe07d2042c28101e6021215ed65104a90aee1948292856f12dc0e087ed0f89077e23881de856b0ab41d583e5015500c690a922f207648cc01892308567064c11a82a482d70f8c1f0830b059d03ee0cc80fa816702ac059923f22ba47d4224922e8167064c15980b305aa06dc0e7939302d50ace23f96ad243647dc922848705f902ce9c9921b016649120b5d21b22be47dc92295bb06ea05aa07cc0f908850abe3128cfc85535dfc69641e783260aa43da8583020102062b983b6800f001c04040bd800e079a001c003000e02f2155c44b00050aa61c9800285270a4c001418d800e0632076c0ed000508ce11980028217042c00141d983b2000a152c69700050a8e0038595000504060808002818f031c00142a1869e000a102c20500050a46003848b00050a3e1cb80028517001c203407f800e01fa07dc0fb00050936003824c829f001c0a7406f800e01ba140c5a9000509fe00382d884fb0d2c001413f800e04fa01fc007007d09ee00384d884f31e640014277800e1bca138c007080509ae003855684bf5bfc00141b98372000a118c23100050956219800282b305640014017800e005a129c00705fd093e65880028493001c1774245800e0bb2120c00705d508e60038270846b0aa4001422f800e0a42108c0071e5d04c60988002841b5f8c001420bafd2000a104d4b30005080eb88800283ff518400141fdae02000a0f9d599000507be946800283db4e6400141eba1e2000a0f2c0070501078eae2800283c354c400141dfab72000a088c00702210776003827c83b7001c13c41d7800e09aa0e9ca6b0005030e061800283a34adc00141bf800e0902033c067000504260038108837b0b7c00141bb800e091202ec05d000500b6003802c836f2ccc00140c18182000a0d8d26f0005068e0f280028343077c001419989c2000a0cac4dd0005064e26b800280d301a40014175a46248e490d828f224103de2b880f681eb34e43b38d1901ea05d40c98d3081b7000c06d85a88237046c73741938a7a34da012c0250326304c4188bea8327208c4158be88323001c1fd41878006039c08c96c501810616338800282ff001c0018557049a08ca0b4c169000503d607a8bbe82eb153c2a18d2e81eb03d45dd416d86e2102a066c0072c52033204cc003000e135c04c4169a1224c0434b41658ab6000a0b0c00300ce09bc9374151a07602ac0d0900e8047008c80b85f320290536197833b085503ce00380030a1a03cc5994143868a0cfc0f8413d80064c949374139894a04e441688271066392209cc139105620c474f41399c8a208c7234129996e403a093cdbd1b7e20b46d84095800e0b1404a41258ed6000a02bc003000e135c309857300ad046e22288291c51044e80c900520a606ac82b410d9ffa404c82481ab2095039603a8bdb17c20e2c5f440d986625132069c007103a1ed41d440d1897a04a2062cb15000502dea028002816b1314b72851b0aa624a2059c46724fd028e27580a2810b2014232851b016d0196001806503be0302036c0030972160c0b64059ae5a498c8f240259822303c4128be4801f000c0078025121257940bd802b0a220164910911900da1424042406d8006446455b806d039e116c048cb9d22ad0216004815b02822eba036c0030092568a02cc02b23290096001809109fa187c0e4400f80b2000c00780910eae02d41c481c8801f000c270800f19621c8c015802500c210ac004832f2b8a1c64ac84025ab4a10a2007c007000612e401584e100da02143ab80b5071204fc0e4953b001e00941c88719081a0c4a012c38903320092042c085012302fc0e34085800e000c03684b909c20de4391890902f6144438c82330296326c64c8c7d104a08ea036c06d000612e43ab80b50712072437380b280db000c01585110e4601840048ab70b7a1c6439082e702f6071cb1e814b193631f406c8c9680c34654067903880b300ac8ca80030056488488c814b23a6489c1cc819b1156080c81c84fd22ad00ae00180070b7e021405f8091097600340388ab72b8a0e34abe95c3008a0d340e483db0a22568c3c0861f08ee164401591b322fe3a0471680d111164f2cb0a8e830bc20a02015c0070006003402e8091140e0114a5980bf2afa072430f8781018607fc38e95a30a2200ac00380030122003405f957d0392570c1ed83d50a22187c1c680452b4616443c0871d00ba281ca5980c303fe0d3402c847708b62adc0e78071010a05741b8836d00c2) (ReplayFast.packedGroup 6 0x456a005c005032607cc00881fd0526059400580630a5e1cd43a394cd0145002e00281fd09d6001400581ef044603140c98293065201a410580b7174a05940388211044e2d7400e92f7299a14bc3938061001a04cc01c401d809e05a412e830b05a1002e0f7832f018a064c149832900d2082c05b8ba502ca07cc25d95e5009a0814050821103ae0a8c113810516ba0eea002c071003a001400584bb30024b84a53804b03024a0c1568021006611e402a92dd0b2e02cc02882aa80ab00140058071006600841fc84ab00b600740259283055a12ecc0080ab294e01548fa915d031e4902035c01b01be095202ac07100660a6c0108185001612ec00e98010156529c0028193027e0154a55924302a6344202ac05b00aa02ec010800b003a012c94182ad0976600405594a7095601ac8fc8dfb23b901ae25586272296063c8e4405b817600cc005801d00964a0c1568005242a48648e884ab00d65c1c11091ec8067008400584bb003a60040028083017617c4002800b003a12ecc008021010619d405594a700fe00cc30b805b0ad230aa019c00b09760074c0094a700964a0c33a80050042020c03f856702025b1c0558071032608ec214861b2b3a082404280952816025c04d89e500661f2c8cb922106aa051c0a98bdc813701c400584bb000a0074c0080210106186c10480970e42006435482a8812f0dc40af409584761c8427786a9023502160a78232810712ec0c981e10e4a07ec353823b085205fc09c407f8042002c00e804b25060ab425d92e10302600405594a7000a00dc038819302ca04fc03f9215232e48848ac91f102a6016c9198055028e0ff435b86170ee610a41aa892d17ba55dc971815f06e2147470483491356382a03fc4ab07e2484c8ab91ef031e48a2010c71b0041016e90a9197244248b41fe9158806703941e94021801612ec00e804b25c2600400280710e32547423c871d1f1e078411d86a90ffa10a411885f1023658445c98be72fae0064298811e8017001400590372076008481e840120710086005900f000a40ec019809f004100ce005900f000a40ec0508021a0724f34b6c8ff8800b00740058193096e4b34010803300b6001481e820900ae184c2b980db16b21c840a48408800b002c00e92cd00b6410c81c8021047640dc02a8461000a20142fc80b501ee073c1ac405b8e3600ce005801d259a01c401987190636245c4919037207205e4b72903c8067064c038800b003a4b3481f903708c23afc25b80112086066c0c2865f2f7203448108ff9012a40a4055813f06ea11e470940218016007496690370e4a1c74391819a803b002c0028071222e3f8c25d91190042446c019911f08f200740f08619047500ce38d8005222e4464010911b0e4a08ec8918033223a1c8403f4033800a445c88c80212236002c7f188050bd217e405a8571039e1914879402180e2161c200800d22390076002800b1fc6445c2308037003a448c8898719224212b431c8237043a02ac30f9110803b573cbdc912125ba4442005c0050016033c87f400b8066007405280cf0016467402d919f010602140108060810b1ad48c340839de6118425b819302c607d40958083232a1afcb7283c9124a5c148bb405b819e002c8ce801d096e064cae786b323361c9411d91950042058c1018085010500862c384af012e44fc1af80208017033c779801d03260044068913f00b61c64390919b028202548c3800b0155016e0678011003a064c77980d1227e1c8c11d80a700b646642b891950bd21c648cf401d814a01c401981af019e00748ce80cf0136245c4918719233e595c352409b814a56a4030401d819e029403881af00c2029401b95a9080224848cc8883003a02b4afc4033819e464a00ec18103a603ba002c00501960074075800f24590076065801d00e2488caca803308f21c84913403381960074911959500e21b1404d401d819601c400e803301aa033c041d199010644fa06ac0dd2b2a0b7406a40dda472456c133903c806700740c584610196001403886c50066033c06a915b207a5a2ca2d91d703625bbc8f940d5ab2a026e0bc807f08f100ce8cc8083003d00760c580cb000a058c019801d0d8a008600f9198803b032c002818b006600740108899123a026c23d95068137062c0658033000a0074010889910ea152c2308507006e247421e88931246596404d402181ba051428380eb006e11d431f8181015600848cc409b819600140c58033003a014c06e809b028a141c25b805508c200dc038889311322254491885f123a21d44a49597088e10f42a582690a3208b406a888d1122232c4b682870aca17c430681e1103e11e402b8721247100ce04d81450a0e0154230803710d6060cb5d948b0066224c44c88950f7e11ec256892310ea2524acb854b040e19ec2b2835b0ea609920c5c0cb000a01c490b921523265654041845b22aa484c23c96bb0e4212b490d40cb8196464c0658005242a484c2358663019e455481b968b136a516c8e8864f036247b4b77921a819700dc038846100aa13140658507028a146c38b818b27de17c411d84a9051a07820cdd03f2086573c82040cb819601820add0ad2c7206da065c46101d601c406587250476062c0cd86430b7e12ec0c9872501e608ec07581a702b60982133c64f1369098638d84ef2f86)))) (q (q (ReplayFast.packedGroup 6 0x31d432f905b203a06ac8044029833201743cf80c0800f0014003401f828215cc25b8613012a007c034833106720cf41a0815901a20794af8401f828215cc3098095096e0a840a4801f0052514404b81c5022e01cc1b980c905a22c42039c3cb1d823abc1ba8eb4805315cc30987b300e620da00fc1410ae6184c3d98029096e001c0cc9039131a007c039883904a501ce25b82a10ae6184c3d987b5046a1fa432e401f8c26263404b81c5003e12dc15085730c26025400883ca803f161c2df80c905a2007c0a3853e80d305042b98613012a02f4090807328a2025c5ac81c500d20454083809880e740e40a080070052184c0a4858706e616fc0a785b100e602dc3f480c905a2007c0a38bcb1786084c5d440b78ae6184c04a84b7054202dc08583cb05e20e3c760414f8ae6184c04a828f01920b4428a4121818a0484a28872513d1048639288b4818b0484bfd9450817b00a40a08613000e05242c385bf207202f406482d1003e051c5e5821b178502f61958141096e0a8435d80c5017a0712014c1410052001a05ec5730c26025425b82a107960a3a014c19904123084197802900d201441524029ab2a02f438787210051001e2b9819900ba04cc25b86130412565410582a1012a022437f80a502a2011c0a780f7000e009c0eb4151896e0a8430981c500e600e432e414f826612dc15086ff00ba06641058047174a022a0a4c141033210a4002824f00722c142118047029104960cc805d0056011c1058b05024905261b3808a8283066481c800500ba052401580470182053c0ee81cf20223b0c0a08ffa829f3fe40a4802b06ea017402381dd033203040e7900d1d6e05020a4d0010f62411a0a2c3691841050608d845b035504fe044811a827b0cbc19682e281cb012407280df011d04ce0c9805d03a104ae5d28168824b4ddc045410b821602da091c4ef0237017402380c103a204160478c2700110236044812480e301c414e4009811a0022047c08f0011022e04580088127024c00440fd82aa002207bc157001103b614a800881cb0a5c0044087810e002206fc477001101160228008808f011c00440498092002202ec05d001103769758200800312ac00040d78c260a2a05ec7190179035622e845481a3066419240cb832a0a8a062c61303f101be24c806e817709f40e640b7896e09ea035c0e100d50216042826a816b1e140b640b38d3204f202bc4b700ad02b6076813e814f14dc1be40a583320932051c517066d028636d82ae8137077c0ec4097896e1f12046c05d0119023e02e808e81170174045409583322952048c1f31e71020e00280d680ff068c89f4063800a002416a81e280c307cc79b405386ce10aa019c227299a144a010c04f0449002e65b80fd032e446a002c00b000a014c358807f041a116c238808300661f0436b831f004205d491f891f095a5632010c033000a01fc106847100c6014c36b872710a2020c18f87c100160184038956109de0a0c69d8d1f04364674010919e8067001403f820d09de11c402984a1016e01a401982b30e460242019c00b00a6001403f820d08e2018401984ab0b0e020c038956109de116c0318037063e10ec48e8937012a0a0c69d8d470b1a198469940958326001403484590a320834238845b244a466c0a386010f25018636a842c8067020c0058071000a01fc106956109de11c422d819300d2116402984a1092203140e781f30022025403d80970b6600cc18f863d079648948ae919b2916447a019c00500fe083427780530942124404b85b9030216cc0c9806908b201c4062800b08e25584041809500f6116c05b82d503e60044019922522ba466c0a387bf223e0f2c0304033800a01fc106845b09de014c2508491012e16cc2808037087a247c43480c5032601a422c8071001611c4ab08083012a178c03d85bf0506352469d8691104e1e3411d80330e464a1400f82171781025e0418005018a064c034807f08b204ec0058071041a55842778471245e490c91091970c7a34ec0a3821b17824b7c68f4095ab1216cc9179243244248b48cb863d0bf634ea041c00500fe0834277847100a6128405b806901060acc39186d701231af419798110f460534019408380c6002c8ee800500fe083423891d923a613bc22d819300d2116402984a1092203140e7872723b612b49409727082a245c3e0808323ae01ec8bb914b035619ac8ea9111056e4b34aaa4083926614640e785bf099656242d991d505d245da029c005018a014c03fc06304be0012029c0690326014a031c00500ab02dc37f805480c3476491f94c323e9016e0d290fe801b054405581a9033a465a005c005001603140c9871905760014005805b00c212e40c9872304761c64390812508b64b7406281cf00d2082c05b82b30422005c5d2832f04461b6436a86d704b61e8c0918259009e04e4388839d001e05f400640618972064c38c8069041602dc0f98061045e08441498ba50db21b5434940618576031202dc00b0972001439084ef0249002e00280690016584c0ec400b8016001405b86ff000a002c02ac0b7018a01a40c9870300a7083422c84eb06520842028c0b7096e1bfc13b403390ba04e411d4021895a1052006c00d223640ec8ac805324410036382800c803b11b42359224801b00340489118801b00dc14f911d07de) (q (ReplayFast.packedGroup 6 0x36e0c9813101a604cc0ae813d01af029c01fc4b7007e078206ac13304ea0d0c0c9813100ba011c0888109020e0d9403540d380ba064c10581330022037c38d82a5174a0d0c049811b2ee9034613a83f52ee9029e30c861300ba064c10580c1026612dc01484ef01a20b0c393409580ba10b40df8049011502066d58da51b3636e40538db680af012404f4029800a00a201dc047011500a625e80290e420232014c05d0e32004425e803b0fea064c391813304160a9402b8ba506865c6c0fa93ad079600a2036d775012500ee0408723085203ec2bc805d0e3212f40c9813300e201b40f381010566082c01d813d0db21b5c0b09775005204e4045921100920c4c04a408180ba1c8c02bc71903260304155808100ad0346bc380d90012024c02496ea8103064c3c591c70102036c27b828e80e31c84099813d0f45019e033805d29f24c041b080708007064c0d880c1008a54ec9418003014208d40b9825480ab2124b1e401b896e064c0f0801b026200fe02a84b703261c3c0f581330dfe00fc0fa82548037064c25b871d019e01540f080c300361c3c0f581330092027c045820b0182032c37f809b1aae1e8c06881f50aee26340f880c70b461694050824902720f8c11f85628037001400d40d18ae61eca00dc049013e006a067c0f30dfa0a82059c24f0855006e00d84b700aa078422d871d018600d40c9870f03d6489481c87a30266012404580c10166176437f809b1aae024401f81f504aa2e04050824b245632742d38138803712dc02a81e1009e006c387808a819700440c9820b2c56030200dc4b703c2015400d80cb009e1c74061819300a602c402e8133005a06fc0dd85d901364b3c11f922b2712168c09c40cb809e1c3c057401b896e064c00d806b03621bfc1504053849e014a020c503019601047f680d51fcd032e14f869f07e10326002808a817b001402e40b980be48ca01bc03708d617fc32d40b789721b7408040b182c201c2051c70701a500d601a800503260174099804501be082c38d804d974a023a01ac4bb0326028c966800500ba04cc02280c12a7602c4a4c80a10386095405c82a1009a1bfc01a404dad16013496680550195028e051951d0172003c00280bc81470014af2804d0326017409980c10416028c00182a5174a02dc00740a38e3a030c972804d0326017406080a10266028c30f95e5097610a43fe80c904aa072405781ff0f46033c2eb809a819f1e1c0f0813908b63c047a28eeb01e23d22064c19300ba030409984bb02e6026a05ec4bb0326017402280c1041654ec05880a128ad02e61668020816f09d4084808a815f03dc04fc0ed0115027637f810081230004028c2ad00434a0c00280448003000425780c919960ab402882b923de0014072809123ea0084889871d0172075411d40218002014415c91ef1996032400280e523ea11a415680911e163c1c78680110326046c0449703004213fc1bb80b923e603c404f914e80430c2c0c9805d018202dc0e080210579014691380c919960ab402880050123064c02e813300920a9409e826f04ea022c9e8824080a3000425780c919960ab404884b70e3a08ec0289239000a3ca402e80e5011a48fc05c921b03aa06d4890802122bd014605b871b2b2a01443874091800200f46659231012248e404f80b9136e033c072923f085e457a048c0110002064c6658569012202e405780cf08b60174068813281231dec75183770121000605c8ccb01ae40e40899031013a02f482c8ecf1d9a03c4085900720ca02fc35b905f00024e8c8278fe3009e06e2089c46b08d20394830410b817a035c82c90390c023b440c980c919960ab40789007013e417c032856927463f8c027830b2cee06cc0708107006e05143b4865a820f017407b809881e3064c2b781ab0312073c9b4805d0181035e05c80bd0326332c814809d0d6a004481d8ebf1d723af481c800500ba0394060903f039e11a40d58ff900f640f400082a7206e04fc09440d18092041406040bda07202e466582ad017a40f400280b6817b12dc0c980c919960ab42fd80d104761fb40d68ff90cc63f8c18581c1056a02f41f340d18b7e001440f819301ca023481f85212f2e0a04a9e878f077d02f6210818c814b12dc1508613014a035c36187ed056e03c4a2840b7896e0a840c9805d02660394024820b0dfe089c5ae812a81430cc409a812f0492022c11e82708137040415986ff0e4d025e03280c3068d02562118381074d01a6005805b8252016c8cb402b8a220b3c665814b188900a6bba84ef0125007e014801f0af212dc080813303c2037c37f80a10055007e2bc84b7020204cc00f802903c2037c37f8727109200aa00fc007003e40e404a80298c3210a40998579096e040416884ef0dfe01a40144095826615e425b810105a2078406f86ff032601741058133012a01240954095aaaa2fd49774069832612dc0ed85792f0a0402015c007003e15e425b8101032601741058133207200cc171813d01920b4411391732eea08a430c89f280531c9c07280292bba56f40494029aaaa2c4200fc4b70326017406081a10a66026c0464007817e001c0e58a11003e066481c802b000a017409280c1039e00a4635809500d21c741aa900e812b011c02e81dd023631b4039c45d04f101a681c845b0112037c0868113030a) (ReplayFast.packedGroup 6 0x76301800901221c8425c803d033e007404691d323a2140c1cf86e4803b024439082b123ea18f40b391ee8037403c8c382b122ed00660288008802f12e428185ff006e3344390808d2f2d005600980b8801f064c00f40098026002440f8019003600e49b28013002a003c40f84bb002e007402580050326207c02e813300de030403b804c803b12ec01c881f0052078409c89e50d4e01bc07c8be700ea009200ac013097600e40c9881f0c3603cc01481e10272279435380f917ce009403a80450029006e00c8009103e006c0108029000a004c40f861b003a015403781388053004c9b24021832602fc002803f0266011c01080e319e6064c02e820b0266004416882cb05c62e9425c82910686022cad880e8804333cc019401b8032002400d8021000a00440c9881f00b61e1c014405b903e01bc0c9805d018204cc104801100b601dc38c804700d20b3c05781fe80ef04e42eb84ed0139016e40f806f008e016c026813880df011c00881930f0a005406f811a809b064c02e820b026613bc026405b83260174060881f00b6175c05b80130022064c034811b09d201bc080406980261cbc39c87f680b700440c9881f0dce1c9c06f811b00af299c0f040218036064c035800500ba082c010813300670174023802d04ea0a92010c0130042207c30d801b0022064c0618719059e013c002805d01ca02bc060801501424c741a3869b02710086009801b032601ac40f80f302b6244c019848f09725ec40b582cf07aa013c01088192596047cbc38707036d008620781bd036d006e01080570036001400ec01d0265015e02b80210326207c01f80f3122612e41f082cf04a2090c12383050482032202bc0130042064c40f800f0067587422781b68043004c40f805507b6008402980130a22015c0198c7c80af004c2888057105600cc64d40578026324c107805a80ab004c288881f007e186c029805500ae39f44128e7a80af20ac4188e8680ab38cc71888231c55014e009814a807f004c007402f8026207c09c8021801e186a00cc0130012064c40f95ed085202cc02983d106d60da400c802f0c36129c01c8021006500e616480348067004c034402f8026003c40f819300a602cc1b48021800a00ea00cc013032602cc1b4824f188657b400c800f0026039c08e81b12596604200cc19301660da407984b909760b3c00280568013004c0c9881f003202f41058021000a0024059805306d60da4049808b008e003c034861b005e049c27580f2805f53940bb8c508013004c0028193017a06c4008881f00121e1c00e800f0053005c275811a803b064c40f870702b500260098019103e007400980191b0a0024628820f0042064c05e80c100f600bc50880290f8200ca014c81f15aa502c1f34009802600646c28021000a064c05e80c10022207c01485bf001e082403d81cb005e36c42ed8da900122b543c2812280130e24002804701d6064c05e820b03620f646b1803917a2002404582150a3e27942a48dbc8067004c01991968073011c008884b01ee34d407f8dbd048a368429d8f18806701fcb34900e805f004c6c2821b043100a60098019103e007600e861b1b6100760098d850436465c2fa91988033004c0c98019049e207c2148ceb017a030400e8333001e515cb01401d8026064c05e80c10362006440f80b306d2014c0a68ceb003a093c40180050126022c06f84ef09d6011c04d8069001e166c287401d8326006440f836b0165006640f80290066006456b801d105200bc6c88039007e02c403b836d179900fe276801300ba05840c9933b003236d46c8803f04fe1c64152403f8ede1f3a01cc01309da4cec00c8db51b22064c39081910f9d00760098029103e006456b933b0066200c0c98d771b02209c6bf92eb0d0613b400e8721032210d46bc401d803236046bb80110326489400e855d0a8a01740998bc31af603043c58c268067207c35584ef005e35f441388231b024c846c1402f904a20ac4148daf26fa36b2014c803103e00a4277802f105620a46d686a701b900be017881f178633ec6be8075104e208c06f8d812c7a360a017c81f005e35f441388231b0207dc6c1402f903e209441588292e6636ba014c005002600bc0c980290262023c023800f2eb2004c414882b103e186c6d6402f802600a4401881f19f635dc03c808f008e003c0178d81104e186c975402f832604c4bac4029800a024a00fc0f3002f064c0428813002e1c1c2f081b6803702ec009c005002500565f380190115004e01480d301aa029c0098727018600fc19880150116006c14c40158052034c06a805d0326030405380130e4e00fc09a80950266068425b80c3013607a42ba857719d604ec1a283310dfe033c02a808d264a082c0088091006a005402380490c5e0b3c3a6801f0fc204e40668b730eee020200fc1c506260e3c055401381aa034c25b808d00ba064c1058133005200d438e8ba50116011c009807b014a00e2009c029006a035402e8193041604cc38e8ba50116012416780d300260254023802f027a05940538055096e0234992809101460aac2bc81ad03ea02b42118257003e1ac4a66803310ba060462087c1244a282cb878db280ab12dc02a80d70e3a04f4bfd80c522e60aaa06bc0290e4e1e8c198803e81ab034c02e81930262036c06a80d70549))) (q (ReplayFast.packedGroup 6 0x44281804d00250046000804f09e5003e001801d00d60014000800d02861c7401f8ef31e0a3ca400a82bf0021003600c8023005600b47928009000200a4002800300460064015802d00960124033845b001e0154017800c805b00040278678805701ac048402380d60244035923f000201ac00c8023005611a403e8efe804700a40028003000201ac024801900ce116c013807d2339006603592250032489c0358091000200a40028003009218e401b824b08b6117c030806680334894011802d2e5a0062016c06b0046478c31e80188047043c00040198002001401b824b2cea116c22f806100ca014a000c06b006a00140008019008e00fa00cc001004602f481c845b0032000403d900f01e23fe2011c01d00520014001861700ae019a000c009000240f2004c06b0069000605e8029000a01a403580390032016c0008047006240e401682750012022406f8023003600ec019805f209a413c02e82a7083654da019c06907ee256c4ae8919124e5e94372402380d600643bd8ed104f23a8410f8eca801300a40028003003240e428180670f1609e4021955e80030014001805b2072008c01980510012022402c804100ba19b42778001025a27646204041803201140204009803a000c00280bd006600247268859025a394c0498bed02c20d9c2a480cb1c95016e02d800508b60194039903880b702f401c8029000a116c017805b174a01b2035c723003901a60e78002807302f401c4003817a000a014c005026500860c98028802300440c98020803f064c00f406780220412032c1930022046a018c19300d5004e00980308047004c011405f8026043202ec19300c9016e0c982a480b3064c14040558026017a028c01307d5013e00980ee8017004c005404d80260162025c013144d0116009817a8087004c39e40398326082a01bc01322d100ce00985108057004c7a34001800238aa013c0132461009600991f08033004c81d40178026465a006c01324c900260008e1e800f004c8ea400383260302000c01d0e4600d40068003003a00240028725002e1c8c0c980110032011c02e8027004a00b403580070e3a00540008020804f004c78e8f291e323afc160826c804b009c0018005008e002400d803b0056009408c402b8026000c0028027003600ec0998275003a002400b872303260174060820b008e00440e5817100ca07b420d809f023e0b4c9658c8f093d00a60138187004b50944bf401b808e03f4083401781560026002801d0e4a064c02e8003008e04cc004801d0052005c00d808b004a042200dc193003500a618380290076058414c4029832601740998239004b09d401240178026005c0c9805d0416000c023813300120ccc00e80110822335407b80290e460b3c1ee4029808e01741fa82890055005e001804703261cbc187801701c206cc03281070231005e001830f003a1f9c398819300ba00241998411018e29241ef4009800a000c199800920720074185804f04560e2407580110326003402e813301ca02bc00b802904160224015802f05c60aac5d2803304c609d430b808b077604dc084810301ea086c107828518cd00be38e801c80570174105802e8013000c00e87230616013c0088193001a001402e8133015e082c004801708b600a4015802f812e007a015c19f03260174105804f015e04cc048802b04121c7404c8ba5077618c4125402b833e064c02e80c1041602440359787023e14042794029832601741a180258e3a0a9200bc19300ba082c099804f002e023a010c19f0032003c03e92268013004c00281930006039400e872301220044006820f003248bc33992308007001402e803f0012000c01a4009803a1c8c004974f00490026009800d00a6144410a820f0042064c02e80c1003a2ebc0e681c702e2058c00483d501222f1a004c00d042a2f7c2088bd5005e00241c4800d042a086c5fe883b180e53cc9dc896a804b004c006820f004200ac0098193026200340ae8363002204cc02e80c1184e5dd405a803f04165e1c02985110436008400e8411039a05cc0b8816f004a021c014802f859e0f7a014c38907b602440048d5f1ad2367467f8d8707d21a2420b4025832601740608133002204140168089050219b416796290fb618b4048810109d23662010c013007e064c02e80c1041600340728511041e08540298021004a5e1c0c9801d009204cc38e801e804b004c024819300ba0304008809f01162ebc0b081ed038d008600980530a221e24397873b0f0a3c94ba7864d1806300433b8bfe803f017410582a5174a0344045401d801208ea00dc05d041604cc00bc71d1749003e33984f30a064892006c009001a0e2418e8911111e020a006c00904761c8c00980ab000a467401a900f001a0b04007917701ca466c33c9194801f004c8ce80ab232e1f3403183f3230d000e39080028013002400b881f01221c640c9800500ba0a940a6820b02662e9425c800f00e200bc0238017027213bc002808e802f00241568193002e024400d80c302c2007436f8168803b005c00280488037004c00d81930012024425c81db103e0ab400b93850e32019c152401b80121c84048401988b6046c0f987af1e31005e00980090032006c04880050e422fdc3e0801d204240fc021863d0026180c81c8167002e4f342b480bf2079) (q (ReplayFast.packedGroup 3 0x6940cf90fe8013001c0c08011002e00240054011800a000c05e804707ea0a24007c003001e02f40028039001a011c1fa80e10036026401d950d0041001e0358091000201ac03184af007a02a444088d90022009c003969300490046000806b001a12bc01e80a910fe4aa4008850323fa59d48eb8641247100460358001000a12bc01e80a910fa246c913839923a63c641e6824b2232116c032400f80ba000a006c0bf00070074392800300720014004806b001a006400780d90e2a5e1c14c80930076116c0228091000201ac12584f30a060132007c01d0012018c002806b001e003400c871d007e019422d80890056) (ReplayFast.packedGroup 1 0x30052001400e800100921c7400f4001800201a40068007030200240cf800b001e18cc77c982f1df9002e00080070012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37371 : (runProg 6 (evenMask 217) (s37371,get4 s37371 0) p37371).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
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
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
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
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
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
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [24, 58] 0 1 (by decide))
  have Z5942 := (m.poolC false [53] [24, 58] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [58] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [58] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6403 := (m.poolC false [20, 23] [58] 0 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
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
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h24 h34 h80 h85 h88 h98 h104 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s37371 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3210,Z6926,(R u1 Z3 1)⟩,⟨Z783,Z4124,(R Z7620 u85 85),Z783⟩,⟨(R u91 Z1585 91),Z5024,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2448,Z5606,Z2448,Z2448⟩⟩,⟨⟨Z176,Z3378,(R (R Z7056 u24 24) u88 88),Z176⟩,⟨Z989,Z4284,Z989,Z989⟩,⟨(R u37 Z1879 37),Z5146,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2657,Z5805,Z2657,Z2657⟩⟩,⟨⟨Z488,Z3594,(R Z7191 u80 80),Z488⟩,⟨Z1330,Z4480,Z1330,Z1330⟩,⟨Z2117,Z5321,Z2117,Z2117⟩,⟨(R u120 Z2837 120),(R Z6348 u80 80),(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨Z671,Z3813,(R Z7408 u80 80),Z671⟩,⟨(R Z1495 u85 85),Z4666,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u101 Z2320 101),Z5461,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z6786 u80 80) u108 108),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3265,(R (R Z6947 u24 24) u88 88),(R u65 Z28 65)⟩,⟨(R u1 Z836 1),Z4160,(R (R (R Z7667 u24 24) u88 88) u108 108),(R u1 Z836 1)⟩,⟨Z1636,Z5071,Z1636,Z1636⟩,⟨(R u57 Z2499 57),Z5709,(R u57 Z2499 57),(R u57 Z2499 57)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3433,(R Z7081 u80 80),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1044,Z4336,Z1044,Z1044⟩,⟨(R u101 Z1901 101),Z5172,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u120 Z2686 120),Z5878,(R u120 Z2686 120),(R u120 Z2686 120)⟩⟩,⟨⟨Z510,Z3641,(R (R Z7235 u24 24) u88 88),Z510⟩,⟨(R u27 Z1365 27),Z4522,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2194,Z5370,Z2194,Z2194⟩,⟨(R u120 (R u104 Z2897 104) 120),(R (R Z6476 u24 24) u88 88),(R u120 (R u104 Z2897 104) 120),(R u120 (R u104 Z2897 104) 120)⟩⟩,⟨⟨Z687,Z3860,(R (R (R Z7433 u24 24) u80 80) u88 88),Z687⟩,⟨Z1512,Z4726,Z1512,Z1512⟩,⟨Z2359,Z5480,Z2359,Z2359⟩,⟨(R Z3102 u108 108),(R (R Z6823 u24 24) u88 88),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3297,(R (R Z6979 u24 24) u88 88),(R u34 (R u1 Z44 1) 34)⟩,⟨Z913,Z4198,(R (R Z7683 u24 24) u88 88),Z913⟩,⟨Z1765,Z5091,Z1765,Z1765⟩,⟨(R u34 Z2560 34),Z5737,(R u34 Z2560 34),(R u34 Z2560 34)⟩⟩,⟨⟨(R Z348 u72 72),Z3491,(R (R Z7113 u24 24) u88 88),(R Z348 u72 72)⟩,⟨Z1115,Z4382,Z1115,Z1115⟩,⟨(R u101 Z1941 101),Z5206,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u101 Z2740 101),Z6058,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z576,Z3719,(R Z7296 u80 80),Z576⟩,⟨(R u91 Z1390 91),Z4566,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2229,Z5402,Z2229,Z2229⟩,⟨(R u121 Z2939 121),(R Z6640 u108 108),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z716,Z3883,(R Z7475 u80 80),Z716⟩,⟨Z1533,Z4946,Z1533,Z1533⟩,⟨Z2388,Z5511,Z2388,Z2388⟩,⟨Z3158,(R Z6866 u108 108),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3321,Z7031,(R u65 Z117 65)⟩,⟨Z935,Z4230,Z7836,Z935⟩,⟨(R u34 Z1822 34),Z5114,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨Z2616,Z5774,Z2616,Z2616⟩⟩,⟨⟨(R u65 Z437 65),Z3540,Z7161,(R u65 Z437 65)⟩,⟨(R (R Z1195 u85 85) u88 88),Z4420,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u101 Z1999 101),Z5272,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u120 Z2791 120),(R (R Z6186 u24 24) u88 88),(R u120 Z2791 120),(R u120 Z2791 120)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z3755,(R (R Z7341 u24 24) u88 88),(R (R Z617 u80 80) u108 108)⟩,⟨(R u91 Z1422 91),Z4618,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2245,Z5441,Z2245,Z2245⟩,⟨(R u57 Z2955 57),Z6750,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z763,Z4084,Z7537,Z763⟩,⟨Z1549,Z5000,Z1549,Z1549⟩,⟨Z2424,Z5552,Z2424,Z2424⟩,⟨Z3194,Z6903,Z3194,Z3194⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3233,Z6930,(R u1 Z10 1)⟩,⟨Z787,Z4132,(R (R Z7638 u24 24) u88 88),Z787⟩,⟨(R u91 Z1592 91),Z5029,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2457 u40 40),Z5654,(R Z2457 u40 40),(R Z2457 u40 40)⟩⟩,⟨⟨Z187,Z3390,Z7065,Z187⟩,⟨(R Z1012 u24 24),Z4296,(R Z1012 u24 24),(R Z1012 u24 24)⟩,⟨(R u37 (R Z1888 u33 33) 37),Z5152,(R u37 (R Z1888 u33 33) 37),(R u37 (R Z1888 u33 33) 37)⟩,⟨Z2667,Z5817,Z2667,Z2667⟩⟩,⟨⟨Z496,Z3613,(R Z7197 u80 80),Z496⟩,⟨Z1347,Z4490,Z1347,Z1347⟩,⟨(R u34 Z2135 34),Z5334,(R u34 Z2135 34),(R u34 Z2135 34)⟩,⟨Z2843,(R (R (R Z6402 u24 24) u85 85) u88 88),Z2843,Z2843⟩⟩,⟨⟨Z675,Z3820,(R (R Z7412 u80 80) u85 85),Z675⟩,⟨Z1500,Z4676,Z1500,Z1500⟩,⟨Z2335,Z5465,Z2335,Z2335⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z6792 u80 80),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3271,(R (R (R Z6959 u24 24) u85 85) u88 88),(R u65 Z32 65)⟩,⟨(R Z878 u85 85),Z4168,(R (R (R Z7671 u24 24) u88 88) u108 108),(R Z878 u85 85)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5076,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u121 Z2525 121),Z5715,(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨Z272,Z3439,Z7090,Z272⟩,⟨Z1067,Z4346,Z1067,Z1067⟩,⟨Z1905,Z5178,Z1905,Z1905⟩,⟨(R u120 Z2691 120),(R Z5971 u80 80),(R u120 Z2691 120),(R u120 Z2691 120)⟩⟩,⟨⟨(R u27 Z522 27),Z3647,Z7242,(R u27 Z522 27)⟩,⟨(R u27 Z1377 27),Z4530,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2211,Z5377,Z2211,Z2211⟩,⟨(R u57 Z2916 57),(R (R Z6484 u24 24) u88 88),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z691,Z3864,(R (R Z7454 u80 80) u108 108),Z691⟩,⟨Z1516,Z4906,Z1516,Z1516⟩,⟨Z2367,Z5487,Z2367,Z2367⟩,⟨(R u57 Z3112 57),(R (R Z6827 u24 24) u88 88),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u120 Z3301 120),(R Z7002 u108 108),(R u65 Z64 65)⟩,⟨Z921,Z4206,(R (R Z7687 u24 24) u88 88),Z921⟩,⟨(R Z1788 u33 33),Z5096,(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨Z2580,Z5752,Z2580,Z2580⟩⟩,⟨⟨(R u8 Z354 8),Z3509,(R (R Z7117 u24 24) u88 88),(R u8 Z354 8)⟩,⟨Z1141,Z4392,Z1141,Z1141⟩,⟨(R u37 Z1971 37),Z5214,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R Z2774 u56 56),Z6080,(R Z2774 u56 56),(R Z2774 u56 56)⟩⟩,⟨⟨Z586,Z3726,(R Z7304 u80 80),Z586⟩,⟨Z1394,Z4584,Z1394,Z1394⟩,⟨Z2233,Z5407,Z2233,Z2233⟩,⟨(R u121 Z2943 121),Z6672,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z720 u80 80),Z4054,(R (R (R Z7489 u24 24) u85 85) u88 88),(R Z720 u80 80)⟩,⟨Z1537,Z4958,Z1537,Z1537⟩,⟨Z2401,Z5532,Z2401,Z2401⟩,⟨Z3173,Z6871,Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3326,(R Z7038 u80 80),(R u65 Z127 65)⟩,⟨(R u27 Z945 27),Z4244,Z7850,(R u27 Z945 27)⟩,⟨(R u34 Z1832 34),Z5125,(R u34 Z1832 34),(R u34 Z1832 34)⟩,⟨Z2639,Z5782,Z2639,Z2639⟩⟩,⟨⟨Z455,Z3568,Z7169,Z455⟩,⟨(R Z1199 u88 88),Z4436,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u104 Z2048 104),Z5279,(R u104 Z2048 104),(R u104 Z2048 104)⟩,⟨Z2797,(R (R Z6248 u24 24) u88 88),Z2797,Z2797⟩⟩,⟨⟨Z640,Z3762,(R Z7377 u108 108),Z640⟩,⟨(R u91 Z1426 91),Z4626,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u37 Z2278 37),Z5445,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2975 121),Z6759,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z768,Z4094,Z7565,Z768⟩,⟨(R u27 Z1554 27),Z5010,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2431,Z5570,Z2431,Z2431⟩,⟨Z3198,(R Z6910 u108 108),Z3198,Z3198⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3247,(R Z6935 u80 80),(R u65 Z20 65)⟩,⟨(R u8 Z792 8),Z4142,(R (R Z7642 u24 24) u88 88),(R u8 Z792 8)⟩,⟨Z1606,Z5041,Z1606,Z1606⟩,⟨(R Z2461 u40 40),Z5664,(R Z2461 u40 40),(R Z2461 u40 40)⟩⟩,⟨⟨Z191,Z3399,(R (R Z7069 u80 80) u85 85),Z191⟩,⟨Z1018,Z4316,Z1018,Z1018⟩,⟨(R u101 Z1892 101),Z5157,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R Z2673 u56 56),Z5829,(R Z2673 u56 56),(R Z2673 u56 56)⟩⟩,⟨⟨Z500,Z3617,(R (R Z7203 u24 24) u88 88),Z500⟩,⟨Z1353,Z4506,Z1353,Z1353⟩,⟨(R (R Z2165 u98 98) u108 108),Z5358,(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨Z2852,(R (R Z6452 u24 24) u88 88),Z2852,Z2852⟩⟩,⟨⟨Z679,Z3825,(R (R (R Z7423 u24 24) u80 80) u88 88),Z679⟩,⟨Z1504,Z4688,Z1504,Z1504⟩,⟨Z2345,Z5470,Z2345,Z2345⟩,⟨Z3073,(R (R (R Z6806 u24 24) u85 85) u88 88),Z3073,Z3073⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3280,(R Z6968 u85 85),(R u1 Z36 1)⟩,⟨Z896,Z4180,(R (R Z7675 u24 24) u88 88),Z896⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5082,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2541,Z5723,Z2541,Z2541⟩⟩,⟨⟨(R Z296 u72 72),Z3446,(R (R (R Z7095 u24 24) u85 85) u88 88),(R Z296 u72 72)⟩,⟨Z1101,Z4360,Z1101,Z1101⟩,⟨(R u37 Z1913 37),Z5185,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2700,(R Z6044 u80 80),Z2700,Z2700⟩⟩,⟨⟨(R u91 Z546 91),Z3663,(R Z7272 u108 108),(R u91 Z546 91)⟩,⟨(R u91 Z1381 91),Z4544,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2220 u108 108),Z5383,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2931 121),(R (R Z6491 u24 24) u88 88),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z702,Z3874,(R Z7460 u80 80),Z702⟩,⟨Z1520,Z4913,Z1520,Z1520⟩,⟨Z2374,Z5493,Z2374,Z2374⟩,⟨(R u121 Z3137 121),Z6850,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨Z88,(R u120 Z3305 120),(R Z7016 u108 108),Z88⟩,⟨Z926,Z4214,(R Z7776 u108 108),Z926⟩,⟨Z1811,Z5101,Z1811,Z1811⟩,⟨(R Z2590 u98 98),Z5756,(R Z2590 u98 98),(R Z2590 u98 98)⟩⟩,⟨⟨(R (R u8 Z375 8) u40 40),Z3517,Z7142,(R (R u8 Z375 8) u40 40)⟩,⟨(R (R Z1145 u85 85) u88 88),Z4400,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R u104 (R u101 Z1985 101) 104),Z5221,(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨Z2778,Z6092,Z2778,Z2778⟩⟩,⟨⟨Z590,Z3745,(R Z7330 u85 85),Z590⟩,⟨(R u27 Z1398 27),Z4596,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2237,Z5421,Z2237,Z2237⟩,⟨(R u57 Z2947 57),Z6722,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z726,Z4064,(R (R Z7503 u24 24) u88 88),Z726⟩,⟨Z1541,Z4965,Z1541,Z1541⟩,⟨Z2407,Z5540,Z2407,Z2407⟩,⟨Z3181,Z6881,Z3181,Z3181⟩⟩⟩,⟨⟨⟨Z141,Z3341,(R Z7046 u108 108),Z141⟩,⟨(R u91 Z970 91),Z4252,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u104 Z1850 104),Z5131,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2645,Z5789,Z2645,Z2645⟩⟩,⟨⟨Z475,Z3574,(R Z7173 u80 80),Z475⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4448,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u104 (R Z2059 u72 72) 104),Z5304,(R u104 (R Z2059 u72 72) 104),(R u104 (R Z2059 u72 72) 104)⟩,⟨Z2821,(R (R (R Z6303 u24 24) u80 80) u88 88),Z2821,Z2821⟩⟩,⟨⟨Z647,Z3780,Z7384,Z647⟩,⟨(R u91 Z1430 91),Z4644,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u37 Z2291 37),Z5451,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2979 121),Z6763,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z773 u80 80),Z4104,(R (R (R Z7572 u24 24) u85 85) u88 88),(R Z773 u80 80)⟩,⟨(R u27 Z1564 27),Z5014,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2435,Z5576,Z2435,Z2435⟩,⟨Z3202,Z6914,Z3202,Z3202⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3260,(R Z6942 u80 80),(R u65 Z24 65)⟩,⟨Z796,Z4150,(R (R Z7656 u24 24) u88 88),Z796⟩,⟨Z1629,Z5065,Z1629,Z1629⟩,⟨(R u104 Z2475 104),Z5678,(R u104 Z2475 104),(R u104 Z2475 104)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3417,(R (R Z7075 u80 80) u108 108),(R u37 (R u1 Z207 1) 37)⟩,⟨(R Z1037 u88 88),Z4326,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u101 Z1896 101),Z5163,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u120 Z2679 120),Z5851,(R u120 Z2679 120),(R u120 Z2679 120)⟩⟩,⟨⟨Z506,Z3633,(R (R (R Z7231 u24 24) u88 88) u108 108),Z506⟩,⟨Z1357,Z4514,Z1357,Z1357⟩,⟨Z2170,Z5364,Z2170,Z2170⟩,⟨(R u120 (R u104 Z2888 104) 120),(R (R (R Z6468 u24 24) u88 88) u108 108),(R u120 (R u104 Z2888 104) 120),(R u120 (R u104 Z2888 104) 120)⟩⟩,⟨⟨Z683,Z3841,(R (R (R Z7429 u24 24) u80 80) u88 88),Z683⟩,⟨Z1508,Z4704,Z1508,Z1508⟩,⟨Z2352,Z5474,Z2352,Z2352⟩,⟨Z3077,(R Z6816 u85 85),Z3077,Z3077⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u120 Z3292 120),(R (R (R Z6975 u24 24) u88 88) u108 108),(R u1 Z40 1)⟩,⟨Z908,Z4188,(R (R Z7679 u24 24) u88 88),Z908⟩,⟨(R u34 (R Z1734 u33 33) 34),Z5087,(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,⟨(R u34 Z2553 34),Z5729,(R u34 Z2553 34),(R u34 Z2553 34)⟩⟩,⟨⟨(R u8 Z308 8),Z3464,(R (R Z7107 u24 24) u88 88),(R u8 Z308 8)⟩,⟨Z1105,Z4368,Z1105,Z1105⟩,⟨(R u104 (R u101 Z1934 101) 104),Z5193,(R u104 (R u101 Z1934 101) 104),(R u104 (R u101 Z1934 101) 104)⟩,⟨(R u101 Z2729 101),(R (R Z6053 u24 24) u88 88),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u91 Z555 91),Z3670,Z7279,(R u91 Z555 91)⟩,⟨(R u91 Z1385 91),Z4552,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2225,Z5394,Z2225,Z2225⟩,⟨(R u121 Z2935 121),Z6592,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z706,Z3879,(R (R Z7471 u80 80) u108 108),Z706⟩,⟨Z1529,Z4937,Z1529,Z1529⟩,⟨Z2379,Z5498,Z2379,Z2379⟩,⟨(R u121 Z3144 121),Z6855,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3309,Z7024,(R u1 Z103 1)⟩,⟨Z931,Z4222,(R Z7781 u108 108),Z931⟩,⟨Z1817,Z5106,Z1817,Z1817⟩,⟨Z2594,Z5763,Z2594,Z2594⟩⟩,⟨⟨Z406,Z3524,(R Z7154 u108 108),Z406⟩,⟨(R Z1169 u24 24),Z4412,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u101 Z1995 101),Z5266,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u120 Z2783 120),(R (R Z6122 u24 24) u88 88),(R u120 Z2783 120),(R u120 Z2783 120)⟩⟩,⟨⟨(R Z612 u80 80),Z3750,(R (R Z7337 u24 24) u88 88),(R Z612 u80 80)⟩,⟨(R u27 Z1402 27),Z4610,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2241,Z5429,Z2241,Z2241⟩,⟨(R u57 Z2951 57),Z6745,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z739,Z4074,(R (R Z7508 u24 24) u88 88),Z739⟩,⟨Z1545,Z4988,Z1545,Z1545⟩,⟨Z2414,Z5546,Z2414,Z2414⟩,⟨Z3187,(R (R Z6889 u24 24) u88 88),Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3372,Z7050,(R u8 Z160 8)⟩,⟨(R u91 Z979 91),Z4268,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R Z1868 u98 98) u108 108),Z5136,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨Z2650,Z5799,Z2650,Z2650⟩⟩,⟨⟨Z482,Z3579,Z7182,Z482⟩,⟨Z1307,Z4468,Z1307,Z1307⟩,⟨(R u121 Z2096 121),Z5315,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R Z2830 u56 56),(R (R Z6324 u80 80) u108 108),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z666,Z3792,(R Z7400 u80 80),Z666⟩,⟨Z1470,Z4652,Z1470,Z1470⟩,⟨(R u101 Z2311 101),Z5455,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z2998,(R Z6779 u80 80),Z2998,Z2998⟩⟩,⟨⟨Z778,Z4116,(R (R (R Z7576 u24 24) u85 85) u88 88),Z778⟩,⟨(R u27 Z1571 27),Z5020,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2441,Z5587,Z2441,Z2441⟩,⟨Z3206,(R (R Z6920 u24 24) u88 88),Z3206,Z3206⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3211,Z6927,(R u1 Z5 1)⟩,⟨Z784,Z4126,(R (R Z7634 u24 24) u88 88),Z784⟩,⟨(R u91 Z1586 91),Z5026,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2451,Z5622,Z2451,Z2451⟩⟩,⟨⟨Z177,Z3380,(R Z7061 u108 108),Z177⟩,⟨Z1005,Z4288,Z1005,Z1005⟩,⟨(R u37 Z1880 37),Z5148,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2661,Z5806,Z2661,Z2661⟩⟩,⟨⟨Z489,Z3595,(R Z7193 u80 80),Z489⟩,⟨Z1331,Z4484,Z1331,Z1331⟩,⟨(R u34 Z2128 34),Z5326,(R u34 Z2128 34),(R u34 Z2128 34)⟩,⟨(R u120 Z2839 120),(R (R Z6354 u24 24) u88 88),(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨Z672,Z3816,(R Z7409 u80 80),Z672⟩,⟨Z1496,Z4668,Z1496,Z1496⟩,⟨(R u101 Z2322 101),Z5462,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z6787 u80 80),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3267,Z6953,(R u65 Z29 65)⟩,⟨(R u65 Z859 65),Z4162,(R (R (R Z7668 u24 24) u88 88) u108 108),(R u65 Z859 65)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5072,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u121 Z2516 121),Z5710,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3434,(R (R Z7083 u24 24) u88 88),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1063,Z4340,Z1063,Z1063⟩,⟨(R u101 Z1902 101),Z5175,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2687,Z5942,Z2687,Z2687⟩⟩,⟨⟨Z511,Z3642,(R (R Z7236 u24 24) u88 88),Z511⟩,⟨(R u27 Z1371 27),Z4524,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2195,Z5371,Z2195,Z2195⟩,⟨(R u120 (R u104 Z2899 104) 120),(R (R Z6478 u24 24) u88 88),(R u120 (R u104 Z2899 104) 120),(R u120 (R u104 Z2899 104) 120)⟩⟩,⟨⟨Z688,Z3861,(R Z7438 u80 80),Z688⟩,⟨Z1513,Z4728,Z1513,Z1513⟩,⟨Z2361,Z5481,Z2361,Z2361⟩,⟨(R Z3103 u108 108),(R (R Z6824 u24 24) u88 88),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),(R u120 Z3298 120),(R (R Z6980 u24 24) u88 88),(R u34 (R u1 Z45 1) 34)⟩,⟨Z914,Z4200,(R (R Z7684 u24 24) u88 88),Z914⟩,⟨Z1773,Z5092,Z1773,Z1773⟩,⟨Z2563,Z5741,Z2563,Z2563⟩⟩,⟨⟨(R Z349 u72 72),Z3495,(R (R Z7114 u24 24) u88 88),(R Z349 u72 72)⟩,⟨Z1138,Z4384,Z1138,Z1138⟩,⟨Z1958,Z5207,Z1958,Z1958⟩,⟨(R Z2748 u85 85),Z6060,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z578,Z3721,(R (R Z7300 u80 80) u108 108),Z578⟩,⟨(R u91 Z1391 91),Z4568,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2230,Z5403,Z2230,Z2230⟩,⟨(R u121 Z2940 121),(R Z6644 u108 108),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z717,Z3888,(R Z7476 u80 80),Z717⟩,⟨Z1534,Z4955,Z1534,Z1534⟩,⟨Z2389,Z5515,Z2389,Z2389⟩,⟨Z3166,(R Z6867 u108 108),Z3166,Z3166⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3322,Z7033,(R u65 Z118 65)⟩,⟨Z936,Z4232,Z7837,Z936⟩,⟨Z1826,Z5115,Z1826,Z1826⟩,⟨Z2618,Z5776,Z2618,Z2618⟩⟩,⟨⟨(R u65 Z441 65),Z3563,Z7164,(R u65 Z441 65)⟩,⟨(R (R Z1196 u85 85) u88 88),Z4424,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u101 Z2000 101),Z5274,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u120 Z2792 120),(R Z6208 u108 108),(R u120 Z2792 120),(R u120 Z2792 120)⟩⟩,⟨⟨Z618,Z3756,(R (R Z7342 u24 24) u88 88),Z618⟩,⟨(R u91 Z1423 91),Z4620,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2246,Z5442,Z2246,Z2246⟩,⟨(R u57 Z2956 57),(R (R Z6752 u24 24) u88 88),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z764,Z4088,(R Z7549 u108 108),Z764⟩,⟨Z1550,Z5003,Z1550,Z1550⟩,⟨Z2427,Z5557,Z2427,Z2427⟩,⟨Z3195,(R (R Z6905 u24 24) u88 88),Z3195,Z3195⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3234,(R Z6932 u80 80),(R u1 Z15 1)⟩,⟨(R u8 Z788 8),Z4134,(R (R Z7639 u24 24) u88 88),(R u8 Z788 8)⟩,⟨(R u91 Z1596 91),Z5033,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2458,Z5660,Z2458,Z2458⟩⟩,⟨⟨(R Z188 u72 72),Z3392,Z7066,(R Z188 u72 72)⟩,⟨Z1013,Z4304,Z1013,Z1013⟩,⟨(R u101 Z1889 101),Z5154,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R Z2668 u56 56),Z5820,(R Z2668 u56 56),(R Z2668 u56 56)⟩⟩,⟨⟨Z497,Z3614,(R Z7198 u80 80),Z497⟩,⟨Z1350,Z4492,Z1350,Z1350⟩,⟨Z2150,Z5337,Z2150,Z2150⟩,⟨Z2845,(R (R (R Z6403 u24 24) u85 85) u88 88),Z2845,Z2845⟩⟩,⟨⟨Z676,Z3821,(R (R Z7419 u80 80) u85 85),Z676⟩,⟨Z1501,Z4682,Z1501,Z1501⟩,⟨Z2339,Z5466,Z2339,Z2339⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z6794 u24 24) u88 88),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3274,(R Z6960 u85 85),(R u65 Z33 65)⟩,⟨Z883,Z4170,(R (R (R Z7672 u24 24) u88 88) u108 108),Z883⟩,⟨(R (R Z1657 u80 80) u88 88),Z5078,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u121 Z2529 121),Z5718,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨Z290,Z3441,Z7091,Z290⟩,⟨Z1068,Z4348,Z1068,Z1068⟩,⟨(R u37 (R u34 Z1910 34) 37),Z5180,(R u37 (R u34 Z1910 34) 37),(R u37 (R u34 Z1910 34) 37)⟩,⟨(R u120 Z2692 120),(R (R Z5982 u24 24) u88 88),(R u120 Z2692 120),(R u120 Z2692 120)⟩⟩,⟨⟨(R u27 Z531 27),Z3649,(R Z7258 u108 108),(R u27 Z531 27)⟩,⟨(R u91 Z1378 91),Z4532,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2214,Z5379,Z2214,Z2214⟩,⟨(R u57 Z2917 57),(R (R Z6486 u24 24) u88 88),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z694,Z3866,(R Z7456 u80 80),Z694⟩,⟨Z1517,Z4908,Z1517,Z1517⟩,⟨Z2368,Z5488,Z2368,Z2368⟩,⟨(R u57 Z3118 57),(R (R Z6828 u24 24) u88 88),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3302,Z7003,(R u65 Z66 65)⟩,⟨Z922,Z4208,(R Z7714 u108 108),Z922⟩,⟨Z1799,Z5097,Z1799,Z1799⟩,⟨Z2585,Z5753,Z2585,Z2585⟩⟩,⟨⟨(R u8 Z355 8),Z3510,Z7126,(R u8 Z355 8)⟩,⟨(R (R Z1142 u85 85) u88 88),Z4394,(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R u37 Z1972 37),Z5215,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z2775 u56 56),Z6088,(R Z2775 u56 56),(R Z2775 u56 56)⟩⟩,⟨⟨Z587,Z3729,(R (R Z7308 u24 24) u88 88),Z587⟩,⟨(R u27 Z1395 27),Z4588,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2234,Z5409,Z2234,Z2234⟩,⟨(R u121 Z2944 121),Z6698,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z721 u80 80),Z4056,(R Z7490 u85 85),(R Z721 u80 80)⟩,⟨Z1538,Z4959,Z1538,Z1538⟩,⟨Z2403,Z5533,Z2403,Z2403⟩,⟨Z3174,Z6872,Z3174,Z3174⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3327,Z7039,(R u65 Z129 65)⟩,⟨(R u27 Z954 27),Z4246,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u34 Z1833 34),Z5127,(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨Z2641,Z5786,Z2641,Z2641⟩⟩,⟨⟨Z459,Z3569,Z7170,Z459⟩,⟨(R Z1200 u85 85),Z4440,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u120 (R u104 Z2049 104) 120),Z5283,(R u120 (R u104 Z2049 104) 120),(R u120 (R u104 Z2049 104) 120)⟩,⟨Z2804,Z6292,Z2804,Z2804⟩⟩,⟨⟨Z642,Z3763,(R Z7378 u108 108),Z642⟩,⟨(R u91 Z1427 91),Z4628,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u37 Z2281 37),Z5446,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2976 121),Z6760,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z770,Z4096,(R (R (R Z7567 u24 24) u85 85) u88 88),Z770⟩,⟨(R u27 Z1558 27),Z5011,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2432,Z5572,Z2432,Z2432⟩,⟨Z3199,Z6911,Z3199,Z3199⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3257,(R Z6937 u80 80),(R u65 Z21 65)⟩,⟨Z793,Z4144,(R (R (R Z7653 u24 24) u88 88) u108 108),Z793⟩,⟨Z1622,Z5056,Z1622,Z1622⟩,⟨(R u104 Z2463 104),Z5667,(R u104 Z2463 104),(R u104 Z2463 104)⟩⟩,⟨⟨(R Z192 u72 72),Z3412,(R (R (R Z7070 u24 24) u80 80) u88 88),(R Z192 u72 72)⟩,⟨Z1025,Z4320,Z1025,Z1025⟩,⟨(R u101 Z1893 101),Z5158,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u120 Z2674 120),Z5841,(R u120 Z2674 120),(R u120 Z2674 120)⟩⟩,⟨⟨Z501,Z3619,(R (R (R Z7215 u24 24) u85 85) u88 88),Z501⟩,⟨Z1354,Z4508,Z1354,Z1354⟩,⟨(R (R Z2167 u98 98) u108 108),Z5360,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨Z2858,(R (R Z6458 u24 24) u88 88),Z2858,Z2858⟩⟩,⟨⟨Z680,Z3830,(R (R (R Z7425 u24 24) u80 80) u88 88),Z680⟩,⟨Z1505,Z4690,Z1505,Z1505⟩,⟨Z2348,Z5471,Z2348,Z2348⟩,⟨Z3074,(R (R Z6811 u85 85) u108 108),Z3074,Z3074⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3283,(R Z6970 u85 85),(R u1 Z37 1)⟩,⟨Z898,Z4182,(R (R Z7676 u24 24) u88 88),Z898⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5083,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u34 Z2544 34),Z5724,(R u34 Z2544 34),(R u34 Z2544 34)⟩⟩,⟨⟨(R Z297 u72 72),Z3447,(R (R Z7100 u85 85) u108 108),(R Z297 u72 72)⟩,⟨Z1102,Z4362,Z1102,Z1102⟩,⟨(R u37 Z1914 37),Z5190,(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨(R u37 Z2703 37),Z6048,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u91 Z548 91),Z3665,(R Z7274 u108 108),(R u91 Z548 91)⟩,⟨(R u91 Z1382 91),Z4546,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2221 u108 108),Z5384,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2932 121),(R (R Z6492 u24 24) u88 88),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z703,Z3875,(R (R Z7468 u80 80) u108 108),Z703⟩,⟨Z1521,Z4915,Z1521,Z1521⟩,⟨Z2376,Z5494,Z2376,Z2376⟩,⟨(R u121 Z3138 121),Z6851,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3306,(R Z7018 u108 108),(R u1 Z89 1)⟩,⟨Z927,Z4216,(R Z7777 u108 108),Z927⟩,⟨Z1812,Z5103,Z1812,Z1812⟩,⟨(R Z2591 u98 98),Z5758,(R Z2591 u98 98),(R Z2591 u98 98)⟩⟩,⟨⟨(R (R (R u8 Z376 8) u24 24) u40 40),Z3519,Z7143,(R (R (R u8 Z376 8) u24 24) u40 40)⟩,⟨(R Z1147 u88 88),Z4402,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u104 (R u101 Z1986 101) 104),Z5225,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨(R Z2779 u56 56),Z6101,(R Z2779 u56 56),(R Z2779 u56 56)⟩⟩,⟨⟨Z591,Z3746,(R (R Z7332 u24 24) u88 88),Z591⟩,⟨(R u27 Z1399 27),Z4598,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2238,Z5422,Z2238,Z2238⟩,⟨(R u57 Z2948 57),(R Z6724 u108 108),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z728,Z4066,(R (R (R Z7505 u24 24) u88 88) u108 108),Z728⟩,⟨Z1542,Z4970,Z1542,Z1542⟩,⟨Z2409,Z5542,Z2409,Z2409⟩,⟨Z3183,Z6882,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u8 Z153 8),Z3352,Z7047,(R u8 Z153 8)⟩,⟨(R u91 Z971 91),Z4256,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u104 Z1851 104),Z5132,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2646,Z5793,Z2646,Z2646⟩⟩,⟨⟨Z478,Z3575,(R (R Z7176 u24 24) u88 88),Z478⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4452,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u57 Z2067 57),Z5310,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2824,(R (R (R Z6304 u24 24) u80 80) u88 88),Z2824,Z2824⟩⟩,⟨⟨Z648,Z3784,Z7385,Z648⟩,⟨Z1447,Z4646,Z1447,Z1447⟩,⟨(R u101 Z2304 101),Z5452,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2980 121),(R (R Z6767 u24 24) u88 88),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z774 u80 80),Z4110,(R (R (R Z7573 u24 24) u85 85) u88 88),(R Z774 u80 80)⟩,⟨(R u27 Z1565 27),Z5016,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2436,Z5578,Z2436,Z2436⟩,⟨Z3203,(R Z6917 u80 80),Z3203,Z3203⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3262,(R Z6943 u80 80),(R u65 Z25 65)⟩,⟨(R u8 Z797 8),Z4152,(R (R Z7657 u24 24) u88 88),(R u8 Z797 8)⟩,⟨(R Z1630 u24 24),Z5066,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R (R Z2484 u80 80) u108 108),Z5691,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3418,(R Z7078 u80 80),(R u37 (R u1 Z212 1) 37)⟩,⟨(R Z1038 u88 88),Z4328,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u101 Z1897 101),Z5164,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u120 Z2680 120),Z5852,(R u120 Z2680 120),(R u120 Z2680 120)⟩⟩,⟨⟨Z507,Z3635,(R (R Z7232 u24 24) u88 88),Z507⟩,⟨Z1358,Z4516,Z1358,Z1358⟩,⟨Z2175,Z5365,Z2175,Z2175⟩,⟨(R u120 (R u104 Z2891 104) 120),(R (R Z6470 u24 24) u88 88),(R u120 (R u104 Z2891 104) 120),(R u120 (R u104 Z2891 104) 120)⟩⟩,⟨⟨Z684,Z3854,(R (R (R Z7430 u24 24) u80 80) u88 88),Z684⟩,⟨Z1509,Z4708,Z1509,Z1509⟩,⟨Z2353,Z5475,Z2353,Z2353⟩,⟨(R Z3099 u108 108),(R (R Z6818 u24 24) u88 88),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3293,(R (R Z6976 u24 24) u88 88),(R u1 Z41 1)⟩,⟨Z909,Z4190,(R (R Z7680 u24 24) u88 88),Z909⟩,⟨(R u34 (R Z1735 u33 33) 34),Z5088,(R u34 (R Z1735 u33 33) 34),(R u34 (R Z1735 u33 33) 34)⟩,⟨Z2554,Z5731,Z2554,Z2554⟩⟩,⟨⟨Z326,Z3465,(R (R Z7109 u24 24) u88 88),Z326⟩,⟨Z1112,Z4372,Z1112,Z1112⟩,⟨(R u104 (R u101 Z1935 101) 104),Z5194,(R u104 (R u101 Z1935 101) 104),(R u104 (R u101 Z1935 101) 104)⟩,⟨(R u101 Z2732 101),(R (R Z6054 u24 24) u88 88),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u91 Z557 91),Z3697,(R Z7293 u80 80),(R u91 Z557 91)⟩,⟨(R u91 Z1387 91),Z4556,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2226,Z5397,Z2226,Z2226⟩,⟨(R u121 Z2936 121),(R Z6629 u108 108),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z707,Z3880,(R (R Z7472 u80 80) u108 108),Z707⟩,⟨Z1530,Z4943,Z1530,Z1530⟩,⟨Z2380,Z5506,Z2380,Z2380⟩,⟨(R u121 Z3149 121),(R Z6863 u108 108),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u120 Z3310 120),Z7025,(R u1 Z104 1)⟩,⟨Z932,Z4224,Z7783,Z932⟩,⟨Z1818,Z5109,Z1818,Z1818⟩,⟨Z2597,Z5765,Z2597,Z2597⟩⟩,⟨⟨(R u1 Z408 1),Z3525,(R Z7155 u108 108),(R u1 Z408 1)⟩,⟨(R Z1170 u24 24),Z4414,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u101 Z1996 101),Z5269,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2784,(R (R Z6124 u24 24) u88 88),Z2784,Z2784⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z3752,(R (R Z7338 u24 24) u88 88),(R (R Z613 u80 80) u108 108)⟩,⟨(R u27 Z1403 27),Z4612,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2242,Z5431,Z2242,Z2242⟩,⟨(R u57 Z2952 57),Z6746,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z747,Z4076,(R (R Z7509 u24 24) u88 88),Z747⟩,⟨Z1546,Z4989,Z1546,Z1546⟩,⟨Z2415,Z5548,Z2415,Z2415⟩,⟨Z3188,(R Z6894 u108 108),Z3188,Z3188⟩⟩⟩,⟨⟨⟨Z161,Z3373,Z7051,Z161⟩,⟨(R u91 Z980 91),Z4272,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1873 37),Z5137,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2651,Z5800,Z2651,Z2651⟩⟩,⟨⟨Z484,Z3589,Z7184,Z484⟩,⟨Z1324,Z4470,Z1324,Z1324⟩,⟨(R u121 Z2102 121),Z5316,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u120 Z2833 120),(R Z6328 u80 80),(R u120 Z2833 120),(R u120 Z2833 120)⟩⟩,⟨⟨Z668,Z3799,(R Z7402 u80 80),Z668⟩,⟨Z1476,Z4656,Z1476,Z1476⟩,⟨(R u101 Z2313 101),Z5456,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z2999,(R (R (R Z6781 u24 24) u80 80) u88 88),Z2999,Z2999⟩⟩,⟨⟨(R u8 Z779 8),Z4118,(R (R (R Z7577 u24 24) u85 85) u88 88),(R u8 Z779 8)⟩,⟨(R u27 Z1572 27),Z5021,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2442,Z5596,Z2442,Z2442⟩,⟨Z3207,Z6921,Z3207,Z3207⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3219,Z6928,(R u1 Z8 1)⟩,⟨(R u8 Z785 8),Z4128,(R (R (R Z7636 u24 24) u88 88) u108 108),(R u8 Z785 8)⟩,⟨(R u91 Z1590 91),Z5027,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2454,Z5625,Z2454,Z2454⟩⟩,⟨⟨Z181,Z3382,Z7063,Z181⟩,⟨(R Z1010 u24 24),Z4290,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u37 Z1881 37),Z5150,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2662,Z5814,Z2662,Z2662⟩⟩,⟨⟨Z491,Z3596,(R (R Z7195 u80 80) u108 108),Z491⟩,⟨Z1344,Z4486,Z1344,Z1344⟩,⟨Z2130,Z5327,Z2130,Z2130⟩,⟨(R u120 Z2840 120),(R (R Z6356 u24 24) u88 88),(R u120 Z2840 120),(R u120 Z2840 120)⟩⟩,⟨⟨Z673,Z3817,(R Z7410 u80 80),Z673⟩,⟨(R Z1498 u85 85),Z4670,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2325,Z5463,Z2325,Z2325⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z6788 u80 80),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3268,Z6955,(R u65 Z30 65)⟩,⟨(R u65 Z866 65),Z4164,(R (R (R Z7669 u24 24) u88 88) u108 108),(R u65 Z866 65)⟩,⟨(R Z1654 u88 88),Z5073,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u121 Z2519 121),Z5712,(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨Z247,Z3436,Z7086,Z247⟩,⟨Z1065,Z4342,Z1065,Z1065⟩,⟨(R u101 Z1903 101),Z5176,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2688,Z5956,Z2688,Z2688⟩⟩,⟨⟨Z512,Z3644,(R (R Z7237 u24 24) u88 88),Z512⟩,⟨(R u27 Z1372 27),Z4526,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2196,Z5372,Z2196,Z2196⟩,⟨(R u120 (R u104 Z2902 104) 120),(R (R Z6480 u24 24) u88 88),(R u120 (R u104 Z2902 104) 120),(R u120 (R u104 Z2902 104) 120)⟩⟩,⟨⟨Z689,Z3862,(R Z7440 u80 80),Z689⟩,⟨Z1514,Z4730,Z1514,Z1514⟩,⟨Z2362,Z5482,Z2362,Z2362⟩,⟨Z3105,(R (R Z6825 u24 24) u88 88),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u120 Z3299 120),(R (R Z6981 u24 24) u88 88),(R u65 Z62 65)⟩,⟨Z918,Z4202,(R (R Z7685 u24 24) u88 88),Z918⟩,⟨(R Z1786 u33 33),Z5093,(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨Z2568,Z5750,Z2568,Z2568⟩⟩,⟨⟨(R Z350 u72 72),Z3496,(R (R Z7115 u24 24) u88 88),(R Z350 u72 72)⟩,⟨Z1139,Z4386,Z1139,Z1139⟩,⟨(R u37 Z1969 37),Z5212,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2753,Z6068,Z2753,Z2753⟩⟩,⟨⟨Z580,Z3722,(R Z7301 u80 80),Z580⟩,⟨(R u91 Z1392 91),Z4572,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2231,Z5405,Z2231,Z2231⟩,⟨(R u121 Z2941 121),(R Z6652 u108 108),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z718 u80 80),Z4050,(R Z7477 u80 80),(R Z718 u80 80)⟩,⟨Z1535,Z4956,Z1535,Z1535⟩,⟨Z2392,Z5516,Z2392,Z2392⟩,⟨Z3170,(R Z6868 u108 108),Z3170,Z3170⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3323,Z7034,(R u65 Z125 65)⟩,⟨(R u27 Z938 27),Z4236,Z7838,(R u27 Z938 27)⟩,⟨Z1827,Z5116,Z1827,Z1827⟩,⟨Z2619,Z5780,Z2619,Z2619⟩⟩,⟨⟨(R u65 Z443 65),Z3564,Z7165,(R u65 Z443 65)⟩,⟨(R (R Z1197 u85 85) u88 88),Z4428,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u120 (R u104 Z2043 104) 120),Z5276,(R u120 (R u104 Z2043 104) 120),(R u120 (R u104 Z2043 104) 120)⟩,⟨(R u120 Z2793 120),(R Z6236 u80 80),(R u120 Z2793 120),(R u120 Z2793 120)⟩⟩,⟨⟨Z621,Z3758,Z7347,Z621⟩,⟨(R u91 Z1424 91),Z4622,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2249,Z5443,Z2249,Z2249⟩,⟨(R u121 Z2973 121),Z6755,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z765,Z4090,Z7554,Z765⟩,⟨Z1551,Z5005,Z1551,Z1551⟩,⟨Z2429,Z5566,Z2429,Z2429⟩,⟨Z3196,Z6906,Z3196,Z3196⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3237,(R (R Z6933 u80 80) u85 85),(R (R u1 Z18 1) u33 33)⟩,⟨Z789,Z4136,(R (R Z7640 u24 24) u88 88),Z789⟩,⟨(R u91 Z1597 91),Z5039,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2459 u40 40),Z5661,(R Z2459 u40 40),(R Z2459 u40 40)⟩⟩,⟨⟨(R Z189 u72 72),Z3394,Z7067,(R Z189 u72 72)⟩,⟨(R Z1014 u24 24),Z4308,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u101 Z1890 101),Z5155,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R Z2670 u56 56),Z5821,(R Z2670 u56 56),(R Z2670 u56 56)⟩⟩,⟨⟨Z498,Z3615,(R Z7199 u80 80),Z498⟩,⟨Z1351,Z4502,Z1351,Z1351⟩,⟨Z2162,Z5350,Z2162,Z2162⟩,⟨Z2847,(R (R (R Z6404 u24 24) u85 85) u88 88),Z2847,Z2847⟩⟩,⟨⟨Z677,Z3823,(R (R Z7420 u80 80) u85 85),Z677⟩,⟨Z1502,Z4684,Z1502,Z1502⟩,⟨Z2341,Z5467,Z2341,Z2341⟩,⟨Z3052,Z6797,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3276,(R Z6965 u85 85),(R u65 Z34 65)⟩,⟨Z887,Z4172,(R (R Z7673 u24 24) u88 88),Z887⟩,⟨(R (R Z1658 u80 80) u88 88),Z5079,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u121 Z2532 121),Z5719,(R u121 Z2532 121),(R u121 Z2532 121)⟩⟩,⟨⟨(R Z294 u72 72),Z3443,Z7092,(R Z294 u72 72)⟩,⟨Z1095,Z4352,Z1095,Z1095⟩,⟨(R u37 (R u34 Z1911 34) 37),Z5181,(R u37 (R u34 Z1911 34) 37),(R u37 (R u34 Z1911 34) 37)⟩,⟨Z2693,(R (R Z5984 u24 24) u88 88),Z2693,Z2693⟩⟩,⟨⟨(R u91 Z541 91),Z3651,Z7259,(R u91 Z541 91)⟩,⟨(R u91 Z1379 91),Z4536,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2217 u108 108),Z5380,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u57 Z2929 57),(R (R Z6489 u24 24) u88 88),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z695,Z3868,(R Z7457 u80 80),Z695⟩,⟨Z1518,Z4911,Z1518,Z1518⟩,⟨Z2370,Z5491,Z2370,Z2370⟩,⟨(R u121 Z3132 121),Z6833,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3303,Z7005,(R u65 Z67 65)⟩,⟨Z924,Z4210,Z7719,Z924⟩,⟨Z1800,Z5099,Z1800,Z1800⟩,⟨(R Z2588 u98 98),Z5754,(R Z2588 u98 98),(R Z2588 u98 98)⟩⟩,⟨⟨(R u8 Z358 8),Z3512,(R Z7138 u108 108),(R u8 Z358 8)⟩,⟨(R (R Z1143 u85 85) u88 88),Z4396,(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R u37 Z1973 37),Z5219,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R Z2776 u56 56),Z6089,(R Z2776 u56 56),(R Z2776 u56 56)⟩⟩,⟨⟨Z588,Z3742,Z7311,Z588⟩,⟨(R u27 Z1396 27),Z4592,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2235,Z5415,Z2235,Z2235⟩,⟨(R u121 Z2945 121),(R Z6716 u80 80),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z723 u80 80),Z4060,(R Z7495 u85 85),(R Z723 u80 80)⟩,⟨Z1539,Z4963,Z1539,Z1539⟩,⟨Z2404,Z5536,Z2404,Z2404⟩,⟨Z3178,Z6874,Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3337,(R (R Z7041 u24 24) u88 88),(R u65 Z130 65)⟩,⟨(R u91 Z964 91),Z4248,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u34 Z1834 34),Z5128,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨Z2642,Z5787,Z2642,Z2642⟩⟩,⟨⟨Z471,Z3570,Z7171,Z471⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4444,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u120 (R u104 Z2051 104) 120),Z5296,(R u120 (R u104 Z2051 104) 120),(R u120 (R u104 Z2051 104) 120)⟩,⟨Z2806,(R (R (R Z6301 u24 24) u80 80) u88 88),Z2806,Z2806⟩⟩,⟨⟨Z643,Z3764,(R Z7379 u108 108),Z643⟩,⟨(R u91 Z1428 91),Z4632,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u37 Z2284 37),Z5448,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2977 121),Z6761,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z771 u80 80),Z4098,(R (R (R Z7569 u24 24) u85 85) u88 88),(R Z771 u80 80)⟩,⟨(R u27 Z1559 27),Z5012,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2433,Z5574,Z2433,Z2433⟩,⟨Z3200,Z6912,Z3200,Z3200⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3258,(R (R Z6939 u80 80) u108 108),(R u65 Z22 65)⟩,⟨(R u8 Z794 8),Z4146,(R (R Z7654 u24 24) u88 88),(R u8 Z794 8)⟩,⟨(R Z1627 u24 24),Z5057,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2464,Z5673,Z2464,Z2464⟩⟩,⟨⟨(R Z193 u72 72),Z3413,(R Z7071 u80 80),(R Z193 u72 72)⟩,⟨Z1029,Z4322,Z1029,Z1029⟩,⟨(R u101 Z1894 101),Z5159,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2676,Z5844,Z2676,Z2676⟩⟩,⟨⟨Z503,Z3620,(R (R Z7227 u24 24) u88 88),Z503⟩,⟨Z1355,Z4510,Z1355,Z1355⟩,⟨(R Z2168 u98 98),Z5361,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u120 Z2886 120),(R (R Z6460 u24 24) u88 88),(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨Z681,Z3833,(R (R (R (R Z7427 u24 24) u80 80) u88 88) u108 108),Z681⟩,⟨Z1506,Z4692,Z1506,Z1506⟩,⟨Z2350,Z5472,Z2350,Z2350⟩,⟨Z3075,(R Z6813 u85 85),Z3075,Z3075⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3290 u56 56),(R (R Z6971 u24 24) u88 88),(R u1 Z38 1)⟩,⟨Z901,Z4184,(R (R Z7677 u24 24) u88 88),Z901⟩,⟨(R u34 Z1726 34),Z5085,(R u34 Z1726 34),(R u34 Z1726 34)⟩,⟨(R u34 Z2547 34),Z5725,(R u34 Z2547 34),(R u34 Z2547 34)⟩⟩,⟨⟨Z298,Z3449,(R Z7104 u85 85),Z298⟩,⟨Z1103,Z4364,Z1103,Z1103⟩,⟨(R u37 Z1915 37),Z5191,(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨(R u37 Z2710 37),(R Z6050 u85 85),(R u37 Z2710 37),(R u37 Z2710 37)⟩⟩,⟨⟨(R u91 Z550 91),Z3666,(R Z7275 u108 108),(R u91 Z550 91)⟩,⟨(R u91 Z1383 91),Z4548,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2222,Z5387,Z2222,Z2222⟩,⟨(R u121 Z2933 121),Z6512,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z704,Z3876,(R (R Z7469 u80 80) u108 108),Z704⟩,⟨Z1527,Z4920,Z1527,Z1527⟩,⟨Z2377,Z5496,Z2377,Z2377⟩,⟨(R u121 Z3142 121),Z6852,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u120 Z3307 120),Z7022,(R u1 Z92 1)⟩,⟨Z929,Z4218,(R Z7778 u108 108),Z929⟩,⟨Z1813,Z5104,Z1813,Z1813⟩,⟨(R Z2592 u98 98),Z5759,(R Z2592 u98 98),(R Z2592 u98 98)⟩⟩,⟨⟨(R (R (R u8 Z377 8) u24 24) u40 40),Z3521,Z7144,(R (R (R u8 Z377 8) u24 24) u40 40)⟩,⟨Z1148,Z4404,Z1148,Z1148⟩,⟨(R u104 (R u101 Z1987 101) 104),Z5232,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨(R u120 Z2780 120),Z6103,(R u120 Z2780 120),(R u120 Z2780 120)⟩⟩,⟨⟨Z593,Z3747,(R (R Z7334 u24 24) u88 88),Z593⟩,⟨(R u27 Z1400 27),Z4600,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2239,Z5426,Z2239,Z2239⟩,⟨(R u57 Z2949 57),(R (R Z6736 u24 24) u88 88),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z729,Z4068,(R (R Z7506 u24 24) u88 88),Z729⟩,⟨Z1543,Z4982,Z1543,Z1543⟩,⟨Z2411,Z5544,Z2411,Z2411⟩,⟨Z3184,Z6883,Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3355,Z7048,(R u8 Z158 8)⟩,⟨(R u91 Z973 91),Z4260,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1854,Z5133,Z1854,Z1854⟩,⟨Z2647,Z5796,Z2647,Z2647⟩⟩,⟨⟨Z480,Z3577,Z7179,Z480⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4460,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2086 u33 33),Z5311,(R Z2086 u33 33),(R Z2086 u33 33)⟩,⟨(R Z2827 u56 56),(R Z6308 u80 80),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z650,Z3786,(R (R Z7398 u80 80) u85 85),Z650⟩,⟨Z1455,Z4648,Z1455,Z1455⟩,⟨(R u101 Z2307 101),Z5453,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2981 121),Z6768,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z775 u80 80),Z4112,(R (R (R Z7574 u24 24) u85 85) u88 88),(R Z775 u80 80)⟩,⟨(R u27 Z1566 27),Z5018,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2438,Z5579,Z2438,Z2438⟩,⟨Z3204,Z6918,Z3204,Z3204⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3263,(R Z6944 u80 80),(R u65 Z26 65)⟩,⟨Z800,Z4154,(R (R Z7658 u24 24) u88 88),Z800⟩,⟨(R Z1631 u24 24),Z5067,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u57 Z2490 57),Z5696,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R u37 (R u1 Z213 1) 37),Z3420,(R Z7079 u80 80),(R u37 (R u1 Z213 1) 37)⟩,⟨(R Z1040 u88 88),Z4332,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u101 Z1898 101),Z5165,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u120 Z2684 120),Z5854,(R u120 Z2684 120),(R u120 Z2684 120)⟩⟩,⟨⟨Z508,Z3637,(R (R Z7233 u24 24) u88 88),Z508⟩,⟨(R u27 Z1363 27),Z4518,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2179,Z5366,Z2179,Z2179⟩,⟨(R u120 (R u104 Z2893 104) 120),(R (R Z6472 u24 24) u88 88),(R u120 (R u104 Z2893 104) 120),(R u120 (R u104 Z2893 104) 120)⟩⟩,⟨⟨Z685,Z3858,(R (R (R Z7431 u24 24) u80 80) u88 88),Z685⟩,⟨Z1510,Z4722,Z1510,Z1510⟩,⟨Z2354,Z5478,Z2354,Z2354⟩,⟨Z3100,(R (R Z6820 u24 24) u88 88),Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3294,(R (R Z6977 u24 24) u88 88),(R u34 (R u1 Z42 1) 34)⟩,⟨Z910,Z4192,(R (R Z7681 u24 24) u88 88),Z910⟩,⟨(R u34 (R Z1736 u33 33) 34),Z5089,(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨(R u34 Z2557 34),Z5735,(R u34 Z2557 34),(R u34 Z2557 34)⟩⟩,⟨⟨Z343,Z3472,(R (R (R Z7111 u24 24) u88 88) u108 108),Z343⟩,⟨Z1113,Z4378,Z1113,Z1113⟩,⟨(R u101 Z1939 101),Z5196,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u101 Z2734 101),(R (R Z6055 u24 24) u88 88),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u91 Z558 91),Z3716,(R (R Z7294 u80 80) u85 85),(R u91 Z558 91)⟩,⟨(R u91 Z1388 91),Z4560,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2227,Z5400,Z2227,Z2227⟩,⟨(R u121 Z2937 121),(R Z6632 u108 108),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z714,Z3881,(R (R Z7473 u80 80) u108 108),Z714⟩,⟨Z1531,Z4944,Z1531,Z1531⟩,⟨Z2381,Z5507,Z2381,Z2381⟩,⟨(R u121 Z3150 121),(R Z6864 u108 108),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3313,Z7027,(R u65 Z115 65)⟩,⟨Z933,Z4226,(R Z7818 u108 108),Z933⟩,⟨(R u34 Z1820 34),Z5112,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨Z2598,Z5767,Z2598,Z2598⟩⟩,⟨⟨(R u1 Z411 1),Z3536,(R Z7156 u108 108),(R u1 Z411 1)⟩,⟨Z1193,Z4416,Z1193,Z1193⟩,⟨(R u101 Z1997 101),Z5270,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2788,Z6178,Z2788,Z2788⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z3753,(R (R Z7339 u24 24) u88 88),(R (R Z614 u80 80) u108 108)⟩,⟨(R u27 Z1404 27),Z4614,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2243,Z5432,Z2243,Z2243⟩,⟨(R u57 Z2953 57),Z6748,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z749,Z4078,(R (R Z7510 u24 24) u88 88),Z749⟩,⟨Z1547,Z4991,Z1547,Z1547⟩,⟨Z2418,Z5549,Z2418,Z2418⟩,⟨Z3192,Z6901,Z3192,Z3192⟩⟩⟩,⟨⟨⟨Z165,Z3375,Z7052,Z165⟩,⟨(R u91 Z982 91),Z4276,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1875 37),Z5139,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2655,Z5801,Z2655,Z2655⟩⟩,⟨⟨Z485,Z3591,(R Z7188 u80 80),Z485⟩,⟨Z1328,Z4472,Z1328,Z1328⟩,⟨(R u121 Z2106 121),Z5317,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u120 Z2834 120),(R Z6332 u80 80),(R u120 Z2834 120),(R u120 Z2834 120)⟩⟩,⟨⟨Z669,Z3810,(R Z7405 u80 80),Z669⟩,⟨Z1483,Z4662,Z1483,Z1483⟩,⟨(R u101 Z2316 101),Z5457,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z6782 u80 80),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z780,Z4120,(R Z7585 u85 85),Z780⟩,⟨(R u91 Z1580 91),Z5022,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2445,Z5599,Z2445,Z2445⟩,⟨Z3208,Z6923,Z3208,Z3208⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3232,Z6929,(R u1 Z9 1)⟩,⟨(R u8 Z786 8),Z4130,(R (R Z7637 u24 24) u88 88),(R u8 Z786 8)⟩,⟨(R u91 Z1591 91),Z5028,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2456 u40 40),Z5641,(R Z2456 u40 40),(R Z2456 u40 40)⟩⟩,⟨⟨Z182,Z3384,Z7064,Z182⟩,⟨(R Z1011 u24 24),Z4292,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u37 Z1885 37),Z5151,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2663,Z5816,Z2663,Z2663⟩⟩,⟨⟨Z492,Z3602,(R Z7196 u80 80),Z492⟩,⟨Z1345,Z4488,Z1345,Z1345⟩,⟨(R u34 Z2132 34),Z5328,(R u34 Z2132 34),(R u34 Z2132 34)⟩,⟨(R u120 Z2841 120),(R (R (R Z6401 u24 24) u85 85) u88 88),(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨Z674,Z3818,(R (R (R (R Z7411 u24 24) u80 80) u85 85) u88 88),Z674⟩,⟨(R Z1499 u85 85),Z4672,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2329,Z5464,Z2329,Z2329⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z6790 u80 80),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3270,Z6956,(R u65 Z31 65)⟩,⟨(R u65 Z872 65),Z4166,(R (R (R Z7670 u24 24) u88 88) u108 108),(R u65 Z872 65)⟩,⟨(R Z1655 u80 80),Z5074,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u121 Z2523 121),Z5714,(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨(R u8 Z261 8),Z3437,(R Z7088 u108 108),(R u8 Z261 8)⟩,⟨Z1066,Z4344,Z1066,Z1066⟩,⟨(R u101 Z1904 101),Z5177,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u120 Z2690 120),(R Z5969 u80 80),(R u120 Z2690 120),(R u120 Z2690 120)⟩⟩,⟨⟨(R u27 Z518 27),Z3645,(R Z7241 u108 108),(R u27 Z518 27)⟩,⟨(R u27 Z1374 27),Z4528,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2207,Z5376,Z2207,Z2207⟩,⟨(R u120 (R Z2907 u88 88) 120),(R (R Z6482 u24 24) u88 88),(R u120 (R Z2907 u88 88) 120),(R u120 (R Z2907 u88 88) 120)⟩⟩,⟨⟨Z690,Z3863,(R Z7441 u80 80),Z690⟩,⟨Z1515,Z4732,Z1515,Z1515⟩,⟨Z2365,Z5485,Z2365,Z2365⟩,⟨(R u57 Z3106 57),(R (R Z6826 u24 24) u88 88),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3300,Z6986,(R u65 Z63 65)⟩,⟨Z920,Z4204,(R (R Z7686 u24 24) u88 88),Z920⟩,⟨(R Z1787 u33 33),Z5095,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨Z2574,Z5751,Z2574,Z2574⟩⟩,⟨⟨Z352,Z3508,(R (R Z7116 u24 24) u88 88),Z352⟩,⟨Z1140,Z4388,Z1140,Z1140⟩,⟨(R u37 Z1970 37),Z5213,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2771,(R Z6076 u108 108),Z2771,Z2771⟩⟩,⟨⟨Z583,Z3724,(R Z7303 u80 80),Z583⟩,⟨(R u91 Z1393 91),Z4580,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2232,Z5406,Z2232,Z2232⟩,⟨(R u121 Z2942 121),Z6664,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z719 u80 80),Z4052,(R Z7483 u80 80),(R Z719 u80 80)⟩,⟨Z1536,Z4957,Z1536,Z1536⟩,⟨Z2394,Z5529,Z2394,Z2394⟩,⟨Z3172,Z6870,Z3172,Z3172⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3325,Z7037,(R u65 Z126 65)⟩,⟨(R u27 Z941 27),Z4242,Z7844,(R u27 Z941 27)⟩,⟨Z1828,Z5120,Z1828,Z1828⟩,⟨Z2626,Z5781,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z450 65),Z3566,Z7167,(R u65 Z450 65)⟩,⟨(R (R Z1198 u85 85) u88 88),Z4432,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u120 (R u104 Z2045 104) 120),Z5278,(R u120 (R u104 Z2045 104) 120),(R u120 (R u104 Z2045 104) 120)⟩,⟨(R u120 Z2794 120),(R (R Z6246 u24 24) u88 88),(R u120 Z2794 120),(R u120 Z2794 120)⟩⟩,⟨⟨Z639,Z3760,Z7349,Z639⟩,⟨(R u91 Z1425 91),Z4624,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2276,Z5444,Z2276,Z2276⟩,⟨(R u121 Z2974 121),(R Z6757 u108 108),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z766,Z4092,Z7563,Z766⟩,⟨Z1552,Z5009,Z1552,Z1552⟩,⟨Z2430,Z5567,Z2430,Z2430⟩,⟨Z3197,Z6908,Z3197,Z3197⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3245,(R (R (R Z6934 u24 24) u80 80) u88 88),(R u65 Z19 65)⟩,⟨(R u8 Z791 8),Z4140,(R (R Z7641 u24 24) u88 88),(R u8 Z791 8)⟩,⟨(R u91 Z1598 91),Z5040,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2460 u40 40),Z5663,(R Z2460 u40 40),(R Z2460 u40 40)⟩⟩,⟨⟨(R Z190 u72 72),Z3395,(R Z7068 u80 80),(R Z190 u72 72)⟩,⟨(R Z1015 u24 24),Z4312,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u101 Z1891 101),Z5156,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R Z2672 u56 56),Z5822,(R Z2672 u56 56),(R Z2672 u56 56)⟩⟩,⟨⟨Z499,Z3616,(R Z7201 u80 80),Z499⟩,⟨Z1352,Z4504,Z1352,Z1352⟩,⟨(R (R Z2164 u98 98) u108 108),Z5353,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨Z2850,(R (R Z6450 u24 24) u88 88),Z2850,Z2850⟩⟩,⟨⟨Z678,Z3824,(R (R Z7421 u80 80) u85 85),Z678⟩,⟨Z1503,Z4686,Z1503,Z1503⟩,⟨Z2342,Z5468,Z2342,Z2342⟩,⟨Z3069,(R Z6799 u108 108),Z3069,Z3069⟩⟩⟩,⟨⟨⟨Z35,Z3277,(R Z6967 u85 85),Z35⟩,⟨Z894,Z4178,(R (R Z7674 u24 24) u88 88),Z894⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5081,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2537,Z5722,Z2537,Z2537⟩⟩,⟨⟨(R Z295 u72 72),Z3445,Z7094,(R Z295 u72 72)⟩,⟨Z1100,Z4358,Z1100,Z1100⟩,⟨(R u37 (R u34 Z1912 34) 37),Z5184,(R u37 (R u34 Z1912 34) 37),(R u37 (R u34 Z1912 34) 37)⟩,⟨Z2697,Z6038,Z2697,Z2697⟩⟩,⟨⟨(R u91 Z544 91),Z3661,Z7261,(R u91 Z544 91)⟩,⟨(R u91 Z1380 91),Z4542,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2219 u108 108),Z5382,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2930 121),(R (R Z6490 u24 24) u88 88),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z696,Z3873,(R Z7458 u80 80),Z696⟩,⟨Z1519,Z4912,Z1519,Z1519⟩,⟨Z2371,Z5492,Z2371,Z2371⟩,⟨(R u121 Z3136 121),(R Z6849 u108 108),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u120 Z3304 120),Z7006,(R u65 Z69 65)⟩,⟨Z925,Z4212,Z7727,Z925⟩,⟨Z1801,Z5100,Z1801,Z1801⟩,⟨Z2589,Z5755,Z2589,Z2589⟩⟩,⟨⟨(R u8 Z364 8),Z3515,Z7141,(R u8 Z364 8)⟩,⟨(R (R Z1144 u85 85) u88 88),Z4398,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R u37 Z1974 37),Z5220,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R Z2777 u56 56),Z6091,(R Z2777 u56 56),(R Z2777 u56 56)⟩⟩,⟨⟨Z589,Z3743,(R (R (R Z7320 u24 24) u85 85) u88 88),Z589⟩,⟨(R u27 Z1397 27),Z4594,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2236,Z5417,Z2236,Z2236⟩,⟨Z2946,(R (R Z6719 u24 24) u88 88),Z2946,Z2946⟩⟩,⟨⟨Z724,Z4062,(R (R Z7501 u24 24) u88 88),Z724⟩,⟨Z1540,Z4964,Z1540,Z1540⟩,⟨Z2406,Z5537,Z2406,Z2406⟩,⟨Z3180,Z6875,Z3180,Z3180⟩⟩⟩,⟨⟨⟨Z139,Z3339,Z7044,Z139⟩,⟨(R u91 Z967 91),Z4250,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1838,Z5129,Z1838,Z1838⟩,⟨Z2644,Z5788,Z2644,Z2644⟩⟩,⟨⟨Z472,Z3572,Z7172,Z472⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4446,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u120 (R u104 Z2054 104) 120),Z5297,(R u120 (R u104 Z2054 104) 120),(R u120 (R u104 Z2054 104) 120)⟩,⟨Z2819,(R (R (R Z6302 u24 24) u80 80) u88 88),Z2819,Z2819⟩⟩,⟨⟨Z645,Z3776,Z7383,Z645⟩,⟨(R u91 Z1429 91),Z4640,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u37 Z2285 37),Z5449,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2978 121),Z6762,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z772 u80 80),Z4100,(R (R (R (R Z7571 u24 24) u85 85) u88 88) u108 108),(R Z772 u80 80)⟩,⟨(R u27 Z1560 27),Z5013,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2434,Z5575,Z2434,Z2434⟩,⟨Z3201,Z6913,Z3201,Z3201⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3259,(R Z6940 u80 80),(R u65 Z23 65)⟩,⟨(R u8 Z795 8),Z4148,(R (R Z7655 u24 24) u88 88),(R u8 Z795 8)⟩,⟨(R Z1628 u24 24),Z5063,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u104 Z2469 104),Z5674,(R u104 Z2469 104),(R u104 Z2469 104)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3415,(R Z7073 u80 80),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1031,Z4324,Z1031,Z1031⟩,⟨(R u101 Z1895 101),Z5162,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u120 Z2678 120),Z5850,(R u120 Z2678 120),(R u120 Z2678 120)⟩⟩,⟨⟨Z504,Z3632,(R (R Z7229 u24 24) u88 88),Z504⟩,⟨Z1356,Z4512,Z1356,Z1356⟩,⟨(R (R Z2169 u98 98) u108 108),Z5362,(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R u120 Z2887 120),(R (R (R Z6466 u24 24) u88 88) u108 108),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z682,Z3835,(R (R (R Z7428 u24 24) u80 80) u88 88),Z682⟩,⟨Z1507,Z4700,Z1507,Z1507⟩,⟨Z2351,Z5473,Z2351,Z2351⟩,⟨Z3076,(R Z6815 u85 85),Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3291,(R (R Z6973 u24 24) u88 88),(R u34 (R u1 Z39 1) 34)⟩,⟨Z906,Z4186,(R (R Z7678 u24 24) u88 88),Z906⟩,⟨(R u34 (R Z1733 u33 33) 34),Z5086,(R u34 (R Z1733 u33 33) 34),(R u34 (R Z1733 u33 33) 34)⟩,⟨(R u34 Z2551 34),Z5726,(R u34 Z2551 34),(R u34 Z2551 34)⟩⟩,⟨⟨Z300,Z3456,(R Z7105 u85 85),Z300⟩,⟨Z1104,Z4366,Z1104,Z1104⟩,⟨(R u104 (R u101 Z1933 101) 104),Z5192,(R u104 (R u101 Z1933 101) 104),(R u104 (R u101 Z1933 101) 104)⟩,⟨(R u37 Z2716 37),(R Z6052 u85 85),(R u37 Z2716 37),(R u37 Z2716 37)⟩⟩,⟨⟨(R u91 Z554 91),Z3668,(R Z7277 u108 108),(R u91 Z554 91)⟩,⟨(R u91 Z1384 91),Z4550,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2224,Z5390,Z2224,Z2224⟩,⟨(R u121 Z2934 121),(R Z6576 u108 108),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z705,Z3878,(R (R Z7470 u80 80) u108 108),Z705⟩,⟨Z1528,Z4928,Z1528,Z1528⟩,⟨Z2378,Z5497,Z2378,Z2378⟩,⟨(R u121 Z3143 121),Z6854,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u120 Z3308 120),Z7023,(R u1 Z101 1)⟩,⟨Z930,Z4220,(R Z7780 u108 108),Z930⟩,⟨Z1814,Z5105,Z1814,Z1814⟩,⟨(R Z2593 u98 98),Z5761,(R Z2593 u98 98),(R Z2593 u98 98)⟩⟩,⟨⟨(R (R (R u8 Z378 8) u24 24) u40 40),Z3522,(R Z7153 u108 108),(R (R (R u8 Z378 8) u24 24) u40 40)⟩,⟨Z1164,Z4410,Z1164,Z1164⟩,⟨(R u104 (R u101 Z1988 101) 104),Z5255,(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨(R u120 Z2781 120),(R Z6112 u80 80),(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨Z605,Z3749,(R (R (R Z7336 u24 24) u88 88) u108 108),Z605⟩,⟨(R u27 Z1401 27),Z4604,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2240,Z5428,Z2240,Z2240⟩,⟨(R u57 Z2950 57),(R Z6741 u108 108),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z733,Z4072,(R (R Z7507 u24 24) u88 88),Z733⟩,⟨Z1544,Z4983,Z1544,Z1544⟩,⟨Z2412,Z5545,Z2412,Z2412⟩,⟨Z3186,Z6885,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3359,Z7049,(R u8 Z159 8)⟩,⟨(R u91 Z977 91),Z4264,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u104 Z1863 104),Z5135,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2649,Z5797,Z2649,Z2649⟩⟩,⟨⟨Z481,Z3578,(R Z7181 u108 108),Z481⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4464,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u121 Z2093 121),Z5314,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R Z2829 u56 56),(R Z6316 u80 80),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z665,Z3789,(R (R (R Z7399 u24 24) u80 80) u88 88),Z665⟩,⟨Z1469,Z4650,Z1469,Z1469⟩,⟨(R u101 Z2310 101),Z5454,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2982 121),Z6773,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z776,Z4114,(R (R (R Z7575 u24 24) u85 85) u88 88),Z776⟩,⟨(R u27 Z1570 27),Z5019,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2439,Z5580,Z2439,Z2439⟩,⟨Z3205,(R Z6919 u85 85),Z3205,Z3205⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3264,(R Z6945 u80 80),(R u65 Z27 65)⟩,⟨Z830,Z4156,(R (R Z7659 u24 24) u88 88),Z830⟩,⟨(R Z1632 u24 24),Z5070,(R Z1632 u24 24),(R Z1632 u24 24)⟩,⟨(R u57 Z2497 57),Z5708,(R u57 Z2497 57),(R u57 Z2497 57)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3432,(R Z7080 u80 80),(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1041 u88 88),Z4334,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u101 Z1899 101),Z5171,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u120 Z2685 120),Z5872,(R u120 Z2685 120),(R u120 Z2685 120)⟩⟩,⟨⟨Z509,Z3639,(R (R Z7234 u24 24) u88 88),Z509⟩,⟨(R u27 Z1364 27),Z4520,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2193,Z5367,Z2193,Z2193⟩,⟨(R u120 Z2896 120),(R (R Z6474 u24 24) u88 88),(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨Z686,Z3859,(R (R (R Z7432 u24 24) u80 80) u88 88),Z686⟩,⟨Z1511,Z4724,Z1511,Z1511⟩,⟨Z2355,Z5479,Z2355,Z2355⟩,⟨(R Z3101 u108 108),(R (R (R Z6822 u24 24) u88 88) u108 108),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u120 Z3295 120),(R (R Z6978 u24 24) u88 88),(R u1 Z43 1)⟩,⟨Z911,Z4194,(R (R Z7682 u24 24) u88 88),Z911⟩,⟨(R u34 (R Z1737 u33 33) 34),Z5090,(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,⟨(R u34 Z2558 34),Z5736,(R u34 Z2558 34),(R u34 Z2558 34)⟩⟩,⟨⟨(R Z347 u72 72),Z3488,(R (R Z7112 u24 24) u88 88),(R Z347 u72 72)⟩,⟨Z1114,Z4380,Z1114,Z1114⟩,⟨(R u101 Z1940 101),Z5205,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u101 Z2738 101),(R (R Z6056 u24 24) u88 88),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z565,Z3718,(R (R (R Z7295 u24 24) u80 80) u88 88),Z565⟩,⟨(R u91 Z1389 91),Z4564,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2228,Z5401,Z2228,Z2228⟩,⟨(R u121 Z2938 121),(R Z6636 u108 108),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z715,Z3882,(R Z7474 u80 80),Z715⟩,⟨Z1532,Z4945,Z1532,Z1532⟩,⟨Z2382,Z5508,Z2382,Z2382⟩,⟨Z3155,(R Z6865 u108 108),Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3317,Z7028,(R u65 Z116 65)⟩,⟨Z934,Z4228,(R Z7819 u108 108),Z934⟩,⟨(R u34 Z1821 34),Z5113,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨Z2600,Z5771,Z2600,Z2600⟩⟩,⟨⟨(R u65 Z434 65),Z3538,(R Z7157 u108 108),(R u65 Z434 65)⟩,⟨Z1194,Z4418,Z1194,Z1194⟩,⟨(R u101 Z1998 101),Z5271,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u120 Z2790 120),Z6180,(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z3754,(R (R Z7340 u24 24) u88 88),(R (R Z616 u80 80) u108 108)⟩,⟨(R u91 Z1421 91),Z4616,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2244,Z5434,Z2244,Z2244⟩,⟨(R u57 Z2954 57),(R Z6749 u80 80),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z761,Z4080,(R (R Z7511 u24 24) u88 88),Z761⟩,⟨Z1548,Z4993,Z1548,Z1548⟩,⟨Z2421,Z5550,Z2421,Z2421⟩,⟨Z3193,(R Z6902 u80 80),Z3193,Z3193⟩⟩⟩,⟨⟨⟨Z175,Z3376,(R Z7053 u80 80),Z175⟩,⟨Z985,Z4280,Z985,Z985⟩,⟨(R u37 Z1876 37),Z5140,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2656,Z5804,Z2656,Z2656⟩⟩,⟨⟨Z486,Z3593,(R (R (R Z7190 u24 24) u80 80) u88 88),Z486⟩,⟨Z1329,Z4476,Z1329,Z1329⟩,⟨Z2112,Z5318,Z2112,Z2112⟩,⟨(R u120 Z2836 120),(R Z6340 u80 80),(R u120 Z2836 120),(R u120 Z2836 120)⟩⟩,⟨⟨Z670,Z3811,(R Z7407 u80 80),Z670⟩,⟨(R Z1494 u85 85),Z4664,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u101 Z2317 101),Z5458,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z6784 u80 80),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u8 Z782 8),Z4122,(R (R Z7614 u85 85) u108 108),(R u8 Z782 8)⟩,⟨(R u91 Z1584 91),Z5023,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2447,Z5600,Z2447,Z2447⟩,⟨Z3209,(R Z6925 u108 108),Z3209,Z3209⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37371 ok37371)
