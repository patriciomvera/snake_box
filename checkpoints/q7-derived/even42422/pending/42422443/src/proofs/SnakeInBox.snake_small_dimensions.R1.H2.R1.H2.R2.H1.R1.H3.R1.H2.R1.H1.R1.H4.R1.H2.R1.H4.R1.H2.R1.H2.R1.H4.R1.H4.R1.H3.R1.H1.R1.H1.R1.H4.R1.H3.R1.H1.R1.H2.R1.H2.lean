import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s18256 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9298194924635115274264) (lf 57349) (lf 57349)) (node (lf 1369129474381414440) (lf 9127854088) (lf 1369129474381414440) (lf 1369129474381414440)) (lf 69825498701855) (lf 3506491)) (node (node (lf 85771571798148) (lf 8486340035802906968104) (lf 85771571798148) (lf 85771571798148)) (node (lf 1531963) (lf 8781641047976964751372) (lf 1531963) (lf 1531963)) (lf 1941739) (lf 3506553)) (node (node (lf 12684861595) (lf 9127780360) (lf 12684861595) (lf 12684861595)) (node (lf 12953575613) (lf 11006902308) (lf 12953575613) (lf 12953575613)) (lf 16712114357) (lf 1026927928699289640)) (node (node (lf 26940786647049) (lf 2023552) (lf 26940786647049) (lf 26940786647049)) (node (lf 14430150867) (lf 1071965571556163654) (lf 14430150867) (lf 14430150867)) (lf 70927023841377) (lf 138551552344160))) (node (node (node (lf 873787397950718084) (lf 8486285986010308657180) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 417827) (lf 8781713103371979554824) (lf 417827) (lf 417827)) (lf 1876069) (lf 3195211)) (node (node (lf 9731956873) (lf 8486313017503677579310) (lf 9731956873) (lf 9731956873)) (node (lf 35738221977645) (lf 6051225688587089690638) (lf 35738221977645) (lf 35738221977645)) (lf 1135039063399415980) (lf 107214464483380)) (node (node (lf 14966579343) (lf 1112496869495832588) (lf 14966579343) (lf 14966579343)) (node (lf 125358554259650) (lf 120959433146436) (lf 125358554259650) (lf 125358554259650)) (lf 1693419988264583224) (lf 107214061436974)) (node (node (lf 128655344107682) (lf 1062947930162167856) (lf 128655344107682) (lf 128655344107682)) (lf 12618104422856248672278) (lf 3514795) (lf 954855489643642920))) (node (node (node (lf 4764803079) (lf 9150368773764572102686) (lf 4764803079) (lf 4764803079)) (node (lf 319511) (lf 7305604284502109274124) (lf 319511) (lf 319511)) (lf 15369543845) (lf 3342685)) (node (node (lf 10671546515) (lf 9297996781644673400884) (lf 10671546515) (lf 10671546515)) (node (lf 106115557138605) (lf 8781442890692871716878) (lf 106115557138605) (lf 106115557138605)) (lf 16175194349) (lf 878307490654584856)) (node (node (lf 15235063971) (lf 882783596854009870) (lf 15235063971) (lf 15235063971)) (node (lf 876611) (lf 15972958318) (lf 876611) (lf 876611)) (lf 9372081034554964132026) (lf 1144021520219095098)) (node (node (lf 15906250925) (lf 1071986465699643500) (lf 15906250925) (lf 15906250925)) (lf 8255152219) (lf 3326223) (lf 7895909108658213191704))) (node (node (node (lf 92918464454789) (lf 8486529181489698734110) (lf 92918464454789) (lf 92918464454789)) (node (lf 4362543157) (lf 7231970430594467725324) (lf 4362543157) (lf 4362543157)) (lf 16175128745) (lf 3309933)) (node (node (lf 32437673631771) (lf 9298276008120105762874) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228341791) (lf 90170288537626) (lf 4228341791) (lf 4228341791)) (lf 2056371) (lf 1135014318951071772)) (node (node (lf 8412526040113757855906) (lf 16577331248) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1695943) (lf 999889285820432420) (lf 1695943) (lf 1695943)) (lf 1139548161054703804) (lf 136352529055816)) (node (node (lf 11879702695) (lf 5682236760618164142088) (lf 11879702695) (lf 11879702695)) (lf 68725987057749) (lf 3211569) (lf 8412526029114077249560)))) (node (node (node (node (lf 286731) (lf 711654509474201628) (lf 286731) (lf 286731)) (node (lf 132503030849705) (lf 7305703361494888349704) (lf 132503030849705) (lf 132503030849705)) (lf 122610245099679) (lf 3547567)) (node (node (lf 1171471) (lf 1144006672785145896) (lf 1171471) (lf 1171471)) (node (lf 12685107355) (lf 1071933685718958092) (lf 12685107355) (lf 12685107355)) (lf 2056427) (lf 3391869)) (node (node (lf 12684861581) (lf 882803942382665736) (lf 12684861581) (lf 12684861581)) (node (lf 565315) (lf 120958090969136) (lf 565315) (lf 565315)) (lf 16443547861) (lf 878300894926897196)) (node (node (lf 11342766245) (lf 882803944261713956) (lf 11342766245) (lf 11342766245)) (lf 51132995625029) (lf 70927023611969) (lf 1117018065000661092))) (node (node (node (lf 4630585349) (lf 9297996768450533867548) (lf 4630585349) (lf 4630585349)) (node (lf 1466531) (lf 8117206980551277395980) (lf 1466531) (lf 1466531)) (lf 13134604257418382426148) (lf 3342667)) (node (node (lf 9731940489) (lf 9298023799943902789678) (lf 9731940489) (lf 9731940489)) (node (lf 68723570810925) (lf 7305604285601620901902) (lf 68723570810925) (lf 68723570810925)) (lf 13503584176538450182222) (lf 117660831580246)) (node (node (lf 12953313437) (lf 1112510063635562508) (lf 12953313437) (lf 12953313437)) (node (lf 98531217821735768226848834) (lf 13154385988) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 8523849851) (lf 107214464090164)) (node (node (lf 26941055082509) (lf 990899682174271556) (lf 26941055082509) (lf 26941055082509)) (lf 14967038151) (lf 3227913) (lf 1026916382216585262))) (node (node (node (lf 10134560903) (lf 8486313008707584557086) (lf 10134560903) (lf 10134560903)) (node (lf 1515687) (lf 7305649320498383061004) (lf 1515687) (lf 1515687)) (lf 9003074083391570215076) (lf 3490145)) (node (node (lf 7895918115861830975622) (lf 9150620987438333214772) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 103915996946589) (lf 8707745986390446866446) (lf 103915996946589) (lf 103915996946589)) (lf 16175177905) (lf 1116999920173121560)) (node (node (lf 29140078370853) (lf 1062947927880466446) (lf 29140078370853) (lf 29140078370853)) (node (lf 1925327) (lf 8781713113267584204826) (lf 1925327) (lf 1925327)) (lf 70926889492541) (lf 107215269396544)) (node (node (lf 12684992653) (lf 130853897240686) (lf 12684992653) (lf 12684992653)) (lf 14832853203) (lf 3162395) (lf 6862900447727854010392))) (node (node (node (lf 756688309946753158) (lf 9298275992726942973982) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 4362543145) (lf 7305793435686459179020) (lf 4362543145) (lf 4362543145)) (lf 16712081577) (lf 3309935)) (node (node (lf 837756402579759250) (lf 9372081002112122585152) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12953575611) (lf 120956614574106) (lf 12953575611) (lf 12953575611)) (lf 8121131109) (lf 954870333990141982)) (node (node (lf 8412526040113757855876) (lf 13288128563) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14966972615) (lf 882808889648119868) (lf 14966972615) (lf 14966972615)) (lf 2089087) (lf 1117009268907638868)) (node (node (lf 131403519221927) (lf 8117206978352254140424) (lf 131403519221927) (lf 131403519221927)) (lf 12839492374438441861204) (lf 3375413) (lf 7822257240352062128152)))) (node (node (node (node (lf 1204357) (lf 9297870667660967264284) (lf 1204357) (lf 1204357)) (node (lf 106114751766673) (lf 8191237149027105013768) (lf 106114751766673) (lf 106114751766673)) (lf 1144036915530088606) (lf 3293509)) (node (node (lf 9961593105864873598986) (lf 1144006672785342504) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1548349) (lf 103363622961166) (lf 1548349) (lf 1548349)) (lf 1639370194860933164) (lf 3539327)) (node (node (lf 990895282651873420) (lf 1071955126732570632) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1614019) (lf 11812208688) (lf 1614019) (lf 1614019)) (lf 974951) (lf 107213927219244)) (node (node (lf 12416524453) (lf 1112510065246175268) (lf 12416524453) (lf 12416524453)) (lf 14832804051) (lf 70926620958785) (lf 1135033563021803622))) (node (node (node (lf 9463472261) (lf 9150620974244193681436) (lf 9463472261) (lf 9463472261)) (node (lf 11363716799950966136882) (lf 107761535320076) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 15369789605) (lf 3408215)) (node (node (lf 11879456905) (lf 8486529190285791756334) (lf 11879456905) (lf 11879456905)) (node (lf 106115557187757) (lf 6493992582353198022670) (lf 106115557187757) (lf 106115557187757)) (lf 140203907735787) (lf 16107724944)) (node (node (lf 12953297049) (lf 98415686975500) (lf 12953297049) (lf 12953297049)) (node (lf 1035945575865442498) (lf 122060555403356) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 8523833403) (lf 1135014320561684532)) (node (node (lf 59926672416781) (lf 135802840416324) (lf 59926672416781) (lf 59926672416781)) (lf 16711868629) (lf 3244301) (lf 138548129792096))) (node (node (node (lf 13355901063) (lf 837756398552432670) (lf 13355901063) (lf 13355901063)) (node (lf 1466535) (lf 8781388846397831544844) (lf 1466535) (lf 1466535)) (lf 16040911075) (lf 3457381)) (node (node (lf 1261038683667218440) (lf 1116994970222919738) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 9298023808194401697964) (lf 8707754993589701623822) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 1007699) (lf 878300893853155356)) (node (node (lf 88253503491431971867082756) (lf 10335182874) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 128657491869890) (lf 8117414159328276348964) (lf 128657491869890) (lf 128657491869890)) (lf 114852675792889672658288700) (lf 1116999922857476160)) (node (node (lf 130304812884133) (lf 7231754255613330292744) (lf 130304812884133) (lf 130304812884133)) (lf 16846151899) (lf 3440927) (lf 8486258962213521129496))) (node (node (node (lf 221195) (lf 783718700582027304) (lf 221195) (lf 221195)) (node (lf 8120639529) (lf 8781532961585907662860) (lf 8120639529) (lf 8120639529)) (lf 7449976939) (lf 3391859)) (node (node (lf 981886983952621714) (lf 139654083887200) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12819325103) (lf 10335813658) (lf 12819325103) (lf 12819325103)) (lf 8389566549) (lf 1116999920575774750)) (node (node (lf 11745435815) (lf 15839158380) (lf 11745435815) (lf 11745435815)) (node (lf 14966972559) (lf 8707854102468317904964) (lf 14966972559) (lf 14966972559)) (lf 115457138711704186634616894) (lf 1117010368419266646)) (node (node (lf 8781505959783715618958) (lf 90169080578056) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 139103053717661) (lf 3359031) (lf 8486340027006813945880)))) (node (node (node (node (lf 1597575) (lf 8412471988117571960860) (lf 1597575) (lf 1597575)) (node (lf 7084346957107568115856) (lf 8707754990291166740488) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 193520556818524) (lf 3227975)) (node (node (lf 927837191354310790) (lf 9371972902526925963304) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 33539064504365) (lf 122055320911886) (lf 33539064504365) (lf 33539064504365)) (lf 132507057823917) (lf 107212853870620)) (node (node (lf 10671579279) (lf 12013633548) (lf 10671579279) (lf 10671579279)) (node (lf 55531042054213) (lf 122058407919676) (lf 55531042054213) (lf 55531042054213)) (lf 2023655) (lf 1135014320024813612)) (node (node (lf 6789194545579406164104) (lf 1071955128611618852) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 16443416773) (lf 14167680481138641207360) (lf 1135043458626453624))) (node (node (node (lf 13221601413) (lf 6862945487022662680606) (lf 13221601413) (lf 13221601413)) (node (lf 9002857885867424759972) (lf 129751768203276) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 15906676933) (lf 3178845)) (node (node (lf 2080579607) (lf 837768493180338228) (lf 2080579607) (lf 2080579607)) (node (lf 139100906021045) (lf 8117306060842591354894) (lf 139100906021045) (lf 139100906021045)) (lf 140203907735727) (lf 878287699444989976)) (node (node (lf 105563720745104) (lf 806229005224329230) (lf 105563720745104) (lf 105563720745104)) (node (lf 40136939708425) (lf 129757271130206) (lf 40136939708425) (lf 40136939708425)) (lf 16980598971) (lf 107214866743354)) (node (node (lf 59927477723149) (lf 1062970470351863900) (lf 59927477723149) (lf 59927477723149)) (lf 16644735128) (lf 3162383) (lf 1135032460087623780))) (node (node (node (lf 9740061028098481635332) (lf 9297996769550045495326) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 2023615) (lf 8191147079233580695564) (lf 2023615) (lf 2023615)) (lf 9076870067985174806694) (lf 3539303)) (node (node (lf 1253513) (lf 9150611983537613340730) (lf 1253513) (lf 1253513)) (node (lf 4362592303) (lf 8707863079980758712334) (lf 4362592303) (lf 4362592303)) (lf 2007219) (lf 954870333855924252)) (node (node (lf 99517413531813) (lf 16577232932) (lf 99517413531813) (lf 99517413531813)) (node (lf 5302181903) (lf 8707745998485074772004) (lf 5302181903) (lf 5302181903)) (lf 139104664527037) (lf 13087014984)) (node (node (lf 26941189316623) (lf 8707493781512778776584) (lf 26941189316623) (lf 26941189316623)) (lf 1810525) (lf 3375401) (lf 9371729699350954491928))) (node (node (node (lf 1206988891270258698) (lf 8486313014205142695976) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 12953526441) (lf 8707754992490189996044) (lf 12953526441) (lf 12953526441)) (lf 8255299691) (lf 3408249)) (node (node (lf 51131384569883) (lf 2023475) (lf 51131384569883) (lf 51131384569883)) (node (lf 17114325151) (lf 120957285662756) (lf 17114325151) (lf 17114325151)) (lf 7852433461) (lf 878300894658461736)) (node (node (lf 15503581351) (lf 15972884590) (lf 15503581351) (lf 15503581351)) (node (lf 16107815056) (lf 1071964472044535876) (lf 16107815056) (lf 16107815056)) (lf 1148555360443678910) (lf 126456924258400)) (node (node (lf 35737416605737) (lf 120955406614536) (lf 35737416605737) (lf 35737416605737)) (lf 138553297895580) (lf 3522871) (lf 963853889584152600))))) (node (node (node (node (node (lf 548869) (lf 6198817663272125448220) (lf 548869) (lf 548869)) (node (lf 106114751783085) (lf 693629117995892744) (lf 106114751783085) (lf 106114751783085)) (lf 69825364451359) (lf 3522875)) (node (node (lf 94567664820356) (lf 9150422822457658785832) (lf 94567664820356) (lf 94567664820356)) (node (lf 11585104751533025091634) (lf 8781650055176219508748) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 16040943843) (lf 3539321)) (node (node (lf 14832345243) (lf 806234502379896840) (lf 14832345243) (lf 14832345243)) (node (lf 12953575601) (lf 103365904662576) (lf 12953575601) (lf 12953575601)) (lf 16980549861) (lf 131954482937896)) (node (node (lf 10920724719606218145828) (lf 846761400327438362) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 14430134419) (lf 1062970466929311836) (lf 14430134419) (lf 14430134419)) (lf 70927023841345) (lf 139646433230915))) (node (node (node (lf 1089541) (lf 6862999529118679597084) (lf 1089541) (lf 1089541)) (node (lf 417811) (lf 1062924287440945160) (lf 417811) (lf 417811)) (lf 59930162520133) (lf 3244363)) (node (node (lf 1187983) (lf 8412553062806469427246) (lf 1187983) (lf 1187983)) (node (lf 35738221977629) (lf 6493947546356924235790) (lf 35738221977629) (lf 35738221977629)) (lf 1135037413930598572) (lf 107215269789760)) (node (node (lf 14966841503) (lf 891811141905858572) (lf 14966841503) (lf 14966841503)) (node (lf 116561454579844) (lf 122058944790596) (lf 116561454579844) (lf 116561454579844)) (lf 2040053) (lf 878304193998700596)) (node (node (lf 128655344124066) (lf 1071955129416925232) (lf 128655344124066) (lf 128655344124066)) (lf 12618104422856248573974) (lf 3383707) (lf 1026913083681701928))) (node (node (node (lf 1543626759) (lf 6862999530218191224862) (lf 1543626759) (lf 1543626759)) (node (lf 93696104730989123072213014) (lf 8781343810401557757964) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 134706081079461) (lf 3277151)) (node (node (lf 14429642899) (lf 864790090944610356) (lf 14429642899) (lf 14429642899)) (node (lf 139101174472885) (lf 7231970431693979353102) (lf 139101174472885) (lf 139101174472885)) (lf 1974511) (lf 954870333587488792)) (node (node (lf 1368227) (lf 882803942785318926) (lf 1368227) (lf 1368227)) (node (lf 12175328519692063621130) (lf 8117414153830718210074) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 2072701) (lf 107215269199936)) (node (node (lf 12684992677) (lf 1112519965682810988) (lf 12684992677) (lf 12684992677)) (lf 6241869851) (lf 3375385) (lf 8486204919017992585240))) (node (node (node (lf 684626317392527492) (lf 9150611968144450551838) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 3825639465) (lf 7305757406889440149516) (lf 3825639465) (lf 3825639465)) (lf 16712081637) (lf 3342701)) (node (node (lf 50029859676187) (lf 1135012667535917120) (lf 50029859676187) (lf 50029859676187)) (node (lf 8523341883) (lf 96767358402586) (lf 8523341883) (lf 8523341883)) (lf 1859763) (lf 1144021518205829148)) (node (node (lf 8412490009117514285188) (lf 12616958003) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1827023) (lf 1062939680603734052) (lf 1827023) (lf 1827023)) (lf 1139548161054572732) (lf 138551552344136)) (node (node (lf 12819243183) (lf 6051171642093026263048) (lf 12819243183) (lf 12819243183)) (lf 53332555767837) (lf 3260721) (lf 8486313005409049673752)))) (node (node (node (node (lf 548899) (lf 8412426952121298173980) (lf 548899) (lf 548899)) (node (lf 106114751783057) (lf 8117360100739585015816) (lf 106114751783057) (lf 106114751783057)) (lf 140202699579551) (lf 3178821)) (node (node (lf 9961448981879698046982) (lf 1026913080728879144) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 16845873339) (lf 84671925010446) (lf 16845873339) (lf 16845873339)) (lf 1941613) (lf 3416479)) (node (node (lf 14832345229) (lf 891787497708085256) (lf 14832345229) (lf 14832345229)) (node (lf 581699) (lf 122057602613296) (lf 581699) (lf 581699)) (lf 16443547829) (lf 878304193461829676)) (node (node (lf 11879653543) (lf 1112496871106445348) (lf 11879653543) (lf 11879653543)) (lf 64327672045637) (lf 70926889590881) (lf 1135032463510175844))) (node (node (node (lf 2483134469) (lf 131951864905756) (lf 2483134469) (lf 2483134469)) (node (lf 1466515) (lf 639588121490604044) (lf 1466515) (lf 1466515)) (lf 13134604253569890156580) (lf 3391829)) (node (node (lf 1187981) (lf 95663954657326) (lf 1187981) (lf 1187981)) (node (lf 68723570810909) (lf 8707556835206096961550) (lf 68723570810909) (lf 68723570810909)) (lf 13503516619794991923246) (lf 13087408224)) (node (node (lf 10671562897) (lf 1062947927746248716) (lf 10671562897) (lf 10671562897)) (node (lf 98530627489893313900199942) (lf 129755660517446) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 8389615707) (lf 1026927929504596020)) (node (node (lf 59926672416805) (lf 1112510067393658948) (lf 59926672416805) (lf 59926672416805)) (lf 14967038103) (lf 3326217) (lf 1026919680751468596))) (node (node (node (lf 11208302727) (lf 9150395795362336374814) (lf 11208302727) (lf 11208302727)) (node (lf 1515671) (lf 8117306059743079727116) (lf 1515671) (lf 1515671)) (lf 1892455) (lf 3514795)) (node (node (lf 1253401) (lf 864793389479493690) (lf 1253401) (lf 1253401)) (node (lf 139100905971885) (lf 882783600880680974) (lf 139100905971885) (lf 139100905971885)) (lf 1974449) (lf 1135014318682636312)) (node (node (lf 55528357437477) (lf 1112518859862933518) (lf 55528357437477) (lf 55528357437477)) (node (lf 1794243) (lf 7231916400593078714404) (lf 1794243) (lf 1794243)) (lf 70926889361469) (lf 1026927930309902400)) (node (node (lf 15906349229) (lf 76974940848136) (lf 15906349229) (lf 15906349229)) (lf 16846135515) (lf 3195163) (lf 6641584554839210524696))) (node (node (node (lf 756688309946753156) (lf 6641611585233067819048) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 4362543129) (lf 8117450174931155845132) (lf 4362543129) (lf 4362543129)) (lf 136354878750888) (lf 3342703)) (node (node (lf 981871590655615122) (lf 136347495694408) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12953575599) (lf 122056126218266) (lf 12953575599) (lf 12953575599)) (lf 8121131093) (lf 107212987695134)) (node (node (lf 3154452519) (lf 14764703795) (lf 3154452519) (lf 3154452519)) (node (lf 16040714439) (lf 8117459212916736180292) (lf 16040714439) (lf 16040714439)) (lf 70927023726687) (lf 1135023667417153620)) (node (node (lf 11745419407) (lf 8707502788712033533960) (lf 11745419407) (lf 11745419407)) (lf 12839366271999406669852) (lf 3391797) (lf 7896044216647034552344)))) (node (node (node (node (lf 1335429) (lf 6641584557038233780252) (lf 1335429) (lf 1335429)) (node (lf 132504104607917) (lf 882780302345797640) (lf 132504104607917) (lf 132504104607917)) (lf 1144036915530023070) (lf 3342661)) (node (node (lf 81605370723245044522893318) (lf 8486529186987256873000) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 35738222026805) (lf 107761669537806) (lf 35738222026805) (lf 35738222026805)) (lf 1639378441399517228) (lf 3178881)) (node (node (lf 1302559) (lf 98415418540040) (lf 1302559) (lf 1302559)) (node (lf 1630403) (lf 107764756545596) (lf 1630403) (lf 1630403)) (lf 974935) (lf 1026927928967725100)) (node (node (lf 11342749833) (lf 999897534573559844) (lf 11342749833) (lf 11342749833)) (lf 14295916741) (lf 14167680482238421467232) (lf 136355549569144))) (node (node (node (lf 11074084997) (lf 9298194926834138529820) (lf 11074084997) (lf 11074084997)) (node (lf 11363716797751741530148) (lf 108861046964236) (lf 11363716797751741530148) (lf 11363716797751741530148)) (lf 130307497681061) (lf 3424599)) (node (node (lf 1450129) (lf 9150620984139798331438) (lf 1450129) (lf 1450129)) (node (lf 106115557187741) (lf 6936714440123032567822) (lf 106115557187741) (lf 106115557187741)) (lf 140203907735783) (lf 136352529252472)) (node (node (lf 12953297041) (lf 9529876494) (lf 12953297041) (lf 12953297041)) (node (lf 963883583311200390) (lf 129757136912476) (lf 963883583311200390) (lf 963883583311200390)) (lf 17114833147) (lf 1144021519816441908)) (node (node (lf 33538124849165) (lf 1062958375723958342) (lf 33538124849165) (lf 33538124849165)) (lf 16711852185) (lf 3260685) (lf 139647641436256))) (node (node (node (lf 13356032135) (lf 8412553054010376405022) (lf 13356032135) (lf 13356032135)) (node (lf 1466519) (lf 738667313292935180) (lf 1466519) (lf 1466519)) (lf 16040911047) (lf 3359079)) (node (node (lf 10268893321) (lf 1035930175722487866) (lf 10268893321) (lf 10268893321)) (node (lf 9298023808194401697948) (lf 891790800135438350) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 811091) (lf 878304192388087836)) (node (node (lf 88255274378863047984037892) (lf 11006271524) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1695823) (lf 8781496945983028166692) (lf 1695823) (lf 1695823)) (lf 139105067180253) (lf 1135014321366990912)) (node (node (lf 130304812884109) (lf 7305541231908302716936) (lf 130304812884109) (lf 130304812884109)) (lf 14967070875) (lf 3490079) (lf 6862972505321892069400))) (node (node (node (lf 1155085) (lf 9371729708147047514152) (lf 1155085) (lf 1155085)) (node (lf 8120639513) (lf 882782501369053196) (lf 8120639513) (lf 8120639513)) (lf 7315742819) (lf 3473779)) (node (node (lf 1286173) (lf 1144052852273938528) (lf 1286173) (lf 1286173)) (node (lf 17114325179) (lf 96768029491236) (lf 17114325179) (lf 17114325179)) (lf 8389566517) (lf 1135014319085289502)) (node (node (lf 15503532199) (lf 16577822828) (lf 15503532199) (lf 15503532199)) (node (lf 16174932113) (lf 990899678751719492) (lf 16174932113) (lf 16174932113)) (lf 140204578824415) (lf 1135024766928781398)) (node (node (lf 1450033) (lf 96766150443016) (lf 1450033) (lf 1450033)) (lf 138553297944788) (lf 3424567) (lf 9150422813661565763608)))) (node (node (node (node (lf 1335443) (lf 8486258964412544385052) (lf 1335443) (lf 1335443)) (node (lf 1466419) (lf 891787501600555016) (lf 1466419) (lf 1466419)) (lf 1585337444088922204) (lf 3342663)) (node (node (lf 9731956877) (lf 9150620980841263448104) (lf 9731956877) (lf 9731956877)) (node (lf 33539064504349) (lf 129751902421006) (lf 33539064504349) (lf 33539064504349)) (lf 139104396091565) (lf 107212988088350)) (node (node (lf 14966579355) (lf 806234502648332300) (lf 14966579355) (lf 14966579355)) (node (lf 11953868501719538221060) (lf 129754989428796) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 2023639) (lf 1144021519279570988)) (node (node (lf 102266259734690) (lf 98417297588260) (lf 102266259734690) (lf 102266259734690)) (lf 1098999269653364932) (lf 3162371) (lf 1144050657881211000))) (node (node (node (lf 13221798021) (lf 8486258965512056012830) (lf 13221798021) (lf 13221798021)) (node (lf 1098981675520925874) (lf 130851279847436) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 15906676901) (lf 3195229)) (node (node (lf 5838675991) (lf 8412553066105004310580) (lf 5838675991) (lf 5838675991)) (node (lf 103916399599773) (lf 8707601871202370748430) (lf 103916399599773) (lf 103916399599773)) (lf 140203773452463) (lf 878288798956634136)) (node (node (lf 105563720712336) (lf 738668407637180430) (lf 105563720712336) (lf 105563720712336)) (node (lf 180324806475844) (lf 130856782774366) (lf 180324806475844) (lf 180324806475844)) (lf 17114816747) (lf 131954483085370)) (node (node (lf 11879686309) (lf 1112518865097424988) (lf 11879686309) (lf 11879686309)) (lf 1794139) (lf 3211535) (lf 1144039659342381156))) (node (node (node (lf 9740205143286557491204) (lf 1026907583170740254) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 2023591) (lf 8707655913298387664908) (lf 2023591) (lf 2023591)) (lf 16175128805) (lf 3178861)) (node (node (lf 1515673) (lf 9298185936127558189114) (lf 1515673) (lf 1515673)) (node (lf 4362592287) (lf 8781713106670514438158) (lf 4362592287) (lf 4362592287)) (lf 2056439) (lf 107212853477404)) (node (node (lf 95119098552453) (lf 11811577904) (lf 95119098552453) (lf 95119098552453)) (node (lf 7449862223) (lf 8707854084876131860516) (lf 7449862223) (lf 7449862223)) (lf 139104664395965) (lf 125357412614216)) (node (node (lf 34637904994319) (lf 8781280757807751200776) (lf 34637904994319) (lf 34637904994319)) (lf 53332555817045) (lf 3457321) (lf 6862999526919656341528))) (node (node (node (lf 9887652997285959254020) (lf 9150395800859894513704) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 12953526425) (lf 8781541968785162420236) (lf 12953526425) (lf 12953526425)) (lf 16040960235) (lf 3424633)) (node (node (lf 51131384569869) (lf 806221308240166920) (lf 51131384569869) (lf 51131384569869)) (node (lf 1581121) (lf 122056797306916) (lf 1581121) (lf 1581121)) (lf 16980582645) (lf 878307491728326696)) (node (node (lf 8486285992611741450374) (lf 16577839214) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16107815056) (lf 990900778263347270) (lf 16107815056) (lf 16107815056)) (lf 1148555360443547838) (lf 16107724896)) (node (node (lf 1369121227842879528) (lf 122054918258696) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 1826911) (lf 3359035) (lf 8412679151501408124952))))) (node (node (node (node (node (lf 155655) (lf 6641539521041959993372) (lf 155655) (lf 155655)) (node (lf 132503030849709) (lf 8191093033839028895752) (lf 132503030849709) (lf 132503030849709)) (lf 105785658228184424664186958) (lf 3350935)) (node (node (lf 94568470151309) (lf 9298023796645367906344) (lf 94568470151309) (lf 94568470151309)) (node (lf 94905178124558541550665754) (lf 999876091680899084) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1958123) (lf 3187075)) (node (node (lf 121506572230797) (lf 806241099449761800) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953559217) (lf 107763951239216) (lf 12953559217) (lf 12953559217)) (lf 16980549845) (lf 1135014319756378152)) (node (node (lf 10920724715757726105608) (lf 806241101328810020) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 8043744303020015894674) (lf 8781713150650979549278) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 70927023808609) (lf 139651063988320))) (node (node (node (lf 872488965) (lf 7896017197248293535772) (lf 872488965) (lf 872488965)) (node (lf 1482931) (lf 1071931486695702536) (lf 1482931) (lf 1482931)) (lf 64328745918533) (lf 3260747)) (node (node (lf 11879456911) (lf 9150422825756193669166) (lf 11879456911) (lf 11879456911)) (node (lf 68723839311925) (lf 6936669404126758780942) (lf 68723839311925) (lf 68723839311925)) (lf 1957999) (lf 13087408200)) (node (node (lf 122606218076311) (lf 1112497969007476748) (lf 122606218076311) (lf 122606218076311)) (node (lf 125357547602052) (lf 129755526299716) (lf 125357547602052) (lf 125357547602052)) (lf 2039993) (lf 878307492533633076)) (node (node (lf 1417261) (lf 1071960077420576828) (lf 1417261) (lf 1417261)) (lf 14967038163) (lf 3178761) (lf 1135001673762045996))) (node (node (node (lf 4764852231) (lf 810734800788160542) (lf 4764852231) (lf 4764852231)) (node (lf 1515699) (lf 6493992581253686394892) (lf 1515699) (lf 1515699)) (lf 130307497435301) (lf 3318163)) (node (node (lf 10671546503) (lf 1135006070466150452) (lf 10671546503) (lf 10671546503)) (node (lf 106115557073053) (lf 8117414147233648443406) (lf 106115557073053) (lf 106115557073053)) (lf 1974509) (lf 107212585041944)) (node (node (lf 1859747) (lf 990890333842407438) (lf 1859747) (lf 1859747)) (node (lf 1695939) (lf 8117450182627737239578) (lf 1695939) (lf 1695939)) (lf 68727732019293) (lf 954870336271843392)) (node (node (lf 11611185293) (lf 129754385612908) (lf 11611185293) (lf 11611185293)) (lf 6376087579) (lf 3408153) (lf 9150287705672744402968))) (node (node (node (lf 756683911430455428) (lf 9150620975343705309214) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 3825639449) (lf 8117414146134136815628) (lf 3825639449) (lf 3825639449)) (lf 16175112361) (lf 3211631)) (node (node (lf 85232590831888008332066826) (lf 9298185939426093072448) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4228243487) (lf 107762474844186) (lf 4228243487) (lf 4228243487)) (lf 9224480056518695862450) (lf 878300893987373086)) (node (node (lf 8412526037914533249156) (lf 13154803780) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1958095) (lf 7231970450385677025328) (lf 1958095) (lf 1958095)) (lf 1139548160517701820) (lf 139651063988296)) (node (node (lf 11879702671) (lf 6493893499862860808200) (lf 11879702671) (lf 11879702671)) (lf 68725987057693) (lf 3309873) (lf 9297969744653746339864)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8486213928416270598172) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 132504104607919) (lf 8781496930589865377800) (lf 132504104607919) (lf 132504104607919)) (lf 1144036915530088654) (lf 3195205)) (node (node (lf 9961593097067773902854) (lf 1035920280117837864) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 16845856923) (lf 90169483231246) (lf 16845856923) (lf 16845856923)) (lf 68726792429613) (lf 3359103)) (node (node (lf 14832607389) (lf 891787500996575240) (lf 14832607389) (lf 14832607389)) (node (lf 680003) (lf 129754184122416) (lf 680003) (lf 680003)) (lf 991351) (lf 878307491996762156)) (node (node (lf 97318121808009) (lf 891811143516471332) (lf 97318121808009) (lf 97318121808009)) (lf 12544308438262509879364) (lf 70926889590849) (lf 1144039662764933220))) (node (node (node (lf 4630618117) (lf 1035913683048071196) (lf 4630618117) (lf 4630618117)) (node (lf 1482805) (lf 90169349013516) (lf 1482805) (lf 1482805)) (lf 15906676963) (lf 3490133)) (node (node (lf 11879456909) (lf 1144009971320029230) (lf 11879456909) (lf 11879456909)) (node (lf 68723570745373) (lf 8781343811501069385742) (lf 68723570745373) (lf 68723570745373)) (lf 13503584176538449985582) (lf 125357412974692)) (node (node (lf 12953313433) (lf 1071955127001006092) (lf 12953313433) (lf 12953313433)) (node (lf 98531217785703672605851654) (lf 130855172161606) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 8389615675) (lf 131954483036212)) (node (node (lf 33538393350157) (lf 1071964475467087940) (lf 33538393350157) (lf 33538393350157)) (lf 14430036119) (lf 3178765) (lf 1026922979286351930))) (node (node (node (lf 13355786375) (lf 9297969747952281223198) (lf 13355786375) (lf 13355786375)) (node (lf 2023609) (lf 8191093036038052151308) (lf 2023609) (lf 2023609)) (lf 13208400242012121219110) (lf 3375461)) (node (node (lf 153935386189846) (lf 1026922976333332538) (lf 153935386189846) (lf 153935386189846)) (node (lf 139100905971869) (lf 8117459183229922230286) (lf 139100905971869) (lf 139100905971869)) (lf 958547) (lf 878288799225069596)) (node (node (lf 55528894308389) (lf 1071955127135223822) (lf 55528894308389) (lf 55528894308389)) (node (lf 1925315) (lf 8117360116132747804708) (lf 1925315) (lf 1925315)) (lf 68727329366109) (lf 1035935129564659776)) (node (node (lf 15906218125) (lf 5682227753418909384712) (lf 15906218125) (lf 15906218125)) (lf 14832853147) (lf 3490077) (lf 6862945483724127797272))) (node (node (node (lf 106507) (lf 6862972514117985091624) (lf 106507) (lf 106507)) (node (lf 8120705081) (lf 8191237151226128269324) (lf 8120705081) (lf 8120705081)) (lf 136355549839528) (lf 3482023)) (node (node (lf 981886983952629915) (lf 138554572243016) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12953575583) (lf 129752707727386) (lf 12953575583) (lf 12953575583)) (lf 8121131061) (lf 1035935127282958366)) (node (node (lf 6912548903) (lf 14898937907) (lf 6912548903) (lf 6912548903)) (node (lf 13893165199) (lf 8707755023276515573828) (lf 13893165199) (lf 13893165199)) (lf 70927023595583) (lf 1144030866671910996)) (node (node (lf 12819226767) (lf 639585922467348488) (lf 12819226767) (lf 12819226767)) (lf 12839492374438441861148) (lf 3473717) (lf 837753100017549336)))) (node (node (node (node (lf 1597573) (lf 7084306414808068325404) (lf 1597573) (lf 1597573)) (node (lf 132504104607913) (lf 8117459179931387346952) (lf 132504104607913) (lf 132504104607913)) (lf 1144036915261587614) (lf 3162439)) (node (node (lf 927828394321764486) (lf 9150611973642008690728) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 35738222026797) (lf 108861181181966) (lf 35738222026797) (lf 35738222026797)) (lf 1639378441399468076) (lf 3277185)) (node (node (lf 52228882915343) (lf 135798813884424) (lf 52228882915343) (lf 52228882915343)) (node (lf 1728707) (lf 108864268189756) (lf 1728707) (lf 1728707)) (lf 2040055) (lf 131954482970668)) (node (node (lf 101716705222793) (lf 1112511164757819428) (lf 101716705222793) (lf 101716705222793)) (lf 14832804037) (lf 14167680482238421467200) (lf 138554572824700))) (node (node (node (lf 13221568645) (lf 9298275991627431346204) (lf 13221568645) (lf 13221568645)) (node (lf 103916265447589) (lf 120955675049996) (lf 103916265447589) (lf 103916265447589)) (lf 125909316706469) (lf 3473751)) (node (node (lf 14161240211) (lf 9298194936729743179822) (lf 14161240211) (lf 14161240211)) (node (lf 139101174472891) (lf 7231862345302922264590) (lf 139101174472891) (lf 139101174472891)) (lf 132507192058031) (lf 138551552508028)) (node (node (lf 12953264273) (lf 12013649934) (lf 12953264273) (lf 12953264273)) (node (lf 1035941177349128326) (lf 130856648556636) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 16980599019) (lf 878307492936286266)) (node (node (lf 59927477723173) (lf 1071965574978715718) (lf 59927477723173) (lf 59927477723173)) (lf 14363033752) (lf 3293453) (lf 1035953268285292644))) (node (node (node (lf 7305658333200028598407) (lf 8486340030305348829214) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1564839) (lf 7231916387398939181068) (lf 1564839) (lf 1564839)) (lf 16040911015) (lf 3408231)) (node (node (lf 1253527) (lf 1135009369001033786) (lf 1253527) (lf 1253527)) (node (lf 9298010295745849426076) (lf 8707854072781503954958) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 111830139851395718072385586) (lf 878307490923020316)) (node (node (lf 88255274414894044026257412) (lf 12013830180) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 6375989319) (lf 8117450188125295378468) (lf 6375989319) (lf 6375989319)) (lf 139105067180221) (lf 1144021520621748288)) (node (node (lf 8707709976289488437388) (lf 8117197971152999383048) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 14698569883) (lf 3309861) (lf 7084333434206809341976))) (node (node (node (lf 1206980094170578948) (lf 6862999535715749363752) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 12953526453) (lf 8117459182130410602508) (lf 12953526453) (lf 12953526453)) (lf 8255283307) (lf 3252619)) (node (node (lf 33537051025421) (lf 9150621013826612281444) (lf 33537051025421) (lf 33537051025421)) (node (lf 12819226783) (lf 103365099356196) (lf 12819226783) (lf 12819226783)) (lf 7852564565) (lf 1144021518340046878)) (node (node (lf 11745419427) (lf 15972810803) (lf 11745419427) (lf 11745419427)) (node (lf 1966286) (lf 8781650085962545086532) (lf 1966286) (lf 1966286)) (lf 140203773386943) (lf 1144031966183538774)) (node (node (lf 26941189365801) (lf 107761266884616) (lf 26941189365801) (lf 26941189365801)) (lf 121510666338460) (lf 3473719) (lf 9297996766251510611992)))) (node (node (node (node (lf 1597587) (lf 9150341751067296202780) (lf 1597587) (lf 1597587)) (node (lf 434227) (lf 8191345235418162102280) (lf 434227) (lf 434227)) (lf 6913040483) (lf 3375433)) (node (node (lf 9731956873) (lf 9372062974519473537064) (lf 9731956873) (lf 9731956873)) (node (lf 68723570860085) (lf 130851414065166) (lf 68723570860085) (lf 68723570860085)) (lf 1135039063399416036) (lf 107213659177000)) (node (node (lf 10671546511) (lf 806241099718197260) (lf 10671546511) (lf 10671546511)) (node (lf 11953940559313576148996) (lf 130854501072956) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 2039929) (lf 878307492130979886)) (node (node (lf 128654538801314) (lf 846775148047990832) (lf 128654538801314) (lf 128654538801314)) (lf 1761367) (lf 3227907) (lf 1144052856904466556))) (node (node (node (lf 1105927) (lf 9150341752166807830558) (lf 1105927) (lf 1105927)) (node (lf 1098979476296319140) (lf 9396289548) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 16443547845) (lf 3277149)) (node (node (lf 5838725143) (lf 8486340042399976734772) (lf 5838725143) (lf 5838725143)) (node (lf 139100906021037) (lf 7305703364793423233038) (lf 139100906021037) (lf 139100906021037)) (lf 9372026984762365821102) (lf 878296495538143256)) (node (node (lf 105563586494608) (lf 806234502782550030) (lf 105563586494608) (lf 105563586494608)) (node (lf 745551) (lf 130857722298476) (lf 745551) (lf 745551)) (lf 17114816731) (lf 1116999922454822970)) (node (node (lf 12685025453) (lf 1071977669606621276) (lf 12685025453) (lf 12685025453)) (lf 6376104027) (lf 3244303) (lf 6641530511643681980440))) (node (node (node (lf 9740205152082650513412) (lf 1035914782559698974) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 9076653869361316282518) (lf 8781442889593360089100) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 16711999717) (lf 3195245)) (node (node (lf 12416393353) (lf 9150620990736868098106) (lf 12416393353) (lf 12416393353)) (node (lf 8523358271) (lf 1062927585975828494) (lf 8523358271) (lf 8523358271)) (lf 2056419) (lf 131954482839580)) (node (node (lf 125905692598437) (lf 12013928496) (lf 125905692598437) (lf 125905692598437)) (node (lf 6375989263) (lf 8707863092075386617892) (lf 6375989263) (lf 6375989263)) (lf 139104127525053) (lf 126456924258376)) (node (node (lf 61026184060943) (lf 630578723212591112) (lf 61026184060943) (lf 61026184060943)) (lf 68725987057755) (lf 3522857) (lf 7896017195049270280216))) (node (node (node (lf 95117487743109) (lf 7084387486198430908456) (lf 95117487743109) (lf 95117487743109)) (node (lf 16711688377) (lf 891789700623810572) (lf 16711688377) (lf 16711688377)) (lf 15906726115) (lf 3449251)) (node (node (lf 1279072875734867994) (lf 806222407751811080) (lf 1279072875734867994) (lf 1279072875734867994)) (node (lf 70922862567473) (lf 129753378816036) (lf 70922862567473) (lf 70922862567473)) (lf 16712114405) (lf 107213658587176)) (node (node (lf 1384489) (lf 1048627) (lf 1384489) (lf 1384489)) (node (lf 1966224) (lf 8781650087062056714310) (lf 1966224) (lf 1966224)) (lf 1148553160883421374) (lf 136352529055840)) (node (node (lf 1369129474381430828) (lf 129751499767816) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 69825498701911) (lf 3391803) (lf 8486529178191163850776))))) (node (node (node (node (node (lf 548871) (lf 6862900449926877265948) (lf 548871) (lf 548871)) (node (lf 106114751783081) (lf 738665114269679624) (lf 106114751783081) (lf 106114751783081)) (lf 140202699612375) (lf 3375425)) (node (node (lf 94568470126724) (lf 1026913080728682536) (lf 94568470126724) (lf 94568470126724)) (node (lf 12819341499) (lf 8781713105571002810380) (lf 12819341499) (lf 12819341499)) (lf 1925347) (lf 3219847)) (node (node (lf 121508719730843) (lf 846775145363636232) (lf 121508719730843) (lf 121508719730843)) (node (lf 869299194305118384) (lf 108863462883376) (lf 869299194305118384) (lf 869299194305118384)) (lf 16980549813) (lf 1144021519011135528)) (node (node (lf 10920724719606218145800) (lf 846775147242684452) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1744981) (lf 1071986462277091436) (lf 1744981) (lf 1744981)) (lf 70927023808577) (lf 131956697751652))) (node (node (node (lf 2483101701) (lf 8486313007608072929308) (lf 2483101701) (lf 2483101701)) (node (lf 1532083) (lf 78074720927756) (lf 1532083) (lf 1532083)) (lf 59930162274341) (lf 3293515)) (node (node (lf 9731940489) (lf 864786790799114286) (lf 9731940489) (lf 9731940489)) (node (lf 68723839311901) (lf 7231817309306648477710) (lf 68723839311901) (lf 68723839311901)) (lf 69826438291503) (lf 116561319952468)) (node (node (lf 10671595665) (lf 990890333708189708) (lf 10671595665) (lf 10671595665)) (node (lf 56630687899719) (lf 130855037943876) (lf 56630687899719) (lf 56630687899719)) (lf 2056315) (lf 107214463893556)) (node (node (lf 33538393350181) (lf 891820490371940420) (lf 33538393350181) (lf 33538393350181)) (lf 14430134471) (lf 3211529) (lf 95667176079406))) (node (node (node (lf 9597689991) (lf 8412526032412612132894) (lf 9597689991) (lf 9597689991)) (node (lf 1564857) (lf 7231862344203410636812) (lf 1564857) (lf 1564857)) (lf 134705543946405) (lf 3440993)) (node (node (lf 14429708439) (lf 9298185932829023305780) (lf 14429708439) (lf 14429708439)) (node (lf 139101174472877) (lf 8117450176030667472910) (lf 139101174472877) (lf 139101174472877)) (lf 16175177905) (lf 131954482806808)) (node (node (lf 1351717) (lf 999897533097164814) (lf 1351717) (lf 1351717)) (node (lf 1794255) (lf 990876589007536154) (lf 1794255) (lf 1794255)) (lf 70926889492573) (lf 963877535526600768)) (node (node (lf 15906218149) (lf 135805524770924) (lf 15906218149) (lf 15906218149)) (lf 14967087323) (lf 3490073) (lf 9297861658262689251352))) (node (node (node (lf 756688309476966532) (lf 9298194927933650157598) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 8120639541) (lf 8781496932788888633356) (lf 8120639541) (lf 8120639541)) (lf 16711983273) (lf 3285391)) (node (node (lf 85232590957989897477251082) (lf 9298276011418640646208) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 8523341855) (lf 108861986488346) (lf 8523341855) (lf 8523341855)) (lf 8389599349) (lf 878307491057238046)) (node (node (lf 8412526040113556504708) (lf 16577495108) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1695887) (lf 8117450201319434911804) (lf 1695887) (lf 1695887)) (lf 1139544861982818492) (lf 116561319559252)) (node (node (lf 16040468655) (lf 6936615357632695353352) (lf 16040468655) (lf 16040468655)) (lf 68725718556701) (lf 3326257) (lf 837753098406936600)))) (node (node (node (node (lf 1106053) (lf 9150296715071022415900) (lf 1106053) (lf 1106053)) (node (lf 132503030833321) (lf 8117450172732132589576) (lf 132503030833321) (lf 132503030833321)) (lf 1004422578034032798) (lf 3227973)) (node (node (lf 9961593105863866925062) (lf 1116985074618466344) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 9224227824150620029082) (lf 96766553096206) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1639378441399517284) (lf 3383707)) (node (node (lf 121508719730829) (lf 1062947927477813256) (lf 121508719730829) (lf 121508719730829)) (node (lf 811075) (lf 130853695766576) (lf 811075) (lf 811075)) (lf 1040503) (lf 107213927022636)) (node (node (lf 101716168319113) (lf 990890335318802468) (lf 101716168319113) (lf 101716168319113)) (lf 1531287651155091524) (lf 70926889394241) (lf 131956831969382))) (node (node (node (lf 4630814725) (lf 8486529180390187106332) (lf 4630814725) (lf 4630814725)) (node (lf 93091568025198314593337380) (lf 96766418878476) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 15369789637) (lf 3359063)) (node (node (lf 1187977) (lf 131953073061934) (lf 1187977) (lf 1187977)) (node (lf 106115557187765) (lf 693632416530776078) (lf 106115557187765) (lf 106115557187765)) (lf 13503584176538181550126) (lf 126456924602470)) (node (node (lf 12953313425) (lf 1071933685114978316) (lf 12953313425) (lf 12953313425)) (node (lf 98531217821735768159698950) (lf 13288603718) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 8523833435) (lf 1116999922052169780)) (node (node (lf 59927477755949) (lf 107764153057348) (lf 59927477755949) (lf 59927477755949)) (lf 9076798001593970114710) (lf 3195149) (lf 1135012668878323776))) (node (node (node (lf 13355835527) (lf 837756396941819934) (lf 13355835527) (lf 13355835527)) (node (lf 1564851) (lf 8707601870102859120652) (lf 1564851) (lf 1564851)) (lf 13208400238163494748198) (lf 3391845)) (node (node (lf 1261038683667218440) (lf 1035930175722291258) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 139100905906333) (lf 8191246159524894654478) (lf 139100905906333) (lf 139100905906333)) (lf 1007715) (lf 878296495806578716)) (node (node (lf 55528894341157) (lf 98415821193230) (lf 55528894341157) (lf 55528894341157)) (node (lf 1925339) (lf 7231970443788607258660) (lf 1925339) (lf 1925339)) (lf 68726792364093) (lf 131954483134528)) (node (node (lf 103915460010125) (lf 6493884492663606050824) (lf 103915460010125) (lf 103915460010125)) (lf 14967070931) (lf 3408159) (lf 756688306724732952))) (node (node (node (lf 122891) (lf 7084333443002902364200) (lf 122891) (lf 122891)) (node (lf 3825541145) (lf 8707745985290935238668) (lf 3825541145) (lf 3825541145)) (lf 1925227) (lf 3359091)) (node (node (lf 981886983818403986) (lf 1117019159478976608) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 17114341567) (lf 130852219371546) (lf 17114341567) (lf 17114341567)) (lf 8389566565) (lf 131954482855966)) (node (node (lf 6912598055) (lf 15838576691) (lf 6912598055) (lf 6912598055)) (node (lf 16040845519) (lf 891820486949388356) (lf 16040845519) (lf 16040845519)) (lf 115457138711704186634747966) (lf 117660831187030)) (node (node (lf 16040452239) (lf 84671522357256) (lf 16040452239) (lf 16040452239)) (lf 12839492372788973043740) (lf 3506485) (lf 8412553050711841521688)))) (node (node (node (node (lf 1335431) (lf 756690505747988508) (lf 1335431) (lf 1335431)) (node (lf 132504104607889) (lf 8191246156226359771144) (lf 132504104607889) (lf 132504104607889)) (lf 70925010329693) (lf 3211591)) (node (node (lf 927837190414786694) (lf 9298185926231953539112) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 68723839311931) (lf 120955809267726) (lf 68723839311931) (lf 68723839311931)) (lf 139104396091621) (lf 3309953)) (node (node (lf 10551960982613777399830) (lf 806222408020246540) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1859779) (lf 120958896275516) (lf 1859779) (lf 1859779)) (lf 2089207) (lf 1116999921515298860)) (node (node (lf 12416589993) (lf 1062947929356861476) (lf 12416589993) (lf 12416589993)) (lf 16443482325) (lf 14167680482238421270592) (lf 139654084452478))) (node (node (node (lf 11074117765) (lf 6641584558137745408030) (lf 11074117765) (lf 11074117765)) (node (lf 134702859460773) (lf 122055186694156) (lf 134702859460773) (lf 134702859460773)) (lf 16443613413) (lf 3539287)) (node (node (lf 945853788618670227) (lf 837768491569725492) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 103916399665309) (lf 7305649321597894688782) (lf 103916399665309) (lf 103916399665309)) (lf 140203907735759) (lf 139651064135806)) (node (node (lf 105563720745112) (lf 693632411363393550) (lf 105563720745112) (lf 105563720745112)) (node (lf 1035945575395639430) (lf 14764998748) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16980599003) (lf 107214866546746)) (node (node (lf 59926403915789) (lf 135802974634054) (lf 59926403915789) (lf 59926403915789)) (lf 16644751512) (lf 3326221) (lf 1117018061578109028))) (node (node (node (lf 40134926082057) (lf 9150422816960100646942) (lf 40134926082057) (lf 40134926082057)) (node (lf 1564823) (lf 7305703363693911605260) (lf 1564823) (lf 1564823)) (lf 15503777959) (lf 3457383)) (node (node (lf 12416393353) (lf 8486529196882861523002) (lf 12416393353) (lf 12416393353)) (node (lf 4362592315) (lf 990869991937769486) (lf 4362592315) (lf 4362592315)) (lf 2056437) (lf 107212853280796)) (node (node (lf 95119098552483) (lf 11006828580) (lf 95119098552483) (lf 95119098552483)) (node (lf 7449731143) (lf 8191237164420267802660) (lf 7449731143) (lf 7449731143)) (lf 139105067049149) (lf 116561319460936)) (node (node (lf 1433647) (lf 8190984947447971807240) (lf 1433647) (lf 1433647)) (lf 16846119067) (lf 3326245) (lf 783709904489005080))) (node (node (node (lf 1206988890263601156) (lf 7084360464600666636328) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 16711622837) (lf 8191246158425383026700) (lf 16711622837) (lf 16711622837)) (lf 7449960547) (lf 3375481)) (node (node (lf 51129237069837) (lf 9298276032309361573990) (lf 51129237069837) (lf 51129237069837)) (node (lf 17114325167) (lf 107763145932836) (lf 17114325167) (lf 17114325167)) (lf 7852564533) (lf 878296496611885096)) (node (node (lf 11745419399) (lf 15973376110) (lf 11745419399) (lf 11745419399)) (node (lf 1687696) (lf 8781713136357328388164) (lf 1687696) (lf 1687696)) (lf 1148555360443678942) (lf 125357412614240)) (node (node (lf 35737416622121) (lf 108860778528776) (lf 35737416622121) (lf 35737416622121)) (lf 138553297944732) (lf 3506487) (lf 7896161310237346398232)))) (node (node (node (node (lf 1597603) (lf 9297915703657241051164) (lf 1597603) (lf 1597603)) (node (lf 483379) (lf 990866693402886152) (lf 483379) (lf 483379)) (lf 8634112179769926238370) (lf 3162443)) (node (node (lf 97316511015049) (lf 131952938647596) (lf 97316511015049) (lf 97316511015049)) (node (lf 68723570860061) (lf 9530507278) (lf 68723570860061) (lf 68723570860061)) (lf 1080994218402152620) (lf 107213927612460)) (node (node (lf 14966579351) (lf 882803942651101196) (lf 14966579351) (lf 14966579351)) (node (lf 11953940565910645915652) (lf 12617515068) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 13872528070710259515448) (lf 107214061240366)) (node (node (lf 128655344124076) (lf 882803945067020336) (lf 128655344124076) (lf 128655344124076)) (lf 52232641470535) (lf 3252619) (lf 92368640999464))) (node (node (node (lf 1006706695) (lf 783713203023888414) (lf 1006706695) (lf 1006706695)) (node (lf 466967) (lf 7231817308207136849932) (lf 466967) (lf 466967)) (lf 16443547813) (lf 3293533)) (node (node (lf 10671562903) (lf 9150422829054728552500) (lf 10671562903) (lf 10671562903)) (node (lf 139100906021021) (lf 8117360104038119899150) (lf 139100906021021) (lf 139100906021021)) (lf 9372022478413690945710) (lf 878304192119652376)) (node (node (lf 1351843) (lf 846775145766289422) (lf 1351843) (lf 1351843)) (node (lf 876623) (lf 15838740588) (lf 876623) (lf 876623)) (lf 17114816699) (lf 1135014320964337722)) (node (node (lf 11879686285) (lf 1071978769118249054) (lf 11879686285) (lf 11879686285)) (lf 6241869907) (lf 3293455) (lf 6862891440528599253016))) (node (node (node (lf 92918464454791) (lf 1134993975838244894) (lf 92918464454791) (lf 92918464454791)) (node (lf 1515577) (lf 792710508821479436) (lf 1515577) (lf 1515577)) (lf 16712081639) (lf 3244397)) (node (node (lf 1269787) (lf 9298194943326812946490) (lf 1269787) (lf 1269787)) (node (lf 4228341807) (lf 1071934785230585870) (lf 4228341807) (lf 4228341807)) (lf 2056403) (lf 1116999920441557020)) (node (node (lf 6641602578041397330052) (lf 11812134960) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7449731087) (lf 8781650068370359042084) (lf 7449731087) (lf 7449731087)) (lf 1139548161054703836) (lf 16107724872)) (node (node (lf 61026049777679) (lf 78074452492296) (lf 61026049777679) (lf 61026049777679)) (lf 68725718605909) (lf 3178801) (lf 810731502253277208))) (node (node (node (lf 95118293082253) (lf 8412553059507934543912) (lf 95118293082253) (lf 95118293082253)) (node (lf 12416524441) (lf 8707854071681992327180) (lf 12416524441) (lf 12416524441)) (lf 16846266603) (lf 3473785)) (node (node (lf 10537361549) (lf 9127223304) (lf 10537361549) (lf 10537361549)) (node (lf 11806492703664705601592) (lf 130852890460196) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 16712114389) (lf 107213658783784)) (node (node (lf 26940786663433) (lf 1466496) (lf 26940786663433) (lf 26940786663433)) (node (lf 5839167571) (lf 1062958372301406278) (lf 5839167571) (lf 5839167571)) (lf 70927023841401) (lf 138546787385411)) (node (node (lf 1369129474381430824) (lf 130851011411976) (lf 1369129474381430824) (lf 1369129474381430824)) (lf 53332690001951) (lf 3440955) (lf 9150620972045170425880))))))
set_option maxRecDepth 524288 in
private def p18256 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x143429045718a1e15c22b7c50f0add0cbe185832e81cf01c4073432986160ca2196c30b065902460378090845f08741174233843a08ca045c06f0115024e0378092811b01bc046432b86160caa03ac06d00e901e6036807880f701b403d46038c12180a2eec6090bb9167633e859c8baf18142eb45c18c0a170230fc6870c3d18b6325862c8b9b192c2e646518cda1942327c68b0ce1191634586888c4f1a2c32745fd8d1617f2312c6450d2d188e3338694801b19d400646198cea18622fac6850be9166e342859a89ab19cc26a43438c4a0d0a310c6230685187e31083428bef189c1a145f58c3e0d0a121c5f7048517ce2fa82428b3b17cc121400d8b3a00322cdc59b00192e5e1ac806f172d2ef628b8bbc86630c4c19845778a2e15da2bcc5170af10e1618a83848afb145c2be40b7845602da11dc22504750a8628c82a088b3146422c419789ee065a19bc313066d0cce1898332883f0c5c20f432186220c82192c31106490ebe28d83ae98eb0d9c04e487d838e21f25dac311176931ce1c383f48c87199c32141bb837621da631c60d0b4d0f2e1e58c62981b00cc6064be786d22f9a638c34707e919a63228668887b10bc21e84e498df15ac2564c6d805a06dc213859e809714e40d040498092012a633c0a718cd012e025825c98d711c425641839816016c137818298d3197c2484c678216319601880808b5718142d5456780b60e7406583b480d7040c2b3406980d2003c035432386220e5401d8322832312140f3819c82d3064412e416182d2004c0b04c63879213922fcc2430c1217e22e5c6870b9530d62438c3498c313ec2b04bf7862200d45fb4c5f86220c8a62ec5a70b5f1a1c2d74b69862200ec1924b6796ce151c5b44c5b83462e261138b8898b31d243aa85850ea1315e1e383f498ab12e461241ed83da0972629c07f0d450a3e113828e98a315242a78ad6989f12242724c4d81b204ea625c13f0341179e30285e68ce319c426a45d38c96174a624c4210921311e26183748c8f19ec32346338cfa18ca622c0a306ed310e09f816498830c5c2438350987f122424384e4987b0f1c1fb4c3b862200d41924c398236305a61bc3d301d930d60a281a28aeb15d420946cd8d9a04bc36a4c27806e309a619c31709c930c609f815e985f105c1f64c2d838a2ee2615c04701422e322dbc6050b6d30a61ca83f4984f07140434c07890a068c603819e8c771a1c31d4c25890a068c00f8350984712141a84c21838a057a60fc10b078e104c1fa83f70ae630762828560813b011c04e8094983700946084c19890a068a60bc3d301d5305608580809827009403b4c11867e300a607c51b0a2e1032606c13f0041302e012805c98130a240764c07827e0752602c1c3027e058a601cbf500ed18fe20a863e980308ac114802097eb2e3c2494151830205422f2c6450bc919860168bf482b705b40ad44158c8a1982208c415068e10425ffc349069e103a25bc4b709620d425e5c51705e62f2a2bdc5170af50af615e85390ac116e62dc86850b4918a6314834297fb0bbc18345a98cea16a25fdc5bb0cbb1a1c32e468f88d20eda142c21f01c20a12346c21f0509181e303868f0d1903961e2811501c92fce5f9807697f316ec306c6870c192fde1ca832297eb01d418d8bf38b6e18143094bf18c3219d42de4bef8a22056a2fdc68f0bf52fb607b8ae497d710b42724bd197a208c25f4cbcf04612ece10f82e101c2143413980b917652f9e1d4840e97cb0e442724bd38a1a099c5e94bd78a062f5a5cdc27905de085418341838306090c5cd85d89767045c1218bb30ba108c610e823097c7145c29985768c571a2c3154be1844a0b0c13a85070475176e33685da97bf126c2b24bdd87c62f6e0708ae88cf719f433d468181a216862d0868097b314cc2b04bd7892e15825eac2710a1a0874276814917a714841178bd18bd619e231ac6350caf19b432b4bcf979a0332337c5c30199168e2d1866f09a92f362e285eb8d1617aa5e5c53f0af517c62d185f10485194e3478652979303345e3c2431736170a5e2c4e104b92f0e285823c83d3145c17b857b0afa13840f4825c8b8f036403345a18b42171a5e0c2270a2e14fc2724239844a08e211ec22504792efe2968283843e0a0a317c68f0c5d2ef6299857890fb120443bc13f0339159e1e680ea8acb159c26b8564902b205443b829b10f92eee1d48332977300dc041465f8cbe183e33a860e976f095418343a38a260e8a5dac03906492ece33e85f2866b0c4c19a427f84f209fc09d4bb1805606a403b8baf83f616bc34385e082e7025404b806500c6031c17a827f02e5167e03b85b10b3e183c18e4bad8b6618f6333863c975712041a845d58c8a17525d4c3cf09c92e9e0ee808e974b0f4c1a84ba386ca130c1bc407780da01da5d0c4c5093d2e7e01781810672010402e408f80de023a0f2c1e5012d18c61d084d50c621a2c33846158d0a18525cec2430bd22e6e34785f0831b06340324b99803e004c1924b97808a023a5cac19300c92e4e2d68b918d0a16e2069c0d304b9172634285c8971f198432285b4971b0d9c04b4b8b86920dda324c64b0c9105ce28c817304b92e26179853f051d12ee28b84bb054305e422c419784c208740a782a1045d062e0cb818b04b9056e20e844c82af0d340ab815b0041) (ReplayFast.packedGroup 6 0xb418d44f1872a0c8222ac41d08ea2eec5f743eb8c2a2e440228d13011a0e7468f4353827e0a240d0433d86c20dda196c0410659037606e835306ee0dd40518a9d06ba0d6459d8b2d078e0ea42078331025611520cac1b100ed05ce0798c72823306c460840dd81ba2cb41ac8a9d01460d4c1bb40dd86a625dc4bd84f116760d7454e804f0232028463a8335066605cc04b8179018e00c401981d705ea097451d8aff16760d7454e80a101ba01a40be819517622c3a08cc4f116760d7454e8353023228ec04d83768233199c4ff84f116760d7454e8b35004a0464641838709e22cec59a833d07d6105c5a0466793fe13c459d835d153a028c2788b3b06ba2a740278353066a199c593832108b60de2333c4f116760d7454e8353009e0cd459a835306f22d042628b3d0a8e19d422d84cb08c2199c3d183190f4119d659a8b41167a151c33a84cb0ccf2c3c3338181147630b457f467588c21e7a08cc0f715de028c08c86749a8302ac6164c8399061902656c0b306f913c6278835319960dd465684cb161d32b64ff8b3d166a0d4c1bb8b410a8e199c0558a3a89e30d4c67843e184ca03321c7c3e109e20e3a19bc053066d01460288cac81b7041406d4d3f800a16b2623c36106c60eba1b2c365188d34f6020833900b534ee1ab832a9887310c0ea4d3989960dd2229c5db04650dae1b584529a6f0d8c1bb4d35873a34ce1ac8d129a6304543454d2f82160212696c50d04e602e42ce4cdf807e337c02e464b843a0a6c32544bd971212f22e4c02d00ed00162e48b9106ba0012695c03f008a274a045c03f011534a61cb83ca899b0ff42664093808a0d640494d2783622fca663c4ed198d2fce0168bf30635349601f805c8b3f0c242cf4d239022201414e88069a4300fc63ecc7d0b59347e089840e814f00c405380629a3b01141964d1b83ba12aa68cc06300ca05c40694d1786ce0dda68ac01101012fd65fa807a9a2701141954d1187a6046c2074d0f89020682686c1190129342e0778d0980360682683c0410655341607b8d03805a01d2317c28901dd033e1198bcd019d14de2318162899b02ec13280cd0b86171431785eb0742133411845358a6a14dc1a84d01801e005c0b3467d809a19f267fc10b07e906ee24281ba99fb14cc2af4cfb89da148267cc2f709722ef217fc58305ba0bfa67bc4b30af911ee23d84a099eb14cc2bd4cf386c20c8462f845b001e0cd2678c4c506e930be1de8c2e99af01bc08a83c519ae0232677c02b036e01da676cbbb089933ae1fa83f90776150c674c5f50cb6124a673c34919cb2ffc20682f90af1176e2ed85ec99c70d3c24f4ce18206036e1e683f481ab036c06a825c99bf31f42d24cdd81ee0f0c1f54371801a16c2090c371024202522ebc5d70cc52e3e5c7807699b70f0c30f4cd99722177a66bc5c10c5107be24281ee8d2f1a5c2fb4b9f867200a45cf4c218b5601725cfcb9f084e308265ec3d11979335620a85f699a717e43414cd187a20d42667c02f084e0c7a666c04506b202321d6c3ad066502460ee809082e70db4026833502e60cca665c04d0c092e9e1af8ba6999304140404cc784ce147a0f2c0dd03c933161fb83f50a0a14d4272460586261812661c53f05e615e2660c48901ad32fe2dd865d196532f62448350997712ac33485be997311040b24cb780720e5462f4cb5884e32ce2388490813f011c04f4cb186b617d20f6c3190e9507960f581ec813f027c0f245d98be217640c34caf88720c82656c05304b932ae24081c11953131c24f4385874a0e12653c08d172601d2652c03f00b52e962428ba4994706740d0817105e207c222bc41707d10cde22b8336994306a403b4c9f828a107a64ccc99172d32762f885c301a1326e1758306813b04841b8809c993316ec2d78076992f057c0b18443047507be0f781a2992b0d743434c938382127a63fc35f18fe023a222c44516d1324613b823a991f31fc5cb4bf197e22e5a605c1a90302304c62e8c0a9917110c2198c8a991b0f542724c8b87960fdc1fa855317c932260d48b9f18ba304a643c1c7093d32160e680828cfb0dac33e4c81838e04fc0c98c808f4b12040e087a497d710dc5f544298852194426a4bd38692127a2f9c6570be50e661af8bd281af0e4c1cc84e481a7035c0694c838b6e01d2640c0330876058a63fc1d710f90a3e178828e8f4b131c21c849e818b15943d240c184ba0304062802098fb2e440464c7b8a8e1252229c453066110be1928c5f0726142421784e4974b0dbc5d24c7988420c9263bc04d004131b62a3849298c70ea41984c2198c60c7260fc36f183d306e19c831a981b03640344bd3807e2e9a228c14108a12eee32786548d230ef431446038c061a42223c435088e139234bc66909551a5601280748d1700fc04646898362304a228c43108a2107a343c03f011d115622f83b682f711540bd40e583ba2e5a002c11501ca0014046468588e20774256467d88a60cd233ac36d009e0252339c03f0b5a2e440474671809a0c4c6064183804a060a336c037184105ce02381728cc301b4330459f805a167a333c1b11835192e2768bd28c130c24636457586de15d2072c07101c9056e288815a8c0b0da45dd444f8a22113a226c51108990c6e184831a863f0c2418f431d86120c721d0c5130741147e286851e8a43)) (q (ReplayFast.packedGroup 6 0x2e3a2cbc79f01e1077e07d8596830702e417281df030536662d7860d02e50dee1a2837a97cb0e5c5f244a98a1e14442544c4f879a041c1fb4b95808e02845ca4933834630d4627435586aa24ca6cbc6630b6e359a6cac50308912ebe5d7819487f304341fc4b9580662e526c9c525076d36461ad89329b1f0d4c1448d8d82020d3c076469788e21a5a31fc63f092935ce28d85170821350e2a18d29870e0fe2533c61f0cc911e60d78a6686db0db419a447788ee11e209ec1a3033a075415882bb0279348628a83b69a3b11c41ab85f48c6311c41ab861e87170e2c1c48630981306bc2a78c089a370bbc2be4d13821e0212684c3a509c9341e0a0841e99f706bc2a78ce988e2124a66bc6570cfd332e3298ca98cee1482650c42108d5327e1648164992711c46494333884e0cca641c4271905324e017842703560cca647c22504520592646c46f0925033e27980ce990711c41994c7f8036057a637c31907dd30262388ce8831304fc6044169831205a2634c02f084e32d42eb815298130a240e1819a926701c44994a53884e06ac248455b8ad6294a1e5c97d07ea156c1e5497d87ee34a41fc496f808e00cc600496d975a01ea4b5c481192525a61ab8d0692670f142fa48f98456089c077400d801a357449947a3827e0a3a310c0a10c411e7e1eb8c8c851f0684147819c8cfb120468440e9803603a233ac015003e057a338c35b18dd18861b387a2813f0d9c04f45978372320a067c265019d14a61ae8cd682a3009c0a844c786b2344a260c4e90a41120e1338d2085bb0b74294447b86b23472228c4ed1a850d4e0e18352870b02a433a438384ce33ea1b8c3cf07090cce634831c84730b0c11c421b89021e7a0f1c03918bd06ee2438c9e82ab120c22840e3879a040c1fb40c386c20dd205bc2eb03e1003607188ff001a25a4058c0af06790036016830900de088c1108045001a16f40588155191e254a058c0e311fe05544a988f9043625bc05b81a5036206e44ad8963027e063c0f18049016102de07188ff02aa165c4b5802d061201bc111822100ee16d42d686690b3600f4022896912a619c418983611b260134199844b01860e0c05b83cd18460d444ba846f06be346a0aac02d02aa25bc21381b71ae636420aac02d090206ec4b181b306e2256c0e08d73036600b4110821d02aa108465443718376258c0d980e311fe00b4184806f0446088465085b50b5a17942cd804512d219f44ba81dd03fa0bf44be41bb8902165c4b5802d0aba072c25084a30842131c4ad8ca1035216d42ea8d8e81c7165c4b5802d061201bc1118221007e166c2d68c13034a11ec4ad80e312a606dc0d9896f12c6131c2ae84810941038e23d895b061200b40378223044200fc2cd85ad182600342de83710b2e25ac260896f0372258c0dd897506be11c404686210226038c6048950898313040dd8974898300fc63f447b861200b40378223044200fc2cd85ad182606942cb896b1b3236340d6897512de258c2ae84c108f5165e6cb836512ea0d7c016830900de088c110859712da332c4b48045001a0dc42de80f301f62e9c6ca45979b2e0d944ba897d082e165a684c2891a1203a26ccc06f0446088401f8399001a16f26cbc36512ea0d7c016830900de088c11088ff007e00341b885bd01e603ec1cc8d95811a044c4ad896301660c1409c4d9392b602c44a94d91836e363a058c03301610dc61118221005a0dc46814d8f84420874015815482e7199c0b98d028cc30c243304151844208740a84d8d844608841b88194996b06ac65a4603878e0fca143c11b0c05078e0de828703c6066a301c3d3020203aa0c6c0a10c0502c6058818c9b1711941bc4d8986c60dd233dc67b0bfd361e00f819c98cb02a4632436b87520daa6c2c501192130ce18a8c3299830c441a88c41198111062208b689b070c2c1de83550be93606210832098530f340818c289aff10e42784d7d890206726bdc0ab1a5d344e19c8d129af30d740464c219842184a6bbc36306f53466265837c99630ef46584b8d815234da301c04718ea34645c6456f85c614c414186030add079e1d5840e8377079c0dd4d7589ee08c26b9c5d50b6a01da5dfc5fb177d061e02b81869ae313cc1184d2189da08ba11cc2750a0e08e22b8c2f70af914a62c185290ae11a5669086948c8b147c2a8c5510c8a19e26a6c35f1a9935be13b8501047135b62ae84a09ad71aac0104d4984fa2ff268cc2f51a311ece0548d4882f305e40f8459787f602bc2b587b30afa0bbc17c87a0846b0bf42a58596831f00cc11a818f02bd35a60fd826903f935460878d509acf00ac6504d658ab613926b1c3c706c6104a604c3cd020e30226b0c181035208026afc16708ca057a6aec0a31a2d356e1cc81dd19b134c61ae8d3099b333640fd4d59815607240424d51806e35426abc1c9010d355605580809aa700dc0e78082897f0d3425f4d51839e021a631c36918c535366a6808e9a9f0d340104d4d8b7e19a42564d4b86be023a026c361009a0cd25c6c0471719352601880829a8f04146324d4583a212041a94d4384ce08ca641c54f08e22fd2639c21f05c217e2626c16d089f10742274c11858e15925ddc289033d0fae1ac83ea8f4713141bc47a1815e31323cfc1c7189511e623884790851074e0e980848ceb00c40e480828ccf) (ReplayFast.packedGroup 6 0x253c114822b069e353c65c8b8b004601f448b8c030a86151c2a489451b5624fa3d6c04d0f5702bc60647a1971636b2030c16d0bb50136261846109c21364128824f048a094c2328469098a15e402680611386268c4e487a9060e15844d282fd0a9223a43d088e68f53070c65c463385fa15244544061898611842328469098a01340c98441044a01841b083351a0218cc4cf89050052070c4d08471162226742a48c031b6e2472319c4c308c2119423484c5009a08940308361066a340401e824f09c215e40be824502ae070c18382e3929e252427084d90ac224fc17e8549118623a42c288e682af07741af8bc880c3130c230846508d21314026819304a2093c0f8825300aa08a4113822b1972055c0d1405f9262304c489404d849e09440f88245045208ac0cc804d00c2017c6a78dac809b09441228199009a30ec12784e10af205f40f88253044e08943da87a9138627244cc89ad084e1eb43d587b70f76231c13384ed0c660b8a3d4c7a9130a250c213893d111626324a1c9431116269a4c2c949111626ca3dac9a3130a267c4d084270f531ed43d484a70f7537ae49e8cb5128537a60198c8e8c4f107432a86270855379e17e81fc97532e441cc48998842296a44acd1d0b59154666383e50aa1222e022835903ba2f222b7c895111622642c2856e91cb07bc65c48c789c213641278245044e08941488549060e158447288c70526236a52fc54905fa221252dc037191d19fe4a185311279102e20582f9018e15ec26f83ae8cf70b9405c85f08c6719ec29045fd862a0c441fb839a8a831504619427184e214822e8c53d1751173e52f854714b5134605e83ff022e17442e786330bfa0e8426882848c5733645a6438d8cfe19e4328862b0856134c1c64cd999b229fc0d58a4a966f2cdc07b8a3c8c8f0d34251428585c20a1220dc6470835008636b8020897f0d1425f4de3853e364a0f0c1e10286353c0d14d938b162c7a68fcd1f16252dc65b88b6716352dc62a5854916e1347e07d8b20985f007c0d14be787ce0f943b348ad876e11a41be48ab963e151c61743378752181419b8be687d70ce41f5433782460cda046c06f172217d404683bb1a3d110e23183b882e70f1c0b944338902071c10d813f093e12842218433009614e461984e507aa0d42453c3cd1bc5149645388ab0b1222b219bc3370a49035606a8d929bcb0a6c6ba4de386260d841a8425584aa091c0cc4d0d814634326f0c36119e1377e2fd82e29b4f0f4c6d34d6d898a35b26bbc4c506f91e8e24087a299a30c44668842e9a7f36f407b8d3e82b305646b74cc586ce0dd2640c28d12651e862c387a086ab0c2c1aa467d839619f2342c35f0d0930060558d768a6300ec60042e385c614c2465c8cb190111562128454915f0d3c6624571915e15c44784ddd8b7616bc6b34ddb86c634e26ecc0ff1aa9375e1ff8b189a3b0c2c68e4dd5815e34da66ac47119aa32ca6e9c1c50f6512761a4849c8ac70a342b14dbf836e11c46df4dd18502086a6e7c38719d502461af80909a8f02a46a34cf381860e546794c4b8386312a6e6c02b00ed372e16282b30341327e64f816285ef12e417b857899b306a40d88b5a841308245924ca585e206825a5c2f503e11e862bf858511c5081e1038279193508260db81b1169504765928a550356291a04ec0d9015e01a41be820902e21e8423484c308c20edc1dc81f1009a0e0404e8c75023a0eba3d0c2eb05ea1e825e4ccd9011d017602e8bc91949345e0508d169b932e445d34dc7805a0c2403683c30bea16b46de41838b5a2e441cc81829b8b0b3c2b24dc3804a01ea6e0c23101fa17342f745db845e176c0c24b6596ca06b40d48b4e96cb2d940d98b4a9b7f151c6014095812e0bd404a45318a620a0a6dec0f700e935e607a81ad00f50db601f8d78809f013c1b640f187a6089c11580f083a704240e948c5820623124e0c1d703ba2702078c11b01e130662408dac83df08a411381ee938308a41138c19138136ee0d28d0e9b73072c687c229044e343a6dbc1c5197309441278229044e066c0d0848503e131de48881811331235601888d4980308a41128cb891ab08a4115831318ed232e0238c00820f041c462c3cd11f1230e11382251186232c46a82931189232e1138225052e0a9445c48c3844e089446188cb053a238a2adc55b149936a60dc8da89b3b00440784d658ad628f2285c50b09c933961a483a519c919362d1864d08550dc600883709907151c6ce45d78bae1242600c311006a3002640c03503191c4e384814d0e252f0e0178c82938727044e1825c85a32f0c1684c4f8aba313a069c0d302fa01a22abc5571ac92f1626d8bc482e70fac2d6860b02e50a3e6408ab8816b02d4077404b80960a3a1f5c36307d52f26137803f0d0e02340b58bc89b6b07042504db386c633c24b6c02d01f625b4671c54b185d2f2605c82e517912fae67183d517d536c62ae84a29b5f0894114815e86f30d8419a40a586ce029426583789b5b089c11481a29b5704341fb4da98a9233a26d3c11b17cd1e7e3cf84949b4b0d742fa4da38a8e33a26d0c5b71825367e00b801300c53676238848e8a4b03541db852500a1366e0598d1887d70f1c1f54c5d982631746524b8f823604041448c3683070d7c01f85ad0b622e442d4808d011e060c02d479f805a))) (q (q (ReplayFast.packedGroup 6 0x8cc0a688d6870314fc5e58b890af2121460b83d3003a116a16cc6ed10aa14fc5e58b89174a15e213fc27505820c1a09ec4f30556370206cc02b036601da058c2d902d609a42ec40a787720ed42918d08813b0e640ee835f1975018e0ae887680930364057809d0a3601a46cf837d171601341c0813b04fe0854058868f0092018c0538033098a04f21c0c0af01b201a445680c7015e0df406c806908d20ee41c08c4706ed1a3e3d4837d04ae04ec177868f0f560e0423483b88f570ebc62384128a37146c69047a9868e0dda3d3c4c919591e8601681948d1b2e4423885f5000e2e9a1e5c97d07960e442ab467f8902072c6b646738a361464198466d832a2e4c5d344f1887a13c219bc3c7066d09e613a827902c9191615b81a08c6718cc0e886468c6715542ac8c3288af0ef42a384568c53060401383dc8a6b14d460e45b985c21a3408b85d30c010cb61de832c8adf0e1c6c04531836232cc32d8663172216dc5d38001032914960d58b0289c706ac26cc1811ab5012e02584a0891314b4142445b86c60d4221bc39d06610e4e1c98c5e851712241458c4a879f0d8c1e78350866b131421b83350941116626281a5093d114e5d4860a82eb05d40f843e186ba07742b584ae87bb00fc69285b9174d0cfe0db8c12866b1554272432d80de3692171c0cd0b42331a129c27309ce1912060c2f5018108ae1e8840c845302ec06841c98a0209dc11e419b81720f820c2c4f7029a114c0c24161802203aa083c3390659026e238835f0c51023e4ae804d1959022e5c9836c80ab07c40d1404f870e1982026c4cb12ba01340d28d0f0116013c265804d034a023c0d581af1236261c65c804d034a0152047c08b009e132c02681a5132e24ac0d38b1b1972015604d80548117013c02681b1035236ec4cb404f809a0694687804d009e06c44b8404f809a06941148225009e11940b380371231013e04584cb009a06941148227044a057c0b08531004600dc210846308b6247c49588fb11ca32e40cd81a1125a013c0eb846f124624c41ab8339063a184420a8669091e31ac2bf858111d5022e02681a50066064c6d7404d8996013203fc673182501f61ee8d1c80bf105c3d8404d9aba013202ac109010901364ae8055009a094412784c309c6138422c845f08b613142bc805f129a253c4a4807d11fa07244a684710452089448b80251826300c2da85ad0a8e15242f28945127e041c49c807f127a19fc0b28309001e3644302894680ff06046b085830b1a227203ec8d51bd230ec48b893d1b2e37aa02fc04d0f56130c262845b08960134128824f03e2017c4888913121e07741af847100fa12ac045866511f6197452d8bb5120632d4484405f849e13842618579098a013412881f1048a08a4129822700be270c4e4807f125a32e40d1808f08de269417e82e2811f304c2da85e504a2093c0f88229044e32e40d181c308de31dc171822b03f501fe4e4824f098a094c1288245138613842bc845b08be089c52d8bb518ee26644d68427118e15bc43f405f807e07740ab807f03fa060402f40558f5a01342618055011e25344a788fd098a25242388335122e009403b8c030b6a150c2a38549082a251449f8491084211ac1d983f8866b23f40e4c949129e138426c824f048a32e46db81c9127a0c1c2b0893f0302297a047c24f09c2130c2bc87ad009a09440f884d9048a08a41298227011e077465c8c19034624444e189c908de08ac171892d1b6e0cd2047c7ad04a2093c26181f1011e244448984c5121e01f404588fb039f04246ac408b88e21ea4045408f80aa032c3d6804d04a2093c26181f1007e131403f81fd03f6060402f89c918ee0bf422089a5135a00a40e7892d182631742d68339172226d40478c6306ba26fa0e7c0ab1aa5017e1cc85bb0b7e16bc32e86691826017c4cd899712361a142c480ab0f4d017e02f84710d0a073c4988c4914b5073e2c18ce880bf271449582fd006e2c6c0e78dae80ab1eb412784e1098615e4026825103e213641228229044e089426280551972068c237805f03ba270448889c904560b8c496866d066b072463b83070ac226942a4888485c724440128c0300ee15242da89a50bca070c63b8200845707dc17e89a5039224b40128c030b06163c448405f844e08a4128824f098607c40d1846f19721314026805f1222244c487807d0392070c47d808b920600ac6018dcd0b6a179433481fd0b061a1203ec90f1226138426c824f048a241c18385610c65017e262824f09c2130c2bc807f03fa07ec17d818101160e642dd85af0cba01f44e2899b1966226402f408b83fa0bec12784e1098615e403e89c880ff00fc12784e10af2094412282530bc2177c32e8b910732022c04789c31392044c19f835d18da26fc6b189bc80ab131412784c304a207c4122894d1292253c47e847100aa0c1c11482271972068c0e482c7058a0d3c48b83f7004a300c2a3894480ab130c02a8361066a003c03f8251049e07c43d0407f89862534262894908e223f44a7824f09c215e40268227044a32e4115893d0302009c03f81c9122e300c2a1854705a604344a2407f844e08940ea893f00fe0bf440a422b991e070c23182e280fb149403e80570fb21f542c487d680fb21cc437858910e1015626184c5049e09440f8825300aa36b44a6894908e2) (ReplayFast.packedGroup 6 0x35c2068c0ed05de04d417d83f701a2346c2bc84d70a4e17f40c286eb0db61e040708be715d106161fd83f701da06140cd83e317ba1bcc35d86e504ca35c42f786490831066e37486c3027b038409e41858d721b3436886e104ca066c5e68d7081a30d1462a40cf89ee05342ed40bd825e045c16382b10522085c177827f046602f406788bf0e7a215c470821d04ca35c42f481850a7a14ec11f88a501a2237422d8cf6847f12e422d8d1a830b0bdc2bc88a509662374068c51105b1033e05e821705de045c16382b1052209fc067846308d20344120823f0172210c41c884f10a6015c0c240d188d2118c177824310ea1c8c45b88bb04de015c06885c30ca6056c2528d1b0af214f429d845a8487097c129824309ee13cc46d425384ca094c466425f84ca21fc129cbcf1ae9090e132816d00ae03442ed85c5029a17ac6b888da819f118c234845f1102233c45e885511be235c02b814d0172033a05ec233026a045c15887f3017a117c3f840bd822e0ac410b82ef026a08cc3f987ed04fe1f6c3e482c70fea1f9c14880bd07fe1fac1d88252817b045c158821705de04d413f87c904661fcc16387e70522097c1d880bd0485097e3f387f50fda1f6c129c7e904a611a43e6425389e6098c11885ef08c618b43f78319071d090e1d8846308d21fac3f787cd064e313431a83a28467085c1778135022e0b1c16282b1052209fc129857b05ee15e41fd84a50966090c3ed87bf0fea1f4c3f887ed04ce162c0b7829f0465090e14882730486208c16f8806848709cc12180b904bd090e1398243118222e4273858b07ca106c28f42d982de19ea14fc4cf198e335c2264253822e0ac410b82ef04fe094c13382730fb5097e325884284a7045c14882b1058a0b1c10b82ef04fe097c45c885104a61fb212fc29104be208c414858b198e19e42f58d7084bf149c119c2330fb61fd4276858b0aa108ce11988591182094e05c824389da2fa2119c58b07ca094a09ec0b90b71045e10b81170a7a14ec29984d7026604d46a4837306a217f41dc4117842e0bbc13f8b9b026604d40978381060e097c6a482fb0af60bdc2bc83fb186e12cc08b823305c6108424c8bd7187a04f414f88ef119220c443288f707ca090c27980e11b810a7e16c82e5053e0a7441342e5963e2c6c2a3858b16862174070882c85b320cc43388b505b22002121c29b053a20ca09ec88d10f2226c2868484822f085c177827f173604cc09a812f07020bdc2bc857b060e097c6a48117027a2f5c12188390f9a220c16f8874848714440b6824306de234445f87f3114a015c10e80b905ca32721b7c36f116e1f6c46080570172139c340852086df0b7c3f687bf06de1fd216fc0b9019b0e0c2d080cc8487210c42b880710b20aac325413d894a04f4121884310ae214c141c15b029a19542f58450848705b428884a50486236445f87f3114a056c10e80b905bd090e25282431176056c2748cca8487129410e824305050b7e17285f2850705b428884a50fde1f4c35f815b05ca12dc32c84070bf202f605e87ea848708740b68511070619dc329867b02b6228a09ec51110721f34441887510da13b410e816f0cf632a208bc21705de09fc5cd8133026a04bc1c082f70af212cc252857b07f60c1c12f8d490a2e15a402682fb05be04f41218499022e30cc25b81bb0ba1045e2bd838105ee15e424d8c3d094a0b7c2588c370346126424d816d094a0fec00f84b7080e1654141811684870bec10b856905de09fc6a48b9b026604d4183825f05ee15e42bd83fb025e0e0425984a505be090c09e4279887e09e21b7c58b05562c7a08bc1170fc1090e0b682e1094a30dc1b783fb05de0c1c12f8d4904fe145c0268c35180e309460f84070ba230442ca8283022e1f743ef87bd0fca038414f84d0822f0b8410f8511017217e412186590c6e174c226811709a603841d0882485070b8410f85110bc202e42fc82430b3a196434185d30bfe113408b84cf01c20a0c14e838310691786170821f0a22178405e85f90486167432c85d30bfe113408b84cf01c20a0c14e87c68bc31fe43fd87c10a122f743fb459582da14440ad865918e602e405e87dd02b6194c33b86550bd6053427b822f05360e0c3e2413d8b2a328409e459590261f2c43d85e110d504f60d2850d163e2c0c10085e30d1e188c40e888f0b2a03841f2813c8d1f121440b87cf10e217860b78bb28a1b0a6c14e881f17ae2062242c1a5163e2c0c2c582010bc2197424a8b1b0936126444b42df85be200c41e868f106d0b7e242850d0dda2104431880f05be2f5c14d88690f5a35c2376c4ed0dda202442d883f05362f5c16f885f04621eb65df85e88ddb1a3c4058bd71022348c6c9468f8536192e27685d997a20e0a286c84b108a211c4028bd71bc62132242c15b0caa194c2f58677090a1304425448589ee0534117829b0706203a171c579096615ec61b83fb05ee08cc1718865107621244068861029a192a171c2e3103621e43e888931bca02e45e742e385c6121447a87fd11620b64417448585c2087c24288b310621ffc0b5829b01c2379405c8983173912160a684850c961f0a242c50d05c2087c05c864b104205ac669838285c7228446488270fc60b660b58bb284670b6445e87f111ba220446980b909da0b8c066858b0b8a237c2f5853317ae)) (q (ReplayFast.packedGroup 6 0x64204bcb210a8e2c9202ac34506ee02ac04b805504fa084c04c804f003a0b141a582b101de0b1c1fb811d0622097c2ce411d86960b1416383f7003a0ac407783110411025e1a6801f0b42130402a851508d2025c00f827d069a326c0ce4097810601341a583170622005400c801d060a047437b870f0d3e04cc09781350d9e03ac35e806700ae27444f780f70796283a02ac4c1009a015404180970b2a0c14090811d86220d3400f8015023a312c1578d5e82430c04041804f062e0c4418a801d0e2e1c4436785850b161c6c38c851719ea155c143825e812f015404184c1009e0c440908097041a0bac1038c9b04ea19d408e87170e22161420384b90e35048602a834d003e168409044078b0a162c38d8bbd0e31048602a80830982013c1888015080e04841038c9b016e09d425c8c31023a1c5c38d85850e21048602a834d1b0d020e00a808280ab130400a82130b86101c02a85650986357405b812104f302ac60a4121869a007c00a81d503460ba415e8279060d01562e184c30426101c027834d003e00642bd82ef033615e468d853f024201522e1c34b003a0b1415882c701de013c1a58311002a0b641fb825f0dc21b7c2c586da8413097c34c411d841204722dcc213069a007c2d0c20d033916761a586dd0db61b8405e85810dc5097e12f8a30856b0ad40d04595869a007c6e5457b8af616543c2857f0f0116562c2858b0f3915ee3cc879b0b021df22b3c2af034104f637586db0e7204f4362455d85c6013a041c0870266020a25ac50507350a8618b8313096a0a820a4c7130292052c39545519936068a1c0c75f08c60e02154c2a90ec514f6286851f8f3a16243c0450d8b1e160c3c244e98f2a139e2c7877a89a71064268c7990b221e02267c0150032171a260c34519e112f62c4870319f21c1a25bcbc1034112c63aa85850e91126e193874689331e6c2c18798890b1e4c2c8877a85f30be45de445b8ea6114e3a8858b0e9110fe15a841b858e068220cc58d0b1e1df204cc34d003e326c20c8306812f00641a28097025e026220cc2e90345101e1248bb687ff145c2998c3287472e6c09982d487432d945308a55034e291a1c7c46702bd0e063a187610b1a1d8a1b9c7970f2616143bd436f86960ecc1f942e58f2a1e4c2c6874e85c71dec3ca858b0f250b7e39485890e650b6e3cb85830f290aa602b86ca85330afc0d042958c8a057a0f6c1ed0e89094e129870d05321c92129c29505261c22121c2430e160aa439f424385320a7438c4081802a020c162808080f300546ab404f868a0ddc03c804f00920c4c05180b301562c4412182db04a60d94544425393ba29f419c804114560e640ee85bd04a616a42b342438092013c03c80a301660d94588834506ea1314016831305be0b8c02083390eae1d6412185a70c2e016c06583b5073a34cc4b48ade85c72b4c5bf8b81036201dc5c9839885bf00b450d89ed144628940d881dd1931090e016834b0b5e36640ca8d0307c62e0a027c2e30092013c12182db070e0d1418983651aba0ddc0558a7d13ba2a24515833908a60c6a16dc02914010b660848d548487013c188834514e601ee0558376809f0e1c02782e5163e01ec17180490622284c1898b6f05b206b46e185ad17220b7a03dc2e5163e0b640248313005a366c588824305b601ec50d85ad172235744f6836501ca289216cc0f305b10b96171834b021a0fdc172855d00920c5c18a831312fe155c4db8915138e0ce469342e5862e0c4418a89af1362155a16fc3651aba2de40728aca809f013c03cc3111651013e039838700920d2c00c8345003a0c4c02780f3140201e45bd83390cce182c5c88b37168e03ac6868113199a2b5a03cc0f301ee2bc41c3834b00320d1400e831301d634340898b2f153e0ce46668bf90ccd013e03c83870092013c08082e5143e0b7c50142e585c60b6e18986611a060ce41b285ad1aba2e045d48ad2809f00b403c838700920d14189804f1aba0ddc1ba80b3009a340c58885b105ca183c0d881a9063e108416d833919e22dfa16dc915144618cc5034079963e0b6c6ae807885b70e1c18880f316522c7c02482db14010b7e024831314360d146ae837513da130c67883591b8e28942388a2285b700b41a283130cc20ce41b28b7b170233c40ef8b7e80f30b6416d82d905220d341a58311003e0d1400e83131622090c16f80790b5a2e441728acb16de33345cb80e50226075c5bc81a301d6130c25e42e586260b9456989ed06721b5a172c313165e01e42d68b91068a039436b833906ea130c51242df85b202bc34c42db81661a6216cc34b0622007418980f501f60b6454f8af101d6044c16d8b7316f601141ac82df05c7366c58842df805a06b463e807685b700741a580f515e203bc47c83f70a720fd4282898118650b661a28c44853f0a240e58d0a84e7040408d8c3684bf2fb45904253945629f44ee8bf1098d090e58f81ad1621078e0f18bb5070e108431f83ee800306c40ab81dd00022eba120c53318c1063e09f81c3031d08fe05c82db0be108ce13284f305562fa210ec3271429066e17780bd0a7a130c2bc418581c20f946e040fd8b9a03f208bc2730981034607085b8817b130c05e4061829a015c03040bd85de15e429d8d1b042e09fc08b829105620b1416380bd025e034422d40ed84ca) (ReplayFast.packedGroup 6 0x83c242422f8b221e4a107c06302ba013c0ea84c319f20d3400f8bbd05e6068a0eac1d50f0a161c3be41d58b2216243cd415d80c6130402781d502ba0814120820908d21bfc2c4870684131304102824100c6013c103c7970b121dea102c51502520c5c18a83450aae01341ba415d83aa13ec066812902ba108403184c1009e0c440f484e113121584167814883d313ec28a831706220c542ab8c33048214e416f814d169e0a4c39c85890e8107560ae81d50e6208c416041d582ba018c027858f03aa0a8439441d580c6013c2c7877b00c6013c2c784690dfd057603181290982013c0ae8317062203246ca818b8eee16443c440c9862e0c5428a82090eee16243c380c90f190576031804f02ba1e2c2c7877682bb04a4260834b062e0c440c5844880c704a4260834b062e0c44031815d0892140c0c5c50907e50576031812907b2033402a84c1009e0c5c18a874b040e01340ae875307e21d243a284f503161bec23084690e9a1d442c287550a2e33e42ab871d03d205bc39283830cee0e34329814f17de1c34252820f177a2f8c0ea8b8d04a9062e02a874b02ba1d4c2608311040e2c9402680630252033418b831503160b3c11785570292262a0c5c055019a04a40ae875307e21d1427a874900c60f640f48725029a08140c58750840b0c44031805502ba1d4c066874903d21c940a68b4f040e13041a6801f09f6158429c873504a6068c1028c5303a907a602a84c1009e141c6b785610ea214cc2c2875482bb0154027845300aa13041888207164a013c2a48063019a057423486fa82bb05741888b4f1ade0534392415d86222c9421f8af680c7081c066806302ba0a4402a874b09820c44592822f0e4a13dc0f484070ea108be16682c90ea61234386415d80aa013c0ae8753045e114a0f4c74b028e007c00a872502ca120c23085ed0e9a19440f4422f82ba081c03181290696007c00a83f309fe3244234816482bb018c09483d9019a01541f887490e8a05743a7418b871a0e0a0aec0550e9613d40a384c1009e05743a885850eaa0e3429983830ac2141c392415d803e0054234814b9b0a0592031c0550982013c031814b0a0615843a485330eaa16143a784630ea1052e02a874f00aa1d4c027846308a5018e0a380cd00aa0a4403182cf059205743a987250df613cc131822f0bd619e4103840704e21d42031c0cd00aa0d340a5806302bf0adc62540638ea6013c1a6801f002a057c233875105ca15fc3aa82eb00c5052e1a682bf189504a60668129069a01540a5818b0ea5052e188804f0982106414c8b7100aa1264104874b09a21bec0a6814b08551346234874e89330154229804e887f12340a6842b8e1a0b243924419809e01542298311009e13045b88207080f007c00a846308d2327a103c0550e9d058e164864482530334188804f0982058c5b881290592101c0e18206880f10640274207809e163c103877a85332d642a38b54852b0c441898b6d0a8e2daa103c4c10412013c2c78311164a151c5aa84690eee1ca40a686fe8253130414a8299040e11a410487150f0e12340944207898208240278311164a151c5aa8407040e12340a48700880f0c445aa84c104121bdc0e48148852b0c4402784c116e20d3400f8015052a0c4402784c116e20d3400f80150532119c32281668533013c2c6854300aa0d3400f82e5080e12620b1c34d02c603340c5c4c10aca0b3c00f829882c7058c0c54407833a0bae1a6801f05ee14fc0d0418b89a2013a0b1c0cd0316058c0cb82eb059235ba175c19704621cc426082090f160b0638282a1829a0a8215ac4ff07350a861888af684130c5c1888208832f083400f8015032e08c40b24197859236120b1c18b003e00540cb820d02c608c62348794841b118c3ca4197819a130418b8311040e065c104c4fd0891081e1a6801f0c8a35ba0cbc18b0f161c641a6801f0e6213dc0cb814f0bda19443ca819d05421e440f4c41d0855062e06684c1069a007c2b284fb0abe14e416781a082530c4459240cd819a1b4409486df1b0a1454112850118660a2c0e440cd82521b7c06680550daa1304188831504c2062c370856509f60a441cd855f19fa1b6429c86e309f208c43698ddf0bd1062e06684c1009e0c4404b417b8a8e2c82094c0550daa04a402740cd80aa1b5402780cd0dbe04a62c886da819b015436a80810982013c18b83150a2a1b6c2c486dd0dc603260268557048102061a583f680ab081c094834b068a0324040841300aa0c443bd86ef0f2e100459140c980aa081c0988129009e0b8c5f086ef0d8e1e4c39680b904ce0332040c34500aa081c09480810982013c1a583110482032468d8795081e2dc41d883f2819302046a481f3011e1304120827d05de081c09981310252013c1a5831101920ec41f98b710d69032628b834b003e00641a2801d081e03240f4825d031605ea103c34b040e0204260856507ea14142b0853900aa0c445f086dd0e5a1cec14d8b12840f020402a804f05c6361418886dd0f2a1cb41558b12830b0d2c27f85fc81030154040818502661ac20c2c34d003e0ad4041834b003a081c075812f0d61020614880550696007416082c505620b1c39686dd01de1cec3ca84f3040e020409781350dde1b1c3bd82650309081e36e834b06220fdc12f4121869a007c21f411d803e)))) (q (q (q (ReplayFast.packedGroup 6 0x33e02780cf0b1601e43a4804f019e162c1a5801f002a006400e814b01e615ec1718d6b05de066c09781350e221bac07586c5055a04b439c821f0a5a0b84244813d0bfe0fec6968d1b19ee12e43bc816f0e41052e00f80150032007436d81331ad504b60b58b8881db0ba413a82af060d033e0338079069a007c3a8879b05de03b413a80cf04fe159c18340cf80f2033c3a840ed80f21d4407680cf819e1572076c72f00f21d4407682ab02f503b6397814b025a03b4364417b8dbe04cc359412d809e0b8c3be80790ea2019c3cd82ef0696007413d812d02620c1c37880eb0dbe0fdc1f2816b17b61cf20b5c34d003e05aa0a5c04f00f21d44033879b05c60bbc1a6801f0bd217ec0a586c904f604b409883070de21b7c244873d02d714fc158815f85ee06720a5c0670f360c4c0a580b901761bc42058770829701e43a8872f0d6604cc11986de80cf013c2b480670af5033e10b86b2819b0d341a5825905d21502033c04f00ce1e542c0877a80cf118c066878b0ad201541a5801500320d14189876306321dac22f846907660ec43c087910e0a019c1548773081a0ff41938a16819b118c02785810eee013c2c085690a1e0d2c00a8019068a0c4c06687590ece0ecc1d886c508d21dbc206845f0dfe019c05d877900ae09bc193816d189a242c50b86590ada17e2066c04f0b02015418c875881930c643a14079809e0bec03c8569019902c623187630ed60c643c54079809e01e4269409797821cfa03cc079041a013c27480790f3a117c3c8878b00aa0c5c18a84690e0a1d8c18c876b09fe2f0439f816d0a220b5c10f83b30d9609ac02b83b10ee602ec5e38228810313fc0644079809e0c5c189858f0102025c05886db0a7a13a425d82f708c61de426b853f0eee11a439c86ff052e09a40b6875900f20ecc3628057019e1ca4064c2770476101c11e40b1812e032405841298eca1e3418c876c8193013c2c783130a7a13a4390840b0ede11a402784e90dfe09a40b581f708be118c3bc87770eb201e419383b3089e1b1432c85dd030d02c604b804f0b1e13a439086eb08d21bfc0fb804f09d214f418b831508be1de43ac851100f20ecc27f86c5178202e402b8739043e02c2040c081012f134c027408181e60614027858f0eb2013c2c7807980aa013c274876708c6018e18c877680ab013c18884c100c603cc03c80c901022c9402a817b0f39015602780c9012e0c4403180f3010204a402a85830e620a8c58982d30512062a04bc06301e6032404080550982013c18880970ea5033629e8196819304a403c80cd0a2a018c07980550982013c1a6834b003e005427d815f07ea052c1d983b1040a30cc29c815908d2118c0b281a303aa03240f484bc83ab1d5439a87250d821d1c14d84cc82b3081c3a7414b82be04a403c80cd0a2a018c02a804f062e0c4418a87490e52081c151804d02b104a6260834d003e07540a5820902521592104c1d5019a089428a8317062a155c6c241d580f2013c0ea850d009e01e428f81d580f2015402781978eaa1d4c2c0874880f3033403180f300aa1304027834b062e0c4418a801d0626065c03c875303aa14045e080ef0e6a1d241fb83e5052a2d143a780e108be1b9c3a1874d0816126a0eac055032e01e43a980cd00c603cc260804f062e0c4418a808116e20b4c5e084ff0e8a0f9c5904197819a0c4427d896507fd01e603c806301e602042608311164a018c1538311032e2d9a03cc06301e601e400e805506221cc41518b1305a62f2c1438c3d031501e6066806301e60d2c18b8311062a00742808bc101de0fdc12f80cd00c603cc03c8c271add01e603180f300f105760ea8c58819b015402780cd08b6013c26980cd809e03340ae82250a0e0ffc0ea82250a0e0ffc02a84b1009d072628b8533009a30ca0aec05509820574392826709da07242b282910bb10726027805500c608140e484b0840b0c444b241c98a66145c079834b186614141fa415d809e0c5c18883150b220574282839b03aa1dec28b8533009a2f920aec15d02bd065e03180f3069600740c580ef050e2f2a0afc4c10aca018c0798311002a057c260856500c603cc1a5801d0c5d062e18880f3002a057e6ab825e82bb018c079834b07e905662ab8b128297141c29c82b90ac10336027806300aa03343a8412985960682066c0f306960c440ea877d0a2e14cc117804d186614141fa876907c62c82031c04f069a0c5c00f8315019a04a4031814b09a60fc40ea851702ba1df4117804d19f2155c0ac415d809e0334094806302ba052c26981d50a66145c1f8814707b20c5c18a826d0b221dec3b3804d09d6155c5eb818b071a14820accce118b5052e0ae801f002a057c0ac819708c6052a0cbc15f00c6130402781970482081a0cbc15902ba051c0318129019a0154027801f002a07240b18165032e11741b7878f0e5a1b1c381838102da098415284f300ae176a0e4c15f1b0905660af8063009e0d3418b801f062a11a410482db0392056428084b68393013c2348063041205740e480cc82bf0574066840700c6013c066820502ba057c0e4c16309ce065a0b1c01f002a0e3c0b3415f819a05741a6815e82bb05740e4815d00c60334260804f02c6083c2838bd903a9058e1a6801f02c5083e02784d300c50576031804f02ba134c0ae8063009e) (ReplayFast.packedGroup 6 0x1444289832881a3152c3d8407180e2336a00ac0150a69030600a80c0819300544b740bd802a308a058c0151979027600a8baa813300541a8407d980601f42d6400b80160d042eb8152812f06bc2a781e28107068417a817480f3120402540679b421902031ca670ce1018611082230b35015e08a835d01ee329a02ac4710139013e135823f0cdd008621083ef070e0c8200fc01506c60d446208c0f115d0076144810101d2068a00cc1b50a49005602a801500f2015c00a801d0f3204b400a801909fe09f428a80630696013410b8c3300ce07dc29f80bd0266072416a401d8a3a026200cc019002a00842ae401980320054031834d003e020c02b876b00c60d2c18b8315003a3524099812f07f21e0437080eb0de60f8c574852301c2025a010c01500ae02c404c401980ce005604c8063069a0c5c00f83150a2a032400a827d025a013410b80190aae154200cc015019213041a6801f1822068200ac345002a00841ba4015809e056402780150a2a0c5c18a804d08c6155c0a5806100310056260804f01a20904064806302b211a42318d850156007c00a834d18860682068c3451a71032611385390a2a13ec619406180c207b42c4812881330324027837301a203240338503092e119404c804f0996057409a80ed049a096418382c7024104d62b28c1102430b0c33a411783ba03f60168c9881a3018c057834506ea03440648063003e0054027806702ba085c0768519049a096412d846b060e066416382c302cd03b6064804f02ba019c03180ed026a0eda068c0d101920c4418a84b500cd03b6027837300c60d2c18b8315068a0c4c02682170aae04bc20983af0496095c18340d1803203240948121009e161403040c9825a145c031804d01920bbc10b8135009e015c08b81650d961e640a6873104ea03b40f083070e7e149c097813305221e0437986e10172038414280d10c02105c07e414d80c601340b2819b069a007c0a6853f02bd053611680630336015c38c824307462f5438241178192015c03181350336053438c86cb0f321e2c08b86790bd60724398814f08a10726031819b042e0d3400f80ed0341053603180c903360d3400f8cf903390336667865f14a5032602680c902ca01e2064c0c9003201343a58319019a1d12064c04d003203240a6804f09a6059628183fe829b01343bb83190ece03360f480788193013402784d30b220ffc28285030241008602680cc80331d7c026801900420324066c20500f1032600c87430eb203343b040218e861d643b28589009d006603181c9003204d43af804d07fe141427d83b8803303240e48759062e0c543b2875f009a013c2c287610a2a11a413e846309f6117c272853917c21cdc3ad86fd069a007c00a872702ca053420d875d0eca018c00f8015003200740998c9b00421c7c25f829b094e2d4a064c0c900c5020e10580828193082c06480628393015c3b141218ed21d8418c8788819b1644027406380c6013a04cc3170622125c224406380c6033435180990d55033606684fb0d56018c35180cd0b121ac40e486b6813316443594081898a1592031c1210102005400f8019003a35ac03182470131018e09080cd00c61a9c2828081009e0c1c122827d07fe1acc2c286b682430484066408183e6033404782030a0a0ffc35b86ab068a1ac410a821303e6023c06682030a0a0ffc0278015062e007c18a85850d66145423183b10a6e139411582390102075457d420589f60ffa101c0630d4d07a628283fe80c7080c066806302d61ac425280cd0a66145c18b8315009a12cc27286af0a0613ec28386ad0d660a0c35040638d6e0e1c3558055009e161435986b108c6018a0eac1d503d1080e1c3869d0d621194031805483ab0fec1fe81d50d5107de5fe806683d3100434d41e1862e0c54112850a83ab0c5418980c7075d065e178821a82e305c45a5419182e209540f8407980f2015c3a9406780ae019c3ce411d879204720c5c34f19cd061e240829e830b00a469e4183862a0f3a0bdc02d063905be0558d3682d70bbc5de40578a86015a0b1c013190905260128182827b11c422a411d89be3392081c30b0c61033e0d58c68819b015c35a40c9869a007c041c211033902060a487010df2053c37b40638d5a1a9418c86a680c3018c3b3405780ce01e41a58313019e020c3aa87490e9e117c3a681030d82018436a813707ee0f94205874708d2133c37d874300ae0872030c0790106033c3a784630e96015403080810191018603c80cf01061c9403080cc8207118c3a5805507660322066c74f08c61d2c02a814b019303243a2406180f2020c067874f08c61d2c27780670eaa117c3a6834b07e6043408183b317121b0423487430e6a099437d829d00c1020e067806706960c541a283130106095c12782ef05da0ba406683010f0a1d0437a84130a020ebc3998775053a375a041c11d019e09f4183812d01060b14067818508c6019c02a83450252066c1bb4083819e0474041813c82970c4418a82b4827b118c3238067069a0d2c00f81a101da0acc0b5816307ee1b8c3c2871b0e661e341f2814f0c5504b61a28374823b04b403385b90f2e0c0c067827d002a006400e811d0af215f409e81e1178904f61a58345023f047c0f3411d869a04741018c2f025b019c2dc8797003e330c0c8821106f5)) (q (ReplayFast.packedGroup 6 0x27d44fb836106ee02cc4f981d30a62008c63c4043800227f46f089f68003010c4fe801d08e2015c022830b06be01bc47f890113f627d404589f9077a360c30f85df0b7619940008232811730a429489ee80af00b40218045003a366c4f9866d13f9010e021801d13ea08cc08b81a9045227c2021c01d088a27c43d3821f13e50076021820706ca007459d8b35164e015c6cd8b0e80af25ec4bb80dd00ae06c40d481ad167a2bfc58e8c4f0902052c5778c8b022a03cc34a405792f625dc0128c13011616c408a860f15de038c6708505070e0e4418d8c3f0672229c596401d8086081c1b2802501ba2cec5938d3f06122bbc0af8b3d1b362c3c0ca81b10b5a022c03f832d0226075c237801d00ae2c720afc0251a7e2bbc04487a7161e02dc58e81ad00af25b45a04043840e0d94012803f0086057c02b8b3a82bf081c1b2804316762cd46988323072a16ec57f85af19de32bc59e404395de010c6148b348087009459d804306ee02cc587815f0b7616bc6b3819515fe111459e415f92f625dc1b68c950226075c0af824300762c741238afe80872cec02185bb06da3254124844115fd09260eb81131676090c58e824781b22d02021c0250b5e304c03a80fb163a010c57f81b71ace2cf43d38b0e840f0d944ff41c7877e0f0426a41a3816e2c0a0a1c363078e303c0a1412f8a2204ba0cec47308ea33b20afc4d709ba0a340af413791562c6206ac3630162330406a41119b1201340288d37027a0d8c68883d3040e0e941d587ab0a7610bc6618d9c814f330c0d1403b80760e4c0e3405980b20bec065813706c602c421780a7002631042438c3507a6067415d81108287362402683630285091602681a082e70ce40b9420d86c60f1c301820d0131090e1448d8d0039090614581c6847f0d94510417596d200ec145843501ae317a010c021092904f628d812b1ae503f60658174809f0164027820081c301141ac802d061201bc0d8819517e6167c07e85ad09ea108c0ec861500c20384699847b06fe2fbc09e8655180617d4295864e83cf151c6378c7a82ab0c24348414d874a05540b4814d09c9049609281e6847b06bc6f3423b8216309a11cc1cf163508ce6cd89f2846302ac5d1422f81560cf2057c0ab015e276a116c3090a51020e24081cb051204d4041867c845736a4588420786c6081a0e3c44716d102c61b180b082db01cc04484a51a3e02dc12f404b81561314025413f8902071c10d887d027e328c178816c83fb07742388685092635a40fe82ff0c0e0b72114c4c5037310ec2408c86825b13141b18481038e343c2198183037100561b18014817336e4096404f8172013a015c02b1b7d07b646281ec8393071c3d140b587aa02d20dcc1b9174106d61af81b482d70c2c0e483bb02d5089e0a78c12844b011401f89f6801700ac27182248007000c00542259b7e2c42111cc1313e108866ee8398843f3774072420394122864486890b03a5055e6cc8616812306542da85ad0cd22e441af868502ae02442b4820313f508765798afd12ae254c0e94019834a344c00c42038226358a00acc57002a30f2056c0ad1a3105ae23881dd008a03946a685bd0ad2186469a840c82730fdc17c816b027102761e383630139063e27a8202818300cc09f81eb031e030210bc3c7181e0f2a10ac1ab035e2d4a109c48f1a860c7a108ca41171e29da107ca9b03ba2c320abcb9102ad08362a18c8c84170f0c34b41438162050a104c627089d081e1e9809882db05b464b420594ca069c5254105820a0f340b08cc8816f351405b4203840611dc30f84ad095614bc20e84288407143c28884ae811b18141d4808c83430f1c1b48c0f066d05160868c5682870e54217837109e101ae6c8865a8037006c03540d5887a0c82046c03d0119014e2408db480a30da430283a90ce6014c0a1812301aa01420a1c3690c0a0ea40078bff19a102de6dc81cb090204d414481a10036050c0a281f1016e096412382f50b2e156416884a283ef06b40d88b1a83a706c403b85b503a616b20f6c10d079a0a2405a8353090e22ba0f4c19702f107862b48d4c83ab0c2c0e441d38bca19a45c88000819b11c406641bb884206ea0ccc30903320e620e8c30b181107260cc80e482af07240da40ed807e0604076815683931a14201809082db09240f8404386920d4a000c1b108e207741af853100022e9c34280e5012235a4255816d189a010c17385f28333170404d412988fa11fc0944187839228ea0afc59700360662031c3bd00c504b60e5815e8117022c60940d981b22eb4096415f8202057c0c340b5820202d20e6c3a70661072659a80f715dd059e0b1816680f3071c03c401f878e007a0ccc4df0331012e0e9804a837310b419a41b580de1a320cdc5130715066626d8c80827b144409e409b80de026a028c051075a0972008c01118fd001607c800482eb05f402c416795e606b457a416582c62acc0d68ab082c706cc0d48b0282bf0f5c5f5404b839a012c07f808482bb048c2ba4159882e2c420a9c3390052308418e414f837206c4581414d8a4611b20a5c1d11b6104d624081cb177504ce08683ca825f144c197412d81f6338a094c0d7195d029e06b80a6818b153c0624079827e01e2025c1cd0902058c025412181fe30e2076c1ab034e2c6a075c3bd020503a66288ac481c3) (ReplayFast.packedGroup 6 0x34dc09e8363025600741da83b700460d3c1e880d708c6117c5cc841e803b34dc0958d89009a04f41b18409198200f200bc00b02de362402680511a6e02cc09e8363003a005c095802b007b110c190402b809a3302011c04d19820ed200bc363081e0e9400b401d9b1201341b2800107760f4401d8a511492291418583990b8236cc04d8a4e802f36240268d37027a0352008c11b0221003e01f81dd1a99002e000836502de29c46d98a6f08e201244e8803f06c60ddc0598a5503ba002c6a683bb078615a4209811b147d003607f8d150241002e000805503aa112c6318a688003002c0248db30001002e005804900020d8c00783c7001a12940a18011002e2c140b980b1160e02641d4818a802301240008363001e34e44f9400f801600341af80490002077400881b100fe050c0078090802301244fe800b009200044b88143164a05cc0d08b2a8017005c024801113e60044005802d0046005c0068049000206c43368117007a18141014011801600b40118017001a00fc3368b09001a008c238800b06be371c016803f0cda005c024800115c6369c00b800d001600b4011803f0cda012400084a506c60074579895b12be25844ae8089160e004419c8149044d0076006802d007e19b4184847119de18242d68339003a2c1a005c023002e0034024800100863624220804d00a2089401580250cda08740058b08805727e4500802b13e1010e02489f5001a008c00b803f004a19b458240238046005c0068049164a11044fe8b0d04422bf2011cb33002e00341af8049000202244fe820f161a1a1c03f85bb03ee16bc6828b8f15d90076006835f0092023400040178092376c000400f805a27d2006c365009227fc0068025007e25d402480011b3636cc5878b2701ba25e459e8689036211042da85ad0b622bfc03f85e5172216a40c081d9009e1a2a006c00d009200046d3800f07b2181400b83a9004a01cc06e8aef030e371c34a8dbd08de044c2d6841117221a1c0eb80a6801f2cd44bb81a0801b366c0248001161e25ec5968c89001a2bfc0968b3c801b0ce40704001801a003c000801b9b362c32000cd9b00020074007808f0036008c252808915c6258457980431612014c008c1011b1e062414481c306a605c405a834f187e03bc11b801080a700940ef8b02808725840478c2919c207b45828387072e0e440a78bf3187e0ce44538b068037366c00e8001001a003c011835f15c62c3419f81b70b6a16b403f84151722075c3458113048608ac581400d801e008c00e84a501120034222801b15c62c2c5798c29161202dc58180d91621006e3d2800d80361e9c021800f0002007400683391bc22c1a006c95f001a00941af84a50112014c2d7860d00ea199c1c38ce1161203ec0d14053804a00fc2d385bb00b9010e00780230f4e2b8a00dc02315ca003c0008025003a0d7c021807700fe16b40eb8b910d1604d40898b05038235f400d805280870004012801d06be010c03a85ad17221a1c0eb8135162606cc43e8af680a713242408cab033e014c28185628087010c0078b0512ce132405c404380862c4c0d98af68087003c04780f3160a259c68f84c9191625aa007c01d0002008c007804300ae0e642dd85af03e6009403c8083189e2c4c0d68076810705b403a4079803a00040078043073216ec2d78221088a25644aa8129044610e422c405795ca11141108ae080870e642dd85af007e009433681f3164a25cc4b88c131ace07dc0ba821c801f010c000801d00460e642dd85af1ace0c242de86190b7e19a4306803f004a19b40ee81f306be12940378089001e015c5708aed12a221f40f4819703e205dc1bc807915cd003e1cc85bb0b5e304c0d68d67061216f430c85bf0cd2183401f80250cda07740f9835f094a01bc044816703ee258c43e813f03d2003c1bc8b1500f30ce4263839f02f6063c3334057873216ec2d78d0301e6359c2df8669007e009433681dd03e612940448057043a0d4c2378671167d015e0f9808280870004011801d073216ec2d78043163200fc012866d03e612940448aeb016e2ce2021c1ad1b86172407d8aeb166230a459140238002009400e804300462c6402b8399172635e202bc0231b362c2a011cd9b008600040128d310b7616bc1138023163635e45864023800234c42dd85af004a010c6cd8115078a172c02b8d3f00f2008c6bc8d7f1625008e58180f50046039c140821b15e501e60128b1701ea35e401180e71ba22d3202bcd310b7616bc113860d004a34fc06f803f0612304c681852902c603cc07a846f1636015c5a884c500f1015e0b181a500ae022c251855303922bd2045c421092e34a418f4057893e108418f838718e20dd2022c34906e9010e0008025007e00741af80430b5a16c45c885a90d0e1a2c0eb8113008a06f40598305043203f409d40458002007402185ad172234c41cc8b0a8087366c00080251b7a00fc00e8043161219b45998d6704522be2021c04306460114021810d000200fc00e84a5011219fc1078b3f12e62ce44b8856b18260f2c6a681a5028210c42378877194a05e468340458002009401f801d08e219b4585822d1609010e000801d004a010c33f8d670439010e579833f0cfe2c32011c1b301ea370a000c043000200b400e88ff1202074c11940018086000400e88ff1202))) (q (q (ReplayFast.packedGroup 6 0x8a451c402380460004516402380962bf200dc3651675002e0c5840d07a214ec04c40058016012400289fb0046012c01d8291003608cc01180ab00160d941ec823f06fa0204511856b082e0bf42a588f31a36238a01dc01b004602ac6bb8238803708cc1ae8023045e02ac005836500de1ea400d803b039e283201dc3bd06ba01bc0ee84710076286c2a3856b082e19c402d8a6680770ef4011806f020616ec3328093007a044c08a8b1f14060b64084816080370ef44ff81d113ed0016002804f0036008c055800b07b2366c1be8b110a8e073c040805f16150016002804f00760e642df8625004602ac0058057163630b40768b5d16c615ac20b823480af073c011403b804602ac0058365009e00ec11c404f8096008a01dc29107b22e141be8081170e105c0684005804602ac1b283d9091600ec0028bb9010a042410a80c5163900160118365000a073c58e4005809e008c117800b06ca015c1b28b3b000a2bba02bcdd90072014e5968b9f164d00161b280f9000a18e46718b40809f008c0e2836515fd00ee011800b00de0d7c02a839908e2138c2dd85bf0b8218ec32e85e50cd233ec01d81a51ab6015c24981fd02fe15341de815503aa082201dc0ab010a03cc0848136804701246cd804f0002008c4e78083000200ec4e8830900b20d944ed847106be01bc1de83430bee190c334805d13b9008e027805900760d94000802314e2295423880550896318c0298a6c80470164030802300aa00aa030c04f00b20d940008a3b08960d84198839d18c60c2401f800100de0d7c238806114b20ef40aa83430b82190c6a584a702b21012030c44b18c600040cc83bd146d013e02c836500020184027844b00c6276c4e989cf06be11c40ee84ab0cd61704072406380c2013c225805906ca018c0008a7b00aa295a031c061009e112c1ac81070c2e186c2e0807100c62e5a038c05906ca00040378a5d001603ac52c406383ba008a030c00100b200ec1b28a7114aa29a40ea83bd001629b2027c309000234ac02c8365009e1084030807100c618443058415172201fc0448a5d151231ec0fa8b9680c700a4000807280c301641b2800100c5013e0008d2b00b20d94027817d00c201c4031c07500c6196a038c059000200a4038860b00e7005c0398a5680e3000469583651722054c03f406182fa0c240008d2b00b20d940378425084601e4014807117221854030807f06b20ce40978107011229746928b970b4e0764306844d0636195c1c481c7033a17d2044cb9100b200040378471073232c40058a5880ff000453d839914ad01c61b2800100fe0ce453d8a5700e229f203fc5a500523492038c4710c16177c0ee8071001e161c0ff40798002272a031c00106ca276c6e489ce809f0c240008d2b00b20d94037846b0a3a013c03186110c16184c20a8b910b5601e403f89db08e232c4041c00b13ad01fe30a8b91061200040378029073201844978a7b06b20ce42638107030a2e5c69280bb02b609bc0ed81d90be501e602c8365000201d41cc8a7b15120ce45cb8c7b03ea221a03ac9db19062772031c04f0612000402c836500de018c03989db13ba11c4641800b0cb632c44eb407386ca0004014801714f629f41cc8bfb1905013e1848059009e0d940008a5d1622173c238800b14b215ac20b832d0d26164a031c02306be0c24000805900de11c40ee807113ba002c03189d680e300040cc8029077a01c418d8339001629da038c3990b7e18942dd865d03320ef4014800106320f7c1ed83dd19d207e42cc8a8514fa0d8c0b5405d877a0d841af856b07c2105c225843708090166000804f147100ee027800114720d940008a3b001600ec1b08d3900b20ef4000805d139e06d4038405d807601640398471009e0d94000806f1622173c2b5841700ba016c658407386c219cc1de84710002138c02a800f036a112c2b5865b039a33ec061804d0ab6090458f403b80b20ef40008d9b00e6274c491892514ae138c0da8a490cb600ec1458cfb14c501ce6cd8059077a11c40378d83020601742dd800113ba0e64588407193ba017631c865b190615bc22b405b8f062f8c3bf40598002275c02c8d9b14b1016600084e30882293202bccbf0731013e1b28db3009e000451b4053800229cc4e8856b001d013e02780011479013e00e804303ba105c2b583fb098a15c2021cd9b005500f62388670802f0ce418e400b82de000400b8d9b004636cc0058a2e80570004517400b80160fec000802b18c6112c02a8a3880570e642dd865d06be0c24000802b067229e42388cfb00e20844531402b873216f430c85a90b761834014803f00020c6c02d838701960ed41ce84c71465008e1b2801d800228ea00bcd9b00020d9402489db06be002c184806f139e07746d989d9002e369c63189cd0896082a00bc00113b634ac4e981d50002276c23881dd06c60eec1e189cd02360784209400b86ca00040058dd51b1234dc0b7804d016601446958011002e274c05789cd139e0c2c1e18ba70b82026c6d989d8802f0d94005801102de00046ea8d89009a01446958d3701660f6400b8027003a36cc0118a7b14ba290c0c38a8715120d640c083c30356151c5e481d70056198c3208020805734dc6c4804d027a05bc2f385ab00b20802011c001145e36cc00084e3147100760058d89009a) (ReplayFast.packedGroup 6 0xc011cd9b001d000e0028d41039e008c01581ab0006153c04483c301f2078c02c400383560124032804f030200e41928421000601aa015c07100c6018407c83c3012d008e6a0804900ba324c1178033067201ba002c015021600140158023034a021c01b805c805732dc0028c2700c5008e613802f00520014055822f06ee1ea40158c7107ee0ce41c38543004500be02480050476017a002c005002a32dc02c4005815a001403d8049068e00bc0498cff070e0332017c36106c600bc2388047007e0ce46bd81a50665011e1848471019a324c52983870672196c06d80471b2201ca002c0ad000a02546498339045e01a2035c47100c206ac6ec816f196602040358b188013002466a400180020592059c001126d02be0008948815300044a540a78002289a052c001155d028600089ea813f0004568409b80022b2204ac001157d024e00089e48123000454d408d800224d2045c001153102260008a8a81070004548408180022a9203fc001154d01e60008aac80ef0004551407580022782039c001155101c60008aa080df000454a406980022b32032c00113cd018e0008ab480c30004559405f8002278a02ec0011519016e0008aaa80b30004549405780022a7202ac0011581014e0008ade809f0004561404780022b3a021c00115b100fe0008abc80770004569403580022b6a019c00113bd00c60008aba8057000455b40278002250200ec0011275006e0008adc8033000454f400f80022a3a002c0051612003c04f8014801f00040028a0b014a27a2002c9f9001e001400c8b950002006401984711ba628a40c98441158e00b42e48c030b6a10546598421180a03a200cc01b003a011c1b380a1185602540eb81eb004e26444c78019149600b403b85b50bca034c0fd4027808e0d9c05080271856075c04a84710056294c33185b70bce1e840fd89271252034a015c1d714d626ac4d480d31761009e01a8c3b1b16019200ec00108e22ae45148d670b6a10546598a53084230ec563401b8002345c55c80a90f660e146328ac5003a009c5ef801b18a201a409887ae804f02a41be401d80020bf456b401b80022b145ef846518a22ed43dc8427158d00664c888cb16a9003e007801580022a5a007c9f9014231d46158621172a075c4dc89bb031a2d6c0188a7f176205f403480bf03c9001600081a513f200143d98a29036206a41478ad4800b069431087b318ea30ac66c80c9000a07dc0d889bb018100160d287b319b203246158c7514fe24a40d780c114c9000600280190002003c024801502de287200ac001004d003e0158001807e00741b2800100360054007803b0092013c02189db14f600a419c83eb0cb6182c18d8387041a051423c404f807609140614043807e077400e847100760f1c1b18c0f00920054007801b000234ac6a68ba7008615a42dd892313a6358c206865d0c1a00a402a84e3018e34dc2258a49024e048c62b821302d20ec46504043803600040248d2b007e077400e847100760f1c1b18015001e35340b585690672358c2068d3711f60e94093801e80770064000801b146d005600d803f003200741b2800117ee050c54189d70646138c526400f8002006c00c8a6d06c60f1c01f801d06ca29c4238891f1242122c024811f13a20154271800f0896291c2b48d63081a048c0b48d37024e315c00a8217076210c4235401b82de00641b28b3b003600fc00c801d06be11c465b80431632043c6a88c65140a28440d5803a808732dc00d8019008601245084043807e00740d7801d08e20d7c00d801918ce042c11d803b1409006e01f801b03ba007400c804316320e642df85e5047a138c11d8b608037006400d4043807e006400e83651aa2010c5af8cb716ea2e7c1178b7c80873544087803f00320074238839900aa138c2dd844b132a264c32e860d196e2d5c1e580290376084a01fc019007e2c2c05680428017002c04c403f82de010a01dc01d084e0c240378ceb070e124432f8cce804733a432f831a8033366c000801d06ca006451d8a2f08e2012401d89ca8033013c11d8023009e0d940568af3161e32dc00c8b048047013c1b2803f015608ec697802315fd00fe029803f009e007423881dd1a9a15ac11d801d09c62c02029c04f0156319c11d8d2f13e2008e0d28022809f00140278027800a00741b28b351b362c240008a3509c6009a027c04913f10066055801d067a2c1c00c8471084e12445e1865b06720d544f98d4715c500ee6b2800e804f350457c4023804600741b28027009208bc65b805313fd009e011835d003a01bc23884e3196e009c4fa810b0612373c066402798ce008e00e83650002012451d89cb09c6366c517401d8046012c00e4023800a2ccc00e822f004601244fe40239656008c01d8b0c8047007465b8023009e0d8c013862906722c92013c02303020d64013801d196e0d945bb8b850672337c0898115015604145a4404f80f6007201dc0ad003b000400e8a38805700140008a34803b366c00e867f003a00ac0248365004600140008a8113aa18a424081cb000a00046f08ba114ea10e419c8a6a803b00ac02483650046051c0028001003a2a0410284d913a90076015804906ca008c0a380011afe378400e89cb0c5200ec1d081a70672298a01dc4d9004700ec011403d823a060a01dcd410002)) (q (ReplayFast.packedGroup 5 0xe5c15e8889032224ca001c0030462015a003c1a5000e35ec0534007801e06c404840058092003c02580a7001613146f0806f191206e402e400180020024045400180ae0004238800d014e002c012806d077a0d6c01186890362300c2da85ad0b6e15342a284150cd234746588155092212a41878007061a1084002864d004e2da400e40058d1216d42ea81b102a2302c2d1861d067500060488cf101221e9c0058057001a029c0488011077a0fec00f8349000a13140108bd3094210ec00b80010aaa15dc00c856b11e1005e262802117a610841b08025002e304a010c3bd06c2001426281a5182616cc31e8021093a150c1f680fb0396020a010c0250842005e02c85b10c1e005c037401f800a1314053800b087232bc1c38cf1093a2f4c2a181a500ce0fa2002c00519e100460458db301210036025805700060242005cd5d006500266d98009005e008a004c02f0022002c05380090121002e055800c80130044004802f00b206c41e983630236104c6078d1101e2002c017801f00ae130c0ae85730032151c3cf8421084e0174092814c803f00b400584a503be0f4c1b1811b082600bc661827301050046017801100b6007c0248074803f00bc004807f0052002c05983fb0042029c0d886890b6a16c420a85a90c1e00ac03c836b014a01cc2a38c7b18da306c0c2801f084611d405d819a805700bc0058021014e1a240d885b5082a368c0524021805e300400184c300f1007e34485ad0c2a0094020833902320caa008c02f012200bc00f800900b2002c1e183d902de029c07b8689036216d42d984150c7a00642a38da303ce015c26188ed1056371444f4009805e01146d98365005e024400f800b005e00240088079078603dc6cd802f00aa1a242d9863d0b6a10540d8800b0042151c0294009803e0044012800b00da366c017802b00a2002403b803f078622546de400988e200940d88689180616d42d98547082a18f4659842106420e1c052803b0012337200fcdd5005e00ca005c037008e00e41b183c7017a002c1ce809908de02c46078c41013a00bc01e802b009204cc5f281430752007c1f980f30a860134050809b013e010419c81571a75013602c802d1b36053c5fa4047805e011201cc363078e02f401c404582de029a01cc02f00ad00de00a802f814634da015c08d03de023c0268cc503e6093c12881f1009a01146d64005800a0d9c00c4009836211c4036802500fa1a22002c363082e0d9c04540038006001401c8dd8800b000c05580ff010a06fc055800301fe02140d28dd9006e00340028049001e00cc02e805901160604067842706120d6c1de80088007) (q (ReplayFast.packedGroup 2 0x22c007805d011206a465783c519aa0242001cd9b00b2003c0028007000602441b280490012002c02b808b005a11c4601854301c61a242d683091b220222001c0050012029c0018043015e02a46bd82790156319c085823b0026002c0188181046200d4117809f0672006c1bb87a90ad631c41fb81390722) (ReplayFast.packedGroup 1 0x6ae836500060124000801480070d94002806f19e6000a002c05706ae0c2c6cd800300120c8c65b83951852029c190806d0842))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18256 : (runProg 6 (evenMask 217) (s18256,get4 s18256 0) p18256).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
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
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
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
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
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
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [9] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [58] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6213 := (m.poolC false [9, 46] [24] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 54] [58] 0 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6251 := (m.poolC false [12, 29] [58] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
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
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h38 h56 h74 h80 h85 h102 h104 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u116 (R u108 (R u104 Z1861 104) 108) 116)
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u44 := (R u108 Z2223 108)
  have u112 := (R u108 (R u104 (R u80 Z2479 80) 104) 108)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s18256 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5049,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1227 u8 8) u56 56),(R (R (R Z6763 u10 10) u74 74) u128 128),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,Z2392,Z3595⟩,⟨⟨(R (R Z295 u69 69) u102 102),Z5358,(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,⟨Z1447,Z7025,Z1447,Z1447⟩,(R u101 (R u85 Z2736 85) 101),Z3863⟩,⟨⟨(R u80 Z700 80),(R (R Z5963 u10 10) u74 74),(R u80 Z700 80),(R u80 Z700 80)⟩,⟨(R u80 Z1635 80),(R (R (R Z7214 u10 10) u74 74) u128 128),(R u80 Z1635 80),(R u80 Z1635 80)⟩,(R u121 Z2976 121),Z4292⟩,⟨⟨Z1001,(R (R (R Z6232 u10 10) u74 74) u128 128),Z1001,Z1001⟩,⟨(R u121 Z2093 121),(R Z7796 u128 128),(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z3267,(R Z4668 u112 112)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z5110,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6881,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,Z2541,Z3663⟩,⟨⟨(R u104 Z386 104),Z5516,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1511,Z7054,Z1511,Z1511⟩,(R Z2803 u102 102),(R Z4000 u8 8)⟩,⟨⟨(R u80 Z759 80),Z6064,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R Z7251 u10 10) u74 74),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,(R (R Z3076 u44 44) u52 52),(R Z4396 u112 112)⟩,⟨⟨(R u85 (R Z1093 u69 69) 85),Z6482,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,(R Z2193 u44 44),Z3337,(R Z4790 u8 8)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5232,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u27 Z1374 27),Z6923,(R u27 Z1374 27),(R u27 Z1374 27)⟩,(R u116 Z2583 116),Z3749⟩,⟨⟨(R u91 Z550 91),Z5596,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1537,Z7116,Z1537,Z1537⟩,(R u104 Z2888 104),Z4080⟩,⟨⟨(R u65 Z866 65),Z6129,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u37 Z1883 37),(R (R (R Z7292 u10 10) u74 74) u128 128),(R u37 Z1883 37),(R u37 Z1883 37)⟩,Z3155,Z4512⟩,⟨⟨(R u85 Z1125 85),Z6702,(R u85 Z1125 85),(R u85 Z1125 85)⟩,(R u37 Z2284 37),Z3390,Z4913⟩⟩,⟨⟨⟨Z179,Z5298,Z179,Z179⟩,⟨(R u27 Z1395 27),Z6982,(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R u116 Z2680 116),Z3816⟩,⟨⟨Z621,Z5705,Z621,Z621⟩,⟨(R u27 Z1565 27),(R (R Z7174 u10 10) u74 74),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u121 Z2941 121),Z4184⟩,⟨⟨Z931,(R (R Z6188 u10 10) u74 74),Z931,Z931⟩,⟨(R u104 (R u101 Z1985 101) 104),(R Z7560 u128 128),(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,(R Z3206 u128 128),(R Z4580 u100 100)⟩,⟨⟨(R u85 Z1175 85),Z6732,(R u85 Z1175 85),(R u85 Z1175 85)⟩,Z2341,Z3546,Z4985⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5066 u112 112),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1234,Z6820,Z1234,Z1234⟩,Z2421,Z3620⟩,⟨⟨Z300,(R Z5381 u100 100),Z300,Z300⟩,⟨(R u85 Z1481 85),(R Z7036 u128 128),(R u85 Z1481 85),(R u85 Z1481 85)⟩,(R u101 (R u85 Z2746 85) 101),Z3874⟩,⟨⟨(R u80 Z711 80),Z5990,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z7232 u10 10) u74 74),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R u121 Z2980 121),Z4320⟩,⟨⟨(R u116 Z1019 116),Z6362,(R u116 Z1019 116),(R u116 Z1019 116)⟩,Z2122,Z3274,Z4684⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5136,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6895,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R Z2563 u52 52),Z3670⟩,⟨⟨(R u104 Z392 104),Z5540,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1518,Z7059,Z1518,Z1518⟩,(R Z2827 u56 56),(R Z4020 u8 8)⟩,⟨⟨(R u80 Z806 80),Z6080,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1786,(R (R (R Z7256 u10 10) u74 74) u128 128),Z1786,Z1786⟩,(R u57 Z3106 57),(R Z4444 u112 112)⟩,⟨⟨Z1107,Z6546,Z1107,Z1107⟩,(R u108 Z2201 108),Z3353,(R Z4820 u8 8)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5242,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u91 Z1380 91),Z6950,(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2592,Z3762⟩,⟨⟨Z560,Z5644,Z560,Z560⟩,⟨Z1543,Z7134,Z1543,Z1543⟩,(R u104 Z2901 104),Z4112⟩,⟨⟨Z894,Z6158,Z894,Z894⟩,⟨(R u101 Z1896 101),Z7395,(R u101 Z1896 101),(R u101 Z1896 101)⟩,Z3173,(R Z4528 u112 112)⟩,⟨⟨(R u85 Z1129 85),(R Z6710 u128 128),(R u85 Z1129 85),(R u85 Z1129 85)⟩,(R u101 Z2307 101),Z3441,Z4925⟩⟩,⟨⟨⟨(R Z192 u100 100),Z5310,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R u27 Z1399 27),Z6992,(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R u116 Z2691 116),Z3824⟩,⟨⟨(R Z665 u69 69),Z5752,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1580 91),(R (R Z7182 u10 10) u74 74),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u57 Z2948 57),Z4220⟩,⟨⟨Z935,(R (R Z6197 u10 10) u74 74),Z935,Z935⟩,⟨(R u101 Z1995 101),(R Z7696 u128 128),(R u101 Z1995 101),(R u101 Z1995 101)⟩,Z3211,Z4612⟩,⟨⟨Z1181,Z6742,Z1181,Z1181⟩,(R Z2350 u38 38),Z3563,Z4993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5071,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1241,Z6843,Z1241,Z1241⟩,(R Z2431 u112 112),Z3639⟩,⟨⟨(R Z324 u8 8),(R Z5402 u112 112),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1500,(R (R Z7042 u10 10) u74 74),Z1500,Z1500⟩,(R (R Z2776 u38 38) u56 56),Z3886⟩,⟨⟨(R Z722 u74 74),Z6022,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R (R Z7237 u10 10) u74 74) u128 128),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R u57 (R u27 Z3014 27) 57),(R Z4344 u112 112)⟩,⟨⟨(R u116 Z1030 116),Z6380,(R u116 Z1030 116),(R u116 Z1030 116)⟩,(R u108 Z2144 108),Z3283,Z4704⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5184,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1330 u10 10),(R (R Z6907 u10 10) u74 74),(R Z1330 u10 10),(R Z1330 u10 10)⟩,(R u116 Z2571 116),Z3718⟩,⟨⟨(R u104 Z398 104),Z5572,(R u104 Z398 104),(R u104 Z398 104)⟩,⟨Z1528,Z7083,Z1528,Z1528⟩,Z2834,(R (R Z4036 u8 8) u56 56)⟩,⟨⟨(R u80 Z815 80),(R Z6098 u128 128),(R u80 Z815 80),(R u80 Z815 80)⟩,⟨(R Z1812 u100 100),(R (R Z7278 u10 10) u74 74),(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R u57 Z3118 57),Z4464⟩,⟨⟨Z1111,(R Z6568 u128 128),Z1111,Z1111⟩,(R u108 Z2252 108),Z3375,(R (R Z4887 u8 8) u112 112)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5251 u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z1384 91),Z6957,(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u116 Z2621 116),Z3780⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R Z5669 u100 100),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨Z1548,Z7142,Z1548,Z1548⟩,(R u57 Z2924 57),Z4140⟩,⟨⟨Z904,(R (R Z6169 u10 10) u74 74),Z904,Z904⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u102 102),Z7516,(R (R u101 (R Z1904 u69 69) 101) u102 102),(R (R u101 (R Z1904 u69 69) 101) u102 102)⟩,Z3181,Z4544⟩,⟨⟨Z1139,Z6721,Z1139,Z1139⟩,(R u101 Z2316 101),Z3463,Z4947⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R Z5333 u112 112),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u27 Z1403 27),Z6999,(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R u37 Z2703 37),Z3835⟩,⟨⟨(R Z670 u69 69),(R (R Z5849 u56 56) u112 112),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1590 91),(R (R (R Z7187 u10 10) u74 74) u128 128),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u57 Z2952 57),Z4244⟩,⟨⟨(R u91 Z967 91),(R (R Z6222 u10 10) u74 74),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1999 101),Z7756,(R u101 Z1999 101),(R u101 Z1999 101)⟩,Z3234,Z4640⟩,⟨⟨Z1199,(R (R Z6750 u10 10) u74 74),Z1199,Z1199⟩,Z2374,Z3572,Z4997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5082,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1248,Z6853,Z1248,Z1248⟩,(R (R (R Z2457 u16 16) u40 40) u44 44),Z3645⟩,⟨⟨(R Z352 u69 69),Z5407,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1505,(R (R Z7048 u10 10) u74 74),Z1505,Z1505⟩,Z2792,(R Z3980 u8 8)⟩,⟨⟨(R u80 Z752 80),(R (R Z6034 u10 10) u74 74),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1726,(R (R Z7243 u10 10) u74 74),Z1726,Z1726⟩,(R u121 (R u91 Z3040 91) 121),Z4364⟩,⟨⟨Z1036,Z6394,Z1036,Z1036⟩,(R u108 Z2157 108),(R Z3290 u56 56),Z4724⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5196,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1355,(R (R Z6914 u10 10) u74 74),Z1355,Z1355⟩,(R u116 Z2579 116),Z3742⟩,⟨⟨(R u27 Z518 27),(R Z5591 u112 112),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1533,Z7089,Z1533,Z1533⟩,Z2841,Z4052⟩,⟨⟨(R (R u80 Z827 80) u112 112),Z6106,(R (R u80 Z827 80) u112 112),(R (R u80 Z827 80) u112 112)⟩,⟨Z1822,(R (R Z7284 u10 10) u74 74),Z1822,Z1822⟩,(R u121 Z3138 121),(R Z4488 u112 112)⟩,⟨⟨Z1115,Z6662,Z1115,Z1115⟩,(R (R u108 (R Z2275 u100 100) 108) u112 112),Z3382,(R Z4892 u8 8)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z5256,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u91 Z1389 91),Z6977,(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2646,Z3792⟩,⟨⟨(R u108 (R u80 Z609 80) 108),Z5695,(R u108 (R u80 Z609 80) 108),(R u108 (R u80 Z609 80) 108)⟩,⟨(R u27 Z1558 27),Z7164,(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u121 Z2934 121),Z4156⟩,⟨⟨Z920,(R (R Z6180 u10 10) u74 74),Z920,Z920⟩,⟨(R u37 Z1971 37),Z7528,(R u37 Z1971 37),(R u37 Z1971 37)⟩,Z3202,(R (R Z4564 u100 100) u112 112)⟩,⟨⟨Z1154,Z6728,Z1154,Z1154⟩,Z2329,Z3508,Z4978⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z5347,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u91 Z1425 91),Z7006,(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u37 Z2714 37),Z3859⟩,⟨⟨Z681,(R (R Z5886 u10 10) u74 74),Z681,Z681⟩,⟨(R u91 Z1598 91),(R (R Z7209 u10 10) u74 74),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u57 Z2956 57),Z4264⟩,⟨⟨(R u91 Z980 91),(R (R Z6227 u10 10) u74 74),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u104 (R (R Z2060 u100 100) u102 102) 104),(R Z7768 u128 128),(R u104 (R (R Z2060 u100 100) u102 102) 104),(R u104 (R (R Z2060 u100 100) u102 102) 104)⟩,(R Z3259 u128 128),(R Z4656 u112 112)⟩,⟨⟨Z1212,(R (R Z6758 u10 10) u74 74),Z1212,Z1212⟩,(R (R Z2381 u102 102) u112 112),Z3579,(R Z5029 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5057,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1229,(R Z6778 u128 128),Z1229,Z1229⟩,Z2398,Z3596⟩,⟨⟨(R (R Z296 u69 69) u102 102),Z5360,(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨(R Z1469 u21 21),Z7029,(R Z1469 u21 21),(R Z1469 u21 21)⟩,(R u101 Z2738 101),Z3864⟩,⟨⟨(R u80 Z701 80),Z5974,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨(R u80 Z1640 80),(R (R Z7227 u10 10) u74 74),(R u80 Z1640 80),(R u80 Z1640 80)⟩,(R u121 Z2977 121),(R Z4300 u56 56)⟩,⟨⟨(R Z1011 u52 52),Z6251,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u121 Z2106 121),(R Z7841 u128 128),(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3268,(R Z4671 u112 112)⟩⟩,⟨⟨⟨Z35,Z5115,Z35,Z35⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z6882 u128 128),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,Z2547,Z3665⟩,⟨⟨(R u104 (R u80 Z388 80) 104),Z5526,(R u104 (R u80 Z388 80) 104),(R u104 (R u80 Z388 80) 104)⟩,⟨Z1512,Z7056,Z1512,Z1512⟩,(R Z2804 u102 102),(R Z4008 u8 8)⟩,⟨⟨(R u80 Z760 80),Z6066,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z7252 u10 10) u74 74),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,(R u116 (R u108 Z3092 108) 116),Z4424⟩,⟨⟨(R u85 (R Z1094 u69 69) 85),Z6486,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,(R Z2195 u44 44),Z3341,(R Z4793 u8 8)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5235,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u27 Z1377 27),Z6930,(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2585,Z3754⟩,⟨⟨(R u91 Z554 91),(R Z5601 u112 112),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1539,Z7118,Z1539,Z1539⟩,(R u116 (R u104 Z2891 104) 116),Z4088⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z6130,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R (R u37 Z1888 37) u38 38),Z7347,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,Z3158,(R Z4516 u100 100)⟩,⟨⟨(R u85 Z1126 85),Z6704,(R u85 Z1126 85),(R u85 Z1126 85)⟩,(R u37 Z2285 37),Z3432,Z4916⟩⟩,⟨⟨⟨(R Z189 u100 100),Z5300,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u27 Z1396 27),Z6983,(R u27 Z1396 27),(R u27 Z1396 27)⟩,(R u116 Z2684 116),Z3817⟩,⟨⟨Z622,(R Z5736 u112 112),Z622,Z622⟩,⟨(R u27 Z1566 27),(R (R Z7176 u10 10) u74 74),(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u121 Z2943 121),Z4188⟩,⟨⟨Z932,(R (R Z6189 u10 10) u74 74),Z932,Z932⟩,⟨(R u104 (R u101 Z1986 101) 104),(R Z7565 u128 128),(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,(R Z3207 u128 128),(R Z4584 u100 100)⟩,⟨⟨(R u85 Z1176 85),Z6734,(R u85 Z1176 85),(R u85 Z1176 85)⟩,Z2342,Z3548,Z4986⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5067,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1235,Z6823,Z1235,Z1235⟩,Z2427,Z3632⟩,⟨⟨(R Z321 u8 8),(R Z5397 u112 112),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u85 Z1482 85),(R (R Z7037 u10 10) u74 74),(R u85 Z1482 85),(R u85 Z1482 85)⟩,Z2753,Z3875⟩,⟨⟨(R u80 Z712 80),Z5993,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z7233 u10 10) u74 74),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u121 Z2981 121),Z4324⟩,⟨⟨(R u116 Z1022 116),Z6364,(R u116 Z1022 116),(R u116 Z1022 116)⟩,Z2134,Z3276,Z4688⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5153 u56 56) u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z6900 u128 128),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,(R Z2565 u52 52),Z3708⟩,⟨⟨(R u104 (R u80 Z394 80) 104),(R (R Z5544 u100 100) u112 112),(R u104 (R u80 Z394 80) 104),(R u104 (R u80 Z394 80) 104)⟩,⟨Z1519,Z7065,Z1519,Z1519⟩,(R Z2829 u56 56),(R (R Z4024 u8 8) u112 112)⟩,⟨⟨(R u80 Z808 80),Z6090,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1787,(R (R Z7262 u10 10) u74 74),Z1787,Z1787⟩,(R u57 Z3111 57),Z4448⟩,⟨⟨Z1108,Z6548,Z1108,Z1108⟩,(R u108 Z2203 108),Z3359,(R Z4832 u8 8)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5244,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u91 Z1381 91),Z6953,(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2594,Z3763⟩,⟨⟨Z565,(R Z5656 u112 112),Z565,Z565⟩,⟨Z1544,(R Z7136 u128 128),Z1544,Z1544⟩,(R u116 (R u104 Z2904 104) 116),Z4116⟩,⟨⟨Z896,Z6160,Z896,Z896⟩,⟨(R u101 Z1898 101),Z7502,(R u101 Z1898 101),(R u101 Z1898 101)⟩,Z3174,Z4532⟩,⟨⟨(R u85 Z1130 85),(R (R Z6714 u10 10) u74 74),(R u85 Z1130 85),(R u85 Z1130 85)⟩,(R u101 Z2310 101),Z3443,Z4939⟩⟩,⟨⟨⟨(R Z193 u100 100),Z5327,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨(R u27 Z1400 27),Z6995,(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R u116 (R Z2697 u100 100) 116),Z3825⟩,⟨⟨(R Z666 u69 69),(R (R Z5771 u100 100) u112 112),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1584 91),(R (R Z7183 u10 10) u74 74),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u57 Z2949 57),(R Z4228 u112 112)⟩,⟨⟨(R u27 Z941 27),(R (R Z6209 u10 10) u74 74),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1996 101),Z7735,(R u101 Z1996 101),(R u101 Z1996 101)⟩,Z3219,Z4616⟩,⟨⟨(R u85 Z1186 85),Z6745,(R u85 Z1186 85),(R u85 Z1186 85)⟩,(R Z2351 u38 38),Z3564,Z4994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5075,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1242,(R Z6847 u128 128),Z1242,Z1242⟩,(R Z2432 u112 112),Z3641⟩,⟨⟨Z326,Z5403,Z326,Z326⟩,⟨Z1501,(R (R Z7043 u10 10) u74 74),Z1501,Z1501⟩,(R (R Z2777 u38 38) u56 56),Z3887⟩,⟨⟨Z724,(R Z6026 u128 128),Z724,Z724⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z7238 u10 10) u74 74),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u57 (R u27 Z3015 27) 57),Z4348⟩,⟨⟨(R u116 Z1031 116),Z6382,(R u116 Z1031 116),(R u116 Z1031 116)⟩,(R u108 Z2145 108),(R Z3285 u56 56),(R Z4712 u56 56)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5185,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1331 u10 10),(R (R Z6908 u10 10) u74 74),(R Z1331 u10 10),(R Z1331 u10 10)⟩,Z2574,Z3719⟩,⟨⟨(R u104 (R u80 Z399 80) 104),Z5578,(R u104 (R u80 Z399 80) 104),(R u104 (R u80 Z399 80) 104)⟩,⟨Z1529,Z7084,Z1529,Z1529⟩,Z2837,(R Z4040 u8 8)⟩,⟨⟨(R u80 Z817 80),(R (R Z6101 u10 10) u74 74),(R u80 Z817 80),(R u80 Z817 80)⟩,⟨(R Z1813 u100 100),(R (R Z7280 u10 10) u74 74),(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u121 Z3132 121),Z4468⟩,⟨⟨Z1112,Z6590,Z1112,Z1112⟩,(R u108 Z2265 108),Z3376,(R (R Z4888 u8 8) u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5252,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z1385 91),(R Z6958 u128 128),(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R u116 Z2626 116),Z3784⟩,⟨⟨(R u80 Z596 80),(R Z5688 u112 112),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1549,(R Z7144 u128 128),Z1549,Z1549⟩,(R u57 Z2926 57),Z4144⟩,⟨⟨Z906,(R (R Z6177 u10 10) u74 74),Z906,Z906⟩,⟨Z1958,Z7520,Z1958,Z1958⟩,Z3192,Z4548⟩,⟨⟨Z1141,Z6722,Z1141,Z1141⟩,(R u101 Z2317 101),Z3465,Z4967⟩⟩,⟨⟨⟨Z247,Z5339,Z247,Z247⟩,⟨(R u27 Z1404 27),(R Z7000 u128 128),(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R u37 Z2706 37),Z3839⟩,⟨⟨Z671,(R Z5852 u112 112),Z671,Z671⟩,⟨(R u91 Z1592 91),(R (R Z7203 u10 10) u74 74),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u57 Z2953 57),Z4248⟩,⟨⟨(R u91 Z971 91),(R (R Z6224 u10 10) u74 74),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u104 Z2047 104),(R Z7758 u128 128),(R u104 Z2047 104),(R u104 Z2047 104)⟩,Z3251,Z4644⟩,⟨⟨Z1201,(R (R Z6752 u10 10) u74 74),Z1201,Z1201⟩,(R (R Z2376 u102 102) u112 112),Z3575,Z4999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5083,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1254,(R Z6855 u128 128),Z1254,Z1254⟩,(R (R Z2458 u16 16) u44 44),Z3651⟩,⟨⟨(R u104 Z383 104),Z5409,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1506,(R (R Z7050 u10 10) u74 74),Z1506,Z1506⟩,Z2794,(R Z3984 u8 8)⟩,⟨⟨(R u80 Z754 80),Z6046,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R Z1734 u38 38),(R (R Z7245 u10 10) u74 74),(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u121 (R u91 Z3041 91) 121),Z4368⟩,⟨⟨(R u85 (R Z1089 u69 69) 85),(R Z6398 u128 128),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,(R Z2168 u74 74),Z3317,Z4728⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5203,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1356 u74 74),(R (R Z6915 u10 10) u74 74),(R Z1356 u74 74),(R Z1356 u74 74)⟩,(R u116 Z2580 116),Z3743⟩,⟨⟨(R u27 Z522 27),Z5592,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1534,Z7092,Z1534,Z1534⟩,Z2850,Z4056⟩,⟨⟨(R (R u80 Z828 80) u112 112),Z6113,(R (R u80 Z828 80) u112 112),(R (R u80 Z828 80) u112 112)⟩,⟨(R (R (R Z1839 u40 40) u44 44) u52 52),(R (R Z7285 u10 10) u74 74),(R (R (R Z1839 u40 40) u44 44) u52 52),(R (R (R Z1839 u40 40) u44 44) u52 52)⟩,(R u121 Z3142 121),(R Z4500 u56 56)⟩,⟨⟨(R u85 Z1122 85),Z6664,(R u85 Z1122 85),(R u85 Z1122 85)⟩,Z2276,Z3384,(R Z4893 u8 8)⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z5292 u112 112),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u91 Z1391 91),Z6979,(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R u116 Z2674 116),Z3810⟩,⟨⟨(R u108 (R u80 Z610 80) 108),Z5696,(R u108 (R u80 Z610 80) 108),(R u108 (R u80 Z610 80) 108)⟩,⟨(R u27 Z1559 27),Z7170,(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u121 Z2935 121),(R Z4164 u112 112)⟩,⟨⟨Z921,(R (R Z6185 u10 10) u74 74),Z921,Z921⟩,⟨(R u37 Z1972 37),Z7554,(R u37 Z1972 37),(R u37 Z1972 37)⟩,Z3203,(R Z4568 u100 100)⟩,⟨⟨Z1156,Z6729,Z1156,Z1156⟩,Z2330,Z3512,Z4979⟩⟩,⟨⟨⟨(R Z272 u38 38),Z5349,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u91 Z1426 91),Z7007,(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u101 Z2729 101),Z3860⟩,⟨⟨Z691,Z5954,Z691,Z691⟩,⟨Z1606,(R (R Z7210 u10 10) u74 74),Z1606,Z1606⟩,(R u121 Z2973 121),Z4272⟩,⟨⟨Z985,(R (R Z6228 u10 10) u74 74),Z985,Z985⟩,⟨(R (R u104 (R Z2061 u102 102) 104) u112 112),(R Z7786 u128 128),(R (R u104 (R Z2061 u102 102) 104) u112 112),(R (R u104 (R Z2061 u102 102) 104) u112 112)⟩,(R Z3260 u128 128),(R (R Z4660 u56 56) u112 112)⟩,⟨⟨(R (R Z1224 u8 8) u56 56),(R (R Z6759 u10 10) u74 74),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,Z2382,Z3589,Z5030⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z5060,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1231,Z6801,Z1231,Z1231⟩,Z2403,Z3613⟩,⟨⟨(R (R Z297 u69 69) u102 102),Z5371,(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,⟨Z1470,(R Z7030 u128 128),Z1470,Z1470⟩,(R u101 (R u85 Z2742 85) 101),Z3866⟩,⟨⟨Z706,Z5982,Z706,Z706⟩,⟨(R u80 Z1646 80),(R (R Z7228 u10 10) u74 74),(R u80 Z1646 80),(R u80 Z1646 80)⟩,(R u121 Z2978 121),Z4308⟩,⟨⟨(R Z1013 u52 52),Z6354,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z2112,Z7846,Z2112,Z2112⟩,Z3270,(R Z4672 u112 112)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5119,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z6883 u128 128),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2558,Z3666⟩,⟨⟨(R u104 Z389 104),Z5529,(R u104 Z389 104),(R u104 Z389 104)⟩,⟨Z1513,Z7057,Z1513,Z1513⟩,Z2806,(R (R Z4012 u8 8) u100 100)⟩,⟨⟨Z763,Z6068,Z763,Z763⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z7254 u10 10) u74 74),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,(R u116 (R u108 Z3098 108) 116),Z4428⟩,⟨⟨Z1095,Z6526,Z1095,Z1095⟩,(R u108 Z2197 108),Z3351,(R Z4811 u8 8)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5240 u112 112),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u91 Z1378 91),Z6947,(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2586,Z3756⟩,⟨⟨(R u91 Z555 91),(R Z5636 u112 112),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1540,Z7122,Z1540,Z1540⟩,(R u116 (R u104 Z2897 104) 116),(R Z4096 u112 112)⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z6146,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u101 Z1894 101),Z7356,(R u101 Z1894 101),(R u101 Z1894 101)⟩,Z3166,Z4520⟩,⟨⟨(R u85 Z1127 85),(R Z6706 u128 128),(R u85 Z1127 85),(R u85 Z1127 85)⟩,(R u37 Z2291 37),Z3433,Z4918⟩⟩,⟨⟨⟨(R Z190 u100 100),Z5304,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u27 Z1397 27),Z6986,(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R u116 Z2686 116),Z3820⟩,⟨⟨Z640,Z5741,Z640,Z640⟩,⟨(R u27 Z1570 27),(R (R Z7178 u10 10) u74 74),(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u121 Z2945 121),Z4204⟩,⟨⟨Z933,(R (R Z6194 u10 10) u74 74),Z933,Z933⟩,⟨(R u104 (R u101 Z1987 101) 104),Z7633,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,(R Z3208 u128 128),(R Z4588 u100 100)⟩,⟨⟨(R u85 Z1177 85),Z6736,(R u85 Z1177 85),(R u85 Z1177 85)⟩,Z2345,Z3550,Z4989⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5068,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1236,Z6837,Z1236,Z1236⟩,(R Z2429 u112 112),Z3633⟩,⟨⟨(R Z322 u8 8),(R Z5398 u112 112),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u85 Z1493 85),(R (R Z7039 u10 10) u74 74),(R u85 Z1493 85),(R u85 Z1493 85)⟩,Z2771,Z3880⟩,⟨⟨(R u80 Z713 80),Z5995,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z7235 u10 10) u74 74),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,(R u57 (R u27 Z3003 27) 57),Z4328⟩,⟨⟨Z1027,Z6366,Z1027,Z1027⟩,(R Z2138 u44 44),Z3277,Z4692⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5173 u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1307,(R (R Z6903 u10 10) u74 74),Z1307,Z1307⟩,(R u116 Z2568 116),Z3713⟩,⟨⟨(R u104 Z395 104),(R Z5550 u100 100),(R u104 Z395 104),(R u104 Z395 104)⟩,⟨Z1520,Z7066,Z1520,Z1520⟩,(R Z2830 u56 56),(R Z4028 u8 8)⟩,⟨⟨(R u80 Z809 80),Z6094,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1788,(R (R Z7263 u10 10) u74 74),Z1788,Z1788⟩,(R u57 Z3112 57),(R Z4456 u56 56)⟩,⟨⟨Z1109,Z6562,Z1109,Z1109⟩,(R u108 Z2205 108),Z3372,(R Z4843 u8 8)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5245,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u91 Z1382 91),Z6954,(R u91 Z1382 91),(R u91 Z1382 91)⟩,(R Z2616 u52 52),Z3775⟩,⟨⟨(R (R (R Z588 u10 10) u16 16) u44 44),(R Z5666 u100 100),(R (R (R Z588 u10 10) u16 16) u44 44),(R (R (R Z588 u10 10) u16 16) u44 44)⟩,⟨Z1545,Z7139,Z1545,Z1545⟩,(R u57 Z2917 57),Z4124⟩,⟨⟨Z898,Z6162,Z898,Z898⟩,⟨(R u101 Z1899 101),Z7506,(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z3175,Z4536⟩,⟨⟨(R u85 Z1131 85),Z6715,(R u85 Z1131 85),(R u85 Z1131 85)⟩,(R u101 Z2311 101),Z3456,Z4940⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z5328,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u27 Z1401 27),Z6996,(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R u116 (R Z2699 u100 100) 116),Z3830⟩,⟨⟨(R Z668 u69 69),(R (R Z5784 u56 56) u100 100),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1585 91),(R (R Z7185 u10 10) u74 74),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u57 Z2950 57),Z4236⟩,⟨⟨(R u27 Z945 27),(R (R Z6213 u10 10) u74 74),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1997 101),Z7738,(R u101 Z1997 101),(R u101 Z1997 101)⟩,Z3221,Z4620⟩,⟨⟨(R u85 Z1188 85),(R Z6747 u128 128),(R u85 Z1188 85),(R u85 Z1188 85)⟩,(R Z2353 u38 38),Z3568,(R Z4995 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5077,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1245,Z6850,Z1245,Z1245⟩,(R Z2433 u112 112),Z3642⟩,⟨⟨(R Z348 u69 69),Z5405,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1502,(R (R Z7044 u10 10) u74 74),Z1502,Z1502⟩,(R (R Z2779 u38 38) u56 56),Z3890⟩,⟨⟨Z739,(R Z6028 u128 128),Z739,Z739⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z7239 u10 10) u74 74),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u121 (R u91 Z3029 91) 121),(R Z4356 u56 56)⟩,⟨⟨Z1032,Z6384,Z1032,Z1032⟩,(R u108 Z2154 108),(R Z3286 u56 56),(R Z4716 u56 56)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5190,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1344,(R (R Z6911 u10 10) u74 74),Z1344,Z1344⟩,Z2577,Z3721⟩,⟨⟨(R u65 Z450 65),Z5579,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1530,Z7085,Z1530,Z1530⟩,Z2839,(R Z4044 u8 8)⟩,⟨⟨(R u80 Z820 80),(R (R Z6102 u10 10) u74 74),(R u80 Z820 80),(R u80 Z820 80)⟩,⟨(R Z1814 u100 100),(R (R Z7281 u10 10) u74 74),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u121 Z3136 121),Z4472⟩,⟨⟨Z1113,Z6594,Z1113,Z1113⟩,(R (R u108 (R Z2271 u100 100) 108) u112 112),Z3378,(R Z4889 u8 8)⟩⟩,⟨⟨⟨Z139,Z5253,Z139,Z139⟩,⟨(R u91 Z1387 91),Z6972,(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u116 Z2627 116),Z3786⟩,⟨⟨(R u108 (R u80 Z598 80) 108),(R Z5691 u112 112),(R u108 (R u80 Z598 80) 108),(R u108 (R u80 Z598 80) 108)⟩,⟨Z1551,Z7160,Z1551,Z1551⟩,(R u57 Z2929 57),Z4148⟩,⟨⟨Z908,(R (R Z6178 u10 10) u74 74),Z908,Z908⟩,⟨(R u37 Z1969 37),Z7525,(R u37 Z1969 37),(R u37 Z1969 37)⟩,Z3193,Z4552⟩,⟨⟨Z1147,Z6725,Z1147,Z1147⟩,(R u101 Z2320 101),Z3495,Z4968⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z5340,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u91 Z1421 91),Z7003,(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u37 Z2708 37),Z3854⟩,⟨⟨Z679,Z5854,Z679,Z679⟩,⟨(R u91 Z1596 91),(R (R Z7204 u10 10) u74 74),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u57 Z2954 57),Z4252⟩,⟨⟨(R u91 Z973 91),(R (R Z6225 u10 10) u74 74),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R u104 (R (R Z2058 u100 100) u102 102) 104) u112 112),Z7761,(R (R u104 (R (R Z2058 u100 100) u102 102) 104) u112 112),(R (R u104 (R (R Z2058 u100 100) u102 102) 104) u112 112)⟩,Z3257,Z4648⟩,⟨⟨Z1202,(R (R Z6754 u10 10) u74 74),Z1202,Z1202⟩,(R (R Z2377 u102 102) u112 112),Z3577,Z5000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5085,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6869,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R u57 Z2490 57),Z3652⟩,⟨⟨(R u80 Z384 80),Z5416,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1507,(R (R Z7051 u10 10) u74 74),Z1507,Z1507⟩,(R Z2800 u102 102),(R Z3988 u8 8)⟩,⟨⟨(R u80 Z755 80),Z6054,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R Z1735 u38 38),(R (R Z7246 u10 10) u74 74),(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z3052,Z4380⟩,⟨⟨(R u85 (R Z1091 u69 69) 85),Z6450,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,Z2170,Z3321,Z4732⟩⟩,⟨⟨⟨Z88,Z5205,Z88,Z88⟩,⟨(R Z1357 u74 74),(R (R (R Z6916 u10 10) u74 74) u128 128),(R Z1357 u74 74),(R Z1357 u74 74)⟩,(R u116 Z2581 116),Z3746⟩,⟨⟨(R u27 Z531 27),Z5593,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1535,Z7109,Z1535,Z1535⟩,Z2856,Z4064⟩,⟨⟨(R (R u80 Z829 80) u112 112),Z6114,(R (R u80 Z829 80) u112 112),(R (R u80 Z829 80) u112 112)⟩,⟨(R u37 Z1879 37),(R (R Z7290 u10 10) u74 74),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u121 Z3143 121),Z4504⟩,⟨⟨(R u85 Z1123 85),Z6666,(R u85 Z1123 85),(R u85 Z1123 85)⟩,(R u37 Z2278 37),Z3385,Z4908⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z5293 u112 112),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u91 Z1393 91),Z6980,(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u116 Z2675 116),Z3811⟩,⟨⟨(R u108 Z611 108),Z5699,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u27 Z1560 27),(R Z7171 u128 128),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u121 Z2939 121),(R Z4176 u56 56)⟩,⟨⟨Z922,(R (R Z6186 u10 10) u74 74),Z922,Z922⟩,⟨(R u37 Z1973 37),Z7558,(R u37 Z1973 37),(R u37 Z1973 37)⟩,Z3204,(R Z4572 u100 100)⟩,⟨⟨Z1158,(R Z6730 u128 128),Z1158,Z1158⟩,Z2332,Z3515,Z4983⟩⟩,⟨⟨⟨Z285,Z5352,Z285,Z285⟩,⟨(R u91 Z1427 91),(R Z7008 u128 128),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u101 Z2732 101),Z3861⟩,⟨⟨(R (R Z694 u10 10) u16 16),Z5958,(R (R Z694 u10 10) u16 16),(R (R Z694 u10 10) u16 16)⟩,⟨Z1621,(R (R Z7212 u10 10) u74 74),Z1621,Z1621⟩,(R u121 Z2974 121),(R Z4276 u100 100)⟩,⟨⟨Z989,(R (R (R Z6229 u10 10) u74 74) u128 128),Z989,Z989⟩,⟨(R (R u104 (R (R Z2063 u100 100) u102 102) 104) u112 112),Z7789,(R (R u104 (R (R Z2063 u100 100) u102 102) 104) u112 112),(R (R u104 (R (R Z2063 u100 100) u102 102) 104) u112 112)⟩,(R Z3262 u128 128),(R Z4664 u112 112)⟩,⟨⟨(R (R Z1225 u8 8) u56 56),(R (R Z6761 u10 10) u74 74),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,Z2388,Z3591,Z5042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z5061,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1232,(R Z6805 u128 128),Z1232,Z1232⟩,Z2420,Z3614⟩,⟨⟨(R (R Z298 u69 69) u102 102),(R Z5376 u100 100),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R u85 Z1475 85),Z7034,(R u85 Z1475 85),(R u85 Z1475 85)⟩,(R u101 (R u85 Z2745 85) 101),Z3868⟩,⟨⟨Z707,Z5986,Z707,Z707⟩,⟨(R Z1654 u128 128),(R (R Z7229 u10 10) u74 74),(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R u121 Z2979 121),Z4312⟩,⟨⟨(R Z1014 u52 52),Z6358,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z2117,(R Z7852 u128 128),Z2117,Z2117⟩,Z3271,(R Z4680 u56 56)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5122,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z6884 u10 10) u74 74),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2560,Z3668⟩,⟨⟨(R u80 Z390 80),(R Z5532 u100 100),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1516,Z7058,Z1516,Z1516⟩,Z2824,(R Z4016 u8 8)⟩,⟨⟨(R u80 Z805 80),Z6078,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨Z1773,(R (R Z7255 u10 10) u74 74),Z1773,Z1773⟩,Z3105,(R Z4432 u100 100)⟩,⟨⟨Z1106,Z6534,Z1106,Z1106⟩,(R u108 Z2198 108),Z3352,(R (R Z4819 u8 8) u112 112)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5241,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u91 Z1379 91),Z6949,(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2587,Z3760⟩,⟨⟨(R u91 Z557 91),Z5641,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1541,Z7131,Z1541,Z1541⟩,(R u116 Z2898 116),(R Z4108 u56 56)⟩,⟨⟨Z883,Z6150,Z883,Z883⟩,⟨(R u101 Z1895 101),(R Z7387 u128 128),(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z3172,Z4524⟩,⟨⟨(R u85 Z1128 85),(R Z6708 u128 128),(R u85 Z1128 85),(R u85 Z1128 85)⟩,(R u101 Z2304 101),Z3437,Z4919⟩⟩,⟨⟨⟨(R Z191 u100 100),Z5305,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R u27 Z1398 27),Z6990,(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R u116 Z2688 116),Z3823⟩,⟨⟨Z642,Z5750,Z642,Z642⟩,⟨(R u27 Z1572 27),(R (R Z7179 u10 10) u74 74),(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R u57 Z2947 57),Z4212⟩,⟨⟨Z934,(R (R Z6196 u10 10) u74 74),Z934,Z934⟩,⟨(R u104 (R u101 Z1988 101) 104),Z7691,(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,(R Z3210 u128 128),(R Z4596 u112 112)⟩,⟨⟨(R u85 Z1178 85),Z6737,(R u85 Z1178 85),(R u85 Z1178 85)⟩,Z2348,Z3551,(R Z4992 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5070,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1240,Z6842,Z1240,Z1240⟩,(R Z2430 u112 112),Z3635⟩,⟨⟨(R Z323 u8 8),(R Z5400 u112 112),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1496,(R (R Z7041 u10 10) u74 74),Z1496,Z1496⟩,(R (R Z2774 u38 38) u56 56),Z3881⟩,⟨⟨Z717,Z6018,Z717,Z717⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z7236 u10 10) u74 74),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,(R u57 (R u27 Z3012 27) 57),(R Z4332 u100 100)⟩,⟨⟨Z1029,Z6378,Z1029,Z1029⟩,(R (R Z2143 u10 10) u44 44),Z3280,(R Z4696 u56 56)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5178,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1329,(R (R Z6905 u10 10) u74 74),Z1329,Z1329⟩,(R u116 Z2570 116),Z3716⟩,⟨⟨(R u104 (R u80 Z397 80) 104),(R (R Z5568 u56 56) u112 112),(R u104 (R u80 Z397 80) 104),(R u104 (R u80 Z397 80) 104)⟩,⟨Z1527,(R Z7067 u128 128),Z1527,Z1527⟩,(R Z2831 u56 56),(R Z4032 u8 8)⟩,⟨⟨(R u80 Z811 80),Z6095,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨Z1791,(R (R (R Z7264 u10 10) u74 74) u128 128),Z1791,Z1791⟩,(R u57 Z3117 57),Z4460⟩,⟨⟨Z1110,(R Z6566 u128 128),Z1110,Z1110⟩,Z2222,Z3373,(R Z4857 u8 8)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5248 u100 100),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u91 Z1383 91),Z6956,(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R Z2618 u52 52),Z3776⟩,⟨⟨(R (R Z589 u10 10) u44 44),(R Z5667 u100 100),(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨Z1546,Z7140,Z1546,Z1546⟩,(R u57 Z2923 57),Z4132⟩,⟨⟨Z901,(R Z6166 u128 128),Z901,Z901⟩,⟨(R u101 Z1901 101),Z7512,(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z3178,(R Z4540 u56 56)⟩,⟨⟨Z1138,Z6719,Z1138,Z1138⟩,(R u101 Z2313 101),Z3462,(R Z4945 u112 112)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z5329,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u27 Z1402 27),Z6998,(R u27 Z1402 27),(R u27 Z1402 27)⟩,Z2700,Z3833⟩,⟨⟨(R Z669 u69 69),(R Z5844 u112 112),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1586 91),(R (R Z7186 u10 10) u74 74),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u57 Z2951 57),(R Z4240 u56 56)⟩,⟨⟨(R u27 Z954 27),(R (R Z6221 u10 10) u74 74),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1998 101),(R Z7740 u128 128),(R u101 Z1998 101),(R u101 Z1998 101)⟩,Z3233,(R Z4624 u112 112)⟩,⟨⟨(R u85 Z1190 85),(R (R Z6748 u10 10) u74 74),(R u85 Z1190 85),(R u85 Z1190 85)⟩,(R Z2354 u38 38),Z3569,Z4996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5081 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1247,Z6851,Z1247,Z1247⟩,Z2438,Z3644⟩,⟨⟨(R Z349 u69 69),Z5406,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1504,(R (R Z7047 u10 10) u74 74),Z1504,Z1504⟩,Z2790,Z3891⟩,⟨⟨(R Z747 u16 16),Z6030,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z7242 u10 10) u74 74),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u121 (R u91 Z3038 91) 121),Z4360⟩,⟨⟨(R u116 Z1033 116),Z6390,(R u116 Z1033 116),(R u116 Z1033 116)⟩,(R u108 Z2155 108),(R Z3288 u56 56),(R Z4720 u56 56)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5195,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1351,(R (R Z6912 u10 10) u74 74),Z1351,Z1351⟩,(R u116 Z2578 116),Z3724⟩,⟨⟨(R Z455 u74 74),(R Z5588 u100 100),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1532,Z7086,Z1532,Z1532⟩,Z2840,(R Z4048 u8 8)⟩,⟨⟨(R (R u80 Z826 80) u112 112),Z6105,(R (R u80 Z826 80) u112 112),(R (R u80 Z826 80) u112 112)⟩,⟨(R Z1815 u100 100),(R (R (R Z7282 u10 10) u74 74) u128 128),(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u121 Z3137 121),(R Z4476 u100 100)⟩,⟨⟨Z1114,(R Z6600 u128 128),Z1114,Z1114⟩,(R (R u108 (R Z2274 u100 100) 108) u112 112),Z3380,(R Z4891 u8 8)⟩⟩,⟨⟨⟨Z161,Z5255,Z161,Z161⟩,⟨(R u91 Z1388 91),Z6973,(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u116 Z2630 116),Z3789⟩,⟨⟨(R u80 Z608 80),Z5693,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R u27 Z1554 27),(R Z7162 u128 128),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u121 Z2931 121),(R Z4152 u100 100)⟩,⟨⟨Z910,(R (R Z6179 u10 10) u74 74),Z910,Z910⟩,⟨(R u37 Z1970 37),Z7526,(R u37 Z1970 37),(R u37 Z1970 37)⟩,Z3194,(R Z4556 u100 100)⟩,⟨⟨Z1148,Z6726,Z1148,Z1148⟩,(R u101 Z2322 101),Z3496,(R Z4972 u112 112)⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z5341,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u91 Z1424 91),Z7004,(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u37 Z2712 37),Z3858⟩,⟨⟨Z680,Z5866,Z680,Z680⟩,⟨(R u91 Z1597 91),(R (R Z7205 u10 10) u74 74),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u57 Z2955 57),Z4256⟩,⟨⟨(R u91 Z979 91),(R (R Z6226 u10 10) u74 74),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R u104 (R (R Z2059 u100 100) u102 102) 104) u112 112),Z7766,(R (R u104 (R (R Z2059 u100 100) u102 102) 104) u112 112),(R (R u104 (R (R Z2059 u100 100) u102 102) 104) u112 112)⟩,(R Z3258 u128 128),(R Z4652 u112 112)⟩,⟨⟨Z1206,(R (R Z6755 u10 10) u74 74),Z1206,Z1206⟩,(R (R Z2379 u102 102) u112 112),Z3578,Z5021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5086,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z6873 u128 128),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2537,Z3661⟩,⟨⟨Z385,(R (R Z5469 u56 56) u100 100),Z385,Z385⟩,⟨Z1510,(R (R (R Z7052 u10 10) u74 74) u128 128),Z1510,Z1510⟩,(R Z2802 u102 102),(R Z3992 u8 8)⟩,⟨⟨(R u80 Z757 80),Z6062,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R Z1737 u38 38),(R (R (R Z7247 u10 10) u74 74) u128 128),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R Z3074 u52 52),(R Z4384 u100 100)⟩,⟨⟨(R u85 (R Z1092 u69 69) 85),Z6454,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,Z2181,Z3322,(R (R Z4789 u8 8) u100 100)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5228 u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u27 Z1365 27),Z6922,(R u27 Z1365 27),(R u27 Z1365 27)⟩,(R u116 Z2582 116),Z3747⟩,⟨⟨(R u91 Z544 91),Z5595,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1536,Z7112,Z1536,Z1536⟩,Z2858,Z4076⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z6126,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u37 Z1880 37),(R (R (R Z7291 u10 10) u74 74) u128 128),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u121 Z3144 121),Z4508⟩,⟨⟨(R u85 Z1124 85),Z6682,(R u85 Z1124 85),(R u85 Z1124 85)⟩,(R u37 Z2281 37),Z3388,Z4909⟩⟩,⟨⟨⟨Z173,(R Z5296 u112 112),Z173,Z173⟩,⟨Z1394,(R Z6981 u128 128),Z1394,Z1394⟩,(R u116 Z2678 116),Z3813⟩,⟨⟨Z618,Z5700,Z618,Z618⟩,⟨(R u27 Z1564 27),(R Z7172 u128 128),(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R u121 Z2940 121),Z4180⟩,⟨⟨Z930,(R (R Z6187 u10 10) u74 74),Z930,Z930⟩,⟨(R u37 Z1974 37),Z7559,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R Z3205 u128 128),(R (R Z4576 u56 56) u100 100)⟩,⟨⟨Z1167,(R (R Z6731 u10 10) u74 74),Z1167,Z1167⟩,Z2335,Z3545,(R Z4984 u112 112)⟩⟩,⟨⟨⟨Z287,Z5357,Z287,Z287⟩,⟨(R u91 Z1428 91),Z7024,(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R u101 Z2734 101),Z3862⟩,⟨⟨(R u80 Z699 80),(R (R Z5961 u10 10) u74 74),(R u80 Z699 80),(R u80 Z699 80)⟩,⟨(R Z1629 u16 16),(R (R Z7213 u10 10) u74 74),(R Z1629 u16 16),(R Z1629 u16 16)⟩,(R u121 Z2975 121),(R Z4288 u112 112)⟩,⟨⟨Z995,(R (R (R Z6230 u10 10) u74 74) u128 128),Z995,Z995⟩,⟨(R u57 Z2067 57),(R Z7795 u128 128),(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z3265,(R Z4667 u112 112)⟩,⟨⟨(R (R Z1226 u8 8) u56 56),(R (R Z6762 u10 10) u74 74),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,Z2389,Z3593,Z5048⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18256 ok18256)
