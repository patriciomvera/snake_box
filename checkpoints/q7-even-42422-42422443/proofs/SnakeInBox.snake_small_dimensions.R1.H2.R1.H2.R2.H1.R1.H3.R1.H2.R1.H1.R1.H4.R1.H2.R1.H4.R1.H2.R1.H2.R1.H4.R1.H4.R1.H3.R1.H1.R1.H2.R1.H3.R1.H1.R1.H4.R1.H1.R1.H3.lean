import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s35051 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195173) (lf 8781343814799604269076) (lf 57349)) (node (lf 88255274414894044227608580) (lf 102266661453876) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 139100906021045) (lf 9372062976718496792620) (lf 139100906021045) (lf 139100906021045)) (node (lf 13282196226605658701896) (lf 129750358917208) (lf 13282196226605658701896) (lf 13282196226605658701896))) (node (node (lf 1400971) (lf 3449251) (lf 8781442897289941483546) (lf 1400971)) (node (lf 8633859947400709554314) (lf 9150296712871999160344) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15369674885) (lf 8486529204579442917448) (lf 15369674885) (lf 15369674885)) (node (lf 13577380161132323242032) (lf 6272613635771236352008) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 84628054252200188107210772) (lf 900806796221415454) (lf 8191201135623248773156) (lf 84628054252200188107210772)) (node (lf 131404458746027) (lf 9150395794262824747036) (lf 131404458746027) (lf 131404458746027)) (node (lf 53332287348821) (lf 98415686041612) (lf 53332287348821) (lf 53332287348821)) (node (lf 17114816731) (lf 8707529812508821061644) (lf 17114816731) (lf 17114816731))) (node (node (lf 18144022454287) (lf 98966247473176) (lf 18144022454287) (lf 18144022454287)) (node (lf 1466535) (lf 9371810772940340330536) (lf 1466535) (lf 1466535)) (node (lf 9371954918371161129118) (lf 84670382014490) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 141304359002353) (lf 1062930883167813646) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 1335443) (lf 3359031) (lf 9445471637450629873684) (lf 1335443)) (node (lf 6641602578041397330052) (lf 117661166649416) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 9298023808194401632412) (lf 8855473078959908634670) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 13429788193594314358828) (lf 1153052358504087662) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 1812127763) (lf 11543863340) (lf 6493992592248802672672) (lf 1812127763)) (node (lf 26941055082509) (lf 8412526029114077249560) (lf 26941055082509) (lf 26941055082509)) (node (lf 1646729) (lf 9150611998930776129622) (lf 1646729) (lf 1646729)) (node (lf 2007219) (lf 6494019600652427411464) (lf 2007219) (lf 2007219))) (node (node (lf 32437673615379) (lf 900814492802809900) (lf 9445525692740786323498) (lf 32437673615379)) (node (lf 11216124826914795126824) (lf 8486511165991677591580) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 66526426767385) (lf 98415686647820) (lf 66526426767385) (lf 66526426767385)) (node (lf 17249050861) (lf 8191075021639542636556) (lf 17249050861) (lf 17249050861))) (node (node (lf 999903581552459926) (lf 117658213859356) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12416622761) (lf 8855464068462118993960) (lf 12416622761) (lf 12416622761)) (node (lf 141302345490593) (lf 1153019921635999776) (lf 141302345490593) (lf 141302345490593)) (node (lf 9482770506747171700960) (lf 846764694902669326) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 11074183301) (lf 3227975) (lf 9445579723841686962196) (lf 11074183301)) (node (lf 15503581351) (lf 136354475212896) (lf 15503581351) (lf 15503581351)) (node (lf 12819226783) (lf 8855301948771138011194) (lf 12819226783) (lf 12819226783)) (node (lf 1957999) (lf 720650709317566472) (lf 1957999) (lf 1957999))) (node (node (lf 99516071190675) (lf 711652313336627224) (lf 8191147090228696973344) (lf 99516071190675)) (node (lf 103915460059277) (lf 9150548914451132366872) (lf 103915460059277) (lf 103915460059277)) (node (lf 131956429406408) (lf 9298276031209849946212) (lf 131956429406408) (lf 131956429406408)) (node (lf 16712114405) (lf 8781496930589865377800) (lf 16712114405) (lf 16712114405))) (node (node (lf 18143888236565) (lf 1008908580441292858) (lf 8191201142220318539824) (lf 18143888236565)) (node (lf 1080961229026328744) (lf 8486313008707584557086) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 15101288605) (lf 98417296834574) (lf 15101288605) (lf 15101288605)) (node (lf 141304358756543) (lf 8707628891700623392780) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 88521357631641) (lf 138549069316126) (lf 88521357631641) (lf 88521357631641)) (node (lf 105016045559963) (lf 6862999537914772619308) (lf 105016045559963) (lf 105016045559963)) (node (lf 15369789605) (lf 98417699913770) (lf 15369789605) (lf 15369789605)) (node (lf 3211529) (lf 93464394285070) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9740205152082650513412) (lf 3539297) (lf 8191075029336124031002) (lf 9740205152082650513412)) (node (lf 792726454291169416) (lf 5829873772398985314328) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 106115691323553) (lf 9371981922920320254016) (lf 106115691323553) (lf 106115691323553)) (node (lf 9372026984762366017742) (lf 666607517547266056) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 5838675991) (lf 837755301926486044) (lf 8781713116566119088160) (lf 5838675991)) (node (lf 8707709976289488486540) (lf 7895963154052764991516) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12544308436063486623764) (lf 1112477078017802248) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2039929) (lf 765688905285615628) (lf 2039929) (lf 2039929))) (node (node (lf 10537361557) (lf 1144031962425442390) (lf 1071960072789884988) (lf 10537361557)) (node (lf 103915996881045) (lf 9150359772062875484200) (lf 103915996881045) (lf 103915996881045)) (node (lf 69825364418591) (lf 140754065293326) (lf 69825364418591) (lf 69825364418591)) (node (lf 70927023743073) (lf 1071933684510818316) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 2617548835) (lf 109962706092076) (lf 2617548835) (lf 2617548835)) (node (lf 68723570860085) (lf 8486403088396713525292) (lf 68723570860085) (lf 68723570860085)) (node (lf 8121098343) (lf 1153019922709741616) (lf 8121098343) (lf 8121098343)) (node (lf 3178773) (lf 122052099637262) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 286727) (lf 3162411) (lf 720657310145576980) (lf 286727)) (node (lf 99517413499043) (lf 105565599039546) (lf 99517413499043) (lf 99517413499043)) (node (lf 106115557138589) (lf 8486340039101441851438) (lf 106115557138589) (lf 106115557138589)) (node (lf 16040960235) (lf 135805658841176) (lf 16040960235) (lf 16040960235))) (node (node (lf 774704907278172292) (lf 3416479) (lf 8707709964190497603610) (lf 774704907278172292)) (node (lf 1417261) (lf 6641602569237720039448) (lf 1417261) (lf 1417261)) (node (lf 125358554284164) (lf 9150620998433449492552) (lf 125358554284164) (lf 125358554284164)) (node (lf 17248952559) (lf 8191075019440519381000) (lf 17248952559) (lf 17248952559))) (node (node (lf 101715631349909) (lf 1035914785042776094) (lf 999889283538681892) (lf 101715631349909)) (node (lf 1071961176731410602) (lf 8855274910680699322396) (lf 1071961176731410602) (lf 1071961176731410602)) (node (lf 66526963769431) (lf 806229005090111500) (lf 66526963769431) (lf 66526963769431)) (node (lf 9372081034554964132026) (lf 6051225687487578062860) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 17044242358287) (lf 117657945423896) (lf 17044242358287) (lf 17044242358287)) (node (lf 2023615) (lf 8486403086197690269736) (lf 2023615) (lf 2023615)) (node (lf 70925010329689) (lf 1112479278651703328) (lf 70925010329689) (lf 70925010329689)) (node (lf 141304358969537) (lf 738675003700232206) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 1409359877) (lf 3359035) (lf 8781415872393642328084) (lf 1409359877)) (node (lf 8412526040113556504708) (lf 136352864600136) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4362592315) (lf 7084387492795500675124) (lf 4362592315) (lf 4362592315)) (node (lf 139104127639781) (lf 5903588682303826657288) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 10403111059) (lf 12886040640) (lf 8707601881097975398432) (lf 10403111059)) (node (lf 59926672416781) (lf 9150449835259330035736) (lf 59926672416781) (lf 59926672416781)) (node (lf 1925339) (lf 9372081014206750490710) (lf 1925339) (lf 1925339)) (node (lf 2056419) (lf 8707628889501600137224) (lf 2056419) (lf 2056419))) (node (node (lf 1270046982634954770) (lf 1116987274916986924) (lf 8781496949281563050026) (lf 1270046982634954770)) (node (lf 97318524526761) (lf 9150611967044938924060) (lf 97318524526761) (lf 97318524526761)) (node (lf 103972048137830297449857048) (lf 1112511163147206668) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 139104664527037) (lf 6272631652368769122316) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 53328528793629) (lf 138548935098396) (lf 53328528793629) (lf 53328528793629)) (node (lf 12953526425) (lf 9150666016837537234984) (lf 12953526425) (lf 12953526425)) (node (lf 17248821409) (lf 846775147242684452) (lf 17248821409) (lf 17248821409)) (node (lf 9482761497348356702400) (lf 1071944679626637326) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 1006706695) (lf 3391829) (lf 1153002877057957908) (lf 1006706695)) (node (lf 3288670245) (lf 136354743648356) (lf 3288670245) (lf 3288670245)) (node (lf 35738221944865) (lf 9298276008120105762874) (lf 35738221944865) (lf 35738221944865)) (node (lf 69826438291503) (lf 846751500762988552) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 99516339658901) (lf 900803497686532120) (lf 846764696781946912) (lf 99516339658901)) (node (lf 97318390243469) (lf 9372026936926361485336) (lf 97318390243469) (lf 97318390243469)) (node (lf 16107962568) (lf 9372081023002843512934) (lf 16107962568) (lf 16107962568)) (node (lf 16980549845) (lf 1071931485487562760) (lf 16980549845) (lf 16980549845))) (node (node (lf 33537051025429) (lf 963875882702389312) (lf 999895880608448560) (lf 33537051025429)) (node (lf 434227) (lf 8265105202209998159902) (lf 434227) (lf 434227)) (node (lf 15101239453) (lf 103366105989134) (lf 15101239453) (lf 15101239453)) (node (lf 9445881521099734106302) (lf 792710506137124876) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 123705863954585) (lf 98967321215016) (lf 123705863954585) (lf 123705863954585)) (node (lf 105015911211163) (lf 8486313016404165951532) (lf 105015911211163) (lf 105015911211163)) (node (lf 16443547813) (lf 1071955129014272042) (lf 16443547813) (lf 16443547813)) (node (lf 3326217) (lf 1153014971685486606) (lf 3326217) (lf 3326217)))) (node (node (node (lf 92919001325703) (lf 3195245) (lf 6493992588950267789338) (lf 92919001325703)) (node (lf 1400875) (lf 7895909108658213191704) (lf 1400875) (lf 1400875)) (node (lf 141300197728417) (lf 9298276011418640646208) (lf 141300197728417) (lf 141300197728417)) (node (lf 9372026984762097385646) (lf 9445399573259522048008) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 14429659287) (lf 963856091493089308) (lf 6936741473815424745508) (lf 14429659287)) (node (lf 26941189349391) (lf 9150341751067296202780) (lf 26941189349391) (lf 26941189349391)) (node (lf 2007253) (lf 1112485874110955528) (lf 2007253) (lf 2007253)) (node (lf 1153058410315284664) (lf 999876089398542348) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 88521223348365) (lf 1144037459983581280) (lf 9445732868219250393148) (lf 88521223348365)) (node (lf 6936804533563976614036) (lf 8264925063722461151272) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12913288357932668993566) (lf 135799618863124) (lf 12913288357932668993566) (lf 12913288357932668993566)) (node (lf 70926889590881) (lf 9445732841830971326476) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 11476967587) (lf 136350985551916) (lf 11476967587) (lf 11476967587)) (node (lf 35738221977645) (lf 9150539918246993887276) (lf 35738221977645) (lf 35738221977645)) (node (lf 8121016361) (lf 999902483382517820) (lf 8121016361) (lf 8121016361)) (node (lf 3293461) (lf 1062971565098647566) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1138821) (lf 3326251) (lf 9445453623052120358932) (lf 1138821)) (node (lf 95119098552453) (lf 138550948364346) (lf 95119098552453) (lf 95119098552453)) (node (lf 139101174472861) (lf 9298023799943902789678) (lf 139101174472861) (lf 139101174472861)) (node (lf 16040943843) (lf 1062971569863491678) (lf 16040943843) (lf 16040943843))) (node (node (lf 774704907278172292) (lf 3408255) (lf 1062934181703254042) (lf 774704907278172292)) (node (lf 59926672416811) (lf 8264916047727113371672) (lf 59926672416811) (lf 59926672416811)) (node (lf 179226167279622) (lf 8855401042256591503444) (lf 179226167279622) (lf 179226167279622)) (node (lf 141303419347121) (lf 6272631650169745866760) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 720660063086346376) (lf 1144001176099864606) (lf 8707863092075386617892) (lf 720660063086346376)) (node (lf 35737416622125) (lf 9371810766343270563868) (lf 35737416622125) (lf 35737416622125)) (node (lf 66526426882073) (lf 806234502648332300) (lf 66526426882073) (lf 66526426882073)) (node (lf 14020102025499227619388) (lf 8191048000041778364428) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 105014166282395) (lf 131951596797976) (lf 105014166282395) (lf 105014166282395)) (node (lf 9076653869361316282518) (lf 7896161319033439420456) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 12987084341976450662432) (lf 1112485875721568288) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 141304224751809) (lf 84668301131790) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 2483200005) (lf 3350935) (lf 8191147083631627206676) (lf 2483200005)) (node (lf 6912598055) (lf 126458199326806) (lf 6912598055) (lf 6912598055)) (node (lf 4228243487) (lf 8486367063997741006900) (lf 4228243487) (lf 4228243487)) (node (lf 132507057823917) (lf 6936606350433440595976) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1220629) (lf 15033524320) (lf 6936741471616401489952) (lf 1220629)) (node (lf 59927477723149) (lf 8486403077401597247512) (lf 59927477723149) (lf 59927477723149)) (node (lf 892941) (lf 9298240000213807661152) (lf 892941) (lf 892941)) (node (lf 1859763) (lf 792708307113869320) (lf 1859763) (lf 1859763))) (node (node (lf 120409073885339) (lf 837765197531136046) (lf 1071950177185234986) (lf 120409073885339)) (node (lf 132503030849705) (lf 9298239962830412316700) (lf 132503030849705) (lf 132503030849705)) (node (lf 1794203) (lf 1112519959240359948) (lf 1794203) (lf 1794203)) (node (lf 2089087) (lf 8191093036038052151308) (lf 2089087) (lf 2089087))) (node (node (lf 35736342732825) (lf 98966650126366) (lf 35736342732825) (lf 35736342732825)) (node (lf 16711622809) (lf 7084333445201925619756) (lf 16711622809) (lf 16711622809)) (node (lf 15772475619) (lf 135800692604964) (lf 15772475619) (lf 15772475619)) (node (lf 3219847) (lf 846766893925957646) (lf 3219847) (lf 3219847)))) (node (node (node (lf 122887) (lf 3277145) (lf 8781713109969049321492) (lf 122887)) (node (lf 92919941079177) (lf 138553901154406) (lf 92919941079177) (lf 92919941079177)) (node (lf 96716463925156082222497824) (lf 9371846814931498893376) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 13503584177088541540398) (lf 1071931485486956552) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 117110136348821) (lf 1035911486507892760) (lf 9445579730438756728864) (lf 117110136348821)) (node (lf 130304007577741) (lf 8264852999531353325596) (lf 130304007577741) (lf 130304007577741)) (node (lf 14295916691) (lf 9372081032898448162936) (lf 14295916691) (lf 14295916691)) (node (lf 16443416757) (lf 9445732839631948070920) (lf 16443416757) (lf 16443416757))) (node (node (lf 33537319477261) (lf 1135012668542779456) (lf 8707863098672456384560) (lf 33537319477261)) (node (lf 1466531) (lf 8855446048566051340318) (lf 1466531) (lf 1466531)) (node (lf 123159933780124) (lf 16576610318) (lf 123159933780124) (lf 123159933780124)) (node (lf 2105473) (lf 9445525676248111906828) (lf 2105473) (lf 2105473))) (node (node (lf 123708011454621) (lf 123156577386536) (lf 123708011454621) (lf 123708011454621)) (node (lf 9224218816401005428890) (lf 8855274919476792344620) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 135255904018658) (lf 98418102566960) (lf 135255904018658) (lf 135255904018658)) (node (lf 3260685) (lf 1062946276330831886) (lf 3260685) (lf 3260685)))) (node (node (node (lf 756688309476966532) (lf 3285391) (lf 8707601877799440515098) (lf 756688309476966532)) (node (lf 1342097980676988962) (lf 6420178589958019465240) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 9445602264933595545776) (lf 8486466154184659615816) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 62129856946225) (lf 6493947543058389352456) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 14429708439) (lf 1116978478823964700) (lf 8781415881189735350308) (lf 14429708439)) (node (lf 61026049810447) (lf 8264916049926136627228) (lf 61026049810447) (lf 61026049810447)) (node (lf 1761367) (lf 1062924286098300936) (lf 1761367) (lf 1761367)) (node (lf 8523849851) (lf 5682263784414951669772) (lf 8523849851) (lf 8523849851))) (node (node (lf 10805813389) (lf 1135043454868357240) (lf 1062971565098647640) (lf 10805813389)) (node (lf 9002857884217955877012) (lf 9150368779262130241576) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123710025162911) (lf 806232304564568090) (lf 123710025162911) (lf 123710025162911)) (node (lf 70926889394241) (lf 693635708220506126) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 8338730055520019054755) (lf 105564793733166) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 68723570810925) (lf 8855446056262632734764) (lf 68723570810925) (lf 68723570810925)) (node (lf 7584129065) (lf 1071960077420576828) (lf 7584129065) (lf 7584129065)) (node (lf 3244315) (lf 1153051255569743886) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 1204359) (lf 3244337) (lf 738671708655091732) (lf 1204359)) (node (lf 125905424130181) (lf 131954281152576) (lf 125905424130181) (lf 125905424130181)) (node (lf 139100905906333) (lf 8486403089496225153070) (lf 139100905906333) (lf 139100905906333)) (node (lf 16846250155) (lf 1153057309192093790) (lf 16846250155) (lf 16846250155))) (node (node (lf 148437157003279) (lf 10201686040) (lf 8781650062872800903194) (lf 148437157003279)) (node (lf 33538124898317) (lf 9297933715856727310360) (lf 33538124898317) (lf 33538124898317)) (node (lf 729161) (lf 9150621005030519259220) (lf 729161) (lf 729161)) (node (lf 111830139851395718072385586) (lf 8191093033839028895752) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 828750302635262088) (lf 1116985075893731368) (lf 6936768498711723900970) (lf 828750302635262088)) (node (lf 62126769446957) (lf 8486457122796149047324) (lf 62126769446957) (lf 62126769446957)) (node (lf 66526426865689) (lf 1112485874379390988) (lf 66526426865689) (lf 66526426865689)) (node (lf 139105067180221) (lf 6051252709085342334988) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 855771900802187414) (lf 92369446043676) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 3825541145) (lf 9150548923247225389096) (lf 3825541145) (lf 3825541145)) (node (lf 17248821471) (lf 1112511164489383968) (lf 17248821471) (lf 17248821471)) (node (lf 141303956250849) (lf 1153006175592333326) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 1122437) (lf 3522881) (lf 846758099712180244) (lf 1122437)) (node (lf 15503532199) (lf 139652339056726) (lf 15503532199) (lf 15503532199)) (node (lf 17114341567) (lf 9298167918430513791028) (lf 17114341567) (lf 17114341567)) (node (lf 1080994218402152620) (lf 8781280757807751200776) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 83418980840616371656237074) (lf 16644137080) (lf 8781415878990712094752) (lf 83418980840616371656237074)) (node (lf 130304007577771) (lf 9150539907251877609496) (lf 130304007577771) (lf 130304007577771)) (node (lf 15101190345) (lf 9372081019704308629600) (lf 15101190345) (lf 15101190345)) (node (lf 8121131093) (lf 9445525674049088651272) (lf 8121131093) (lf 8121131093))) (node (node (lf 8043618172539944263818) (lf 1080959577409585198) (lf 9445732858323645743146) (lf 8043618172539944263818)) (node (lf 132504104607917) (lf 9372080982320913285148) (lf 132504104607917) (lf 132504104607917)) (node (lf 14698569883) (lf 98416625664014) (lf 14698569883) (lf 14698569883)) (node (lf 115457138711704186634616894) (lf 6494019602851450667020) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 10625756950164884652056) (lf 117658348077086) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 67624059232283) (lf 8855220876281263800364) (lf 67624059232283) (lf 67624059232283)) (node (lf 1876069) (lf 1153019921904435236) (lf 1876069) (lf 1876069)) (node (lf 3318163) (lf 1071946878649925646) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1122313) (lf 3318163) (lf 6272613645666841002010) (lf 1122313)) (node (lf 101716168319113) (lf 139654083887216) (lf 101716168319113) (lf 101716168319113)) (node (lf 96718788228421268019740704) (lf 8855446067257749012544) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 140203907735783) (lf 6051198663690790535176) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 7822230218758660702340) (lf 711654512359882780) (lf 1153009474127724576) (lf 7822230218758660702340)) (node (lf 130304812884109) (lf 6420223628153316507676) (lf 130304812884109) (lf 130304812884109)) (node (lf 981902380739747986) (lf 135798812950536) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 2040055) (lf 666609712007069708) (lf 2040055) (lf 2040055))) (node (node (lf 103914654638235) (lf 1008922874092453972) (lf 9445795912016963928112) (lf 103914654638235)) (node (lf 93091568025198314593337364) (lf 8264916056523206393896) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1826911) (lf 135805524606990) (lf 1826911) (lf 1826911)) (node (lf 70927023841345) (lf 8781496932788888633356) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 1008911880453079196) (lf 136350717116456) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 35738222026797) (lf 8855301941074556616748) (lf 35738222026797) (lf 35738222026797)) (node (lf 7584145509) (lf 1062947930162167856) (lf 7584145509) (lf 7584145509)) (node (lf 3244303) (lf 999902477677985806) (lf 3244303) (lf 3244303)))) (node (node (node (lf 900812294652502150) (lf 3391859) (lf 6936768489915630878746) (lf 900812294652502150)) (node (lf 102815948431523) (lf 7822131139562495524888) (lf 102815948431523) (lf 102815948431523)) (node (lf 9445602263833815416992) (lf 8855446071655795523656) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 8657969261) (lf 8707556831907562078216) (lf 8657969261) (lf 8657969261))) (node (node (lf 48930482233365) (lf 783713205909569566) (lf 8707655926492527198244) (lf 48930482233365)) (node (lf 131403519221931) (lf 7379508363183486566428) (lf 131403519221931) (lf 131403519221931)) (node (lf 135254830145746) (lf 1071955126732570632) (lf 135254830145746) (lf 135254830145746)) (node (lf 16980599019) (lf 6493920523659648335884) (lf 16980599019) (lf 16980599019))) (node (node (lf 12684861589) (lf 86871619387416) (lf 1153052355081388120) (lf 12684861589)) (node (lf 1515687) (lf 7379508369780556333096) (lf 1515687) (lf 1515687)) (node (lf 140202699579551) (lf 806241100657721370) (lf 140202699579551) (lf 140202699579551)) (node (lf 70926084087873) (lf 792714901499052046) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 88253503491431971867082756) (lf 126455514972206) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 106115557187741) (lf 9150620983040286703660) (lf 106115557187741) (lf 106115557187741)) (node (lf 8121098313) (lf 122057803939928) (lf 8121098313) (lf 8121098313)) (node (lf 3178785) (lf 6936669407425293664276) (lf 3178785) (lf 3178785)))))) (node (node (node (node (node (lf 155653) (lf 3227941) (lf 6051252713483388846100) (lf 155653)) (node (lf 95119098552483) (lf 105565196386356) (lf 95119098552483) (lf 95119098552483)) (node (lf 139100906021037) (lf 7084360467899201519662) (lf 139100906021037) (lf 139100906021037)) (node (lf 13282160192310947151912) (lf 135805524607064) (lf 13282160192310947151912) (lf 13282160192310947151912))) (node (node (lf 1155085) (lf 3187075) (lf 9445525683944693301274) (lf 1155085)) (node (lf 8633913991695816810634) (lf 7084306412609045069848) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 15302557896) (lf 8855464086054305038408) (lf 15302557896) (lf 15302557896)) (node (lf 141303419363565) (lf 6493974564656153624584) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 84122774184073) (lf 963857191004717086) (lf 8707709969688055742500) (lf 84122774184073)) (node (lf 855780697969082534) (lf 9297969746852769595420) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 66526426882133) (lf 135799081385996) (lf 66526426882133) (lf 66526426882133)) (node (lf 17114816699) (lf 8781316788803793485836) (lf 17114816699) (lf 17114816699))) (node (node (lf 52229017165851) (lf 105563317338136) (lf 52229017165851) (lf 52229017165851)) (node (lf 1466519) (lf 7896107275837910876200) (lf 1466519) (lf 1466519)) (node (lf 9371954918370892693662) (lf 135800021516314) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 141304359002337) (lf 1071938082556772366) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 729663413244969092) (lf 3408183) (lf 6494019607249497178132) (lf 729663413244969092)) (node (lf 8412526040113757855906) (lf 123158724870216) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 9298010295745849426076) (lf 9150620984139798331438) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 132507057873125) (lf 630578715562180616) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 10134659219) (lf 11678081070) (lf 6936714450018637217824) (lf 10134659219)) (node (lf 59926672416805) (lf 8486313005409049673752) (lf 59926672416805) (lf 59926672416805)) (node (lf 1794255) (lf 8855473100950141190230) (lf 1794255) (lf 1794255)) (node (lf 2056439) (lf 6936741458422261956616) (lf 2056439) (lf 2056439))) (node (node (lf 10404224882845128286226) (lf 954857688331354156) (lf 846770194340085802) (lf 10404224882845128286226)) (node (lf 11216124835161333678124) (lf 9150593952646429409308) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 103972048137830297584173128) (lf 76973800620044) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 141304224653501) (lf 8707583855704349605900) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1318945) (lf 123155772080156) (lf 1318945) (lf 1318945)) (node (lf 12416622745) (lf 9150611973642008690728) (lf 12416622745) (lf 12416622745)) (node (lf 2105569) (lf 1153057305031344160) (lf 2105569) (lf 2105569)) (node (lf 9482770506747171569856) (lf 87966836064270) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 1220741) (lf 3260743) (lf 999880487445659668) (lf 1220741)) (node (lf 15503515783) (lf 138553498501216) (lf 15503515783) (lf 15503515783)) (node (lf 17114325167) (lf 9298023806540972556346) (lf 17114325167) (lf 17114325167)) (node (lf 69826572574823) (lf 738665108095483912) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 117108257235091) (lf 774702708119928856) (lf 8707655924293503942688) (lf 117108257235091)) (node (lf 130304812884139) (lf 8855446045267516456984) (lf 130304812884139) (lf 130304812884139)) (node (lf 15034073288) (lf 9150666050922397696102) (lf 15034073288) (lf 15034073288)) (node (lf 16712114389) (lf 9445579717244617195528) (lf 16712114389) (lf 16712114389))) (node (node (lf 18143888236557) (lf 1080966174479351866) (lf 8707709976285125509168) (lf 18143888236557)) (node (lf 1080969475564880044) (lf 8264979101420431556638) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 16980336853) (lf 98417699536910) (lf 16980336853) (lf 16980336853)) (node (lf 140204578824415) (lf 8781415867995595816972) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 106113677910173) (lf 139648580960286) (lf 106113677910173) (lf 106113677910173)) (node (lf 103916399583387) (lf 7084360466799689891884) (lf 103916399583387) (lf 103916399583387)) (node (lf 16443613413) (lf 93466475036714) (lf 16443613413) (lf 16443613413)) (node (lf 3227913) (lf 999892582073188366) (lf 3227913) (lf 3227913)))) (node (node (node (lf 79791760605869319544422404) (lf 3178857) (lf 8707583863400931000346) (lf 79791760605869319544422404)) (node (lf 828755251310133384) (lf 6198808653873847435288) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 106115557171377) (lf 9150666030031676768320) (lf 106115557171377) (lf 106115557171377)) (node (lf 9372026984762366017710) (lf 8191020976244990836744) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10268893331) (lf 864776899690758172) (lf 9445795903220870905888) (lf 10268893331)) (node (lf 8707709974640019669132) (lf 8264898035527627112476) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1745107) (lf 806234502379896840) (lf 1745107) (lf 1745107)) (node (lf 8658034777) (lf 792710503452491788) (lf 8658034777) (lf 8658034777))) (node (node (lf 103914386186381) (lf 1080987065200279648) (lf 1153024867290513468) (lf 103914386186381)) (node (lf 134702859460773) (lf 9371720700947792756776) (lf 134702859460773) (lf 134702859460773)) (node (lf 1576329145255452758) (lf 806237801720135700) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 70927023743041) (lf 1152998479011446796) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 2885984291) (lf 117659287601196) (lf 2885984291) (lf 2885984291)) (node (lf 33539064438813) (lf 8855337969871575646252) (lf 33539064438813) (lf 33539064438813)) (node (lf 7584145481) (lf 1153018270221000752) (lf 7584145481) (lf 7584145481)) (node (lf 3195157) (lf 129749620555790) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 286739) (lf 3195179) (lf 8191075026037589147668) (lf 286739)) (node (lf 125905692565667) (lf 123157785346106) (lf 125905692565667) (lf 125905692565667)) (node (lf 139101174472885) (lf 8486367060699206123566) (lf 139101174472885) (lf 139101174472885)) (node (lf 15906726115) (lf 140746079010867) (lf 15906726115) (lf 15906726115))) (node (node (lf 85771370446980) (lf 3539325) (lf 8781496940485470027802) (lf 85771370446980)) (node (lf 26941055131685) (lf 6862963498122637312024) (lf 26941055131685) (lf 26941055131685)) (node (lf 15302557828) (lf 9150666034429723279432) (lf 15302557828) (lf 15302557828)) (node (lf 141303419363505) (lf 8707583853505326350344) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 101715094446217) (lf 1080950781316562974) (lf 1062939679261392932) (lf 101715094446217)) (node (lf 1071961176731410598) (lf 9150422815860589019164) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 53332287348761) (lf 1112473779751305228) (lf 53332287348761) (lf 53332287348761)) (node (lf 2072701) (lf 6272586616372495335436) (lf 2072701) (lf 2072701))) (node (node (lf 34636696870927) (lf 123155503644696) (lf 34636696870927) (lf 34636696870927)) (node (lf 1368215) (lf 8855337967672552390696) (lf 1368215) (lf 1368215)) (node (lf 53332690018337) (lf 806237802525442080) (lf 53332690018337) (lf 53332690018337)) (node (lf 141304358904033) (lf 765696601867108366) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 2483101701) (lf 3391803) (lf 9445498659048394145812) (lf 2483101701)) (node (lf 8412526040113757855876) (lf 138551887888456) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 4362592303) (lf 8855274923874838855732) (lf 4362592303) (lf 4362592303)) (node (lf 130307900350637) (lf 6051162634893771505672) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 14161207443) (lf 13422911560) (lf 8781388857392947822624) (lf 14161207443)) (node (lf 33538124849165) (lf 9298023787849274884120) (lf 33538124849165) (lf 33538124849165)) (node (lf 1794187) (lf 8855473106447699329120) (lf 1794187) (lf 1794187)) (node (lf 2056403) (lf 8781415865796572561416) (lf 2056403) (lf 2056403))) (node (node (lf 1270046982769172498) (lf 1135001673426501676) (lf 9445579735936314867754) (lf 1270046982769172498)) (node (lf 106114751783085) (lf 8855473069064303984668) (lf 106114751783085) (lf 106114751783085)) (node (lf 1827035) (lf 1062947927746248716) (lf 1827035) (lf 1827035)) (node (lf 16980549821) (lf 6493992581253686394892) (lf 16980549821) (lf 16980549821))) (node (node (lf 35736342749209) (lf 92369580261406) (lf 35736342749209) (lf 35736342749209)) (node (lf 16711688377) (lf 9372026945722454507560) (lf 16711688377) (lf 16711688377)) (node (lf 15504023779) (lf 90165859475492) (lf 15504023779) (lf 15504023779)) (node (lf 3162371) (lf 1153009474127265806) (lf 3162371) (lf 3162371)))) (node (node (node (lf 73735) (lf 3408215) (lf 8707863083279293595668) (lf 73735)) (node (lf 2751766537) (lf 139653278580836) (lf 2751766537) (lf 2751766537)) (node (lf 70922862567473) (lf 7896107289032050409536) (lf 70922862567473) (lf 70922862567473)) (node (lf 1648386740367253606) (lf 74772696383496) (lf 1648386740367253606) (lf 1648386740367253606))) (node (node (lf 117108525703317) (lf 954846693215076376) (lf 8191201133424225517600) (lf 117108525703317)) (node (lf 130304007577765) (lf 6862900449926877265948) (lf 130304007577765) (lf 130304007577765)) (node (lf 5839167571) (lf 9298276037806919712880) (lf 5839167571) (lf 5839167571)) (node (lf 16980549813) (lf 1152996279988191240) (lf 16980549813) (lf 16980549813))) (node (node (lf 33537051025421) (lf 1008911878976176192) (lf 1062946276331159600) (lf 33537051025421)) (node (lf 483379) (lf 8486466131094915432478) (lf 483379) (lf 483379)) (node (lf 16980385949) (lf 5905997838) (lf 16980385949) (lf 16980385949)) (node (lf 9445881521099733975230) (lf 8191147079233580695564) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 123708011454623) (lf 102265856147496) (lf 123708011454623) (lf 123708011454623)) (node (lf 7010609527555859234970) (lf 9297969755648862617644) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1099008066820260004) (lf 1153019922307088426) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3178765) (lf 846773490995822606) (lf 3178765) (lf 3178765)))) (node (node (node (lf 110511187370119) (lf 3342701) (lf 6936714446720102334490) (lf 110511187370119)) (node (lf 25841543503907) (lf 8264843990133075312664) (lf 25841543503907) (lf 25841543503907)) (node (lf 106115288670369) (lf 9372062987713613070400) (lf 106115288670369) (lf 106115288670369)) (node (lf 9372022478413690945710) (lf 5903651732698609958920) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10671546515) (lf 1008892087766876188) (lf 765702102512386084) (lf 10671546515)) (node (lf 61026184060971) (lf 9297915703657241051164) (lf 61026184060971) (lf 61026184060971)) (node (lf 1745045) (lf 846775145363636232) (lf 1745045) (lf 1745045)) (node (lf 1153058410315284664) (lf 1062926485121253388) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 103914654638229) (lf 1117024658312331376) (lf 8781713131959281877052) (lf 103914654638229)) (node (lf 9002857885867424759972) (lf 8412499016312405999656) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 140202833862875) (lf 1062947928283119636) (lf 140202833862875) (lf 140202833862875)) (node (lf 70926889590849) (lf 8781713105571002810380) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 15235063971) (lf 138550008840236) (lf 15235063971) (lf 15235063971)) (node (lf 68723839311925) (lf 8265105209906579554348) (lf 68723839311925) (lf 68723839311925)) (node (lf 6912811049) (lf 1112511166368432188) (lf 6912811049) (lf 6912811049)) (node (lf 3375385) (lf 1071978764487606286) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1204357) (lf 3440943) (lf 6272631656766815633428) (lf 1204357)) (node (lf 125905692598437) (lf 117660629778496) (lf 125905692598437) (lf 125905692598437)) (node (lf 103915996946589) (lf 7896107279136445759534) (lf 103915996946589) (lf 103915996946589)) (node (lf 16846282987) (lf 1112518865231642718) (lf 16846282987) (lf 16846282987))) (node (node (lf 1215997190170861574) (lf 3539327) (lf 1071941381092212762) (lf 1215997190170861574)) (node (lf 33538124898341) (lf 8486276976612030644248) (lf 33538124898341) (lf 33538124898341)) (node (lf 179227241021446) (lf 9150548947436481200212) (lf 179227241021446) (lf 179227241021446)) (node (lf 16175177905) (lf 6493992579054663139336) (lf 16175177905) (lf 16175177905))) (node (node (lf 828750302635278484) (lf 774711504212951080) (lf 8781650068370359042084) (lf 828750302635278484)) (node (lf 35737416622121) (lf 7896107269240841109532) (lf 35737416622121) (lf 35737416622121)) (node (lf 66526963769429) (lf 806237801183264780) (lf 66526963769429) (lf 66526963769429)) (node (lf 14020102025498824900668) (lf 8707556834106585333772) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 122606352326811) (lf 136349643374616) (lf 122606352326811) (lf 122606352326811)) (node (lf 4362543157) (lf 8265096200508301541416) (lf 4362543157) (lf 4362543157)) (node (lf 12987084341976450662432) (lf 87966836219936) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 141304224686305) (lf 999883785980035086) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 9463472261) (lf 3375425) (lf 8707655917696434176020) (lf 9463472261)) (node (lf 11342766243) (lf 131955757547606) (lf 11342766243) (lf 11342766243)) (node (lf 12953575611) (lf 8855301945472603127860) (lf 12953575611) (lf 12953575611)) (node (lf 139104396091565) (lf 630578720528236552) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 29139004497941) (lf 15301959780) (lf 765699903489130528) (lf 29139004497941)) (node (lf 97318390292645) (lf 9150485864056349065240) (lf 97318390292645) (lf 97318390292645)) (node (lf 1827023) (lf 9372026976508780085344) (lf 1827023) (lf 1827023)) (node (lf 1728691) (lf 8191147077034557440008) (lf 1728691) (lf 1728691))) (node (node (lf 120409073901723) (lf 864786795295408174) (lf 1153014971685863466) (lf 120409073901723)) (node (lf 132504104607919) (lf 9372026939125384740892) (lf 132504104607919) (lf 132504104607919)) (node (lf 14967070931) (lf 1153019920293822476) (lf 14967070931) (lf 14967070931)) (node (lf 70927023726687) (lf 8707601870102859120652) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 53330676293661) (lf 102265185058846) (lf 53330676293661) (lf 53330676293661)) (node (lf 1531963) (lf 7379481350381815316524) (lf 1531963) (lf 1531963)) (node (lf 15504007331) (lf 999897534573559844) (lf 15504007331) (lf 15504007331)) (node (lf 3227907) (lf 90165859352590) (lf 3227907) (lf 3227907)))) (node (node (node (lf 10134560903) (lf 3211615) (lf 9445795896623801139220) (lf 10134560903)) (node (lf 97318121824393) (lf 139653412798566) (lf 97318121824393) (lf 97318121824393)) (node (lf 96718788228421268288241712) (lf 8265105220901695832128) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1648386740300070958) (lf 1152996279987585032) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 6641530511650192507012) (lf 1080947482781679640) (lf 999887084515426336) (lf 6641530511650192507012)) (node (lf 103915460010125) (lf 8486213928416270598172) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698602707) (lf 806221308240166920) (lf 14698602707) (lf 14698602707)) (node (lf 991351) (lf 8781713103371979554824) (lf 991351) (lf 991351))) (node (node (lf 33537050976269) (lf 1144019867797536832) (lf 8781650074967428808752) (lf 33537050976269)) (node (lf 1466515) (lf 9150593953745941037086) (lf 1466515) (lf 1466515)) (node (lf 138553499271324) (lf 122057803939854) (lf 138553499271324) (lf 138553499271324)) (node (lf 70927023841401) (lf 846753701665669132) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 123708011454617) (lf 125355600674856) (lf 123708011454617) (lf 123708011454617)) (node (lf 9224227823600260169882) (lf 9297996777246626889772) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1108016365720846502) (lf 135801497911344) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3293453) (lf 1071953475719790606) (lf 3293453) (lf 3293453)))) (node (node (node (lf 900803497552822404) (lf 3309935) (lf 6936741468317866606618) (lf 900803497552822404)) (node (lf 1342104577880981547) (lf 6641539518842936737816) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 9445602264933595545760) (lf 8855401035659521736776) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 8657969263) (lf 6936669400828223897608) (lf 8657969263) (lf 8657969263))) (node (node (lf 14429642887) (lf 1134992877333479452) (lf 6936768495413189017636) (lf 14429642887)) (node (lf 91277957943850287122169894) (lf 9150359765465805717532) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 6376071255) (lf 1062947927477813256) (lf 6376071255) (lf 6376071255)) (node (lf 8389615675) (lf 5903624713299868942348) (lf 8389615675) (lf 8389615675))) (node (node (lf 12684894365) (lf 1144050654123114616) (lf 1071978764487606360) (lf 12684894365)) (node (lf 93696104730989123072213014) (lf 9297942731852075089960) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 140202833862863) (lf 1112477079225761818) (lf 140202833862863) (lf 140202833862863)) (node (lf 70926621089889) (lf 720657306387382286) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 1351717) (lf 109962840309806) (lf 1351717) (lf 1351717)) (node (lf 95509714830349899516968988) (lf 9150593961442522431532) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 8121000009) (lf 1153024870713393212) (lf 8121000009) (lf 8121000009)) (node (lf 3277083) (lf 1153052355081388046) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 1335431) (lf 3309873) (lf 8191093040436098662420) (lf 1335431)) (node (lf 99517413499013) (lf 136352327729216) (lf 99517413499013) (lf 99517413499013)) (node (lf 7084401006900703232156) (lf 9150485876150976970798) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 9224444023324234498218) (lf 1071986465699643500) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 1215997190170861574) (lf 10470121500) (lf 8781713113267584204826) (lf 1215997190170861574)) (node (lf 59927477723179) (lf 9371720692151699734552) (lf 59927477723179) (lf 59927477723179)) (node (lf 5973286921) (lf 8855446079352376918102) (lf 5973286921) (lf 5973286921)) (node (lf 2023669) (lf 8707601867903835865096) (lf 2023669) (lf 2023669))) (node (node (lf 1269787) (lf 783720902490964012) (lf 792726998811541546) (lf 1269787)) (node (lf 62126769446953) (lf 9150539909450900865052) (lf 62126769446953) (lf 62126769446953)) (node (lf 66526963769417) (lf 846775145632071692) (lf 66526963769417) (lf 66526963769417)) (node (lf 16980598973) (lf 6272613637970259607564) (lf 16980598973) (lf 16980598973))) (node (node (lf 999887088878043286) (lf 94568469331996) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 8120639529) (lf 9150593959243499175976) (lf 8120639529) (lf 8120639529)) (node (lf 15101321377) (lf 1062947929088426016) (lf 15101321377) (lf 15101321377)) (node (lf 141303956250817) (lf 738678302235164686) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 10000375941) (lf 3547567) (lf 8191201126827155750932) (lf 10000375941)) (node (lf 11745419427) (lf 125359358771296) (lf 11745419427) (lf 11745419427)) (node (lf 12819325103) (lf 9371954894725486215220) (lf 12819325103) (lf 12819325103)) (node (lf 1135039063399415980) (lf 9445363544462503018504) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 83418980840614172431630340) (lf 16912572540) (lf 9445498665645463912480) (lf 83418980840614172431630340)) (node (lf 103915460059301) (lf 8265105198911463276568) (lf 103915460059301) (lf 103915460059301)) (node (lf 16174932169) (lf 8855473108646722584676) (lf 16174932169) (lf 16174932169)) (node (lf 8389566549) (lf 846751502642413576) (lf 8389566549) (lf 8389566549))) (node (node (lf 8043618171440365453450) (lf 1116988374428614702) (lf 9445795908718429044778) (lf 8043618171440365453450)) (node (lf 132504104607913) (lf 7895981169550786134046) (lf 132504104607913) (lf 132504104607913)) (node (lf 16846119067) (lf 135800021008398) (lf 16846119067) (lf 16846119067)) (node (lf 141304358985951) (lf 6936741460621285212172) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 10625756967207516225564) (lf 123155906297886) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 67623924883483) (lf 9150368781461153497132) (lf 67623924883483) (lf 67623924883483)) (node (lf 7315693605) (lf 806241101731463210) (lf 7315693605) (lf 7315693605)) (node (lf 3326211) (lf 1153011673150554126) (lf 3326211) (lf 3326211)))) (node (node (node (lf 40134926082057) (lf 3342687) (lf 6493974574551758274586) (lf 40134926082057)) (node (lf 101716705222793) (lf 138555109113976) (lf 101716705222793) (lf 101716705222793)) (node (lf 96718788228420168508112928) (lf 9150593972437638709312) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 132507192058031) (lf 6272559592575707807752) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 7822230220957683957892) (lf 756690508633669660) (lf 8707863089876363362336) (lf 7822230220957683957892)) (node (lf 6936768500368374268044) (lf 6862945485923151052828) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1744981) (lf 1112470480947937288) (lf 1744981) (lf 1744981)) (node (lf 2089207) (lf 693631310173945868) (lf 2089207) (lf 2089207))) (node (node (lf 10805813403) (lf 1008923973604081750) (lf 9445804919216218685488) (lf 10805813403)) (node (lf 103916265447589) (lf 8412490009113151242280) (lf 103916265447589) (lf 103916265447589)) (node (lf 69825498701911) (lf 130853897093134) (lf 69825498701911) (lf 69825498701911)) (node (lf 70927023808625) (lf 9445579719443640451084) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 1008911880453079192) (lf 138549740404776) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 68723839311931) (lf 9150449846254446313516) (lf 68723839311931) (lf 68723839311931)) (node (lf 8121016421) (lf 1112518862144634928) (lf 8121016421) (lf 8121016421)) (node (lf 3260687) (lf 1062952873400696846) (lf 3260687) (lf 3260687)))) (node (node (node (lf 900812294652502148) (lf 3252619) (lf 792718202718519322) (lf 900812294652502148)) (node (lf 129205167055019) (lf 7895918115857467949080) (lf 129205167055019) (lf 129205167055019)) (node (lf 15369674953) (lf 9150593976835685220424) (lf 15369674953) (lf 15369674953)) (node (lf 7584194609) (lf 8781343808202534502408) (lf 7584194609) (lf 7584194609))) (node (node (lf 48929945329673) (lf 810734803673841694) (lf 8781442902787499622436) (lf 48929945329673)) (node (lf 131403519221927) (lf 7896017197248293535772) (lf 131403519221927) (lf 131403519221927)) (node (lf 1108007568553951382) (lf 1112519958971924488) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980599003) (lf 6936642381429482881036) (lf 16980599003) (lf 16980599003))) (node (node (lf 12684861581) (lf 92369177608216) (lf 8781713150650979549278) (lf 12684861581)) (node (lf 1515671) (lf 7379535391378320605224) (lf 1515671) (lf 1515671)) (node (lf 9371954918371161194702) (lf 1112485875318915098) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 116061638510494949099438144) (lf 846758097832804366) (lf 116061638510494949099438144) (lf 116061638510494949099438144))) (node (node (lf 88255274414894044227608610) (lf 131953073193006) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 139101174472891) (lf 9298194935630231552044) (lf 139101174472891) (lf 139101174472891)) (node (lf 8121098281) (lf 135804584968280) (lf 8121098281) (lf 8121098281)) (node (lf 3211553) (lf 693635712381304852) (lf 3211553) (lf 3211553)))))) (node (node (node (node (node (lf 286725) (lf 3260709) (lf 6272613642368306118676) (lf 286725)) (node (lf 99517145063587) (lf 126455917625396) (lf 99517145063587) (lf 99517145063587)) (node (lf 139100906021021) (lf 8486313017503677579310) (lf 139100906021021) (lf 139100906021021)) (node (lf 13282196226605658472488) (lf 130849266401331) (lf 13282196226605658472488) (lf 13282196226605658472488))) (node (node (lf 3020136461) (lf 3219847) (lf 846761398247063578) (lf 3020136461)) (node (lf 8633913990596238000266) (lf 7895963151853741735960) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14228717700) (lf 9150611991234194735176) (lf 14228717700) (lf 14228717700)) (node (lf 16175194349) (lf 6936696422425988169736) (lf 16175194349) (lf 16175194349))) (node (node (lf 88520954929289) (lf 1008893187278503966) (lf 8781496945983028166692) (lf 88520954929289)) (node (lf 8781505959783715651750) (lf 7822257242551085383708) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 48934106603545) (lf 806225706555179020) (lf 48934106603545) (lf 48934106603545)) (node (lf 16846250171) (lf 9445399575458545303564) (lf 16846250171) (lf 16846250171))) (node (node (lf 34636831121423) (lf 109961363914776) (lf 34636831121423) (lf 34636831121423)) (node (lf 1564839) (lf 8265042157312772997160) (lf 1564839) (lf 1564839)) (node (lf 9371950412022486253726) (lf 1112511164086730778) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 141304359002305) (lf 1153002877057400846) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 1089541) (lf 3424567) (lf 765693306419363860) (lf 1089541)) (node (lf 8412490009117514285188) (lf 126457259802696) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 9298023808193998979228) (lf 9371981913024715604014) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 139104396091627) (lf 5460866824533992112136) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10403094675) (lf 12080734260) (lf 738678305724858400) (lf 10403094675)) (node (lf 33538393350157) (lf 7084387477402337886232) (lf 33538393350157) (lf 33538393350157)) (node (lf 1925327) (lf 9150621006130030886998) (lf 1925327) (lf 1925327)) (node (lf 2023651) (lf 765686709349597192) (lf 2023651) (lf 2023651))) (node (node (lf 1270031589472165906) (lf 1008900883859898412) (lf 8191201138921783656490) (lf 1270031589472165906)) (node (lf 11216124835161333678120) (lf 9298167905236374257692) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 103972048106303450790821912) (lf 135799081992204) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 17249050813) (lf 8781370831999322030092) (lf 17249050813) (lf 17249050813))) (node (node (lf 18144022470681) (lf 125354795368476) (lf 18144022470681) (lf 18144022470681)) (node (lf 16711622837) (lf 8855473075661373751336) (lf 16711622837) (lf 16711622837)) (node (lf 1843361) (lf 806237802793877540) (lf 1843361) (lf 1843361)) (node (lf 9482770506746634698944) (lf 999887084514967566) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 1351813) (lf 3293511) (lf 1062930883168370708) (lf 1351813)) (node (lf 1384489) (lf 139653010145376) (lf 1384489) (lf 1384489)) (node (lf 17114325151) (lf 9150611983537613340730) (lf 17114325151) (lf 17114325151)) (node (lf 62129856897071) (lf 765686706262360072) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 117108525670547) (lf 783709907374686232) (lf 8781442900588476366880) (lf 117108525670547)) (node (lf 130303739125901) (lf 9150593950447406153752) (lf 130303739125901) (lf 130303739125901)) (node (lf 16107815112) (lf 9372026979807314968678) (lf 16107815112) (lf 16107815112)) (node (lf 16712114357) (lf 999873890375893000) (lf 16712114357) (lf 16712114357))) (node (node (lf 33537319477275) (lf 1116994971498381370) (lf 8781496952580097933360) (lf 33537319477275)) (node (lf 1080969475564880040) (lf 7896107270340352737310) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 14698586269) (lf 98418102239246) (lf 14698586269) (lf 14698586269)) (node (lf 140203773386943) (lf 9445498654650347634700) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 123705863954589) (lf 94569274638376) (lf 123705863954589) (lf 123705863954589)) (node (lf 138001394393259) (lf 7896017206044386557996) (lf 138001394393259) (lf 138001394393259)) (node (lf 134706081079461) (lf 1112511165160472618) (lf 134706081079461) (lf 134706081079461)) (node (lf 3260681) (lf 1062942977795899406) (lf 3260681) (lf 3260681)))) (node (node (node (lf 9740205152083657170950) (lf 3228009) (lf 8781370839695903424538) (lf 9740205152083657170950)) (node (lf 828759099802173576) (lf 6641530511643681980440) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 106115557105825) (lf 9298239982621621616704) (lf 106115557105825) (lf 106115557105825)) (node (lf 8855513644349823500462) (lf 8707529810309797806088) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10671562903) (lf 900805696709787676) (lf 9445804910420125663264) (lf 10671562903)) (node (lf 8707709976289488437388) (lf 8486258964412544385052) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14295916693) (lf 806237800914829320) (lf 14295916693) (lf 14295916693)) (node (lf 113643749955258445950812216) (lf 846753699786244108) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10537361549) (lf 1117015862219309152) (lf 8707863105269526151228) (lf 10537361549)) (node (lf 134702859460757) (lf 6641611585233067819048) (lf 134702859460757) (lf 134702859460757)) (node (lf 1576312652513853470) (lf 1112485874916261908) (lf 1576312652513853470) (lf 1576312652513853470)) (node (lf 70927023611969) (lf 8707863078881247084556) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 6644080675) (lf 123156845821996) (lf 6644080675) (lf 6644080675)) (node (lf 68723570860077) (lf 9150485875051465343020) (lf 68723570860077) (lf 68723570860077)) (node (lf 7584145449) (lf 1153057306105086000) (lf 7584145449) (lf 7584145449)) (node (lf 3227925) (lf 130849266401294) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1161947396767268868) (lf 3244331) (lf 8707583860102396117012) (lf 1161947396767268868)) (node (lf 125906229436579) (lf 131953878499386) (lf 125906229436579) (lf 125906229436579)) (node (lf 106115557073053) (lf 8855301942174068244526) (lf 106115557073053) (lf 106115557073053)) (node (lf 16846266603) (lf 140749501890648) (lf 16846266603) (lf 16846266603))) (node (node (lf 94567463469188) (lf 3359103) (lf 9445579727140221845530) (lf 94567463469188)) (node (lf 33538393350187) (lf 7084324427007554584600) (lf 33538393350187) (lf 33538393350187)) (node (lf 6912925769) (lf 9372026963314640552008) (lf 6912925769) (lf 6912925769)) (node (lf 16175194289) (lf 8781370829800298774536) (lf 16175194289) (lf 16175194289))) (node (node (lf 101715631349897) (lf 1116979578335592478) (lf 1071946878650351652) (lf 101715631349897)) (node (lf 1071961176664260774) (lf 9371783744745506291740) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 66526426882121) (lf 806232303625043980) (lf 66526426882121) (lf 66526426882121)) (node (lf 70926889492541) (lf 6493947545257412608012) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 52228882915343) (lf 125354526933016) (lf 52228882915343) (lf 52228882915343)) (node (lf 2023591) (lf 9150485872852442087464) (lf 2023591) (lf 2023591)) (node (lf 70925010329633) (lf 1112482577186635808) (lf 70925010329633) (lf 70925010329633)) (node (lf 141304358904001) (lf 792718200033984526) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 1409392645) (lf 3309885) (lf 6936768486617095995412) (lf 1409392645)) (node (lf 1368103) (lf 139651399532616) (lf 1368103) (lf 1368103)) (node (lf 8523358271) (lf 9297996781644673400884) (lf 8523358271) (lf 8523358271)) (node (lf 139104127639725) (lf 6272523563778688778248) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 14161240211) (lf 14228217940) (lf 9445471644047699640352) (lf 14161240211)) (node (lf 59927477723173) (lf 7896107267041817853976) (lf 59927477723173) (lf 59927477723173)) (node (lf 1925259) (lf 9150621011627589025888) (lf 1925259) (lf 1925259)) (node (lf 2056371) (lf 9445498652451324379144) (lf 2056371) (lf 2056371))) (node (node (lf 87421711769747) (lf 1144008872681259052) (lf 999892582073565226) (lf 87421711769747)) (node (lf 132503030849709) (lf 9150620974244193681436) (lf 132503030849709) (lf 132503030849709)) (node (lf 1794259) (lf 1112518859728715788) (lf 1794259) (lf 1794259)) (node (lf 16980484285) (lf 6936714439023520940044) (lf 16980484285) (lf 16980484285))) (node (node (lf 53328528793625) (lf 94568603549726) (lf 53328528793625) (lf 53328528793625)) (node (lf 12416524441) (lf 9298275998224501112872) (lf 12416524441) (lf 12416524441)) (node (lf 15772459235) (lf 98417297260580) (lf 15772459235) (lf 15772459235)) (node (lf 3187075) (lf 765702099425329166) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1543626759) (lf 3539287) (lf 8781650059574266019860) (lf 1543626759)) (node (lf 3288670217) (lf 131956831289446) (lf 3288670217) (lf 3288670217)) (node (lf 70922862567457) (lf 8265042170506912530496) (lf 70922862567457) (lf 70922862567457)) (node (lf 1648379043718676526) (lf 999873890375286792) (lf 1648379043718676526) (lf 1648379043718676526))) (node (node (lf 99516071190661) (lf 963853892469833752) (lf 8707709967489032486944) (lf 99516071190661)) (node (lf 103915728511117) (lf 7379409283991684235292) (lf 103915728511117) (lf 103915728511117)) (node (lf 14430150867) (lf 9372063014101892137072) (lf 14430150867) (lf 14430150867)) (node (lf 16443547861) (lf 8707863076682223829000) (lf 16443547861) (lf 16443547861))) (node (node (lf 18143888187405) (lf 1080969473014235200) (lf 1071953475720118320) (lf 18143888187405)) (node (lf 1482931) (lf 8855401012569777553438) (lf 1482931) (lf 1482931)) (node (lf 16980287645) (lf 12013207566) (lf 16980287645) (lf 16980287645)) (node (lf 9445881518900173848766) (lf 8707655913298387664908) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 106113677893785) (lf 105564391079976) (lf 106113677893785) (lf 106113677893785)) (node (lf 9224227824150620029098) (lf 7084387488397454164012) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1892455) (lf 846775148047990832) (lf 1892455) (lf 1892455)) (node (lf 3195149) (lf 96762929217550) (lf 3195149) (lf 3195149)))) (node (node (node (lf 92919001325701) (lf 3211631) (lf 738675007189975066) (lf 92919001325701)) (node (lf 32438747504683) (lf 9150287705672744402968) (lf 32438747504683) (lf 32438747504683)) (node (lf 141300197630113) (lf 9372081002112122585152) (lf 141300197630113) (lf 141300197630113)) (node (lf 1974385) (lf 6051225685288554807304) (lf 1974385) (lf 1974385))) (node (node (lf 14429642899) (lf 1035913685531148316) (lf 8191120070829955956772) (lf 14429642899)) (node (lf 61026184060943) (lf 6420241642551826022428) (lf 61026184060943) (lf 61026184060943)) (node (lf 16443416725) (lf 98415418212360) (lf 16443416725) (lf 16443416725)) (node (lf 136905708437688) (lf 1071933684510212108) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 10805813397) (lf 1135039056821846128) (lf 9445795918614033694780) (lf 10805813397)) (node (lf 9002857885867424759956) (lf 8486285992607378423848) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123710025195679) (lf 1112518860265586708) (lf 123710025195679) (lf 123710025195679)) (node (lf 70926889525345) (lf 9445795892225754628108) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 11476983971) (lf 139649520484396) (lf 11476983971) (lf 11476983971)) (node (lf 68723839311917) (lf 9371909854331165917228) (lf 68723839311917) (lf 68723839311917)) (node (lf 8121098341) (lf 1062952878165819452) (lf 8121098341) (lf 8121098341)) (node (lf 3162395) (lf 1153043558988234766) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 1335429) (lf 3178801) (lf 6493992585651732906004) (lf 1335429)) (node (lf 99517145063557) (lf 123158187999296) (lf 99517145063557) (lf 99517145063557)) (node (lf 139100905971885) (lf 8265042160611307880494) (lf 139100905971885) (lf 139100905971885)) (node (lf 16040943787) (lf 1112519964743286878) (lf 16040943787) (lf 16040943787))) (node (node (lf 148436083138566) (lf 3178881) (lf 1153006175592841242) (lf 148436083138566)) (node (lf 24741897609229) (lf 8855211858086892765208) (lf 24741897609229) (lf 24741897609229)) (node (lf 1468229559387750406) (lf 9150593983432754987092) (lf 1468229559387750406) (lf 1468229559387750406)) (node (lf 17248952497) (lf 6936714436824497684488) (lf 17248952497) (lf 17248952497))) (node (node (lf 828746454143238280) (lf 837761898996252712) (lf 9445732855025110859812) (lf 828746454143238280)) (node (lf 62125695688745) (lf 8486403079600620503068) (lf 62125695688745) (lf 62125695688745)) (node (lf 53332287332377) (lf 1112482575844458508) (lf 53332287332377) (lf 53332287332377)) (node (lf 17249050875) (lf 8781343810401557757964) (lf 17249050875) (lf 17249050875))) (node (node (lf 122606352326807) (lf 139648178307096) (lf 122606352326807) (lf 122606352326807)) (node (lf 4362543129) (lf 9150539916047970631720) (lf 4362543129) (lf 4362543129)) (node (lf 1585337444088872992) (lf 135800424169504) (lf 1585337444088872992) (lf 1585337444088872992)) (node (lf 141304224686273) (lf 1062934181702746126) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 10000343173) (lf 3408193) (lf 8781442893991406600212) (lf 10000343173)) (node (lf 11745435815) (lf 136353804124246) (lf 11745435815) (lf 11745435815)) (node (lf 12953575599) (lf 9298023803242437673012) (lf 12953575599) (lf 12953575599)) (node (lf 139104127590573) (lf 8190984947447971807240) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 83417800140907063963435012) (lf 15436177510) (lf 8191120068630932701216) (lf 83417800140907063963435012)) (node (lf 103915728511147) (lf 7896161310237346398232) (lf 103915728511147) (lf 103915728511147)) (node (lf 1958095) (lf 9298276029010826690656) (lf 1958095) (lf 1958095)) (node (lf 9224480056518695862450) (lf 8707655911099364409352) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 6862900449933387776138) (lf 963865987097739310) (lf 8707863095373921501226) (lf 6862900449933387776138)) (node (lf 106114751766697) (lf 9298275991627431346204) (lf 106114751766697) (lf 106114751766697)) (node (lf 16846151899) (lf 1153057303689166860) (lf 16846151899) (lf 16846151899)) (node (lf 115457138711704186634747998) (lf 8781388846397831544844) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 53330676293657) (lf 105563719991326) (lf 53330676293657) (lf 53330676293657)) (node (lf 34638710399003) (lf 8264925065921484406828) (lf 34638710399003) (lf 34638710399003)) (node (lf 15772442787) (lf 1062947929356861476) (lf 15772442787) (lf 15772442787)) (node (lf 3252619) (lf 999889283538255886) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11208302727) (lf 3244383) (lf 9445804903823055896596) (lf 11208302727)) (node (lf 101716705222821) (lf 136355548954736) (lf 101716705222821) (lf 101716705222821)) (node (lf 96718788228421268288241696) (lf 9150548936441364922432) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 140203907735787) (lf 5682263782215928414216) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 7822122132367603810436) (lf 1116976279800709144) (lf 1062937480238137376) (lf 7822122132367603810436)) (node (lf 130304812884133) (lf 9371657643955939688476) (lf 130304812884133) (lf 130304812884133)) (node (lf 14430134419) (lf 1112466082901360648) (lf 14430134419) (lf 14430134419)) (node (lf 1040503) (lf 9445795890026731372552) (lf 1040503) (lf 1040503))) (node (node (lf 88521223397525) (lf 1035937874786959432) (lf 9445732861622180626480) (lf 88521223397525)) (node (lf 1482805) (lf 9371954882630858309662) (lf 1482805) (lf 1482805)) (node (lf 138553096568988) (lf 135804584968206) (lf 138553096568988) (lf 138553096568988)) (node (lf 70927023841393) (lf 8191201122429109239820) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 864779649745649816) (lf 126455112319016) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 1548349) (lf 7896071249239915102252) (lf 1548349) (lf 1548349)) (node (lf 135255434215590) (lf 999897535378866224) (lf 135255434215590) (lf 135255434215590)) (node (lf 3162383) (lf 1153018270220419086) (lf 3162383) (lf 3162383)))) (node (node (node (lf 900812293645844612) (lf 3342703) (lf 765696604954247194) (lf 900812293645844612)) (node (lf 1342104577746755618) (lf 7084261376612771282968) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 9445602264933595480224) (lf 9150548940839411433544) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 7584210993) (lf 693629115311538184) (lf 7584210993) (lf 7584210993))) (node (node (lf 1253401) (lf 756691608145297438) (lf 792723700276658212) (lf 1253401)) (node (lf 97318524510375) (lf 6862972507520915324956) (lf 97318524510375) (lf 97318524510375)) (node (lf 103367511432038939215151126) (lf 1062924286836965384) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8523833403) (lf 6051198665889813790732) (lf 8523833403) (lf 8523833403))) (node (node (lf 103914386137229) (lf 1144052853146370172) (lf 1071986461069115480) (lf 103914386137229)) (node (lf 1515699) (lf 9371729708147047514152) (lf 1515699) (lf 1515699)) (node (lf 140202833862815) (lf 806234503587856410) (lf 140202833862815) (lf 140202833862815)) (node (lf 70926621089857) (lf 738671705165299726) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 55528357437477) (lf 117659421818926) (lf 55528357437477) (lf 55528357437477)) (node (lf 106115557187765) (lf 9298167914032467279916) (lf 106115557187765) (lf 106115557187765)) (node (lf 8120999977) (lf 1153057306910392380) (lf 8120999977) (lf 8120999977)) (node (lf 3293467) (lf 5903651739295679725588) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 1204363) (lf 3326257) (lf 8707601874500905631764) (lf 1204363)) (node (lf 125906229502117) (lf 138551351017536) (lf 125906229502117) (lf 125906229502117)) (node (lf 9298023808194401697964) (lf 8486529190285791756334) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1941613) (lf 1112519965682810988) (lf 1941613) (lf 1941613))) (node (node (lf 1204243) (lf 10604339230) (lf 9445795899922336022554) (lf 1204243)) (node (lf 59926403964941) (lf 7084333434206809341976) (lf 59926403964941) (lf 59926403964941)) (node (lf 598025) (lf 9150593984532266614870) (lf 598025) (lf 598025)) (node (lf 2056437) (lf 8781388844198808289288) (lf 2056437) (lf 2056437))) (node (node (lf 17044376608787) (lf 837764098019508268) (lf 8191147095726255112234) (lf 17044376608787)) (node (lf 11215908654132681343016) (lf 8265105201110486532124) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 53332287234073) (lf 1112492471449255948) (lf 53332287234073) (lf 53332287234073)) (node (lf 141304224719085) (lf 6493974566855176880140) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 999903581619609754) (lf 105563585773596) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 8120639513) (lf 9298167911833444024360) (lf 8120639513) (lf 8120639513)) (node (lf 17248821471) (lf 1112518861070893088) (lf 17248821471) (lf 17248821471)) (node (lf 141303956119745) (lf 765699900402040846) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 11074117765) (lf 3162439) (lf 8707709960891962720276) (lf 11074117765)) (node (lf 15503515811) (lf 126458870415456) (lf 15503515811) (lf 15503515811)) (node (lf 12819325087) (lf 9298239976024551850036) (lf 12819325087) (lf 12819325087)) (node (lf 1135037413930598572) (lf 666607512983814152) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 83418980840616371454885892) (lf 17046790270) (lf 6936768493214165762080) (lf 83418980840616371454885892)) (node (lf 95119232770189) (lf 8486466127796380549144) (lf 95119232770189) (lf 95119232770189)) (node (lf 16175079631) (lf 9150621013826612281444) (lf 16175079631) (lf 16175079631)) (node (lf 8389566517) (lf 8191201120230085984264) (lf 8389566517) (lf 8389566517))) (node (node (lf 8043618172539877081226) (lf 1135002772938129454) (lf 9445804915917683802154) (lf 8043618172539877081226)) (node (lf 864788446912544936) (lf 8264916051025648255006) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 15101288661) (lf 98417028366350) (lf 15101288661) (lf 15101288661)) (node (lf 141304358887647) (lf 765688908372852748) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 10625756967207516225560) (lf 131951999451166) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 94905178124558541550665770) (lf 9297942734051098345516) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15906676963) (lf 846775147645337642) (lf 15906676963) (lf 15906676963)) (node (lf 3547567) (lf 792726996127137806) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9740061028098481635332) (lf 3375457) (lf 6936696432321592819738) (lf 9740061028098481635332)) (node (lf 6789194545579406164104) (lf 139654620758136) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 106115691421873) (lf 9298167925027583557696) (lf 106115691421873) (lf 106115691421873)) (node (lf 140203907735759) (lf 6493920521460625080328) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 7822230220957885309060) (lf 774704907143184412) (lf 8781650066171335786528) (lf 7822230220957885309060)) (node (lf 8707709976289488486564) (lf 7379454319987958022172) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 48933972369429) (lf 806229004821676040) (lf 48933972369429) (lf 48933972369429)) (node (lf 2023655) (lf 720652908340822028) (lf 2023655) (lf 2023655))) (node (node (lf 86322065875085) (lf 1117010364661170262) (lf 999902477678215228) (lf 86322065875085)) (node (lf 103916265447573) (lf 8486276985408123666472) (lf 103916265447573) (lf 103916265447573)) (node (lf 53332690001951) (lf 135805658841102) (lf 53332690001951) (lf 53332690001951)) (node (lf 70927023808609) (lf 999876089399148556) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 1008911880453062808) (lf 95669054717996) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 33539064504365) (lf 9298023798844391161900) (lf 33539064504365) (lf 33539064504365)) (node (lf 6913040457) (lf 1071955129416925232) (lf 6913040457) (lf 6913040457)) (node (lf 3293455) (lf 1071960072789655566) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1155211) (lf 3408249) (lf 8191147086930162090010) (lf 1155211)) (node (lf 129205167022243) (lf 8264852997332330070040) (lf 129205167022243) (lf 129205167022243)) (node (lf 14295834757) (lf 9298167929425630068808) (lf 14295834757) (lf 14295834757)) (node (lf 70926084186161) (lf 9445426594857286320136) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 48932092846101) (lf 837756401438113822) (lf 9445525689442251440164) (lf 48932092846101)) (node (lf 131404458762415) (lf 8486313007608072929308) (lf 131404458762415) (lf 131404458762415)) (node (lf 135254360342678) (lf 1153019920025387016) (lf 135254360342678) (lf 135254360342678)) (node (lf 16980598971) (lf 666609716570521612) (lf 16980598971) (lf 16980598971))) (node (node (lf 6936696433977169445004) (lf 94568200896536) (lf 9445795937305731367006) (lf 6936696433977169445004)) (node (lf 2023609) (lf 8265006128515753967656) (lf 2023609) (lf 2023609)) (node (lf 8265145767599913156766) (lf 84668301336602) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 116061638501487749844697152) (lf 81369766199310) (lf 116061638501487749844697152) (lf 116061638501487749844697152))) (node (node (lf 88255274378863047984037892) (lf 136351119769646) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 103916399665325) (lf 9150666019036560490540) (lf 103916399665325) (lf 103916399665325)) (node (lf 7583899689) (lf 129749620555827) (lf 7583899689) (lf 7583899689)) (node (lf 3277089) (lf 8191048004439824875540) (lf 3277089) (lf 3277089)))))) (node (node (node (node (node (lf 155655) (lf 3309861) (lf 6493974571253223391252) (lf 155655)) (node (lf 125905424130211) (lf 138550545711156) (lf 125905424130211) (lf 125905424130211)) (node (lf 106115557138605) (lf 7084387489496965791790) (lf 106115557138605) (lf 106115557138605)) (node (lf 13282196226605524254760) (lf 130853897093208) (lf 13282196226605524254760) (lf 13282196226605524254760))) (node (node (lf 1206988891270258692) (lf 3391869) (lf 8191201130125690634266) (lf 1206988891270258692)) (node (lf 8633913991695749628042) (lf 6420241640352802766872) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 15302459524) (lf 8855473093253559795784) (lf 15302459524) (lf 15302459524)) (node (lf 132507192107185) (lf 720650713075810312) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 88520954912905) (lf 1026907585788018718) (lf 9445579732637779984420) (lf 88520954912905)) (node (lf 1071953480082866342) (lf 8264979100320919928860) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 53332287348809) (lf 1112470481216372748) (lf 53332287348809) (lf 53332287348809)) (node (lf 16846119099) (lf 5903651734897633214476) (lf 16846119099) (lf 16846119099))) (node (node (lf 52229017165839) (lf 116558433779736) (lf 52229017165839) (lf 52229017165839)) (node (lf 1564823) (lf 8412616109902717845544) (lf 1564823) (lf 1564823)) (node (lf 1843297) (lf 806234503990509600) (lf 1843297) (lf 1843297)) (node (lf 141304358969569) (lf 720660604922314766) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 872488965) (lf 3522871) (lf 8707628896098669903892) (lf 872488965)) (node (lf 8412526037914533249156) (lf 131954818023496) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1564735) (lf 9298276001523035996206) (lf 1564735) (lf 1564735)) (node (lf 132507057873069) (lf 5682227753418909384712) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 14161191059) (lf 12483387450) (lf 8191093047033168429088) (lf 14161191059)) (node (lf 59927477755949) (lf 8265006119719660945432) (lf 59927477755949) (lf 59927477755949)) (node (lf 1695883) (lf 9150666042126304673878) (lf 1695883) (lf 1695883)) (node (lf 2023603) (lf 8191120055436793167880) (lf 2023603) (lf 2023603))) (node (node (lf 1270046982769180699) (lf 1080958477897957420) (lf 8707709972986590625834) (lf 1270046982769180699)) (node (lf 11216124835161333661736) (lf 9371954881531346681884) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 103972048137830297584074776) (lf 999897532962947084) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 16980549869) (lf 9445453618654073847820) (lf 16980549869) (lf 16980549869))) (node (node (lf 35736342749213) (lf 136349911810076) (lf 35736342749213) (lf 35736342749213)) (node (lf 12953526441) (lf 9150620980841263448104) (lf 12953526441) (lf 12953526441)) (node (lf 17248821409) (lf 806241101328810020) (lf 17248821409) (lf 17248821409)) (node (lf 9482770504547611443392) (lf 1062937480237678606) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 1105927) (lf 3342663) (lf 1071938082557329428) (lf 1105927)) (node (lf 26940786647049) (lf 131956697071716) (lf 26940786647049) (lf 26940786647049)) (node (lf 1581121) (lf 9298239979323086733370) (lf 1581121) (lf 1581121)) (node (lf 69826572574767) (lf 792708304429236232) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 117110136283283) (lf 864774700667502616) (lf 9445525687243228184608) (lf 117110136283283)) (node (lf 103915728511141) (lf 9150666008041444212760) (lf 103915728511141) (lf 103915728511141)) (node (lf 16107962574) (lf 9372063008604333998182) (lf 16107962574) (lf 16107962574)) (node (lf 16980549861) (lf 1062924286098604040) (lf 16980549861) (lf 16980549861))) (node (node (lf 15944730714125) (lf 1135009370007896122) (lf 9445579739234849751088) (lf 15944730714125)) (node (lf 1080969475564863656) (lf 9150485867354883948574) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 16980386005) (lf 135801497583630) (lf 16980386005) (lf 16980386005)) (node (lf 9445881521099734106334) (lf 6936768482219049484300) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 106113677910169) (lf 95668786282536) (lf 106113677910169) (lf 106113677910169)) (node (lf 138001394393243) (lf 8264952087519248678956) (lf 138001394393243) (lf 138001394393243)) (node (lf 15906676901) (lf 1062947929759514666) (lf 15906676901) (lf 15906676901)) (node (lf 3293449) (lf 1071950177184858126) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9740205152083657170948) (lf 3309929) (lf 9445453626350655242266) (lf 9740205152083657170948)) (node (lf 828759099802157192) (lf 7084252369413516525592) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 141300197728433) (lf 9372026958916594040896) (lf 141300197728433) (lf 141300197728433)) (node (lf 9372026984762365821102) (lf 8781316786604770230280) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 10268893319) (lf 954848892238331932) (lf 6494019616045590200356) (lf 10268893319)) (node (lf 1433647) (lf 8855193845887406506012) (lf 1433647) (lf 1433647)) (node (lf 14295916693) (lf 806241099449761800) (lf 14295916693) (lf 14295916693)) (node (lf 140754200477940) (lf 76971719639052) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 12684861595) (lf 1135030260728823904) (lf 8781650081564498575420) (lf 12684861595)) (node (lf 134702322458773) (lf 7084333443002902364200) (lf 134702322458773) (lf 134702322458773)) (node (lf 1576329145255452702) (lf 98416223518740) (lf 1576329145255452702) (lf 1576329145255452702)) (node (lf 70926889590897) (lf 8781650055176219508748) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 11208532131) (lf 126455380754476) (lf 11208532131) (lf 11208532131)) (node (lf 68723570860061) (lf 8265096202707324796972) (lf 68723570860061) (lf 68723570860061)) (node (lf 8121016393) (lf 135802303217724) (lf 8121016393) (lf 8121016393)) (node (lf 3277077) (lf 140746079010830) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1106053) (lf 3309867) (lf 8781370836397368541204) (lf 1106053)) (node (lf 99517413531813) (lf 136351925076026) (lf 99517413531813) (lf 99517413531813)) (node (lf 139101174472877) (lf 9150449847353957941294) (lf 139101174472877) (lf 139101174472877)) (node (lf 15906726059) (lf 140754065293400) (lf 15906726059) (lf 15906726059))) (node (node (lf 94568470126730) (lf 3383707) (lf 999883785980543002) (lf 94568470126730)) (node (lf 26941055131661) (lf 7822194189957278826520) (lf 26941055131661) (lf 26941055131661)) (node (lf 179227241136200) (lf 8265105231896812109908) (lf 179227241136200) (lf 179227241136200)) (node (lf 17248952557) (lf 9445453616455050592264) (lf 17248952557) (lf 17248952557))) (node (node (lf 6789122479188201341064) (lf 1134993976845107230) (lf 1153011673150980132) (lf 6789122479188201341064)) (node (lf 1450033) (lf 8265006121918684200988) (lf 1450033) (lf 1450033)) (node (lf 48934106505241) (lf 1112477078286237708) (lf 48934106505241) (lf 48934106505241)) (node (lf 114852675792889672658419772) (lf 693631314334793740) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 88521357615255) (lf 126454038577176) (lf 88521357615255) (lf 88521357615255)) (node (lf 2023575) (lf 9298059825442386935848) (lf 2023575) (lf 2023575)) (node (lf 70925010280481) (lf 806241101060374560) (lf 70925010280481) (lf 70925010280481)) (node (lf 141304224751841) (lf 846761396367736846) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 2483134469) (lf 3326269) (lf 792714904183635988) (lf 2483134469)) (node (lf 3154452519) (lf 123159664394326) (lf 3154452519) (lf 3154452519)) (node (lf 4228341791) (lf 8265006135112823734324) (lf 4228341791) (lf 4228341791)) (node (lf 139104396091621) (lf 6493884492663606050824) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 7748434236364146507923) (lf 14362435670) (lf 6494019613846566944800) (lf 7748434236364146507923)) (node (lf 59926403915789) (lf 8265042148516679974936) (lf 59926403915789) (lf 59926403915789)) (node (lf 128657491869834) (lf 9150666047623862812768) (lf 128657491869834) (lf 128657491869834)) (node (lf 1859795) (lf 6936768480020026228744) (lf 1859795) (lf 1859795))) (node (node (lf 102815008792731) (lf 810743599766863918) (lf 1062942977796276266) (lf 102815008792731)) (node (lf 106114751783081) (lf 9150666010240467468316) (lf 106114751783081) (lf 106114751783081)) (node (lf 2056411) (lf 1071955127001006092) (lf 2056411) (lf 2056411)) (node (lf 9445872513900345131196) (lf 738667310608580620) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 53330676293663) (lf 95668115193886) (lf 53330676293663) (lf 53330676293663)) (node (lf 16711622825) (lf 9372080988917983051816) (lf 16711622825) (lf 16711622825)) (node (lf 15369789603) (lf 90167940153380) (lf 15369789603) (lf 15369789603)) (node (lf 3195139) (lf 792723697592205326) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2617368583) (lf 3227993) (lf 9445732846229017837588) (lf 2617368583)) (node (lf 97318121824421) (lf 136354877866086) (lf 97318121824421) (lf 97318121824421)) (node (lf 70922862469153) (lf 9150485886046581620800) (lf 70922862469153) (lf 70922862469153)) (node (lf 1648386740367253550) (lf 1062924286097997832) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 117110136316053) (lf 1008889888743620632) (lf 8781496943784004911136) (lf 117110136316053)) (node (lf 130304812916909) (lf 7895918118056491204636) (lf 130304812916909) (lf 130304812916909)) (node (lf 14698586323) (lf 9372081028500401651824) (lf 14698586323) (lf 14698586323)) (node (lf 16443547829) (lf 8781650052977196253192) (lf 16443547829) (lf 16443547829))) (node (node (lf 33537319477269) (lf 1116998270033264704) (lf 1153018270220746800) (lf 33537319477269)) (node (lf 1532083) (lf 9371909846634584522782) (lf 1532083) (lf 1532083)) (node (lf 138553499271380) (lf 7986675726) (lf 138553499271380) (lf 138553499271380)) (node (lf 9408965512754617893054) (lf 8781442889593360089100) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 123705863938201) (lf 109962437656616) (lf 123705863938201) (lf 123705863938201)) (node (lf 9224227824150620029082) (lf 8264979109117012951084) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 909415) (lf 1112492473865175088) (lf 909415) (lf 909415)) (node (lf 3244301) (lf 999895880608120846) (lf 3244301) (lf 3244301)))) (node (node (node (lf 110512261243017) (lf 3244399) (lf 8191093043734633545754) (lf 110512261243017)) (node (lf 32438747488291) (lf 6346391613663047041048) (lf 32438747488291) (lf 32438747488291)) (node (lf 7121298999747529801888) (lf 8265105225299742343240) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 7584211053) (lf 6272586614173472079880) (lf 7584211053) (lf 7584211053))) (node (node (lf 10671546503) (lf 1080949681804935196) (lf 8707628904894762926116) (lf 10671546503)) (node (lf 25841409253391) (lf 6862963500321660567580) (lf 25841409253391) (lf 25841409253391)) (node (lf 16443416725) (lf 135798813556744) (lf 16443416725) (lf 16443416725)) (node (lf 140754200477880) (lf 1152998479010840588) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 103914654638221) (lf 1144046256076603504) (lf 9445804925813288452156) (lf 103914654638221)) (node (lf 9002839869819446395028) (lf 8855220874082240544808) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 140202833862871) (lf 1153019920830693396) (lf 140202833862871) (lf 140202833862871)) (node (lf 70926889525313) (lf 9445804899425009385484) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 15235113123) (lf 102266258800686) (lf 15235113123) (lf 15235113123)) (node (lf 68723839311901) (lf 8486511174787770613804) (lf 68723839311901) (lf 68723839311901)) (node (lf 7584129097) (lf 1112518862949941308) (lf 7584129097) (lf 7584129097)) (node (lf 3195163) (lf 1071986461069115406) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 1138823) (lf 3211569) (lf 6936714443421567451156) (lf 1138823)) (node (lf 125906229469349) (lf 126456722931776) (lf 125906229469349) (lf 125906229469349)) (node (lf 139100905971869) (lf 8412616113201252728878) (lf 139100905971869) (lf 139100905971869)) (node (lf 15772442795) (lf 1153043562411065438) (lf 15772442795) (lf 15772442795))) (node (node (lf 148437156880390) (lf 3309953) (lf 8707863086577828479002) (lf 148437156880390)) (node (lf 59926403964965) (lf 9150359763266782461976) (lf 59926403964965) (lf 59926403964965)) (node (lf 1646665) (lf 8855473099850629562452) (lf 1646665) (lf 1646665)) (node (lf 1153054011731837104) (lf 738665111585325064) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 828750302635278472) (lf 1080956278874701864) (lf 9445804912619148918820) (lf 828750302635278472)) (node (lf 35737416605737) (lf 9150485866255372320796) (lf 35737416605737) (lf 35737416605737)) (node (lf 48933972287513) (lf 806241099718197260) (lf 48933972287513) (lf 48933972287513)) (node (lf 16980599021) (lf 9445426597056309575692) (lf 16980599021) (lf 16980599021))) (node (node (lf 122608365609119) (lf 86871887822876) (lf 122608365609119) (lf 122608365609119)) (node (lf 8120705081) (lf 8265105207707556298792) (lf 8120705081) (lf 8120705081)) (node (lf 1843423) (lf 999897534305124384) (lf 1843423) (lf 1843423)) (node (lf 141304224555201) (lf 1071941381091704846) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 11074084997) (lf 3440961) (lf 9445525680646158417940) (lf 11074084997)) (node (lf 11342766215) (lf 138552827412566) (lf 11342766215) (lf 11342766215)) (node (lf 12953575583) (lf 8486403092794760036404) (lf 12953575583) (lf 12953575583)) (node (lf 1135039063399416036) (lf 8707493781512778776584) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 83418980732527781374738436) (lf 16107266160) (lf 8707628902695739670560) (lf 83418980732527781374738436)) (node (lf 97318390292621) (lf 8265096191712208519192) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040845519) (lf 9372063005305799114848) (lf 16040845519) (lf 16040845519)) (node (lf 8389599349) (lf 8781442887394336833544) (lf 8389599349) (lf 8389599349))) (node (node (lf 8043492070650799079562) (lf 1008901983371526190) (lf 8781650071668893925418) (lf 8043492070650799079562)) (node (lf 132503030833321) (lf 9372062967922403770396) (lf 132503030833321) (lf 132503030833321)) (node (lf 14967070875) (lf 135799618306062) (lf 14967070875) (lf 14967070875)) (node (lf 115457138711704186634747966) (lf 9445471633052583362572) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 10625612834976808796184) (lf 109961766567966) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 33539064422427) (lf 8486285994806401679404) (lf 33539064422427) (lf 33539064422427)) (node (lf 1053968771944571042) (lf 1071955128611618852) (lf 1053968771944571042) (lf 1053968771944571042)) (node (lf 3293443) (lf 1062939679260966926) (lf 3293443) (lf 3293443)))) (node (node (node (lf 91269532549255) (lf 3277151) (lf 6051252716781923729434) (lf 91269532549255)) (node (lf 97318121808009) (lf 138554572243056) (lf 97318121808009) (lf 97318121808009)) (node (lf 96718788228421268288176160) (lf 9371909865326282195008) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 132507192090799) (lf 5903624711100845686792) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 7822230220957885309074) (lf 1134990678310223896) (lf 1071944679627096096) (lf 7822230220957885309074)) (node (lf 130303739076749) (lf 6346436651858344083484) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698569875) (lf 98415417606152) (lf 14698569875) (lf 14698569875)) (node (lf 974935) (lf 9445804897225986129928) (lf 974935) (lf 974935))) (node (node (lf 88521223397517) (lf 1117002668079775816) (lf 8781713125362212110384) (lf 88521223397517)) (node (lf 33538661720085) (lf 9371981904228622581790) (lf 33538661720085) (lf 33538661720085)) (node (lf 138553499222172) (lf 129754385448974) (lf 138553499222172) (lf 138553499222172)) (node (lf 70927023841377) (lf 8707709956493916209164) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 1008894837821505688) (lf 131952670539816) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 35738222026805) (lf 8265006130714777223212) (lf 35738222026805) (lf 35738222026805)) (node (lf 135255904018598) (lf 1112511165563125808) (lf 135255904018598) (lf 135255904018598)) (node (lf 3211535) (lf 103359999082510) (lf 3211535) (lf 3211535)))) (node (node (node (lf 7379454317793297612932) (lf 3408241) (lf 8191120065332397817882) (lf 7379454317793297612932)) (node (lf 96218878664867) (lf 7379409281792660979736) (lf 96218878664867) (lf 96218878664867)) (node (lf 9445602264933327044768) (lf 8486511190180933402696) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 70926084202545) (lf 8191047997842755108872) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 18143619751945) (lf 774706006654812190) (lf 8191147092427720228900) (lf 18143619751945)) (node (lf 105015240155307) (lf 7084333436405832597532) (lf 105015240155307) (lf 105015240155307)) (node (lf 122609976631447) (lf 1112518859460280328) (lf 122609976631447) (lf 122609976631447)) (node (lf 17114833147) (lf 6272559594774731063308) (lf 17114833147) (lf 17114833147))) (node (node (lf 10537312397) (lf 85772107743256) (lf 1153051255569743960) (lf 10537312397)) (node (lf 1564857) (lf 7084360464600666636328) (lf 1564857) (lf 1564857)) (node (lf 122610245099679) (lf 1112482576783982618) (lf 122610245099679) (lf 122610245099679)) (node (lf 70926620958785) (lf 765693303332175886) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 55528894341157) (lf 123156980039726) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115557187757) (lf 9371954890327439704108) (lf 106115557187757) (lf 106115557187757)) (node (lf 6778593321) (lf 122052099637299) (lf 6778593321) (lf 6778593321)) (node (lf 3326235) (lf 6493947549655459119124) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 1335435) (lf 3424565) (lf 8781388850795878055956) (lf 1335435)) (node (lf 125906229436549) (lf 139650862661696) (lf 125906229436549) (lf 125906229436549)) (node (lf 9298023808194401697948) (lf 9150611976940543574062) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 68727060930605) (lf 1153051258992459884) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1812111379) (lf 11275427880) (lf 6272631663363885400096) (lf 1812111379)) (node (lf 33538393350181) (lf 7084360455804573614104) (lf 33538393350181) (lf 33538393350181)) (node (lf 5973286921) (lf 9371954913417183887446) (lf 5973286921) (lf 5973286921)) (node (lf 2007251) (lf 9445471630853560107016) (lf 2007251) (lf 2007251))) (node (node (lf 32437673631771) (lf 864785695783780396) (lf 8707655929791062081578) (lf 32437673631771)) (node (lf 91882494649641645491191848) (lf 9371909845535072895004) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 66526963769369) (lf 76971719942156) (lf 66526963769369) (lf 66526963769369)) (node (lf 17249050869) (lf 720652912099065868) (lf 17249050869) (lf 17249050869))) (node (node (lf 999903581619609750) (lf 116558702215196) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 12953526453) (lf 8486529186987256873000) (lf 12953526453) (lf 12953526453)) (node (lf 15101321377) (lf 1071955128343183392) (lf 15101321377) (lf 15101321377)) (node (lf 141303419248833) (lf 792721498568917006) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 1155205) (lf 3211591) (lf 8781496937186935144468) (lf 1155205)) (node (lf 11745419399) (lf 131956428636256) (lf 11745419399) (lf 11745419399)) (node (lf 17114325179) (lf 9372026952319524274228) (lf 17114325179) (lf 17114325179)) (node (lf 1135039063399366828) (lf 693629111150690312) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 83418980840616371656237060) (lf 702645114081869848) (lf 792721501253402656) (lf 83418980840616371656237060)) (node (lf 130303739125925) (lf 8855401009271242670104) (lf 130303739125925) (lf 130303739125925)) (node (lf 16175079625) (lf 9150666049822886068324) (lf 16175079625) (lf 16175079625)) (node (lf 16980582645) (lf 8707709954294892953608) (lf 16980582645) (lf 16980582645))) (node (node (lf 1286173) (lf 864793392365174842) (lf 846773492874969136) (lf 1286173)) (node (lf 8855301943827497320616) (lf 9371720695450234617886) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 16980386011) (lf 135800423710734) (lf 16980386011) (lf 16980386011)) (node (lf 141304358887615) (lf 8191120057635816423436) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10625756967207516209176) (lf 136350046027806) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 105016045559979) (lf 9371729710346070769708) (lf 105016045559979) (lf 105016045559979)) (node (lf 130307497681061) (lf 93464394358826) (lf 130307497681061) (lf 130307497681061)) (node (lf 3178761) (lf 846770192460890126) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9740205143286557491204) (lf 3440993) (lf 720660608680460314) (lf 9740205143286557491204)) (node (lf 828759099802173604) (lf 139654889193596) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 106115691421857) (lf 9371954901322555981888) (lf 106115691421857) (lf 106115691421857)) (node (lf 140203907735727) (lf 6936642379230459625480) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 2080579607) (lf 783712106397941788) (lf 9445732852826087604256) (lf 2080579607)) (node (lf 8707655931444491223180) (lf 7822176177757792567324) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 64327403610133) (lf 1112473779482869768) (lf 64327403610133) (lf 64327403610133)) (node (lf 2023639) (lf 738667307118739468) (lf 2023639) (lf 2023639))) (node (node (lf 103914386186389) (lf 1135024763170685014) (lf 1062952873400926268) (lf 103914386186389)) (node (lf 101716973625493) (lf 8855211866882985787432) (lf 101716973625493) (lf 101716973625493)) (node (lf 69825498701855) (lf 140749501890574) (lf 69825498701855) (lf 69825498701855)) (node (lf 70927023808577) (lf 1062926485121859596) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 1335331) (lf 105564659515436) (lf 1335331) (lf 1335331)) (node (lf 33539064504349) (lf 7896107278036934131756) (lf 33539064504349) (lf 33539064504349)) (node (lf 6913040425) (lf 1112519961656279088) (lf 6913040425) (lf 6913040425)) (node (lf 3326223) (lf 1153024867290284046) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1269899) (lf 3424633) (lf 8707655920994969059354) (lf 1269899)) (node (lf 6862972516324592599178) (lf 8855148807692109463576) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 15369576581) (lf 9371954905720602493000) (lf 15369576581) (lf 15369576581)) (node (lf 8657969201) (lf 6051252706886319079432) (lf 8657969201) (lf 8657969201))) (node (node (lf 48930482233353) (lf 864777999202385950) (lf 846766895805202468) (lf 48930482233353)) (node (lf 131403384971431) (lf 8855247889082935050268) (lf 131403384971431) (lf 131403384971431)) (node (lf 135254830145686) (lf 1153057303420731400) (lf 135254830145686) (lf 135254830145686)) (node (lf 17114816747) (lf 8191020978444014092300) (lf 17114816747) (lf 17114816747))) (node (node (lf 1302559) (lf 95667712540696) (lf 9445804952201567518828) (lf 1302559)) (node (lf 1564851) (lf 9150449844055423057960) (lf 1564851) (lf 1564851)) (node (lf 9371954918371161194654) (lf 98416626171930) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 141304359002361) (lf 999880487445102606) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 88255274414894044026257412) (lf 139649654702126) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 103916399665309) (lf 9372026947921477763116) (lf 103916399665309) (lf 103916399665309)) (node (lf 8120770601) (lf 129754385449048) (lf 8120770601) (lf 8120770601)) (node (lf 3178789) (lf 8707556838504631844884) (lf 3178789) (lf 3178789)))))))
set_option maxRecDepth 524288 in
private def p35051 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1da43bb8950a42f039490ac4450331067607284370331066e0cd8387033947fe22291fea427432c83083b721691ef63de8838a423125c242520f88660f2a8ffc07f01e247fa906c6d90d8a0e94374520989564822905c72f241305cc2a848218b5617523f5c7030e950406080837310421faa903c6ad0721481637b86b4a4071b3c1b75201929e1de44b251ff8af206828fec34d06d50dbe1a6836ea3ef020403e91f723f747e488f82af1e7147e614a82971e9944664b889730eb2253a1dec2b122310d2e1a583bca3ef020403e90e7a1f23cac14e90e6a3eb1dc44b843098dee1d22183c307070a0c228f9c60f23e302040f48280951f2a5c2898a8e8fcf21c43f351ef8a6204da8f6c34f079a1a8c1c84369869a0da28f4c34f0dfa0f425c9c6d90d8246325c0c6a90b952dfe1a783ca88b31b648f4442b885611641b98821106511e636c8b9282331b7411e85b30ba5044608c837b022111d623c837708e92df65c08b7d0eba2dfa8f5c7210f52153c8f4c3af23cf1b0c37651e598be32cc3ba8cb6a3c70ddc1c282629997318c6658759199947860b684eb0aa1477e0b8803f0115476e1d68264a3ab00f43d651d182d2473e03e803b0115219e1d481c7022d1ee63dc8866811b01f416b803d0119473601d81770115472e1d586eea38f00fc24351a38db2468a8d9c07d007e02328d1c3af0ddd46564b989650eca253a133c2390bad0986130837904cd46361d786ec97370394071857d157312ac0114ab7956e2ae4560850115892e5e36186e6972b0ec43774b9387621bb25c8cb9117322e6c2808b9497232e445cb850317252e46284851317212ade55a8abb0a062ada55ac5090a262ad28c5c2410b56174a5b7c6c10dcd20f619088098f9a221440b47b5893a46ca3d6c07d011909de44188088423477c765827722ee08448bc918b092e012c33785cf092620f442087ad0f6a472c437910f0c9a07a48d191328423462c1088b6e8f630be43324211842209dc8bb87b1229e46d48ea47b1842207a4887802b2316125c12391c710021ec43e091b2842309dc8bb918d03be44cc10882e704e220243d6881523be476c8a78ecb04ee45dc8c6867b049a0c82108d18b16de08448e68027232a3d8a8e6d1cd00923f9a8e6d13323b6453c8e6918b092e473c03051cd84ee45dc8c681df0f7e1eb440491cd04e1473e8ed824d229d202e3d8880b04e12dbe2508eca842309dc8bb91db229e19ec8e7801f0042006c108913323be3b2c12691d1239a2dba8e8d1d1138d477e250918aa3bb0e7c23951dba39e09dc8bb91d5003e00548e9c2c90119473e89991d304ee45dc25a918d03be007c7068e0f221e07c48e58379070a08f4119823b0f5a1f54404827104ea0ecc8e886650cd212a4309874b239e131c1a283410b3e15d47f38473081a436409c909523b306048ebc051012947562588f62a39f077c899827722ee463488791cb0f5a20248e78270a3a709dc8bb84b5231a077c0f586110b66443c8e587ad101209c4173866523a31a348e7d14f239b0ba47f351cb8ffe471e13b9177231a462c0ef84a11d9600ac2dd824b03f909de00a8e0d1c1e472c8bc8685096a18248e38277239a16bc24585430c6d473630491cd002a07c42ea85c70cc2122c31b87010d92133c35a51cd847a08ec33242778c1207b40f785d50cc21994380844304ee1d2c31c863b0a661b1c35a51cba3161284765804b092e173c24988410f6a1f6441e87ad0f7e3f9c8e59133234646928e5d18b09423b2c025849703d2443c8e4c02b04960182407c7b9101d471e00f84b50c1212ba8e2c693098d201e42c8806a3871a143048638a383463c1385197910a202a8c5d18b221e007c00a919722ee12c47b191a7041602328cbd18b232e443a8dbc049012d465e2e391a6a317077c8cb91b7229e470c3429179049247147b1802f2316469c2dc81fd0ffe1eb43ea91c0a38b465c8e191a7003e0054318808ca38707cc00a8487090a13a42d785caa3833f9c8dfc05123730bb404b51b7a32e07cc00a869322ee12c47b18487236e13a4242519783e600547068e0f098a129425a91791fce469c2d784850d9a465c7b184b122ee13ac27190490d6a174438b85cf0c7646e415c82cf226607c48b1837105e208ec1ab8c04a3733f9c8bc914f05da092433a8ba5184208cc13b8306a32f131425a91791fce469c00a84850d9a16e40f981df232e46e48db8ecb229e00ac12382ed03fa46948cd87fea37b025c8c7d18f101546e636691b7237146ee29b84aea373006c00a807300ea0eb4119825ea36f16bc00f8015011a0b442e551b5803e005415b808ca367012c03051b185d609c28d7c6bf0dd521e64448878a35b220c41e51ab900222143e04821911e20828d4c25700e9469e00a8486a34b014404b51a385e23f9a8d0c685233f12d42625187888a1bdc8c3519d8f96466e44187d4a33304141c851978512465600f80150119464e44187eca3231fbc8c7c8850fad4636144801f002a46340468f62a31b0abc14e910f03d244ca401c87b1005462e15082af229e1a4c8bb5189899613d28c3c6db0aea1e0c3a55185887e1c0c1e74219840e0864011518387520bce0e681128463191411882f28bb3176466185f1174d17662ec85df175146062ec85dd19150e4e1c983d708a5084610182110045) (ReplayFast.packedGroup 6 0x143445548c787761cc40d188c70b1e252492d928292930eec2c7858d034601fc0d781b3089a1ddc8a4913f173625240898179242a23624a4c3b1120e2432463d26312951d5e1d891ae833b49ec3ab819d1296498c3ab927b033a252c0d188c70e1612ac03f84a712d24a543ac819b120e03940cc83bb0af60e248f3419d834649ec463928d00fe25243c6819d252b1d5c93d84ab094e24142c0927ea51b129c2634949918e0ea40d1928c8eaf231c0d189490eae0ea4946c47708724a323abc1a3118e25241dd87710eae496c2c79283a51623fa92dc07f01ca1cd40cc844512a52526463927b0e16068c255807f094e25240cd890701ca06641c48741086e15ec8f3c7a30dda1a7c27e4949913a49ec25584a7035e49fc2c088a9094e479a463d27b094e496c46391ff244e25248f3c78d098d256628f92909293252492d927b118e47fc913843903460eec23b87690b1e0eac945890c929349ec45848c7a4b649ec38581a300fe0204941844503320e2c18188c7119e256c49b894912964a5439a8789252214444b24949a4f6498c92d48cb8a2214144b291e712b1231e040925b250611140d1807f03320e2c181890703361b6c93d870b1292231446688c70ee20eec39e92910a12140446a91e71195231e040844500fe06641c58303118a231c94a87350f124a4e948850911a92526941925b24f61c2c0d181b525264a54948858f0a3e142c1dd895d0f122522948c08125214a56483807f03361b6c39e83bb0e6a1bbc37452938102111403f819907160c0c4515283a4f612ac253857d2505496e93d81a3095601fc253925b0af6066c93f8903120a2304488850b0ab6452292dd25b24f6068c25584a724ba16049415291a2363f34178914ca4bb01fc21b80f10331496e93d870b034612ac03f84a7244e066c483857b0dbe496c3d186ed0d86153a92dc6df07761bbc8ca5227a44e252c92d88cea44f489c92e88c6a44f06d4913528fa4c622a2941c1a300fe066c941528da4f6068c25584a707761cd42c0927f120a1d5c4884b9b803e004400b84a701d22e6a945c07f1f9a060483d52898ea61d9c4b7497392e61d544b5528791721d4c45e52858b8e18f293dd27b0b2e49fa93dd27b113948ce040843524654a0e93f889ca4f7068c03f819b0b3a068c483923124f60eec39a89530ea6253c940c6d90ddd241e03f88f586f60ddc0cc473580fe1cd23c3c42d0ea201f404083590f161e1c47e890b121a1bcc1ed83970d6e114c41c883b11161c3c2fd85ed0c3a187c47a890711ee084c16f442d885210b447e8359122149f6447888ca4f7165c93d927f0b4649f293fc07f24fe41f40c08fcea4ff01fc0c181871f1949f61dd87590ed6244448686db172a497a93dc1a324ef01fc2cb819a972f1b645cb46e9a432253a1d7c6d9075e1ba2939c18d024944861c384769bc7074423a439380fe03940648199114a10f421b88a7072622a21ddcde3113a0eec03f9121113607140cd8571115e37942a488ad229e140c28288b9172a2262890cde3113a0eec03f908300fa3d440a185a5218d378e03f90831faa06348aa8181218e166c03f90831faa06348aa8181218e05fc04091210956129c93b858106b2229c1db8173228d0eee03f927b077622a439ac43708ee0dec0cc43bba4e63f5493d90c7113601fc0cd85591bc6020489090830956129c93188bd0af610b40788199087a110445388a307760edc178826d0e6a451c450888d0826223c4528833072549ee93b81c1229e379445888990a3e145445c8b97115949e60789274a4ef49cc44d5275899a13f2939c07f210601f47a8814b24d2451c3969158a4e3004400e81dd0816034a937c44106060e2c0cc526d80a2124c04a926b908221ec3ec5269895604fc2a95267812a001c09252658d0a45662589158a44702049115263834601fc00f8011002e129c930819b0af211140cc8b9b116206d444c5261913a06bc458525f913a06ac44c4829911e20a292ec1af1181496e0d581b51209494e4b381b511ad24b6929892ca487226c921889ca4b301fc03e8f211e0e063476e5257810201fc20091e886230c444515255915222e43af88bca4a7247c3af8928847308e42ea5251842e18e2927cf032003050c800524d846a0cbc181524b8db21ba2916c6d9235d489621b8476a403110c3324963a402258c4b587771299480690092250ee6252a912c7750eee258a90dc6c724354876040807d243946568ca9225245949263b5893ca45f1d9c4934359887e48ba1a4c34906b1491e4548775116d491636d86f70e8d490e0d388a8a47301fc03e923924863bfc0a18ffca48701fc0c381831ee121264448848a483238c3ba88eea47f01fc03e81d1081205f291ec0b311f548ee1a6840b073e1b2c1b6523980fe3dcc805818d1fe925b64b6876b0ece25324b6c96d0eea254291bc1a3035648c4487523591761dac454523388ee0de4181523180fe15d40cd522f810201fc1a7870307a5257e040807d06720b84040807d003e004419c8631044e0b6a070c0e101be257c8ff890ea45b254c3bb8968a45720dc914c88110fd489e0d688fe86e30d341b852258eba1d7c4a552238cbe0c1a907c08100fe0d3c90752218dee1cba90fc34d073e0db290ec63305c13fe60a18ff8a43718bc3975219a432259c3b5894aa433)) (q (ReplayFast.packedGroup 6 0x13ac242474b8c1e12ba389c07500e60eb408945838072121a2bfc583094615fa377c4a5095215f232ec65d0caa12ba216c0ed09f5108636d843f0fd50f2e36d874a86d70d3c1fe836d06d60f2c0208209014a008a20fc34d01920e8c1b643ef80fe02041b2c34f12950d7634484c686930e4c2558011003a04fc1f7895911960d241ae841f01a60d6408483b1120e1bac2a983bb0e2622721a4c3ef07aa0e4c0ce808112ce0d943a88349084223fc487842d121a115c419888f111a49a43cc87871216244436a86f10e6e190432386ee88b7127c02f442186ca256409f84ab0e26154a1a4c36512ce25641c986e108b60d2447f811f0e26108449f445b86ca259c4ac8393121e047c389894708430d643d1434986ca1d441f783d5033a0e5c22d88391076222c41b8881103e1b844b388cb016225641c986b7069210841ac87a30e2623ec488836107fa1bc447b870f0c3a47da389c19d0b4e3e7c0c68599218110861b2875111960fbc1ea813f072601f40408421083e0d8416f861d0e250d964b3895907260eec1b291cb023e1bac1ac893f128e1dac4a246eba23225b44a8875312a50d9646583ef027e004400e86d90dd60d9436180da8e6b1cd445c496d8ebe1dac4ba494f92da253c4b8876f12d5485692591e685df0bbc21546ed8db21bb28fac095235f017c3eac7d511061efa374c6e9243247d44b24967827e12ac2a98597095604fc2aa88cb09da154c1c9807f0336169c1dd91af03420e242228966a35f0eec1c9838f0dd6479a465c959027e0e4c0ce84ab00fa46bc78e8d191dc63be42a985550b36169c7a583bb031a232c8f351ff86f60ddc0d048cb80fe1b0c375837b06ee0e940d083b11195479e91a88b8a39723fc487876b121946be4ac813f033a12ac0a388cd200d41e62cd855292cf1bac92a4959827e01fc0ce905b095623321f7c13f033a12ac03f83ef20b623362d2855287df067403e83ef1e3a052c85e43ef895604fc03e85550aa623341c98011003a166c2d383bb07de3f2c6e79141205a06342769235113a22e40e486eb074a034a1f7c39300fe01f4040814b1a2e3b8c79c8f4b076e06344ac83ef121e252c4a3495980fe020447f893f129710f41e54949887211c247cc91d023e23da467c3b702962382466c14702923d1a465d23d11811e2e3c588f8914b488c49d459190f61f0a1c9c393117616441dd879b10ff22e43b488b08f371b648e543938b4a0e4a3c7c6e311711bbe18388f88b230e4c234920f095a01f404088bb114e1bbc44981c3113a21fc1f083e5114a228416d82e1043a18dc3cd88b90b221e3a43fc89d08d21bbc255807f094e41e47e58591031a22e48a087890b01164635b86d308d21bbc458920f114e1bcc3a8819d0102047c44d81cd1132147c1ce86e510fa21fc4448881110e217c3888591076e06347de478f917601fc03e808120f20f841f288a511420b6c107821d0e6b227c2fa88b28ddf483c453807f03a2072c44d889d07ce047c83c4393895a129c04086ef0f1e1cd43cf8393060e10d43c9c303048219821c9c19d1f3e020485784ad094e199c1c94735833a0204857807f20b60eec39a847524661e4c23b8433113a228c453811f04da226c20688a08f271bbc3c783ab250e22ea3c7c359087248c43c7889c8ddf06747cf807f20b61bbc0c690c10ae20d6421c878f833a0204857807f20b601f478e801f0022229c1db811f217a226c2068409114209b414a88a32142493411046ef833a3e7c04090af00fe22740cd8735118e15c439e839391460bc4862419d833a22ec3778393034610443c984748ddf1bbc1c981a311961e3c3c9c7930726129c3ca84c691971e4c449c4ab0aa51e4e0ce88bb0dde0e4c0d187970f1f1cd444e478b91ee09b447e46ef872606740d18011003a49fc377889b0352069445d88b1113216642a383a908ea11dc205838701b6044a377d27f0726067437781a30ae222ec208878508e91bbe0ce854b117515c625584a70b0249742bd4393833a0e4c45d4427910a21a21c9c6ef03461e2c48385710f1e068c03f84ab0336129c2bd80f1033210f42138559120e22c445488bd114e06cc0da86d50dea226c44c87390226224c3de83928f1f1d4491691948ae3067445d88cb0f1601fc0d1819b0ae2231c48386ef095a129c46683bb0f261e3c33388b9113222bc4518511252123363a8922d24a9232e377878b034601fc0728199033a22ec1c4819b119616641dd48cb8ea21d5c92a48c780fe0204937478b8dde1e2c45483bb033a12ac25388c724fe161445e875f0dbe497c45c87571175231e488890f0ebe243436c875724bd1e2e37784ab094e168c2c0927f24c223fa377c19d118e1bbc3c592270f06259c4a8478b8dde231c36d819d034601fc04092310336241c8ff873d060e1e2c3bf88cd1196252c4998959129d23360408307119e233494988c49197020418381b5126e256c46592908f17494c4a846ef8f161b6c0d183bb129248c448386ef12c52526463894892cf48dc46b48c78346231c918819d12ce1e0c2ce927f121d259e0ce88bb07761b6c3ab878b248e22e2463d28d0f1706740d1807f118e1e043c5895112ce06bc9299217121d231e463928f034648c44a4d25f1151231e0d188c724621b6c0ce889d117649fc945856f0eae22e425f88af1157) (ReplayFast.packedGroup 6 0x1734332535f852a4ba29aec07f26b714c425753598fd60c829abc4f309214ba60f192e8a6ab4b1435a860d095d4d4e1c38308a6a3029c26c534f8b8e4aea06ec49324d6469206bc0dd0026035a9a6c60f05720a029a5c5bd0b8611ec9628555269318a425753478a721ad29a2c1472609466630482cb23314d0e0c680948fd3203c3f4534190a6159241ec83d010d4cfe0048492a67b4624038533b8e4218da988c2e9264a1f5c3e691972622021a99cc7cb010d4cde1d0836ca66b0e84368836ca6670b448d95331808a4cbe2e3848aa33b4674043532d8f521e9c995c6f70e9d4ca621f87030e9d4c9e2d585d2a64b0ba48d2532385e246da990c4a50c7146663438638821b04348cc531f83d20a1298ec43b25514c6e2b2931990ae210a98bd1ad0f7d4c5601d80daa62700f4164808889a313440575311800a09c2987c73d0af54c3638383cea61703ac0778022a613466c04a53078fe61f6c04a5305813e0492981d1c101354c0640081fca5ff006403952fd83c609c243cc2b710f14bee25b91baa5f34aa447d52f78b72121a97ac48525e71b342e552f18b7207f2977c7bf235a1242910c2e9237a4882976c03f01154bae02491b8a5d30bc413852e78086122a0aac15524b94b962e085c90d694b8e39e87a4820b04148c452e1813e04a296fc5cf09254b7624992db8c9a4ab64398844a52b00dc12b8070a513029409b5271808613ac24552698092025292ec0a501a9491e296852f0b821ad2445c615121e222c141522185d209ca8fcc18d24e6001c04a51d38012026a8c4c25304b60e428c0c0490f96466c04b4ab5896e48824b9c16b24e1259e25a9246912f12dc956488981021d2a41cc4b71071221e25b9268910b4a244b94883851647e2440c07d23a51b5e28f8ab489eb1b5c27a46e58dae4622369c6d30dc91ce636a87388e6f1b5439b487b8bb64602438c34f24b921960409294906312dc4b3437391020dca3ddc8310f7520be418882e902320c440847f790621fda3efc8310fbd0036442800c9003221440048599112221a415c8891055214642c8896905b2164416484f90e221423d9c87b0f65210643d8864904b21ec42747af90f621023d5c8830f550dce4128372801b1ebc00647bb8f7600323dbc7b700191ece3d9800c8f571eac006526f80fe066a3abc6d90ead08e636e8238885b135421643098db60c22410c6dd104147be03f91ee972b1b645ca4b6f8db22dba8c6c6d92319462e36e918a84cf1b74133413980fe04e209ac07f026904ee03f813a827b01fc09e428581020a1213fc08104fd1d1e36d874687a70d3c1e943d1869e0f423a7c6db0e9d1d2636d8748879b0d3c1e6428381020a0a143c081050d0a060408280826f01fc09b408f80fa023a044c07d01111b9e36c86e68e9b1b6c3a640af86a602ba1b6c34d06d9175636e85d48ba31b742e845d38dba174a2ebc6dd0bad07c61a881f0811701f404544f98dbe13e227dc6df09f513fe36f84fe91f7020493746a78d4e23ea8f9c2bf23e5473603e91cc90af21c442b427980fe008413c813aa5b30acc8f852d784421b3c90f52d5808a13a42e4848aa58b14bc96252d389461542439c85910e54b46399864ea59f014c02a8390921f020448752cd8b9e1802965c02901f6017a8efc07d02e200cc04547c990621f2203dc6e318f501e603e91de801f01e4007807aa5931b1c39752c7808a121243cc0810c2a0be414048238b46131a34cc04b1119116e025845a84570dcc34c88791045088e115801504454b1629686b49077203c3fa482786e620ec41347ef910a1fba961c3a708dd49be30b926ea583093403252bf8f821f3644287cca57b084c130445b81fe116a95dc045090d4ae601392a0a30b0d3c8c252b78a56154288cc05700452ebe0409118975b1c041e54b9d975a2e743ae8baea56b0ea494f8116a5671b8c7ae52a7886e4a9c0cf43cf869e10f41e752b1876e2f42957c0ff00bd4ab62ce835ca557287c50a875d143549d636f9274a5530d3c1e752a786f611ba27ec6df09f91fb63f680b711061f82952c07d057a07a4142481d90622072951c4cd0d694a8612687b4a3ef1854333486990d222148fb47e38f82019e44287e280cb019c0008064a53f0e1c237529d864e1f0e3e1887b10314a6694c854ea53713a4271928c90cf0394433529989d24a5e271928ea4f31b7c93c52298af61b7c07884fc8fcb21ec3f2485fa452217a94ac617095d4a4e30c86170d694a460db87ed11061fe283cc52b20f14a3e257928d8c26184435a528b889206ea943c09f01694886295896724421602941c07f095d49fe0b68550a4f71694261526f83de0a1a41cc5a1107149a63a28580a4c700dc086825900f5498632b84ae812301f401e82bd0121497637e83cca4b71854929c2bd23e149360f48220a48f16a41ae523d89421e1a91bc2bd23a948ce01e921983d20af411052178b3a131a3fec8710ff947de40b8322a23318542574971a43e08824b6c52b0b01259e295873d0b3216024acc61523e1254e364872e929701fc05291ee921f185414345858dbe1b6c2c2490b8dbe1b6c2bd48fb87021ac42e948cb82e60772447c355044d223601380608fe721c43f9488b83d20b9241cc73d0b01207e163833c90370d4c1a880228fd7216440d47a3803a004c04847878086))) (q (q (ReplayFast.packedGroup 6 0xa748744bc385320aac8774bc197822f745e583d717a52f065e08bcd07c22f0a5e0c3db07d62f021dec29d077953161268b90a1f303940d040e7819e43e2071c0e701c6008aa61c16d09d6010c06d54c18962334a8d7c049235e025a523c9d30bf6291a98ac34d06a64c52a5fc1730e4a155aa5ec2a9157547e68c9919b23f152ee3419450a9730d5c1248200a6f74dec64a87d7000652de3e680868fe700b43f954b59db6027c76c54b381da008aa50c5e914511fce9a281470fe61f4404350f98da20dba879d4a11e8d2b0615882af21e52aee55d9143055643e255dc2a50542440a559d4af1eae0a7c7994aaf93ca278c28489e891231b0c37640938092024a39bc441087a243a378c6f10e6e1c4442c88908a3b147455d8ac1155e14245594ac18a22142c63d4abb8a3a31bc556851f18e91476a59851d1576146c560451d8a42147464e54b38a0e14342878ac488570c4c117842aa9630dd4376548f80a2026a5c3d48f170d52be15482a3054e3cb2595c5e9165552b62fd85e5191152ae2f185f90bfa2e9aa54c4a90946529e36e86db0cc152960248060a94712a40448015050952861568f2aa93f0104069549d8aae11eca46549b89323742a4cc4ab0706525e02b881aa92b027c64a5493813e052464a5491864650748d24c95a6f6324e8c89272956f2adc36b8c8f991e142c2828c94991f324c28a8c9c8daf146436b8511191d523ea4794910bfa17bc5d15491a91e2ea42fb8cbea91f17e42ff85f317412e1e5c3948f190617d4645548f8be217ec6424b8797162e342f68b86a91b12d434484c0a91705fc2be53fd80a2124a8e9c29105d20c8c40b8815232e466c8e993fca91303bc0728072a90f00cc9f75485827650e409b548382f60b340475481875a098aa3fc465068551f60ad91eea8f713cca3cc051092151de29b81930af951d601f8484a8e7183c14253cd89e64f32084c10908d60772a38c13b00420a12a37c04b092151b607b8141013e02dc3f0919b27b951ae039807501ca4622a34c3c30275519e3a6874706ee1a7492554658046206c11d83908df31be437d84aea8c70bac139546182e21542244cb9308b21222a2fc7a70f4a1afc8c6545d8c2a4b62a2dc5a5098d516621992a88f03074420484728e6f1bc439b465f8f02110c32f8308a8af1b2c37e92a923d20ddc21d91f323f9515632e8748a8a7144c369522b8d96107a22ac455171a2e242ed8b8688ab11542fa85e91901115664485df19090e5e3b583970da648ac22a54518c1218eaa27c6f707955136295944b896e12ba15bc2b7236551262e794478c061ee442254458dfa0a12a21c2b303d212a4298852f23e20a1417b92a8a88300f4440543f894a50f6377857b088a1d229f9d3f3251150ee09b813b0aaa50e621e8870a86f056ca1ac5310aa150ce17391a4a86312a42a8542f8b324c3a9c8c03b02ee02229b7c02927214c3e25b930ea6134c243df488f8c7e18e437c936e8177223c05d542d8a9e50ae306860b09d250a627186b4a84f11b41a354258e42153aa11c1e303f950869a8928ca83f0c8404c941da3362052a0dc5990aa5506629b819ea4430a4491053c1a78212baa0bc6090ccd50563df919b24d150063679400a7e34fc409c541184965042a09c6fd2551504601585bb273246ac0fe52ef89364bbaa07c2450681503612a8220a81714d430c84aea81314d429993e6a80f14d425754058b16061c02884f30aca216ca01c7df274d500610e91fca7b303fc9ec53ff85da02629fec29104e14bee30a92faa7f7059404553f985e24692983c18100a2027c98353f78fae1fbc09253f58aa6154436486f90d691c0e04f84e0887f1c0c21f8748a7e710f409d53f182fe49a29f7c2d10f594fb64278842a6070bc498153eb895e14ec29c93e6a7d30adc3d653e78b7a170c35a51c185e2078c14b91c123494f960258029093a4b7c98b9390a7c719349f0c8730fb94f7e014804927221efc8cd93aaa6831fbc9a053dd830249a29edd3af01314f6602493b2a7af173c32653d58f5e1fc29e9c03509d649c406a80db0d9e042c8fe53d181e213fa9e7c6c70b954f360a181830aca214c42a87ef0f5e04940038490a7970e8c1b653c989ca4dc29e3c5050371135626a84fca78b05849e1c0a502754bbe22d804b09e64bba9e0c13b0e0a0f32425c52b0a9d13de27b84d890931be439744f5841a008a270c1830249132e26584f509c2212442553bfa6e212ba9dec43f0e060f329ddc181260f4c1c09253b98036089a9dbd28d25f54ed60bf8094a767061c2c593b1a74e06e49d7c7fd0fb549760b0925ca75b04444bb53ab830202529d4c09f016d4e9e0c38094a74b07a41598224a7471c9c2768554a743182497dc07f25f54e7e0f785b6a73b4d4435a51998b8e46629cdc5c724e14e6612587b4a72f0e8c08b539581fe4e4e024805ea72303dc02f538f85020a1411a843b06154e361748096a71700cc045538985ae00f404453878fce1f429c2c7e50fe14e0e1d2924aa70313cc247537f8b9e31c29bec2f505014dee0c68098a6f301fc05280d3040a008a9bbc0d30da203529bac5a70aa5123e2e7848ea6e70cbc0ea53718c1a4dbe30586b4a6db034c06a936b8da247f29b4c6cf06e14d9e04f814724e54d9611082250b8a0db29b1c6910e4218ea9b0c49305ce) (ReplayFast.packedGroup 6 0x197c3c58829039e03240a1885c90c3197c3c58829039e032406784ab00fa020478f90b310c2052c86483610b2e15548529579082a0a5447b48618cbe1e2c41481cf0192217646c85972af120a60e780c9019e1ef625585508f17073c06480cf0956154403f807d1e1e197c82f81cf01921e2c842815111351e2e040807f20ea01f478781cf06c241b414a865f20be3e4406480cf0956165c2aa908f082a061c47b465f839e0324067842f895616942a84311849a01720e7c1cf06220e8c25380e50392045418cc4a10985073e18881cf095616942a9923b03b10c460e783190746044c072842f0622115c804814711350c461aa80f50632073c1d18113070e0e2c072842f062212b47be8fa3028e490c46c923b2af22e6c258859d1fc611cc34982cf0c750c4632f808106060c4232fc0812166115c7e0431186223df47e6802d013e051c14780b5270e021a188c457201242fc0a3831088af050c0c088d8885f01fc7fd905f029a226a188c2e911bd073e1d1807f085e0c447c881cf0226417c0729209211e061c44e41cf810201fc217831120ea104c20484170632073c470845720f6165614788a088af01fc34a9095241a1ba2217c07f00fa48aa188c3a30102197c188842f02260e1c1c583030d1a0c32217c41307fe102420b83d50632007c0088017003a068c0e781c1114e227421788bb115222844a486f30ee2165442e886110521ef41a5828f08ad0c4632f841307fe102420b831907460d543c581cf114e007c00880170102007445d88a91142228c4a4831104da1dc488d869522651e2e09f80f50102044c07292092af21e2c812912d1f8200b404f91f90fc202d2904c5971735197e20983ff0812105c1d188e10226197c0729208aaf355e47d181831fc155e60c6818121a548262538081104648344a790d91fce44cc0c0878a91c3129c0e784c68cbf02040898111070e0e2c181865f06190c661d1807f00fa020477e8f3d1dce3c3c47083190226044478f8387071603940a0818111b210241ff84130f160c0c186868d0cbf467c03783468633238403e83a30956004400b8319027e1694904855324ae48ec20a8725245a3d8c4b191950cbe55f45cd9579022955f603e807f1e1e3b9c0408f3d1eba513c0c684450f150c6644d88e100fa01fc7878ee701023cf400f8011002e129c00e81cf082e10241ff84130382131c4538949114222ec454889d0ee209b40c68f631eba1a5418c8f4891c301f403f8f0f01023cf477e83a306da3d4c34e83b702920f44470922b82fa073c91543198956129c0e681c1039e104c45488a11146160418c9223116d55ee396863aaaf30e8c073801f2af2160c0378224a6230a3c988522b819212ac1d1817306da48ac368854eaaf3085cabbc47b00e9240e2ad855f1205252645880228f130eac3c4894890130c8c4048086aaeb13c42bd55738e82065c2c05571a37e0144ab7d26b25bd55b6514956b972a468c0075569881a11d2ab3c099283a0c8aab2c03706b6096411054698a6251a2395c72b0d69558629584b32ac1557e29881672abd556607d9558aac7091c19040a18142037c09255618b2e1602aafc3c3027155760f18274aab705748e75559893e0192aabd2eb05da554aaa7c1490302112407b954eaaab0ba49c69553a83a0c82aa3c03d2a8d5546946944caa9f06dc9d79268aa9b0ba4190554b807a0b4c3d65549807a022aaa3c2d3011155162cf84c2a60b0504982554387460da2405c1e30642202c40b554183c60a54326881104e1193e3278096aa7f004c09d553d876e09d2a9dc05125bd54e63d191eeaa6f1d94627464f8fba21cc3275535893a173c2499533908a21cc325553180564e6296dd2db092554be2ff89d4aa5b1ccc65b552b806e4e92a94c5d10bae1aa447d8865070a14dc95455278c9a20464088874aa4b16ac2e847e380c61f8c05a5523a62e018aa90c3571791547e13f80210275547601987acaa374e9c2c68733030e1f6c42b8566aa3304f4010827eaa2f012c24e87b5262e4b7a465c465119554563fa880f04e9544e0b2938aa7b706049ed81baaa2302a40c78136aa1f0e841b454f585aa183ca7a550d8dc248343028601048a16e4111550b8746033c08a5509830e4c22a83c03327d154161e182828b8b1cb42d281730c7a154c2e285bf2589540e15f931eaa031824a268bad095d4d86028919b235a4d8404b54ff85b2023aa01d47b00a2500c42354fd8936012c279931b092153ee01994f985821eb2a7bc151010d27ee4f989fb0bc627e2a45d1ad23360144a3c809509e2522aa7ac1e907860a12249c04b092553ce2cb84c2837f113c2c781bea9e307a413f54ef815a1362a76c59d0d1e1302a12c52b0b325092a6ec52b1111536ea6e94daa9d70594a1a54e9896613eaa73c3b717992b163718ac4a9cb054c0a690cca9c7052c8fc54e1807e122aa6ec44d29b9537e21c94d6a9bb112c86154dba19a113c8a154d980924b2a532c35714c9535e1d48472a9ab012c9ab499f934e267c28189a0a7734ee403854d38072122aa68c4f128f1533e0c69268a99b054c1558086a997143451754c982f60222a63c4fb156d52f697294ad808a122a5e1c2b117852e26a568b8d0bc22e22984c04926120182874cd091a4e06346804bdd85320a941de911e956752f45594bcb855e)) (q (ReplayFast.packedGroup 6 0x20e41ff80811e7a0a447a484670ea20f5403f8f0f06963bf404f8ee71a3e348c0e7861f12a2235c4a38395085209b4229893d106e20cc93e8c951eba1bd44ba873d08860384186822d06e520e6477861f11e520d639286c48f171b14396805b00fa020479e878b1e920a2c7978289095a4a12416c5e911d91e2e34986c5051212b4abd46c580fa016c77380811e7a01fc78782ef1ea50d2e03e805b01023cf441c8f49106a3d7c349807d00b6020479e88351ebe20e47a4882d051212b431d834b1ea61e2c20b840b0d8a3d8a1a5c4ad051201f402d80811e7a20d47af863b24ae1b2c31c807f1e1e0a4c1db8f2f1286085c1a589150bf6251241ac29b052e20d241cc28b051a20d679783611ea520b600e8011039e04fc27580d49057052c0a98ffa905312c48484827852a0a7488543978d6e0e5a409c94f0dd6488c499924912751ce6255872528351cd639285528deb1bd439c46e5830e423a1d0c68509810dbe1d086cf042e0dba36ac6d5051e0a6489f46d5a2360a9489146c591c623bc3ba920d11e1132e1da8928892b171c31c44518cfe3b2a215c963076b1b141a5404f8ea21dc43bb892b12521b2c9c1404d809a013c1b943a5886e11ca1aac1a324de489a1a5c3a50dd90c5e2a380d48463105c20a88dc83ab104c1ff891c8143490447840938d1a516a02dc4cb039e020402d8d4b1f82353c0498fd705320edc45088a70daa0d5444f40938102016c7e081d51136073c44c83d50826228414e828f052a1cd47d9405b83aa226c0e784ad0102024c02d83d50826105c20483ff114222ec45488a70de610a41a5882b106a028415482a1062e44bc875889f042e18f2050c899072a114c22887590ee2068c92f88bd246222c202dc09303aa226c0e788990996004400b8081224610ac1a4856f114e22b41da882905121b54038889f1d4a0e6402d80270092021c3e59193235a47e40508231049a446a118c0811b7e370c187832b0672228c45b822f06e6209c409884d04621b9424a48298692229c00f80110102228415582a505620f94875911b225e22ec414862f06760892215c0930102448c454842b11420fb41ec88bb24ae229a215c1cf1152024c04091231b7e370c21582e70daa227c1aa8313114e446c1ed8345117618cc258912e8dab12b403e80810742083c16d82e323fa0cdc36786cb0c6d10ae144809303aa073c03e8011002e0204451842b1d4a01c4107832905b510ae0139181010d024e0e781d5113620b445084130126083c26582ef0022005c0388ebb004e021c3e5919b236e0ba489f82cb0962457a1aac899073201fc0408359241e495c1f78b7f087622f445488bb24be2274451875901be10aa177c1cf095601fc04083b7114e0d64907925707de2dfc21d88bd115222ec92f889d11461b541778759031a0bc47028d931c1620e46fb409383aa226c41688a10826132c03f808101260edc4538b7f07a20ddc34e91fc8127020403e81d5113620b4450841305c60b6c26581cf06aa12b4008801721fe078c01780870fa61f2c403880f233607e40ff935f048a16e48b080710d0e3aec31b80490d96495c3d591fd114e04841cf809305ce0d12416c1d511360a2414e828f052a0a6441690ff221643d420b84090f1622ec454910f0ed6483445c482d85320a3c14e81d51136073c44c8735227e0a6414e81cf1132075444d828f0e6a457c1448693105312b431d88b70c7220a43658217073e1bb444f85fb117120a62569251068d1cd61ad841708120ffc1b188bb1152229c379839508521aec229883510b21c3c35b86ed11711aee3a892148997075403f808120ea132c144829d051e0a5414c909120f641b4842878b06c60d6c84a924b113622e420b84092469132e03f8d811afa020483a8f9103aa073c00f8011002e007444c889b1142104c84284cb11520bbc45d86cb0a9625240da905f02da0db41b883a1074a087439a42ef91320e5403f808107b6229c1ac83ef16fe10ec45e925f113a228c3ac80df05d20bba265c07f03aa226c4508413210a0d54223856f115a1aec3e987d1105a1ff426583f28d7701fc0088087005e12c4836932f212115be36880d1243d132e385839f088e226c20981cf113201fc7c884ab09b61aec2a78587247e0744058905f0376037c0c3908f099616644578de3212a15bc19c88850d8a492a323c14b02a2417a0eac85d09d607521fec8a91176228445c86b707fa0e5c21488a68b2b00440e7801d073e12ac2a9897326da075c21b86d100fa0204450859508e21c841704595895a007c0088017094e007423682cb06560ce4925872f0dee22f433388b91292228c45b86470eba45e21a4c3f5241d075642e86d1039e01fc414886103aa48ec90f840708ca16541a441d580fe218409f81dd03aa151c2cd85a723fe492c46c814723ce425246cd1e72091217609f81cf095601fc008801d01aa1554365923b10ba21864308143028e4022430cffb029a417a42ec13f095615542a8801d0022035403f81d50b36169c8c391ff249621740a392552129217692a9048905301fc0409025028e41d23c5c4ad0d22197e391863a839f197c0e780c9019e10bc03f819b0956165c2a8465f839e032406784ab00fa02043c588610cbe3cf4773818111b205147a983610aaa3cbc39684151ebe0a5c47b465f90c2) (q (ReplayFast.packedGroup 6 0x4e9a426c8650d691c0e0a08702906b0b5c31e47b78c2a0a0a37ac14127510c063db8301228e00fc440910727d244ac0f191b305121bd4a08916c86030c047ef46e18a3e2632180c049109a12d41268835061e1edc01f86f522da016424e88850f6a1f1c3df87eb0f7246b41808491220e098427885bb13ae273c4e98607097e11ec3708b9122c522163db92ed027e01240018029208247440ae90d12776423243ed3610f7d0c06180832105ce0ba492d912a86030a241488089225618545d79253254a0c0438381312551213641a916f109a3f7c975885d8fba21cc9eb484d85da3f7a41cc26113ad20de02e800903f920d637a867b22d920ce271853d251d1ede37a916d09623d6a3cec2e7281d1e66346919e8f2716e424146f58f323d6c99987991eb61e4c02591471fbe1bd416b82c5220e44ac01586eb27311e660138df51be61e648b4879d108e1f249cc92b9220e451c2e392d5295a1a4c16584e3111d1e763c9804b26ae458a3ccc0270f2614ac259859722c61e74883879927311e7629587930096171c938904125961e663df948b1fbd1e4e24d9162826704cc986478b848e012401587398dd6018237ac7390dea434239cc171011d1bd69c8904100921bd4a0a936e8e2300ec04446f582fe060484681652a711bae3df919b27191b4e25984c68d8b05349ec46bb899a13e2334c49d25bd198e346861f8942467a2cac1872761132e259954488cf19a4252866288a7029409a442b85f25172214c6d1019e4f2a20ac4ad094e02043c98306882712c489d43fd8a96106a1cec8070f6d0e5e36591fc872b1e441d5922c86e7241c072811686c703240be434b852a42da1a4c2971e450c5e14e909e85df01fc7c081471f2909be0b987348463095c112422d8d7e1b9a0eac07f00fa3e6477781471f09073e221874c83973f7c0c69168838b10ec33341b5803e004490691a3044d016e03e8f6100fe424c02d814321ae04fc026814b22c206d423284b122ea1cb41678424836b02048988fe5229a0c1c17488a280b73f94028805a824312c48ba405b836a3b2403e8f6100b600bc88684b122ea0386250934e80b706d476480e100b6161c040913100fe424c7048fe500fa3d8470380870f96466c8fc9173038a072c09093ab21ad048600880171136048444e81c1032a065c99e41218956129c0bf858106b2229c090826f0f55072e04b8fe4838b02048988fe5271a45320dac07f21263f9403e8f6101c2009c04387cb23f245cc02d85870956129ca45805b0b0e125c25384c281c30204898807d1ec2013400f801105120a5414e910d22ea02862e3822880b7016c7f290d7116201fc849818124ee227202dc05b1162226c0e2889c80b73f9403f9093031a45cc2cf8fe500fe424c0c6917302fe020489884ab094e23ac2c0835912820edc0b99160809f09dc139404d809a0f5403e807f00b63c3c773808105de3cf2026c04f027e013402d807d1ea6104c118840903aa24ac48f842901420e5c26540a1839e0134027807d00b63d4c20988c30812247c03f8f0f1dce068c0c081b511ee24940cd923103960282027c04f113502862ce8f62809f013403e807f00b63c3c0e78011003a0284070804f081648ec7a980d5028a165478f404f81c2028403e807f00b63c3c255804f0292051477e91e11e3d013e026807d00b63d4c20a8925123e013c3928f6281c30284026805b039e01f407083171ea608b420a8f1f118606c448f4317814201f403f805b1e1e073c008801d02920c5c77e422da4ae013403e807f00b63c3c7a98415123a047c47b9187039616a47b141cb8ea2483449640e18142073c008801d062e48ea050c07d00fe016c7878ee701023cf444980a10ea248340708145076e3c7c83c8f5d031a479c1a481cb11f903860508751241a224c026807d00fe016c7878ee71ea6038478f8181045a1bac91891ca845b101c45040e180fa016c7a98893009a01fc78780e10692101c0e588f881c302843a8920d23cd02860508893009a01f403f805b1e1e3d8c116879901c23d4c1a581a307f90286449807d00fe016c78780a11ec603847a9822d0b4e0d2e03e807f00b63c3c77381cf1e3e060439c926f11fe06c4460422d80fa016c03f8f0f1ec603847a9804d039e0d243ce84071256230c494891d073a1adc37986d30e22216443e40e1828a169c78f40a1809a01f403f805b1e1e020479e8751241a253c1a480a1080e3d4c1db8943128a1d9c4a340a1925648bc494404d89560384026813f0142154a026c6c51136102403e805b01023cf43c58f5f05223d2414b8f2f01c20134362835b06c61aec34a8f6281c31b1420b889b0d8a105c1a5923b00b601f477e807f1e1e073c0a08f1f03ba028603e805b06963bf403f822d1e1d013602d807d0d8a0d2c77e807f1e1e01347b1920d01c248ec20b842b014208b60a085a51e3d0386026920d00b601f47b180811e7a1e2c7af82911e921b141a58efd00fe3c3c4a7840908ca20e40a08f1e809b016c03e834b1dfa01fc78784ab106a013409f814126ea3c7a026c8350d8a01f402d80811e7a1e2c7af82911e92119c3a883d500fe3c3c1a58efd013e3b9c68f8d23039e20e41ff80e111a625344a18395085209b422988371066013493e8c951eba1bd44b7873d0c9e3d82070c6c500fa016c3c58f5f106a) (ReplayFast.packedGroup 6 0x25411780dea73b4e8c2aa8717273954f60f1953c91f314ac0b688f8993f165c4ba44318b121ccc64f41018952155206fc0df08620402adac1ed050d56ce3499186a56f165c95b55b19d2a0a5475155af8802036a1a5c34b215156b6396863c8f3b1e748db55a58872199a09dc13b026e10f40cf4f7b829a05447bd42fb85f65692a2bc35328ad56ae1c7837d022556a61a683510441569e0bf91d688bb0bdc22e833c8f6318543d855a585fa0e42ad1c14d02a2397aa34c16728d156868d2864527f9567e1259422a45b48b492586c30aa950e64709209287248faa05c34d281556763e49392ab3703fc8fa51f785f247daaccc3b704ea002c09143f38e1a11341f955978e624aac3af87651481565692a88932845564e1a78351050d5646996945f231a1a743a7558f88da1a541a15079858e41e240fc465103d563600d801500e5562e36793caaa57095ca9551f5809247d2233c6db08cd024e25a8092ab130acc14255878a56522aac2c59f0da5560e2d2945b02da4b4aac0c2e7067955fe0ee83950aad52fe23294beaafb1b6436d87a6aae755cc0ee550385f2540aab9c0e503b1551634a94f6aa7f1b0c23c5539820e003aa81c2b50685451e8a3813ca9ef16a426454f38fb21ebca3d54ed82b60772a5fc2c7068d1cfe17e873f08cd0cfe159833ea973168ca4654ab8a62059c2a9522f86c248ba91fc161247d212e2cb884aa947162c92f53c78a024f1a05dc00b03be02ea027c3b7009d527e2cd896ca93305e42ab548987864822a36c14b02864332913c15b244d51ae0b68556a8c70934a8b545d8b1a113c0de5457869a0362a29c2410bad506e298813c89c3050c270541582e6155aa07c6190501502e1cf8390a1df0a8414790eea7af0edca3153c58dbe1b6c2bf53c383d20a1a9ddc78506114ec6214836d0d96155a943c14501ee0d5c94353a982ea551a9cfc7ef09c14a460c192910e054e6650c8a59270f10e43a65383895e4de638283d0a68f347c35a516d828a0edc8b6533d82ee1542997c1eb0b6d4c761db8126a61b05dc2aa435f82ba4f0a095c021013a04aa085c10b06bd4aa61ff8552a50b1cf42cc87a6815302a4011527d869a0d44113527782f60b72910c5cf2441028e01a8103014603520afc15f0275497e279856486bf0d7ca4f525782f2154292ac29725f9494e010822090d70514945412b82560ecc487482f905e21aa41bc0f70e061fd43f888070b2220da928c0e5015247ba924c44f0b1a06ea920c165247f14c42aa47ed81ee1c0c0a0809f0fd948d61468145076e518c41d916c8acb060c2b2523185820f0c0b194a32a7e0222917c0a502be527a915c165244f14c409c5223a7ea12ba910c2eb0c99485621b846ea41314c49e25201889a06ea27ac21f09e9479e1a6835104513fe60a8814d1ff1472e2328424a35312a431d51058296054c72a50f1a352441414c90f0a3530aac14a9128a3130b3c396863ea30f183c15c8638a3030b3cabd516f8c6e12a42a7507984aa41e28b6c183024d108e1a6834f084545a61a9834f0275458e0f4912aa28f14ec9a3512b850a4c741404d4b8452352c31e5107804204d2868c4a90c7942363718528a0f30d6c11150418d9e47f27efc34106860e9c1314f5b8e5a05cc83c4ec38e662ffa705c5cf0ce61ccc6624e0581ca044a6fbc031297137d602093789be7014491041b596de06d26e1c5a12ae536fe01394f69b2700a4a364bdd87aa2f72560c2a915810ef615483bc971352ac5c446d781ea1b5a5e5c2b1179536061c094988f031a5441146b9873e1e022dac6b928a509f62da827c9afb12cca764d4f8b4e52fa6a5c40128ad15be204856e9a47183ca814d1f8c2e4e7a073c3a301cd32560749274885b1b7c2164b9b894a18ea52fca5d143e1dac52f498d81ca067a4bac4b3238925ce259859f238925be298815b0aa5254621a830a92971cb41df492d85ce47ca13ec70504fa186a495d2010cc108c601b8230922b064423081d8920f0204a0548ff8a5623e62cd855091db1a3c31d48e182c2252a44fc4a10b05165629793e6877f14c40b38554820b0efc039810500e90efe02a8053021a46240074301856a0efc17b827e8397072c25983011d861284a7941cb86023b0c01c84a1090a072c251853d0985072e1808ec309421e1c82085830072227c7ad8df51be623b400c81cb027e05340a390d1211a49ec2d288e1099212d42a981390c5e0644a358696839745a41808ec30942160c2ca88f903963f7c846818721a2056c470813891db45a447685951fbe23e40c381cb21a251f484648f9a2d216541808ec322c600e4250848509c613e447bc4f309322d122cac3011d8612842c18b6f22c600e424284e302fe165493d85a5291253a428e84f3093207045894595913e3d6c1808ec309421e1c820802d22c600e424284db21a2162c07c8fdf0b2a06e4479c0070ff6019c05b48e18b4a2382476c3011d8612843c390410b06227c7ad813f029a051c868908d0b4a04ec470c4c90aa61bf490d48d98b1613cc2b248d78b2e131a461c693098922f601b91a8913f227c18084a11d85228607c81b8913f0c0476191df21a2228444f908d1fbe06044db819b116312cca7948a18932458a44fc16506024e2c761489b858a0222449c8031019221606080228a7f14fc25748818092))))) (q (q (q (ReplayFast.packedGroup 6 0x54449768f5507523af444f84a1099218bcb3fc4b122c90ea601680b100b2126c07d91f502fe075e0eb81d90752045297fc5310b4a1544275903aa1df004c97f4c57855243ba628cc5718a14c7e15d931e98af1d546688c6b0a1a315a628c75519a23142b3ed26b28f14ab6a9d92ad2b6d4c6e0c6931a9583004c00c807495772b0455d40158036005403a567b886a11040ed4cd1999e332c634cccf19a11d563aa8ccb199e59ea3aac75b0ec61d546344cd18ede3342667c7750ebe333ab3dc75b0ea63192667c76b199d59e63a9875d18b9554eaa98096863b0ba418e938c9143162c4505677830e47d2b3ac49b2ce7012ca6a9317a62e4b2ab38c53102c215420afc53b02bd4c669ab931911b156bead783beacdf0594b36c2d1011d4dd63909374acd7538404786350aa959a601c8583090a1b34b33c5ad0b95599616c94c8acc750ac25743238fd60c8a92bc59724ad598635a84e709b1597e25084caacbb13ac47c52e3894222c22d0c5a125c505c60b8808aa5374a6ca26565b8b3a5232b2cc5970a561cb40bc8552acaf1a14263565585b246ca9c1c3d10e0e4e0ab29c027010d16ce11e85b30ba956be0bc80a52b5e482298dc4f3263651e2987d30f2ca6316c3b18cb6aca71d843bc8c6aa61f1dd43b9875b18bd49e6020836104511346acb8a44825b0e2c1bc8114818b03ac09680c509a115ce295930f24f220c22b5c5730ad612bab28c5c7008a0892b27c721297505a60b4938aac9b052c1528086ac971b0c925564986a20d3c159827e8e73091c39c54ff87020dd413294fe8e73012439c56478e5a5052b22c24b0492339aa7fc351069a00f416b822082df05bca7f564385e236eab09c15b2c255906304944cac7f0b9c17482ed2c5958f60ab938aac6b0e041ba80a12c6a0b2c132563b8bc217ec4ea5639861a0cf2b1bc28b1a2958ce14492552c6558d61a8834d0b8e089aac9c60f2b2558ceb198da7052a36eab19c2a1051e3692b18c0f712f558be4878d14ac5b0d441a78dc7121e386a684cd0103023422b15cd2b051e371ab14d617033137266e482eb05da350aa0ec06d00d2008a18ed41d063937266ad82e91b91589e024938cac4b344402282d5014151ce161925586a20d3ca394b0f853e0a2c6de41ada31e49520d4c38106fe0d441a7827f050a185418541a5835206b40d28b0e83532a9c0d48a66ac470d3c1a68a09940628241f08a1c98570fac1ed8c2aac4300fc16b80a0a62b13ac98a561f80fa00fc40d541b869e0d4ca0d42c985922012b01c1e32bc700c4af14d93a7be364c24b9602884705e4211541980721212684c17f069e0d4c6808d09030e04f429b8d26a2d30dfc1c1834f06a604d4a0c9168a8971824a2540a186a20d34050480584ae2012b0ec13f028e584c6b844238e5a108ab0dc1652c254c560bb9314ac3314dc09e561782ce584ab0ac175239d022616c8088ac2714c48b440d581aa0e8c06d43c7911e1c9c31f41b98ff206e20afc0a5078e057ab08c6ff0d69583e07884faaa3f0ad4a8f560d84ce549408c8224ac17173c33486732a671ccca99560982f21cb43c384eb24e24d2cb03c4a30aa9581624b87868f67078c3d9560389b651d29d8c3a32761580624b934eabff1a44aff45958a5a1652affc7210c7d19a602586688acf060c2b3870287e7053c1ab82ad0e1a0fcaafec58b030653f2afdc1830fe557e62a686368ac713cca6a87331086215c2b1555d9b7e4afc9b747b3813e0edc3d9880d2ab957de149953cabeb00ac1259516a88f173c337849d049616eca238492aa471274025824b105f548c96f43f387e620bc310551f8a62059ca8f533f8d960dc264ec6e309e63272437c64d10da21bc8cb87af267e09c2af9c7ef260957c69b895aca79b12649e645658aca1c0a9a0d341268915a6399858909e615a2af7c54b173554b62d6861b0d3a172a42dc6e32a591fde3718c888acb15943fb885aabdb19cc326538189324e02a93d52725f907e62f881f8a6c712949b155eb8bde17f4a1155e9a5fa579e2e79526abcb1aac39740e981d213faa8ac149076e078c149951525c1578e1ab81feabc3162c09255df852e508aadbc5cf0cde1932092c4f3030615940a2885310aa1fbc3d795b70249566614d9598824720ec0914b09876e2c221c8cd0b1a120e42aeec6e31ed1345668a8d130721201601b95a88acf1fbc42985668fcf1f9c40255dbaa86003a9e6c58b27994db6072936cabb30a648754e1d9c3638741c855d7828605347ff55d59b8e0a546da55d39b3636741c855d1a4061072ae7c13d026e05641e654ab8e5a52aaae6c72529551cae38d872aa4a3059c9285207856a0a025e5c6a3240d2f0e5e58bc2ab9718a42a755c98752044a0b5c16b06c2106aae3cb891916321c2f48b8aa20b441473981471cbd06ee226858f037551b6a36908902a2418aae2c04926dd570e15a8ea8a5af095c01b81e925ae54aa5e1cbc3224e0a5488155c18d2a561258dc695284d2c6625f834695bf2b7c58c85e916355396a72900d02a240f2adfc255049e0e423bec44d0dc619cc3be55bd8eae425aaddc7af101956e61c58379022556de0039356ab6356c414c82ab1d2108be1bc822eaa3f0f0ca8f5445a88a44aaac3c5190a2a2fca3abc4b30b2e561a1ccc757072a0772117c3770619037e1cc8049236e) (ReplayFast.packedGroup 6 0xfc41f28c28920b16942604709894612943844903920625a44ad85611209240e48189610aba244259ed1fb21cd2cee59d8beb167a15845fb4b3b97da2cec2ad8b3e97db15742af8bec87b30f641f683e91859332e3aa8ccb199e319a5e1c10b17863cb414b8f3a9fb70de41c5811697bb16f49aa43bd97ba0ef23aac7310ea93d5e3af96789d7f0114b1a4c8f896a595a22ec2b508b91fb601487ec8daf1b5c6474def814a4fca6f6c14d2c39028602280a091af12cc46b44d583d25622076c0ed09a9256603f93c08fc755f48f547e180521f8a2e2c2d50b891bd625493f48a5319a42e7953283fb1bfc2574169a5d60bb49f141578f721f1a085d15f02163afc24f85290f0e042c75f804b03fa450c0ab90cd02d200fc294848509b6440c8af903d00524dbcb3987c10f7e0ecc033919b1fb61bd49c691b92112449c97d916a82af05a4294803f090a136c881810b1d7e022c8e8813f02ae132c81e9089076600a404f80b70fc2466ca678fda905f126ca6a452982d2042c75f915d076614a427494e10d8e212a294c10b1d7e45741d9852b02d201f425984af220607f48a1824d0096125c6f78ded0a5213ac271903d251a00a4417916a8a53042c75f915d076614ac2cb849702d215448b394eb02ee4334844903d27be3f6a0b4c10b1d7e07f48a1915f1bde37b47ab802702d214a44ac85c90b82127c126910300ca1f043e68087027e4b149e9847b0aa245742cb83b2a7a714a44ac85c10b9237bc6f68f5702163afc01381fd228605a4126915f093e440c03287c10f9a4b14043813f0f7e466c02284850f0e138c81e94e525ca051c46690890dfa4fc47ed510382163afc8af80fb207a03fc86684eb11f245741d9495983fa0b947ab810b1d7e07f49e991428a533d5c0b481fd2286042c75f852922060b941238958a7a7440c123816912b309844e2452982d2042c75f802703fa450c8af8def1bda52b495d8497049a1a64a8b804b0f821efc8b587cd235a12d4043935707664f4c27584e30a564b54177928e82d33f6c0fe8abb2286042c75f824d22be127c1de8289004e52943df919b12b1042e0858f57271604fc7ed81fd2286457c028852922d60bb4a6d84b3076605a486693b301f2473481e4169a71604fc0b48fdaa9b7042c7ab8de3a71600e425084850a920c620b4d63d02d24224a4a903c8a534e2c01c84a1090a136c7ed889f03fa457c25a919f06321a242c38de30932072c5b786e3189e14a4a6d965f0765042e6f78ded1fb607f48a1915f2d1e4334085968722d64c4424c91272806020430a944d07655a3eb44968722d55a2625084b524f55a1e7ed81fd2286457cb3fc4992ae14bf617492fca7a746b43ab947b076514a6279947b27da148a0fed15f27a64334b3f8ebf01fe012c24d96871eae00fc8d9944127d20a248819127049600aca9181e300c645ac3e087bf0f8a1a3425a8801235a213c26381fd29aa161c2dc83b329c2225c26d8528ad0f009c977845b07661efc25991ad0cd245ac34688d6aa4700aca91567f8cc645aca30c89f094254942e7849914494f4e7ed93d3012645aa9e9c0791eae4f4c75f802722be126c8ae83b30966167c263866d0d2a072c33486e32a2e173cafa8845108e091488187b90fbe011430093f90b724e9489353d3a2be37bc6f680390942227c331965f020a45ac1d98387070a4c9c27f937f89e64bfe24c937ea35703dcb3b5165a79e153a0e4c5e900c9042e01c813f22ca5394a3693d323de49c4275920900fe042c06d843d259e13d20aac531008613ac47091e1039205528b3c52b28c125668d291bf05ce25648b55165a9ca0294a3640dd8cce198417385cd01b945768af9675207a012c24d9357108e1f7c7ed91d7299e05fc4709088877b0ef4893828f22854506000938ca24b1abc2e55101854607f2865c4a104c10d7625a835ca10f132431891c6a07719844958bac9fb3113c0e54f55894a18da75ec02b009603fc6f5c0632356567a6f4cb6f172e4b9a1d9d68f20765a24865967f1d7a477c7aa802d25fe421c2508fd924f612d48b38de9228246fc1d987d69bd35a24865967f1d7a128493d84b522ce457401c85831bd637a4aa28105039655ac1c293270dc6173c24c8c888767051c3e687ef0962021c8b282a1051e440489292e10766348ab3fd68921961694b3f9167096a5a1ab3fcfd900925a3c81d968921961694b3f84c9092e19a442387c925964572b3fcfd92d12432c03c8f55093a55c48a086932cfd5a1eb2b916500f25a1ab47c4eb2d12432c8e88f5502da16946f58de9085e4b4c9388787269659faabfc1e92889531e2d2816d0aa214b408380a32afe531ab44d68f239a5a22b47cf5522ba3f6497f908703025a243c3849709423af4b46c0272b355a2697f90871fb2060481d91d92be757cc3eb52ff8a6201fcb4484af25fe459c304916509623d549dac03f27f54bfe7ec968d1d7a012c8ae849b25fe432ca9d93e5108e40ec3ef93b511c15a3603f85312d1212bc6f58de900721284a8984851eaa50acb3f5689a2ba129425a8fd922ce12642e796891d7a5a2e44f84a12a4a2892b44d53b108e1f7c3e4805123924bac8d293f92202450417392d922495a1e2588f54ad0b168c26456838c5e4f3a294c5290dc6072ab40c4b5175d4bfe7ec815b22ba14c42d2855325fe)) (q (ReplayFast.packedGroup 6 0x462a136d5c71712330c2f58ba8810b04cc5078aeb07ce27a4042826d13f92ca658b8ae90bd62cb2042caeb010a269a58fc1d3022d021609986a315d60f9ca78931307c6021479d43e78bde2b543518209043a0b2c19c88b316522e1c2d58cbf07ce0d9c4428b1d80d6015a1f3cad5026631141d1923b19820f9c0858679039611b40894aeb95aa107c3678a4890f7032408745ef8d4610a410b94ac8bdb21ec2f78c890bda321a56dcf13028a3c8a2fbcadb15d60f9456b44558bee1152586c36d0d3e02ba56ac5b90d4610a4a5645f795aa17742fb85f3174d2b5656a85e70bd62e8a56acb9f0bfe32f2450c8a115aa32ec2fc8cbc95ab179c2f18cbe9143321464085e1190517be2f785f3198517665838b0b0eba2c321b3c23d06cd16ae2d585d9197e2e8465e46a3aa860e8c3514133874604ccaa186a3a08210a4973436784862212099c43307460d3458e846f15aa0d9c09983cd0d462c7c90783a3086604cc1e6869d06da22844424133874610cc58e846f15aa0d9c0cf8433163a535c5e5859902652f2e1d18433163a11bc45082b31b9e2b541b3920f069a221458fd2cf10cd04ce2148433163a0e8c2378ad506ce04cc969890b033d2b561d1841f01921a74367810f2a560f321b3cad5074610cc450920f163e0f345bf869d06ce0db258fcad5074610cc58e846f1142483c15982f51b9e503c1b3945895ab0e8c219940b17961a6ca2c88e106d90d9e1c68367069a4a2425187070a722b544428f2d0d6a08741218d1e963b10a40e981c71e8e3aba56ac4a309522214796823f23e12b465688ad5163a15845934ad58abe157458f4ad195a22b3c2ad8ad49e8f2384a3586fd28b13abe1d1836d0d3a1a6c34f8429069a52f26e7c3a306da043c36782309143079c0f491ec89eb13d48204885819a22123fbc8a1217a01e489f87f71d5e3f2c1d9914f1e8e228485e8dcf1b9a05b43c3927109d6169421792d32696449a7e5c8a1217a59748168fcb0966228485e859f09861fdc757913f01f6125c01487f71d5e14ac9c9916ba9161efa8acc5cf09e612642eb80e918e11fde25091591e8e1fdc893439d83c60e74a1151599142477c85e48a1914244fa8a1c141037306048fc81b89143126445091430765228697191591d5d21568c987f911411fde3fb8854a2cf184c257515fa86647c28aed42b2b9653828a2c52b00fa05dc93884eb2cd6154498685990df24b22479c187276623cc4504855a34245123fbc5cf0c82227c25085c32a4a215434781cb227e1b9c24c87f6a2b3012c2cb852b22b23d1c7e587570f7e4dbc816915b89d64cf28acc04b033a165c2598dcf1b9a009c89f845b0f7e46b429584af0962124408584f1289650ac3069425287945563ab87bea24f12c4085485591ae0ecc32084a10992168c2d281cb227e42f47e581870ad221543d79126a29f59d48165143a8063f2a81ec58b2079449e89f93812289037602880dca2071b9c5b786bf0c6d43f60c393fea1cf1bfc3a3452389e616242914617808a07a496c82b3281e185c97294bd0d6a1b4411446e5aaf2417c3728f9087570eac91650cd8c1e0a0a100c02b00b907ee100800503f5431e383912a8feb45b43fa880f2a79422684b81871f29420e17892ac9d7b126475e503d8306126492f931910a6001c9cf4b818d3a2e020f8c5af03e13af61258ebca06f00acacf4fd58d7203627a8d45f06892e862f28ba28b5716ac7a88ba10bb62e927a8c5f50bd232ea2d5c5fb0bc217b45cf42398b5608e2388c695250105d60ba87109e5b2dfc1e680a50a76256275cc38506ee09726f2c18d2611120ea0493be8777139c277888e824b120c81b812522aa0eec3144de1884e1882312c625095d037e06f805e999f010c25984a1113e1214366940909ce4efa314c52b24e213ac2599257109612bc36386f90c521cba3f6c4eb24e205dc2e185bd258a59aa092c483206e1fb47a891d1218e453c24c812492d312848d041258b161fb47a88483206e556cb0a9083024a072a3f6d14f0fda431c61689691d7130b601392ee92d3120c91e90368fdb453c2ac8483206e37841dd8de509d61e1c938816d0b4a531c2ab92d30aa2125c75c86f90a5a1fb402592e5108e43f43e491c88fdb51ec7ea448389061284241914f00721fb42c1848509c625a48aa927b09f212d4279915b2a4a4bfa59fc18d268125a6241965f0fd9120e3f68b3f229e3ae4241967522a9120e2418de107763794259852b095e50ac8ac44838fda25a42d28fd51d720eeca3a8483286e3d448418bed22aa12cc295884b095e18a436386f924152fb69b39191299d25a675c87ed12d22cfe03c8f5092d3125c1dd914f009659d496591550f7e46b4334915b2c8245623f6c7ed1ea2431c4b488d725c63ae49f28b3e92d3455486387ed1ea205348a78fd501f201449d947ed807e431c8a78c2d1d721fb49fd88d7210657f48aa47ed985a3ae401f87ed090a125c01f8bed218d1fb66168eb9218e453c07c803f1bc20eec6f284db27f6138c27490830fda4554aa8915b0d2e548c4b44c2da5da1284a3a8c29185a12d42a484c2985b46cc44f86310d2d30a62a484c897db4fec7ea93df21052fae2cb84b309812cfe932915a816f027c0a480b692d3023487e49618c1e458a388c2d90e21256e2eb838b24e9110e221932a9223) (q (ReplayFast.packedGroup 6 0x112cb11406b85d206b499240698b86120a00dc06900da006c204840b2a16155a034c06d0182006c20483f508160e8c06681c708be11a4083920306de087c17d806b00d10bee2ab821f06de55da09ac05500e901a61a6807515820154967813505f601a21cdc9d714a90e5e49189250a2624a2066c3a3003603341b08112819b03041d1920301ce0334250848486cf27442f48a3c86c7188cb334349904209b218ac33b08ee09461c2825e83a728ac528848d146d01b61d181d302260e8c03684a1163d01b606681d300da121211fc1012af508de21a833308ed08ce7cd82f12155085621c83ca841f07f42bd420d967a0a8c1064205840a07b411f827e841b0a44794420583da0a14256802282670d2478c40c98ea61bc2060c0c90182074c03694d2823f315c59e410d89561552064c0c103a60e8c938810e8183006c204840b0aae542c00d84090816155c0738407006e03041288ada8183006c204840b07ea0d3417d80c1038e117c0868469244e01a69e280688183006c204840b0aae01b61d180cf022501a636c86df0ab6361470c806d00d10216717824b1e5501b60368085023e268c3b489a8810b28443b48a0a80db26ec3b489c080d3269c507811f137d006e04283a300360e1423781d300d201b41b79543042a10a4245406d885208cc11b80cd01820ed4011804d129222e428988ac80d30e8c042801b070a11bc0e681c703a611c4099842900d203241cb923b0f0a0334060845300da1fdc47c820d20fa052c8e68f4a80db0e1423781c7039a079c23887950f221e140e98205041a23e4036845301d20ecc1f191cf07661bec55794310e420a1c170420d8ab203a42ad4205870a0e3411f841528c903261d1808500360e1423781cd03a610a42ab406d9396283418a89ee80d30ed403483a3010a006c1c2846f039a14ea034c3a3010a006c1c284710ea211bc0e681c703a6068c09984290d9e4104106940106da0ed447380690f1a1e542da8885048617b425d80c900da17da064cae3076613f4299858080db2b7c1f2869b15ba0e6c42f859280d30ed41b3823080370ed410780c906c62ba400d808509ea0e8c12f91db00da01a40378217040a1a8c3cf85f311e2008a3cfc8b300451a8e472802289eb083c0648363003614ec10780c906c62ba400d86a310421e7c58e83a309e91e7e478882d11b51a8e1d18a47208116d62ac80e915a10f965858b3507ca2bca1b1c1cd06c5032606489b887370e6c2da469b960e2b9c59245ed8d462ca229dc9a5134e17d44cc42f382163d341468f40841f083c064c3a301920bca107c133041e10dc09c813508a610a4056853b07120d34a5e95428037083c21b8133074604fc34d81d30036114c08942838bda228200dc3a3085204cc04282fb00361a6c0e984750f3e1e5c517813f0202581c3338ae5147223ac14193c305c92b9699d94010c7523ae30e82e115c91a6e09f820f086e006c17d8085026610a41d1869b08ea23ac2298a2f0aae50c49698721072e1e549e1866705c228e4572cae515e22c140a2814b1e352c16785815120b12bc614d8b05161a2bc4786815120b52c3678a815120c92c1614d814502963c745788f2495cb1fdc56a8ae515e2422c86781431eb12bc633882eb17712b9679d9073028642c256ac2a905223cea51ccad5021528be09f89b988520e8ca709401011d23ae34d83a302251a6e34d813f27611a6e10783890d35156e517855d1386156c4dc469b88521a6c93f46fb9eba052c847455d8aba157c51c469b874604fc2148557072e0d3437d852d2979083e00d8085026610a41d1846f2816074c0e6869b23fa083c0f49431050d083e1d1808508de502c34d836d020e04cc0e381cd08a6074c36c86df08e20bec21488eb041e379c8e685570e42347417083bd155d083e34d836d23fa4f1436c86df15ca360c6c28cdf1aee35ec1468b3b041e5312572d3c502962b9436f91cd0aae1c846968d1905c20a9c59d4ae5a39a34a2475d3c50db21b7c475401b810a04cc21483a3086a11bc0e981c7039a2b9400d8af1060523ae5688ae31bf636146e283b711d52bc621a940b0d360db4229855728625114a00927095cb0e8c042843528161a6c1b691fd15ca0c0a574c3a301822c32473c8f111ce0132573c3e515e1107e20f87670ea62cca475cb051616144c58348e791ce144c4754ae5810207a44424adb83ce089256ad46d15b528be5228a2f0ac226ea3d0c2b329e117be36c86db0f41107e5988b350eb62ce2042c3b5010909b613695c71712179c2ff8ba4846308c420f8ae50bc22b9a20fc5fb165508c65748b2f0bca2cb2042c429010a08c4367841f0bde2b54575c557243614bc2a84ae38afe2b441d94add95be144c59085e915c52b5611886cf083e17bc21480850f2a155a351c6a30bce17fc5724a47843e10a424246a395ba17a458a45ef8d4608c41d1821f010a10a42f7848500d62c7a2f7c1d307461a8c08b84bf117908c62148231019a122a17dc6db0872502a118c3a3022a0e8c1b6869b010a0ce4351823103ce502c2308112810b0bec35185ef06822b5410e8a4701090bee04285ef06662bac17d85fb13af17a452642fbac76275a042c5ef010a0ccc57582fb0b552bae21a86dd0482502a17dc085066617bc1d1834d05f6276452a83e78bca293a17dc6dd05f6) (ReplayFast.packedGroup 6 0x41c35886a107c61a4c036880509e901b61f1806d020e1a9c1ba86a10d2a492c1bf86ad0e921a4c10f8351069e0cb419c82c91aae387c2e7840905e2371c14382b306c6227a204cc0b184a1d7c61142c9820e0cdc1f186950d2614ec164803708be16e425884088b270dd4350924b16d6307c2f48c1c8aaf0bc4af44453a6be463c99143e38cb6041c349869508a601142ab83e30b72164c204c3750d42492c1bf86ad00da1d24353821f020e0e041a88383069e340469984092b520cc419d827f1a2a0bc45d88bbf0ebe2eea204c21f1a660dfc356806d0e92041c33686a107020dd41c1832d066e0b1c159872f1a2a346c178870d0812309c2f48b728b2712c42abc453008a041c1ba86a10d2a492c3498e1f07020e0c02b8dff0f1e206a229c381020e0dd413186930d421ac42e5869524960dfc356806d0e921a9c10f845308aa010c1ba86b3070612fc23e84fd022a2adc6ff8dad288e33b2229c6a10d62172c1c0837f0706121c24584bf097649d402b8d810af6206c03f88b30342240c70885bb1b650f8e0228453066e479a10fc10700da0e041bf837507061a4c70e83e30a760b2410f43e380da041c34a83750d42492c1bf838307021a4c70e86a70d620f8c25f859308aa155c2e5459380da041c1f184bf07020dd41a7834d06760cdc13192c70a8e10745e08df087c701b467c810706ea0dfc1c183810d2638741f1855704c50f8e036810706fe0e0c1c083750d2638741f1824b1b6e155ea20821e87c701b408386951c420dd4350924b06fe1ab43a4869307c60ce45ac8b630eba2d821f1ce2106fe1ab43a4838307020dd470e86a107c61cbca41821e87c72df45ce87590ed61dc465b43df804e518a1c8c38106fe0dd41c1834f06a604f42c083911a4e060c399858d16a90b4e16091b2820f041c1698dd907be12c432d8d1687bf0d3c1a8838106fe01b418583df0b6a0a1c252810705a637646f183e287bf01b408382d307be3512204c64d184a308c43687531bc10f7e6ee8dd929364ab2169c10700da0e041bf830b0d5a1a841ba868f2b261a9c3a48125249616d4378410787020dfc036830b0d5a1a841ba83830be6164c08385dd05a60f7c70e868f0e92492c3788e2087bf0b4c03685570be6164c08385dd07020dfc18586a106ea173c5b68bb707be1a3c318924b183a17d461143dfacfe37fa169c66d00da155c2f98593020e17741c0837f06160b4c1ef807d006627e420485eb094227ca1efc4b1255a126469042d387020dfc185869b043e0dfc1ba80332a3a0b4c6f884a1090a477c2378d9f08920f7a34dc61d0d621a842e58db7049216ec5b545dd87020dfc1858351069e372417682e92b260a1cb1684a51bc6087a083c5f30b26155c1c0837f00da0c2c1a8834f020e3724ac982871aae12946f185dc820f01b46ad85cf0cda0d3c1a68b6d181230145db82491a82117c2dc86311aae56dc43684270c4212c41f081071a01164e2f9855707020dfc036830b0d5a1a841ba869b0df6355c66b868f2b2609343a4924b1abe16d45ba859316e212fc3ae8b688df71a6c2ab838106fe01b4185866d06ea0e0c37d824d0092033470e95930b6a271a37dc69b0be60e041bf806d06161ab4350837519f233cc176868f0e92492c67e86f18b2612fc4fb89fd0eba27fa34dc06d0cda196c2ee94c1049a0124066821e8cb70e041c185f780ae587a2f9c06d0d4d17762588d0087bf0d3c1a68c03180e0f841ef8c110a9a2bda2edc5cf1bb916d66e48ddd2c8635122c9c5930b6a2ecc60d86310bb6305a2dac5dd0bce2eec3188c1e8b2730645db8c230c6217cc60e455780da1a9c1ba838104be0dfc1858557042606a42c98ddd1a8a36ec2e782f1176d164e109806d1b9227722abc3750702227c132445f806e49f210fc4b11a5d0336176955280db1a1422f80cd0d621a841c0837506a20d3c036821f0d1a1a246ec8265249609342ab85cb0b26243c32d82fa8b2736d435086b10b96371c0158dd9049a0e041bf83031aae58fc39c8b6b0be62dc22abce1f1bb20e041bf837506a20d3401e92190442371c16983031aae0ba4238810b08962d9a036c68d08be033434483750702099435886a100da155caa585cb1b4e59142dd89d28aaf049435686a106fe0dd41a7834d08e21cbc6e6870d0182588a036c3750d42492c1c082650d5a0dfc1a685572a9611c4397806d049a27644e489cd13b60fac3b581ca8aaf1ac43508381035a172c2ea82fa80db33f40368cea88bf0f940664409aaa6011c40d43e5896a378a066c68d0d0a0f9420486890d0a19b422f9689019a0914258838106fe0dd41a88383069e34cc6808d0d1a12113c8e983271a2a2054487919b2865033633686850d121024b44845f07020dfc1ba835107060d3c1a68557006e088411385b9096234cc6808d0d1a12113c8e98d15121e0aec17380cd1a35155e34284090a771a8435884f58b96227a22fc3750d42492c22f8e1e8907128493d445f894237fc371849914511026342866d0812117c10f8d57049a58fc024955288bf0e041bf837506a20e0c1a784b119a63404024824d2aa60b9c174962e88a7011493e44098d1a1a141f2cdd907c712c468b42fb93b227542ed89d2843f1a1467941ad849a092467141079a82552c6a440cd8e1a112c43486208183281c1eb8a1080db)))) (q (q (ReplayFast.packedGroup 6 0x125c46143af8dc624a21a5c24b21510c5e1a582af062d0e96219879707f611ca1c8c473074a10cc09c438b8a6a15ea1a8c38b04c90cce07994b28037038c00d4305880a504a17dd3630f010b2687392450c750a6e12590a485074e242e393312856153441a427f8c821d443398733248a323466285e70bd633341d78baa843f162410f410f8142043c91e82198072022c03686b30706198c44f84a1098a121425284a729d212cc40d8047043109760c3899684331ab41bf874f00da132435886a106ea0e0c37685a50b4615242a38113001e095c2e5918108e6086412e8d4d18a2357a10cc06d0432359a12ecded00da269c20f8da11c2e383407c93b2843f126c2b1421998a235ba0d6c357130106860a18181132d043e03686b10d420e041ba838306a61bb42ea8057021e125c262826d0506129c10c8262821f0e041c1806d00ae1ac42ea86a106ea1bb4087881b116e22d42f088b8827b293c5188511131d043e35883810baa1a841ba86ed00da011413195c7020f12841c08375008a11fc13181068117022c680810f07061acc27e8d210942334c35883810baa125c03686ad06fe235c693947b09e6211c3ef88811a1a024cb098d2f0e9e0684874813c83531ccc2b3413d969a2d3c3218b4a821f022c03684c50966349c1c186b329d20e0435887990ba634bc9bf8d20811700fcb0f93332882022c087854900da0e041c184c90942015a087c6b10d42172c24540a18142369c1c08383021e3afc6ec84b10bee345a087c0a11b4e01b435886a107020dd444f84a1027a06a4109810e827b02846d380e11bb21284036919f07020dfc181806d1bba1a9c2da866f0bb63082050c21f1bba06b41c0837f06a20d3c1a980a10fae3514185805127f2475c12e8dbb02fe363c14384a9027a35e40c6965f1ba902866a29197043e3774050828907020dfc1a8834f25d20c2c6dd9593050e376425284b11a2e378c0d6425d869e0d4c9d3809523b235e40bf96191ba9087e0d6806d0c3d07de3aa8cd118d906b61c081f306ea0974050806d0d621a8435983832c8a06b42e586350c5607dc410847b1ba21bb427e8b910972087c09286e312322e9c5cc85db09e619842b58dd4843f37446738375070616a42ce8d8f022e375407f84f3150907de35086b10b9618741c0837504ba339c036834f069a07d413686a70c82374424f8b7916f62e2c5c78b8d0d7a1bcc1f087670d021c3c42c887683eb1a84a58410f8baa043a0d6c38103e60dd412e810780da1ac4350838106ea1bb42ea85aa81431ac41c085d50d420dd40f9838104be1ac405085cb00da1bb42d540a186ea07cc1c0825f0142041c03686a106ea1284087c6ed04d9041e35883810ba902860f991b31a2e58cc1ba838104be1ac4b2280a10baa2d72050c06d16be1a841ba85e10dda2d82036c06d0512043c08381ad014258ca087c1ad020e01b414481f51bb20a7408741f5835a020c083806d05120aa40d4962a835b041c036828907020dfc1ba838303ea06b40fb821f0352345210fc06d020e0a241c083752a3a099422f81a91b4907de10f810700da0a241c083750522345c0fb8da6843f041c036828907020dd46da8d2b03ef117ca8e8264835b07d4036827f043e0a340fb81ad1a35087e036828924aa041c6d2821f1a2509fe083806d0512345c6d3821faa3a53fa0fbc1f52c4a06b61ba86a10d1e492c1bf8685020e01b4144925507020c14a8e826529fe36dc6dc81ad05d62dc43718dac83eb01b4144821f24aa07d4083806d161e37341498dba83eb01b4144821f24aa07dc0b781f483ef041c036838106fe0dd41c196371a2d07d61ba821f0d1e0dfc342810700da0a2492a8381060a1a9c0f9825f069e0d3423b841d0c5e16d41a6859303ea07dc5b2421f820e01b4144821f1bb20a2c0d48dc6843f041c0368289052e0a8c087c1a91b75041e03682890d621ab4350837f06ea0d441c1834f0d1a1a4c34a86a70e92492c1f1810f03e6172c10f8d2b1a5e34cc14b82c91a26041c13f82851a1a0cc425284a908aa12fcb148390843f01b4349810f0d421ac40f985cb06ea1a54925837f0d5a1a343a486a705120d441a782af2baa387c13f83310666115425f959705f6294c2ef8a4a821f0f8c1ba86a10d2a492c1bf86ad0d1a1d24349806d05120e041a88383069e0d3410f8e1f1b6a34ac402845f19e60cc419d827f1b8e0a640858107083a106cae9854b02f2043c27a8d6a843f01b414486950536087c08383750d42492c1bf86ad0d1a1d241a88383069e0d34b0b840904fe0cc4199845f083635040cc8db91b0e35d42a581812b2e270a204c29b07c601b4144853b100a117c198833b081114ee688829d1b49102610f961700da0a24083834f069a106c2a581790d1a1ab41ba86a10d2a492c1bf87490706043c2048ce51b96362c6b184f581ee565c4ca440987060dd408783e306fe1a34036829d1a5e334c6868d0501ee34040cc8d0905e229c214dc3e300da0a241a8834f069a102422f8331067609fc20e84f5053a0a6a27acd13056236f222fc351069a0114110440987c601b41448351069e0d3468882c9053a10746d2833304fd0f8e0368363851246ca164c2c9055e0ac46d442c99a220ab468d410788ca041a14dc29b1a35087e35686a10d261a543974107869e0d340b9841a80db) (ReplayFast.packedGroup 6 0x440a137c52b04dd09fe13f8fb1276a41ac0c091cd202e0d9c74a823b260a1fbc971885311b20eca1b3cd931f6109fe03c90a284770d9c75d86631fae4584028864d0216038499990ff1ea600bc13f823b0b9e448c14482f126be549c40688030f5e57ac96f464d86ce3aec7eb8663007245842588f532a0e51043d6912321fe0a2417892e9232e21b4adb43679fae0d9c8b0864d1ea600fca2093330f5a4fa487f810b0512448c0f1941086cf0d9cafa90fe86cf51047a983671d7619a442387df264646dc89182e723e6449a326c799224e125c3318ebb004e12d434691990c123f5c87f824b0811109e26d879286cf227c91e86412a4a173c12b89d506ce448c17893f90fba1f6443987af0c9a17f4a9d436784ae00dc0f482b304424b5c36783b527960d1c50b8a4f001e12fc34a83670eee072a13fc60f0c821af424b84270fee0ae434988c3230e18ec25995250d8e0ecc13f82fb0395109e017867505da092415080cd084e0c8235ec6bd2ae21fda35ec6410d26461c29dd5250b9e1284512423b8c82448c17886bd1d7608ec87f802f052a4d7c2e7880d0a76549a35ec45f264508ee349803704ae0d1c1a08435247a0c341bc823b26c91ace0b0853111c237bc0cf46ad85724d8c44445b58546091c2da4317a8564cea099c31702663c6a353cc93299d1a1e11a868704c91a6e29a873b0e12160232dd4cf031a027c9fb45d38ba652921b1c1ff06c63c8a0ffc65b113e0aa40ff8289051e42dc150869b2151196e14782a903fe42dc152810b054242a41e28d9b1b3a0a2402292e50cb61a6e745802728c64ae487087bf0c2a466c8af8fa68cb712842428fa7099e4354b40967f21c10f1630c83c5263d190e053804102f20d8427280da83ff0a2432181ff0542171c32d41278fde049a340c4b30a6612ba32dd2551b1216f42e1865b258a5a0232dcf9b215655c424c90a48c870a3c0ff82a10b8e427a0ffc2a5051e0a8414481fe883f12fc520431fa9ea0c7a0ffc1ff0c1e18f4ad687272146011493881e92ca24cdc11442c189524e8c9e441ff9b16427c8588d8d083d05d60ba906303fe416c16082a91e0e0a2401f82a7299241720bac1ff20b605d482c82c105120c7c82b82a123663c1a18fc60f1a4607a42e380451a9505d60ff905b05820a44831828f1e0e0a3482e81751fea0a24a8e8e6b00520a2c82b8f87049a0c7c0ff905b05820a2c82b82912c02418a2eec6891045158e33a824d2aad0c7ea5287d50bb90b061608f07063e158a30fc58919390c7e0ff905b1f0e0c7c832861f20ae4d3c310c4972ae1187e0ff905b05da19d41608f07049200bcaab9553064239ac213c009102e227c40092f0863f07fc82d8f87096a1a14304831f1cd6227c250803901c212141d09057084e09dc30f92fd20b1187e25a8d731ae202042c9442785823c1c01781ff20b609242e185b91ae635c43ff942320b2020420dc4e317b90c7e25a8f8705823c1c0ff905b049a009c262849708110b060ff905b063e125c2508e6b00963e1cab89065096a0b0483186850c124d843df91c9011a415a160c1ff20b655c4832804b049a19ecaa982e705d2416492d861520ae50442dd91c903be1f043e38281084e20043f582c10c4207ec34d8326863f3e1c18f8e6b0c3e471ca3a86810cb50c7e321861f0cda471c2dc951d1f0e18c4831841b20ae0c7c1f29064863f07fc82d82ed2b6e17cc436887520b2109c400881d29f618840fd831f0d370fac82e441ba38e187ca8e863120c63e1c0ff905b246e106a321c1ff20b609341248e6b20ae4d3c91b8f8720c6106e82c82e91bc6106c25a92ad20c9187e8e381ff20b6190c12682491cd6415c30f92371f0e4194a9283070cea173c1768c208c87471c0ff905b0c86547430f8f8720ca549433a85cf05da2e946108213046a097c343c3770615190e8e381ff20b639ac24e804b0c8619ec33a906320ca4d3c30484b520ae472443e8f868d0301240ff905b049a19b434480cd20c9196e735905f093e07fc82d824d20ce2e5c3718b8d257a2f92321cbe3257a2e2a2fbc6850ccd17ce2e782eb2a4d177e2e782eb10dd17760ff905b264a46948df905905ce496c83245db902246c22e9c7d5012d172e02494a50faa46e22dac6712aad1516071811289eb15242a2854d2531107e998942b2b590f8e3048687230107fe1f19063083e172c0ff883f0b6a417a0ffc4f520ae0f8c83185bb03fe20048d984a1056e0a24735903720b1172e0288f868b6b07fc24b92df26ae4194830856b8d1a235a0ffc3e320c6107c2b58e6b1f0e13d482b91cd0f32541ca8e80331fea419482c8289059a00c40f192e920ba20341ab880325ee07fa2c9c4e9106515ae27a905707c6418ca23879920c9159e8da88788ac712c483144f587c6418ca20841f89623c1a20dc49920bd0f8e20d8e6b07c6038482b43e3883639aca438f07083e3e1c1f190650d2600bc2e784a10072132424284f505120ae482c935f05e22034aa0853b90061ebcaf5953a89eb151c5cd441b87c6419420d95f520ad106e7c383e320ca106c22fd26b0cd1107e22a8e6b083e415c1f195f520c9115625088c2883f0b2c8e286930b8e4cc42a3863e88374c8c8db892d20b10f8e1f186631cd50f8e8cc9057049600ac1f18609096a1a4c7c38409809621f403043e3896a)) (q (ReplayFast.packedGroup 6 0x1b742334b0d859a532232dc1490cb52c2e3e49530960f0a4cb014a3188721e14a27473d8e7a198241dc52d09c653ba31fc52b285d0d8e148836286d74b8441d8a3086bf171c31f4279896e47da0d5d2f50b05069e368921e834b06940d781ab034e29aa072c6cd254500ee0bb939100fa14c4052803b06be04dc6f7819f0f26039498580ef26ee034c13c836a960b2c145838c5b0a0e3152583c51b0a1a314a582cc4f189a14246254b038a92151c2124169a5da49dc8d940bf8ce205a205cc0bf000602e2580c4eb256d2bf63c9936d033d2bdea1c872d247d2bce21f96410841090e2718550847b08f4121802295e309b48c58b8695d32eb40fe83ca86930d245c34ae784923a72572c0810966165c257886512161bd2571c4b11d692b7e1e18159220e0a1a56ed2b715b712cc46d446988d21ea2204c02708112b5686a9171030e3f8a237c37b253d058e86a80f7208902260b1808884a30e9c237821304a12a3e7808ef705223be2542c8f51c0929c62588d9c94971e14a6f49d78f2a275a523d0f11e6a0a4c7a14a398b9e44321a8c37b06a108d611a8950946f12a4a1f48b78c1e22da518c28d27ad17160b985c484df16641374283ac420a0a517c2a715a924461f6891094171d8c5054a2b8a56495a18fc2d5063d0e8625a83a0942308ec89f4a0f894250622bbc4d30aed283621c93ba906f00a441b47b385261eca505c66d18d1281e84391b28ae716642b949ff80564a1a4f9c141252127be14f8df693b706340ba46cb873e10cc1fa847288031b2c37e84010e5d102e20591dc886b10d4ad249d7867211d2184c4450611274e3f791972b31272e37386bf0a9d270e39583be937349ac8ec49a9a33646b4ad049a5804e46ba4cccdbf257e1a624cac4b121c5254e3688370929309342e5492d89623b52491d1ad105d24669b393d528f5240e29a91668437082410d802291f3014c27e48eb86f64482473cb0115fe1d9c58148db8a5613a4271884c91b31a7caf2438b8716065493a48b787860b0ca3845f78c1212d42fb48b580a2061c04a93af251522ce25a86618482208433048ad915a22cc5fb875b17e522ce3b08773180122b65fe8bff0eba2fc2450c24d2a11221622594e68e8b18acb3445b18baa175c2d88745096e199a28fc82f093656744234515858a1eb2065c0cb23050aee0f482bb2ac9096654785150a3e2fa2110c259006e003c00a83a3044102a603f8053015104be097843d060911c61d3833508e111be1d3833508dd220e295855290f70124aaa487995fa123457d487783fa515243ac2c3060d101e1cf840708e121be47a921484831984120866690db31e45c285e518ed2136483884c90d31394276928e841b1a3c31c411f841a047c7a088831e65083608f820c90a7128c2614739862204fc72a88530e71216e16a863e90a7337c66e84b11cf2169493884eb23c2170c21792d30a5a2f7241ad27123c24b549234739862204fc0ba81510e7108fe396823e90530b54af847399caa39cc66f8cdd0e72206e2588e788c8749c432192e4901714bc37c85548e731cb427582c1821a582211fd57b058208fa39accaf19621dac62c45c58b4e1cd22d0cb6f172e122a1ccc4690b410c462588310863354946384311829a051c0ba85a502a604fc39c880b06220e6408585c5213612d418c45c58b4a1904b3f907f1196227cb2f84a12a4a425c074937e8733169464785c50e5a1c841cc908b03961b8cb3f86730fee1a4c64f8caf0b120eca188c80b029a051c0ba85a5062202c409f8cdd220a337c73c872d1eb62334a0a8e77094612ac254852f10361a3c3428e7d172e1d1c73d858910b5206e260934b0c6d202e39c814d028e05d40a9813f2122169440584a3119a1cb4842480b991e130c8e28497212655c483d473982a6051c0a6817506223e3c09f8e3f1f2a1cb42e2c8cd0946120a291c6e30a450c460a383111f22051c09f8153029a05d418887391b0635fc84285c510511ce6188814d028e05d40a9813f0e7220a4040860f210a51cc161872d2b5a23342e184a30a5a360c5ee478f8c1e0b0cabd4739828e0c448368311029a051c0ba802d0f1e202c849809320f61ce483a480b88a641d23c7c49724f612d483a845321250ea615082e910150c460a6814702ea054c09f881b062203ec016849f27261e3c1d487be8f1f03ec01693930f7e20d4429872d0f1e2334251927a8f1f4e4c3e387eb0b4a1cb47ad88cd282a128c254852d0a5e11ec8e295ad09f218dc144866d0d0a1a3c3a391f502fe07642ad84470f1e41f2188c0fb005a0c442e3934f092e4e4c3df83a90e5a0b5486888cc875359d43ab83b28623449c2d28311096241fc23295730751171639685c509522332188c04901f600b4429831090bf4b149114859919a16562ca90d090a71efc258849b2cea56f241ac7572cea41ba419d3170cd120b637185890a4d207639687250d2d206e0a6814702ea054c40d8f8f1eb659d47c9481b828e12c47ca48118a5a14bc9f38636900b32dc65c876b18bd200e96292968f3f1644aac479386f60ddc0cf4791874621ea3c7c249064d1d3e02184eb2b5d1c3e39182c329751c2629585990ae6153a37dc5cf2a4a330a379ceb925851bc6123802b0b951af637c89528c9b0e141bb82648aef15dcb074437886e067a1b3c6090d0a) (q (ReplayFast.packedGroup 6 0x48ba593c53100fe01040b08def16e12c8e33d83268ff705143fd486b828a162c3fdc7fb10d5028e9448def0146067a58ec3830702525a587c49726112bce7328ec701f23a2a572c0fb20192afe2dd8e4295730de41854a65849216ec88049f381ee27ca52fd4b7107d1e7e126879f2ca52976147954c94b70ba41268b592ab1295e2e68ba488d3169c39284688a3313cc55f8ca70a3232420c8c69f224905660c883c102b1291e2868ac6948751249c04135904208e409a4a3f829e2992519c7931c09289e51389910a1e28ca290cc73157e14846534a2d819e151243dc24d10f5223e187810f05964b544474a1da85645ba50cc6730e69223e2e38ba3111d282e2e390408e6b1d446599387248a519c39a4423884643c47ac4777830e22049d78c1c8edb439c3a38701095d08fe167823e8ebb08bc1a2425984b21db2333d2450ccd0fb698783ed0eba1ddc3b28ccc8ebb0fb49878c670eba318a3b9c2e922791d8609691da82b3056409c43dd87ba1dcc3b08b3683a3153c0e885549413173c610435f85960d7a500cc5725062dfa402cb9726611d6e3ad880514aa1d7452c475b948a29043ad8a3e838b4de40e249ed894640ea4ebc675244117ce2968b1c8bbf14ac572442387aa291a128c33504a108fe211823e89af0a442ef428b851617ca1a7c34f09ad1c26254870887e31b6c1f847a38c1e1e8a072c6df01c91cfe2548b0e8d171a2c39f47f586b22bca11ac32f0469103e20789d6815714cc05545bf8b7e2e7a37dc64122b119c632086fa8c2f514ca94423f82f208fa2efc6710bbd17ce33a85f28b6312a48ae44f7870a16c2233d6490c2d0e3614b87f486070e341c4830308cd02ae05584f684cb0df41c6826493d7289c51485e1144927a655c84d881832dfc06048bb93d227ac3a989ec89af1c1c26b86b48eeb28b43ba8f572a6d1dd663f8c7d0ea631ea3b7c92b15d2198221acf0f02923bf21f5c43507d51db6548958717cd1d9e3b687670ede1dd452d476794361d9c50e487f90fe22ea268d2ab2b2e13443bb8a5c9223295452c875314ad20163b9876114b91d8e6258a428e131c2438391628ebf004c92946678cce1d7c3ba876314b91d7e52a875f14b11db652b8a550ed628623acc46f2b910f5e1eb8c4118660f8463241c5a77a07145bf47358e6a1d6465a877518b91d663b7876d0ece316a1f4c75507d11b2606086c88eab20147ab8cb50eb2316a1f4c3e903951b260e5959714bd199e50c8a1b0eb6287a1f5c2410606199a1ebcc2b187a0f5c62340c1941203041ed83eb14010fc6364920487db4c3c8f28caf0ebe31621eecb230eb62c9a1ecc3d91782244461a83dd188507de3aa81f71996282c3b38c6a87d32f1c1f68c3907d231721f6c3f107da30ba5e3cbc717ea0fac5eb43d9888e0f645e047eda62a1fb22e9c0490ba5315e38383cc98ab1fdc1ab8f7898a7164424b92ca98a30a24b1985948f3f1e7c3e74c4d81020b6a625ca3f0ece2902622c2930fe91fee3fd87f90fde466c9334c2785d2061cab34c2598463ec41528fae98470aac15087f693df0a2caa647e7a3fe076a0fcc1e305260d5c01881f88e4700c41ab89ef0fce02f2341c6bb09f214b42aa43998d061c8c1cc4c1f8932246260ec58d240130662758af680072c7c8fc80032671305e23a89b48e4f0dc436887270aa930468d6881493b7061c4ed4c0b893230160288c04981301449a14c07866613fa443c197110d3016a799342980700b40a6919d274d0c8e191938c98030ddc1814349893a1264719425f84be0d223c1c783289d2ffe2f293fc97fb0b5c5f44315874e0c521f3c07f27d50e6e1cd85fb07cd2fc65f88e4297ef0dd41c082652b512fc614f8e4892570e14410892a97d3171c8e14be58c120b5424a485b8b8e216a5f1c2b105521fda5eed42b267604925dfc151177d2f2e0a983112abe042a5dfc14d207d2eee152828f22512ede712882f1dfd216e396885a976703b455b44ed89da4f225d6c4eb258a50842574bab82b647fa5a6c68316992e9ea4587bf25412e9696a804509164cbca1440dd8e8603725d1c4e326612e8629596628c1b1834a034b9f8c164cba5cec4d309f12e3e30782c32a092e2e23d854e970f20c431f817f09e259f48eb4b858a622eba5bec7210b4e46a42f7942d0c752dee2ca855496f3027c0a480bc96eb004ca424b73859e51fa59ccea9021639e4766853716712dc6985819e81730d5c0a980b8855f0abc155810a96db027c58f4b6b8f7e4b2a3d1c1650a6252ac2a9862d0f465212573c24d15cd0c8e3ee82e906452da607b8b67805259da5b2c52b096e242c94d4b6382fe049a5b0d1d9030257ca5aec5cf16552d669ac87c68d9f1b3ca704b1f80a22c7a491c9230f7d240e728842b1c891cf625b873c817712dc4814005800a02ea2c2c38f071206642c24b5581ee3bf245bc53102ce22da5a7c0f71ef92bee1b88afa969b182499d4b4b921650aa59ecb2f024a11343fb47b380621eca59cc2b50786546259ac39f06d1002e00595e292b302946f78958966712dca54890a966300ac9774b2f88923f62596c2b90c752cae02882f125b92ca68f98f1a964b0a4c9744b21aa1e576a0fcc1f92c052c7e6499342963b0594056943a961f431c1424123824609d2384c70707a11b76392870884f309e497d918488cf) (ReplayFast.packedGroup 6 0x17141728ab317c1230e34988c32bde1322325c66d0d1e192c3998124957b14ac25988d7111219b45958f388c733d7434986410c71157ea9d93811dd10c6650784a1113e1aec18c4557894a1a4c2ab82cb0929155e2508693094a46042d28641157a155c76c8ef51dfe3bec5db883f232e2c9477b86912b660ae42af8f04957b1a4c3208e331dce3d747978f530cd220fc8cb8b251e7a18e634895b305723d8c2afd5250592382a2abc5571c4631b476f4557aa7620fc8cb855705120ae42af92e918da38b22afd53b108e1f7c3e48843109e211443985cf1c563cc479480fb2ab213cc1788b2b0bf6194c2af948e8aaf54ec42287b9094a19045be86390b7211eca92943725a604fc2ab87510ce631b471d47518b9e4b3464b85131955155e7848c411e6108ce3378233093a155a0abc24b0b76018c0ab86068c03478cac845298a5238cc7af8ee71eba511c3379083255a3cbca9a8f3d05ce0acc399958f1ec514a62e785a50ea214a47758f011eca38dc7a0953b01f613cc59582f1108a210c4238873109e1f243ef86532ab2523c2fd855f8abe149a294c66f0c0214a48418e231dd2582c77745299c5a3cfc2948f448c0319bc2e78abd1c4654d496d873105ce180255ec66f183a420c1738e2d18fa18023a8c7511dd63c047b28e372a7603ec2798843108e548c42787c91e6620b4aac82b31eda091458d47518b9e169433787511c463ba4a9a92db0e661cc417386011ddd1d4633780810b9e16943208c1d2a760b9c422884710e61ee43e4864b0e6218043a8804503d20acca868c072c1a2af439986e31a5232b465284670a02138c64c4abd856607a40408e3b1e0a3da4aac80fb09e6091455e833d003649323a8c7510e6631e471a47519c76511c79b46018d2a31fa292c641197e14947a28f6d21063bba119c6410b9e155ca2392db0466427a2abce7f1d02155c72045258ea219b42cb84b30a56190465f81950e62180429295351c651806a9a8e36832b165c259852b2ac215ec0ca927509fa321c46c884a8a4b173c3718cc11986388c76c86692a6a03ec42288430e621ee4427857b0c02181427885249987173ca9d9083108a210c7168ef70f72213ca9a80fb0c02181439895750a49330666090831c46511c76f4cc19c5a511c7944cbf8a56165c259890b0102241c56e88db095e28dc0b9884b11b213f41c3819510ee558265ec2f118392ca617382f11651299617681248d1743548ef8f5e88c714c423144f79002299217ec2fd09ee1a2a5e3d1ad29a1154ea5790f288c705942a942bb858e095c1bc837708c60aecb1c430dacf60c32583c257006e54ac159958b2499224e39085a70a9d0f5e4b783d68b034da41b884e929a515fe5928893160d15de08c937d264d14ce76d82f11e1513ee2c0857f0a6614d45e3424389f615dc12141af835e49a2391c09f0e45172e12685ca997732ec07f80fb201d32ee82380f721ad32e648588da95732ae49b245cb8052172a41cc30f049a20e265ac1430e7118f630782c50c7932ce3ea962697b318b45ec43a382e61194465957307460452073c173059e1cb48e588cb01ce591a4acc53102c22562093c3b70247060409387d702464eaa658c4b11d15048e00480070245328e3ef93aa993b052c39c46918e421a445004c9382da51aca18957e99230c341c381152cf52dd6298816527f62dd42a94c8da0324f7c8364c5198a2598c2aa4c8782e623fa3f8d42b286d145e1588e94816b054c74a4031813e00c41ab814924e61fc43f280bd0a2e02d206ac5bd01aa4b14216939c990b3edc854901d27be41c21a5c34b02e927fe07b80ff2031274e0a281812756274c3eb47e993fe1fa4afb46cf86e213a43674b4f81fe2d3a3f0c24b0fc10d2e085900d02c60d2c3f090a8990700ac014901e990306048444a8986ae2a2263fc46d1ea131f6398953498f708bc3764c799dfe3cc47ae8c6d81f6548a5bdc2cf0e5a05cc5bd45258b7217d4a5684db0a4931ae0c9922681d7557ca3482f701d516562ca855298d3169c3908c4698cf13aca4c40eb81d6067a632c9db24d12df63488b7c8fc3027c0a483570fc1317e275967098bb3baca6c8f00978f49d4a5e4b9f978e2e7c07d900696b310b427d8539026d1a1e02291f30b8e0afc0f4868704492cb617892d095cb276c5ac4a0b89623992500c60f1659035602192e701aa282c06d416382c603fc5724705879a1c145004c598d524be262bc2b90c1e01142e391f3092a0cc49d24b8fa1da4d3c89a495187120f4a1ddd3310b8e0eea394c2b921991106a3982c30c1e2e3c1e18285004207b40f7830b12a20e241bb8441228e1ca4ae8863c989709242dd80312b2907ee2dd81fa978b0d5c2798bc4988f13aca354c41813e30f6a3d93d524e530e631384ae986b0a94154810a986713342a74c2f86ae054c05a4c2b8492507a610c15b213528be17482ed1e850bce51783bd05e52026152802d02a6202238cc7190c75291e176885d237d1e965ca920d23462dbc9dc45218a42143c52343d78f4a1ea48c283b507ad307624c92ac97eb554c19080092602205a5f3c5cf09e6328a5ebc8470fbe523a051c16101452f1e07f8b9e9783128c2e24b9fa17e3ac407b902e96e31274a374b3782ce14c459b4b27964e23825acce41030638fa04ac9db01292cde4708def131a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3304a918c7e998312cca6e8cc119523ca22b4c05106924b7c421884710ae1f7c6688e35030e15a4a478e3b05e21a447164cd1896653746548e2c87870f0c64dcedf1dd6511c7114b558fb2125c2c8878716aa08025b3c0ff1e623bd44aac49f16cd0f0e1e1895494ef2ab49e88a7698ff31fc668495580a2218c1a48cd112aa03fc015805f16a31efc8d6866892ab0d2402888ed1c6a13cc4aa81870b161a542d18b5127a2326a1e1c3c310c738ccafa8f2e8787022c2cb84b30a56218c1e1834919c623b4015916b2729338e0288ce2976f00ac5db4ce392aa33060158adb8eae1efc9ca49559c6e38ec96f85bb0dc633721e1cc7f0785218e04580510b2e12cc295869517d6125c1e1886311da00ac8b592ae91db19bc71b486381161a54259859717d6125c1e180510eae1efc43188ed1982472471b48ed8a56242c320886511b617442a793cf091600949ca8e370b761d421e1c52b121638ac79993e519823bd443288db22ca49c2066c08507860332358cc73097a31ba066c641019a2df227bcadb141d03363588f491e5e19d4124828b1e7a00047af860f05da01448df80cd0fba0a2414f87eb1ea60c94396844f11da3d8a000c2490cea0a8c27b8001019913de12482ed0cea0a8c27b46b18c821284507889f09c613a4a9286b10b7a173c24c967f12aa500c0508d191e9612cc9aa46b1941e00e425081ab0d621a9424c967f1952500c79c8adb1e950f0e1e1864116f9028e29880a296fb173c5be43c3a47a0f0a66fc5971105337642287b925993346a018f308c731264a9d43c3810a0f0c320946087873cbc77e83c31e7a078c17880510b9e47047af8c9f1eba061c981948f05121f7417d88732bda3d8a1e1c3c3193e18e21e1cf2f1ebe334411d82b5094200e4971966903563d740f78285240e0f0c1738f0f02825252668c66f0b760fcc7b186950b4612842644ccd8932173c32092e3063213cc7b290831e7d2f862e7849917c12f0e1568bc299971a4c3c74cc58d2a5a12661c4a1141e151c2644cb7983a3d92656c067232e00141384cab893232a6a9d926b27f132962cb92b70d7a220a64cd27501e255823bacc0521811d963ba8755160a141c3b887651951325ea3a854925d91ece028809f187a0ecc3d990b498ff126c7154c7d98fa15f2594c0491df22c6e3ab8b6a901705cc39688cc8bd719dc96843098b4a23341848a0d03b114967a486f11e5d052604f8149016e4e1493941d78b3614ac0ad95110326075a119c497048a17fc2f5800f2a7e293a042c0850a4a08cc4058a21893a1264743480ba39a544c0ba938b02f6125c458880b136e288424c8fa294430bb424c900921a6524c86449b7893242fa405d38b02f622c48e695132a3a1904a209507290e2c84507889f0a9a15245c084c907a21a5419c956b0c971d1c36442338a4a47343258525101608cc1a5480b9f463dcc2948e40869755c485f8e830a52401a119c03f28822c349f493ef23664fec144834b04663e9a1a5c23300a20d2c745464b8a4a4e2ca898561941e128497185490336175c37289b68a4b3c7c24c8f1f1dba14ec71495712a7614a4afa8f1d108e3bcc78c87df23ae46949fc817f05ce2ca478d88e11e464b64632866f094a3c84a9a85970e6225b2042c0790a4a581404285a5247a192cab88d011a061584711464b821e346471795f5106a3caa042c30f021e581491e80851c46340c2d28561abea20d476f4085a47a05b42d28109061e192c63c87110d2a0c3c0b685a50c821e1c275965d24e2311c25d842f10161db4964846509a234d441a80848a4b14942b083490aad1cd639987348aaf155cab88f490d1759fc77c85291c5d15862928a210ac2126477345618a4a288432084991e9215842e7868b163528862d28a210bae3b9a510c8332ae23d22419c5a50baf283c97184a10d76288c510850b0a122614a9f8a288a4b175c1a485248aaf3b9c76c8e230a53012c4194525861e043c2d28525238a1a4c64f85570991149629484b311ae1e0429245d798fe095c320853b092e551445e956b00aa175c2e7952f149d31fe187810f0b4a190429d849711625514ab58c7f09921a4caa2889f007206ac5c086a50e8e041423084d098ff12647b1453b8c8214ec44f44f7819a0c8400484f7102d259665b89650ed90f3e21f83cf293d31f6184857a957b12cca6e464ba39a31e43498f491dc61a4c24c85cf27fa2af44228f4b10e6192a63cc4eb2b05310634793750946516a5dbc6e302ad02162e793fd108a1ee40b685a5239a13acb2e927102aa560c2dc866d1656180c12280850d2a2bac23288cb03b243e422e8cc11e81281e9c58a0f094215245034b7d9dce12649718b25863213cc774465189e60c622b0c5a505da158424b8499099613244298efd1eba227c3178b248ac3173c33a85a505da54ec422884710e61ee43ef8651291e1cc40bf95610b9e1904250889f063213242dc85610d1e4b34aee8f5c8d174b542d2830f0c82283c250889f2cbe138c93184c910a61bb403686970d1612646928efd1dce3d7497282ed0e2a2c96466896f027e5254787468b8c82227ca9284a10b9e0c6463b8c890a121a2c77382ed25592c6e2d2830f0942227c58d84c910a6549424c86970b8a3bf47a98f2f05ca2acc2c095209637169418784a1113e132442995250d2e) (ReplayFast.packedGroup 6 0x9fc19983731c96511c7f14373807e2c3413f83330346473408886cf10c6392471e80f9035909fe1998fb31f6e390c33791cd1eea520c13f814f007e0adc9fd8fad1f1254d4334903d076e1cc441f8fb516c65582093c3332906068c8e68111007e1b3c8d982b727f6049c11d8373074a411489790910fd23b1a1d2d44723823a921b9ce97093a3232093c28906e60e9408588631cf2049c75443a58cde0ed41d28cbd1d450ed607f824b13220cdc4bd43a58b7647043208e5b01f20d5c2e78aa12a4a2a8a1b9c1a306e63a6c24f8c8486e70dcc24f93e52106404a1b9ccbd1d210cfe07c8a888667190417a42f78f5e18e217ad1cd00661eb49fd8b0d2716541c97184a1141e227c2c08c970a9a2e0426483d10d2a0ce45b7864a819b2f5c31c409b8c8212642e7865080cb1b8c24c8cdd0c71006e04280cd0136019400d8e231dc63b9c15dc0ff04f7127c13d401b80ca340c00d82178d26223a032c09b003601949cd934f092e155a032c06500361a4c04d82171a4a223a10bc693069215a424980292736341c447406580361a4c29584b30b2e242c447401b8136006c7738e2301fe085c77182bb1dd23b9c24f824d1246019215dce231dc63b9c07f88b1092e09ee1268b5100c9085e00d82171dd23bac04d866f1c463b9c24f858b01fe068c02592df2a6a210c39988571dde528c34a85a31db62b0c62f8110842f006c04d8e231dce03fc0d18216846b163c84642179dd619bc2cb84b30a56388c7738d010c82173ca9a8731025e55842bd80f109fa1aac357861b0ba212bc1b988d0835f38d471895e11c4d006e04d801b061e18841a487870aad006e04d801b042e0d240d788b10575085e71993e50de106be00d809b069222c40d7823501360d2445881a30c824aec0228787090a0bd4a9281110d76085c65b851d0d2a162c5c9886c835f026c00d88b1056607a404083490346190496a92bb008a1e1c242810f2a4a301c08884e3012e147429e81af095e4a4c66a85291a0d06be25e89ea812f0ed45c9924c8037026c3208497021e006c7178f49033a1a2c2e78639057613ac93888470b2e18a442588d72a4a1f7c51e8795035e285a00dc09b008a125c00d8e331a4a3d7c337953b21064ab49f29535108e3cf41738efd0e621f7c04081e908ce4b64275888124d214b49a884a51eba05fc199859709f5006e04d849703460cfc00d8097046b168c10b82f128063cfa04bc2f5012d085e10b86730cde3db210bc5cf183a2cac7a0409780a2025c3ec87af0abd040655b80e3022d006e02292d50c82020415981e92c1a301c00d84050b4612fc2d0876d05ee09540808235074a085c1e2861904f60f641fe841c87b34b240fb83d903950f161598081095e14fca21854108490e960f4804525aa49c4a568d1f04520db42718547078a1ad40fb8d3482030bdc12a81e9056601143d092d9068610cc3658473074a08a41fc847b02010bde1598045274a49341a0834708f60bdc20586cb0d72040426a4405808a10143c085a10b6a0cc426345b583d20acc0408045274a493423d8ab701c64e5a202c1e905664b543d092d9281e12a43c085b50c9e11ec2a78551080a1cba327c04524e252b4114933508024aa22dac2b3008a4e94926847b0802153a00dc045010207a460384970c82129425d84b909aa4b6499482e70036463411a945f07da4ab47b6401b83d20acc0408045274a49341a3847b076a006c55b433f8136068c320812f0136125c2cb82f50966014404b87d90f5e5344295857b0e620cfa299c935126e142c462433f812e1f642c887dd10e6193c32988ed01fe179403242f585e238b429486391dee211c62f87df27ba14ca097c597096614ac485804525aa020415981e9109a236c56e80ab295a212c09782f705ea56fc02b924d00460ed43c88bb2825f12cc48385970a56242c3d0812f080a25b49648741141a1a54adf833e8833168cae644178b2e12cc295808103d2241c2578a37066613f493a869f10964adc39784170832493204dc09b0b6a038477386410932173c5928ee31dd63b9c24c84d71dc2340c68084f68b6b026c2da80e11e923d7c338c2ed237e4f84adb43c3830e0f0a2dac0e10b6a026c24c84a117d60aea2dac09b0c821a5c2d185258932175a15dd67f28063d2a0a2c5a3096614ac48584a12576283c27192e50e7632642bd409b806e190412b81450d260b2c64f83470682583417d879b270e0b9c57884970576026c7748e0b1ddd0aee7ae8e0b1ec5026e2d580512a76211c3ef809b030e3da433986e30ce105163208b7d028a19042e78257006e068c25092d5257648f497188bd001e005423c95251eba005c13681870a8a1a541bb87931ec61d343998b56828b095c01b81a30c82128491e88bd001e005400b854505762c1c66640cd810a03344d481450b6a38cc7a48f2f00921494975824716a91bc63c38efc8b6b05142da8cc12cfe38ba2dac14519361bc47198f491e5e16d47af46f199a20d2467186f1288e3d32671d67f1e55334671b8e2f000238aa0a2c14513533b9c76f8e2310c703fca914145828a218a324d67723ea0f0e0c08f10828b19241e14127828a049a324ccc10ad1124e07f81a30c8259dc9ca91f50f7e05fc0c0919b235a26a478891a527f2124c4708f3f0c92044434882b905922b22660c0ff0692)) (q (ReplayFast.packedGroup 6 0x211c3e687c90fbe06ac1588253193e1a4c8e284a3094a0ff465491a505ce02d48098729269a406c81084210232382a05ac499005a14a405a808684a7094c14f42b18b4a05cc23295a703b10a7e258901c84a74b2c0f8c4b11d3506ae31c88470fbe1f2442287b9093201442d28641051207c40d5869305f6471426493210b72549423d87510ce640849658e9e83e316940b9846511960764ab9811502fe0eb4ac0948e835712640ac8529202e0ac480e41598a2e3a6a018c085006205640d58085005e190444f85b92a4a07c41768675049207fc5fa41f1941e12840508d91136e54ec41f919726be42bc27b86bb26fe43020d5c6410b4a128442984c9035605cc0f841ab9846283c97186bb113e12842d284c9007206ac318868f0b422aba0d5cc230942190444f952505ca2f820acc1590c8206ac0b985a50942214c26481f1903a23320acc159035607c42d284a1113e25bc31784c883e34b8cb3f901520d2307c87b415985ca05620d5d67f2141056655d86410942227ca928be0806300c40f881ab010a0c3c087829f0a6205641fc41f1806202141ce83c50c8204ee01c853100fe128444f8a0f25c61a4ca928cc3099228042d18b970a9209b412d825303e202a42a290ef02750e761e2829f8c82128444f8a0f25c6549435d804789624dfc86d4031810a00c402381ab8e5a0b3c0a4c4550d262e6a023c30f021e011c0a484b1201905260ba84b125c6126448c90da808f011c2d284a125c60fe44658385015f12c437d904a808f05cc23280390c820c442d284a1113e232cab9954524f606aca928191172a02bc25385af283a17b2018c29f061e043c042814902fa190401c84a1113e283c2c092e32a4a1aec01884550d2612942538cc30992280431d85a3172e0a242dc8175005e10141368311013e091412d825303e21514039804708160e74858440b86ae15fc47390ba806305d420284b10062042a202d37f201500c60a584b106ae436c0188af887a30f441d943fd8e4211b435688930fc64cec3d483450d9a31ea1e8d103039619cc3718589195d0aee52f93808293169432084a1113e283c97182bb2a8a55ac26484db0d76153428e8693039a0fe45c083850e8e1d940e580f502921bec8274149805e12c484e814922f90a7e187810f010a0f4414f8531078a05642d280e707f300e425081ab0d4a041214fc29f08ca05cc2d280e7119655cc0ec80390942227c971954524f606ac09a819116de43e425385af015e0e14a0e85ed06221bec80d43d18072128444f8a0f25c604d485386bb26fd0f160ad82ba853f0a7c15dc5a50942227c42984c92a8a233490d86a92d050a7e2d286410072128444f8a0f25c61324aa2956b09c6153427c86930a3a06ac5c081cd0d4a1d1c0828765070a1bec88a4283810a000400d427b95322a341ed8a8a8197053c9ec40bf81fe03e472c407581f228fa029c3d5034606044d7886f13e100060009441017e552c0298fcd1aa23f5c33a828308923f8c15380751c9609343348c11064d01d6aa58fd72a264b8c91b8f911fc248d47e04053811a014c03a80bf01960aec72783c51c89032e02980750c82068c05f954b007a024415e81772c1a0444169827b1c92393c2e782a7152501d6a2080bf239a391c9f28f7880a7510405f954b007a4e2ca8e92e30942283c44f80e1246e325c35d821300ea003c029953f01962c1414f84491f7e042c1e2c49909ad0e9601d84b312b102fe05f83c52cfe0e9467782830ce23b1a1e2c0bf288247341e28eb127ca40ba1e2d441078a05940489389024e127c65493e520450f160dc863927ca211c7fb87df23b106e61998e70824f3ad465e8ea08183162c0dc40bf8c82068c05f82ed288200f49c5951d2a261284507889f246e04d42b08213060e08cc4e340bfaa9651043fb91cd034600f403e938b2a3a544c2508a0f113e48dc10e854d0426082c03a800f00a615140658377018100060938001017d0b4e07f80f91c7902fe05f82d31c9657d47d942d3817e0b4c1e28249051657d433a803f00fa39142e7849929f239245f88449064e205440c91ad10824e043018e4d157e14ac259874b1c9d0f164318e4685a702fc72182bb1f5d02fe05f82d31f9a4e2ca89923d141e227c09f817b1f223df426d85b90e463f5a169c0bf007e0a7c33a8249271648f497184a1113e05ec36785b9026a12642e78a43186e0ecc1ab8f7e853f4e2ca8992e3027e3e3481e8fce817f3ecc9c5951325c604fc7c4903d1f690006093807d007e0b4c0008b1d017e59941e283d105da19d4afa8ebb08920a7ca4843d1abea3ac21e2d0f51d2e0e9624e9570817f59fc1d28051078a05941ec400185a602fc1e883f900020924763802b2a2d0fe68a594471d610f46b3f80bf007e4fec1e843d9abea1264a018ca919d23acc56e8ea087a301441e2d5f50c7239c46518846817f19041d290f51d2e442c51c80be874b0e94b3f90151d260ed624d8528874b05dc3c384eb092e4adcb3f8373a80643da169ca0705a50cce4dc863885a700fc19984a1192e1324336889f026a544c0d192e303365474144923d02d20b4c59083730dca0e941768c2a874b1fdc81785cf06ae2d021b9c4992a26068c2b0938a8667281c9c59513066643d4338910a866712640d18560824f4ccc093427f81f20d5c5394127824e) (ReplayFast.packedGroup 6 0x549423d86bb2a8a214c5cb8493039a071c09b83110bd904661178c90818b190402a81a7018a1904a5692bb0b4a4b5426b820928b612941868b970232080c1228189004e545a104c5a5003e077c35d84970c821a5434984bb172e1db435e896f06ca089c111833106760fa410482f104aa269428589f484ab420c73242278cda0a2419c820905e2579c138420989a240aa0d3c64100aa0824062d4ad008a169496a84d7044a0d6ca2d84a7034e0954127833509aa076c0ee930b018a44620d3c22706da069c3ae435b866e0ce4113842929da0d9217dc5a908da1a5426384a52afa0bec3d387a9068a1bdc1338ba4841301541ad820905961a4c1a1d32128b50826a568b9703ce190435d92bb092e169426b82090232080c12a8c9106864e1c21982f103ca420c22e86731da910ce1d180fb03161d6c0bf855b2271080e11181a7068d04663208119040616aa104d4ad0b4a4b5426b801f2576125c25d82090865135e232907902e6232cab98114886719043b6866d0b4a2e5c35d86bd12de0d94111833b07d211741d180fb031613442ae913886cb10a41b681a70fcd0826320801f257612ec3b685a5295a2e5c26d804505120b1c19b833904120d9407a841305e232b441f86388827134420943658b4a1af44b786410eda2e5c0ed83650d910e8e2588ea886b752b432085a90d2a131c252830d88da55f408c81e725aa2e9438a87a908b211e41868344843725ccac284cb0d2a086c23d884b032a321c37b92c88437561434a89730966167c07180450c8252b45cb821b25aa0654295835b061205cc2a683a3044b089499a822887470cdc19c832d044e10a41b681db06ee15e443b85330dd20bc4815421ba95a561434a8973008a190410d81950a560d6c1848225045205cc99a421bab0a1a5426594ad172e125c4b9859f01c6015402282c7066e0ce419683a3044e1b44214836d03b607741bd8379018a153493a8057043614cc37482f10a523ab21d1d4ad06b707ac00f84b325aa0654271852b0db6584425740e383d20acc0408055008a0e8c04b8433180e0d6c242849301c61354a8582552499124e2d2851c86b707a40228081180e0acc04b85c908f6124c26b81e90566020492694bf06b612fc26a8ab689270acc04b81e90102301c24984d784aa13542d28ab689ab038c08a449385664934ac5921f16322ada219cc570c82561434a8cbe874707a41598045274a52b411493350b4a0e8a205c5a90d2a4cb202ad65f0942102c21382570942003c02295450f4a22f402a8641113e5494b2f81f3096210cc5c4845d89322d72219c6fb171d109e12b800f15822c1c232845d02e61694a348425a1f2076220ec16d0566510c64985550b4e2124abf440b8942095ca9c44058c1e56cc15c857687f31a3cac243d7893e25221e8d37f21ed0f1634794f687731f643d7882e875b31ec17d439d8b8613bc97342fb8f4e110c3d442f78eb649143b142b18b9e126497f8c890a222ac214fc5a908da1804a13422b804e1e74a8b41e581f626920d5c24b2ab10426024849f2391019695b84e50bbd00c6018808500ca04243c3923d092e07c401389492bea4282084c109035619043c392712a4a125cafa86930c8232a484f8abd05721a4485382c91c1642b20d5c109010a1a4c3209271247a549473f8639107e465c9af8e81157a0ae43488e890592382c7474109810a0424afa81aa8213021491e8cb080cb00c404280650f0e0554b2e84970212009c4a495f520d2301487b4109a47a59740aa967f03c9019604285a502da0424275878724e248f4b2e8c4723c24b4cac184970b7218bc29687810cda1c4457584f908ca1b5c0ec817f03160194496418b804e47d205cc0fb01fa002c62987ce80170aac07e87d30f9e201c3f280b9084e002a066c5a50991002e005829e817b0d5c14f8505017902d625890c2806302d40188085019a062c013849f129257d480a418bacfe3972094c4b1206503361da8085006202d40668129031607c6b3f8e828317098432085a5031605cc3968f5b2956233418884a3095607c4176824905422b5c43a8ad883e302846748eb31ce2063462887f283cb3acc6058e70831759fc31c87f7107e1f3407e41299d2639fc17686750b4a04a47ad94ab1d320c44a4a8e6c8253169474a8809088e112c74f87210d1e0f5a066c3b5005a07c42588eb505da19d412482a10516507c1908ea902fe205c5e594b6816b00c405a80cd0252062cafa8e5683171a4c32085a512e6516c25184a507fa57d40c4c6411cc606247344129819a00c405a95f5016a02140c5812919963a040f0d35f05ee2032094ce8506ae3a1415586410c72173c41f8129232e4d7c740418b8d2619042d2897328b6039c25184a507fa18e441f87cd01fa0f420c4c7330b122862094c2b92b6654949b48bc881fb00bca6640cd806202d406680852bea282a066c031016a021406695f5196103362d295f501fa05cc23288cb03b204b4a40817f0962033417382f12b860cf207ec4b1021633d4678815306ae014431c883f108e019c3f780fd1cf214c40ad951103ae50dc27f8ecd09d213cc57d40fd86ae054c017809f268a2de409487bb053e062c0c484dd09be0ee40f081e501fa08aa14fc02f185d02d604280b520060ed473f41ab896242a205ac5a50c82014431c8499107e))) (q (q (ReplayFast.packedGroup 6 0xe444f8a0f09424b8c09a952d25e61aec2d781372a7e04f412d854502b322bc45588b8827b227c2508039026a283c05489cf29425a2a09bc4a1141e00e4039800f002e122409e851d0a7a12bc25e8a270bc627aa00cc2690506011c0e6801907aa04dc19984990c72500c42387df234a475c173817f09622ce209bc081004200e444f8a0f09424b8c09a92f30d7659a42d782810a7602a412d836f065e12242a28b030a3902a6119800f13aa54fc2f389d880330734141804700420064ad1849904a60abc0ac40198072227c50784a125c62e0497996690b5e0a1489583c90a6202a40cf87130032058c09b41cd8506011c14482b5039a568c24c82538506014431c883f108e1f343e48087005e094a0e6c081004200e444f8a0f09424b8c09a92f30d7616bc136825b066e0ca4244854513f627ac09e8645039909b644f85af094200e409a92e3141e0ad40408ac1001e1514a9f83770f2609b41968c5923de058e2a48524808f0a0c0418031061e043c0108163008e0b2c62b934f0d26125c1dd8ca91b19011e0b18787092e0a0c0108047096232a485b404782c61e1c24b8283010600c40238059061e043c010864103d204bc5938175061a0cee60290da82c70a0c04180310042058c349833986be171c99882cb111e4624aff854706fa0e2436c86db1b460cd623983ec82c70a0c02383350042127c19c82f10962058c4d24339876a401219ac283010600c4023802700b20c3c08780210c8204bc1868331a1b6058c28f40478506020c0188021008e03843498ce1111d011e141802119620a0c0418031008a095c44f8a0f0942003c09a8c9525c60084023430d89620a0a17dd2e525750bce4c88985097e262a163c2cb077509c6259890684ab12cc3408068849f173c24c8b14845f21e457c42278cee2cb2112c60f057e348c8f981e9271e10ec55c4223849a271a010c0210437068c041808483130204307890723760622010c1a3004108262598ca482af00ac0ab420580b220e2101d4f5088107b60b18af283d700dc3d241e780b22e7a0e6c4970a41071e0a5931c834f12d4a804189857e25820b5c30f156504b618782f2825312a44f6412783da4df208cc68517c9038e25a9416818f14e4a7740c5a47201fc188925900fa050478881871db502ae2748802804720ac21a40218062006c0108023018a4e6c063967f247a02ac09340c7acfe011404081e9180e043c2d2923d09d620d436c8ce91bae1b5c013851e818b597401140ab893632a4258911e8047190401180c50b8e03849a793310d0e3afc24b967f018e14a405540c7818e33a4336867317b9031607180c52cfe049c24f8118818b128444f8a0f24c6172435d80c481c7038cb3f849915c60466294812881c7011404081e9180e128444f92630b92031637684a10b4a175c062851b0a0e28d2055cca92045008eb2f8641004602bc0558687060e597c75f93310b8e12cc2cf80450c824b542958ba31eb6242c9b884af003e08940718633114621fc53240e38c6e1c5c63e895b1749031e22e8ea0815702ac320859f09661a5c26084972cbe031c01381950e62252409286732a69031eb3f8126815712cc320965f008a241c0ca84170c9a1d22011d65f0966167c01185c726623afc347852b16964cea011d65f008a008c05583750d4201b45fb86ed08d20b82055c4cb0046031c259859f092e14ac1378dc3077a0b8438280ab11fe04fc068c1192ca502ae295890b04de4b54022847b09c6089400f81eb095e1ad438a86ff07161a6a011d65f008a020458e84b30b3e011401180d10909008e063802703d20204b2f84b30b3e011424b92d50a56034448585510a9e12bc4268dc3286e04fc18280ab1292009c04080e302fe1bbc076802300ae0814144808702331d5c3e540e3831603ec09440d18a5632e2067ca490dc228ea063d65f2cfe2b8a010c01b00620c3c0878020818b288ca658a40815f2e5c5b794ac812f16a42368695012e52b417d84590d860eb41a240978b92031202ac4a1084d0086320802100aa025c06384eb295a17242d2816d02aa51ac0578835085e4b4c37c846512a205aa063c641058e13aca5685c9015d03162d481a6815f16940b68c79034e2baa04bd65d004101560108055008a020415981e9015e172404b965d180e315c2d284eb02da055441a841d156e0e242328424815f07a41598081008a4e94a568229049e139c06380cf01a2008c02b838f01de4dcc233402180aa038c10d80c50042171c2e48641008a16940d385a1015e071c08c8465025a2adc0e68aeb25a6516a096c4f909a623642a741198962134482940af808a19042e485a5034e168401085c708f61aec28e812d015d00862e385c90c8201142d280210312069c2d081c70232079ca2d84a725a6301c0b98ab709aa562ca0641e78cda079c232833b12e1079e2d281e68233169432082130406516c25392d3180e2adc09681cd02320d12101c5a50cda0ce40f3c45d0825071e92287470e02153a0d3c46d0d2a0eb4ac782130689062601085a50c82171c022847b0d76551493d8b97094e124c09684d502320ddc235874d0312127c066866d08ba0e8a0c4c41305e2306c6098509182900862d285c70c820084103820b03ce046440f833d03120d04ac7879b15d6073455b84f909a623640e841898c82) (ReplayFast.packedGroup 6 0x2fe33c8518804b00948e68663004a044434684b5098e235c3c09483288200fc97691b3056e16849fd85490512066ca7085b9032213e40d781c901f207b407f80bf1cb6397c731838d1ca907265408a790a0629ea0d7c181030e39dc83b8ebd20dd00963318024804313cc0104025804a581401281bb035e0374a018f64835f00940d784b50376022c938801903360f0c1998221065e4b542e08fdb01d211e441080ff2806475c69487d9175a164448481c912190ccea018e34865f00641e182e381fe25e200cc4eb096a14c400c41af804a037629585970d1a12d4275927118be28ac42586c7156a037431f857b0e864b2206ec0f1033213f417e88d8804b06ec17180251c6e3c0424f80c7805259dcae291551ec9009601281bb069100960dd8111018e1a340dd82e3022200940be80dd035e1924a0180291dfd037625a8597256e220c274857301ba1cba171c0f901fe3892012c025280638d478893df1dfd00962cb86dd0eae1efc0128e251c7603e4171402581fe116cae280251e0a16840f3c58f1589031e0f380c685c7163c33c82f2818f12d403f8531095e18443098baf05c6022ca01832f1c6a34a477f8c7f01565714a5e87bf178e031a171c051096a12bc3098baf0d1a165c599808b25362e1c3ab92990f7e1cbc964822d25aa122c171802504b24abc5e18e2a83cf059cb0b84b500fe14c425786110c262ebc34681e7280638d46948eff065e03fc055802916ce47d4a5e817f015a47ba197c5bb1c6a3cfc14b8ebc83cf585c0f3432985f2185490385b30f610ad624f8679176d08d61dc888081bb184c06e422181fe1a3425a8c7f069200acb3b9395049616ec3e087bf10024d84aef86151e7d06ee0dd84b10002455c6ed819d01420884507923d09b64a6c8199151005a05341944221837612c475a80ff004e127cb3b939522aa45420ddc4b10376198c00092e3280a45ea0ddc4b10442050c0c0849904a60ad48ec94050fb21f6c76687af104a1ff45c394791daa4f1c0dd8235021607b4196c4eb14550ad60c0968c844312c424c82530d1a043c110940511ae3b32110c4b5004e4e543df875704410abe14c96528443009c9ca87bf235a466c07f96771c26425c9b091d728f201fc309861102fe13c405588e1107652f44e1822084a7000476980ff004e59dc9ca915522f507c6298807f10d259c20f3c07f02ce165c95b8b332535073607c81e71cb902d682682532225011e65d80f91ccd00c602184eb0e9e0734a1c40218922210c427852680331d3c5d79438800300640008085010600c40708046803359fc0108019000202d404241b98cea28220acc2c52a39011e0108001008e00640f840538892014a005c00b13ee167459e400b93ee27c42ce847480030564000967f055e006400584b3033a06e444f84a10a5612bc158c62317d506e60238019004219040888e5d01f2173c24c81b9131e32a429b85d110ca3a82005c01b2cfe19041588a0f0d76136c00c82af113e549407084a1056a0f4401680f9029a002c3fb83290666093c0b3907c865303e447942b1acfe0ac2186c49728050ac60238019280a3aca157d67f003206740508641056212cc15784a10a5612bcb348beb028a1a5a158c01b00320ac415ad40520610ac607c814d00a24ecc2589150855f011c00c8ae31c5d0a16adc830b070e0ddc08942818966183430786170d0209549a34159acfe0564136c083050505660ac923d2736006405080471d2606e40b083d884d350147a541e1896646ea0acc019008e056400d41cda912238490480a502c20f240328afc82b31e1c2508ae2808f0a0c0f0849f010600c402c80190042011c9cd834a808f009c00c802107ae02d200cc1cd003205641878021021e011c16585c726622e8c349885b092a0d7caff83c70c16151c1f880af19fe0df41c48334808f12640ac81cd061a011c6548ea8808f0c3400c830f021e07340ac80470042190462b812f04c7501476641e1804e127c0f0425ba04e1b1489a425380160eca075c16728d203ac119c0ad0bbd03ae075951e84430124a72810b27b2412c05c911083c32d449ca4019803207361418027008e058e5a8845a82b3016400c82570c82227c25085c9001e11e409e401584ae00540078037056649341108a2c826f39940f68ecd00a205349d940c3829a4c1a039c2cf0e31006600c8073247a13ac3c3849701862bdc654815881871a4c55e86911996280438580470c72501442283b31da221442c7877c80e7006403980c3026e058c1418047093218e4a028ca9107e3a9c72d87cd0b2e03f4a558ea282c732ac74841378042006403981110506011c15c95b3157a332c2e18371026e501473183b305560cfa09bd4051d31030e00c80730506011c0108641018604dc0f08159808e0ccc73741378d260c3c08780830c1e0ae4ad98405157a1a446658a01024e2dbcad1817d0e2e08c4131837b06fa13fc9f384e3133d030e02383331cd901ce3498283008e0084320803908aa283c250813b094a12cc264853b23021aec2d185491ff226842d0850d134d006600c8283008e01cc1998639108e1f7c8eb817f11c2206a039c0430c82227c50784a10322549497985af0186003c0398b9311f20ac2061c4a1141e030c64a953f027a0564a0e401980320a0c0108641026e126465483a2826f)) (q (ReplayFast.packedGroup 6 0x473402041a18fb205ae2c88101893e4b02020c041066e031c01281010766112424f801900b200940cd834502d60604258908882d7016418789b5256a0b8a080c2350083031c8e68041066e031c012830f02d60b9419f81011d32098412489c48203061c4d6819b096a096c4ac40418082031c91e82628083031c8e68337018e48f411080812d0207a40208c07163a126427580190a5a14bc0cd8333297a06841be86d90a820402110d23d003208820aec2bd03d202445d7815d0e7d09760c0886a844312c411041a18342097219bc3372c2a031a18dc04906350cde012833f018e1d3c0bc878709d6125c95b819b068a0684258833684bb1ce412e8e76868b066c187833307860b8c1268fdb23b626aa19fd23d018d0cdea029096865f26ec25f89bc8637091c375820085eb26f44d5831b136904b6170812d13bd031e012830f05ea04dc0634323849a0b761489554826f00fc03e84b50a56378c2cb890b0689031e17a8025018e0f9408893b5033604dc8258e65030e0b8a09bc03f00fa12d458e82dd026e125ca3a849b0d76336c73185930b16061c2798b48826f0cbc07f81372806413a16ec6892972168c24b832f01fe0b747fe867b030229fa17ac0c706463c0417a84b5004a14acb40902705d20cdc08881ed11ae2264930897e866f14acb40902705d235ac6b6889f141e128436684e329724edc8298fff2bae113c2c793da86470bd406380250a565a041918897096201441878e251e0a3bdc547824d089e0c72191c4b50a56165c4859681061e0c8a17ac0c705ea5014825432fa806398a17ac0c70962501477f425b896a2e1209bc67b0b1e0bca063c025061e0bd425a8337018e01f41ad93b5026e03e47668e790b16450a09bcd93065e425a063c337096a0bd408880f9004a2264063852b0b2e513446b8897175e262c32b858f12fe0ba489d40c785ea0cdc08880f9018e14c40cd8c8112f1031e17a8025066e12d45d780c705d23aa412d8f40818f0cdc17a849901f2031c0f28136818f031c71b4337896a0bd40888025061e0cfc03e833706b714ac2cb890b007e0d169da8b1d25364a64a7081cd8d8e01f4a2686110176165c29581bb156a07343974337804a4ed40cd80f9061e4bb40bd8979066e060473b83b30cf6127c1268449054e4a74ae2432f805203e4197433f896a0bd408880f9004a226419f852b0b2e235c44b944d175e262c32b858f12fe0ba47a283451d590cfe17a8025022203e419f819b12f206040c383c31cee0d160a682a90f3d0cfe07c830f0a625a0419f8345029a0aa44bb897d02ce0b821a2d4051e7d0cfe44c84b50a6212bc174897f0cae0cfa1a0c28f0f3d0cfe33d899085eb12d46f184b5004a0c3c17a852b0b2e2ebc4858323913e283c25084e909c652e45f586e700da4a6c19e874325ca0b7c08f89251252146c49042f585ea009450784a129720cfc0cd8b970932500c19180c3212d0cfe25084b500fe14c45d784af2cd207cca028f65171e0534988433d8b2e14ac19ad2292ac10bd624c84b51bc612d407c82f50a56165c485889f141e128436684e317d601b494d93b711923254542857c85eb12d444f8a0f09421b3427194b90dce0bd40cd940309620c8e7b483c325662d1a17ac07f0a6212bc3099669280612c4134cd271a524b92067c2911895032e1488322804b000401280cf019609a481a81770f0e13ac24b92b72806454a134c001025e3adc6ef819d014200a46c9908102ca09a48a9859703c24adc27186f50b5a471c24b8ada84d300040978eb700524bba097c0012716544c09f908125c640f48a940cb804a033c065819d289a184405d84b70a56028409785850156165ca70884b03764b243638ab5039b1a2443788f50dda4a12097d44d0c2202ec25b852b025e4a6c2cb890a8197033c8e68025019e09a40658335033604440e682f5066f061c16e85a3167a11d453a433582f64bb217aceb320fa364c81842dd8b16061c53e40cb804a09a406784b505ea14c45d78165033a02843fb808f05ba4b5417e8d6519d2032c6eb42fd8a6212bc3088baf015617cc94642f5833a12d429884af0c222ebc0b2954b011e0a2417a849728ea4bcc8e342f586e6500c7599151223a09fe2dd8ebc84d30f9406741bb82f6552c9e78554825f53840b294eb248216649e795472591033e012819d037600047a780cf1c5e03fc11a8f4b289a165c44b88d7116204943368655092e163c1799561148a2e544339596819f06ec0128d1900023d3c0ce80a1019e4a6c50740cf804a06ec134402580020094097807d04fe14ac9719441239a12cc2cb88d7008e04443c084af007e0adc8d985a12a5a0cdc06789930bea25ea13fc12f004a0bd4a2091cd290604449da819b00021b3c976813f04fe4f641718181213109fe0008ecf1d3a3b04733818704fd0bd6a2082f4825f00940dd80011a5e3dac17e859725c638e4024849f061a13ac62f8a2b1e2a3d643ab89d30f7e3d0ca98812f1e690c3600092e31c72127c781802900024b8c56d8e3885fb00047b382fd061a1e1a17ec0011ece061c78180f905fa255471c432f893e59da17ecf67141e128435d849909e629dc5198b44844301447138e3113a638b206bc4b500fe14c40b088e1241237bc0cf898d071e21a40f880d7247e168c20041c98c7e20c407882fd0331) (q (ReplayFast.packedGroup 6 0x3b3c82683b3093e5572051d2d50b8e4cc49a78ba3105250ac5df84af097657e44bb4099800238e411a8f6680e3002c03f8071113e128415881e080e3002c032800100e20384250923d280a413409d80f9029a454c05a9311116e44da038c065000250147b3406f8a6201fc44484af09da2bda032c07f0016182425a935a804b12d434280e108aa12840128375070207d412f4041849a1022012c609096a1a14a5383e7113d002e00580c900de12cc8a28025061e0324005806f008201c403280a308920004023811111ae260c04c8696814712cc0008ec12116364c8a2903e80df002c8e6804100ca0004199819b00e2011c0d9406580e2002c03e80c90082009418780012c3614c40b2806f0966165c66f82091216019402381110146112406081a514ce053c73381a124d1030695b8597096611bc3c292750af5028e0008ec10216028c81f406582ca586c03283a4814700040478add051219ec52d912880df01c400580c90082009418780010076011c08880a3089203040a7904d00de399a060c16514ce11d423792a70b462d642318a6b14d20e542848a6c81470004038804101923b0481f9675076501c69718070813321bc3c6956080e3009402080c90016544c9c5813f02ee01c4224830f0002066c19989b504421d642c5897901f24132038c001211640fc04f8b1f25c60eca005c00b008201c404c88b1092e12c4129409980e20104064800b224e054400084b122f64f647694071804a002c064804100023dac71c8f5901fe1124153806f1ece235c336824d253a0402037c0ff0b16061c44093af0379002e91e806f001603240208025061e00040be8071177e449c22480990146414484d80f9030229844378a668147009402080c9001601bc2588070813305f41878759133901c62cb852b0966242c0008f591e06112404c406f80160324020802500de12c40008f151eb209747b3406f8002042c84d825d22f500d600080c11e05002e01a84b30192002c0b0895922d20192005c02501920004020800b006a01bc61a807f03c2165c29b84b3177e01c48288e1b021603e40168449010e1f443fe81b702fe55842be86ff113e283c2d680e480e300040648041004a002c01a84b100df12cc29b8597121601fc0f08d2f00de0584032895880df34bc78180f900de163c7b784a1028a59a2037cf6b1eb20a9c6978597061e2a4427b82e0806b002c064806f006a02940b088e10d66028c069879301de4dac6fa807080df010400081031ed645ec2c5806e8207010400081030b1604e2081c4b10192010401280011e063d647b3814f1169002e064800b020614c40b092090d6637bc8b4806510e2337a037c001019201045df80250962042c45a917a801701fc0648041004a000400592e30b160c3c3ac83b322f6112415389df025a0b940f4803701d2151450983b10a12286a005c025061e03243ac8041050a050c2cb800b11622854037831313a1050e0648041004a00045198221030e050a110c30f1376168c5978c16836704444bc41b185d244da0afc985131214344c94143a2f604e62588f6681e323acae440c981925854064817b008203c4259852b0b2e337c95b872518fa13340af40f181e203240bd938b022200040208047023f066c199897881e303240bd938b0222000402080472a96009418792310832047c227858f01e2165c55388eb027103c620c80c902f6009418780f111d610dc91591ef07ee004ca6440f1804a000402080c92a9605ec9c580472462106408f844f022200fc2d080f0823f445c76b831b227903c61879231060e10640008aa9153a0ba4371913c81930104012830f019203c40d8819b028600041998179132e047c2588f671ede162c33e832f0f0d050e0a180c8836305e466f87250d2e235a0afc52b0b2e12cc63e833d26a649d20a1c7250b46319a08fcf6b0286426a078c0c902f20094187920911c2106407883fb244a337c3c940f18192057ca44920900fe05e40208025061e03c42cb81e119be186c13e84030b5a49e408f899b13ca06cc4ef40f18082009418780c929120c1c0bc85311bde10644708001166e1acc4c68793023e0b7c078922d044208cc22781b1227a0ba4576423397aa14445ed4221861e0c1c5468a87089e1dca064c041000206140648041000208841318f6a8443000402080c901f208842238345066d03261108041004a0c3c000853102ce106447583ab2b9204e406480f9030b3c0c2589050827310640b385310966165c66f92b724ea31f2064c8eb02ce14c41ea9387086e557c09c91ef07820fdc1fd83f508ee0e9c3af811f152e29bc54c8a9b0d6e061406442218082009400082331ed6414411082638186426a110d0511ed6053420c8221089e45fa119c041000208cc1318041067e0d1625888b1092e000478a93df25c638e219fc0410962030600082e301f23c540608f668133000417180f91e2a34bc0c081b70ff2466c04c84f7145d0cde1718333036e1fe42588f1523f23d9a199c181030e4262171c14d02823c52119c041004a00041318233089e10642588f6e84c712c478142338082009407c8221029a059cb0b830f13064944142811313e228bcaaf946904661e4a110c1671339031e33d867f1da901060208337018e00941878897165e11d44548628825b0c3c0964041818e) (ReplayFast.packedGroup 6 0x43142508a0f247a1aec80784990191040e25890e0819313cc016800b03fe0004a3d8bdf107e211c3e687df0962021c99290e102a642e416190ce8133000400580410942283c26d849928f6210c4278089198a4392044c4990a45010600580890132040c0648049008212dc2958baf0b2e235c647866d0962430c85b81ff049a5552032c06d0a5612dc2cb890b00fe4a6c94c865d256e0cf40b388d8808302640448103019212d40cf86090d0a46849ae8497008201920cfc0990112040c06480490016127c0cf81750eea093444687bf233612c4a6790da833f02240818099033e032600580c90b2e323c65840c9801612d42588e8b0c121a149ae88230191057e07a8175008613ac92e41038ad6040a099c68d098d040e005830f021e0264044815f004e127c0cf819b096a1a340d2860907c6069c06992710b46040c49588b306ce28045bf8ae90266484c45341a7801605d424f80990112044401a80c502fa0c4407d8bed06ce29b437190de834b002c24f817509620cea0cfc099004e002c25a801926ba1824258833082bf002c744868d02be05d40cd819f1d160ce41f18e7f1d0a00bc1558c9d0343538c99c419f82be276c00581750d1a12d460284970f0e52e426081111cae3a3c2c38679167e143c53f415f801612d49ae86091961050e371867f14a904ce4ed9309137a17ec4df40c983363a247418e8f13b619fc4de4099801602247148049093e026429585972d023c6c0648f1d11ae323c126836305d219b4aa940c980160224714849f013201240648ef30eae49c406e87bf0b8e472478c4099801602640ba8c051e41026600580191de60224714849f013203260248b1a8133002c0448e2900323bcc01480fb0a3e3c82044c00b0112026425a889f0942283c33186cd2972138c5cb80c90a56165c2c28beb175e0e840369551132a04e43a192e505be04cc1d741398ae24652064c19b094252e45078b97247a12d400586bb0192402c6cc8d9721be126418886e3162e255c27a40c993b623da04cc089001601fc2988025096a128450780990b2e2fac485806d253502669ae861100fe032453880aa8113002c6878d0d096a227c2508a0f0d9a52e42718b971e4e4a34371935d0112513424c89568113002c25a8d0d1a1e066c79089db0b1224342c98b5280cb002c3ba8174808f1b8c33f896a806b002c602900a801700d48e6803500164e6c275927101120004023852b109628ac2599425157a165c31a9349045a108c1cb4047806a0194044804700164e6c3c3849701320004199940322263b3c017959a8133011c04c80898016323c2cb800b006a0224097c4b50c121a14a5387ec823f08f441040898016022464740d3873a182425a8685294e49c427585bd258a153c3908102811300d40058089023e12d4342860924e24e6c2d181030cc224ac0699451189a069a08fc00b006a01940cd8089233212d4342860924e2168c2dc81030cc224aca288a01034e0a240d7889c81c7105407140e5802e007407286a2816b12d434286090ada15d425788c701c5011e91e803580ca00d4023807d001600fc05a8b1d028502d603280b5023e011e01a80330016521c03e80b5025e547428a8307008e12cc2958c3911ad011e03280b5027200d40bd800103360ccc4d7822105d2162c89b4035827202d4032800b000205f439680350222011c0af84b30a5622c4425858508fa22642578b1d285505de349918882bf019405a8035023f00040238111023d00d603280b525c6000401a94052132030c8264139a5da04e20a1c4b30a56165c2c285b1095d04e603280b5000204e4171924e8273050c00580b500ca000444f84a1141e54940bb80350272057a0bbccdf0c5e2faa0afc0b500ca00040cd83330d762b34569848d159d050e05a8001008e4eb209cc2e3200102d600580b5025b03bc9764129969a1c842d1949c81df182425a807d01de12ba083c609096a01f4257938b01df150464740e591d2143447840b580161a1446b800b00ca02240628111096a1a14304819b01a605f405a8475191e490c038c4af0a7e14bc0388636816b12d4342860906ce039438b80ef0022040c8e1848b016a151c1aa41038cc224aca2740ef896a1824257853f0a5a150c27c8ab681cb0c3c0878609096a1a14a5386370b7a170c962855508f64682069c0650336002c25a86850c121cb408c878f2af618dc14485b90cc224ac0d7889d034d031625a8685104502d634282150656038a044c969001501c6038866080eb2394062890080e30f2c094838510410196038955b001601c401f808900ca01fc000853102ca59bc05a93890e4e226c088804700ea320c24f80e501a501d67338ec100ea3a72072c1e10b2e1e8a069c049000259dc95791530dd644da05ad51300e1028e585884680e302d40058071157a3062038c0b50a6e00040328071001601fc088804703c2165ca55830d1162028c0838b1c814712cc2cb890b157a50ac051884b284a108c316822d04b102d600580c9016a4e6c01840b58192019403880990002002c0888047000202d467d8c2d1c2903261c1837f033e506a05ac0510a62000403f80a3016a0324a55872d02ce252c20c84b9172e1a0c0af40c980022efc9d98ecf209a030688980b9076502d60288531000201fc25788892856252c5df84232766))))) (q (q (q (ReplayFast.packedGroup 6 0x13ac938816d16f60352031c2030621000e0af80030002031c0318ed309360614024800b2cba1d5c5b59050830b031c000806300063b4c005917b093659d4602905102aa426a031c4b100c503b68a996752069018e00180c70002018c7818001018e38e424f80c700160004b2e81551ece301478a4063818e000c0008e3900c63d3c07d849f02021efc8d687570451018e063800101da002c0018e39009238e424f8f5901f602c469780631ece14ac25988d703ae1e0478a8f6f197e06543f086e30e1a3d0c21f8f35076e4b540578945189221242574063893e00a407d8d2f0ab220bc2798843108e213c3e4882d00c63dbc122824b0d2a509c79a82b3012d03b6001800b0162031c00084651c7216940b981dd03b255cc08a83b101da3d9c29592b7096609bc18484e3067903b61bb85a50ab220bc8ff840b108650dc7b7884f09b60222001c0c7000248f40c2800b018e597c50786bb094200040768f6b22f613cc11a823d22ae042c61a8153000630844d042358b4a5514ab5807b22fd03b6005923d018e597c50786bb000208d411e80ed0b020b942588f671e6a3d642a98bc481db002c2d280c72cbe283c35d889f0d9a128400092630dda03b45f182410d9a002c93186ed018e5494557821301510906419800a81db54947b38f591e9e13cc24c82a718ea2f7c63885e901d908f600584a10b4a132424180c717821a5a11ac00b0b4a031cb2f84a100025514ab584b104673d9c7b7807b893201ea114c0c7000251ec7b34209818e0004a3d915283e3031c0008e7b180a3b3a0f2c6090edd031e0638c8f0b4a002a0efc685096a516a0d3c1a706cd06de51883ea83671b8c33f8ba8834f1c7425a86850c121dfc37685f704823002063c0c702bf01e40054157849a00ea08ec03d02e103b61098b82818f069c0af811d0016031c24c80ed02ba597429596810092055c12691551119055e83f9033223e027c0ab41a782be04740638499001659743ab87bf18b9057e08e800b2cbe031c0768e372cbe057475a965d0a563994b40831126223aa2067c0fb056900ee148803a818f12c4005811d112e14acb40965d02ba597c0288349018e033c0af867d16360c8c77b415f818e0474005965f069259740ae8b28819f0494782867b02bd031e08e800b112e065425b859f0a56242cb40965d01da0574b2f8cd31c5e38947168e27018e38ec17486e3019e38ac0578df3076e38c4643929b114a25aa0afc1251e8a0a4452d40ed8b3e12dc03f81930a6e4beca3b80bb110e03b4ae74157862200b4024849f25961f043df81e50f561f341359652823b06cc0ab815f1eca009c25a80490016127c0d39151049a4ae498487c10f7e05fc3e6919b235a46949c693fd05ce44d42e686150cd64d843448421050e222c3db81df15be0a243d59097023a021a0afc1b302ae002c0af81a703e212d42d281b683e3127c0f841f5849a37920f8c82f180a211c83f81bd8f924ae20dbc21502aa59d46b6415f8366055c41788470fbe069c0af8f4c8367055c00581b31d9a12844b3917d0dc61264ab641b382ae12d400585a5090633dc24c8215180a39e20abc4b102ad069625a85a50349055e25a81a7001606cc6948d271e9619ec2d280510932120c71a824d05ba3cfc30a968112ce14b42978f6909f24acc0ab8eff09d620d46f482611721055e6938d2901f64b2c0ab87c71e621ee41348a570c0906ce0059689036e0d2425a81a7001616940de81f10366006493891e1041216240fa824d04c227420fac04525aa17046c092c5180a342a0d9c00b03ea085410485892cea06ca10ad613034908266028f1683eb59d468341f18016043c68c8125034a162498d8f0c837b259c00541b7896a002c66a8cd30b4a06947138349180906ce98d8ef0835f16ec12582971bd5069e049800a834b01fca1b935d0c2202aa03dc58900f500ee174803a833f16940f8415fa99e589c789825b1e8105763469584826f21f4a9841038ace5a0402bc61500fa00fc58e82bd24b607a4952809105fe1c1c098870907fe48cc114835104ca17042e492e500ae0d3c26784d313d103263718679158d01069d4815c80770c8440a8819233616448a094a4806b3a3c07d90108017002c01a8001008200ec2598de31d1a14ac2cb915b201e012465d80c9218a127c8aa8100819351049da9483215605d4867849f0fc100ee000800b006a010486e80c900761e1c0ba84971809032601a800b0002437480780c91d1a32ec014851e819300d40058001201e0104a89938b02ea04fc04f8499187900d6020807d006a59042b58136816f165c03e96410a5612dc9c5817b112e235c04cc65d067a15ec46c84cd109500d6020812d0082473400580c900b204440208099276a05d4024803f093e00d4860900b21b600a407d92cb0f821efc033919b235a589c85a94f9076619ec5b880b70a020bca01ac00b02ea012401a92cb0faa319204cc4b50192010401f800b161a51049da87990ace1a349768175092e131c09f85870132276ca7e40c98082002c1f28e89276a05d45108c048133429c3d9900a8083002c020800101323a3424f80c91e4a009c02487570f7e54c402f90ab19764e6c08140c98082002c00090dd0082002c0008f2501323a34013849f2cea147c602815f201d026697180010016010479290dd0132) (ReplayFast.packedGroup 6 0x26aa044c0750032096c02b804100023cbc7ae8f0f1c660a8ca67818d009200ac12387d70fb24c244008591092e08043c38efd013e1a9c05981fa80eb006402b806b04b601040008f4921ea4524758907b007e53e40158a1104960634000865b26125814817406b84b612d4040800105f2024c2b3868d0dca3d7478f8f0f1c661ec493487d70fde1c0c0958efd0086047c938405780321854040944d00320004b4483e51eba3c7c02893a70fae1fbc1f2825b247a057c77e40418962006400080412d12040c719800108563d241268d211a4a5a0430a808104b651342d288350a5a14bc7878f5d1dfa0bec0c68029161d010603580192d0210ac02b80190c2a0204a26800104b61b940f48045030a5a04297852d25aa12d403580411a4a34847ae92c5297a4b9433d89bd180e16dc29e86590ab50106215861500023d2485f8eb1254a0104048902f0262364c83d406b803212d40408001113e283c2e092371a4a348405540198962006403c806a80330064035800100ea42cc00084b51bc63a948e693b5204a364c83a407580ea082414884b51bc6000474b92fd04ee067c40a867b13dd01d603a84b51bc6000487a8eb103c60a5ca084075896a00fc000868d239a4ed458692ed11ae131c0e2823b0d9e1b940cd854b138226cc1f089b080d7000400c8f2f1e7a01d40358f4880eb000400c8f2f1e7a0a5c0f18663282238ca01dc0011d96596c24b8b868033006408e84b500023cf40738483052204247194019808a187400c803b00ea1284044807d163a510403e84b7008a14acaa592d516ca242c94c82fd039a122a044c0750942125c01d8019096e18740008f3d1e3e38cc2958b8701da3d8c77e867901ba055c1204075803212dc261803b8b2e006600c807500761e1c2508241239a022a01dc01900ea022424b84a1036a022c06580450942125c0da93fb00021b94000867b049a00ec98480292049032e25080011d0e3a94aa580510cf63aec22480ca811700041298e32811301d425a80450c3a00042608487090a5234336806d16de1704119808900fa552c05586bd08ea1b6c6fd8d951c1e16343aa408980023cf478f8f5d1ec60a440444075896a000404586630d1a51042608d251e7a3c7c7ae8e33092e220496a823d0fae317c27592710fde3c3c2e0916d258a3d4c2a7871b0c8500660228587003201d42508213048208d48e682538002082479e4241800247347a44213808a006403a84bf0606128424b8587036a08d411e807d163a4bb402287ad00fa12d400085a327f6164cab486e50336122c10982f4847b000478f8f5d16d23bf211ac0011c663a1c762954b27f6061c110c19b044106d6000902f229242fc5b48eb080eb011424284eb192e000402284b50032121424385c1046634946908f3d1e3e3d74055829105d2061c2d185490cf649bc0da8075283e17fc4864233821e3d246e9807d015500662c384b5008a00040458663288238cc78f8f5d1102061c2d187d70fb23d8c3f785910cf208cc24b832f2b8a066c00c8efc846734943c384851dfa164c03f815e84530a3c43d41efa34e07bc9794209852204220f8d1ad16e107661538b2283af535c7ea41b1859e470a0cfc24d04923a5a0ccc4b5033d065624e9308830b020439b930b0331057e7ae8f1f0e063c3a0aac49d174d042633d887a81db45acae240e781263d2205bc0f7030e22049d7945c80c354749c581a30002544c0bd80b70dca0182063c4b120890306000831116da4242044c44f184d01860cd81a30442161c1ae9569167a26d2005c1872491000e2588ec68003057c06080490006022424f802701da000412680610f7e46b4073805904c2002c24884f10b4a13ac6348de9172100060768001018e0304044849f01ce002c87d81090f7e46b4b2e820881db000c9cd808881cf000c044869318f2002a060c089001648f4b2e8155093207c2044c0e702be022402480590006031c0058001030a1a1c24f8abd01da093444687bf235a0304417904c81832af406096750e5a05cc16194731c2a21620c2c18501ce057c0448027018e000481a902919664a820c2c001018e022424f80e700924b2c3df919b2cea1d5c8d281b122a5039e0af80890092000c063800b0002061434989730b4a039ca2d84a3094a0ff488180c1209a41542c482f6818359d4060418580061a4c00585c705960d0a044c0010112031c0c28eb70006399c0ca8eab0d0e2b9c130849902be002c2d28abd1d9e07c4279815b286a080c35d8ec102a62b820cac15f0006031c00580012622054c1888ec10b4a1cb44b7418589320902044c0890006002c4b9815f018e00040c28e671d9e126448c8e7b1d3a399c34985a501ce056c298896f1d8231041848727045a054c1ab8ed707ba2bfa0c2c00b0942000c04bc69301990226001800b061e043c4b980c7000203849a7933118ae025c767849709b63b5ca3d93ed0111057e00180c7001600040af91d11a6234bc2d284eb0f0e49c40b692d30f7a4d2a0afc00b00f2061402c8003018e002c0008f030b4a0d240ca8f6712ea0fe455e8f4f02be02bc7b78307145e1b8c4fe4195acea0616063800b00020614b2f80791c710616000800b018e000c2d280791c72128450783c5172e08ca0afc003018e000479a8f031e9e1e2c7a19675157a3d9a06ac39d2cba)) (q (ReplayFast.packedGroup 6 0x1569cc8a59088e4914a3387668027018c02a80010b4a02242588097002605fc93487d70f9a027c0939090813f015406b8063011212c404b801302fe49a43ee87eb0fae1f342d280012c2614c44b7815b031e027ca5593750e2e090c9a7883b01fa458450881cb21fe0bb433b82a12ac503f60a980fd2ca636c415280b327ce56cc87a409f896200040318089012e45d4009805502fe117c93440978b4a000425a83a11c06085484840138962035c04485a500c601540248001013e004c84881270f96466c8dc809720f5049e6c18d7f0622594c1448127210a05cc3968594824f03f49a7906c80271694b09896f02b6489ca3e93290dfa004c056842d090e049c6fd93e722e1049e37e8ad102a6049ca55955f0806380c8978b3b05f6209a093c10b1bce4f9a04fd09322ea45cca55815b244e51f48b09329085a027a06bc06309950226031805500022fb40a380d72ca612c4265917101120a849a7910881af12c402a806317da1f2c8cd81270236169400084cb22e20e8406b4131a29a1a148a54127809200048dc84b10996022207ad11b157a452a044d149012e45c203acabd00e9018e02a85a50112125c016824d294a1efc2e584b100c600047018dff22ea1d5c0d280c122e1035e00080f522e5022603180010112035c8a580192299035e049806301ad03d65f690928113018c24b8055009200b4058800100ea173ca9d95f51952545c9368847048a05fc25887c9221644bc02f804525aa0acc07a924d03b6232c90f40758962452a031c075092e0004031869312e6049c0448e09111d049e0318693012601540168001221a54c412585d30f820b9c3e68b7301fa4582031c0550162000409381310d321f043df87cd233604f48a6910d2c4e0a8407e91312ca6018c8b0413d8d0a12d430484088263093412590f4824f01640168001023e453434392a1196644c208fc0010d0a12d4304811917d24d8420482890f960934b298153142101d624b805500ea190402c80010b9657d465490f50d0e446a03ac64100aa0004349807508be4c8cafa822b059643aa03ac9730d26015402480590c1e315c15c8127080a0a7c7ef910305ce46dc3ec85910736223202ac0750942015406640db878a25a4ab5889f0cea5494082405580ea015406d8109878a55ac34984cb12d2000444f80e1141e549431886230c5e1aec08f8109024a1ccc2e781d314a6293c3b59387142d047e44f952500020bb408f8211221e04f4145938f2265047e08f8a39054227740e788ba823f27e45278a51039e1d4c52940db80aa01d44b48001113e0384250965f141e549488683c5172e1aec8bc80db229a19fc15081050c6227844f3848d13c504164f58a550bce293206dc4a1012d01d6082807501b604c40a98001023e024c764411f80023ac49888ea481b701d4082805501b6000475d8eb11d4a054c98840db80021a4c6778ea5111e033474b849726be56eca9d407580aa0004307807505721a4c4b98c57024e024c5008ec5080a0a7c7ef80db1d9101d6082811f0262054c0408055005a00046768cef1d623b2415280870f96466c0d2964100e904c60008eba823f04140008ebb005a054c08f82a5010e1f2c8cd91be823f00047584105800201546768cef020a047c349812ba856460208fc0011d62047c752828f05d2015400085a51eb652ac7628e7506224dea08fc0011d620154058831f1d2e0a8408f8ec904060bb473a831126f63d6c762411f8d0a1e3a082c05500024cc474b811f1d4a0b0c0828eb104c20924150812b0d0a1c3c2288b5e82570004758802d01623b24101867505da0c4441e411f80aa00049988e97023e3ac412483a90cfe353c765411f800233bc6768b7a820b25cc762869316e60b3c232950314023b24202829f01b7110c7058eca80ab00042588ec70942036c08f8641061e043caa280b10002380c8bb889f2cbe283c01c9171020a1ccc1bb84612c9604ac02a813503de2e042e783010e8e318466392c90ed63322095c0012cbe45c489782f102560c44a4a90908257380c187810f007204142d2815b1229047e00084b10cc645d2084d65f2291039e258917081b749ec25a85a5099219b406b84b10002291c8a540d780020482065c0011d8d027e0a98ad080d70a946df405d80d602240008663096a017430483e326ba010411d86e50c8e027c05996530f96466c8c98c65225a071c84740b38556576204fc0011d2e3b1473a95b1005e068202ec019000245c4763910b21aa012401393a70fb2164412591c900ba125c3c381ec80d7000400c8663012201ac049808b013a0f8c9998f531e7a3d7478f8f0f22da4644632409d8002006404580930cc602447af90d5212247346c9904481233b1c9998e32811712d49da935d0c123d7a044c0010032198c8cc8ec7009251047af842b225e45c4022809321aa4e9c3eb87ef011242448b68bed09c208ec822809d06c213ac0bc80da81130064000919901262b54a208f5f0cc63b1c7018045061e043c25a807f26ba035c30881ed015648440c5407580023b146048e7480af12d430a82f90d1a199419485b304f2243a020c4b50d1a47dc3d8861505f2096c020918511f656d42ea40418d1a12d419440198962006430a8081289a006402b804100d601d4044803f04c205c400080410032067c12d819b0dca) (q (ReplayFast.packedGroup 6 0x16cb2e8e6080b7009c012802d0b3e12cc00180010a5659740aa902e802712c40098025005a12cc00180011c0e411c704805b22ea022499892e7221a01a4a049531014e13643df84f103e10226000800309d6411a009c013004b022401280010cc6000c0504089a47a009432080030002227c50784a12a4a173c51284b1015241145c98693149e17e408240258006009404a800109420224061904720861a145f540c3800225a47048e0700b6333c8b9405d80020172060c00121aa006486b40958006000404a80250112000c00080e1247a410c80c84b30a560a2c4449024804b000c0008025012b48f48174075800200644b4914a80bb411c00c9044804b0094001800100ba12c403a8095247a402204ac4a10212036a02ec001247a411cb449008804b15640018001034601740608019096a02542508a0f0d0a18241d094a7004a066c91e8d671ff6164c2a484568183000c00080a1a47a411a04ac003000201d202ec05d0113000c00084b100eb48f4822405d8006000402e824901c201d202ec67500b901d691e901880bb43f43ee87eb05da061c000941f14ba0c9414482a1054a113c070910f21d643fc347860f0cbd00b6016800100ba3b140008cef19da000c7308787092e0144a9d88470fbe46fc75884b11d8e03549cd80310129017603a800101ce00b403a805d004e012400180010f0e125c2588dfd1c0219a4a8b85cf018501d601680750142009c0248641000600040448497018236ac6d78a390cd2545c061d26d108e061c3e487df01bd0306afa802c81430004afa9108811300b43c3805c80eb00b49cd805d8006000406380010006410c02e902f1ad21904349888f2032114c8128ccb0d22280415c90392092491433982ab1d8501760018001004e4bac25882ed0fae1f7482287cd10e601747fd964d207217ac824868f10b61e3c80c84532049017697587dd10e6000400184b1208a14c402e9039116e106481282272091017697587dd10e61f5c3e680010006009c258904505da0a940358087201204fc9ba85eb209100b6016805d0006000482380750112424c3c384b918bd0226000807522e6000c82380270236533c0c687d90b221e1c27584970976560c3da926d033617944de40758002048400091731c0e38240019047093a01d4037909280eb00040019047004e0634984824b2736443202ec003000201740448075208637e400a4075814201740448685096a009c001800101823fec0c68093120a01d481740c180ba022430484b500020304257801d009a530a060c0431b02017400a8088814312d402e8089012f18249ae40898032000401391710006411400c80011bfe380c04981990f0e452c848849703e9017600c80270006000403890d522e241143c3805d092e22848a54075849a2c3a038c6090d0a12d4000935d0dca066c647889d00c7208c038402d8006000425880cb002612d47628e6119da33bc0168e87030e4e6c02e806f1d2e0984758819b049226aa016c4b10196004c00080031cc233b400ac5a501a5004e0008ec8801716340d4400380260004001801521ae004c001800b093a000400c90d5023e0a6c09e40158016000c0098001002a57d424e8ca92166429462b84b121a9005600580590006004c058849d0695002e001800b00260004743400b913e000c0098001001642fc33190d70942283c01c81350b9e5a2c0548489149e12c42fc90d50d260412005c0130002025c86b8013000202c400c90d509421a140128beb10c205d45b690d280070144258800b061e018c0008a11011201fc03a8003005a190400980b1002a3b148b880e10275005600980012a36300c15580a101823b1c88584a1002a283a060c69118ae443a050c299016644bc0708ea480c7022403a802d0016000420c84b100c6546c60191771d960a24396814880c70224016800300ea002c187810f002603ac2588001225a018c762917101c24422044c0890006000484784b10026000c0cd808900ea0534000818718060a2473a89970016128446180c08007028400185970a5612cc076400380164b8c016800100062fac24b84b119523b1c55e8ea480070004349800280eb4f94016c00100ea00b4259852b0b2e030c06b8ec9093a03b206bc5970a5612cc00080191162125c07680cb274239d204fc17d117d00b603a800b0026017401680011d9245cc24e91aa80eb002c00980b10002128433180c3212612c48ba934f0275002e000800b096a01d4304935d013e030c83d409f801612d403a860926ba1a140a6800100a2030c9889075157a1e3c8479085054a300a03ac00b00320534000914b01864c44848825b225d002e0058075012f0bb433a8096801701d40a6800b2622035c3e5809e8017002c03a800122e645e402880c31806424c152841922c1002e03a814d00020144988800b013e1f2c8b980d78eae028624b88b0813f00b400084b1010e0a94150910d22ea44c418f91608017002c9d793a680eb027c0928075000245348a480512a3501d6050819d000212cc2958597121645340288075223612c4031914b21ea2e84998409f8002027c0ce852b096612bc050914d27ca3ac425081451afa59a204fc0c300a202c4000914920f6300c20c84b118461b548a590f5008a089204bc85d234902260c095f32755018e17891bd26bd) (ReplayFast.packedGroup 6 0x80e0008f788403000469b41fd80023f720fdc0011f1507d60008f9683e300047c641ef800238fa0f4c0011a7107760008f8883a7000469d41cf80023b920e6c0011f7d07260008fae838f000472441b9800233620dac0011f5906a60008fb0834b000472141a180023eca0cfc0011ee906760008e40833300047d5419580023e7a0c7c0011f4506360008eec83170004711418780023bba0c2c0011dc506060008ee682ff0004681417580023e520afc0011dc105660008f8282af00047be415580023baa0a7c0011dd105260008fea828f00047e9413d80023fca09dc0011f8d04e60008fa8826f00047f2413180023f5a094c0011f41049e0008fbc824700047ce412180023dda08fc0011fc1046e0008fce821300047d2410780023f0a082c0011c99040e0008fe881fb00047f640f580023fba077c0011c7903b60008fc881d7000472240e780023f0206fc0011dbd036e0008fb881b300047db40d780023e6a068c0011f75032e0008fe2818f00047f840c380023f12060c0011ca502de0008e4a816b00047da40b380023522054c0011fcd029e0008cd6814300046ae409d8002355204dc0011aa102560008d3e812300046b0408f80023402045c0011abd02260008d5a80ef00046a14075800234f2038c0011a99017e01c84890d8211e403b405d90aa1c0a02dc3db07c22a7a029c8b100023f3404d8fce809f15042574019851e176c4eb40138c8215642c687348007017c257400180024734029400180024ed4029400180060a0c00980190002424c029804f002618745b080790181014e00980190006000400d8f6080a307745d581da809f004c30e800305060172009c08b034601d40388003000259548e680890026161c2d1859705064584823917322f2053c0c387771d92521ca89822100a5004e038808f02ca022403a96550116000c000828322c2004ca43815900b6014a009c013011201d40389655000207cc001828322c2473482383570116068c0888ec900a232ec1688693009e2602047c08900e2473403a96550116068c001938b2cda023c1628b7505060142045c003050601c4000808900f2435a044c075025a01c203ac0750002452c009807100060a0c8ba84b51bc63b1c123802b007e05c40ca8ad50b2e14ac0aa40758006000404e828322e901c600180011ebe01d400980030002006c7b0808b0126198c0488f0f1e3e01c401581811162092c58740758026000c000801b1e923d8425a86090d0a4d7403a8f5301120e8424b84a1026e38ca044c00300023c3c2c385a50b2e3c7c37287fa80eb0004001801b1ec21a143048d251a421cb4abd878f0c6e0a2479e85c30b7a4b1403485a50b46165c78f8f631eba113c33f8c2680d31824342863717160e82011d369267e18f2009c069004602340094061ac1a16fa028c00121ae3b248b090472126553c8a64013804651040008013246e552c085811d2a26452c89790d521220ba403080508027008ca20800122963b1c24e811d2a9655c486a810b22ea004c081912e8047000c0008f5f0006000400d8f61096a1824342919917d204649cd93310b8e4cec9ae86371e920afc7a9854d1ec63c3c01191e91e7a19fc58440698006000479780690002442c03e964100e901a600180011e5e0004034910b000200fc0b89665221236c487a8075214a43fc3f680ef096a041c3048449203204a49ae8e9713e602dc84a407580060004141910c80d30004999910a80bf083c51b405b802644c2029c00100ea4532028c30700a5013ea878369073e0d1a026c6ab0a6a0cd429a81fc80931abc30d8680807719dc2258c0c805b54940dc40258c1e0afc2e3820c80270ba48d287d90f5e01441468449063a52442fe8bfe80070134012802d0966004c00180010a5653742cb890b007639846768ea52cb201bc1788ebb1cea327414c83b7009e09cc3e5880f0fba01244b981231d0d012601280011d624504043403b804a00b429584b30b2e242c02694dd0c3a000c000802700761f5c3e6804900b6409407a8dc12cb201bc891964d20e9016e024803b0fae1f34012802d009a12cca6e800100b6596436a9653027e2c0202dc01300060004817828f0ac5012601d87d90b221f5c3e6802700920094016852b0966165c485804d0026000c000830f12e61a4c458849700be016c22980692012223c4ff406989665374b2c8a1112b2191c157405b809a009401685970a561a4c259890b29ba004c0018001204a370416395f521d500ee012802d0a5612cc2cb890b009a537430e80130006000499192eb204a03d46e0806f12e600ea026c001096200947638049005a165c001904500261e1cb2e8c5f092e4354848956f27b900ee000907527ba42ca009c025005a000c009805b02ba00ec06e805c80770094009802d00b605743468003000218249d096410b2e46040e4801d002201342d080691cc200ec27589630272212c52580d880d3004c02d91990002009401680570c121a348c0823b01664e840ae86471162125c068405b80260064012802d0002016c09888d680b7016c0098025005a225c00c8003000201a48bb805d0cfe08a489780810c5101a602d80132342125c126813d0025016e012805b005a004c00c80011d0e032c758803b191e02d434293a10cfe26f40c08e7480b7009401680030002)))) (q (q (ReplayFast.packedGroup 6 0x389202ec18300b9023673983b3207a3aea033c067020a25cc112859f096600640dc80a72cba14ac7ad94dd01de071c075808d03de0edc047822b28961a1403481c50e42250c33f80c0811f0edc0a9836a811b01fc04681e080cf1564033808f094612d411585a502b625bca1b80b726ea491435d84f308620302047c0670a6206e4053806700fe12bc046c5a50fe1019e2d281ef00ce071c0468225011e028e390868f0b4a0f1426384a31eaa11ec449408f816e030422585890dc619fc047822b0e661dec44a91ad2701023e3428367195d023634980190372029c2ac85a50126516c44780d5094a069407782ab2a2a03ac34882b901820b2488188ac80cf019c087822503721a4c0958b7a80cf202c046822b00ce1a3c06087330946156405b86e30b121694b238b9712c9019e0dc84a900cd023604681190c121a1425a830f095e06941308249122e19fc2e280c0811b12d43428609294e019e053872d10210066007818a8013006400492dc808f1a3c90b403789620012019c6f90e5d008e2588102801f04b40078023011a036a011d2ed02f6003c503822b0066011c09c80f703e600dc058802303fa2cd4aa1933f2a1e0da41b8813b06ee1a7414983cd04f60b440a3824708922a0a023c1f3006e00cc058816f0d9d00de00780372caa07f201bc00f006e4ccc0a34037801e023406d8a070456091c187803306ae09844e44033806601f4304944d006612d43048685294e00dc3f6820e806f00cc097803712d22ff40cf80ef1662055a01bc12f03be0822019c00f239a0562007d333001d00b603e8004801f46cc10d8037006600b4250800e805b0b5c16280d70516048a007c037001e18c444f400f801e556c01982d7058a0b6426284b3005a011c1458106808f00cc01b938b027e0b1402381fb207a039a023c2d9058a0b5c259828b005b06a40da81dd246a02d2007c033006e1904162830705ae003c0da82eb113e18c4016400f806e0b5c16c8b2100664e2c162808f0d1e131426484a5008e1124033846f0f2e460c31b8251001d019e14580671405023e0198641058a0b6423a8b3d008e0a2c09082490b9e0d5c5bb82671861019e1ab8120806700dc0ca82d9042a0b5c087938b027e00cc03e84a1113e1d1409a82550236019caad8221207a07c2033c1c90b9e09a43678a04806f1904162830705ae0b6401b80d7039206a40da81a508920bac4f886f3044500de16282d9006e1fdc023c28b039900de01b8195044a218c110403784920b5c16282d9006e0bac09180eb089209844e6867508ea1a3c10240378c820b1418382d704c2271a00dc1a30109003611294410349001613e8181000a00dc0c5804b093a12d4411945b11ae131c0c38241029e161c37180ff0041001600d8689030202bc34481870dc6001401b818b093a28a2002c689030e1b8c01b818b0d1a061412686850cda012c24e801b011e05fc022841f0b12163c0a7824100ca5974121825b0052556407d87c10f8e019c00687b90c0e16e4a5684db253600143b088d4806f006c01b81810932011c0a784f301461a240c386e303d612844ab8c7501d2563460340df89f213fc34f837b0dd9028e05181850302011c0a784f3096a006c411945b030e07ac12086e30cfe113c6538c6311d613fa051c181008e053c27984b500361a343c08257030e07ac37180a3194e25745cc86790be205540f28ca0814703a427f80f32529011e023856b0309011e25a852b175e057c2cb8181061e011c0aa82910146061c02b86e311ae597c120844f0b1e316c5f98475081e103466f40a38036023c0a24047ac821a1430480470e7a2d32023c187008e015e1168b97109500ae2a884110a9d006e00d818d030200ac0a780df0146061433180568147006c0c68181093200ac0a784f301be09240518a0f0942160c01c86bb1706122411c8c7518e21b8c2f081870d1231ca051c0df0056053c0c080578316028c417402b84fa00ac0c280df0492060424c80570316597c25085830482596c5b78187089e19fc3718b8d19160c5462740578056061406f8249026612cc047817f00b2098402b81b102aa0a8c2958c87175e4a6c16f891283630e640d9405780560164130804b030a037c1248181048203fc44b818703660ad40aa402b8266037c01581b1031a015c0af829707c605520d8c18103624b8c0c541b1850e090443180de805704cc0c082870482037c971818b01fe00aca91815f00ae0632015c49901be012c01580ff1d7a548c0d785b9031a06c40aa41338966060400d8597031a126409980df039e12cc2958baf02be0a4c2cb808f02fe061416d8249050a05542dd8289289a4a645b28611141e4f3c1308b5a851324848658912850b5904342964f050a249a143c97302aa037c0ae965f031a511c0c541b383021a140c3836703650a1633f818684fb006c0c642798d9a106a000c00105a509ce0008b4e84d7000455f426980023152132c0011ef5098e0008c2484bf0004481425d80020bba0eac00103a9096e00094b484a700046ab424580023562121c0011db109060008edc847b00046a9423b80023e4211ac0011f3108ce0008e4e84570004728422980023f42113c0011f4d08960008e46844300047e642158002351a109c0011f0908460008f80841f00047bf420d80023dc2104c0011ee5) (ReplayFast.packedGroup 6 0x182cb30404181020a02019c05b055600bc033819d02a2041411582bb016d004e0198013096a016c06084b3021e128c1ea81a302a21134020804f0d6648240b0837b26520e44588404f8182004c25981050b1a113425a822b0b9e19cc08784a307aa07cc0778357009e01bc4a99369267e153c25e8f5480df30ec25e8c3e809f1d1c9c3869d0d520dc42e88c30808304140f7903d016d004e060805b00261a14304803d00ce06740a8935d03de01bc082819b0b1a2b94020935d07aa03ac0e283b716862b2c47e804e80df327c01e401380b60aac0f98013044a098412480330182089422581a302a2002c4e24013818208ac3398693011e0414033819d002601bc07580810c1e14fc500406f8182023c082810f045619cc05381b9034631140f780b700fe01bc3b6811100022b22047c0c1045619cc05b8003033a163c371859700ae32ba005c19d007a015431386310162030493881050016163404781ef097a4d72058c0c100aa000c31384b30c6600f411294dd0a56015c66f80eb095e08acab482eb1025023e50a95691345015602a808f0da502362278b2f011a3b5a047c59700ab030401e822b044a00f433b810f00a9023616182d51d5a0a2c74f4077807a0894115810f0cea296201ec685044a00f403b8367016e050c0604077896a011a01ec067033a12d43048225016e04148d0858b018a03049ae867f0079016e00680048067019c0ce400d8066003411280f30ace03ac0f1800f04660a5c8e680ef288246cc166826b038e578c3ff827704ea0edc9da81ee807b04140cd8ae5065d00ce0078033023a01da019c19d061e473408880f3096a177403b954923aa55a425a85dd00ee48dcaa5954902ca01f49c18b2f03de00cc01e91d5239a000402d403380fa3a947638ecb1d764b5438683b70066310a02dc13f154a023c2cb85490a9602342458aab043a016a047c4b50bba2a9c2c780c080ef069405891cd001e07cc18780ef04d603cc33d84b50bba030401f807902d253e40ce83f3038d012625880f48007006c258807700065704024822880ef01dc024965f096208ca03bc0770092000c13784b1186a042cb2e821102a61e7a03bc049009b12c4065404987f2000e001801b80f20012001c003003500ee154829d024d006e258801b018600ec0248229051e12cc29584af018e094c041859b0cfe013444380bb0c2201dc32a95610af6064c0ba83d3011e05cc099810b05c22212047c52b0966242c05940778a56166c44380c3009208a4147808300ee15442a78c87286e0c1408582e1256205d203bc25316c9013634b9584809312cc2cd815d01ea516c336965f04660134a9a80490e620cf201dc01b018e12cc008803b0452057407a945b0cda597cb2e85a10466032c108825d0dc603eca9a88f111aa1cc40e095608077006c061828f2cbe08ccb2e80cb042209743cf401b803600ec071813a807701dc7ad801b039a12cc2cd91c5024e0a9401d8c6b03f6052c076844b0a56190433b808f0242247c4a6921d00ae1ba2090c59b03865584506878910fd023e46688ef0c66237203bcf5b00360734259859b238a049c15280ed089601dc295890b095e59043068a370c1604ec33b808f026602ce95b84cd0de9023e259852b095e01dc485812d0c4a2f6200dcf5b007631ac259859b238a006c04780b32c82183409e814703fa2eec0fa8749076e10e409740b380363d6c05980e303f902ce2cd84b3238a3d6c01d8c6b0036023c64780b281c7166c64740b3853204f40a381f508960edc49f891d087211c4203895f28b5023e00d8f5b007631ac259859b238a55840cb808f01c602cc0fe40e38d0a038a059c13d028e07d422588cf076e070c49f408f80363d6c01d8c6b0966166c8e2852b2c8204f40a381fd177607d41db814b025e04cc1d585d8807712cc3fa8705087a558200dcf5b0966166c8e28641060e0484306803b00361fd41e781932ac100ee259852b024212bc7ad859b238a1fdc0e58677051e0bac01d8bb9176a189466f8bbd00ae04cc3b48771181d00ee059852b0966242c313862b0c5a287200dcc6b0966166c8e28641060e00ec11a8125076e052c175808f00362bd201dc29918d612cc295859b238a19041838121095e00ec1db814b025e04cc466862d15dd04ce259852b0386516cab0843910ed04be295859b096604bc5e78bcd0ef21dc45e8862517a504be259852b095e189cac2403b853212cc29584af0c82166c8e281f105d6112c097803b0c4e2ec2097c4b30a5612bc2cd812f0c4a28343168395115904be0f4852b0b3612cc485812da856212a090cf5b0966166c8e2852b00fe04840968299026604d40f8867705d6112c0978939123624cc90e81d119be24f42b783e1125d04d614c91c5076e04bc48e8941026a24fc1c9863328b504d63bc8771128648744a3413387de0d64ab0412f85d6112c498920f126504b63fb813105d6015c371893a824301fc11a81cb024a052c175808f11be006e0b682128007048400d84b1157a094c0014121896614ac5d78089000702042cf84b30a562ebc001827112162af456e8173023213f419e83870e91046646c8c32821f03040828733045500d602c803501ee03fc8244035806a4362039c69300e503ce136822a801703041158105001603ba058c00f046502be65a8e270282)) (q (ReplayFast.packedGroup 6 0xdc41ab82ab179208bc3188c28806709b40028073008e0a2c15080e72bf622dc11d402f804a0024006813902b2052450784a10d7604dc279858b0aca07d4a898005029a126463785491625009601980250b9e00bc0d18009010a00dc107820302ae13cc1ef84990632000201bc1a3010a173c2d2803707be0004507889f0d76549401c849925fe31dc2858509156254fc64440398b4a214c44f80cd0346021401c80a301c218bc40586312ad602a41318bf917de1da45fd4039834601340424037808e08841da80008067009401781a30942021400083df04060ed41104025801200340a48a0f026e1aec24c800d09420334336813709e6068c012800509061ac42c4813d01460122017c5a5001200bc25080392a8a16840198149027a01ec09b4033805e227ca928009141e1aec2508033006e040c9bf80ca806f01e401b402f8066013c3368079000a12c4017404f80021694004945b09460194236804f265a1e9c1c38377088a04540ed404f8b4a019c38f804f08f20142033c5a512de153ca9f87e711210196004805700b62e5c4e5405b8eb649149c3876680af002410980fd2cea02a2019c5a500121a4c8e280a3019a1294250803d2206000400692450eb60244447803280a712c4108404780a6051a004c05b008e020c00485970a56000c45884a10002044413980572c824e84034872d04ca027a02bc04700b622c4250800302220024000827300ad018606581e7018d015e2cb852b0966242c46b88971316226403680572536264c4c384b10a26032a02dd2e30031011e2598005008e378c00c4047800a003c030852b096600b425786110b2e0014007890b007e2c740558046801312cc2cb852b1216000c03a8009005a0014042800f02724a6c023c05b256d0026001818f041212cc2cb852b1216002497180010032044407d849f175e1a34091804b25961f0440084b1044e59041f1888f11a604a40fc80d68013000c0c782090b2e06540ff8009008e00043cf88d7112e323c0328310808f000c2cb84a10742011a004c003031e01d425985970a56242c00c813909ee19d409184990011018603e938b00b705ec46b85970a5612cc1ae809880ab07dc4a78ae8809f1afc37640478962089a020c693001a0004020809b111e57d40d040418d260004013800d2bea058c04a888f01ad00f6251854f08f63d52019c0a901a231b4109402f8032003400085a52a6a032c08187310e66031c34a846d0f4e3d4406f945317cd006600682830966000c2ac800d0002165c295890b09620064017802707be058c110402f89620034000802f0ab2000c2cb852b0966242c00c802702c6032a017c001001a156400185970a5612cc48584b10032009c349888f2bea058c0d04019844e0f7cafa8195042e02d400180d6801b04dc000800d000a003c07a8019028e5104a4180db03fa0ab403c82b7027209fc09d4019801a001400c802580f204e200cc01902b2000407d800d000a003c07a80252a9607f4224824d02021f0c0ec40258032068c088800102b203ec006800501b600940fe86cf0359009600680050002003c07a80db007e0a8c123801903460444187815901f600a4a7c813b004a07d420c813d089e19f42c7832705e6205c24b8801238e16e4aef4025801a00140bd8019034604440ac800101f605041308a6280330034009d1cd0009003602481370002004c09c800d028e02840448693111e036c00c8159004a07f4396878f231204ac425813b0b72252c1258149052a20dc0fa4025809602e200cc00d028e02843498001026e004c09c888f01b6126411f81fd04960aac4cc4013801a051c00080490006052409b882f108e1f2434980a10112035444781590356036a006c1370026003409c40138026052461680008027004c0fe8001000612cc09c80ff004a1f143fe84b1003203d40ac8047029a06fc09e4025800604e407f8100803312c4b2c80f4802700041528137001a04e46df80ff02d61f3a006c0030292000409b800b905e06f44234001801a000401b8232800f0efc0b3872b107602b49e891ee800300bc00c80010026001c033819d01d647cc691843b00160894012830b0182043c03b8379089e08dc50f402f8002001c320825f007900660008013000e4ca469180ea800300040d2401380020694259800701d60c7c0c44007800e002e34980010372223c0d24007800206940098067033a00f40069331100a4b542e3804517464e6c75f934f00aa12fc25d8007285620a49ae8b3d08ea02bc0be800b11c6018442f40078026019c01e8225001a1b7c66a8cef000e0a3c5574013807a0894000868f0b461c8426485ef092e004c99885c71d7e0c5a009c00d1c563a7433a800985d6173c0044007833a0894313808d00164d7465a4001800e071c000822b07c600f2000c007038e1cb405381b90032019c0ce80130d26332c0bb82cf230208fc5cd80eb235212b414a80b70222000454a867304f203042d1854e8027001c0e3801903e6089413082a10492271414582c301d5001e02d8013000e259c0ce8151112e041405b802f207a07ba017c4b5012d001e00980a70372016c155802f07aa08ac0198003096606746be8151092e021c3e987cb0f9e203c8d687e5016e123c96f84f1000e02f4077839d008203acafb81ef00fe078429b80a50c1a) (q (ReplayFast.packedGroup 5 0x3942a685490a3a00bc07886e88043047c073823b0442063c14795fa8037001c03f800900b200840ab801b022249bc0c786e501ee230200dc009004a001c25684ab010212d42d2809300361a1403481a70e4206dc4b180568043001c016802500120084107882f185a211c10487c901264ae4101402180b2001c010811101f62262010c007005a01fc188808100120094049967500420d040834007800e227c00080330012006c01480050046083c0ab8c2d0411008e003889f0066000401480050012008a015c09d185a0252014c89f0002006c0048025096a00fca708b1d25da4fec09f84f503a6026c04a903d0139006e00d800900a6008e02684b12cea040a010c11b2cea0882003c033005616942d18b6f006e283c0008021163a001a010c03f008a001402680090096008c10480d70332033c11340078056002401285a316de00dc5078001007616942c38033096a121424b84bf0ede184c30a8611008e00a401a80490042152c96493cf180e4bb400382070b6600141188c2d06220822014c00102ae032c01c818f01ce00a402580f7096206bc0029441034101260158009004a168c5b78037090a12fc24b8a0f000200ec2d28587006612d401a802109fe13e460383870322082c57491b3000a30b40cc82270cf2244201ac20f020603f407d80c880430004025851909e620bc4218847109e1f240248213006a55642fd8020809319e40f6882c808f1b7c04e8245013602fc0484037804a002401d85a30b4a12d435d847b0a8e120401b8499008e164c04e8201012a13cc07c8aac808f009425a800906ea0dfc036808b163a086423b80548077169425a8111141e56ac2c9838306ea044a01bc4b500e2026c2c9402b8066002401284b5006e1a343448b6f0986128423d847f000200ac07481110ec205c4002804d1722093408d861f024900ae01284b5098611fc23d84a1001200dc3448b6f0d1a00cc01c8ab709f22e749e88c0702321abc0c88baf0056076c0dd820b000a096401d81ed00c2089a01cc00102ae032c11084b1049a001403c91b3031e4af4b184037804a12d42634033804a002464786850c1212d4031402f80fe00240cc821301fa02a411a81d500b900960128009006600bc1048109000259d40c7402f80660004017826d000a009c9f2816302ad008e61680228067002450786bb0942227c01780252a4a00dc019820f26fe055a01bc10926fe063a019c02f04da00142e78a0f09d212840a6803309324bfc07c824f1562152423c8c770a123222019c02f04da00140a685cf113e283c27484e309420024038811f013612c406580e128564f9c0d080330262) (ReplayFast.packedGroup 4 0xc003800500da1a141ce923d24e21e1c275939b000200642de9683097e311c2a78015258900160098003001e0014003923d0f0e4e6c00580010032125c00485a50b4601040188de9002a005c00884750cce003200bc00b000e13ac00181790e5a0b0200ac003001e0014015809a801b004423a87668013001c3c38003001200f426340098006001c93885bd247a003400c800100160e7438b87210e5a37a400a852d258a002404d821f012100560038c5f0f0e125c91e801923c2016c008401391ae12d40018609000e0e7493885bd294e002c96284af003a1e1c24b892b116613ac021935d01a600542d1878306ce04340bc801103ae253a008c0a901fa08d40cc95e10395002e00384eb247a010c1a9834d07060dd4a2b94c3022d000e00b8007247a004c001800d0002009c0088253048a57d40b180d9044e169441a40038026001c91e8001004e004400b8003044e30b422d81030f82037419687cd045201ac0854003800e005c91e80010026004400180930206002c11440178962004e00980068023001c0268012801308f404e86b4800f0024012800700fe00b400d80012d1200441078157041a4f341044011804a006c00084a12972002450786bb000e005c44f805f0cc65a24016807f003e004404083110042)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35051 : (runProg 6 (evenMask 217) (s35051,get4 s35051 0) p35051).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1086 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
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
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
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
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [58] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 20] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6265 := (m.poolC false [12, 43] [24] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6267 := (m.poolC false [12, 43] [58] 0 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [24] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 43] [24] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [58] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6421 := (m.poolC false [20, 43] [24] 0 0 (by decide))
  have Z6422 := (m.poolC false [20, 43] [24] 1 0 (by decide))
  have Z6423 := (m.poolC false [20, 43] [58] 0 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 46] [24] 0 0 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6641 := (m.poolC false [43, 53] [24] 0 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6643 := (m.poolC false [43, 53] [58] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [24] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 43, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h35 h38 h52 h71 h72 h98 h99 h104 h108 h110 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u38 (R u37 Z1873 37) 38)
  have u33 := (R u38 (R u37 Z1874 37) 38)
  have u45 := (R u38 (R u37 Z1875 37) 38)
  have u53 := (R u38 (R u37 Z1876 37) 38)
  have u5 := (R u38 (R u37 Z1877 37) 38)
  have u102 := (R u38 Z1905 38)
  have u40 := (R u104 Z2011 104)
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s35051 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3489,Z7186,(R u1 Z3 1)⟩,⟨Z909,(R (R Z4826 u8 8) u72 72),Z909,Z909⟩,⟨Z1533,Z5507,Z1533,Z1533⟩,⟨(R u52 Z2668 52),(R Z6643 u108 108),(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u101 (R u65 Z239 65) 101),Z3861,Z7341,(R u101 (R u65 Z239 65) 101)⟩,⟨Z1091,Z4934,Z1091,Z1091⟩,⟨(R u98 Z1758 98),Z5774,(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨(R Z2883 u40 40),Z6780,(R Z2883 u40 40),(R Z2883 u40 40)⟩⟩,⟨⟨Z588,Z4214,Z7517,Z588⟩,⟨Z1189,Z5124,Z1189,Z1189⟩,⟨Z2224,(R Z6030 u71 71),Z2224,Z2224⟩,⟨(R u121 Z3143 121),Z6914,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z726,(R (R Z4738 u8 8) u72 72),Z726,Z726⟩,⟨(R u91 Z1384 91),Z5372,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2432,(R Z6267 u108 108),Z2432,Z2432⟩,⟨Z3292,(R Z7050 u71 71),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3572,Z7214,(R u65 Z31 65)⟩,⟨Z930,(R (R Z4860 u8 8) u72 72),Z930,Z930⟩,⟨Z1550,Z5577,Z1550,Z1550⟩,⟨(R Z2775 u53 53),Z6710,(R Z2775 u53 53),(R Z2775 u53 53)⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z3990 u8 8) u72 72),Z7399,(R u1 Z417 1)⟩,⟨Z1107,Z4985,Z1107,Z1107⟩,⟨(R u104 (R u98 Z1857 98) 104),Z5825,(R u104 (R u98 Z1857 98) 104),(R u104 (R u98 Z1857 98) 104)⟩,⟨(R u121 Z2934 121),Z6806,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z630,Z4330,Z7577,Z630⟩,⟨(R Z1224 u8 8),Z5173,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2243,(R Z6074 u108 108),Z2243,Z2243⟩,⟨(R u110 Z3198 110),Z6941,(R u110 Z3198 110),(R u110 Z3198 110)⟩⟩,⟨⟨(R Z776 u71 71),(R (R Z4760 u8 8) u72 72),(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R u91 Z1422 91),Z5404,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2471,Z6346,Z2471,Z2471⟩,⟨Z3311,(R Z7071 u71 71),Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3645,Z7247,(R u65 Z69 65)⟩,⟨(R u91 Z980 91),(R (R Z4886 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u91 Z1596 91),Z5659,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2806,(R Z6733 u71 71),Z2806,Z2806⟩⟩,⟨⟨Z488,Z4054,Z7429,Z488⟩,⟨Z1129,Z5033,Z1129,Z1129⟩,⟨(R u104 (R Z2058 u102 102) 104),Z5860,(R u104 (R Z2058 u102 102) 104),(R u104 (R Z2058 u102 102) 104)⟩,⟨(R u121 Z2974 121),Z6837,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z672,Z4486,Z7638,Z672⟩,⟨(R Z1250 u72 72),Z5242,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u110 Z2359 110),(R Z6114 u71 71),(R u110 Z2359 110),(R u110 Z2359 110)⟩,⟨Z3247,Z6968,Z3247,Z3247⟩⟩,⟨⟨Z804,(R (R Z4782 u8 8) u72 72),Z804,Z804⟩,⟨Z1476,Z5431,Z1476,Z1476⟩,⟨(R u98 Z2577 98),(R Z6422 u108 108),(R u98 Z2577 98),(R u98 Z2577 98)⟩,⟨Z3352,(R (R Z7100 u71 71) u108 108),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3764,Z7302,(R Z164 u8 8)⟩,⟨(R Z1038 u116 116),Z4904,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1640,Z5746,Z1640,Z1640⟩,⟨Z2853,(R Z6757 u108 108),Z2853,Z2853⟩⟩,⟨⟨(R u27 Z522 27),Z4142,Z7486,(R u27 Z522 27)⟩,⟨Z1145,Z5080,Z1145,Z1145⟩,⟨(R Z2140 u46 46),Z5972,(R Z2140 u46 46),(R Z2140 u46 46)⟩,⟨Z3052,(R Z6888 u71 71),Z3052,Z3052⟩⟩,⟨⟨(R u110 Z704 110),Z4646,(R Z7716 u108 108),(R u110 Z704 110)⟩,⟨Z1350,Z5324,Z1350,Z1350⟩,⟨Z2401,(R Z6168 u71 71),Z2401,Z2401⟩,⟨Z3272,(R Z7020 u108 108),Z3272,Z3272⟩⟩,⟨⟨(R u1 Z833 1),(R (R Z4803 u8 8) u72 72),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1507,Z5468,Z1507,Z1507⟩,⟨(R u52 Z2652 52),Z6490,(R u52 Z2652 52),(R u52 Z2652 52)⟩,⟨Z3412,(R (R Z7153 u71 71) u108 108),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3517,(R Z7195 u108 108),(R u1 Z10 1)⟩,⟨Z914,(R (R Z4838 u8 8) u72 72),Z914,Z914⟩,⟨Z1538,Z5527,Z1538,Z1538⟩,⟨(R u101 Z2729 101),(R Z6648 u108 108),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R Z294 u72 72),Z3875,Z7350,(R Z294 u72 72)⟩,⟨Z1095,Z4953,Z1095,Z1095⟩,⟨(R u98 (R Z1762 u97 97) 98),Z5780,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u104 Z2893 104),Z6788,(R u104 Z2893 104),(R u104 Z2893 104)⟩⟩,⟨⟨Z603,Z4234,(R Z7547 u108 108),Z603⟩,⟨(R Z1198 u71 71),Z5134,(R Z1198 u71 71),(R Z1198 u71 71)⟩,⟨Z2229,Z6038,Z2229,Z2229⟩,⟨Z3155,Z6918,Z3155,Z3155⟩⟩,⟨⟨Z735,(R (R Z4743 u8 8) u72 72),Z735,Z735⟩,⟨(R u91 Z1389 91),Z5377,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2441,Z6296,Z2441,Z2441⟩,⟨Z3297,(R Z7054 u71 71),Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3589,Z7225,(R u1 Z37 1)⟩,⟨Z934,(R (R Z4865 u8 8) u72 72),Z934,Z934⟩,⟨(R u27 Z1554 27),Z5587,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2784,Z6716,Z2784,Z2784⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z4006 u8 8) u72 72),Z7408,(R u65 Z443 65)⟩,⟨Z1111,Z5009,Z1111,Z1111⟩,⟨(R u101 Z1901 101),Z5837,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2939 121),Z6815,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R Z643 u5 5) u45 45),Z4358,Z7586,(R (R Z643 u5 5) u45 45)⟩,⟨Z1228,Z5180,Z1228,Z1228⟩,⟨Z2249,Z6084,Z2249,Z2249⟩,⟨Z3202,Z6946,Z3202,Z3202⟩⟩,⟨⟨Z781,(R (R Z4766 u8 8) u72 72),Z781,Z781⟩,⟨(R u91 Z1426 91),Z5412,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u104 Z2481 104),Z6358,(R u104 Z2481 104),(R u104 Z2481 104)⟩,⟨Z3316,(R Z7080 u71 71),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3708,(R Z7277 u108 108),(R u1 Z89 1)⟩,⟨(R u52 Z1002 52),(R (R Z4891 u8 8) u72 72),(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨Z1620,Z5705,Z1620,Z1620⟩,⟨Z2824,(R Z6737 u71 71),Z2824,Z2824⟩⟩,⟨⟨Z497,Z4082,(R Z7437 u108 108),Z497⟩,⟨Z1133,Z5053,Z1133,Z1133⟩,⟨(R u104 (R (R Z2063 u72 72) u102 102) 104),Z5868,(R u104 (R (R Z2063 u72 72) u102 102) 104),(R u104 (R (R Z2063 u72 72) u102 102) 104)⟩,⟨(R u121 Z2978 121),(R Z6867 u108 108),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z677,Z4522,(R Z7668 u108 108),Z677⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5285,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u110 Z2368 110),(R Z6126 u71 71),(R u110 Z2368 110),(R u110 Z2368 110)⟩,⟨Z3259,(R Z6975 u108 108),Z3259,Z3259⟩⟩,⟨⟨Z810,(R (R Z4786 u8 8) u72 72),Z810,Z810⟩,⟨Z1487,Z5438,Z1487,Z1487⟩,⟨(R u98 Z2587 98),Z6442,(R u98 Z2587 98),(R u98 Z2587 98)⟩,⟨Z3359,(R Z7106 u71 71),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z175,Z3811,Z7308,Z175⟩,⟨Z1042,Z4913,Z1042,Z1042⟩,⟨Z1648,Z5750,Z1648,Z1648⟩,⟨Z2857,Z6763,Z2857,Z2857⟩⟩,⟨⟨(R u91 Z548 91),Z4158,Z7490,(R u91 Z548 91)⟩,⟨Z1151,Z5085,Z1151,Z1151⟩,⟨(R u110 (R u98 Z2160 98) 110),Z5984,(R u110 (R u98 Z2160 98) 110),(R u110 (R u98 Z2160 98) 110)⟩,⟨(R Z3100 u116 116),(R Z6896 u71 71),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z708,Z4670,Z7726,Z708⟩,⟨Z1354,Z5333,Z1354,Z1354⟩,⟨(R Z2407 u39 39),(R Z6208 u108 108),(R Z2407 u39 39),(R Z2407 u39 39)⟩,⟨Z3276,Z7030,Z3276,Z3276⟩⟩,⟨⟨(R u65 Z862 65),(R (R Z4810 u8 8) u72 72),(R u65 Z862 65),(R u65 Z862 65)⟩,⟨Z1511,Z5478,Z1511,Z1511⟩,⟨(R u52 Z2656 52),Z6514,(R u52 Z2656 52),(R u52 Z2656 52)⟩,⟨Z3418,(R Z7164 u71 71),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3525,Z7201,(R u65 Z20 65)⟩,⟨Z921,(R (R Z4847 u8 8) u72 72),Z921,Z921⟩,⟨Z1542,Z5540,Z1542,Z1542⟩,⟨(R u101 Z2738 101),Z6678,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R Z298 u102 102),Z3882,(R Z7380 u108 108),(R Z298 u102 102)⟩,⟨Z1099,Z4959,Z1099,Z1099⟩,⟨(R (R u35 (R Z1787 u33 33) 35) u39 39),Z5792,(R (R u35 (R Z1787 u33 33) 35) u39 39),(R (R u35 (R Z1787 u33 33) 35) u39 39)⟩,⟨Z2900,Z6793,Z2900,Z2900⟩⟩,⟨⟨(R Z613 u108 108),Z4250,Z7558,(R Z613 u108 108)⟩,⟨Z1203,Z5147,Z1203,Z1203⟩,⟨Z2233,Z6046,Z2233,Z2233⟩,⟨(R Z3181 u46 46),Z6927,(R Z3181 u46 46),(R Z3181 u46 46)⟩⟩,⟨⟨Z753,(R (R Z4747 u8 8) u72 72),Z753,Z753⟩,⟨(R u91 Z1393 91),Z5382,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2458 u46 46),Z6304,(R Z2458 u46 46),(R Z2458 u46 46)⟩,⟨Z3303,(R (R Z7061 u71 71) u108 108),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3613,Z7233,(R u1 Z43 1)⟩,⟨(R u27 Z954 27),(R (R Z4878 u8 8) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u27 Z1570 27),Z5603,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2792,Z6720,Z2792,Z2792⟩⟩,⟨⟨Z459,(R (R Z4022 u8 8) u72 72),Z7412,Z459⟩,⟨Z1115,Z5016,Z1115,Z1115⟩,⟨(R u38 (R u37 Z1915 37) 38),Z5848,(R u38 (R u37 Z1915 37) 38),(R u38 (R u37 Z1915 37) 38)⟩,⟨(R u121 Z2943 121),(R Z6822 u108 108),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z654,Z4374,(R Z7616 u108 108),Z654⟩,⟨Z1234,Z5188,Z1234,Z1234⟩,⟨(R u110 (R u101 Z2311 101) 110),Z6096,(R u110 (R u101 Z2311 101) 110),(R u110 (R u101 Z2311 101) 110)⟩,⟨Z3211,Z6954,Z3211,Z3211⟩⟩,⟨⟨Z789,(R (R Z4771 u8 8) u72 72),Z789,Z789⟩,⟨(R u91 Z1430 91),Z5420,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u121 Z2525 121),(R Z6376 u108 108),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3320,(R Z7084 u71 71),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),Z3729,Z7290,(R u35 (R u1 Z101 1) 35)⟩,⟨Z1018,(R (R Z4896 u8 8) u72 72),Z1018,Z1018⟩,⟨Z1627,Z5716,Z1627,Z1627⟩,⟨(R Z2831 u39 39),(R Z6746 u71 71),(R Z2831 u39 39),(R Z2831 u39 39)⟩⟩,⟨⟨Z504,Z4102,Z7443,Z504⟩,⟨Z1137,Z5066,Z1137,Z1137⟩,⟨(R u121 Z2100 121),Z5872,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2982 121),Z6877,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z685,Z4546,Z7679,Z685⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5294,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u110 (R Z2377 u102 102) 110),(R (R Z6144 u71 71) u108 108),(R u110 (R Z2377 u102 102) 110),(R u110 (R Z2377 u102 102) 110)⟩,⟨Z3264,Z6981,Z3264,Z3264⟩⟩,⟨⟨Z819,(R (R Z4792 u8 8) u72 72),Z819,Z819⟩,⟨Z1498,Z5450,Z1498,Z1498⟩,⟨(R (R Z2641 u99 99) u116 116),(R Z6466 u108 108),(R (R Z2641 u99 99) u116 116),(R (R Z2641 u99 99) u116 116)⟩,⟨Z3376,(R Z7115 u71 71),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3823,Z7317,(R Z188 u72 72)⟩,⟨(R (R Z1065 u5 5) u53 53),Z4923,(R (R Z1065 u5 5) u53 53),(R (R Z1065 u5 5) u53 53)⟩,⟨Z1654,Z5763,Z1654,Z1654⟩,⟨Z2863,Z6767,Z2863,Z2863⟩⟩,⟨⟨(R u91 Z557 91),Z4178,Z7499,(R u91 Z557 91)⟩,⟨Z1164,Z5095,Z1164,Z1164⟩,⟨Z2170,Z6017,Z2170,Z2170⟩,⟨(R u57 Z3106 57),Z6901,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u110 Z712 110),Z4722,(R Z7824 u108 108),(R u110 Z712 110)⟩,⟨Z1358,Z5337,Z1358,Z1358⟩,⟨Z2415,Z6234,Z2415,Z2415⟩,⟨Z3280,(R Z7037 u71 71),Z3280,Z3280⟩⟩,⟨⟨Z878,(R (R Z4815 u8 8) u72 72),Z878,Z878⟩,⟨Z1518,Z5490,Z1518,Z1518⟩,⟨(R u52 Z2660 52),Z6526,(R u52 Z2660 52),(R u52 Z2660 52)⟩,⟨Z3445,(R Z7171 u71 71),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3547,(R Z7208 u108 108),(R u65 Z25 65)⟩,⟨Z925,(R (R Z4855 u8 8) u72 72),Z925,Z925⟩,⟨Z1546,Z5546,Z1546,Z1546⟩,⟨(R u101 Z2746 101),Z6688,(R u101 Z2746 101),(R u101 Z2746 101)⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),(R (R Z3974 u8 8) u72 72),Z7390,(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨Z1103,Z4964,Z1103,Z1103⟩,⟨(R u52 (R u35 Z1826 35) 52),Z5808,(R u52 (R u35 Z1826 35) 52),(R u52 (R u35 Z1826 35) 52)⟩,⟨(R u57 Z2929 57),Z6801,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z617 u108 108),Z4302,Z7567,(R Z617 u108 108)⟩,⟨Z1216,Z5160,Z1216,Z1216⟩,⟨Z2239,Z6056,Z2239,Z2239⟩,⟨Z3193,Z6932,Z3193,Z3193⟩⟩,⟨⟨(R Z771 u71 71),(R (R Z4752 u8 8) u72 72),(R Z771 u71 71),(R Z771 u71 71)⟩,⟨(R u27 Z1402 27),Z5394,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u110 Z2464 110),Z6332,(R u110 Z2464 110),(R u110 Z2464 110)⟩,⟨Z3307,(R Z7067 u71 71),Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3619,(R Z7241 u108 108),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u91 Z971 91),(R (R Z4882 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u91 Z1586 91),Z5636,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2802 u102 102),Z6729,(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨Z482,(R (R Z4038 u8 8) u72 72),Z7421,Z482⟩,⟨Z1125,Z5026,Z1125,Z1125⟩,⟨(R u104 Z2042 104),Z5852,(R u104 Z2042 104),(R u104 Z2042 104)⟩,⟨(R u57 Z2949 57),Z6828,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z668,Z4406,Z7626,Z668⟩,⟨Z1242,Z5192,Z1242,Z1242⟩,⟨(R u101 Z2320 101),(R Z6106 u71 71),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3234,Z6959,Z3234,Z3234⟩⟩,⟨⟨(R Z799 u8 8),(R (R Z4776 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1457,Z5427,Z1457,Z1457⟩,⟨Z2541,Z6398,Z2541,Z2541⟩,⟨Z3326,(R Z7093 u71 71),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z141,Z3756,Z7294,Z141⟩,⟨Z1029,(R (R Z4900 u8 8) u72 72),Z1029,Z1029⟩,⟨Z1631,Z5734,Z1631,Z1631⟩,⟨Z2837,Z6750,Z2837,Z2837⟩⟩,⟨⟨Z509,Z4122,(R Z7473 u108 108),Z509⟩,⟨Z1141,Z5074,Z1141,Z1141⟩,⟨(R Z2112 u97 97),(R Z5960 u71 71),(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z6884 u71 71),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z700,Z4594,Z7686,Z700⟩,⟨Z1330,Z5320,Z1330,Z1330⟩,⟨Z2382,(R Z6160 u71 71),Z2382,Z2382⟩,⟨Z3268,Z6990,Z3268,Z3268⟩⟩,⟨⟨(R Z827 u72 72),(R (R Z4796 u8 8) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1502,Z5460,Z1502,Z1502⟩,⟨(R u52 Z2648 52),Z6482,(R u52 Z2648 52),(R u52 Z2648 52)⟩,⟨Z3385,(R Z7123 u71 71),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3835,Z7332,(R Z192 u72 72)⟩,⟨Z1073,Z4928,Z1073,Z1073⟩,⟨Z1658,Z5770,Z1658,Z1658⟩,⟨(R u52 Z2870 52),Z6776,(R u52 Z2870 52),(R u52 Z2870 52)⟩⟩,⟨⟨Z578,Z4198,Z7509,Z578⟩,⟨Z1178,Z5117,Z1178,Z1178⟩,⟨(R (R Z2217 u99 99) u108 108),Z6022,(R (R Z2217 u99 99) u108 108),(R (R Z2217 u99 99) u108 108)⟩,⟨(R u121 Z3136 121),Z6905,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u110 Z716 110),(R (R Z4734 u8 8) u72 72),(R Z7832 u108 108),(R u110 Z716 110)⟩,⟨(R u91 Z1380 91),Z5342,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2427,Z6246,Z2427,Z2427⟩,⟨Z3284,(R Z7041 u71 71),Z3284,Z3284⟩⟩,⟨⟨Z904,(R (R Z4821 u8 8) u72 72),Z904,Z904⟩,⟨Z1529,Z5500,Z1529,Z1529⟩,⟨(R u52 Z2664 52),(R Z6634 u108 108),(R u52 Z2664 52),(R u52 Z2664 52)⟩,⟨Z3469,Z7177,Z3469,Z3469⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3491,Z7188,(R u1 Z5 1)⟩,⟨Z910,(R (R Z4827 u8 8) u72 72),Z910,Z910⟩,⟨Z1535,Z5510,Z1535,Z1535⟩,⟨(R u52 Z2670 52),(R Z6644 u108 108),(R u52 Z2670 52),(R u52 Z2670 52)⟩⟩,⟨⟨Z247,Z3866,Z7342,Z247⟩,⟨Z1092,Z4941,Z1092,Z1092⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),Z5775,(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,⟨Z2887,Z6781,Z2887,Z2887⟩⟩,⟨⟨Z593,Z4222,Z7519,Z593⟩,⟨(R Z1195 u71 71),Z5125,(R Z1195 u71 71),(R Z1195 u71 71)⟩,⟨Z2226,(R Z6032 u71 71),Z2226,Z2226⟩,⟨(R u121 Z3144 121),Z6915,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z728,(R (R Z4740 u8 8) u72 72),Z728,Z728⟩,⟨(R u91 Z1385 91),Z5374,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2433,(R Z6268 u108 108),Z2433,Z2433⟩,⟨Z3293,(R Z7051 u71 71),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3574,Z7215,(R (R u65 Z34 65) u97 97)⟩,⟨Z931,(R (R Z4861 u8 8) u72 72),Z931,Z931⟩,⟨Z1551,Z5578,Z1551,Z1551⟩,⟨Z2780,(R Z6713 u71 71),Z2780,Z2780⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z3994 u8 8) u72 72),Z7400,(R u65 Z434 65)⟩,⟨Z1108,Z4986,Z1108,Z1108⟩,⟨(R u101 Z1895 101),Z5828,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u121 Z2935 121),Z6807,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z639 u5 5),Z4334,(R Z7581 u108 108),(R Z639 u5 5)⟩,⟨(R Z1225 u8 8),Z5175,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2244,(R Z6075 u108 108),Z2244,Z2244⟩,⟨Z3199,Z6943,Z3199,Z3199⟩⟩,⟨⟨Z777,(R (R Z4761 u8 8) u72 72),Z777,Z777⟩,⟨(R u91 Z1423 91),Z5405,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u110 (R u104 Z2475 104) 110),Z6348,(R u110 (R u104 Z2475 104) 110),(R u110 (R u104 Z2475 104) 110)⟩,⟨Z3313,(R (R Z7075 u71 71) u108 108),Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3647,(R Z7273 u108 108),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u91 Z982 91),(R (R Z4887 u8 8) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u91 Z1597 91),Z5661,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2811,(R Z6734 u71 71),Z2811,Z2811⟩⟩,⟨⟨Z489,Z4062,Z7431,Z489⟩,⟨Z1130,Z5038,Z1130,Z1130⟩,⟨(R u104 (R (R Z2059 u72 72) u102 102) 104),Z5863,(R u104 (R (R Z2059 u72 72) u102 102) 104),(R u104 (R (R Z2059 u72 72) u102 102) 104)⟩,⟨(R u121 Z2975 121),Z6838,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z673,Z4498,Z7640,Z673⟩,⟨(R Z1251 u72 72),Z5251,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u110 Z2361 110),(R Z6118 u71 71),(R u110 Z2361 110),(R u110 Z2361 110)⟩,⟨Z3251,Z6969,Z3251,Z3251⟩⟩,⟨⟨Z806,(R (R Z4783 u8 8) u72 72),Z806,Z806⟩,⟨Z1481,Z5432,Z1481,Z1481⟩,⟨(R u98 Z2584 98),(R Z6423 u108 108),(R u98 Z2584 98),(R u98 Z2584 98)⟩,⟨Z3353,(R Z7102 u71 71),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z165,Z3793,Z7304,Z165⟩,⟨(R Z1039 u116 116),Z4905,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1643,Z5747,Z1643,Z1643⟩,⟨Z2854,Z6759,Z2854,Z2854⟩⟩,⟨⟨(R u91 Z541 91),Z4146,Z7487,(R u91 Z541 91)⟩,⟨Z1146,Z5081,Z1146,Z1146⟩,⟨(R u110 (R u98 Z2148 98) 110),Z5974,(R u110 (R u98 Z2148 98) 110),(R u110 (R u98 Z2148 98) 110)⟩,⟨(R u52 Z3069 52),(R Z6889 u71 71),(R u52 Z3069 52),(R u52 Z3069 52)⟩⟩,⟨⟨Z705,Z4658,(R Z7717 u108 108),Z705⟩,⟨Z1351,Z5326,Z1351,Z1351⟩,⟨(R (R Z2403 u39 39) u45 45),Z6182,(R (R Z2403 u39 39) u45 45),(R (R Z2403 u39 39) u45 45)⟩,⟨Z3273,(R Z7021 u108 108),Z3273,Z3273⟩⟩,⟨⟨(R u1 Z836 1),(R (R Z4805 u8 8) u72 72),(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1508,Z5469,Z1508,Z1508⟩,⟨(R u52 Z2653 52),Z6491,(R u52 Z2653 52),(R u52 Z2653 52)⟩,⟨Z3413,(R (R Z7155 u71 71) u108 108),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3519,Z7197,(R u1 Z15 1)⟩,⟨Z916,(R (R Z4842 u8 8) u72 72),Z916,Z916⟩,⟨Z1539,Z5537,Z1539,Z1539⟩,⟨(R u101 Z2732 101),(R Z6649 u108 108),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3879,Z7351,(R (R Z295 u72 72) u102 102)⟩,⟨Z1096,Z4954,Z1096,Z1096⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),Z5783,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨Z2894,Z6790,Z2894,Z2894⟩⟩,⟨⟨Z605,Z4238,(R Z7549 u108 108),Z605⟩,⟨(R Z1199 u71 71),Z5135,(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨Z2230,Z6040,Z2230,Z2230⟩,⟨Z3158,Z6919,Z3158,Z3158⟩⟩,⟨⟨Z738,(R (R Z4744 u8 8) u72 72),Z738,Z738⟩,⟨(R u91 Z1390 91),Z5378,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2442,Z6298,Z2442,Z2442⟩,⟨Z3298,(R Z7055 u71 71),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3591,Z7226,(R u1 Z38 1)⟩,⟨Z935,(R (R Z4866 u8 8) u72 72),Z935,Z935⟩,⟨(R u27 Z1558 27),Z5594,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2786,Z6717,Z2786,Z2786⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4010 u8 8) u72 72),Z7409,(R u65 Z447 65)⟩,⟨Z1112,Z5010,Z1112,Z1112⟩,⟨(R u101 Z1902 101),Z5843,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u121 Z2940 121),Z6816,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R Z644 u5 5) u45 45),Z4362,Z7587,(R (R Z644 u5 5) u45 45)⟩,⟨Z1229,Z5183,Z1229,Z1229⟩,⟨(R u110 (R u101 Z2304 101) 110),Z6090,(R u110 (R u101 Z2304 101) 110),(R u110 (R u101 Z2304 101) 110)⟩,⟨(R u110 Z3203 110),Z6947,(R u110 Z3203 110),(R u110 Z3203 110)⟩⟩,⟨⟨Z783,(R (R Z4768 u8 8) u72 72),Z783,Z783⟩,⟨(R u91 Z1427 91),Z5414,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u121 Z2516 121),(R Z6373 u108 108),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3317,(R Z7081 u71 71),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),Z3718,Z7284,(R u35 (R u1 Z92 1) 35)⟩,⟨(R u52 Z1005 52),(R (R Z4893 u8 8) u72 72),(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨Z1621,Z5709,Z1621,Z1621⟩,⟨(R (R Z2827 u39 39) u53 53),(R (R Z6741 u71 71) u108 108),(R (R Z2827 u39 39) u53 53),(R (R Z2827 u39 39) u53 53)⟩⟩,⟨⟨Z498,Z4086,Z7439,Z498⟩,⟨Z1134,Z5061,Z1134,Z1134⟩,⟨(R u57 Z2067 57),Z5869,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2979 121),(R Z6868 u108 108),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z679,Z4526,(R Z7670 u108 108),Z679⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5287,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u110 Z2371 110),(R (R Z6141 u71 71) u108 108),(R u110 Z2371 110),(R u110 Z2371 110)⟩,⟨Z3260,Z6977,Z3260,Z3260⟩⟩,⟨⟨Z813,(R (R Z4787 u8 8) u72 72),Z813,Z813⟩,⟨Z1494,Z5441,Z1494,Z1494⟩,⟨(R Z2589 u116 116),Z6446,(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3372,(R Z7107 u71 71),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z176,Z3817,Z7309,Z176⟩,⟨Z1043,Z4914,Z1043,Z1043⟩,⟨Z1649,Z5751,Z1649,Z1649⟩,⟨Z2858,Z6764,Z2858,Z2858⟩⟩,⟨⟨(R u91 Z550 91),Z4162,(R Z7494 u108 108),(R u91 Z550 91)⟩,⟨Z1152,Z5086,Z1152,Z1152⟩,⟨(R u110 (R u98 Z2161 98) 110),Z5986,(R u110 (R u98 Z2161 98) 110),(R u110 (R u98 Z2161 98) 110)⟩,⟨(R Z3101 u108 108),(R Z6898 u71 71),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z709,Z4710,Z7730,Z709⟩,⟨Z1355,Z5334,Z1355,Z1355⟩,⟨Z2411,Z6222,Z2411,Z2411⟩,⟨Z3277,Z7034,Z3277,Z3277⟩⟩,⟨⟨(R u65 Z866 65),(R (R Z4811 u8 8) u72 72),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1513,Z5481,Z1513,Z1513⟩,⟨(R u52 Z2657 52),Z6516,(R u52 Z2657 52),(R u52 Z2657 52)⟩,⟨Z3432,(R Z7165 u71 71),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3539,Z7202,(R u65 Z21 65)⟩,⟨Z922,(R (R Z4851 u8 8) u72 72),Z922,Z922⟩,⟨Z1543,Z5543,Z1543,Z1543⟩,⟨(R u101 Z2740 101),Z6680,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3886,(R Z7381 u108 108),(R (R Z321 u5 5) u8 8)⟩,⟨Z1100,Z4961,Z1100,Z1100⟩,⟨(R (R u35 (R Z1788 u33 33) 35) u39 39),Z5793,(R (R u35 (R Z1788 u33 33) 35) u39 39),(R (R u35 (R Z1788 u33 33) 35) u39 39)⟩,⟨(R u104 Z2901 104),Z6794,(R u104 Z2901 104),(R u104 Z2901 104)⟩⟩,⟨⟨(R Z614 u108 108),Z4254,Z7559,(R Z614 u108 108)⟩,⟨Z1206,Z5149,Z1206,Z1206⟩,⟨Z2235,Z6050,Z2235,Z2235⟩,⟨(R Z3184 u46 46),Z6929,(R Z3184 u46 46),(R Z3184 u46 46)⟩⟩,⟨⟨Z754,(R (R Z4748 u8 8) u72 72),Z754,Z754⟩,⟨(R u27 Z1395 27),Z5383,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2460 u40 40),(R Z6321 u108 108),(R Z2460 u40 40),(R Z2460 u40 40)⟩,⟨Z3304,(R Z7063 u71 71),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3614,Z7235,(R u65 Z62 65)⟩,⟨(R u91 Z964 91),(R (R Z4879 u8 8) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u91 Z1580 91),Z5604,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2794,(R Z6724 u108 108),Z2794,Z2794⟩⟩,⟨⟨Z471,(R (R Z4026 u8 8) u72 72),(R Z7416 u108 108),Z471⟩,⟨Z1122,Z5018,Z1122,Z1122⟩,⟨(R u104 (R u101 Z1986 101) 104),Z5849,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨(R u121 Z2944 121),Z6824,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z660,Z4378,(R Z7617 u108 108),Z660⟩,⟨Z1236,Z5189,Z1236,Z1236⟩,⟨(R u101 Z2313 101),Z6098,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3219,Z6956,Z3219,Z3219⟩⟩,⟨⟨Z793,(R (R Z4772 u8 8) u72 72),Z793,Z793⟩,⟨Z1447,Z5421,Z1447,Z1447⟩,⟨(R u121 Z2529 121),Z6382,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3321,(R (R Z7088 u71 71) u108 108),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3752,Z7291,(R u65 Z116 65)⟩,⟨Z1021,(R (R Z4897 u8 8) u72 72),Z1021,Z1021⟩,⟨Z1628,Z5725,Z1628,Z1628⟩,⟨(R (R Z2832 u39 39) u53 53),(R Z6747 u71 71),(R (R Z2832 u39 39) u53 53),(R (R Z2832 u39 39) u53 53)⟩⟩,⟨⟨Z506,Z4106,(R Z7469 u108 108),Z506⟩,⟨Z1138,Z5068,Z1138,Z1138⟩,⟨(R u121 Z2102 121),Z5954,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6881,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z688,Z4550,Z7680,Z688⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5295,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u110 (R Z2379 u102 102) 110),(R Z6150 u71 71),(R u110 (R Z2379 u102 102) 110),(R u110 (R Z2379 u102 102) 110)⟩,⟨Z3265,(R Z6985 u108 108),Z3265,Z3265⟩⟩,⟨⟨Z822,(R (R Z4793 u8 8) u72 72),Z822,Z822⟩,⟨Z1499,Z5452,Z1499,Z1499⟩,⟨(R Z2642 u116 116),(R Z6468 u108 108),(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3378,(R Z7116 u71 71),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3824,Z7321,(R Z189 u72 72)⟩,⟨(R (R Z1066 u5 5) u53 53),Z4924,(R (R Z1066 u5 5) u53 53),(R (R Z1066 u5 5) u53 53)⟩,⟨Z1655,Z5764,Z1655,Z1655⟩,⟨(R u52 Z2864 52),Z6768,(R u52 Z2864 52),(R u52 Z2864 52)⟩⟩,⟨⟨(R u91 Z558 91),Z4182,Z7501,(R u91 Z558 91)⟩,⟨Z1170,Z5099,Z1170,Z1170⟩,⟨(R u35 Z2175 35),Z6018,(R u35 Z2175 35),(R u35 Z2175 35)⟩,⟨(R u57 Z3112 57),Z6902,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u110 Z713 110),Z4726,(R Z7825 u108 108),(R u110 Z713 110)⟩,⟨(R u27 Z1377 27),Z5338,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2416,Z6236,Z2416,Z2416⟩,⟨Z3281,(R Z7038 u71 71),Z3281,Z3281⟩⟩,⟨⟨Z883,(R (R Z4816 u8 8) u72 72),Z883,Z883⟩,⟨Z1526,Z5491,Z1526,Z1526⟩,⟨(R u52 Z2661 52),Z6530,(R u52 Z2661 52),(R u52 Z2661 52)⟩,⟨Z3446,(R Z7172 u71 71),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3550,Z7210,(R u65 Z26 65)⟩,⟨Z926,(R (R Z4856 u8 8) u72 72),Z926,Z926⟩,⟨Z1547,Z5548,Z1547,Z1547⟩,⟨Z2748,Z6702,Z2748,Z2748⟩⟩,⟨⟨(R (R Z326 u5 5) u39 39),(R (R Z3978 u8 8) u72 72),Z7395,(R (R Z326 u5 5) u39 39)⟩,⟨Z1104,Z4965,Z1104,Z1104⟩,⟨(R u35 Z1827 35),Z5819,(R u35 Z1827 35),(R u35 Z1827 35)⟩,⟨(R u121 Z2930 121),Z6803,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z618,Z4314,(R Z7571 u108 108),Z618⟩,⟨Z1219,Z5162,Z1219,Z1219⟩,⟨Z2240,Z6058,Z2240,Z2240⟩,⟨(R u110 Z3194 110),Z6933,(R u110 Z3194 110),(R u110 Z3194 110)⟩⟩,⟨⟨(R Z772 u71 71),(R (R Z4753 u8 8) u72 72),(R Z772 u71 71),(R Z772 u71 71)⟩,⟨(R u27 Z1403 27),Z5400,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u110 Z2465 110),Z6338,(R u110 Z2465 110),(R u110 Z2465 110)⟩,⟨Z3308,(R Z7068 u71 71),Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3620,Z7243,(R u65 Z66 65)⟩,⟨(R u91 Z973 91),(R (R Z4883 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u91 Z1590 91),Z5637,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2803 u102 102),Z6730,(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨Z483,(R (R Z4042 u8 8) u72 72),Z7422,Z483⟩,⟨Z1126,Z5029,Z1126,Z1126⟩,⟨(R u104 Z2043 104),Z5853,(R u104 Z2043 104),(R u104 Z2043 104)⟩,⟨(R u57 Z2952 57),(R Z6832 u108 108),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z669,Z4410,Z7631,Z669⟩,⟨Z1245,Z5214,Z1245,Z1245⟩,⟨(R u101 Z2322 101),(R Z6108 u71 71),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3240,Z6960,Z3240,Z3240⟩⟩,⟨⟨(R Z801 u8 8),(R (R Z4777 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1467,Z5428,Z1467,Z1467⟩,⟨(R u52 Z2554 52),Z6402,(R u52 Z2554 52),(R u52 Z2554 52)⟩,⟨Z3327,(R Z7094 u71 71),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z161,Z3757,Z7295,Z161⟩,⟨Z1032,(R (R Z4901 u8 8) u72 72),Z1032,Z1032⟩,⟨Z1632,Z5735,Z1632,Z1632⟩,⟨Z2839,Z6751,Z2839,Z2839⟩⟩,⟨⟨Z510,Z4126,Z7480,Z510⟩,⟨Z1142,Z5076,Z1142,Z1142⟩,⟨Z2117,Z5964,Z2117,Z2117⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z6885 u71 71),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u110 Z701 110),Z4622,Z7687,(R u110 Z701 110)⟩,⟨Z1344,Z5321,Z1344,Z1344⟩,⟨Z2388,(R Z6162 u71 71),Z2388,Z2388⟩,⟨Z3269,Z6991,Z3269,Z3269⟩⟩,⟨⟨(R Z828 u72 72),(R (R Z4797 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1504,Z5461,Z1504,Z1504⟩,⟨(R u52 Z2649 52),Z6484,(R u52 Z2649 52),(R u52 Z2649 52)⟩,⟨Z3386,(R Z7125 u71 71),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R Z193 u72 72),Z3854,(R Z7336 u108 108),(R Z193 u72 72)⟩,⟨Z1083,Z4929,Z1083,Z1083⟩,⟨(R u98 Z1752 98),Z5771,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u52 Z2872 52),Z6777,(R u52 Z2872 52),(R u52 Z2872 52)⟩⟩,⟨⟨Z580,Z4202,Z7510,Z580⟩,⟨Z1181,Z5119,Z1181,Z1181⟩,⟨(R Z2219 u108 108),Z6024,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z3137 121),Z6906,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u110 Z717 110),(R (R Z4735 u8 8) u72 72),Z7846,(R u110 Z717 110)⟩,⟨(R u91 Z1381 91),Z5353,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2429,Z6248,Z2429,Z2429⟩,⟨Z3289,(R Z7042 u71 71),Z3289,Z3289⟩⟩,⟨⟨Z905,(R (R Z4822 u8 8) u72 72),Z905,Z905⟩,⟨Z1530,Z5501,Z1530,Z1530⟩,⟨(R u52 Z2665 52),(R Z6636 u108 108),(R u52 Z2665 52),(R u52 Z2665 52)⟩,⟨Z3470,(R Z7181 u108 108),Z3470,Z3470⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3493,Z7189,(R u1 Z6 1)⟩,⟨Z911,(R (R Z4833 u8 8) u72 72),Z911,Z911⟩,⟨Z1536,Z5516,Z1536,Z1536⟩,⟨(R u52 Z2672 52),(R Z6645 u108 108),(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨(R u38 Z267 38),Z3868,(R Z7346 u108 108),(R u38 Z267 38)⟩,⟨Z1093,Z4944,Z1093,Z1093⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),Z5776,(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,⟨(R u104 Z2888 104),Z6782,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨Z596,Z4226,Z7520,Z596⟩,⟨Z1196,Z5129,Z1196,Z1196⟩,⟨Z2227,Z6034,Z2227,Z2227⟩,⟨(R u121 Z3149 121),Z6916,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z732,(R (R Z4741 u8 8) u72 72),Z732,Z732⟩,⟨(R u91 Z1387 91),Z5375,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2434,Z6276,Z2434,Z2434⟩,⟨Z3294,(R Z7052 u71 71),Z3294,Z3294⟩⟩⟩,⟨⟨⟨Z35,Z3575,(R Z7220 u108 108),Z35⟩,⟨Z932,(R (R Z4863 u8 8) u72 72),Z932,Z932⟩,⟨Z1552,Z5580,Z1552,Z1552⟩,⟨Z2781,Z6714,Z2781,Z2781⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z3998 u8 8) u72 72),(R Z7404 u108 108),(R u65 Z437 65)⟩,⟨Z1109,Z4991,Z1109,Z1109⟩,⟨(R u101 Z1896 101),Z5829,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u121 Z2936 121),(R Z6811 u108 108),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R Z640 u5 5) u45 45),Z4342,Z7583,(R (R Z640 u5 5) u45 45)⟩,⟨(R Z1226 u8 8),Z5176,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2247,(R Z6076 u108 108),Z2247,Z2247⟩,⟨(R u110 Z3200 110),Z6944,(R u110 Z3200 110),(R u110 Z3200 110)⟩⟩,⟨⟨Z778,(R (R Z4762 u8 8) u72 72),Z778,Z778⟩,⟨(R u91 Z1424 91),Z5408,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u110 (R u104 Z2476 104) 110),Z6350,(R u110 (R u104 Z2476 104) 110),(R u110 (R u104 Z2476 104) 110)⟩,⟨Z3314,(R Z7077 u71 71),Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3649,(R Z7275 u108 108),(R u98 (R u65 Z71 65) 98)⟩,⟨Z989,(R (R Z4888 u8 8) u72 72),Z989,Z989⟩,⟨(R u91 Z1598 91),Z5695,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2813,(R Z6735 u71 71),Z2813,Z2813⟩⟩,⟨⟨Z492,Z4066,Z7432,Z492⟩,⟨Z1131,Z5039,Z1131,Z1131⟩,⟨(R u104 (R (R Z2060 u72 72) u102 102) 104),Z5865,(R u104 (R (R Z2060 u72 72) u102 102) 104),(R u104 (R (R Z2060 u72 72) u102 102) 104)⟩,⟨(R u121 Z2976 121),(R Z6864 u108 108),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z674,Z4502,Z7641,Z674⟩,⟨(R Z1252 u72 72),Z5269,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u110 Z2362 110),(R Z6122 u71 71),(R u110 Z2362 110),(R u110 Z2362 110)⟩,⟨Z3257,Z6970,Z3257,Z3257⟩⟩,⟨⟨Z807,(R (R Z4784 u8 8) u72 72),Z807,Z807⟩,⟨Z1482,Z5435,Z1482,Z1482⟩,⟨Z2585,Z6432,Z2585,Z2585⟩,⟨Z3355,(R Z7104 u71 71),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3795,Z7305,(R Z166 u8 8)⟩,⟨(R Z1040 u116 116),Z4908,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1646,Z5748,Z1646,Z1646⟩,⟨Z2855,Z6761,Z2855,Z2855⟩⟩,⟨⟨(R u91 Z544 91),Z4150,Z7488,(R u91 Z544 91)⟩,⟨Z1147,Z5083,Z1147,Z1147⟩,⟨(R u110 Z2150 110),Z5978,(R u110 Z2150 110),(R u110 Z2150 110)⟩,⟨Z3075,(R Z6890 u71 71),Z3075,Z3075⟩⟩,⟨⟨(R u110 Z706 110),Z4662,Z7724,(R u110 Z706 110)⟩,⟨Z1352,Z5327,Z1352,Z1352⟩,⟨(R (R Z2404 u39 39) u45 45),Z6188,(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩,⟨Z3274,Z7028,Z3274,Z3274⟩⟩,⟨⟨(R u1 Z840 1),(R (R Z4806 u8 8) u72 72),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1509,Z5470,Z1509,Z1509⟩,⟨(R u52 Z2654 52),Z6492,(R u52 Z2654 52),(R u52 Z2654 52)⟩,⟨Z3415,(R (R Z7156 u71 71) u108 108),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3521,Z7199,(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z918,(R (R Z4845 u8 8) u72 72),Z918,Z918⟩,⟨Z1540,Z5538,Z1540,Z1540⟩,⟨(R u101 Z2734 101),(R Z6650 u108 108),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3880,Z7352,(R (R Z296 u72 72) u102 102)⟩,⟨Z1097,Z4955,Z1097,Z1097⟩,⟨(R u35 Z1773 35),Z5785,(R u35 Z1773 35),(R u35 Z1773 35)⟩,⟨(R u104 Z2895 104),Z6791,(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨Z608,Z4242,(R Z7550 u108 108),Z608⟩,⟨(R Z1200 u71 71),Z5137,(R Z1200 u71 71),(R Z1200 u71 71)⟩,⟨Z2231,Z6042,Z2231,Z2231⟩,⟨Z3173,Z6920,Z3173,Z3173⟩⟩,⟨⟨Z739,(R (R Z4745 u8 8) u72 72),Z739,Z739⟩,⟨(R u91 Z1391 91),Z5379,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2445,Z6300,Z2445,Z2445⟩,⟨Z3299,(R Z7056 u71 71),Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3603,Z7227,(R u1 Z40 1)⟩,⟨Z936,(R (R Z4867 u8 8) u72 72),Z936,Z936⟩,⟨(R u27 Z1560 27),Z5596,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2788,Z6718,Z2788,Z2788⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4014 u8 8) u72 72),Z7410,(R u65 Z450 65)⟩,⟨Z1113,Z5013,Z1113,Z1113⟩,⟨(R u101 Z1903 101),Z5844,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u121 Z2941 121),Z6817,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z645,Z4366,(R Z7613 u108 108),Z645⟩,⟨Z1231,Z5184,Z1231,Z1231⟩,⟨(R u110 (R u101 Z2307 101) 110),Z6092,(R u110 (R u101 Z2307 101) 110),(R u110 (R u101 Z2307 101) 110)⟩,⟨(R u110 Z3204 110),Z6948,(R u110 Z3204 110),(R u110 Z3204 110)⟩⟩,⟨⟨Z784,(R (R Z4769 u8 8) u72 72),Z784,Z784⟩,⟨(R u91 Z1428 91),Z5415,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u121 Z2519 121),(R Z6374 u108 108),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3318,(R Z7082 u71 71),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3724,Z7285,(R u1 Z99 1)⟩,⟨(R u52 Z1008 52),(R (R Z4894 u8 8) u72 72),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨Z1622,Z5710,Z1622,Z1622⟩,⟨(R (R Z2829 u39 39) u53 53),(R Z6743 u71 71),(R (R Z2829 u39 39) u53 53),(R (R Z2829 u39 39) u53 53)⟩⟩,⟨⟨Z499,Z4090,Z7441,Z499⟩,⟨Z1135,Z5063,Z1135,Z1135⟩,⟨(R u121 Z2093 121),Z5870,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2980 121),Z6875,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z682,Z4538,(R Z7671 u108 108),Z682⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5288,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u110 Z2374 110),(R (R Z6142 u71 71) u108 108),(R u110 Z2374 110),(R u110 Z2374 110)⟩,⟨Z3262,Z6979,Z3262,Z3262⟩⟩,⟨⟨Z815,(R (R Z4788 u8 8) u72 72),Z815,Z815⟩,⟨Z1495,Z5443,Z1495,Z1495⟩,⟨Z2594,Z6450,Z2594,Z2594⟩,⟨Z3373,(R (R Z7111 u71 71) u108 108),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z181,Z3820,(R Z7313 u108 108),Z181⟩,⟨Z1044,Z4918,Z1044,Z1044⟩,⟨Z1652,Z5752,Z1652,Z1652⟩,⟨Z2859,Z6765,Z2859,Z2859⟩⟩,⟨⟨(R u91 Z554 91),Z4170,Z7496,(R u91 Z554 91)⟩,⟨Z1158,Z5088,Z1158,Z1158⟩,⟨(R u110 Z2162 110),(R Z6002 u108 108),(R u110 Z2162 110),(R u110 Z2162 110)⟩,⟨(R (R Z3102 u108 108) u116 116),(R Z6899 u71 71),(R (R Z3102 u108 108) u116 116),(R (R Z3102 u108 108) u116 116)⟩⟩,⟨⟨(R u110 Z710 110),Z4714,Z7731,(R u110 Z710 110)⟩,⟨Z1356,Z5335,Z1356,Z1356⟩,⟨Z2412,Z6224,Z2412,Z2412⟩,⟨Z3278,Z7035,Z3278,Z3278⟩⟩,⟨⟨(R u65 Z868 65),(R (R Z4812 u8 8) u72 72),(R u65 Z868 65),(R u65 Z868 65)⟩,⟨Z1515,Z5487,Z1515,Z1515⟩,⟨(R u52 Z2658 52),Z6522,(R u52 Z2658 52),(R u52 Z2658 52)⟩,⟨Z3441,(R Z7166 u71 71),Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3545,Z7203,(R u65 Z22 65)⟩,⟨Z923,(R (R Z4852 u8 8) u72 72),Z923,Z923⟩,⟨Z1544,Z5544,Z1544,Z1544⟩,⟨(R u101 Z2742 101),Z6684,(R u101 Z2742 101),(R u101 Z2742 101)⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z3887,(R Z7382 u108 108),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨Z1101,Z4962,Z1101,Z1101⟩,⟨(R u35 (R Z1789 u33 33) 35),Z5799,(R u35 (R Z1789 u33 33) 35),(R u35 (R Z1789 u33 33) 35)⟩,⟨(R u104 Z2905 104),Z6795,(R u104 Z2905 104),(R u104 Z2905 104)⟩⟩,⟨⟨(R Z615 u108 108),Z4266,Z7560,(R Z615 u108 108)⟩,⟨Z1208,Z5152,Z1208,Z1208⟩,⟨Z2236,Z6052,Z2236,Z2236⟩,⟨(R u110 Z3187 110),Z6930,(R u110 Z3187 110),(R u110 Z3187 110)⟩⟩,⟨⟨Z757,(R (R Z4750 u8 8) u72 72),Z757,Z757⟩,⟨(R u27 Z1400 27),Z5387,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R (R Z2461 u40 40) u46 46),(R Z6324 u108 108),(R (R Z2461 u40 40) u46 46),(R (R Z2461 u40 40) u46 46)⟩,⟨Z3305,(R Z7065 u71 71),Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3615,Z7236,(R u65 Z63 65)⟩,⟨(R u91 Z967 91),(R (R Z4880 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u91 Z1584 91),Z5606,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2797,Z6726,Z2797,Z2797⟩⟩,⟨⟨Z480,(R (R Z4030 u8 8) u72 72),Z7418,Z480⟩,⟨Z1123,Z5021,Z1123,Z1123⟩,⟨(R u104 (R u101 Z1987 101) 104),Z5850,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨(R u121 Z2945 121),Z6826,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z665,Z4390,Z7624,Z665⟩,⟨Z1238,Z5190,Z1238,Z1238⟩,⟨(R u101 Z2316 101),Z6100,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3232,Z6957,Z3232,Z3232⟩⟩,⟨⟨Z796,(R (R Z4773 u8 8) u72 72),Z796,Z796⟩,⟨Z1450,Z5424,Z1450,Z1450⟩,⟨(R u121 Z2532 121),Z6390,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3322,(R Z7090 u71 71),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3753,Z7292,(R u65 Z117 65)⟩,⟨Z1026,(R (R Z4898 u8 8) u72 72),Z1026,Z1026⟩,⟨Z1629,Z5729,Z1629,Z1629⟩,⟨Z2834,Z6748,Z2834,Z2834⟩⟩,⟨⟨Z507,Z4110,(R Z7471 u108 108),Z507⟩,⟨Z1139,Z5072,Z1139,Z1139⟩,⟨(R u121 Z2106 121),Z5956,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6882,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z698,Z4570,Z7681,Z698⟩,⟨Z1307,Z5297,Z1307,Z1307⟩,⟨(R u110 (R Z2380 u102 102) 110),(R Z6152 u71 71),(R u110 (R Z2380 u102 102) 110),(R u110 (R Z2380 u102 102) 110)⟩,⟨Z3266,Z6987,Z3266,Z3266⟩⟩,⟨⟨(R Z824 u72 72),(R (R Z4794 u8 8) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1500,Z5456,Z1500,Z1500⟩,⟨(R (R Z2644 u99 99) u116 116),Z6474,(R (R Z2644 u99 99) u116 116),(R (R Z2644 u99 99) u116 116)⟩,⟨Z3382,(R Z7117 u71 71),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3825,(R Z7325 u108 108),(R Z190 u72 72)⟩,⟨(R (R Z1067 u5 5) u53 53),Z4926,(R (R Z1067 u5 5) u53 53),(R (R Z1067 u5 5) u53 53)⟩,⟨Z1656,Z5765,Z1656,Z1656⟩,⟨(R u52 Z2866 52),(R Z6772 u108 108),(R u52 Z2866 52),(R u52 Z2866 52)⟩⟩,⟨⟨Z565,Z4190,(R Z7505 u108 108),Z565⟩,⟨Z1175,Z5103,Z1175,Z1175⟩,⟨Z2193,Z6019,Z2193,Z2193⟩,⟨(R u57 Z3118 57),Z6903,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z714,Z4730,(R Z7830 u108 108),Z714⟩,⟨(R u91 Z1378 91),Z5339,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2418,Z6238,Z2418,Z2418⟩,⟨Z3282,(R Z7039 u71 71),Z3282,Z3282⟩⟩,⟨⟨Z896,(R (R Z4818 u8 8) u72 72),Z896,Z896⟩,⟨Z1527,Z5492,Z1527,Z1527⟩,⟨(R u52 Z2662 52),Z6532,(R u52 Z2662 52),(R u52 Z2662 52)⟩,⟨Z3447,Z7173,Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3551,Z7212,(R u65 Z28 65)⟩,⟨Z927,(R (R Z4857 u8 8) u72 72),Z927,Z927⟩,⟨Z1548,Z5572,Z1548,Z1548⟩,⟨Z2753,Z6704,Z2753,Z2753⟩⟩,⟨⟨Z406,(R (R Z3982 u8 8) u72 72),Z7396,Z406⟩,⟨Z1105,Z4968,Z1105,Z1105⟩,⟨(R u52 (R u35 Z1828 35) 52),Z5820,(R u52 (R u35 Z1828 35) 52),(R u52 (R u35 Z1828 35) 52)⟩,⟨(R u121 Z2931 121),Z6804,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z619,Z4322,Z7573,Z619⟩,⟨(R Z1222 u8 8),Z5165,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2241,Z6060,Z2241,Z2241⟩,⟨Z3195,Z6934,Z3195,Z3195⟩⟩,⟨⟨(R Z774 u71 71),(R (R Z4757 u8 8) u72 72),(R Z774 u71 71),(R Z774 u71 71)⟩,⟨(R u27 Z1404 27),Z5401,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u104 Z2469 104),Z6340,(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3309,(R Z7069 u71 71),Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3642,Z7245,(R u65 Z67 65)⟩,⟨(R u91 Z977 91),(R (R Z4884 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u91 Z1591 91),Z5648,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2804 u102 102),(R Z6731 u71 71),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z484,(R (R Z4046 u8 8) u72 72),Z7423,Z484⟩,⟨Z1127,Z5031,Z1127,Z1127⟩,⟨(R u104 Z2045 104),Z5854,(R u104 Z2045 104),(R u104 Z2045 104)⟩,⟨(R u57 Z2953 57),Z6834,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z670,Z4414,Z7632,Z670⟩,⟨(R Z1248 u72 72),Z5215,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u110 Z2356 110),(R Z6110 u71 71),(R u110 Z2356 110),(R u110 Z2356 110)⟩,⟨Z3245,(R Z6964 u108 108),Z3245,Z3245⟩⟩,⟨⟨(R Z802 u8 8),(R (R Z4780 u8 8) u72 72),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1469,Z5429,Z1469,Z1469⟩,⟨(R u98 Z2573 98),Z6406,(R u98 Z2573 98),(R u98 Z2573 98)⟩,⟨Z3339,(R Z7095 u71 71),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3758,Z7296,(R Z162 u8 8)⟩,⟨Z1036,(R (R Z4902 u8 8) u72 72),Z1036,Z1036⟩,⟨Z1634,Z5736,Z1634,Z1634⟩,⟨Z2840,Z6752,Z2840,Z2840⟩⟩,⟨⟨Z511,Z4130,Z7481,Z511⟩,⟨Z1143,Z5078,Z1143,Z1143⟩,⟨Z2121,Z5966,Z2121,Z2121⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z6886 u71 71),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z702,Z4638,(R Z7713 u108 108),Z702⟩,⟨Z1345,Z5322,Z1345,Z1345⟩,⟨Z2389,(R Z6164 u71 71),Z2389,Z2389⟩,⟨Z3270,(R Z7017 u108 108),Z3270,Z3270⟩⟩,⟨⟨(R Z829 u72 72),(R (R Z4799 u8 8) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1505,Z5462,Z1505,Z1505⟩,⟨(R u52 Z2650 52),Z6486,(R u52 Z2650 52),(R u52 Z2650 52)⟩,⟨Z3388,(R Z7126 u71 71),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3859,Z7338,(R u101 (R u65 Z227 65) 101)⟩,⟨Z1086,Z4930,Z1086,Z1086⟩,⟨(R u98 Z1753 98),Z5772,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z2874,Z6778,Z2874,Z2874⟩⟩,⟨⟨Z581,Z4206,Z7511,Z581⟩,⟨Z1183,Z5122,Z1183,Z1183⟩,⟨(R (R Z2220 u99 99) u108 108),Z6026,(R (R Z2220 u99 99) u108 108),(R (R Z2220 u99 99) u108 108)⟩,⟨(R u121 Z3138 121),(R Z6910 u108 108),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z718,(R (R Z4736 u8 8) u72 72),Z7847,Z718⟩,⟨(R u91 Z1382 91),Z5366,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2430,(R Z6265 u108 108),Z2430,Z2430⟩,⟨Z3290,(R (R Z7046 u71 71) u108 108),Z3290,Z3290⟩⟩,⟨⟨Z906,(R (R Z4823 u8 8) u72 72),Z906,Z906⟩,⟨Z1531,Z5503,Z1531,Z1531⟩,⟨(R u52 Z2666 52),(R Z6641 u108 108),(R u52 Z2666 52),(R u52 Z2666 52)⟩,⟨Z3472,Z7183,Z3472,Z3472⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3495,Z7190,(R u1 Z9 1)⟩,⟨Z913,(R (R Z4836 u8 8) u72 72),Z913,Z913⟩,⟨Z1537,Z5521,Z1537,Z1537⟩,⟨(R u52 Z2673 52),(R Z6646 u108 108),(R u52 Z2673 52),(R u52 Z2673 52)⟩⟩,⟨⟨(R (R Z268 u5 5) u8 8),Z3874,Z7348,(R (R Z268 u5 5) u8 8)⟩,⟨Z1094,Z4952,Z1094,Z1094⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),Z5779,(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨Z2889,(R Z6786 u108 108),Z2889,Z2889⟩⟩,⟨⟨Z602,Z4230,Z7521,Z602⟩,⟨(R Z1197 u71 71),Z5131,(R Z1197 u71 71),(R Z1197 u71 71)⟩,⟨Z2228,Z6036,Z2228,Z2228⟩,⟨(R u121 Z3150 121),Z6917,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z733,(R (R Z4742 u8 8) u72 72),Z733,Z733⟩,⟨(R u91 Z1388 91),Z5376,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2435,Z6294,Z2435,Z2435⟩,⟨Z3296,(R Z7053 u71 71),Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3579,Z7224,(R u1 Z36 1)⟩,⟨Z933,(R (R Z4864 u8 8) u72 72),Z933,Z933⟩,⟨Z1553,Z5584,Z1553,Z1553⟩,⟨Z2783,Z6715,Z2783,Z2783⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4002 u8 8) u72 72),Z7406,(R u65 Z441 65)⟩,⟨Z1110,Z5005,Z1110,Z1110⟩,⟨(R u101 Z1897 101),Z5832,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u121 Z2938 121),Z6813,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R Z642 u5 5) u45 45),Z4354,Z7585,(R (R Z642 u5 5) u45 45)⟩,⟨(R Z1227 u8 8),Z5177,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2248,Z6082,Z2248,Z2248⟩,⟨(R u110 Z3201 110),Z6945,(R u110 Z3201 110),(R u110 Z3201 110)⟩⟩,⟨⟨Z780,(R (R Z4765 u8 8) u72 72),Z780,Z780⟩,⟨(R u91 Z1425 91),Z5409,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u110 Z2477 110),Z6354,(R u110 Z2477 110),(R u110 Z2477 110)⟩,⟨Z3315,(R Z7079 u71 71),Z3315,Z3315⟩⟩⟩,⟨⟨⟨Z88,Z3651,(R Z7276 u108 108),Z88⟩,⟨Z1001,(R (R Z4890 u8 8) u72 72),Z1001,Z1001⟩,⟨Z1606,Z5703,Z1606,Z1606⟩,⟨Z2815,(R Z6736 u71 71),Z2815,Z2815⟩⟩,⟨⟨Z495,Z4078,Z7433,Z495⟩,⟨Z1132,Z5051,Z1132,Z1132⟩,⟨(R u104 (R (R Z2061 u72 72) u102 102) 104),Z5867,(R u104 (R (R Z2061 u72 72) u102 102) 104),(R u104 (R (R Z2061 u72 72) u102 102) 104)⟩,⟨(R u121 Z2977 121),(R Z6866 u108 108),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z676,Z4506,Z7642,Z676⟩,⟨(R Z1253 u72 72),Z5274,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u110 Z2367 110),(R Z6124 u71 71),(R u110 Z2367 110),(R u110 Z2367 110)⟩,⟨Z3258,Z6971,Z3258,Z3258⟩⟩,⟨⟨Z809,(R (R Z4785 u8 8) u72 72),Z809,Z809⟩,⟨Z1483,Z5436,Z1483,Z1483⟩,⟨(R u98 Z2586 98),Z6438,(R u98 Z2586 98),(R u98 Z2586 98)⟩,⟨Z3357,(R Z7105 u71 71),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3799,Z7306,(R Z167 u8 8)⟩,⟨(R Z1041 u116 116),Z4910,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1647,Z5749,Z1647,Z1647⟩,⟨Z2856,Z6762,Z2856,Z2856⟩⟩,⟨⟨(R u91 Z546 91),Z4154,Z7489,(R u91 Z546 91)⟩,⟨Z1148,Z5084,Z1148,Z1148⟩,⟨(R u98 Z2152 98),Z5982,(R u98 Z2152 98),(R u98 Z2152 98)⟩,⟨(R (R Z3099 u108 108) u116 116),(R (R Z6894 u71 71) u108 108),(R (R Z3099 u108 108) u116 116),(R (R Z3099 u108 108) u116 116)⟩⟩,⟨⟨(R u110 Z707 110),Z4666,Z7725,(R u110 Z707 110)⟩,⟨Z1353,Z5329,Z1353,Z1353⟩,⟨(R (R Z2406 u39 39) u45 45),(R Z6206 u108 108),(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩,⟨Z3275,Z7029,Z3275,Z3275⟩⟩,⟨⟨(R u65 Z859 65),(R (R Z4808 u8 8) u72 72),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1510,Z5474,Z1510,Z1510⟩,⟨(R u52 Z2655 52),(R Z6508 u108 108),(R u52 Z2655 52),(R u52 Z2655 52)⟩,⟨Z3417,(R (R Z7157 u71 71) u108 108),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3524,Z7200,(R u65 Z19 65)⟩,⟨Z920,(R (R Z4846 u8 8) u72 72),Z920,Z920⟩,⟨Z1541,Z5539,Z1541,Z1541⟩,⟨(R u101 Z2736 101),(R Z6652 u108 108),(R u101 Z2736 101),(R u101 Z2736 101)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3881,(R Z7378 u108 108),(R (R Z297 u72 72) u102 102)⟩,⟨Z1098,Z4957,Z1098,Z1098⟩,⟨(R (R u35 (R Z1786 u33 33) 35) u39 39),Z5789,(R (R u35 (R Z1786 u33 33) 35) u39 39),(R (R u35 (R Z1786 u33 33) 35) u39 39)⟩,⟨(R u104 Z2899 104),Z6792,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨Z612,Z4246,(R Z7551 u108 108),Z612⟩,⟨Z1201,Z5141,Z1201,Z1201⟩,⟨Z2232,Z6044,Z2232,Z2232⟩,⟨Z3180,(R Z6925 u108 108),Z3180,Z3180⟩⟩,⟨⟨Z751,(R (R Z4746 u8 8) u72 72),Z751,Z751⟩,⟨(R u91 Z1392 91),Z5380,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2454,Z6302,Z2454,Z2454⟩,⟨Z3302,(R Z7057 u71 71),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3604,(R Z7231 u108 108),(R u1 Z41 1)⟩,⟨(R u27 Z941 27),(R (R Z4876 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u27 Z1565 27),Z5601,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2790,Z6719,Z2790,Z2790⟩⟩,⟨⟨Z455,(R (R Z4018 u8 8) u72 72),Z7411,Z455⟩,⟨Z1114,Z5014,Z1114,Z1114⟩,⟨(R (R u101 (R Z1904 u97 97) 101) u102 102),Z5847,(R (R u101 (R Z1904 u97 97) 101) u102 102),(R (R u101 (R Z1904 u97 97) 101) u102 102)⟩,⟨(R u121 Z2942 121),Z6818,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z647,Z4370,(R Z7615 u108 108),Z647⟩,⟨Z1232,Z5187,Z1232,Z1232⟩,⟨(R u110 (R u101 Z2310 101) 110),Z6094,(R u110 (R u101 Z2310 101) 110),(R u110 (R u101 Z2310 101) 110)⟩,⟨Z3206,(R Z6952 u108 108),Z3206,Z3206⟩⟩,⟨⟨Z787,(R (R Z4770 u8 8) u72 72),Z787,Z787⟩,⟨(R u91 Z1429 91),Z5417,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u121 Z2523 121),(R Z6375 u108 108),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3319,(R Z7083 u71 71),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3727,Z7286,(R u1 Z100 1)⟩,⟨Z1016,(R (R Z4895 u8 8) u72 72),Z1016,Z1016⟩,⟨Z1626,Z5714,Z1626,Z1626⟩,⟨(R (R Z2830 u39 39) u53 53),(R Z6745 u71 71),(R (R Z2830 u39 39) u53 53),(R (R Z2830 u39 39) u53 53)⟩⟩,⟨⟨Z501,Z4094,Z7442,Z501⟩,⟨Z1136,Z5065,Z1136,Z1136⟩,⟨(R u121 Z2096 121),Z5871,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2981 121),Z6876,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z683,Z4542,(R Z7672 u108 108),Z683⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5291,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u110 (R Z2376 u102 102) 110),(R (R Z6143 u71 71) u108 108),(R u110 (R Z2376 u102 102) 110),(R u110 (R Z2376 u102 102) 110)⟩,⟨Z3263,Z6980,Z3263,Z3263⟩⟩,⟨⟨Z816,(R (R Z4789 u8 8) u72 72),Z816,Z816⟩,⟨Z1496,Z5447,Z1496,Z1496⟩,⟨(R u52 (R u35 Z2600 35) 52),Z6452,(R u52 (R u35 Z2600 35) 52),(R u52 (R u35 Z2600 35) 52)⟩,⟨Z3375,(R Z7113 u71 71),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z187,Z3821,Z7315,Z187⟩,⟨Z1053,Z4922,Z1053,Z1053⟩,⟨Z1653,Z5761,Z1653,Z1653⟩,⟨(R u52 Z2860 52),Z6766,(R u52 Z2860 52),(R u52 Z2860 52)⟩⟩,⟨⟨(R u91 Z555 91),Z4174,Z7498,(R u91 Z555 91)⟩,⟨Z1160,Z5090,Z1160,Z1160⟩,⟨(R u98 Z2163 98),(R Z6004 u108 108),(R u98 Z2163 98),(R u98 Z2163 98)⟩,⟨(R (R Z3103 u108 108) u116 116),(R Z6900 u71 71),(R (R Z3103 u108 108) u116 116),(R (R Z3103 u108 108) u116 116)⟩⟩,⟨⟨Z711,Z4718,Z7732,Z711⟩,⟨Z1357,Z5336,Z1357,Z1357⟩,⟨Z2414,Z6230,Z2414,Z2414⟩,⟨Z3279,Z7036,Z3279,Z3279⟩⟩,⟨⟨(R u65 Z875 65),(R (R Z4814 u8 8) u72 72),(R u65 Z875 65),(R u65 Z875 65)⟩,⟨Z1516,Z5489,Z1516,Z1516⟩,⟨(R u52 Z2659 52),Z6524,(R u52 Z2659 52),(R u52 Z2659 52)⟩,⟨Z3443,(R Z7170 u71 71),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3546,Z7204,(R u65 Z24 65)⟩,⟨Z924,(R (R Z4854 u8 8) u72 72),Z924,Z924⟩,⟨Z1545,Z5545,Z1545,Z1545⟩,⟨(R u101 Z2745 101),Z6686,(R u101 Z2745 101),(R u101 Z2745 101)⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z3891,Z7389,(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨Z1102,Z4963,Z1102,Z1102⟩,⟨Z1818,Z5807,Z1818,Z1818⟩,⟨(R Z2907 u116 116),(R Z6799 u108 108),(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨(R Z616 u108 108),Z4298,Z7566,(R Z616 u108 108)⟩,⟨Z1212,Z5154,Z1212,Z1212⟩,⟨Z2238,Z6054,Z2238,Z2238⟩,⟨(R u110 Z3192 110),Z6931,(R u110 Z3192 110),(R u110 Z3192 110)⟩⟩,⟨⟨Z760,(R (R Z4751 u8 8) u72 72),Z760,Z760⟩,⟨(R u27 Z1401 27),Z5390,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u110 (R u104 Z2463 104) 110),Z6330,(R u110 (R u104 Z2463 104) 110),(R u110 (R u104 Z2463 104) 110)⟩,⟨Z3306,(R Z7066 u71 71),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3616,Z7237,(R u65 Z64 65)⟩,⟨(R u91 Z970 91),(R (R Z4881 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u91 Z1585 91),Z5612,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2800 u102 102),Z6728,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z481,(R (R Z4034 u8 8) u72 72),Z7420,Z481⟩,⟨Z1124,Z5022,Z1124,Z1124⟩,⟨(R u101 Z1998 101),Z5851,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u57 Z2947 57),Z6827,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z666,Z4394,Z7625,Z666⟩,⟨Z1240,Z5191,Z1240,Z1240⟩,⟨(R u101 Z2317 101),(R Z6104 u71 71),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3233,Z6958,Z3233,Z3233⟩⟩,⟨⟨(R Z798 u8 8),(R (R Z4774 u8 8) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1455,Z5426,Z1455,Z1455⟩,⟨(R Z2537 u97 97),Z6394,(R Z2537 u97 97),(R Z2537 u97 97)⟩,⟨Z3325,(R Z7092 u71 71),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R (R Z139 u71 71) u99 99),Z3754,Z7293,(R (R Z139 u71 71) u99 99)⟩,⟨Z1027,(R (R Z4899 u8 8) u72 72),Z1027,Z1027⟩,⟨Z1630,Z5731,Z1630,Z1630⟩,⟨Z2836,Z6749,Z2836,Z2836⟩⟩,⟨⟨Z508,Z4114,(R Z7472 u108 108),Z508⟩,⟨Z1140,Z5073,Z1140,Z1140⟩,⟨(R u121 Z2109 121),(R Z5958 u71 71),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6883,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z699,Z4578,Z7685,Z699⟩,⟨Z1324,Z5306,Z1324,Z1324⟩,⟨(R u110 (R Z2381 u102 102) 110),(R Z6158 u71 71),(R u110 (R Z2381 u102 102) 110),(R u110 (R Z2381 u102 102) 110)⟩,⟨Z3267,Z6989,Z3267,Z3267⟩⟩,⟨⟨(R Z825 u72 72),(R (R Z4795 u8 8) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1501,Z5457,Z1501,Z1501⟩,⟨(R (R Z2645 u99 99) u116 116),Z6476,(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,⟨Z3384,(R (R Z7121 u71 71) u108 108),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z191,Z3827,Z7327,Z191⟩,⟨Z1069,Z4927,Z1069,Z1069⟩,⟨Z1657,Z5769,Z1657,Z1657⟩,⟨Z2868,Z6774,Z2868,Z2868⟩⟩,⟨⟨Z576,Z4194,Z7507,Z576⟩,⟨Z1176,Z5104,Z1176,Z1176⟩,⟨Z2209,Z6020,Z2209,Z2209⟩,⟨(R u121 Z3132 121),Z6904,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u110 Z715 110),(R (R Z4733 u8 8) u72 72),(R Z7831 u108 108),(R u110 Z715 110)⟩,⟨(R u91 Z1379 91),Z5341,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2421,Z6244,Z2421,Z2421⟩,⟨Z3283,(R Z7040 u71 71),Z3283,Z3283⟩⟩,⟨⟨Z901,(R (R Z4819 u8 8) u72 72),Z901,Z901⟩,⟨Z1528,Z5493,Z1528,Z1528⟩,⟨(R u52 Z2663 52),(R Z6633 u108 108),(R u52 Z2663 52),(R u52 Z2663 52)⟩,⟨Z3449,Z7176,Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3566,Z7213,(R u65 Z29 65)⟩,⟨Z929,(R (R Z4858 u8 8) u72 72),Z929,Z929⟩,⟨Z1549,Z5574,Z1549,Z1549⟩,⟨Z2768,Z6706,Z2768,Z2768⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z3986 u8 8) u72 72),Z7398,(R u1 Z411 1)⟩,⟨Z1106,Z4980,Z1106,Z1106⟩,⟨(R u52 Z1838 52),Z5822,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u121 Z2933 121),Z6805,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z621,Z4326,Z7575,Z621⟩,⟨Z1223,Z5171,Z1223,Z1223⟩,⟨Z2242,(R Z6073 u108 108),Z2242,Z2242⟩,⟨(R u110 Z3196 110),(R Z6939 u108 108),(R u110 Z3196 110),(R u110 Z3196 110)⟩⟩,⟨⟨(R Z775 u71 71),(R (R Z4759 u8 8) u72 72),(R Z775 u71 71),(R Z775 u71 71)⟩,⟨(R u91 Z1421 91),Z5403,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u104 Z2470 104),Z6342,(R u104 Z2470 104),(R u104 Z2470 104)⟩,⟨Z3310,(R Z7070 u71 71),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3644,Z7246,(R u98 (R u65 Z68 65) 98)⟩,⟨(R u91 Z979 91),(R (R Z4885 u8 8) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u91 Z1592 91),Z5649,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2805 u102 102),(R Z6732 u71 71),(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨Z485,Z4050,(R Z7427 u108 108),Z485⟩,⟨Z1128,Z5032,Z1128,Z1128⟩,⟨(R u104 Z2054 104),Z5857,(R u104 Z2054 104),(R u104 Z2054 104)⟩,⟨(R u121 Z2973 121),Z6836,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z671,Z4470,(R Z7636 u108 108),Z671⟩,⟨Z1249,Z5221,Z1249,Z1249⟩,⟨(R u110 Z2358 110),(R Z6112 u71 71),(R u110 Z2358 110),(R u110 Z2358 110)⟩,⟨Z3246,Z6966,Z3246,Z3246⟩⟩,⟨⟨(R Z803 u8 8),(R (R Z4781 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1475,Z5430,Z1475,Z1475⟩,⟨Z2574,(R Z6421 u108 108),Z2574,Z2574⟩,⟨Z3351,(R Z7096 u71 71),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3760,(R Z7300 u108 108),(R Z163 u8 8)⟩,⟨(R Z1037 u116 116),(R (R Z4903 u8 8) u72 72),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1635,Z5737,Z1635,Z1635⟩,⟨Z2841,Z6753,Z2841,Z2841⟩⟩,⟨⟨(R u27 Z518 27),Z4134,Z7482,(R u27 Z518 27)⟩,⟨Z1144,Z5079,Z1144,Z1144⟩,⟨Z2133,Z5968,Z2133,Z2133⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z6887 u71 71),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z703,Z4642,(R Z7715 u108 108),Z703⟩,⟨Z1347,Z5323,Z1347,Z1347⟩,⟨Z2392,(R Z6166 u71 71),Z2392,Z2392⟩,⟨Z3271,(R Z7019 u108 108),Z3271,Z3271⟩⟩,⟨⟨Z830,(R (R Z4802 u8 8) u72 72),Z830,Z830⟩,⟨Z1506,Z5465,Z1506,Z1506⟩,⟨(R u52 Z2651 52),Z6488,(R u52 Z2651 52),(R u52 Z2651 52)⟩,⟨Z3390,(R Z7127 u71 71),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3860,Z7340,(R u101 (R u65 Z238 65) 101)⟩,⟨Z1089,Z4933,Z1089,Z1089⟩,⟨(R u98 Z1754 98),Z5773,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R u52 Z2877 52),Z6779,(R u52 Z2877 52),(R u52 Z2877 52)⟩⟩,⟨⟨Z583,Z4210,(R Z7515 u108 108),Z583⟩,⟨Z1187,Z5123,Z1187,Z1187⟩,⟨(R (R Z2221 u99 99) u108 108),Z6028,(R (R Z2221 u99 99) u108 108),(R (R Z2221 u99 99) u108 108)⟩,⟨(R u121 Z3142 121),Z6912,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z724,(R (R Z4737 u8 8) u72 72),Z7852,Z724⟩,⟨(R u91 Z1383 91),Z5370,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2431,(R Z6266 u108 108),Z2431,Z2431⟩,⟨Z3291,(R Z7048 u71 71),Z3291,Z3291⟩⟩,⟨⟨Z908,(R (R Z4825 u8 8) u72 72),Z908,Z908⟩,⟨Z1532,Z5505,Z1532,Z1532⟩,⟨(R u52 Z2667 52),(R Z6642 u108 108),(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3488,Z7185,Z3488,Z3488⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35051 ok35051)
