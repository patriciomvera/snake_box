import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s10836 : Store4 := (node (node (node (node (node (lf 57349) (lf 122060220809366) (lf 122055186694156) (lf 57349)) (node (lf 12416393365) (lf 16443613413) (lf 1933420) (lf 12416393365)) (node (lf 8412526040113757855876) (lf 8523833435) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 172631513350203) (lf 3195229) (lf 172631513350203) (lf 172631513350203))) (node (node (lf 1220741) (lf 6107586587) (lf 140747018862606) (lf 1220741)) (node (lf 51129505521685) (lf 16846266603) (lf 51129505521685) (lf 51129505521685)) (node (lf 128654538801314) (lf 1153060609204256988) (lf 128654538801314) (lf 128654538801314)) (node (lf 141300197744801) (lf 3342703) (lf 141300197744801) (lf 141300197744801))) (node (node (lf 1206980094170578948) (lf 9298154428528259072156) (lf 120956614574106) (lf 1206980094170578948)) (node (lf 52229017165851) (lf 110620845065368920025317422) (lf 52229017165851) (lf 52229017165851)) (node (lf 1433647) (lf 3244301) (lf 1433647) (lf 1433647)) (node (lf 1925325) (lf 1008889885857701912) (lf 1925325) (lf 1925325))) (node (node (lf 1812111379) (lf 794717) (lf 120957285662756) (lf 1812111379)) (node (lf 8191210140627843104910) (lf 1153054011731837104) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 101716973625493) (lf 3326257) (lf 101716973625493) (lf 101716973625493)) (node (lf 1958095) (lf 8265096202707324796972) (lf 1958095) (lf 1958095)))) (node (node (node (lf 90119) (lf 794709) (lf 8781650055176219508748) (lf 90119)) (node (lf 85232590957988797898440714) (lf 1892455) (lf 129757136912476) (lf 85232590957988797898440714)) (node (lf 11745419427) (lf 68727732019293) (lf 11745419427) (lf 11745419427)) (node (lf 8523358271) (lf 3211615) (lf 8523358271) (lf 8523358271))) (node (node (lf 11074183301) (lf 14832853147) (lf 90169885884436) (lf 11074183301)) (node (lf 88521223397517) (lf 13429734148749317144620) (lf 88521223397517) (lf 88521223397517)) (node (lf 26941055082509) (lf 141304358985951) (lf 26941055082509) (lf 26941055082509)) (node (lf 1153027619828400288) (lf 3252619) (lf 1153027619828400288) (lf 1153027619828400288))) (node (node (lf 112161729912964) (lf 105784551419033653416149022) (lf 90170691190816) (lf 112161729912964)) (node (lf 105014166282395) (lf 1974385) (lf 105014166282395) (lf 105014166282395)) (node (lf 12819243183) (lf 3162383) (lf 12819243183) (lf 12819243183)) (node (lf 128657491869900) (lf 131951999451166) (lf 128657491869900) (lf 128657491869900))) (node (node (lf 83418980732527781374738436) (lf 794657) (lf 140748495257636) (lf 83418980732527781374738436)) (node (lf 10625756950164884652056) (lf 137455329886418) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1396149973103722518) (lf 3350935) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 184725470445646) (lf 9372026976508780085344) (lf 184725470445646) (lf 184725470445646)))) (node (node (node (lf 1204357) (lf 991329) (lf 90169483231246) (lf 1204357)) (node (lf 981886983818403986) (lf 1892519) (lf 130856782774366) (lf 981886983818403986)) (node (lf 1384615) (lf 141304224768237) (lf 1384615) (lf 1384615)) (node (lf 12819325103) (lf 3178861) (lf 12819325103) (lf 12819325103))) (node (node (lf 1245316) (lf 14698569883) (lf 122055723565076) (lf 1245316)) (node (lf 121506840682645) (lf 8855504637150434525356) (lf 121506840682645) (lf 121506840682645)) (node (lf 11879686285) (lf 2105473) (lf 11879686285) (lf 11879686285)) (node (lf 1884366) (lf 3219847) (lf 1884366) (lf 1884366))) (node (node (lf 9961593097067773902854) (lf 1843297) (lf 1310752) (lf 9961593097067773902854)) (node (lf 122606352326799) (lf 8657969263) (lf 122606352326799) (lf 122606352326799)) (node (lf 16040452239) (lf 3277077) (lf 16040452239) (lf 16040452239)) (node (lf 129757137707148) (lf 138554572243056) (lf 129757137707148) (lf 129757137707148))) (node (node (lf 10671562903) (lf 123709958095008) (lf 122057602613296) (lf 10671562903)) (node (lf 1351843) (lf 16980549861) (lf 1351843) (lf 1351843)) (node (lf 104465954029718) (lf 3178833) (lf 104465954029718) (lf 104465954029718)) (node (lf 121510330785941) (lf 84671790792716) (lf 121510330785941) (lf 121510330785941)))) (node (node (node (lf 1409392645) (lf 6376104027) (lf 120955809267726) (lf 1409392645)) (node (lf 51129505521691) (lf 131956832239784) (lf 9445732885811436437596) (lf 51129505521691)) (node (lf 1384613) (lf 141304224653533) (lf 1384613) (lf 1384613)) (node (lf 17114325167) (lf 3162479) (lf 17114325167) (lf 17114325167))) (node (node (lf 106507) (lf 12839492374438441861148) (lf 87971265249306) (lf 106507)) (node (lf 990879889489035404) (lf 62129856929839) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 15906218125) (lf 9482770504547611443392) (lf 15906218125) (lf 15906218125)) (node (lf 876623) (lf 3441023) (lf 876623) (lf 876623))) (node (node (lf 13825720463) (lf 794719) (lf 140748226822176) (lf 13825720463)) (node (lf 122606218076303) (lf 8657969201) (lf 122606218076303) (lf 122606218076303)) (node (lf 11216124835161333678124) (lf 3326241) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 7449862223) (lf 8855220865286147522584) (lf 7449862223) (lf 7449862223))) (node (node (lf 2214797333) (lf 1876069) (lf 8191345257408394657840) (lf 2214797333)) (node (lf 95119098552483) (lf 17249018101) (lf 95119098552483) (lf 95119098552483)) (node (lf 12416622761) (lf 3342673) (lf 12416622761) (lf 12416622761)) (node (lf 134155184283796) (lf 90169349013516) (lf 134155184283796) (lf 134155184283796))))) (node (node (node (node (lf 90117) (lf 6510272597) (lf 129751768203276) (lf 90117)) (node (lf 12416458905) (lf 15906676901) (lf 1949806) (lf 12416458905)) (node (lf 6912548903) (lf 16980598971) (lf 6912548903) (lf 6912548903)) (node (lf 12819325083) (lf 3277149) (lf 12819325083) (lf 12819325083))) (node (node (lf 1351813) (lf 14967087323) (lf 8781650056275731136526) (lf 1351813)) (node (lf 51129505521677) (lf 1941739) (lf 51129505521677) (lf 51129505521677)) (node (lf 128655344124076) (lf 2089087) (lf 128655344124076) (lf 128655344124076)) (node (lf 141300197695665) (lf 3482023) (lf 141300197695665) (lf 141300197695665))) (node (node (lf 1206988890263601156) (lf 1826911) (lf 122056126218266) (lf 1206988890263601156)) (node (lf 52229017165839) (lf 110621361578709332567638062) (lf 52229017165839) (lf 52229017165839)) (node (lf 61027123601455) (lf 3260685) (lf 61027123601455) (lf 61027123601455)) (node (lf 1794255) (lf 1008893184392585246) (lf 1794255) (lf 1794255))) (node (node (lf 5570256915) (lf 8657838173) (lf 122056797306916) (lf 5570256915)) (node (lf 8191210140627843072142) (lf 1666398940121808978) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 134152768102564) (lf 3424567) (lf 134152768102564) (lf 134152768102564)) (node (lf 1695887) (lf 9150539918246993887276) (lf 1695887) (lf 1695887)))) (node (node (node (lf 155655) (lf 8120967253) (lf 81373390077966) (lf 155655)) (node (lf 85232590957989897410068490) (lf 196819494387750) (lf 130856648556636) (lf 85232590957989897410068490)) (node (lf 15503581351) (lf 70926889492573) (lf 15503581351) (lf 15503581351)) (node (lf 8523341855) (lf 3318163) (lf 8523341855) (lf 8523341855))) (node (node (lf 1543626759) (lf 14967070931) (lf 96766955749396) (lf 1543626759)) (node (lf 121506840682651) (lf 13429788193594314407980) (lf 121506840682651) (lf 121506840682651)) (node (lf 59926672416805) (lf 141304358756543) (lf 59926672416805) (lf 59926672416805)) (node (lf 680003) (lf 3408249) (lf 680003) (lf 680003))) (node (node (lf 112161730035853) (lf 105785658228184424664121374) (lf 96767761055776) (lf 112161730035853)) (node (lf 122606352326811) (lf 70926084202605) (lf 122606352326811) (lf 122606352326811)) (node (lf 11879702671) (lf 3211535) (lf 11879702671) (lf 11879702671)) (node (lf 15906611405) (lf 131952938975276) (lf 15906611405) (lf 15906611405))) (node (node (lf 83418980840616371656237060) (lf 8657838113) (lf 8781650068370359042084) (lf 83418980840616371656237060)) (node (lf 10625756967207516209176) (lf 8389599349) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1564857) (lf 3547567) (lf 1564857) (lf 1564857)) (node (lf 102157552558725185994768402) (lf 78074720927756) (lf 102157552558725185994768402) (lf 102157552558725185994768402)))) (node (node (node (lf 1335429) (lf 794649) (lf 96766553096206) (lf 1335429)) (node (lf 981886983952621714) (lf 16712081639) (lf 130857722298476) (lf 981886983952621714)) (node (lf 11879653541) (lf 141304224768221) (lf 11879653541) (lf 11879653541)) (node (lf 12819325087) (lf 3195245) (lf 12819325087) (lf 12819325087))) (node (node (lf 1376388) (lf 16846119067) (lf 129752305074196) (lf 1376388)) (node (lf 121506840682637) (lf 9298240007368015970476) (lf 121506840682637) (lf 121506840682637)) (node (lf 15906250925) (lf 70926889590849) (lf 15906250925) (lf 15906250925)) (node (lf 1884374) (lf 3391869) (lf 1884374) (lf 1884374))) (node (node (lf 9961593105863866925062) (lf 6510338141) (lf 120957017227296) (lf 9961593105863866925062)) (node (lf 122608365609119) (lf 7584210993) (lf 122608365609119) (lf 122608365609119)) (node (lf 8781505959783715618958) (lf 3162395) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 778319) (lf 139654083887216) (lf 778319) (lf 778319))) (node (node (lf 10671546515) (lf 1153045214564941984) (lf 129754184122416) (lf 10671546515)) (node (lf 1368227) (lf 16980549813) (lf 1368227) (lf 1368227)) (node (lf 8120639541) (lf 3211601) (lf 8120639541) (lf 8120639541)) (node (lf 134705007206549) (lf 87970325725196) (lf 134705007206549) (lf 134705007206549)))) (node (node (node (lf 2483134469) (lf 8255152219) (lf 122055320911886) (lf 2483134469)) (node (lf 15944730714125) (lf 136355549839528) (lf 15944730714125) (lf 15944730714125)) (node (lf 1450153) (lf 139104664527069) (lf 1450153) (lf 1450153)) (node (lf 70922862469153) (lf 3211631) (lf 70922862469153) (lf 70922862469153))) (node (node (lf 122891) (lf 12839492374438441811996) (lf 90170288537626) (lf 122891)) (node (lf 1302559) (lf 69826572574767) (lf 1302559) (lf 1302559)) (node (lf 130304007577765) (lf 9482761497348356702400) (lf 130304007577765) (lf 130304007577765)) (node (lf 876635) (lf 15033172035) (lf 876635) (lf 876635))) (node (node (lf 13825851535) (lf 6510338081) (lf 96768029491236) (lf 13825851535)) (node (lf 122608365592731) (lf 17248952557) (lf 122608365592731) (lf 122608365592731)) (node (lf 8855301943827497320616) (lf 3178801) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 6375989263) (lf 8265006123018195828766) (lf 6375989263) (lf 6375989263))) (node (node (lf 10268893333) (lf 59930162520101) (lf 8781650074967428808752) (lf 10268893333)) (node (lf 8412526040113757855906) (lf 17249018041) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12416524441) (lf 3342675) (lf 12416524441) (lf 12416524441)) (node (lf 1761367) (lf 96766418878476) (lf 1761367) (lf 1761367))))) (node (node (node (node (lf 155653) (lf 712789) (lf 130851279847436) (lf 155653)) (node (lf 828750302635278484) (lf 16443547813) (lf 2097280) (lf 828750302635278484)) (node (lf 11745435815) (lf 17114816699) (lf 11745435815) (lf 11745435815)) (node (lf 16845856923) (lf 3342685) (lf 16845856923) (lf 16845856923))) (node (node (lf 10000375941) (lf 14832853203) (lf 87970862596116) (lf 10000375941)) (node (lf 51129237020685) (lf 1958123) (lf 51129237020685) (lf 51129237020685)) (node (lf 128655344107682) (lf 70927023726687) (lf 128655344107682) (lf 128655344107682)) (node (lf 141300197695649) (lf 3391859) (lf 141300197695649) (lf 141300197695649))) (node (node (lf 1206988891270258698) (lf 69825364451359) (lf 130852219371546) (lf 1206988891270258698)) (node (lf 52228882915343) (lf 110621361578709332299202606) (lf 52228882915343) (lf 52228882915343)) (node (lf 61026184060943) (lf 3293453) (lf 61026184060943) (lf 61026184060943)) (node (lf 1925327) (lf 131951596797976) (lf 1925327) (lf 1925327))) (node (node (lf 10403094675) (lf 6510321697) (lf 129753378816036) (lf 10403094675)) (node (lf 1318945) (lf 2056437) (lf 1318945) (lf 1318945)) (node (lf 134152768102548) (lf 3473719) (lf 134152768102548) (lf 134152768102548)) (node (lf 14966972559) (lf 8855446057362144362542) (lf 14966972559) (lf 14966972559)))) (node (node (node (lf 548871) (lf 6510256153) (lf 84671925010446) (lf 548871)) (node (lf 120409073868947) (lf 1892579) (lf 140752253354076) (lf 120409073868947)) (node (lf 1035923583082487970) (lf 68727329366109) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 12953575611) (lf 3342687) (lf 12953575611) (lf 12953575611))) (node (node (lf 2617368583) (lf 16846151899) (lf 1212436) (lf 2617368583)) (node (lf 121506572230805) (lf 9298240007368016167116) (lf 121506572230805) (lf 121506572230805)) (node (lf 59926672416781) (lf 1153061709118554302) (lf 59926672416781) (lf 59926672416781)) (node (lf 811075) (lf 3449251) (lf 811075) (lf 811075))) (node (node (lf 918828892453707908) (lf 105785658228184424395685918) (lf 8117360113933724549152) (lf 918828892453707908)) (node (lf 88521357582479) (lf 7584211053) (lf 88521357582479) (lf 88521357582479)) (node (lf 11745419407) (lf 3326223) (lf 11745419407) (lf 11745419407)) (node (lf 14832738445) (lf 131955623329876) (lf 14832738445) (lf 14832738445))) (node (node (lf 6641530511650192507012) (lf 141302345490593) (lf 1441840) (lf 6641530511650192507012)) (node (lf 1008911880453079196) (lf 8121131061) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1515687) (lf 3162443) (lf 1515687) (lf 1515687)) (node (lf 14430134419) (lf 8781289767206029213708) (lf 14430134419) (lf 14430134419)))) (node (node (node (lf 1335443) (lf 8120967193) (lf 8781442890692871716878) (lf 1335443)) (node (lf 1286173) (lf 16175128745) (lf 140753327095916) (lf 1286173)) (node (lf 11879653541) (lf 141304224719085) (lf 11879653541) (lf 11879653541)) (node (lf 17114325179) (lf 3309933) (lf 17114325179) (lf 17114325179))) (node (node (lf 11275534468) (lf 1810525) (lf 130851816718356) (lf 11275534468)) (node (lf 121506572181645) (lf 9298240007367613317292) (lf 121506572181645) (lf 121506572181645)) (node (lf 11611185293) (lf 9482770506747171700928) (lf 11611185293) (lf 11611185293)) (node (lf 15436792014) (lf 3416479) (lf 15436792014) (lf 15436792014))) (node (node (lf 9961593105864873598986) (lf 6510338141) (lf 122056528871456) (lf 9961593105864873598986)) (node (lf 87421577519247) (lf 8657969261) (lf 87421577519247) (lf 87421577519247)) (node (lf 1450033) (lf 3195163) (lf 1450033) (lf 1450033)) (node (lf 909391) (lf 7822194189957278826520) (lf 909391) (lf 909391))) (node (node (lf 14429642899) (lf 140752589668512) (lf 130853695766576) (lf 14429642899)) (node (lf 1859747) (lf 16443416757) (lf 1859747) (lf 1859747)) (node (lf 4362543145) (lf 3244369) (lf 4362543145) (lf 4362543145)) (node (lf 134155184283858) (lf 8117288045344570212364) (lf 134155184283858) (lf 134155184283858)))) (node (node (node (lf 2483200005) (lf 6241869851) (lf 129751902421006) (lf 2483200005)) (node (lf 51129237069837) (lf 1925227) (lf 51129237069837) (lf 51129237069837)) (node (lf 1515689) (lf 1153060609606975708) (lf 1515689) (lf 1515689)) (node (lf 106115691323553) (lf 3285391) (lf 106115691323553) (lf 106115691323553))) (node (node (lf 221195) (lf 8265136760400524181660) (lf 96767358402586) (lf 221195)) (node (lf 18144022454287) (lf 69826438324271) (lf 18144022454287) (lf 18144022454287)) (node (lf 130304007577741) (lf 3178765) (lf 130304007577741) (lf 130304007577741)) (node (lf 12175328519692063621130) (lf 16107044875) (lf 12175328519692063621130) (lf 12175328519692063621130))) (node (node (lf 113261375897743) (lf 8657838175) (lf 96768029491236) (lf 113261375897743)) (node (lf 122608365592719) (lf 16175177905) (lf 122608365592719) (lf 122608365592719)) (node (lf 1080961229026328744) (lf 3211569) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 7449731087) (lf 8265096200508301541416) (lf 7449731087) (lf 7449731087))) (node (node (lf 10805780631) (lf 15906676963) (lf 1802332) (lf 10805780631)) (node (lf 8412490009117514285188) (lf 8523849851) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 9150449853405299277976) (lf 3227993) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 14967038163) (lf 1146892) (lf 14967038163) (lf 14967038163))))) (node (node (node (node (lf 548869) (lf 5839167513) (lf 140746884644876) (lf 548869)) (node (lf 85232590831888008332066826) (lf 134706081079461) (lf 122060555403356) (lf 85232590831888008332066826)) (node (lf 15503532199) (lf 2072701) (lf 15503532199) (lf 15503532199)) (node (lf 137451705688218) (lf 3162463) (lf 137451705688218) (lf 137451705688218))) (node (node (lf 11074117765) (lf 16846135515) (lf 87970862596116) (lf 11074117765)) (node (lf 88521223397525) (lf 1941613) (lf 88521223397525) (lf 88521223397525)) (node (lf 128655344124066) (lf 14093889002893577273406) (lf 128655344124066) (lf 128655344124066)) (node (lf 1153027620231053472) (lf 3539315) (lf 1153027620231053472) (lf 1153027620231053472))) (node (node (lf 112160656171140) (lf 105785658228184424664186958) (lf 140747824168986) (lf 112160656171140)) (node (lf 88521357615255) (lf 9372026984762365821102) (lf 88521357615255) (lf 88521357615255)) (node (lf 11879702695) (lf 3326221) (lf 11879702695) (lf 11879702695)) (node (lf 1925339) (lf 116558702215196) (lf 1925339) (lf 1925339))) (node (node (lf 945840594210685075) (lf 1056865) (lf 130852890460196) (lf 945840594210685075)) (node (lf 53330676293663) (lf 2007251) (lf 53330676293663) (lf 53330676293663)) (node (lf 134152566636692) (lf 3522875) (lf 134152566636692) (lf 134152566636692)) (node (lf 16040714383) (lf 8855446078252865290324) (lf 16040714383) (lf 16040714383)))) (node (node (node (lf 548883) (lf 696345) (lf 87970459942926) (lf 548883)) (node (lf 981871590655615122) (lf 1958119) (lf 129757271130206) (lf 981871590655615122)) (node (lf 1384489) (lf 14020102025499227619436) (lf 1384489) (lf 1384489)) (node (lf 17114341567) (lf 3457383) (lf 17114341567) (lf 17114341567))) (node (node (lf 11275534468) (lf 14967070875) (lf 120956211920916) (lf 11275534468)) (node (lf 121506572230797) (lf 9298240007368016167084) (lf 121506572230797) (lf 121506572230797)) (node (lf 59926403915789) (lf 1153061708313116862) (lf 59926403915789) (lf 59926403915789)) (node (lf 1753294) (lf 3187075) (lf 1753294) (lf 1753294))) (node (node (lf 1171471) (lf 9371954918371161129118) (lf 8191147090228696973344) (lf 1171471)) (node (lf 105014166282383) (lf 62129856946225) (lf 105014166282383) (lf 105014166282383)) (node (lf 12819226767) (lf 3178773) (lf 12819226767) (lf 12819226767)) (node (lf 15906480269) (lf 131956428636256) (lf 15906480269) (lf 15906480269))) (node (node (lf 7822122132367603810436) (lf 141302345474209) (lf 120958090969136) (lf 7822122132367603810436)) (node (lf 11208532131) (lf 8389566565) (lf 11208532131) (lf 11208532131)) (node (lf 1564823) (lf 3195211) (lf 1564823) (lf 1564823)) (node (lf 6241820693) (lf 81373255860236) (lf 6241820693) (lf 6241820693)))) (node (node (node (lf 10872832132) (lf 12691900407449786155032) (lf 1163278) (lf 10872832132)) (node (lf 18143888236557) (lf 16711999657) (lf 140753461313646) (lf 18143888236557)) (node (lf 12416524453) (lf 141304224719069) (lf 12416524453) (lf 12416524453)) (node (lf 12819226783) (lf 3342701) (lf 12819226783) (lf 12819226783))) (node (node (lf 1376408) (lf 12839366271999406669852) (lf 140747421515796) (lf 1376408)) (node (lf 990878240020267148) (lf 69826572574827) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15906218149) (lf 9482770506746634698944) (lf 15906218149) (lf 15906218149)) (node (lf 745551) (lf 3408255) (lf 745551) (lf 745551))) (node (node (lf 11678236815) (lf 53332690051105) (lf 130852622024736) (lf 11678236815)) (node (lf 105014032031887) (lf 7584194609) (lf 105014032031887) (lf 105014032031887)) (node (lf 11216124826914795126824) (lf 3277089) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 647183) (lf 9150359763266782461976) (lf 647183) (lf 647183))) (node (node (lf 14429708439) (lf 6913040483) (lf 140749300564016) (lf 14429708439)) (node (lf 29140078370853) (lf 1693423836756607032) (lf 29140078370853) (lf 29140078370853)) (node (lf 8120705081) (lf 3293521) (lf 8120705081) (lf 8120705081)) (node (lf 120960574963860) (lf 90169349013516) (lf 120960574963860) (lf 120960574963860)))) (node (node (node (lf 1155205) (lf 6376087579) (lf 130851414065166) (lf 1155205)) (node (lf 18143888187405) (lf 7449976939) (lf 18143888187405) (lf 18143888187405)) (node (lf 12550774947) (lf 1153060609606910172) (lf 12550774947) (lf 12550774947)) (node (lf 141300197744817) (lf 3309935) (lf 141300197744817) (lf 141300197744817))) (node (node (lf 1155085) (lf 9298167940976811278492) (lf 1261594) (lf 1155085)) (node (lf 34636831121435) (lf 110621361578709332567834702) (lf 34636831121435) (lf 34636831121435)) (node (lf 1062946280693858444) (lf 3195149) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1695949) (lf 16107044931) (lf 1695949) (lf 1695949))) (node (node (lf 1204243) (lf 6510338081) (lf 1343524) (lf 1204243)) (node (lf 8191075032088930599054) (lf 141303419347121) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1080969475564880040) (lf 3309873) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 1827023) (lf 9150368781461153497132) (lf 1827023) (lf 1827023))) (node (node (lf 10805780629) (lf 130307497681061) (lf 1818718) (lf 10805780629)) (node (lf 8412526040113556504708) (lf 8389615675) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1531963) (lf 3178845) (lf 1531963) (lf 1531963)) (node (lf 14967038103) (lf 120955675049996) (lf 14967038103) (lf 14967038103))))))
set_option maxRecDepth 524288 in
private def p10836 : Prog := (q (q (ReplayFast.packedGroup 6 0x3f6011811901e20a0c07e432185d20d441d84085828a0c8202dc08500b508f60e5823c85630a8c15840cb845e032a12bc1db09bd014606181db04ae08640284363843212f20ccc199065d0c9e17e8326832f07a41b98371067e0d241d1402d805600b41b14085832e00c401984f1010a020408281708973042c0a944ad8656034c127405180a209221c6c34d071910ce12c81e88763028c022417583de10ca0abc15702ea0562026c0af00990d6e00d84d686270d6c0ab42e984ca07a2143c31305d103a603c80e884630ddc286838b03760afa0fac11b0971023e03284ac80df01941d88231011e134c0fa806e80a30e341a68050808f0734057804684ff0a1c13f82e88a1f0ad4157450d83c60ddc1b8838b06da092c12380bb03f601740da814105120b12285c2550a13074c0f4428b83aa074c2484277820609dc145450783aa0b340f444bb826e12ea1dcc3b9064d021e10e8099010d137e10c836d04ae030c26f4505825a010a0e0c283038112d611c84b50709140e18f80408a030e6419e431783c606ba024c13500910be618b82f887330d4c1a481db0731130623880c5082509f613e84c088b704bc22d44ff83ae015227ec12d07ef04ac1fb417385da05ca24fc02900d90c8626a849f064113ee14f81d506c913e616b81e8849b02ec0fd824c89ef04b416782aa89eb029415784ab046d06f610c81d3037913ce04b812d008913c60388030827b007c09e44ef864a092a129c1ef04a50ad61a881e8855f00640528040827b073c09e41c1855e070415a4109802e04240b841f983c6016a0c9c01b025e010a05ac19303f1009601280b5009913b605180408197029c06544eb863209bc11f81c705590ed605e83b506e113a61a6837889cf0d4402044e58032010a1adc34906b5138e148817089c3077c0d844cb839e132a26fc24903f606ba252c14500a901de0f181b100ee06ba098c01f02610cb60ee84a482e705cc17b4305860a06541964193832602421bec1e501b20162187c37d061d04f609e804889bb1324120834d070902160428030826304c402442b183960ac2251c29f09450476088811c89b7088c1ca44bd83b20d920a6c14d0979081e10380e88993095c2644367815a019404842e386ce0b8a261c0c1043e021a06bc0d7098501a60f78068863701ec0b8424183b6030c02841f383960c6c0f98240835306a41a144d9852206ca26bc129008513560ed80c500a9134e03682f500dd034606881e500b11346137823e82c701b403782f502c508ce18c82b2830b08cc0c28090899f076c26743b381360eca267c0c500a113360e7801f099704e4024415d8266046c16e815c862b0c5417442e783960c64156416f850205ba0b4c2e702d1132610c823680fb020c03e42538432094a25ac3470081061e0c8818680e701cc00b43b5869201421d9c061010d094e12982368763029c0fc415f8236057a1d7c1e302820172077c0ef002d0ea61a9821d0752021a1d6c1ef046d02261a9821d01120ea60078364874f01fc25a43a583c601721d1c0430002014a1ccc0c50642002e005805085870a7c0a282c286d7078c02c436980420e8a190c03d0641022e01e808a811300f40444087807a021a02ac03b00a9014601d8050808300e4020404580720112152c1e705490a3e0f0828e86cf0dac1b34363875a0d8a1a6c369069906f61d881bc870f0ed41d2437d876a0eca1bdc3a906f90d961d7836486df0ebc1cc436d875e0e1a171c3a705c507ae1bd81ea837b0dbc0de436586da06f20b4c36502d10d8e1b18168840307b410042e5826e0b920a5c1e30295047e00a811f0121044e01181128983089c26044c7804612b21cfc07f004200c21c5c38b073d131619282c282030c0c09240b3839a02cc02340fb8202004c07d44c381aa05c2260c22505d1047608e817086ab0ec41aa42f985f20cea0f8c1f105d10cfe1d8833e897f11f418584848337066c24244bd829e05c225dc0f102490d861b48360874b0e94171408580e202121c9c39307620dca034c07900d10a960a882a48973007c019435986d20d6225bc1a502e20bec19d44b5804200d2023c01f008d0e760e38126868f0da41a34357873a0d5a1c0c3b107010a9615282c689670a940e444b18446093a257c065011d05fe0bf82a5024d12b60788016822f045c01a44a981e2049a24cc26907e50f5e1348452834b06840d28170851f0a3c0d8435f87160d7a1eac26704b2098424c43a3823a020401a4395839612a20bdc0390032027c0204085806600c40bd8084871f0334067817086bb0e2c1ca420180ea08021a8c34706d20de2190c21f018a021a18fc35306790bc61c383af06e105be13e82e881c30bc418e40df81be05bc07042ff85e60c72173c3a3071d060617f818085cb0a8c078812084170f5c10583d483530e741a8408f8452023a0d3c32105ca0c7a0b5c1a902d6069a065c0cb03f3019404741a38346067c0b841f783ee0b9c0fc410782ae0cfc1d8835c80ef016402d8033006201dc0cb817b020d12ae1a18383873a0e0a254c2a30391129e09c82b0894b051402940438072010a029c03b00a5052e0a5805a89470b3c1544113822600ca250c11900650d261d7834880fb01f40b84353875e0d4a24fc35507620d2a24ec39507160d12083c10702e1126e0ca8305030d) (q (ReplayFast.packedGroup 6 0x3e616782ae80e70764162403b80760d92038c3310695016625d821501fd00be02c802300e201cc07c802e838304dc0e040c183c2144a05ec0c10836115405e844281830adc20780c108190a06140825f08f10c461888315066903fe078813701fd091e1338476833707ec123416b833605ac13a83da872704a4043438d8036025c020437d80420ac212bc4ed04ae0cf219dc259010d02a6094846c8027073c09c80130152012a009c1cf00250ade06182b68563019400b42a1825a11b2141c2830561023e011808e83930a840e440cb885210ec065846281c701cc07141bd837a1432194c41d01a2123a188c3110669033e13280a309e1015e0678056845b0b6425741018252006c16c8263010d004e09c82a3002604020e4c22d0391066e0cd846c863f10440a5845c861f11fc1be841682e7086c0b942ff839e0a8c25342f785aa099c043405f80be0e4c180422b81fa11220b7c22b02dd0b9e16d82e685db097422c42eb86220c520dbc50f036e13d215dc4e905d90ae62738252847b08a411e412b8256117a02ac0c300a9060e194816e8123060c048417785d605dc18782f68027004c265425383aa094a15bc0c50871026e216809b07f9096e18f825a845f032c21e421586060bfa106c1ed07f9041e132833a805b0b3c096802d028a00040834009859e00240fc420b8416083410a83e281b308bc0f280d88497074c21940558432075c01d8265057606f415c82b700aa0e34125433b83ae0cec0f4439784c2021e0eb808687230dac16d8390856b0ad41ad43518a0a0d4427c439184fa135a04dc09b087d0d961a4829f06ca003419642c5864a131416281bb0512091c0fd81b2856704b42518391072e0d241a3832d00021412095c12b08d9040608082b28127060c0a4809287730a8c0e781c884670b6c119430183aa0b442574031806200cc088807c8313075c0ea83ec80a7086412a84b4805b05140ee8052801307541c8836f072e0d841a4814505860cb402a815902ae06240048245005a0c041dc42af83aa0d240a282c3065a01540ac815705fa06240048245005a0ee2140c44f04aa11320d4c0a507e60a041f740a5814a10bc04f8452814b028c212406b8032029415781a900d50eae12f84528713121412e847e869712fc24042f385ae0b3423a42e9890204b41fe4109843e0422037c07f00dd0aee061821903ae09941a583730712015415d82e8814306bc0ff80a1075d0bb6061839c82cb0bcc0b24105820a054a0b9c2ed02e60c3e18783aa82470a8c09141e789f6079a074c0c301d10fde03a809d0a0105e60bc8170878f0904274850886d7072c1b542c383ba0b0a05ac065016908c60ec8230817307dc05c83c6875b09841d643e984b211fa0edc1db00760d241b2800d0481033616680cc81b70a7c0ec84bc8143036c0c184ea80d30284034433b86e60cec1b843b3853e13da1cec1dd09490e6621581ef08dd0e3e260843c802300440194385802600ca18fc45b09010c4e1ff81ef07dd096e24083f707f5014e189805280df008403740e984b603a20c3c2af014a061a0e2c1c5014613741c28001068e13b2084c01907660c7c084436b8632134219dc3550692002a127c26703d1036606c824e866f0b4c0ea81e883db11b4094845e80e301c402c4075813a0102033c1ed00ea019a185c1e3036107361b98371067e0d241d14093873a024a098c1cd0261079e1b88506825f04bc0c9849d03cd0026004800d09f5025e04b843e85970cec19b82fb065605c2140c0a107fd09f6140827c84d7079426d415184be0542129c26b05a207a20c3c4ab04a5054610f80c1012e00e40ec81510082003c19e833f06da061c1b9824b056e1422155c27507d10aa6097845e803b0a941f7801d07f10a9600d80190851021e15a8042801702f40058086824302741cc410182020482053c133056501b603280a700d90a160ee821f018a13ba02fc30b00bd081e1ae81f88407051c0a4851080bf0b2c02f40ef81de05c20fcc29f059a0aaa0f3c29f059a0aa20c7c28505e603ea084c09b0081020e041802301a204220b0c203040d054604b8503024b025c261411d856e091a083c1070a0903360ea80cc822f0d441ad410b80461282066c29f058102ee0fd80bb05e100de0f181b106d60a4406780cd023a00da084c1e303f20dac067838f0212042c10081b48107008c04181168117063c197405d83ce0544152812500b9017e14f82aa802b005402f808a810302040b0447984ca11e2024c01f039a01220b0c161093d035e06b83b0875f0da427181b082ff02ec1d7408b82fe022a026c1cd009913ae11784ea8a2706bc10084c680b7007c02d805886cf08a41b34425814a1092288c11b006f01f401b41c5814613220dfc1bf0389061e0e9821f06c9049605d83230495048609281870241142612f85088a1b0dcc28544f1856a0102275c0650125137e1b78370898b076426242bd864a0f4a0dcc1b9057901be053806e811300f404443a9807a0ea21d1c1d70745135e0e584ea85870b3c16144ad84da12b222dc12d08b507ae0d581ea81fb04dc07e4025839a009225dc2a3097507160e282b289a7077c26d423f845202ac11f44bd859e0b02178c21904910aee15d824a857b086412a82b9057a142c178824a895f098c0f4423784ca08da1d8c0ad095d) (ReplayFast.packedGroup 6 0x12413682d7005e034404183ff07d6088c0ef84ad051e06c420284b9052205141f2807d04260f62041c049005e01b4068808300c3088c0ef84ad04da06bc0d881ff03fa0a441468060810710bc20c8029068a0cf41af838b069200ac147848a80c3069425b82f9050d00be036804900c2125411a817503ee09b4017808280c301b402480d100c2101c16b812d086e108400c8396810709841f3406d80da11b2040c4070842055c037c28f092d01b6242804904da120416b807f01050186024826d05ae09841e74031806600c40d8832b03420a5c19c4059835e06c40ff81fd051a0a440d282eb05950126001801300920fec0248003051e0164203840508020e4404a80b101560fbc1f88061006e02141f5405980920a3c20282d3073e07dc18983cc809300dc00180490396016423b826f063208fc1c880b108e20e3c21e81090855016623f8003051e012424182d3051e0a2c12c824b056a0dcc19f805900da02540588041003210b202cc05908d101b618c836b038e117a024c06d08e211bc20981870856008403f80350232044422e801b00920fdc21e404980fe0084024406d80060a3c03684870516124413082d301fa02ba036c003051e074c036825900de10d40c3848a80db074c12c806d00df0b4c15a80fd08bd01b603f8021083e122c08c803508ce04441ad833d02421114024c06f00da03240638178808f0a3c23a400388da000c240402f85a6049200ac35f07160d240154003800600540248046805304b42724015808e11fc0e9800305d20054014802f04b213e41b9833f07fa0116022809708a100be174802303a608a412c84f906e60cfc01780ad0762019405a80d5010203ba017c3fd09ca10b2014c01505d2011c16b847f00060594078802904b20ff40e984f906e20d241b9833f06a2139400084270482102a00ac2e9008e0b5c001847f005e0ba4060825903a613e41b8834906e60d5419f84c701360fac1f884d5043e03140a08145002a101204dc0450136008c071c07f0231030617482d7079608a405582e905ae074c08f82590182101c13783ce818313e41b8834906e60cfc011835109ca0004158840b01820cb421a4047808e01dc07140478006038c05982d702ca038c023800282cb037c05e83c881c70b5c071402980520ec206dc25f01b5038e09f84fd079500a61148029015a02d40714119823200d2001c00309010496147849281b70aec19b408f80020cb2001c00308f9017603b8416800711fc16b800300ba086412a83bf077a079c046c077051e107a02ec47f04320b5c285837103a600ec0544005834e0f42001c2d708fe074c00183ff0432142c1b8800507d600ec1478404800b0b5c1ff850b06e20db410c825503a6078c02e8405035e036c185400385ae11fc0e981d1000600140b28460800b0b5c0e98255056a117a001c12d05ae074c0018005005e1064263825904960d441b8800100320d2421784cf00ca1102002c2d703a6114c1d5850906a20dcc002801906aa0494217808f0881000e096803905ae074c12a82190a160c841a880070006079c14e816d0906078420b81cd02820b1c26384a90966023424d416d805e11420b4c1690075036e14481fb01b5000e0018007037905a616182450739059612c82b481770c5c05d83a481b707641b6836f049205fc06d4083879e084c1e2402f83c6020c01783ca82af00b40878145025a0acc13c8299051203341cd83a1067e0d341d1415384c205140cb400986ee00241b840f9828a033203bc01f00ed0026004835f071603e2081c34507160d7c19e841b01f21242015c12d059e0a7c0a281dd056600b419682c3073a055c160810304ee00ac0c58168815f100423882b508c5022e045847e809702bc0e5804a826f0a3c22b408b80ae022c16c81368117022c02b8137866209d412e83ce8117022c14782d1080a04f423a40e183c60c940e9825d02a5022e070813703a60974147814b08ea0c940f4837103c6022a0a9c3710117022c118836d02820a241d2824d0369038616880e1026f04dc0a980a903a6097402b828f08a207a41b98371067e0db40bd8417064a0cc4142843f085a0d9c18282aa82a70b44054413780ae0cc413980a904ba0b441e740e1851e052c23a40538146014c12b8307037d015e02b847e8117078c168825d03b20c941bb837104620e2c1b68289098a06d40dd819a80af02a40458331051e0384197819900ad02a614784828117004c054840101160cc402c80a9051e04dc23881d505a20cc42318389056904de23d846b0812108c16c810584ce0452054c33100b2022c1478105026e02a409dc25d03a60b4415a83fc8153022c1fd8137051e022c1988059020a0974209801b05a202a40434137851e022c1988059020a117420881d305a209740f4807386e20db41bb838b028a01ca082c1d304ba119c082825d08ea0b64202811580360e4a082c41507da0b6415a40fb88ea101420f848b0202119a045c47f051e120c168832501160f4a070c2d10579022e198808b0332057a02cc115051e070425d813705ca0644082815302da0a0c25d830301f6038402c40fb89760c0c09b80e102ca03ea02cc02900b1045608a813b0505045608a81c10276063c25d83030639071e0e581c7044e089413f82ac825705540954177866605da07fc1cb0465))) (q (q (ReplayFast.packedGroup 6 0x9e0aa8026800302a40018001004a00ac1858291005a00641348032806f07fc02640338006009409682d703aa0c8428382b506e610a4230833f06d213cc06b843a8033075400c8060805b055400282d708920d6c0f1828f068a0cfc1a381b1035e115c1ae838b06e60a240fd81d5053e0ecc09780cd057e0cdc01b824b05de0bf413d814306460c9c128820908aa0edc06c83870872088403181ea8057042c0aa8005081e104408b802a804b00940a5846c804b0094000811308250096000831f000600940c9833f06e600ac0a582690a0e011a015c269051e141c20f402580020044002814b082d0046225814b081d00060858000801305141ce80e702b100060048155000a000c008800100361124134802d00b6118a008c155000a075c2828351068a0cf4134835f07160d2401581368013042c00480050006112c22e845b00360a3c17980328013000c0088025008600240c9833f06e60a3c134805c8013118c004825f059a00ea021c04303260cfc1b9828f07d2017628384828087046c231844900120e9c16682a50675004600180250086004202dc1d70002006c15280090026141c1da843a8087010c00d845e808709a41478087059a120a008c025000611440ef81b105220a24147811b03ae00fc1d3851100220e14152819d01a60524021809302be0d14164838b010e094407680b709620c8c0ca8127053a0afc24140258552000e1fe800300b9002614784668007002402f8003004a016a013c00508a1009614781d7004e097c0f4848303ae0094236402783ae0014225802708ad016e004847e803f0a440a3810c802f098412c84868013017c00b800500da00240f2805b07f900260028261048611b4004806703be0a3c0d8828900de02342838371061e007c206406f83ae13e41bb838b01f2120a033c40f03be0a3c0eb81b108ae13e4144806680130fac08581d7051e13f427c8009080901b600283ff08de0f5c0ef828f00ee06c424584190512141c033c4df01f1017e0fa83fc802f0a3c02f806707fa120c03681df002e06ba036c1df00ee06c4144846d0256114420b82cd03aa051407c83a107160d841a6837702b20e7407384f880cf04c41fe405f81660ff2011c34306ae0cf41b680a3018607140b080228013017c004404d875e03740a783a4807b098413483f4803f026400f4027849600961bb837107160d240b4401f83aa0a7c01e801f017e0ea200bc027026a03c400b8025009a019a030c26906a101661b68219023a0d8a02bc1cb005d01260ef81cf03920bfc0b783b880770f1c0008086806f0b54127403384d2021a017c31905be00ba018c25305a20382016c243078e000e16482d5000500761a480c3005a0072017c2a3014d00b60dc84fe805309540e9833d06da02ea011c1d304aa0bc200fc29f043a075428381e706e60dc40d681ab0702022411c8181061a0c24171401d8432076a00ac1330245004e0ef80a0800b11b40858037002602cc002828f002a0fe4202801d09a60b6c200813b080d007614780130166005420283eb028a0014170848104b60cc400480b303120b240f4825b027e092c10884010446077c25681b1052612e41ef4015851e004c00280b3003e134c14582db0592083400a801d00860cfc1b9838903d1007e0028013051e0b84059825b090204fc20b833101660b2400a801d0086021c00f822303be12b40d781b103fe0a4c14a829102e2069403e817d02ce0bd4105401f867a0d241a2838b06ba075c00f803b03f20b0c1ce82450205007e12c8490802b0e9c00a829509c10056010807f01620da41d38163052a08040d940138026007c265801500ba004a00ac013003e00141648481051e00cc14a81b103be120c23e802308fd004e01b8005059200541ff8419051e004c16d80fd00b21232009c48b0902004c0168029021e0e9c2174015802a0ff2011c1d70a16086401d8370802b105c00a80fd000a0b24147801505b6008c234806d07aa0452011c1d704c608b407d8073006100560eb828f000a0b24240812d002a008c00c81530869008e0968396802b0b24010807f074e04640878295005a119c08a82550362077c2484013868a005419e4005800a00bc02b81df09b60014009800501fa008c1fd802f00460a3c02482d108e90126011802f0662001402b8247051e11d4237845d03aa018400d84f1085602741174023800a00bc02b81df09b60014009802f000a015c14780fd00460ff4068804905b2090c0188059820a1182018c1d505b2098c08083010a1e0dcc1b880cb067e0d2404780748047034407d840500460b64245806101c610d2002c46d005e00c416c80b3066201c40024031806211cc085802f00620fec22e845b00360bdc01b84128063042c018802f08060b64232801b04ce0ad41c981d30651012616c8411083e099c0ea82b480630ff414780370906055c20b402f806211dc01780b3073e07dc246843703de0f34169806e80630124136802f003e077c018402f809200bc02c806d880e0a3c0ef84db01a2108423b806d05a6125a036c48d01fa098408a846880b3012401781df04da0162017c02f08e600bc036804907f611dc14781df04da10ac0d781b103fe0a440d282cb060e0a842728345040e11d2030c1ef04c206da017c049005e020424480610929020602480d10102) (ReplayFast.packedGroup 5 0x8ec10b817300d50046004800b0296001400681d5000600042298011004a098415a822a80130054009800b001a000415180fd0012006c0a881e300620e54114827d05ce111a004c0130486003400a800b00060c7c16981e30011004e00a800b0002005c135800b029600340ea847104d2004a00bc00b000209ac07e8462802b002c0a58005001a07540018001002200940f182a304d603f41ca8455089209f415a82e705d9004e16982b4801f078c01b81ae801b000426683fc8017000c20b40098296001400084630a120e541b9822903da0cfc022400781ca09941eb4003821602a4003801901ca002400182d300160a0413883bb08de0154238400b801a006400780a30012075c00182d3000e039401f845d003613b419e834906a6002c21e8013073202e2007c00900060b4c003846e801b000c16980070592000402483fa800f003c0068009000e046c0008003059204cc00f80170066052400a818d02b5005e00c801b01ca09c400b8003059200040fb80a500820d0c1ab801d00a610c403c81ef00d60f7407b83e0803b121c074842e800f003c006800900060064230846300aa008c00384ec801f000c168802709090036000813d00320394004803d00060b4402783ff080e046c01382710802030c02a801d000e003400783c3069e0dfc028806901be07ec10283ef035e136426480650066070c04a80908013000c169846d0002072c00182d1005e1212001c0a90056000c010801903ae117c00d8009019e11ba015c001099a000c01a4009822a0d6c0948345067a0d7c1a4800880070064001802b04d2006c01081ed010d000e0108019009e000c0168269000203941518139009603fc05e80df02d500b61fd80db080100ae01080190002117406d84d308c5009e08d801f000204cc16e802b0059008600c828f004e119c000828f027a10140eb801b019e122c1348020804f009c00c81d708be006c067847d003209a400d801903ae00860f484f106e60cfc04f8001039600bc04a80e5000609d4216802100020e3411482b100ca061411e81f301ea07c2013c001027a0b7401a8027080e134c04540358032039424c81d700020a9c1ff81e9020e0dcc1b8837506f20fc41c0801d06f60d6420081df002606bc18981a907de07ec11d823700f2086c0758177042d0096147802508ad00ce0108369063600d2016c11b0002077c0d781b103fe07f414681a302e20bec14d81830621007e079801e8057067c0a4815a8033114400280190001009e02b8000804b0b4c225401984060572001c4d3000312040128003000202a401382690032141c1b9833f09e610b4078837d087d)) (q (ReplayFast.packedGroup 2 0x3f423081ed0641000e00680110012002c0a5846f0146001c18b81fb000a00e40ea8003000203f418f801b019e13b419e83430706004c007836908e209c426480590052083c0a6807b0781004e004800b029611bc008800d003613b41a1838306820dec05182b9000e0c5c0fd8001054e10ac1cc83ad00f2) (ReplayFast.packedGroup 0 0x51e120c0058009029600340ea80010022001c00182d3056a))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10836 : (runProg 5 (evenMask 217) (s10836,get4 s10836 0) p10836).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h8 h30 h34 h36 h38 h44 h72 h85 h94 h98 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6493 u30 30) u34 34) u94 94) u98 98)
  have u89 := (R (R (R (R Z6494 u30 30) u34 34) u94 94) u98 98)
  have u59 := (R (R (R (R Z6495 u30 30) u34 34) u94 94) u98 98)
  have u123 := (R (R (R (R Z6496 u30 30) u34 34) u94 94) u98 98)
  have u40 := (R (R (R (R (R Z7689 u30 30) u34 34) u94 94) u98 98) u104 104)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u35 := (R u44 (R u40 (R u36 Z1823 36) 40) 44)
  have u52 := (R u44 (R u40 (R u36 Z1835 36) 40) 44)
  have u4 := (R u44 (R u40 (R u36 Z1836 36) 40) 44)
  have u68 := (R (R (R (R (R Z6829 u4 4) u30 30) u34 34) u94 94) u98 98)
  have u99 := (R (R (R (R (R Z7688 u30 30) u34 34) u35 35) u94 94) u98 98)
  have u116 := (R (R (R (R (R Z7693 u30 30) u34 34) u52 52) u94 94) u98 98)
  have u67 := (R u99 (R u68 (R u65 Z118 65) 68) 99)
  have u97 := (R u101 (R u99 (R u65 Z1698 65) 99) 101)
  have good : Claims4 f s10836 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z2219 u108 108) u123 123),(R (R Z6996 u34 34) u98 98),(R u1 Z3 1)⟩,⟨(R u68 Z605 68),(R u116 Z2578 116),(R (R (R (R Z7694 u30 30) u34 34) u94 94) u98 98),(R u68 Z605 68)⟩,⟨Z935,(R u57 Z3117 57),Z935,Z935⟩,⟨(R (R (R Z1469 u21 21) u25 25) u30 30),Z3743,(R (R (R Z1469 u21 21) u25 25) u30 30),(R (R (R Z1469 u21 21) u25 25) u30 30)⟩⟩,⟨⟨(R u68 (R u65 Z63 65) 68),(R u37 Z2294 37),(R (R Z7136 u34 34) u98 98),(R u68 (R u65 Z63 65) 68)⟩,⟨Z684,(R u101 Z2734 101),Z684,Z684⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z3210 u94 94),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨Z1642,Z3825,Z1642,Z1642⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z2380,(R (R Z7356 u34 34) u98 98),(R (R Z269 u8 8) u38 38)⟩,⟨Z728,Z2829,Z728,Z728⟩,⟨Z1148,Z3375,Z1148,Z1148⟩,⟨(R u101 Z1892 101),Z4095,(R u101 Z1892 101),(R u101 Z1892 101)⟩⟩,⟨⟨(R u1 Z411 1),(R u44 (R u40 Z2446 40) 44),(R (R Z7525 u34 34) u98 98),(R u1 Z411 1)⟩,⟨Z774,(R Z2909 u104 104),Z774,Z774⟩,⟨Z1347,Z3551,Z1347,Z1347⟩,⟨(R u101 (R u99 Z1996 99) 101),Z5474,(R u101 (R u99 Z1996 99) 101),(R u101 (R u99 Z1996 99) 101)⟩⟩⟩,⟨⟨⟨(R u1 Z8 1),(R u44 (R u36 Z2234 36) 44),Z7029,(R u1 Z8 1)⟩,⟨Z643,Z2594,(R (R Z7756 u34 34) u98 98),Z643⟩,⟨(R u91 Z973 91),Z3166,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u27 Z1560 27),Z3752,(R u27 Z1560 27),(R u27 Z1560 27)⟩⟩,⟨⟨(R u65 Z69 65),(R u101 Z2311 101),(R (R Z7205 u34 34) u98 98),(R u65 Z69 65)⟩,⟨Z699,(R Z2776 u38 38),Z699,Z699⟩,⟨Z1107,Z3240,Z1107,Z1107⟩,⟨(R Z1658 u94 94),Z3854,(R Z1658 u94 94),(R Z1658 u94 94)⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z2404,(R (R Z7401 u34 34) u98 98),(R (R Z296 u69 69) u72 72)⟩,⟨Z753,Z2859,Z753,Z753⟩,⟨(R u85 Z1176 85),Z3382,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u101 (R (R Z1904 u69 69) u97 97) 101),(R (R Z4780 u8 8) u72 72),(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u101 (R (R Z1904 u69 69) u97 97) 101)⟩⟩,⟨⟨Z481,(R u44 (R u40 Z2453 40) 44),(R (R Z7530 u34 34) u98 98),Z481⟩,⟨(R Z799 u8 8),(R (R u121 (R Z2945 u89 89) 121) u123 123),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z3613,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R u40 (R (R Z2035 u8 8) u38 38) 40),Z5849,(R u40 (R (R Z2035 u8 8) u38 38) 40),(R u40 (R (R Z2035 u8 8) u38 38) 40)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u44 (R u36 Z2240 36) 44),(R (R Z7085 u34 34) u98 98),(R u65 Z21 65)⟩,⟨(R Z669 u69 69),(R u116 (R u99 Z2630 99) 116),(R (R Z7761 u34 34) u98 98),(R Z669 u69 69)⟩,⟨(R u116 (R u68 Z1025 68) 116),Z3186,(R u116 (R u68 Z1025 68) 116),(R u116 (R u68 Z1025 68) 116)⟩,⟨(R u91 Z1590 91),Z3810,(R u91 Z1590 91),(R u91 Z1590 91)⟩⟩,⟨⟨(R (R (R u68 (R Z189 u67 67) 68) u72 72) u100 100),(R u101 Z2320 101),(R (R Z7252 u34 34) u98 98),(R (R (R u68 (R Z189 u67 67) 68) u72 72) u100 100)⟩,⟨Z710,Z2802,Z710,Z710⟩,⟨(R u85 Z1124 85),Z3264,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u100 100),Z3868,(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u100 100),(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u100 100)⟩⟩,⟨⟨(R Z322 u8 8),Z2435,(R (R (R (R Z7434 u30 30) u34 34) u94 94) u98 98),(R Z322 u8 8)⟩,⟨Z759,(R u40 Z2867 40),Z759,Z759⟩,⟨(R u85 Z1190 85),Z3417,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R (R Z1957 u98 98) u104 104),(R (R Z4899 u8 8) u72 72),(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z2483 u104 104) u108 108),(R (R Z7647 u34 34) u98 98),(R u91 Z544 91)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u121 Z2977 121),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z3689,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨Z2150,(R (R Z6922 u34 34) u98 98),Z2150,Z2150⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u37 Z2278 37),(R (R Z7131 u34 34) u98 98),(R u1 Z40 1)⟩,⟨Z675,(R u116 (R Z2696 u100 100) 116),Z7836,Z675⟩,⟨(R u116 (R u68 Z1031 68) 116),Z3198,(R u116 (R u68 Z1031 68) 116),(R u116 (R u68 Z1031 68) 116)⟩,⟨(R u91 Z1597 91),Z3818,(R u91 Z1597 91),(R u91 Z1597 91)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),(R Z2353 u38 38),(R (R Z7297 u34 34) u98 98),(R u37 (R u1 Z201 1) 37)⟩,⟨(R Z723 u94 94),Z2810,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u85 Z1131 85),Z3315,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u37 Z1880 37),Z3883,(R u37 Z1880 37),(R u37 Z1880 37)⟩⟩,⟨⟨(R (R (R Z348 u67 67) u69 69) u72 72),(R u44 (R u40 Z2440 40) 44),(R (R Z7452 u34 34) u98 98),(R (R (R Z348 u67 67) u69 69) u72 72)⟩,⟨Z765,(R u40 Z2879 40),Z765,Z765⟩,⟨(R Z1225 u8 8),Z3475,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u37 Z1972 37),Z4975,(R u37 Z1972 37),(R u37 Z1972 37)⟩⟩,⟨⟨(R u44 Z578 44),Z2541,Z7673,(R u44 Z578 44)⟩,⟨Z910,(R u116 Z3089 116),Z910,Z910⟩,⟨(R u91 Z1422 91),Z3696,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R Z2169 u98 98) u108 108),(R (R Z6949 u34 34) u98 98),(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z4 1),(R u44 Z2224 44),(R (R Z6998 u34 34) u98 98),(R u1 Z4 1)⟩,⟨(R u68 Z608 68),(R u116 Z2580 116),(R (R (R (R Z7695 u30 30) u34 34) u94 94) u98 98),(R u68 Z608 68)⟩,⟨(R u27 Z945 27),(R u121 Z3138 121),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u85 Z1487 85),Z3746,(R u85 Z1487 85),(R u85 Z1487 85)⟩⟩,⟨⟨(R u68 (R u65 Z64 65) 68),(R u101 Z2304 101),Z7165,(R u68 (R u65 Z64 65) 68)⟩,⟨Z686,(R u101 (R u85 Z2736 85) 101),Z686,Z686⟩,⟨(R u85 (R Z1092 u69 69) 85),Z3211,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z1650,Z3830,Z1650,Z1650⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z2382,(R (R Z7357 u34 34) u98 98),(R (R Z270 u8 8) u38 38)⟩,⟨Z733,Z2830,Z733,Z733⟩,⟨Z1157,Z3376,Z1157,Z1157⟩,⟨(R u101 Z1895 101),Z4227,(R u101 Z1895 101),(R u101 Z1895 101)⟩⟩,⟨⟨(R u1 Z424 1),(R u40 Z2449 40),(R (R Z7526 u34 34) u98 98),(R u1 Z424 1)⟩,⟨Z775,(R (R u57 (R Z2929 u25 25) 57) u59 59),Z775,Z775⟩,⟨(R (R Z1355 u89 89) u94 94),Z3575,(R (R Z1355 u89 89) u94 94),(R (R Z1355 u89 89) u94 94)⟩,⟨(R u101 (R u99 Z1997 99) 101),Z5478,(R u101 (R u99 Z1997 99) 101),(R u101 (R u99 Z1997 99) 101)⟩⟩⟩,⟨⟨⟨(R u1 Z9 1),(R u44 Z2235 44),(R (R Z7043 u34 34) u98 98),(R u1 Z9 1)⟩,⟨Z644,(R (R (R Z2618 u35 35) u52 52) u59 59),(R (R Z7757 u34 34) u98 98),Z644⟩,⟨(R u91 Z980 91),Z3172,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u27 Z1572 27),Z3756,(R u27 Z1572 27),(R u27 Z1572 27)⟩⟩,⟨⟨(R u1 Z99 1),(R u101 Z2313 101),(R (R Z7228 u34 34) u98 98),(R u1 Z99 1)⟩,⟨Z701,(R Z2777 u38 38),Z701,Z701⟩,⟨Z1108,Z3247,Z1108,Z1108⟩,⟨(R u37 (R u1 Z1677 1) 37),Z3859,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z2406,(R (R Z7424 u34 34) u98 98),(R (R Z297 u69 69) u72 72)⟩,⟨Z754,Z2861,Z754,Z754⟩,⟨(R u85 Z1177 85),Z3384,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u101 Z1939 101),(R (R Z4809 u8 8) u72 72),(R u101 Z1939 101),(R u101 Z1939 101)⟩⟩,⟨⟨Z485,(R u40 Z2455 40),Z7559,Z485⟩,⟨(R Z803 u8 8),(R u57 Z2947 57),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u91 Z1379 91),Z3620,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2086,(R (R Z6891 u34 34) u98 98),Z2086,Z2086⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u44 (R u36 Z2241 36) 44),(R (R Z7108 u34 34) u98 98),(R u65 Z22 65)⟩,⟨(R Z670 u69 69),(R u116 Z2678 116),(R (R Z7766 u34 34) u98 98),(R Z670 u69 69)⟩,⟨(R u68 Z1027 68),Z3187,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u91 Z1591 91),Z3811,(R u91 Z1591 91),(R u91 Z1591 91)⟩⟩,⟨⟨(R (R (R u68 (R Z190 u67 67) 68) u72 72) u100 100),(R u101 Z2322 101),(R (R Z7254 u34 34) u98 98),(R (R (R u68 (R Z190 u67 67) 68) u72 72) u100 100)⟩,⟨Z712,Z2803,Z712,Z712⟩,⟨(R u85 Z1125 85),Z3277,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u100 100),Z3874,(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u100 100),(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u100 100)⟩⟩,⟨⟨(R Z323 u8 8),(R u44 Z2436 44),(R (R Z7447 u34 34) u98 98),(R Z323 u8 8)⟩,⟨Z760,(R u40 Z2869 40),Z760,Z760⟩,⟨Z1199,Z3441,Z1199,Z1199⟩,⟨(R u40 (R u37 Z1960 37) 40),(R (R Z4900 u8 8) u72 72),(R u40 (R u37 Z1960 37) 40),(R u40 (R u37 Z1960 37) 40)⟩⟩,⟨⟨(R u91 Z550 91),(R Z2485 u104 104),(R (R Z7649 u34 34) u98 98),(R u91 Z550 91)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u121 Z2979 121),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u27 Z1398 27),Z3690,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2162,(R (R Z6936 u34 34) u98 98),Z2162,Z2162⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u37 Z2284 37),(R (R Z7132 u34 34) u98 98),(R u1 Z41 1)⟩,⟨Z676,(R u116 (R Z2699 u100 100) 116),Z676,Z676⟩,⟨(R u116 (R u68 Z1034 68) 116),Z3201,(R u116 (R u68 Z1034 68) 116),(R u116 (R u68 Z1034 68) 116)⟩,⟨Z1626,Z3820,Z1626,Z1626⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R Z2355 u38 38),(R (R Z7310 u34 34) u98 98),(R u37 (R u1 Z207 1) 37)⟩,⟨Z724,Z2815,Z724,Z724⟩,⟨Z1134,Z3316,Z1134,Z1134⟩,⟨(R u37 Z1885 37),(R (R Z4023 u8 8) u72 72),(R u37 Z1885 37),(R u37 Z1885 37)⟩⟩,⟨⟨(R (R (R Z349 u67 67) u69 69) u72 72),(R u44 Z2442 44),(R (R Z7501 u30 30) u94 94),(R (R (R Z349 u67 67) u69 69) u72 72)⟩,⟨Z766,(R u116 Z2896 116),Z766,Z766⟩,⟨Z1249,Z3545,Z1249,Z1249⟩,⟨(R u37 Z1973 37),Z5261,(R u37 Z1973 37),(R u37 Z1973 37)⟩⟩,⟨⟨(R u68 Z593 68),Z2548,Z7680,(R u68 Z593 68)⟩,⟨Z931,(R u116 Z3096 116),Z931,Z931⟩,⟨(R u91 Z1428 91),Z3706,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2170,(R (R Z6972 u34 34) u98 98),Z2170,Z2170⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u44 (R u36 Z2225 36) 44),(R (R Z6999 u34 34) u98 98),(R u1 Z5 1)⟩,⟨(R Z614 u108 108),(R u116 Z2582 116),(R (R (R (R Z7696 u30 30) u34 34) u94 94) u98 98),(R Z614 u108 108)⟩,⟨(R u91 Z967 91),(R u121 Z3144 121),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u85 Z1493 85),Z3749,(R u85 Z1493 85),(R u85 Z1493 85)⟩⟩,⟨⟨(R u65 Z66 65),(R u101 Z2307 101),(R (R Z7191 u30 30) u94 94),(R u65 Z66 65)⟩,⟨Z689,(R u101 (R u85 Z2742 85) 101),Z689,Z689⟩,⟨(R u85 (R Z1093 u69 69) 85),Z3219,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨Z1651,Z3835,Z1651,Z1651⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z2398,(R (R Z7360 u34 34) u98 98),(R (R Z271 u8 8) u38 38)⟩,⟨Z739,Z2831,Z739,Z739⟩,⟨Z1158,Z3378,Z1158,Z1158⟩,⟨(R u101 Z1896 101),(R (R Z4747 u8 8) u72 72),(R u101 Z1896 101),(R u101 Z1896 101)⟩⟩,⟨⟨(R u65 Z437 65),(R u40 Z2450 40),(R (R Z7528 u34 34) u98 98),(R u65 Z437 65)⟩,⟨Z777,(R u121 Z2931 121),Z777,Z777⟩,⟨(R (R Z1356 u89 89) u94 94),Z3577,(R (R Z1356 u89 89) u94 94),(R (R Z1356 u89 89) u94 94)⟩,⟨(R u101 Z1999 101),Z5568,(R u101 Z1999 101),(R u101 Z1999 101)⟩⟩⟩,⟨⟨⟨(R u1 Z11 1),(R u44 Z2236 44),(R (R Z7058 u34 34) u98 98),(R u1 Z11 1)⟩,⟨Z663,(R u116 (R u99 Z2623 99) 116),(R (R Z7758 u34 34) u98 98),Z663⟩,⟨(R Z985 u67 67),Z3175,(R Z985 u67 67),(R Z985 u67 67)⟩,⟨(R u91 Z1580 91),Z3757,(R u91 Z1580 91),(R u91 Z1580 91)⟩⟩,⟨⟨(R u1 Z100 1),(R u101 Z2316 101),(R (R (R (R Z7238 u30 30) u34 34) u94 94) u98 98),(R u1 Z100 1)⟩,⟨Z704,Z2800,Z704,Z704⟩,⟨Z1111,(R Z3259 u123 123),Z1111,Z1111⟩,⟨(R u37 (R u1 Z1678 1) 37),Z3861,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩⟩,⟨⟨(R Z298 u69 69),Z2407,Z7428,(R Z298 u69 69)⟩,⟨Z755,(R u40 Z2862 40),Z755,Z755⟩,⟨(R u85 Z1186 85),Z3390,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u101 Z1940 101),(R (R Z4872 u8 8) u72 72),(R u101 Z1940 101),(R u101 Z1940 101)⟩⟩,⟨⟨Z506,Z2471,(R (R (R (R Z7633 u30 30) u34 34) u94 94) u98 98),Z506⟩,⟨(R Z827 u72 72),(R u57 Z2950 57),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u91 Z1380 91),Z3661,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u121 Z2106 121),Z6899,(R u121 Z2106 121),(R u121 Z2106 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u44 Z2242 44),Z7116,(R u65 Z31 65)⟩,⟨Z671,(R u116 Z2680 116),(R (R Z7767 u34 34) u98 98),Z671⟩,⟨(R u116 Z1028 116),Z3195,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u91 Z1592 91),Z3816,(R u91 Z1592 91),(R u91 Z1592 91)⟩⟩,⟨⟨(R (R u68 (R Z191 u67 67) 68) u100 100),Z2329,(R (R Z7255 u34 34) u98 98),(R (R u68 (R Z191 u67 67) 68) u100 100)⟩,⟨Z715,Z2805,Z715,Z715⟩,⟨(R u85 Z1127 85),Z3312,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u99 (R (R Z1817 u67 67) u97 97) 99),Z3875,(R u99 (R (R Z1817 u67 67) u97 97) 99),(R u99 (R (R Z1817 u67 67) u97 97) 99)⟩⟩,⟨⟨(R Z324 u8 8),(R u40 Z2437 40),(R (R Z7448 u34 34) u98 98),(R Z324 u8 8)⟩,⟨Z761,(R u40 Z2873 40),Z761,Z761⟩,⟨Z1201,Z3443,Z1201,Z1201⟩,⟨(R u40 (R u37 Z1961 37) 40),Z4957,(R u40 (R u37 Z1961 37) 40),(R u40 (R u37 Z1961 37) 40)⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z2486 u104 104) u108 108),(R (R Z7650 u34 34) u98 98),(R u91 Z554 91)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u121 Z2982 121),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u27 Z1399 27),Z3691,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R (R Z2164 u98 98) u108 108),Z6940,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u37 Z2285 37),(R (R Z7134 u34 34) u98 98),(R u1 Z43 1)⟩,⟨Z680,Z2700,Z680,Z680⟩,⟨(R u116 (R u68 Z1035 68) 116),(R Z3207 u94 94),(R u116 (R u68 Z1035 68) 116),(R u116 (R u68 Z1035 68) 116)⟩,⟨Z1640,Z3823,Z1640,Z1640⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z2377,(R (R Z7333 u34 34) u98 98),(R u37 (R u1 Z212 1) 37)⟩,⟨Z726,Z2821,Z726,Z726⟩,⟨Z1137,Z3372,Z1137,Z1137⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z4033 u8 8) u72 72),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),(R u40 Z2443 40),(R (R Z7502 u34 34) u98 98),(R (R Z352 u67 67) u69 69)⟩,⟨Z770,(R u116 Z2898 116),Z770,Z770⟩,⟨(R Z1250 u72 72),Z3546,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u37 Z1974 37),Z5383,(R u37 Z1974 37),(R u37 Z1974 37)⟩⟩,⟨⟨(R u68 Z596 68),(R u116 Z2568 116),(R (R (R (R Z7691 u30 30) u34 34) u94 94) u98 98),(R u68 Z596 68)⟩,⟨Z932,(R u57 Z3106 57),Z932,Z932⟩,⟨Z1446,Z3727,Z1446,Z1446⟩,⟨(R u99 Z2207 99),(R (R (R (R Z6982 u30 30) u34 34) u94 94) u98 98),(R u99 Z2207 99),(R u99 Z2207 99)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u44 Z2227 44),(R (R Z7000 u34 34) u98 98),(R u1 Z7 1)⟩,⟨Z640,Z2585,(R (R Z7754 u34 34) u98 98),Z640⟩,⟨(R u91 Z971 91),Z3158,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R Z1496 u89 89) u94 94),Z3750,(R (R Z1496 u89 89) u94 94),(R (R Z1496 u89 89) u94 94)⟩⟩,⟨⟨(R u65 Z67 65),(R u101 Z2310 101),(R (R Z7192 u34 34) u98 98),(R u65 Z67 65)⟩,⟨Z698,Z2753,Z698,Z698⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z3234 u59 59),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R Z1656 u94 94),Z3841,(R Z1656 u94 94),(R Z1656 u94 94)⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z2403,(R (R Z7361 u34 34) u98 98),(R (R Z295 u69 69) u72 72)⟩,⟨Z751,Z2856,Z751,Z751⟩,⟨(R u85 Z1175 85),Z3380,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u101 Z1901 101),(R (R Z4759 u8 8) u72 72),(R u101 Z1901 101),(R u101 Z1901 101)⟩⟩,⟨⟨(R Z455 u89 89),(R u44 (R u40 Z2452 40) 44),(R (R Z7529 u34 34) u98 98),(R Z455 u89 89)⟩,⟨Z787,(R u121 Z2933 121),Z787,Z787⟩,⟨(R (R Z1358 u89 89) u94 94),Z3596,(R (R Z1358 u89 89) u94 94),(R (R Z1358 u89 89) u94 94)⟩,⟨(R u101 Z2000 101),Z5798,(R u101 Z2000 101),(R u101 Z2000 101)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R u44 (R u36 Z2238 36) 44),(R (R Z7072 u34 34) u98 98),(R u1 Z16 1)⟩,⟨(R Z666 u69 69),(R u116 (R u99 Z2626 99) 116),(R (R Z7760 u34 34) u98 98),(R Z666 u69 69)⟩,⟨Z989,(R Z3180 u30 30),Z989,Z989⟩,⟨(R u91 Z1586 91),Z3789,(R u91 Z1586 91),(R u91 Z1586 91)⟩⟩,⟨⟨(R (R u68 (R Z188 u67 67) 68) u72 72),(R u101 Z2317 101),(R (R Z7251 u34 34) u98 98),(R (R u68 (R Z188 u67 67) 68) u72 72)⟩,⟨Z706,Z2801,Z706,Z706⟩,⟨Z1114,(R Z3262 u123 123),Z1114,Z1114⟩,⟨(R (R u99 (R (R Z1813 u67 67) u97 97) 99) u100 100),Z3866,(R (R u99 (R (R Z1813 u67 67) u97 97) 99) u100 100),(R (R u99 (R (R Z1813 u67 67) u97 97) 99) u100 100)⟩⟩,⟨⟨Z300,Z2432,Z7429,Z300⟩,⟨Z758,Z2863,Z758,Z758⟩,⟨(R u85 Z1188 85),Z3412,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u101 Z1941 101),(R (R Z4885 u8 8) u72 72),(R u101 Z1941 101),(R u101 Z1941 101)⟩⟩,⟨⟨Z507,Z2477,(R (R Z7646 u34 34) u98 98),Z507⟩,⟨(R u65 Z859 65),(R u57 Z2951 57),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1388 91),Z3663,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u44 Z2130 44),(R (R Z6907 u34 34) u98 98),(R u44 Z2130 44),(R u44 Z2130 44)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u44 Z2246 44),(R (R (R (R Z7118 u30 30) u34 34) u94 94) u98 98),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z673,(R u116 Z2682 116),(R (R Z7768 u34 34) u98 98),Z673⟩,⟨(R u68 Z1029 68),Z3196,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u91 Z1596 91),Z3817,(R u91 Z1596 91),(R u91 Z1596 91)⟩⟩,⟨⟨(R (R (R u68 (R Z192 u67 67) 68) u72 72) u100 100),(R Z2351 u38 38),(R (R Z7256 u34 34) u98 98),(R (R (R u68 (R Z192 u67 67) 68) u72 72) u100 100)⟩,⟨(R Z722 u94 94),Z2808,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u85 Z1128 85),Z3314,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u37 Z1879 37),Z3882,(R u37 Z1879 37),(R u37 Z1879 37)⟩⟩,⟨⟨(R (R (R Z347 u67 67) u69 69) u72 72),Z2439,(R (R Z7451 u34 34) u98 98),(R (R (R Z347 u67 67) u69 69) u72 72)⟩,⟨Z764,(R u40 Z2875 40),Z764,Z764⟩,⟨(R Z1224 u8 8),Z3472,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u40 (R u37 Z1962 37) 40),Z4963,(R u40 (R u37 Z1962 37) 40),(R u40 (R u37 Z1962 37) 40)⟩⟩,⟨⟨(R u91 Z557 91),(R u57 Z2490 57),(R (R Z7651 u34 34) u98 98),(R u91 Z557 91)⟩,⟨Z894,(R (R Z3074 u52 52) u59 59),Z894,Z894⟩,⟨(R u27 Z1401 27),Z3694,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R (R Z2165 u98 98) u108 108),(R (R Z6948 u30 30) u94 94),(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R u37 Z2291 37),(R (R Z7135 u34 34) u98 98),(R u68 (R u65 Z62 65) 68)⟩,⟨Z682,(R u37 Z2703 37),Z682,Z682⟩,⟨(R u85 Z1073 85),(R Z3208 u94 94),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨Z1641,Z3824,Z1641,Z1641⟩⟩,⟨⟨Z247,Z2379,(R (R (R (R Z7343 u30 30) u34 34) u94 94) u98 98),Z247⟩,⟨Z727,Z2827,Z727,Z727⟩,⟨(R Z1147 u94 94),Z3373,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u101 Z1889 101),(R (R Z4035 u8 8) u72 72),(R u101 Z1889 101),(R u101 Z1889 101)⟩⟩,⟨⟨Z406,(R u40 Z2444 40),(R (R (R (R Z7512 u30 30) u34 34) u94 94) u98 98),Z406⟩,⟨Z772,Z2900,Z772,Z772⟩,⟨(R Z1252 u72 72),Z3550,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u101 (R u99 Z1995 99) 101),Z5428,(R u101 (R u99 Z1995 99) 101),(R u101 (R u99 Z1995 99) 101)⟩⟩,⟨⟨(R u68 Z602 68),Z2574,(R (R (R (R Z7692 u30 30) u34 34) u94 94) u98 98),(R u68 Z602 68)⟩,⟨Z934,(R u57 Z3112 57),Z934,Z934⟩,⟨Z1447,Z3742,Z1447,Z1447⟩,⟨(R u99 Z2214 99),(R (R Z6995 u34 34) u98 98),(R u99 Z2214 99),(R u99 Z2214 99)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10836 ok10836)
