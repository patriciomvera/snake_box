import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1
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
private def s31353 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424565) (lf 8560289139485441769508) (lf 57349)) (node (lf 123708011454617) (lf 1117019164512288870) (lf 123708011454617) (lf 123708011454617)) (node (lf 1459221260487196744) (lf 9298194936729743179822) (lf 1459221260487196744) (lf 1459221260487196744)) (node (lf 15638257893) (lf 1044909887320686600) (lf 15638257893) (lf 15638257893))) (node (node (lf 221195) (lf 3440993) (lf 1153052355081388120) (lf 221195)) (node (lf 828755251310133384) (lf 9371657643955939688476) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1843401) (lf 8265105231896812109908) (lf 1843401) (lf 1843401)) (node (lf 2105581) (lf 8560136005003482988558) (lf 2105581) (lf 2105581))) (node (node (lf 10268893331) (lf 1135014318682636312) (lf 10268893331) (lf 10268893331)) (node (lf 466967) (lf 8264979101420431556638) (lf 466967) (lf 466967)) (node (lf 14967070931) (lf 891811143248035872) (lf 14967070931) (lf 14967070931)) (node (lf 8389615675) (lf 8781541973183208931348) (lf 8389615675) (lf 8389615675))) (node (node (lf 121506840682645) (lf 1144021519413788718) (lf 121506840682645) (lf 121506840682645)) (node (lf 68723570745373) (lf 9150548923247225389096) (lf 68723570745373) (lf 68723570745373)) (node (lf 70925010313249) (lf 8190993954647226564616) (lf 70925010313249) (lf 70925010313249)) (node (lf 14167680481138641207360) (lf 8191093047033168429088) (lf 14167680481138641207360) (lf 14167680481138641207360)))) (node (node (node (lf 1597603) (lf 3309885) (lf 999902477678215228) (lf 1597603)) (node (lf 55528894341157) (lf 7895963151853741735960) (lf 55528894341157) (lf 55528894341157)) (node (lf 5973286983) (lf 8486457139288823463994) (lf 5973286983) (lf 5973286983)) (node (lf 8255283307) (lf 8781713103371979554824) (lf 8255283307) (lf 8255283307))) (node (node (lf 113261375897743) (lf 3309933) (lf 113261375897743) (lf 113261375897743)) (node (lf 4094009381) (lf 7822203199355556839452) (lf 4094009381) (lf 4094009381)) (node (lf 134155184283858) (lf 9298194964217533874272) (lf 134155184283858) (lf 134155184283858)) (node (lf 1859763) (lf 8191345238716696985614) (lf 1859763) (lf 1859763))) (node (node (lf 84628054252200188107210772) (lf 878296495940796446) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 2023591) (lf 8264916056523206393896) (lf 2023591) (lf 2023591)) (node (lf 105181121517887267174711324) (lf 1062947929356861476) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 68726792364093) (lf 9445795896623801139220) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 52231030431759) (lf 1008913531397734458) (lf 52231030431759) (lf 52231030431759)) (node (lf 103915996946589) (lf 8412526040109193527340) (lf 103915996946589) (lf 103915996946589)) (node (lf 1153045214564941984) (lf 9445399573259522048008) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 9482770506747171569856) (lf 8560181050895361425440) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 1543577607) (lf 3227975) (lf 8781713131959281877052) (lf 1543577607)) (node (lf 125906229436549) (lf 7822257240352062128152) (lf 125906229436549) (lf 125906229436549)) (node (lf 876621) (lf 9298059838636526469184) (lf 876621) (lf 876621)) (node (lf 110016824868412175078228012) (lf 6051225688587089690638) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 46732801155093) (lf 3473785) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819226767) (lf 9298023790048298139676) (lf 12819226767) (lf 12819226767)) (node (lf 1108007568553853078) (lf 1112516660436992008) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16712114357) (lf 693635712381304852) (lf 16712114357) (lf 16712114357))) (node (node (lf 85232590957988797898440714) (lf 878300894658461736) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12416622745) (lf 8264952085320225423400) (lf 12416622745) (lf 12416622745)) (node (lf 53332690034775) (lf 1153057306910392380) (lf 53332690034775) (lf 53332690034775)) (node (lf 9445872513900345131228) (lf 8707601877799440515098) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 7010483411371519295630) (lf 954873077803057163) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12953575611) (lf 8265096202707324796972) (lf 12953575611) (lf 12953575611)) (node (lf 1099008067021611234) (lf 8117288043145546956808) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3293461) (lf 8707863089876363362336) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4899151881) (lf 3211609) (lf 8781713137456840015942) (lf 4899151881)) (node (lf 15503515811) (lf 9298113859841822457880) (lf 15503515811) (lf 15503515811)) (node (lf 5302181903) (lf 9150539933640156676168) (lf 5302181903) (lf 5302181903)) (node (lf 17114718443) (lf 8707583856803861233678) (lf 17114718443) (lf 17114718443))) (node (node (lf 117108525703317) (lf 3277185) (lf 117108525703317) (lf 117108525703317)) (node (lf 1482931) (lf 9150593952646429409308) (lf 1482931) (lf 1482931)) (node (lf 66526426865689) (lf 806234503185203220) (lf 66526426865689) (lf 66526426865689)) (node (lf 66528306077785) (lf 7305649324896429572116) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 33537051025429) (lf 1026927928967725100) (lf 33537051025429) (lf 33537051025429)) (node (lf 1548349) (lf 8486367057400671240232) (lf 1548349) (lf 1548349)) (node (lf 122609976598687) (lf 1153043562411065438) (lf 122609976598687) (lf 122609976598687)) (node (lf 9445881521099734106302) (lf 1062934181703254042) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 35736342732825) (lf 1144030866671910996) (lf 35736342732825) (lf 35736342732825)) (node (lf 8657575969) (lf 8412553062806469427246) (lf 8657575969) (lf 8657575969)) (node (lf 9076843046387410583718) (lf 846751502642413576) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3473695) (lf 8117459195324550135844) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 286727) (lf 3359031) (lf 8707908128071660404772) (lf 286727)) (node (lf 1008911880453079192) (lf 1144050657881211000) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1459221260487196676) (lf 8265042163909842763828) (lf 1459221260487196676) (lf 1459221260487196676)) (node (lf 16712016101) (lf 8191345235418162102280) (lf 16712016101) (lf 16712016101))) (node (node (lf 1409156) (lf 3359079) (lf 8707908158857985982556) (lf 1409156)) (node (lf 1044936279962452104) (lf 6862945485923151052828) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 14295916691) (lf 8486511196778003169364) (lf 14295916691) (lf 14295916691)) (node (lf 111830139851395718072385586) (lf 891790797451083790) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10671546515) (lf 878296495806578716) (lf 10671546515) (lf 10671546515)) (node (lf 1515699) (lf 9371846796239801221150) (lf 1515699) (lf 1515699)) (node (lf 16846119067) (lf 1044933530578911264) (lf 16846119067) (lf 16846119067)) (node (lf 16980599003) (lf 1062930883168370708) (lf 16980599003) (lf 16980599003))) (node (node (lf 12684861589) (lf 954870335466537012) (lf 12684861589) (lf 12684861589)) (node (lf 106115557187741) (lf 9371954888128416448552) (lf 106115557187741) (lf 106115557187741)) (node (lf 12987084341976450662432) (lf 9445372551661757775880) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 141304359002305) (lf 9445471644047699640352) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 2483101701) (lf 3408193) (lf 1153024867290513468) (lf 2483101701)) (node (lf 88255274414891845003001860) (lf 9297915701458217795608) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 48933166964745) (lf 8265105217603160948794) (lf 48933166964745) (lf 48933166964745)) (node (lf 16846266603) (lf 5903624714399380570126) (lf 16846266603) (lf 16846266603))) (node (node (lf 270351) (lf 3244399) (lf 270351) (lf 270351)) (node (lf 1417381) (lf 9297942725255005323292) (lf 1417381) (lf 1417381)) (node (lf 1098999269653364884) (lf 9150621013826612281444) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8389599349) (lf 9445723835731228196878) (lf 8389599349) (lf 8389599349))) (node (node (lf 88520954929289) (lf 878307491057238046) (lf 88520954929289) (lf 88520954929289)) (node (lf 4362543157) (lf 9297933724652820332584) (lf 4362543157) (lf 4362543157)) (node (lf 121510733455517) (lf 891816092325429308) (lf 121510733455517) (lf 121510733455517)) (node (lf 141304224768221) (lf 7305631313796454940698) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 88521357615255) (lf 1135014320964337722) (lf 88521357615255) (lf 88521357615255)) (node (lf 9298023808194401697964) (lf 9150422824656682041388) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15504023779) (lf 7305604282303086018568) (lf 15504023779) (lf 15504023779)) (node (lf 3514795) (lf 990879885126467616) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9597689991) (lf 3162443) (lf 999907975236354118) (lf 9597689991)) (node (lf 8412526037914533249156) (lf 8412580072309605793816) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1794255) (lf 9371900858127027437632) (lf 1794255) (lf 1794255)) (node (lf 16980484325) (lf 8191048001141289992206) (lf 16980484325) (lf 16980484325))) (node (node (lf 83418980840616371656237074) (lf 3219847) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 4362461229) (lf 9150485866255372320796) (lf 4362461229) (lf 4362461229)) (node (lf 66526426882133) (lf 806225706689396750) (lf 66526426882133) (lf 66526426882133)) (node (lf 16443547861) (lf 9445426601454356086804) (lf 16443547861) (lf 16443547861))) (node (node (lf 120407194837147) (lf 954870334661230632) (lf 120407194837147) (lf 120407194837147)) (node (lf 16711688377) (lf 9371756729744811786280) (lf 16711688377) (lf 16711688377)) (node (lf 69825498701855) (lf 1062958375723958342) (lf 69825498701855) (lf 69825498701855)) (node (lf 9335178535360133824700) (lf 8117414153830718210074) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 8191210140627843072142) (lf 1026930679290298440) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12819325103) (lf 9150593961442522431532) (lf 12819325103) (lf 12819325103)) (node (lf 1099008066820260004) (lf 8781370829800298774536) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3424537) (lf 8781695102167609573408) (lf 3424537) (lf 3424537)))) (node (node (node (lf 92919001325703) (lf 3244381) (lf 1062970465587003480) (lf 92919001325703)) (node (lf 1384489) (lf 8412724187497681911832) (lf 1384489) (lf 1384489)) (node (lf 1695943) (lf 8486466154184659615816) (lf 1695943) (lf 1695943)) (node (lf 17114718415) (lf 7305649321597894688782) (lf 17114718415) (lf 17114718415))) (node (node (lf 117110136348821) (lf 878288798956634136) (lf 117110136348821) (lf 117110136348821)) (node (lf 1482805) (lf 9150611967044938924060) (lf 1482805) (lf 1482805)) (node (lf 66526426767385) (lf 1062947928283119636) (lf 66526426767385) (lf 66526426767385)) (node (lf 113643749955258445950943288) (lf 8560027921910960783380) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 51129505521685) (lf 1144021519279570988) (lf 51129505521685) (lf 51129505521685)) (node (lf 68723839311931) (lf 8412616109902717845544) (lf 68723839311931) (lf 68723839311931)) (node (lf 9371954918371161194654) (lf 1153049059969204328) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 2105473) (lf 8707854079378573721626) (lf 2105473) (lf 2105473))) (node (node (lf 6509830169) (lf 1117010368419266646) (lf 6509830169) (lf 6509830169)) (node (lf 141300197695649) (lf 8486367060699206123566) (lf 141300197695649) (lf 141300197695649)) (node (lf 66527500755045) (lf 8707709954294892953608) (lf 66527500755045) (lf 66527500755045)) (node (lf 3260709) (lf 9445624768634053771300) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1204357) (lf 3506487) (lf 9445795905419894161444) (lf 1204357)) (node (lf 1351843) (lf 7822122132363240767512) (lf 1351843) (lf 1351843)) (node (lf 12027664488512367419398) (lf 8412724202890844700724) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 136904835899561) (lf 9445723832432693313544) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 2080497671) (lf 3178857) (lf 8707908159957497610334) (lf 2080497671)) (node (lf 15772115117) (lf 8264898035527627112476) (lf 15772115117) (lf 15772115117)) (node (lf 8043744303020015894674) (lf 9298276022413756923988) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007251) (lf 8707754993589701623822) (lf 2007251) (lf 2007251))) (node (node (lf 14429642887) (lf 900827138327379996) (lf 14429642887) (lf 14429642887)) (node (lf 2023609) (lf 9298113863140357341214) (lf 2023609) (lf 2023609)) (node (lf 68725987057749) (lf 1153019921635999776) (lf 68725987057749) (lf 68725987057749)) (node (lf 17114816699) (lf 8707854076080038838292) (lf 17114816699) (lf 17114816699))) (node (node (lf 8117414157133615939732) (lf 1035935128759353396) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 103916399599773) (lf 9371972902526925963304) (lf 103916399599773) (lf 103916399599773)) (node (lf 123710025212065) (lf 6936642379230459625480) (lf 123710025212065) (lf 123710025212065)) (node (lf 17249050873) (lf 8191201133424225517600) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 303109) (lf 3178821) (lf 8781641074365243818044) (lf 303109)) (node (lf 125906229436579) (lf 8264916047727113371672) (lf 125906229436579) (lf 125906229436579)) (node (lf 7047028745) (lf 9150593969139103825978) (lf 7047028745) (lf 7047028745)) (node (lf 1925347) (lf 666610816082149390) (lf 1925347) (lf 1925347))) (node (node (lf 1812111379) (lf 3482023) (lf 1812111379) (lf 1812111379)) (node (lf 1941677) (lf 9297969746852769595420) (lf 1941677) (lf 1941677)) (node (lf 52232775721031) (lf 1112470480947937288) (lf 52232775721031) (lf 52232775721031)) (node (lf 8389566565) (lf 9445732842930482954254) (lf 8389566565) (lf 8389566565))) (node (node (lf 720660063086346376) (lf 1008913529518686238) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 4362543145) (lf 7084333443002902364200) (lf 4362543145) (lf 4362543145)) (node (lf 139103322218653) (lf 1112511166368432188) (lf 139103322218653) (lf 139103322218653)) (node (lf 141304224719085) (lf 8707583863400931000346) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 122606352326807) (lf 963877535526600768) (lf 122606352326807) (lf 122606352326807)) (node (lf 4362592287) (lf 7896071249239915102252) (lf 4362592287) (lf 4362592287)) (node (lf 7315726437) (lf 8559982879317617229832) (lf 7315726437) (lf 7315726437)) (node (lf 3326217) (lf 1071944679627096096) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10134610055) (lf 3293515) (lf 1153030364848652358) (lf 10134610055)) (node (lf 3154452519) (lf 7896107267041817853976) (lf 3154452519) (lf 3154452519)) (node (lf 1925339) (lf 9298167925027583557696) (lf 1925339) (lf 1925339)) (node (lf 1135037413930598572) (lf 9445426598155821203470) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 86321931657363) (lf 3441021) (lf 86321931657363) (lf 86321931657363)) (node (lf 532527) (lf 8486457122796149047324) (lf 532527) (lf 532527)) (node (lf 66526426882121) (lf 846775145766289422) (lf 66526426882121) (lf 66526426882121)) (node (lf 1040503) (lf 720657310145576980) (lf 1040503) (lf 1040503))) (node (node (lf 981871590655615122) (lf 1035935127954047016) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1531963) (lf 8412553059507934543912) (lf 1531963) (lf 1531963)) (node (lf 105785658228184424664121374) (lf 120952453791795) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 115457138711704186634747966) (lf 9445579727140221845530) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 2214846493) (lf 1144024264971190283) (lf 2214846493) (lf 2214846493)) (node (lf 17114325167) (lf 7084360467899201519662) (lf 17114325167) (lf 17114325167)) (node (lf 57731273482279) (lf 738665111585325064) (lf 57731273482279) (lf 57731273482279)) (node (lf 3195163) (lf 9445804910420125663264) (lf 3195163) (lf 3195163)))) (node (node (node (lf 110512261243017) (lf 3162463) (lf 1062971565098647640) (lf 110512261243017)) (node (lf 57727112224777) (lf 9372080980121890029592) (lf 57727112224777) (lf 57727112224777)) (node (lf 14966972615) (lf 8486529204579442917448) (lf 14966972615) (lf 14966972615)) (node (lf 9372022478413690945710) (lf 8560027918612425900046) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 7822230220957885309074) (lf 878304192119652376) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 93091568025198314593337364) (lf 9372062967922403770396) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1794139) (lf 806234503587856410) (lf 1794139) (lf 1794139)) (node (lf 1153058410315284712) (lf 8117414150532183326740) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10478164998020239958036) (lf 900827139535339566) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 68723570860077) (lf 9371846801737359360040) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332690051161) (lf 1153052358504087662) (lf 53332690051161) (lf 53332690051161)) (node (lf 70927023808609) (lf 9445732849527552720922) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 106113677910173) (lf 1035951072684589152) (lf 106113677910173) (lf 106113677910173)) (node (lf 1153027620231151776) (lf 9150539919346505515054) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 66527500754985) (lf 8117459179931387346952) (lf 66527500754985) (lf 66527500754985)) (node (lf 3457321) (lf 1062939679261392932) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1335431) (lf 3440955) (lf 8707755018878469062716) (lf 1335431)) (node (lf 55528088969251) (lf 6862945483724127797272) (lf 55528088969251) (lf 55528088969251)) (node (lf 7896134315035445444742) (lf 9298023806540972556346) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136904835670185) (lf 9445732839631948070920) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 96217938911367) (lf 3178861) (lf 9445804944504986124382) (lf 96217938911367)) (node (lf 128655344124076) (lf 9297915703657241051164) (lf 128655344124076) (lf 128655344124076)) (node (lf 5973385237) (lf 9298167937122211463254) (lf 5973385237) (lf 5973385237)) (node (lf 2056419) (lf 1044913185855569934) (lf 2056419) (lf 2056419))) (node (node (lf 48929945329673) (lf 1116999920441557020) (lf 48929945329673) (lf 48929945329673)) (node (lf 1564839) (lf 9298275992726942973982) (lf 1564839) (lf 1564839)) (node (lf 105181121531399715726983244) (lf 990890335318802468) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 2072701) (lf 8781650059574266019860) (lf 2072701) (lf 2072701))) (node (node (lf 52229017165839) (lf 878307492936286266) (lf 52229017165839) (lf 52229017165839)) (node (lf 106115557138589) (lf 9372080988917983051816) (lf 106115557138589) (lf 106115557138589)) (node (lf 17248821469) (lf 8191020976244990836744) (lf 17248821469) (lf 17248821469)) (node (lf 17249050817) (lf 9445579730438756728864) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1220741) (lf 3293509) (lf 8781650081564498575420) (lf 1220741)) (node (lf 125906229469349) (lf 7822230218754297856024) (lf 125906229469349) (lf 125906229469349)) (node (lf 128106595147913) (lf 9298276008120105762874) (lf 128106595147913) (lf 128106595147913)) (node (lf 13429788191944845590604) (lf 8707529813608332689422) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 7748434236364146507923) (lf 3375481) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1433647) (lf 8412553052910864777244) (lf 1433647) (lf 1433647)) (node (lf 122609976631495) (lf 98415418212360) (lf 122609976631495) (lf 122609976631495)) (node (lf 7852433461) (lf 8781713106670514438158) (lf 7852433461) (lf 7852433461))) (node (node (lf 828750302635262088) (lf 1135014319085289502) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 8120639529) (lf 9297942731852075089960) (lf 8120639529) (lf 8120639529)) (node (lf 1135030266232520860) (lf 1071960077420576828) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 139104664527069) (lf 738675007189975066) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 87421577519247) (lf 1116999922857476160) (lf 87421577519247) (lf 87421577519247)) (node (lf 8523341883) (lf 9298023798844391161900) (lf 8523341883) (lf 8523341883)) (node (lf 7315693605) (lf 6051252706886319079432) (lf 7315693605) (lf 7315693605)) (node (lf 3178773) (lf 8707854082677108604960) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13356032135) (lf 3408215) (lf 8781641079862801956934) (lf 13356032135)) (node (lf 11745435815) (lf 7896161310237346398232) (lf 11745435815) (lf 11745435815)) (node (lf 7315628109) (lf 9298276011418640646208) (lf 7315628109) (lf 7315628109)) (node (lf 13503516619794991923246) (lf 720654011610693646) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 117108525670547) (lf 3441023) (lf 117108525670547) (lf 117108525670547)) (node (lf 1369129474180087848) (lf 8265105201110486532124) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 66526963769429) (lf 1044933529370951694) (lf 66526963769429) (lf 66526963769429)) (node (lf 2089207) (lf 8707583860102396117012) (lf 2089207) (lf 2089207))) (node (node (lf 1286173) (lf 878297596391964716) (lf 1286173) (lf 1286173)) (node (lf 11585104751532957909018) (lf 7379562412976084877352) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 123710025162911) (lf 130853897093208) (lf 123710025162911) (lf 123710025162911)) (node (lf 141304358887647) (lf 8781541976481743814682) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 53328528793625) (lf 1026937276360065108) (lf 53328528793625) (lf 53328528793625)) (node (lf 4362575929) (lf 9297969756748374245422) (lf 4362575929) (lf 4362575929)) (node (lf 108203214755541699262988326) (lf 8707601867903835865096) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3326235) (lf 8560136017098110894116) (lf 3326235) (lf 3326235)))) (node (node (node (lf 7379454317793297612932) (lf 3293535) (lf 1071984262045827160) (lf 7379454317793297612932)) (node (lf 128104447402121) (lf 7895918118056491204636) (lf 128104447402121) (lf 128104447402121)) (node (lf 14966972559) (lf 9371981927318366765128) (lf 14966972559) (lf 14966972559)) (node (lf 1958121) (lf 7305757407988951777294) (lf 1958121) (lf 1958121))) (node (node (lf 1237015) (lf 963877532842246168) (lf 1237015) (lf 1237015)) (node (lf 9002857885867424759972) (lf 8412471989217083588638) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14967087323) (lf 1153019921233346586) (lf 14967087323) (lf 14967087323)) (node (lf 1153058410315186360) (lf 9445579723841686962196) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10537361557) (lf 1026927929101942830) (lf 10537361557) (lf 10537361557)) (node (lf 68723839311925) (lf 9150539916047970631720) (lf 68723839311925) (lf 68723839311925)) (node (lf 53332690018337) (lf 6051171642093026263048) (lf 53332690018337) (lf 53332690018337)) (node (lf 70926889590849) (lf 6936714450018637217824) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 123708011454623) (lf 1035953271707844708) (lf 123708011454623) (lf 123708011454623)) (node (lf 1728707) (lf 9150611976940543574062) (lf 1728707) (lf 1728707)) (node (lf 57731139051561) (lf 8781541966586139164680) (lf 57731139051561) (lf 57731139051561)) (node (lf 3309873) (lf 8560280132286187012132) (lf 3309873) (lf 3309873)))))) (node (node (node (node (node (lf 155653) (lf 3473717) (lf 8707863092075386617892) (lf 155653)) (node (lf 864779649745649816) (lf 1135033563021803622) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 1459212463857270788) (lf 7822284277342989189172) (lf 1459212463857270788) (lf 1459212463857270788)) (node (lf 16712016103) (lf 1062924286098604040) (lf 16712016103) (lf 16712016103))) (node (node (lf 11611119749) (lf 3490145) (lf 8560289170271767347292) (lf 11611119749)) (node (lf 1044936279962468516) (lf 6346436651858344083484) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 15034073288) (lf 8412679184486756958292) (lf 15034073288) (lf 15034073288)) (node (lf 2105577) (lf 8707709957593427836942) (lf 2105577) (lf 2105577))) (node (node (lf 10671562903) (lf 1144021517937393688) (lf 10671562903) (lf 10671562903)) (node (lf 516119) (lf 9150422816960100646942) (lf 516119) (lf 516119)) (node (lf 16846151899) (lf 135800424169504) (lf 16846151899) (lf 16846151899)) (node (lf 8523833403) (lf 990873288056700948) (lf 8523833403) (lf 8523833403))) (node (node (lf 12684894365) (lf 878304193998700596) (lf 12684894365) (lf 12684894365)) (node (lf 95509714830349899516968988) (lf 8412724196293774934056) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 70925010280481) (lf 8559928836122088685576) (lf 70925010280481) (lf 70925010280481)) (node (lf 141304359002361) (lf 8560027928508030550048) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 873787397950718084) (lf 3326269) (lf 1044938474623008828) (lf 873787397950718084)) (node (lf 88253503491431971867082756) (lf 8264898033328603856920) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7047028807) (lf 9150539925943575281722) (lf 7047028807) (lf 7047028807)) (node (lf 7449960547) (lf 9445795890026731372552) (lf 7449960547) (lf 7449960547))) (node (node (lf 927837191354310790) (lf 3342701) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 7315234853) (lf 8264925057125391384604) (lf 7315234853) (lf 7315234853)) (node (lf 120960574963860) (lf 9298276029010826690656) (lf 120960574963860) (lf 120960574963860)) (node (lf 1728691) (lf 8560280120191559106574) (lf 1728691) (lf 1728691))) (node (node (lf 84628054252200188107210760) (lf 878297595452440606) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 2023575) (lf 8412490009113151242280) (lf 2023575) (lf 2023575)) (node (lf 105181121531399715324264476) (lf 1112518861339328548) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 114852675792889672658419772) (lf 9445804903823055896596) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 86441664369572614550798358) (lf 1026927929907249210) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 139100905971885) (lf 9297969755648862617644) (lf 139100905971885) (lf 139100905971885)) (node (lf 6913040483) (lf 5903651732698609958920) (lf 6913040483) (lf 6913040483)) (node (lf 3252619) (lf 8707755003485306273824) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2617319431) (lf 3260743) (lf 9445795918614033694780) (lf 2617319431)) (node (lf 6641602578041397330052) (lf 7379562404179991855128) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 876635) (lf 9371846814931498893376) (lf 876635) (lf 876635)) (node (lf 13429788191944442740780) (lf 6936669404126758780942) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 46732801187861) (lf 3506553) (lf 46732801187861) (lf 46732801187861)) (node (lf 16040452239) (lf 7822320292945868685340) (lf 16040452239) (lf 16040452239)) (node (lf 9076798001593970114710) (lf 1062947927477813256) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980549861) (lf 8117261028144852451348) (lf 16980549861) (lf 16980549861))) (node (node (lf 85232590957989897410068490) (lf 878304193193394216) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 16711622837) (lf 8412526037910170271784) (lf 16711622837) (lf 16711622837)) (node (lf 53332690001999) (lf 108863664357446) (lf 53332690001999) (lf 53332690001999)) (node (lf 9445872513900345131196) (lf 8781388854094412939290) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 8191075032088930599054) (lf 954873085252239432) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12953575599) (lf 8412670155297269645356) (lf 12953575599) (lf 12953575599)) (node (lf 9003074085041039229092) (lf 8191075019440519381000) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3326229) (lf 8781650066171335786528) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4899282953) (lf 3277145) (lf 9445795924111591833670) (lf 4899282953)) (node (lf 11745419399) (lf 9371900836136794882072) (lf 11745419399) (lf 11745419399)) (node (lf 7449862223) (lf 9298113886230101524552) (lf 7449862223) (lf 7449862223)) (node (lf 16040943791) (lf 8781370833098833657870) (lf 16040943791) (lf 16040943791))) (node (node (lf 99516071190661) (lf 107213658325003) (lf 99516071190661) (lf 99516071190661)) (node (lf 1532083) (lf 9298167905236374257692) (lf 1532083) (lf 1532083)) (node (lf 66526963769417) (lf 846775146168942612) (lf 66526963769417) (lf 66526963769417)) (node (lf 70926621024345) (lf 738671708655091732) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 51129237069845) (lf 1035935128222482476) (lf 51129237069845) (lf 51129237069845)) (node (lf 35738222026805) (lf 9298023796645367906344) (lf 35738222026805) (lf 35738222026805)) (node (lf 140202699579551) (lf 1153057309192093790) (lf 140202699579551) (lf 140202699579551)) (node (lf 9445881521099733975230) (lf 1071941381092212762) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 4362346525) (lf 1008923977362178134) (lf 4362346525) (lf 4362346525)) (node (lf 96718788228421268288241696) (lf 8486340039101441851438) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 9076870068535266164902) (lf 8117414143935113560072) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490079) (lf 8560181053094384680996) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 286731) (lf 3408183) (lf 8781695104366632828964) (lf 286731)) (node (lf 1008911880453062808) (lf 1144052856904466556) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 1630279) (lf 9371846808334429126708) (lf 1630279) (lf 1630279)) (node (lf 15638241481) (lf 8560280116893024223240) (lf 15638241481) (lf 15638241481))) (node (node (lf 1409180) (lf 3408231) (lf 9445777921807710224476) (lf 1409180)) (node (lf 11745468579) (lf 7084306414808068325404) (lf 11745468579) (lf 11745468579)) (node (lf 14698602707) (lf 9150593983432754987092) (lf 14698602707) (lf 14698602707)) (node (lf 2023669) (lf 8117459183229922230286) (lf 2023669) (lf 2023669))) (node (node (lf 14429642899) (lf 878297595318222876) (lf 14429642899) (lf 14429642899)) (node (lf 1564857) (lf 8265096195010743402526) (lf 1564857) (lf 1564857)) (node (lf 9224371956933029675162) (lf 1062947929088426016) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980598971) (lf 1071938082557329428) (lf 16980598971) (lf 16980598971))) (node (node (lf 14832345237) (lf 963877534721294388) (lf 14832345237) (lf 14832345237)) (node (lf 139101174472891) (lf 8486529186987256873000) (lf 139101174472891) (lf 139101174472891)) (node (lf 12987084341976316444704) (lf 5682263782215928414216) (lf 12987084341976316444704) (lf 12987084341976316444704)) (node (lf 17249067257) (lf 7305757417884556427296) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 73733) (lf 3440961) (lf 8191345264005464424508) (lf 73733)) (node (lf 88255274414894044227608580) (lf 9371702677753190219800) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 57729259986953) (lf 9150548933142830039098) (lf 57729259986953) (lf 57729259986953)) (node (lf 1941739) (lf 6051198666989325418510) (lf 1941739) (lf 1941739))) (node (node (lf 270345) (lf 3260783) (lf 270345) (lf 270345)) (node (lf 15906218149) (lf 6862999529118679597084) (lf 15906218149) (lf 15906218149)) (node (lf 134155184283796) (lf 9372081032898448162936) (lf 134155184283796) (lf 134155184283796)) (node (lf 8121131109) (lf 8560289127390813863950) (lf 8121131109) (lf 8121131109))) (node (node (lf 88520954912905) (lf 900827138461597726) (lf 88520954912905) (lf 88520954912905)) (node (lf 3825639465) (lf 9371720700947792756776) (lf 3825639465) (lf 3825639465)) (node (lf 139103053766813) (lf 990895284127760444) (lf 139103053766813) (lf 139103053766813)) (node (lf 139105067180253) (lf 720660608680460314) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 88521357615247) (lf 1144021520219095098) (lf 88521357615247) (lf 88521357615247)) (node (lf 1564735) (lf 9297996777246626889772) (lf 1564735) (lf 1564735)) (node (lf 15772475619) (lf 693629115311538184) (lf 15772475619) (lf 15772475619)) (node (lf 3547567) (lf 999887084515426336) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10134560903) (lf 3195211) (lf 1044943972181147718) (lf 10134560903)) (node (lf 8412526040113556504708) (lf 9298023787849274884120) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1925327) (lf 8412724209487914467392) (lf 1925327) (lf 1925327)) (node (lf 15906676909) (lf 8559982882616152113166) (lf 15906676909) (lf 15906676909))) (node (node (lf 83418980840614172431630340) (lf 3375485) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 385069) (lf 9298059818845317169180) (lf 385069) (lf 385069)) (node (lf 48934106603545) (lf 806232303759261710) (lf 48934106603545) (lf 48934106603545)) (node (lf 16443547829) (lf 6051252713483388846100) (lf 16443547829) (lf 16443547829))) (node (node (lf 120409073885339) (lf 963877533915988008) (lf 120409073885339) (lf 120409073885339)) (node (lf 12416524441) (lf 7084387486198430908456) (lf 12416524441) (lf 12416524441)) (node (lf 69825364418591) (lf 1112518863621029958) (lf 69825364418591) (lf 69825364418591)) (node (lf 9445872510601273245884) (lf 8191201130125690634266) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 8191210140077751713934) (lf 1035937878545055816) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819325087) (lf 9298167914032467279916) (lf 12819325087) (lf 12819325087)) (node (lf 1099008067021611172) (lf 9445453616455050592264) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3490073) (lf 9445777888822361391136) (lf 3490073) (lf 3490073)))) (node (node (node (lf 110511187370119) (lf 3277149) (lf 1071977664975962200) (lf 110511187370119)) (node (lf 2751782921) (lf 9150593950447406153752) (lf 2751782921) (lf 2751782921)) (node (lf 1827023) (lf 9371909869724328706120) (lf 1827023) (lf 1827023)) (node (lf 17114718383) (lf 738668410120208398) (lf 17114718383) (lf 17114718383))) (node (node (lf 117110136283269) (lf 878294296514854936) (lf 117110136283269) (lf 117110136283269)) (node (lf 31339638464533) (lf 9298185919634883772444) (lf 31339638464533) (lf 31339638464533)) (node (lf 103972048137830297584173128) (lf 1112518860265586708) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 113643749955258445950812216) (lf 8707601874500905631764) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 51131384602653) (lf 878300895061114926) (lf 51131384602653) (lf 51131384602653)) (node (lf 33539064504349) (lf 8486403086197690269736) (lf 33539064504349) (lf 33539064504349)) (node (lf 9371954918371161129118) (lf 1071986465699643500) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 70927023841401) (lf 8781641055673546145818) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 53330676293657) (lf 1135024766928781398) (lf 53330676293657) (lf 53330676293657)) (node (lf 869299194305118368) (lf 9298023799943902789678) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 57731273498697) (lf 8781496930589865377800) (lf 57731273498697) (lf 57731273498697)) (node (lf 3309861) (lf 990882084149723172) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1335429) (lf 3522871) (lf 9445804912619148918820) (lf 1335429)) (node (lf 15235063971) (lf 9297870665461944008728) (lf 15235063971) (lf 15235063971)) (node (lf 12027736546106405347334) (lf 9298185932829023305780) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 16712016073) (lf 8560289124092278980616) (lf 16712016073) (lf 16712016073))) (node (node (lf 3154370575) (lf 3211625) (lf 8781695136252470034526) (lf 3154370575)) (node (lf 15772115119) (lf 8412471988117571960860) (lf 15772115119) (lf 15772115119)) (node (lf 1744981) (lf 9372081013107238862932) (lf 1744981) (lf 1744981)) (node (lf 2007219) (lf 8781541969884674048014) (lf 2007219) (lf 2007219))) (node (node (lf 1253401) (lf 1008913529384468508) (lf 1253401) (lf 1253401)) (node (lf 1564851) (lf 8412679154799943008286) (lf 1564851) (lf 1564851)) (node (lf 53332555767837) (lf 846775147242684452) (lf 53332555767837) (lf 53332555767837)) (node (lf 16846250171) (lf 8781641052375011262484) (lf 16846250171) (lf 16846250171))) (node (node (lf 1302559) (lf 1116999922052169780) (lf 1302559) (lf 1302559)) (node (lf 139100906021037) (lf 9150620980841263448104) (lf 139100906021037) (lf 139100906021037)) (node (lf 17248821471) (lf 7305577260705321746440) (lf 17248821471) (lf 17248821471)) (node (lf 141304224751841) (lf 8560136014899087638560) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 1122437) (lf 3195205) (lf 9445723861019995635772) (lf 1122437)) (node (lf 99517413531813) (lf 9150359763266782461976) (lf 99517413531813) (lf 99517413531813)) (node (lf 57730333745161) (lf 9298167921729048674362) (lf 57730333745161) (lf 57730333745161)) (node (lf 2056427) (lf 8117234003248553295886) (lf 2056427) (lf 2056427))) (node (node (lf 10134659219) (lf 3391859) (lf 10134659219) (lf 10134659219)) (node (lf 12684992677) (lf 7084387479601361141788) (lf 12684992677) (lf 12684992677)) (node (lf 103367511432038939215151126) (lf 806234502379896840) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8389566549) (lf 8707908115977032499214) (lf 8389566549) (lf 8389566549))) (node (node (lf 828750302635278484) (lf 1026927928028200990) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 4362543129) (lf 8412499016312405999656) (lf 4362543129) (lf 4362543129)) (node (lf 139103053717661) (lf 1044938479656304700) (lf 139103053717661) (lf 139103053717661)) (node (lf 141304224719069) (lf 8781370839695903424538) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 105014166282383) (lf 1008913531800387648) (lf 105014166282383) (lf 105014166282383)) (node (lf 8523358271) (lf 8265006130714777223212) (lf 8523358271) (lf 8523358271)) (node (lf 59930430971941) (lf 8707556831907562078216) (lf 59930430971941) (lf 59930430971941)) (node (lf 3211535) (lf 1153009474127724576) (lf 3211535) (lf 3211535)))) (node (node (node (lf 11208351879) (lf 3342667) (lf 8191345269503022563398) (lf 11208351879)) (node (lf 6912548903) (lf 8412616101106624823320) (lf 6912548903) (lf 6912548903)) (node (lf 128657491869890) (lf 9371954901322555981888) (lf 128657491869890) (lf 128657491869890)) (node (lf 1957999) (lf 6051252710184853962766) (lf 1957999) (lf 1957999))) (node (node (lf 99516071190675) (lf 3539325) (lf 99516071190675) (lf 99516071190675)) (node (lf 368681) (lf 9150539909450900865052) (lf 368681) (lf 368681)) (node (lf 48934106505241) (lf 891811142040076302) (lf 48934106505241) (lf 48934106505241)) (node (lf 974951) (lf 8117288049742616723476) (lf 974951) (lf 974951))) (node (node (lf 981886983952629915) (lf 1116999921246863400) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 11584834534455804051482) (lf 9150422822457658785832) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 105785658228184424395685918) (lf 120958292295768) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 115457138711704186634616894) (lf 891797394520850458) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 35736342749213) (lf 1144024269602144328) (lf 35736342749213) (lf 35736342749213)) (node (lf 17114325151) (lf 7822230230848925761582) (lf 17114325151) (lf 17114325151)) (node (lf 61029942616135) (lf 8117306057544056471560) (lf 61029942616135) (lf 61029942616135)) (node (lf 3244315) (lf 846766895805202468) (lf 3244315) (lf 3244315)))) (node (node (node (lf 756688309476966532) (lf 3211615) (lf 1071978764487606360) (lf 756688309476966532)) (node (lf 7046766601) (lf 6198817663272125448220) (lf 7046766601) (lf 7046766601)) (node (lf 16040714439) (lf 9150611991234194735176) (lf 16040714439) (lf 16040714439)) (node (lf 16040960233) (lf 8707601871202370748430) (lf 16040960233) (lf 16040960233))) (node (node (lf 7822230218758660702340) (lf 878307490654584856) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 93091568007182266614972436) (lf 9372080982320913285148) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 6376104027) (lf 846775146571595802) (lf 6376104027) (lf 6376104027)) (node (lf 9445854497302812360888) (lf 8191201126827155750932) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10805813403) (lf 954870335063883822) (lf 10805813403) (lf 10805813403)) (node (lf 68723570860061) (lf 7896161319033439420456) (lf 68723570860061) (lf 68723570860061)) (node (lf 70925010329693) (lf 5460875831733246869512) (lf 70925010329693) (lf 70925010329693)) (node (lf 70927023808577) (lf 8707908122574102265882) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 123705863954589) (lf 1117015865977405536) (lf 123705863954589) (lf 123705863954589)) (node (lf 1153027620231119008) (lf 9298113871936450363438) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 57731273269289) (lf 8191246156226359771144) (lf 57731273269289) (lf 57731273269289)) (node (lf 3522857) (lf 1071946878650351652) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 1597575) (lf 3506491) (lf 8781541995173441486908) (lf 1597575)) (node (lf 29140078370853) (lf 7084306412609045069848) (lf 29140078370853) (lf 29140078370853)) (node (lf 8486430125394151096454) (lf 9371846811632964010042) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9150634525732254580904) (lf 8707908112678497615880) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 95668115988614) (lf 3195245) (lf 9445795942803289505896) (lf 95668115988614)) (node (lf 128655344107682) (lf 7822194192156302082076) (lf 128655344107682) (lf 128655344107682)) (node (lf 6241820693) (lf 9371954913417183887446) (lf 6241820693) (lf 6241820693)) (node (lf 2056403) (lf 1062927584633487374) (lf 2056403) (lf 2056403))) (node (node (lf 48930482233353) (lf 1135014318951071772) (lf 48930482233353) (lf 48930482233353)) (node (lf 1564823) (lf 6641602578033813061672) (lf 1564823) (lf 1564823)) (node (lf 105180088500219139439820828) (lf 999897534573559844) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 70926889492573) (lf 9445732846229017837588) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 52228882915351) (lf 900827140340645946) (lf 52228882915351) (lf 52228882915351)) (node (lf 106115557073053) (lf 9150368781461153497132) (lf 106115557073053) (lf 106115557073053)) (node (lf 15101304993) (lf 8559955857719852957704) (lf 15101304993) (lf 15101304993)) (node (lf 17249018081) (lf 891800693055733792) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1351813) (lf 3342661) (lf 9445732868219250393148) (lf 1351813)) (node (lf 99517413499013) (lf 8264952076524132401176) (lf 99517413499013) (lf 99517413499013)) (node (lf 15638012041) (lf 9372062984415078187066) (lf 15638012041) (lf 15638012041)) (node (lf 13429788191944845590572) (lf 8781316789903305113614) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1220629) (lf 3408249) (lf 1220629) (lf 1220629)) (node (lf 7449468943) (lf 9150422815860589019164) (lf 7449468943) (lf 7449468943)) (node (lf 1108007568553951430) (lf 990890333439754248) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16980582645) (lf 9445795893325266255886) (lf 16980582645) (lf 16980582645))) (node (node (lf 1269787) (lf 1144021518340046878) (lf 1269787) (lf 1269787)) (node (lf 8120639513) (lf 6862999535715749363752) (lf 8120639513) (lf 8120639513)) (node (lf 1135028616763703452) (lf 1153024867290284083) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 139104664527037) (lf 8117306067439661121562) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 122606218076303) (lf 1135012667535654923) (lf 122606218076303) (lf 122606218076303)) (node (lf 4228243487) (lf 9371810775139363586092) (lf 4228243487) (lf 4228243487)) (node (lf 107598678076773038304280612) (lf 6936696422425988169736) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3195157) (lf 8781641058972081029152) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1122313) (lf 3424599) (lf 8707863110767084290118) (lf 1122313)) (node (lf 11342766215) (lf 8265096191712208519192) (lf 11342766215) (lf 11342766215)) (node (lf 1695823) (lf 9372062987713613070400) (lf 1695823) (lf 1695823)) (node (lf 13503584176538449985582) (lf 8117288046444081840142) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 117110136283283) (lf 3506559) (lf 117110136283283) (lf 117110136283283)) (node (lf 434227) (lf 9371909845535072895004) (lf 434227) (lf 434227)) (node (lf 53332287332377) (lf 1062947927880466446) (lf 53332287332377) (lf 53332287332377)) (node (lf 2023655) (lf 8781370836397368541204) (lf 2023655) (lf 2023655))) (node (node (lf 18143888236565) (lf 878300894926897196) (lf 18143888236565) (lf 18143888236565)) (node (lf 12819341499) (lf 7822284270745919422504) (lf 12819341499) (lf 12819341499)) (node (lf 140202833862815) (lf 1062970470351863900) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304358756543) (lf 990876586591584282) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 4362346527) (lf 1035944475614822484) (lf 4362346527) (lf 4362346527)) (node (lf 4362575905) (lf 7084387489496965791790) (lf 4362575905) (lf 4362575905)) (node (lf 131407277777095) (lf 8781388844198808289288) (lf 131407277777095) (lf 131407277777095)) (node (lf 3490077) (lf 8707709969688055742500) (lf 3490077) (lf 3490077)))) (node (node (node (lf 900812294652502150) (lf 3318163) (lf 1153049056546455640) (lf 900812294652502150)) (node (lf 101716168319113) (lf 8264852999531353325596) (lf 101716168319113) (lf 101716168319113)) (node (lf 16040714383) (lf 9298276015816687157320) (lf 16040714383) (lf 16040714383)) (node (lf 2105583) (lf 846754801177296910) (lf 2105583) (lf 2105583))) (node (node (lf 2080579607) (lf 1008913529116033048) (lf 2080579607) (lf 2080579607)) (node (lf 9002857885867424759956) (lf 9297915704756752678942) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14832853203) (lf 806234503990509600) (lf 14832853203) (lf 14832853203)) (node (lf 2056315) (lf 891794095985967124) (lf 2056315) (lf 2056315))) (node (node (lf 12684861595) (lf 1035935128356700206) (lf 12684861595) (lf 12684861595)) (node (lf 68723839311901) (lf 9298113868637915480104) (lf 68723839311901) (lf 68723839311901)) (node (lf 70925010329633) (lf 6936615357632695353352) (lf 70925010329633) (lf 70925010329633)) (node (lf 70926889394241) (lf 7305649331493499338784) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 106113677893785) (lf 1117018065000661092) (lf 106113677893785) (lf 106113677893785)) (node (lf 1859779) (lf 9298185929530488422446) (lf 1859779) (lf 1859779)) (node (lf 66527500509225) (lf 9445624753240890982408) (lf 66527500509225) (lf 66527500509225)) (node (lf 3326257) (lf 8707854084876131860516) (lf 3326257) (lf 3326257)))))) (node (node (node (node (node (lf 286725) (lf 3506485) (lf 8781650068370359042084) (lf 286725)) (node (lf 1008894837821505688) (lf 1144040762276560998) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1459221259950292996) (lf 9298023803242437673012) (lf 1459221259950292996) (lf 1459221259950292996)) (node (lf 15638257865) (lf 1071931485487562760) (lf 15638257865) (lf 15638257865))) (node (node (lf 11544002692) (lf 3514795) (lf 8707863122861712195676) (lf 11544002692)) (node (lf 1044928033423917192) (lf 6420223628153316507676) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 5839167571) (lf 9150548947436481200212) (lf 5839167571) (lf 5839167571)) (node (lf 140753462198504) (lf 8781496933888400261134) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 10268893319) (lf 878288799225069596) (lf 10268893319) (lf 10268893319)) (node (lf 319511) (lf 9298023791147809767454) (lf 319511) (lf 319511)) (node (lf 14967070875) (lf 1112510064977739808) (lf 14967070875) (lf 14967070875)) (node (lf 17114833147) (lf 999880487445659668) (lf 17114833147) (lf 17114833147))) (node (node (lf 14832378013) (lf 878307492533633076) (lf 14832378013) (lf 14832378013)) (node (lf 106115557187765) (lf 9150593959243499175976) (lf 106115557187765) (lf 106115557187765)) (node (lf 106390194929471084095537184) (lf 8707502788712033533960) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 17249067261) (lf 8707601881097975398432) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 1089541) (lf 3350935) (lf 1062952873400926268) (lf 1089541)) (node (lf 88255274414894044227608610) (lf 8412471985918548705304) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4899528713) (lf 9298113878533520130106) (lf 4899528713) (lf 4899528713)) (node (lf 8255299691) (lf 9445804897225986129928) (lf 8255299691) (lf 8255299691))) (node (node (lf 2214715401) (lf 3162479) (lf 2214715401) (lf 2214715401)) (node (lf 7315365933) (lf 8412499009715336232988) (lf 7315365933) (lf 7315365933)) (node (lf 1098999269653364884) (lf 9372063005305799114848) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9224480056518695862450) (lf 8707854072781503954958) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 84628054252200188107194376) (lf 878300893987373086) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 9076653869361316282518) (lf 8486276985408123666472) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 123709890977949) (lf 1071955128611618852) (lf 123709890977949) (lf 123709890977949)) (node (lf 114852675792889672658288700) (lf 6051252716781923729434) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 86441664369572614550798350) (lf 1035935129162006586) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 139100905971869) (lf 7084387488397454164012) (lf 139100905971869) (lf 139100905971869)) (node (lf 7181475939) (lf 6051225685288554807304) (lf 7181475939) (lf 7181475939)) (node (lf 3260675) (lf 8781541979780278698016) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4764803079) (lf 3293511) (lf 9445804925813288452156) (lf 4764803079)) (node (lf 8412526040113757855906) (lf 7822284261949826400280) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12175328519692063703050) (lf 8412670166292385923136) (lf 12175328519692063703050) (lf 12175328519692063703050)) (node (lf 16980484331) (lf 7305604285601620901902) (lf 16980484331) (lf 16980484331))) (node (node (lf 83417800140907063963435012) (lf 3539321) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1071961176664227982) (lf 8265042150715703230492) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 53332287348821) (lf 1071955126732570632) (lf 53332287348821) (lf 53332287348821)) (node (lf 16980549845) (lf 8191048004439824875540) (lf 16980549845) (lf 16980549845))) (node (node (lf 87421711769747) (lf 878307491728326696) (lf 87421711769747) (lf 87421711769747)) (node (lf 12953526441) (lf 9150395800859894513704) (lf 12953526441) (lf 12953526441)) (node (lf 69825498701911) (lf 135802974306374) (lf 69825498701911) (lf 69825498701911)) (node (lf 9445872513900345000124) (lf 9445471640749164757018) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 8191210140627843104918) (lf 963880284506996808) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12953575583) (lf 9150539918246993887276) (lf 12953575583) (lf 12953575583)) (node (lf 1062977070778040484) (lf 8560009900915381501960) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3375385) (lf 9445732852826087604256) (lf 3375385) (lf 3375385)))) (node (node (node (lf 40134926082057) (lf 3178845) (lf 999920069864292440) (lf 40134926082057)) (node (lf 15503581351) (lf 8265105198911463276568) (lf 15503581351) (lf 15503581351)) (node (lf 6375989263) (lf 9371900862525073948744) (lf 6375989263) (lf 6375989263)) (node (lf 17114718439) (lf 9445453619753585475598) (lf 17114718439) (lf 17114718439))) (node (node (lf 117108257235077) (lf 116561319460875) (lf 117108257235077) (lf 117108257235077)) (node (lf 1466531) (lf 9371954881531346681884) (lf 1466531) (lf 1466531)) (node (lf 53332287234073) (lf 98416223518740) (lf 53332287234073) (lf 53332287234073)) (node (lf 66527500640313) (lf 8117306064141126238228) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 51131384569883) (lf 1116999921515298860) (lf 51131384569883) (lf 51131384569883)) (node (lf 35738222026797) (lf 9371810772940340330536) (lf 35738222026797) (lf 35738222026797)) (node (lf 9371954918371161194702) (lf 1062977067421630568) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 9445881518900173848766) (lf 1153006175592841242) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 53330676293661) (lf 1026938375871692886) (lf 53330676293661) (lf 53330676293661)) (node (lf 141300197744801) (lf 9150422825756193669166) (lf 141300197744801) (lf 141300197744801)) (node (lf 9076870067985174806694) (lf 8191201120230085984264) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3178789) (lf 8707755005684329529380) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 9518673074317735018500) (lf 3424567) (lf 9445777891021384646692) (lf 9518673074317735018500)) (node (lf 1335331) (lf 6641530511643681980440) (lf 1335331) (lf 1335331)) (node (lf 56630687899719) (lf 8265096207105371308084) (lf 56630687899719) (lf 56630687899719)) (node (lf 15638241449) (lf 8707854069482969071624) (lf 15638241449) (lf 15638241449))) (node (node (lf 11544002692) (lf 3457383) (lf 8781713149551467921500) (lf 11544002692)) (node (lf 12550791341) (lf 7379454319987958022172) (lf 12550791341) (lf 12550791341)) (node (lf 14430134419) (lf 9298167936022699835476) (lf 14430134419) (lf 14430134419)) (node (lf 2056437) (lf 8191246159524894654478) (lf 2056437) (lf 2056437))) (node (node (lf 10671546503) (lf 878304192388087836) (lf 10671546503) (lf 10671546503)) (node (lf 1515687) (lf 8412670147600688250910) (lf 1515687) (lf 1515687)) (node (lf 1810525) (lf 1112518861070893088) (lf 1810525) (lf 1810525)) (node (lf 17114816747) (lf 1153002877057957908) (lf 17114816747) (lf 17114816747))) (node (node (lf 121508719730837) (lf 1008913530995081268) (lf 121508719730837) (lf 121508719730837)) (node (lf 103916399665325) (lf 9150611973642008690728) (lf 103916399665325) (lf 103916399665325)) (node (lf 15101321437) (lf 5903624711100845686792) (lf 15101321437) (lf 15101321437)) (node (lf 17249067233) (lf 846764696781946912) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 2483200005) (lf 3522881) (lf 8560280145480326545468) (lf 2483200005)) (node (lf 95119098552483) (lf 7084324427007554584600) (lf 95119098552483) (lf 95119098552483)) (node (lf 7047159881) (lf 8412724206189379584058) (lf 7047159881) (lf 7047159881)) (node (lf 16040943843) (lf 6936642382528994508814) (lf 16040943843) (lf 16040943843))) (node (node (lf 149535728975880) (lf 3285391) (lf 149535728975880) (lf 149535728975880)) (node (lf 1548461) (lf 7084360458003596869660) (lf 1548461) (lf 1548461)) (node (lf 1761367) (lf 806222407751811080) (lf 1761367) (lf 1761367)) (node (lf 8121131093) (lf 8707863079980758712334) (lf 8121131093) (lf 8121131093))) (node (node (lf 101715094446217) (lf 954870333990141982) (lf 101715094446217) (lf 101715094446217)) (node (lf 3825639449) (lf 6641611585233067819048) (lf 3825639449) (lf 3825639449)) (node (lf 139103322218709) (lf 1112510066856788028) (lf 139103322218709) (lf 139103322218709)) (node (lf 139105067180221) (lf 8117288053041151606810) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 122606352326811) (lf 900827140743299136) (lf 122606352326811) (lf 122606352326811)) (node (lf 4362592315) (lf 7379562415175108132908) (lf 4362592315) (lf 4362592315)) (node (lf 15504007331) (lf 8117261021547782684680) (lf 15504007331) (lf 15504007331)) (node (lf 3383707) (lf 1044923081460219936) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11208302727) (lf 3244363) (lf 1062958370959065158) (lf 11208302727)) (node (lf 8412526040113757855876) (lf 9371810764144247308312) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1794243) (lf 8486511185782886891584) (lf 1794243) (lf 1794243)) (node (lf 16980484269) (lf 8707556835206096961550) (lf 16980484269) (lf 16980484269))) (node (node (lf 83418980840616371454885892) (lf 3391869) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4362461225) (lf 9371846795140289593372) (lf 4362461225) (lf 4362461225)) (node (lf 66526963769431) (lf 1112477078420455438) (lf 66526963769431) (lf 66526963769431)) (node (lf 16443416757) (lf 6936696429023057936404) (lf 16443416757) (lf 16443416757))) (node (node (lf 120409073901723) (lf 1008913530189774888) (lf 120409073901723) (lf 120409073901723)) (node (lf 16711622825) (lf 7822257249148155150376) (lf 16711622825) (lf 16711622825)) (node (lf 105785658228184424664186958) (lf 1071965574978715718) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 2089087) (lf 8707709964190497603610) (lf 2089087) (lf 2089087))) (node (node (lf 1318945) (lf 1117002671837872200) (lf 1318945) (lf 1318945)) (node (lf 17114325179) (lf 9371954890327439704108) (lf 17114325179) (lf 17114325179)) (node (lf 1892455) (lf 6936714436824497684488) (lf 1892455) (lf 1892455)) (node (lf 3522841) (lf 8781713116566119088160) (lf 3522841) (lf 3522841)))) (node (node (node (lf 92919001325701) (lf 3293533) (lf 1153042459476590680) (lf 92919001325701)) (node (lf 2751766537) (lf 9298167903037351002136) (lf 2751766537) (lf 2751766537)) (node (lf 1958095) (lf 9298167929425630068808) (lf 1958095) (lf 1958095)) (node (lf 131407411994799) (lf 8117306060842591354894) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 6641530511650192507012) (lf 878297595049787416) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 33538661720085) (lf 9150620974244193681436) (lf 33538661720085) (lf 33538661720085)) (node (lf 103971162662587912732344344) (lf 1071955127537877012) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 113643491687329514818043960) (lf 8781388850795878055956) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 51131384569877) (lf 878304193596047406) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723570860085) (lf 9150485872852442087464) (lf 68723570860085) (lf 68723570860085)) (node (lf 9371954918370892693662) (lf 1112519965682810988) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 70927023841377) (lf 8707863086577828479002) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 6510092321) (lf 1144031966183538774) (lf 6510092321) (lf 6510092321)) (node (lf 1153027620231151800) (lf 9371846805035894243374) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 57731273498665) (lf 9445579717244617195528) (lf 57731273498665) (lf 57731273498665)) (node (lf 3326245) (lf 999889283538681892) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1597573) (lf 3359035) (lf 891816086218522684) (lf 1597573)) (node (lf 1368227) (lf 6346436649659320827928) (lf 1368227) (lf 1368227)) (node (lf 127008023060679) (lf 9372080995515052818484) (lf 127008023060679) (lf 127008023060679)) (node (lf 16712016041) (lf 8707863076682223829000) (lf 16712016041) (lf 16712016041))) (node (node (lf 5301854223) (lf 3228009) (lf 9445777922907221852254) (lf 5301854223)) (node (lf 102266259734690) (lf 8486258964412544385052) (lf 102266259734690) (lf 102266259734690)) (node (lf 6241853525) (lf 8486511197877514797142) (lf 6241853525) (lf 6241853525)) (node (lf 2056439) (lf 990869989521817614) (lf 2056439) (lf 2056439))) (node (node (lf 18143619751945) (lf 1026927927893983260) (lf 18143619751945) (lf 18143619751945)) (node (lf 1466535) (lf 8412724190796216795166) (lf 1466535) (lf 1466535)) (node (lf 68725987057693) (lf 891811143516471332) (lf 68725987057693) (lf 68725987057693)) (node (lf 16846119099) (lf 9445723839029763080212) (lf 16846119099) (lf 16846119099))) (node (node (lf 18144022454287) (lf 1135014320561684532) (lf 18144022454287) (lf 18144022454287)) (node (lf 139100906021021) (lf 9298194933431208296488) (lf 139100906021021) (lf 139100906021021)) (node (lf 15101321377) (lf 666607517547266056) (lf 15101321377) (lf 15101321377)) (node (lf 141304224751809) (lf 8707709967489032486944) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 10000343173) (lf 3227973) (lf 8560289152679581302844) (lf 10000343173)) (node (lf 95119098552453) (lf 9371720692151699734552) (lf 95119098552453) (lf 95119098552453)) (node (lf 15638012103) (lf 9371954898024021098554) (lf 15638012103) (lf 15638012103)) (node (lf 1941613) (lf 8191020979543525720078) (lf 1941613) (lf 1941613))) (node (node (lf 10403094675) (lf 3539315) (lf 10403094675) (lf 10403094675)) (node (lf 15906218149) (lf 7822257242551085383708) (lf 15906218149) (lf 15906218149)) (node (lf 103367511405016791359471638) (lf 846775145363636232) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8389566517) (lf 8781695092272004923406) (lf 8389566517) (lf 8389566517))) (node (node (lf 828746454143238280) (lf 1035935127282958366) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 8120705081) (lf 8486285992607378423848) (lf 8120705081) (lf 8120705081)) (node (lf 1135030266232520916) (lf 1062952878165819452) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 141304224653533) (lf 9445453626350655242266) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 122606352326799) (lf 1026927930309902400) (lf 122606352326799) (lf 122606352326799)) (node (lf 4228341807) (lf 8412580083304722071596) (lf 4228341807) (lf 4228341807)) (node (lf 7047258149) (lf 8781343808202534502408) (lf 7047258149) (lf 7047258149)) (node (lf 3326223) (lf 8191345248612301635616) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13355835527) (lf 3490133) (lf 8560280150977884684358) (lf 13355835527)) (node (lf 6912598055) (lf 9298059816646293913624) (lf 6912598055) (lf 6912598055)) (node (lf 761933) (lf 9298185939426093072448) (lf 761933) (lf 761933)) (node (lf 69826438324327) (lf 6936696425724523053070) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 117108257235091) (lf 3359103) (lf 117108257235091) (lf 117108257235091)) (node (lf 532525) (lf 9298113862040845713436) (lf 532525) (lf 532525)) (node (lf 66526426882073) (lf 990890333842407438) (lf 66526426882073) (lf 66526426882073)) (node (lf 974935) (lf 8191075026037589147668) (lf 974935) (lf 974935))) (node (node (lf 981886983818403986) (lf 1135014319756378152) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 11585104751533025091634) (lf 9297996775047603634216) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 123710025195679) (lf 135804584968280) (lf 123710025195679) (lf 123710025195679)) (node (lf 115457138711701987074490430) (lf 8191246166121964421146) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 2214846489) (lf 963886881576763476) (lf 2214846489) (lf 2214846489)) (node (lf 1581121) (lf 8412526041208705155118) (lf 1581121) (lf 1581121)) (node (lf 61029942616103) (lf 8191093033839028895752) (lf 61029942616103) (lf 61029942616103)) (node (lf 3277083) (lf 8117414159328276348964) (lf 3277083) (lf 3277083)))) (node (node (node (lf 900803497552822404) (lf 3244383) (lf 1153043558988234840) (lf 900803497552822404)) (node (lf 89464347826474012186542088) (lf 6862900449926877265948) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 13893165199) (lf 9371972920119112007752) (lf 13893165199) (lf 13893165199)) (node (lf 17248936173) (lf 8781388847497343172622) (lf 17248936173) (lf 17248936173))) (node (node (lf 7822230220957683957892) (lf 900827138058944536) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 134702322458773) (lf 6862945487022662680606) (lf 134702322458773) (lf 134702322458773)) (node (lf 6241869851) (lf 891811142845382682) (lf 6241869851) (lf 6241869851)) (node (lf 1153058410315284664) (lf 8707709960891962720276) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 103914654638235) (lf 963877534318641198) (lf 103914654638235) (lf 103914654638235)) (node (lf 35738221977645) (lf 8265096200508301541416) (lf 35738221977645) (lf 35738221977645)) (node (lf 53332690051105) (lf 5682236760618164142088) (lf 53332690051105) (lf 53332690051105)) (node (lf 70927023611969) (lf 8781713113267584204826) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 106113677910169) (lf 1135030264486920288) (lf 106113677910169) (lf 106113677910169)) (node (lf 1153027620096901280) (lf 9371900848231422787630) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 66527500738633) (lf 8560181037701221892104) (lf 66527500738633) (lf 66527500738633)) (node (lf 3457327) (lf 1153011673150980132) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1335443) (lf 3522875) (lf 9445624781828193304636) (lf 1335443)) (node (lf 55528357437477) (lf 7379454317788934766616) (lf 55528357437477) (lf 55528357437477)) (node (lf 8486466157489704943750) (lf 8265096210403906191418) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925227) (lf 8781695088973470040072) (lf 1925227) (lf 1925227))) (node (node (lf 113260302033030) (lf 3244397) (lf 113260302033030) (lf 113260302033030)) (node (lf 128655344124066) (lf 8264916049926136627228) (lf 128655344124066) (lf 128655344124066)) (node (lf 102762974726248130400632852) (lf 9150621006130030886998) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2056371) (lf 1071934784022446094) (lf 2056371) (lf 2056371))) (node (node (lf 84626873552489231146975240) (lf 1144021518205829148) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 2023615) (lf 7084324435803647606824) (lf 2023615) (lf 2023615)) (node (lf 105181121531399715726983196) (lf 1044933530847346724) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 70926889492541) (lf 8707908119275567382548) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 52228882915343) (lf 954870335869190202) (lf 52228882915343) (lf 52228882915343)) (node (lf 139101174472877) (lf 6862999537914772619308) (lf 139101174472877) (lf 139101174472877)) (node (lf 141302345474209) (lf 8707529810309797806088) (lf 141302345474209) (lf 141302345474209)) (node (lf 17249018049) (lf 8117459193125526880288) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 11074183301) (lf 3162439) (lf 8707908141265799938108) (lf 11074183301)) (node (lf 125906229502117) (lf 8412526029114077249560) (lf 125906229502117) (lf 125906229502117)) (node (lf 127556839325832) (lf 7822320312737077985344) (lf 127556839325832) (lf 127556839325832)) (node (lf 13429720636300764741676) (lf 9445399576558056931342) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 29139004497941) (lf 3424633) (lf 29139004497941) (lf 29139004497941)) (node (lf 11142328850567594819598) (lf 9297996768450533867548) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1108007568553951382) (lf 999897532694511624) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16712114405) (lf 9445804900524521013262) (lf 16712114405) (lf 16712114405))) (node (node (lf 32437673631771) (lf 878296496611885096) (lf 32437673631771) (lf 32437673631771)) (node (lf 12953526453) (lf 7084360464600666636328) (lf 12953526453) (lf 12953526453)) (node (lf 1135030266232471708) (lf 1153024870713393212) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 139104664395965) (lf 8191093043734633545754) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 122606218043535) (lf 1135014321366990912) (lf 122606218043535) (lf 122606218043535)) (node (lf 8523341871) (lf 9150485875051465343020) (lf 8523341871) (lf 8523341871)) (node (lf 134705812644005) (lf 7305631303900850290696) (lf 134705812644005) (lf 134705812644005)) (node (lf 3227925) (lf 9445723845626832846880) (lf 3227925) (lf 3227925)))) (node (node (node (lf 2751537159) (lf 3490135) (lf 8781650087062056714310) (lf 2751537159)) (node (lf 15503532199) (lf 8412670144302153367576) (lf 15503532199) (lf 15503532199)) (node (lf 6375989319) (lf 9372081002112122585152) (lf 6375989319) (lf 6375989319)) (node (lf 13503584176538181550126) (lf 8191075022739054264334) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 86321931657349) (lf 3539327) (lf 86321931657349) (lf 86321931657349)) (node (lf 483379) (lf 8412724189696705167388) (lf 483379) (lf 483379)) (node (lf 66526426865737) (lf 1071955127135223822) (lf 66526426865737) (lf 66526426865737)) (node (lf 2023639) (lf 9445453623052120358932) (lf 2023639) (lf 2023639))) (node (node (lf 33537319477275) (lf 878307491996762156) (lf 33537319477275) (lf 33537319477275)) (node (lf 16845873339) (lf 8265006128515753967656) (lf 16845873339) (lf 16845873339)) (node (lf 122610245099679) (lf 1112518865097424988) (lf 122610245099679) (lf 122610245099679)) (node (lf 140203773386943) (lf 999883785980543002) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 6509830175) (lf 1117009268907638868) (lf 6509830175) (lf 6509830175)) (node (lf 8657575997) (lf 7822257252446690033710) (lf 8657575997) (lf 8657575997)) (node (lf 9076870068535266394310) (lf 9445471630853560107016) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3522845) (lf 9445579732637779984420) (lf 3522845) (lf 3522845)))) (node (node (node (lf 900812294652502148) (lf 3342687) (lf 1071986461069115480) (lf 900812294652502148)) (node (lf 128104447385737) (lf 9150296715071022415900) (lf 128104447385737) (lf 128104447385737)) (node (lf 1695945) (lf 9372062992111659581512) (lf 1695945) (lf 1695945)) (node (lf 17248919785) (lf 8117414147233648443406) (lf 17248919785) (lf 17248919785))) (node (node (lf 5838675991) (lf 1026927927625547800) (lf 5838675991) (lf 5838675991)) (node (lf 9002839869819446395028) (lf 9297969747952281223198) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16846135515) (lf 846775146974248992) (lf 16846135515) (lf 16846135515)) (node (lf 8523849851) (lf 8117459186528457113620) (lf 8523849851) (lf 8523849851))) (node (node (lf 14832345243) (lf 1116999921649516590) (lf 14832345243) (lf 14832345243)) (node (lf 68723570810925) (lf 8265105207707556298792) (lf 68723570810925) (lf 68723570810925)) (node (lf 70925010313305) (lf 639585919782993928) (lf 70925010313305) (lf 70925010313305)) (node (lf 70926620958785) (lf 738678305724858400) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 123705863938201) (lf 1135032463510175844) (lf 123705863938201) (lf 123705863938201)) (node (lf 6778691657) (lf 9371972905825460846638) (lf 6778691657) (lf 6778691657)) (node (lf 13282128667113555558440) (lf 990866690986934280) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3375413) (lf 8781641061171104284708) (lf 3375413) (lf 3375413)))))) (node (node (node (node (node (lf 155655) (lf 3522869) (lf 9445732855025110859812) (lf 155655)) (node (lf 1008911880453079196) (lf 1135043458626453624) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1459221260487163908) (lf 7822320306140008218676) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 15638257833) (lf 1152996279988191240) (lf 15638257833) (lf 15638257833))) (node (node (lf 1278084) (lf 3539301) (lf 9445732885811436437596) (lf 1278084)) (node (lf 1044936279962468488) (lf 6641584557038233780252) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 14430150867) (lf 8412724220483030745172) (lf 14430150867) (lf 14430150867)) (node (lf 1007699) (lf 9445579720543152078862) (lf 1007699) (lf 1007699))) (node (node (lf 14429659287) (lf 878294296783290396) (lf 14429659287) (lf 14429659287)) (node (lf 93696104730989123072213014) (lf 7822320294045380313118) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14698569883) (lf 1112511164489383968) (lf 14698569883) (lf 14698569883)) (node (lf 16980599019) (lf 1044916484390453268) (lf 16980599019) (lf 16980599019))) (node (node (lf 121508719763613) (lf 900827139937992756) (lf 121508719763613) (lf 121508719763613)) (node (lf 106115557187757) (lf 9298167911833444024360) (lf 106115557187757) (lf 106115557187757)) (node (lf 12987084341976450695200) (lf 8781289765007005958152) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 141304359002337) (lf 8781388857392947822624) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1409359877) (lf 3375425) (lf 1071960072789884988) (lf 1409359877)) (node (lf 88255274378863047984037892) (lf 9150341748868272947224) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57730333745223) (lf 9371900854828492554298) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040960235) (lf 5682263785514463297550) (lf 16040960235) (lf 16040960235))) (node (node (lf 122889) (lf 3211631) (lf 122889) (lf 122889)) (node (lf 59927477723173) (lf 9150368772665060474908) (lf 59927477723173) (lf 59927477723173)) (node (lf 134154714497172) (lf 9372081019704308629600) (lf 134154714497172) (lf 134154714497172)) (node (lf 2007157) (lf 8781641049076476379150) (lf 2007157) (lf 2007157))) (node (node (lf 88520954929301) (lf 878304192522305566) (lf 88520954929301) (lf 88520954929301)) (node (lf 1515577) (lf 9150359772062875484200) (lf 1515577) (lf 1515577)) (node (lf 139103053766869) (lf 1153019921904435236) (lf 139103053766869) (lf 139103053766869)) (node (lf 141304224768237) (lf 6936696432321592819738) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 86441664369572614550765582) (lf 1116999922454822970) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 139100905906333) (lf 8264979109117012951084) (lf 139100905906333) (lf 139100905906333)) (node (lf 7181492323) (lf 6936669400828223897608) (lf 7181492323) (lf 7181492323)) (node (lf 3318163) (lf 9445624766435030515744) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4764852231) (lf 3342663) (lf 990900775847395398) (lf 4764852231)) (node (lf 8412490009117514285188) (lf 8265006119719660945432) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1695939) (lf 9298113881832055013440) (lf 1695939) (lf 1695939)) (node (lf 139104127639725) (lf 693632413846421518) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 83418980732527781374738436) (lf 3187075) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3154485289) (lf 8486403079600620503068) (lf 3154485289) (lf 3154485289)) (node (lf 48934106603593) (lf 1153019920025387016) (lf 48934106603593) (lf 48934106603593)) (node (lf 16980549813) (lf 8707556838504631844884) (lf 16980549813) (lf 16980549813))) (node (node (lf 102815008792731) (lf 900827139132686376) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953526425) (lf 9297969753449839362088) (lf 12953526425) (lf 12953526425)) (node (lf 53332690001951) (lf 990900781685899334) (lf 53332690001951) (lf 53332690001951)) (node (lf 9445872513899808129212) (lf 846761398247063578) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 8191210140627843104910) (lf 1008916280780783688) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 17114341567) (lf 9298113870836938735660) (lf 17114341567) (lf 17114341567)) (node (lf 1099005867797004452) (lf 8707583853505326350344) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3408153) (lf 8707908125872637149216) (lf 3408153) (lf 3408153)))) (node (node (node (lf 79791760605869319544422404) (lf 3195229) (lf 1044956066809086040) (lf 79791760605869319544422404)) (node (lf 15503515783) (lf 9150548914451132366872) (lf 15503515783) (lf 15503515783)) (node (lf 7449731087) (lf 8265105225299742343240) (lf 7449731087) (lf 7449731087)) (node (lf 16040911023) (lf 6936714440123032567822) (lf 16040911023) (lf 16040911023))) (node (node (lf 117110136316053) (lf 878287699444989976) (lf 117110136316053) (lf 117110136316053)) (node (lf 1466515) (lf 8486529180390187106332) (lf 1466515) (lf 1466515)) (node (lf 66526963769369) (lf 990890334245060628) (lf 66526963769369) (lf 66526963769369)) (node (lf 113643749955258445950943320) (lf 8191093040436098662420) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 33537319477269) (lf 1135014320024813612) (lf 33537319477269) (lf 33537319477269)) (node (lf 35738222026781) (lf 7822320299542938452008) (lf 35738222026781) (lf 35738222026781)) (node (lf 8265145767599913156766) (lf 1071984266676387944) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 9408965512754617893054) (lf 8560280126788628873242) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 4362346521) (lf 1035945575126450262) (lf 4362346521) (lf 4362346521)) (node (lf 141300197728417) (lf 8412580084404233699374) (lf 141300197728417) (lf 141300197728417)) (node (lf 1908841) (lf 8560136001704948105224) (lf 1908841) (lf 1908841)) (node (lf 3195173) (lf 8781541981979301953572) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1106053) (lf 3473719) (lf 8781713118765142343716) (lf 1106053)) (node (lf 11208532131) (lf 7379400274593406222360) (lf 11208532131) (lf 11208532131)) (node (lf 12027736550504854519879) (lf 9298122882434240004148) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 136904835899593) (lf 8781641045777941495816) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1171471) (lf 3539303) (lf 9445795936206219739228) (lf 1171471)) (node (lf 15772016813) (lf 7822176177757792567324) (lf 15772016813) (lf 15772016813)) (node (lf 14698569875) (lf 9298185950421209350228) (lf 14698569875) (lf 14698569875)) (node (lf 2007267) (lf 8560181040999756775438) (lf 2007267) (lf 2007267))) (node (node (lf 14429708439) (lf 878307490923020316) (lf 14429708439) (lf 14429708439)) (node (lf 1515671) (lf 9150539910550412492830) (lf 1515671) (lf 1515671)) (node (lf 68725718605909) (lf 1071955128343183392) (lf 68725718605909) (lf 68725718605909)) (node (lf 17114816731) (lf 8191345242015231868948) (lf 17114816731) (lf 17114816731))) (node (node (lf 14832607389) (lf 1026927929504596020) (lf 14832607389) (lf 14832607389)) (node (lf 103916399665309) (lf 9298185926231953539112) (lf 103916399665309) (lf 103916399665309)) (node (lf 141302345490653) (lf 6051198663690790535176) (lf 141302345490653) (lf 141302345490653)) (node (lf 17249067201) (lf 8117414157129253093408) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 172037) (lf 3547567) (lf 8707854098070271393852) (lf 172037)) (node (lf 99517413499043) (lf 7822194189957278826520) (lf 99517413499043) (lf 99517413499043)) (node (lf 5973286921) (lf 8486511182484352008250) (lf 5973286921) (lf 5973286921)) (node (lf 1958123) (lf 7305577264003856629774) (lf 1958123) (lf 1958123))) (node (node (lf 1204243) (lf 3309935) (lf 1204243) (lf 1204243)) (node (lf 15906349229) (lf 8412526031313100505116) (lf 15906349229) (lf 15906349229)) (node (lf 52232775721043) (lf 806225706286743560) (lf 52232775721043) (lf 52232775721043)) (node (lf 8121131061) (lf 8781650056275731136526) (lf 8121131061) (lf 8121131061))) (node (node (lf 6789122479188201341064) (lf 963877533244899358) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8120639541) (lf 6862972514117985091624) (lf 8120639541) (lf 8120639541)) (node (lf 123709890928797) (lf 999902483382517820) (lf 123709890928797) (lf 123709890928797)) (node (lf 139105067049149) (lf 8560009910810986151962) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 88521357582479) (lf 954870336271843392) (lf 88521357582479) (lf 88521357582479)) (node (lf 4362592303) (lf 7822284272944942678060) (lf 4362592303) (lf 4362592303)) (node (lf 1876069) (lf 8191047997842755108872) (lf 1876069) (lf 1876069)) (node (lf 3211529) (lf 1062937480238137376) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13355786375) (lf 3260747) (lf 1071965570348023878) (lf 13355786375)) (node (lf 1368103) (lf 7822320290746845429784) (lf 1368103) (lf 1368103)) (node (lf 1925315) (lf 9150593972437638709312) (lf 1925315) (lf 1925315)) (node (lf 139104127590573) (lf 8781343811501069385742) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 83418980840616371656237060) (lf 3416479) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 385065) (lf 8265096193911231774748) (lf 385065) (lf 385065)) (node (lf 53332287348761) (lf 806234502782550030) (lf 53332287348761) (lf 53332287348761)) (node (lf 991351) (lf 7305631310497920057364) (lf 991351) (lf 991351))) (node (node (lf 837756402579759250) (lf 1026927928699289640) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 16711622809) (lf 8264979106917989695528) (lf 16711622809) (lf 16711622809)) (node (lf 105784551419033653416149022) (lf 1153030368271532102) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 70927023726687) (lf 8781496940485470027802) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 18144022470681) (lf 1135017070347386952) (lf 18144022470681) (lf 18144022470681)) (node (lf 12819226783) (lf 9298276000423524368428) (lf 12819226783) (lf 12819226783)) (node (lf 57731273482311) (lf 7305649318299359805448) (lf 57731273482311) (lf 57731273482311)) (node (lf 3162395) (lf 9445795903220870905888) (lf 3162395) (lf 3162395)))) (node (node (node (lf 110511187370117) (lf 3342685) (lf 1044957166320730200) (lf 110511187370117)) (node (lf 7046766629) (lf 9371954879332323426328) (lf 7046766629) (lf 7046766629)) (node (lf 1695887) (lf 9371954905720602493000) (lf 1695887) (lf 1695887)) (node (lf 140203773452463) (lf 8191093037137563779086) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7822122132367603810436) (lf 878300893584719896) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 93091568025198314593337380) (lf 9298275991627431346204) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 103972048137830297449857048) (lf 1153019920830693396) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 113643749955258445145505848) (lf 846758099712180244) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10478164998020239958042) (lf 878307492130979886) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 33539064438813) (lf 9298059825442386935848) (lf 33539064438813) (lf 33539064438813)) (node (lf 1843297) (lf 1153051258992459884) (lf 1843297) (lf 1843297)) (node (lf 70927023841345) (lf 8781650062872800903194) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 88521357631641) (lf 1026943873429831776) (lf 88521357631641) (lf 88521357631641)) (node (lf 9445602264933595545760) (lf 8412670156396781273134) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 66527500755017) (lf 891787498916200456) (lf 66527500755017) (lf 66527500755017)) (node (lf 3375401) (lf 1044925280483475492) (lf 3375401) (lf 3375401))))) (node (node (node (node (lf 1204359) (lf 3391803) (lf 8191246184813662093372) (lf 1204359)) (node (lf 1351717) (lf 6641584554839210524696) (lf 1351717) (lf 1351717)) (node (lf 127008023044231) (lf 8412580091001303466042) (lf 127008023044231) (lf 127008023044231)) (node (lf 15638012073) (lf 8781650052977196253192) (lf 15638012073) (lf 15638012073))) (node (node (lf 81605370723245044522893318) (lf 3309929) (lf 9445795937305731367006) (lf 81605370723245044522893318)) (node (lf 128654538801314) (lf 9150341751067296202780) (lf 128654538801314) (lf 128654538801314)) (node (lf 51133264076821) (lf 9150593984532266614870) (lf 51133264076821) (lf 51133264076821)) (node (lf 2023603) (lf 999877188910776334) (lf 2023603) (lf 2023603))) (node (node (lf 48930482233365) (lf 1035935127148740636) (lf 48930482233365) (lf 48930482233365)) (node (lf 1466519) (lf 9298167906335885885470) (lf 1466519) (lf 1466519)) (node (lf 68725718556701) (lf 1112497970618089508) (lf 68725718556701) (lf 68725718556701)) (node (lf 9372081034554964132026) (lf 8707863083279293595668) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 52229017165851) (lf 1144021519816441908) (lf 52229017165851) (lf 52229017165851)) (node (lf 106115557138605) (lf 9298275998224501112872) (lf 106115557138605) (lf 106115557138605)) (node (lf 141302345490593) (lf 8117233999950018412552) (lf 141302345490593) (lf 141302345490593)) (node (lf 17249050849) (lf 8781496943784004911136) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 11074084997) (lf 3260741) (lf 8707863105269526151228) (lf 11074084997)) (node (lf 125905692598437) (lf 7379508360984463310872) (lf 125905692598437) (lf 125905692598437)) (node (lf 13490512009) (lf 9298185936127558189114) (lf 13490512009) (lf 13490512009)) (node (lf 68726792478821) (lf 8559955861018387841038) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 10403111059) (lf 3252619) (lf 10403111059) (lf 10403111059)) (node (lf 15906349229) (lf 8264979100320919928860) (lf 15906349229) (lf 15906349229)) (node (lf 103367511432038939215052822) (lf 891811141637423112) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7852564533) (lf 9445777878926756741134) (lf 7852564533) (lf 7852564533))) (node (node (lf 828750302635278472) (lf 1116999920575774750) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 3825541145) (lf 9150368779262130241576) (lf 3825541145) (lf 3825541145)) (node (lf 1008927827197329564) (lf 1112518862949941308) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 141304224522429) (lf 6936714446720102334490) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 122608365609119) (lf 1035935129564659776) (lf 122608365609119) (lf 122608365609119)) (node (lf 4228341791) (lf 9150449846254446313516) (lf 4228341791) (lf 4228341791)) (node (lf 7852630117) (lf 9445426594857286320136) (lf 7852630117) (lf 7852630117)) (node (lf 3457297) (lf 8560280130087163756576) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13355901063) (lf 3359063) (lf 8707854103567829532742) (lf 13355901063)) (node (lf 11342766243) (lf 9371846792941266337816) (lf 11342766243) (lf 11342766243)) (node (lf 893005) (lf 9371972915721065496640) (lf 893005) (lf 893005)) (node (lf 69826438291503) (lf 7305631307199385174030) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 99516339626131) (lf 3383707) (lf 99516339626131) (lf 99516339626131)) (node (lf 532521) (lf 9371900838335818137628) (lf 532521) (lf 532521)) (node (lf 53332287332425) (lf 999897533097164814) (lf 53332287332425) (lf 53332287332425)) (node (lf 2040055) (lf 8560009907512451268628) (lf 2040055) (lf 2040055))) (node (node (lf 981886983952621714) (lf 1144021519011135528) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 94905178124558541550665754) (lf 9371783751342576058408) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 140202833862871) (lf 135805256138840) (lf 140202833862871) (lf 140202833862871)) (node (lf 141304358985951) (lf 8707755000186771390490) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 35736342749209) (lf 1008922877850550356) (lf 35736342749209) (lf 35736342749209)) (node (lf 8657575999) (lf 8486313017503677579310) (lf 8657575999) (lf 8657575999)) (node (lf 108203214782563847118798886) (lf 8560027915313891016712) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3293467) (lf 8191201135623248773156) (lf 3293467) (lf 3293467)))) (node (node (node (lf 900812293645844612) (lf 3277151) (lf 1062977062656868440) (lf 900812293645844612)) (node (lf 92919941079177) (lf 7822131141761518780444) (lf 92919941079177) (lf 92919941079177)) (node (lf 16040845519) (lf 9150620998433449492552) (lf 16040845519) (lf 16040845519)) (node (lf 1958125) (lf 9445471634152094990350) (lf 1958125) (lf 1958125))) (node (node (lf 7822230220957885309060) (lf 954870333587488792) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 6936804533563976614036) (lf 7822176178857304195102) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6376087579) (lf 1062947928685772826) (lf 6376087579) (lf 6376087579)) (node (lf 1121531563521933496) (lf 8781496937186935144468) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 121506840682651) (lf 1008913530592428078) (lf 121506840682651) (lf 121506840682651)) (node (lf 35738221977629) (lf 8412670153098246389800) (lf 35738221977629) (lf 35738221977629)) (node (lf 70925010329689) (lf 5903597689503081414664) (lf 70925010329689) (lf 70925010329689)) (node (lf 70926889590881) (lf 9445795899922336022554) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 123705863954585) (lf 1144037463741677664) (lf 123705863954585) (lf 123705863954585)) (node (lf 1630403) (lf 8412679163596036030510) (lf 1630403) (lf 1630403)) (node (lf 66527500738601) (lf 8707754990291166740488) (lf 66527500738601) (lf 66527500738601)) (node (lf 3211569) (lf 8191345250811324891172) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1597587) (lf 3195197) (lf 990895278289256508) (lf 1597587)) (node (lf 55528894308389) (lf 7822176175558769311768) (lf 55528894308389) (lf 55528894308389)) (node (lf 1646665) (lf 8412670162993851039802) (lf 1646665) (lf 1646665)) (node (lf 7449976939) (lf 9445777875628221857800) (lf 7449976939) (lf 7449976939))) (node (node (lf 113261375774854) (lf 3260781) (lf 113261375774854) (lf 113261375774854)) (node (lf 1417261) (lf 9150359765465805717532) (lf 1417261) (lf 1417261)) (node (lf 121510330785941) (lf 9298185957018279116896) (lf 121510330785941) (lf 121510330785941)) (node (lf 1859795) (lf 1152999578523074574) (lf 1859795) (lf 1859795))) (node (node (lf 84628054144109948558278664) (lf 878294296917508126) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1368215) (lf 7379472340983537303592) (lf 1368215) (lf 1368215)) (node (lf 105181121531399715726917660) (lf 1112516662316040228) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 70926889361469) (lf 8781713109969049321492) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 52228882882575) (lf 963877535123947578) (lf 52228882882575) (lf 52228882882575)) (node (lf 139101174472861) (lf 7084360466799689891884) (lf 139101174472861) (lf 139101174472861)) (node (lf 17248821409) (lf 8781316786604770230280) (lf 17248821409) (lf 17248821409)) (node (lf 17248821441) (lf 8191246169420499304480) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1105927) (lf 3211591) (lf 9445777904215524180028) (lf 1105927)) (node (lf 125905692565637) (lf 9150395792063801491480) (lf 125905692565637) (lf 125905692565637)) (node (lf 745549) (lf 9150485886046581620800) (lf 745549) (lf 745549)) (node (lf 13429788191944845393964) (lf 5903651735997144842254) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 46731190542357) (lf 3449251) (lf 46731190542357) (lf 46731190542357)) (node (lf 11745419407) (lf 9371783744745506291740) (lf 11745419407) (lf 11745419407)) (node (lf 1108003719927611542) (lf 1044933528968298504) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16712114389) (lf 5903651739295679725588) (lf 16712114389) (lf 16712114389))) (node (node (lf 85232590831888008332066826) (lf 878297596123529256) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12416622761) (lf 7896017203845363302440) (lf 12416622761) (lf 12416622761)) (node (lf 1826911) (lf 1153024867290767420) (lf 1826911) (lf 1826911)) (node (lf 139104127525053) (lf 8560027925209495666714) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 122608365592719) (lf 1144021520621748288) (lf 122608365592719) (lf 122608365592719)) (node (lf 8523341855) (lf 9371846803936382615596) (lf 8523341855) (lf 8523341855)) (node (lf 134706081079461) (lf 720650713075810312) (lf 134706081079461) (lf 134706081079461)) (node (lf 3277077) (lf 8560289137286418513952) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2751668233) (lf 3539287) (lf 9445732873716808532038) (lf 2751668233)) (node (lf 11745419427) (lf 9150539907251877609496) (lf 11745419427) (lf 11745419427)) (node (lf 7449731143) (lf 8265096218100487585864) (lf 7449731143) (lf 7449731143)) (node (lf 110621361574202983892762670) (lf 8560009904213916385294) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 99516339658901) (lf 3211649) (lf 99516339658901) (lf 99516339658901)) (node (lf 417827) (lf 8486511165991677591580) (lf 417827) (lf 417827)) (node (lf 48933972287513) (lf 1153019920428040206) (lf 48933972287513) (lf 48933972287513)) (node (lf 2039929) (lf 6936714443421567451156) (lf 2039929) (lf 2039929))) (node (node (lf 51129505521691) (lf 1008913530458210348) (lf 51129505521691) (lf 51129505521691)) (node (lf 9224227824150620029082) (lf 8412580081105698816040) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 140202699612319) (lf 1153042462899437660) (lf 140202699612319) (lf 140202699612319)) (node (lf 9445881521099734106334) (lf 1044919782925336602) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 53330676293663) (lf 1135023667417153620) (lf 53330676293663) (lf 53330676293663)) (node (lf 70922862567457) (lf 8264979110216524578862) (lf 70922862567457) (lf 70922862567457)) (node (lf 9076870068535266394278) (lf 7305757404690416893960) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3359007) (lf 891802892078989348) (lf 3359007) (lf 3359007)))) (node (node (node (lf 122891) (lf 3375457) (lf 1153051255569743960) (lf 122891)) (node (lf 128105521160329) (lf 9297870667660967264284) (lf 128105521160329) (lf 128105521160329)) (node (lf 1843407) (lf 9372081006510169096264) (lf 1843407) (lf 1843407)) (node (lf 1941737) (lf 8191201123528620867598) (lf 1941737) (lf 1941737))) (node (node (lf 5838725143) (lf 1116999920173121560) (lf 5838725143) (lf 5838725143)) (node (lf 9002857884217955877012) (lf 7822257243650597011486) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14832853147) (lf 1112492472791433248) (lf 14832853147) (lf 14832853147)) (node (lf 8389615723) (lf 8707754996888236507156) (lf 8389615723) (lf 8389615723))) (node (node (lf 10805813397) (lf 1135014320159031342) (lf 10805813397) (lf 10805813397)) (node (lf 68723570810909) (lf 8412679160297501147176) (lf 68723570810909) (lf 68723570810909)) (node (lf 53332555800609) (lf 8117206978352254140424) (lf 53332555800609) (lf 53332555800609)) (node (lf 14167680482238421270592) (lf 8117306070738196004896) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 123708011454621) (lf 1144039662764933220) (lf 123708011454621) (lf 123708011454621)) (node (lf 6778691661) (lf 9150620984139798331438) (lf 6778691661) (lf 6778691661)) (node (lf 13282196222757233557544) (lf 999873890375893000) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3391797) (lf 9445723847825856102436) (lf 3391797) (lf 3391797)))))))
set_option maxRecDepth 524288 in
private def p31353 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20da902c4f90a6d480e1a2820aa4031c3c3b151ff8e4218fa8fec033232d47ee1478452a3f30b0419251f7809200d4039435f85c60f2c1af51f5853a006485a4b858dae2e128f9c4bf0ad147c62c0851ea3df0b8c1af51ed858618bc14b51eb8e3a1c8475451e98e3a1c847de51e785524796108829a897f1b7425f47fb904a1fea459c8b30d1103d601c8179016a03d28f1c15723c3005c04e47e3910a1f8a8efcb0503aa292a8eec57f0a35476e0819180a3b3006c22951d78f5e1eee46487baa3ab0c6c1f551658dba45928e9c56523a31b7408784be8f7b22dc3de4881917a22023e7c7cf118e20c242dc8bf10b5473e1fd863108a545de27c9176a39b01240198076a2c71b748b15199835a46628e5c57d191947262be8518a38f166c24151c58a0a054a8e1c03b055202328e0c3fb0d4946fe3178452a2330aa488c51bd82e6021a40fc8c9103d46ee5aa8363168d46e6024809ea36f0d1c1f551b58ae6147a8d9c049216946c60958074a35f0aa487e51ad8586027a433c8c910cd46ae8cb91a9801e02728d3d0db0a3d46961548242a34713e43ac858f0ad546863628742a33f05ac28f519d809202728cdc62f053946662828150a32f061404351958dba1b642b25193862a1a842ef5191912e10128c7c7a710711f5645687d4a31b084414e518b8c7e46262b6886ca30f0f941f48324a30b0b9c17280228ff321ec3fc5183836a159a8c0c07700ea0d2c09948a1835e06cc192456d90f622822b4c56d089215a2334c44b08a2159a330c6690cc2114a8bfc10b0979202636c83cd10111d8e36c8762a2fb0e4c3858742a2f70b8406f834105f545e6187830b039545de2c8853890a7214c22246f58dae1bd2535c6d714d5451636b861321e91be636b86f891ab451446a489b9192226a868c6d721a144ae89582f0a2eb0d3c868516d8c2a45b28b9c3c70f1e0fca1abc2dd027a0d5a8b8c2dd06ad45be46b88d4a2db1b5c1a686f2a2d713dc0ce813ea2d30c6c1f9516783fe0fc2419c8c9106529ae30c8a6aa2cb043c8b1c487097d20b6416882f11a5200645f8800a2c30304178481591ae205289ac60d2269457e303915d84ba17828adc0ff090a12d28acc1c705e1449e36b834d224d455e36b86110de5455636b9126a2a71b0c3248740a26f1b3c1979136a2a31b5c1a686bb0c2a1bca89cc6c32271453e1a2914d878e0fb28a5c2830502185c03a514981ce14da42bc6cf0d5a42bc3768807a28a215a3d5c7ab100d0bc616d82f0a28f1b64382875ea28b235c45c47f191621fc28a1c64d0e8d450641588bd917e22f289fc7a911850bfe17082fea27b0b8419e82faa27719343a151398c921d0a89bc6ed05de071e3ff88ba8387070c18d81c6a26b1b0c32485c10d321d023a2c6c70e8944ce3d5882c8f9322fc3e4488d91622232898c6d70d820d0c379512f8ffe1f1a896c0c1043e363a895c8290fff233c3ff48098e221d8a3d6c7ad10120c1a444c8d7111144a613286670bc5449e35d86f2a24b1a7419247cb8d960bf23d4c7a90f95448e17186d90e221a9217cc2e105f10bf617082fca2431c041aac2dd06a9447e46b8856a23b1c143b0511b8c5644661088296a22f44540634a2f946613645175115906e1efe45687bea227121c253474b89fe054217bc2e105ed1d1e3a5868d0e8d2a2e5458b3d06d62d2a888c6dd020e121c25e510f8dae1af4533510b8dae442a886c6c50e912e0636b8b808b971b6c13085ad0bbd1716346869b09490fd62e2868f0b9504e624a84991c6504c609c830f02610fc61fa830b07e1442e1a686bf0ded442636485c0a20f2ecc3b98bcca20b04dc09a910382fe440601c8086912f20e42fe87a78f4e225a87fc2b521fb00ec04450fb913a20d645b8834a1f30c641f644b78daa12da87bc0390316021a87ac3490df143ce277886190662324430441b87ee106a878c6d714d70d3437c44ab94d60c6c3b244a389461a4425550ef8d1a1a6c25047f591621fd2535c6d9097a1a6c3af428984ba178a142c285061a0a22533c34d0ded29965328a5f14ce131453550ed81ce129a5c2c34f0df12e061a786f696f343ac5c08b85098a2de2875d0eb16fa13245ba50eb899a13645b94a65a1d229942648a5aa1d3133426c8a58a1cf16542b650e584ca16a42ef50e38d7a1bc2870c09d013e01dc03a810f079e0d2c85647a3880a20d43d1889d0c79437e22b85b10056101286ec4570b6218f286dc8ad10d5436622b85b90062101286bc62b08a5435641c87eb90f61faa869c50508a5434635d86f4a19f004c866c2b10111432e018826f0b6a089a864c1ab0139431e03b8075218b0d2c14150c3919e22ca41ec8c71079430600c801300ed42fe18387fd11ae202285ec42520a142ee2188404a17309f403b478787a61c143c350b7918e1f3a3d9c7d111921eca85ac46f013d42ce2258482a1630c0418183e29107221444150af890a12ca3c3c6d90ab61e1c3b140dd81a2037401150ad8db6097419250ab879a1c441af50a98696041c25f909f026a11c402780710835429e1a381fb026519be36c866f214b09942f250a384ba177a641c4d909ce133464150a186520b6c110837505dd320e52e8c83213f041c25e4c9d8da61b5464e509d875a0ebc5f242358b46175a116c22d046a008a373c6cf0dcd28fe1948333147d) (ReplayFast.packedGroup 6 0x4b5e2c78758a5ab00e40c5808ca5a713fc0aa475988ee1d62968c44521b6146294ac411252a133c06352cf88f206d404e52cda34a13cc94b52cb85720282964c119018d1fb63f688a290a702c442952c78b1e14e2962d0d5080911c6238841aa1a718bc86952b18d964ac292ec62f24b920468708810a5871c2c8f752c18546187c95c9290a57f435411352bd837a027295dc5030c66114a95cc56d10214ade01885b90811456e24a92430006456a95ac84110954ace01c8179010d4ac611e82f8a48711549218402917f11d402788bea55f00cc956c17d010d4aae22a849b249e490e4359242a5531c6c2c08522a54f0cbc37452a58b621e8a3dcc0b1005e49dc94487b9087e42dc09f52a388ae100a950c5390a6e1b1438386a4a53f02c493f43cd8e220f343b0524f805e493a94ec4790376467294dc87b0e454a664318842a52f436c22251dba3b601d294ac4d7098a1042949c8410fa5477624a91dca52316e493a528f821e1302430c40310c213b2907c279241d456e27a927f0aea42dc8ad528d88c6203a45fc419117e106a945c34105f54a2624c9277222a100a3e1c7c310dd47e615f91f8a50f123425f52438aea490a942c4f90a694a0e1188022a5030c2c0e2527f832e13dc09f50a988be42a293ec019049149de24c9276a4f7016419252798162031a93bc117018d49d630f863ca4e70a5c14d825907920b122edc4730bb549c62b98518a4df0ad401d808ca4db0ac4045526b8f7a1f4a07bc6c101ed103e258840e98d3174c6345269868a0a0a933c1b524cb11e48ce440f88be174c20752638d960bfa2dfc243048e16fc17d5261908221a292fc4b108214976161829ca4b72124439523f8d3e12f2908c45f247d03de1a186f481e303dc00880f0a4131ce4395921124121a9292cc0332199493e22a924ea4af11d404f52558936031a929c499080546b623d91aca4a316d4202524f8936100a926c3cd0e221d9a925c5a90bbd492604e80510649491e24384bca48b00cc04447d58faa1112429c4f710a61f6409f524389e6146a8d2c4f3234948fe2da8423247d490641e8830a17716d485d523f880a174c418883d082548f61e491eea47721dc4215227a44e48da89bc02f226d122624480b8a473013c03a47598eb2159291bc0b102c604fa91ac71506bd48ce084810d004548c6058813ea45f0614045522d8d9212a2915c4590e36190a914c6c90b9118de24d802f08b21f4c85b883510ca439c31b8520a44f1f3c8735225906213d440742e985d203d28d2c5710a35434e23b90d2a3471b242e1516b809e008a8adc8650a3544de31e90fb21cd222e44a888a902f0f8c40b8828a1db1254201420f841e008a874c71b0a41237640e88dca1cf126c20450e1915e1962857c4f501620502854c5d30825238620988d78cb2233e45788448bb7176c20d48cd89321022464c47500aa0272463c03b234922fe02490e0916f121c85448b58d5e44da42bc4c910ad22ce36a915a916302048b548ad8d9a43b2452c46b21cd12ae36c84aa910b139c87442358da608d22ecc6d30bb1175e36985d686b30b741ac435385ba0d4a259c6d5096520be36a90ae8dd71b3c37546ef8d9e1bba374c6cf0dd11bb636786ec896b1b5425a47538da21d4a3aac6d10ea91d463688750828702040a141418102050209fc081027d0bbe16d82ee85e70b6c179409780fe025a412c47723452076417881c8fe720bc3f947dd905e1f723e6c82f0f991e9645f87a49047209441147ed904a1fb23ecc8250fb11f0e41287c28f6b20943da4849919221223f3c8c90fcd2176442885c90ab221442a47db910a1f6a3dbc8b10f6d225646788b290f7233c4664817919e205a3efc8d70fbd208643d882090e322b44704863915a218a428c8b71129210645b8840901f231c407484f918e2292426c8c710e11a2645a8688888b213c222484b909a1112424c84b088920464288444901f2124222430790220c1a406c80f060d1e964068306801b1e940065223886216c401587a388ae1e8a8bac6d722e945163ce9144a2bb1b6c8ae515f8db6457a8bfc48d22fd447636c911ca2af0d348ab51298db644a28a7c78f229d438e36b90e2a1eb1b5c87a4a678dae299a872c6db21c90a2636d8288a1bf10c486f441d87ee10723afc6d90ebd28fe19a8a3e8ecf1b643b347618db21d82248c3f909211bde36b86f68de71b5c37946f18dae1bc23b2c6d90ec902e617380b885f70b8417d45e18db61782852c6db2149179636d85e48bbb1b6c2ee50a18d6e4282851c6db2145177e36d85de8bc71b6c2f1441987ee106284fc6dd213d12ee36e84ba89871b7426144bd8dba12f2260c6dd0981464e34b9192a2a311bc8ce511b8f224542887c2ab22351846308910e993b1b3c64e52218cb6154490fc8ab10ef22b443b521d90661eba90dc47308a5484627e9210a433112429b48af90f622ba90bc74f0cb5460e23c84f90b22460a026c1930409012e025804d064948560898204a187187c32d47b18066021a03ec8250f6101ee03d800f00f9202e390851e849b0c1c34490c31015091612680130489484e3618748a42313ec352520f84fe0c92409c307105e204a3e8c8c90fa134b66958d2d0649483611b8284a41702ac6f4520987f2114a855c2e32155481e4d989bf0ee226e2435c86b115a)) (q (ReplayFast.packedGroup 6 0x40608091fd1f9d04060b38033146e021a078c73d0e721ccc82186c70d8a1b0c35d810121ee3c8407891fd00663f3c043933d146f14c40be8f7720fe126408b8a5b14be077427187b881e3410c711822d1c4643dc7908185010e00ec80882ed268603c451b8a3d07fa28e29a1c61705094d0623088bea67f058405888b081e303c4790811920fd03c607881811f9e046c83f533d82ce057479080f51eed418e23486070835040639e87390e661b1c3628691020243dc39c87331c46418c99f834b26794cfe1a5810502694cf639c87330d261a2c0538ebb08de42d48d582591141418e711822d81563f3a080d0f71e42044c38c806900e201b48fe808701120564298817d1eee02c41168101017108b6017829f1f9e09a4821933d045a404417680c50f821fac410822b07060ff40f68c0c845b08b413e83f72136108c831533d853e3f3c8218c0905da404411689c707e207b44d64c09981203140f687c110420e0a99dc5b51e0d4ce627086ad0dd54cde29686c50e814cd62ad83d30ec939c699a8e710b6239ca99ac5b50b723aca5d5c18f011911c625f847109792e96367833b01f61e925d1c4bd11092e7e77a849920492e765ce8bb917460d8c5d54b9d973a2e941b68b9e973b0da41bc8b9ca66703fc42b4ff981ce3fe2998c40d2095190e0828101004518ee31d84410c854cbe333841aa65b061c39b853ca65309bc176822aa64b1014991d0d504554a9e137826d1b3548c622b8404a003084401b82489ff31b3417e4fef879e0f2c8cd4c97a2de21fa11fc23f07e92bae0238461012d2ae65758aaf06da2ae2642c27304de3762640c6af254d299640a88ca910b29944428c81099e132c6454c81990a136c64b488589c2221426a8c809e7f20cc9274ee9809e10626ebc451029a0a72086c10d020601d20dec07500ee0964862404da64606f4774804d1f0648c47fc80ab0152375c738803322a201240c991db083e3fbc3dc92ab1e7e4a74800531ba1b6148a936c46f0905490e3a78550a46f004404352319fde01347c181bd1dd24c8c05580a91bae00cc0438e71009245448ed817d0326107c3dc8f3ea3ef05dc3a5515b896222fe023841088b70974141404d809a3fe40c281bd010e0054007808b117e20c485b845b1bae3ba499180a71ce211bc85a91ab051e064c0d584531e7e13c49185009830a49b27f1d0af019a0db42904fd98e421482026c8bf106e436c0de8ee926463f8c8048459009a05cc0c18f3f1fb213d43908521092e3fba026cfe32012116445f883721b61efc41890b7037a3ba422d8dd7004e4c8c24d9325016213d4063851b246e044c2b7804c9fc722fc41890b708b6375c0de8ee91fc6021c00780a71ce211bc04e819303563cfc805c4f5246d3f8e45f8831216e06f4774932302e63cfc8578351219e0ac4582c62b053522fe582932f160a06140458457117d2c160de8ee908b6375c98e8fee917f0ac4804445b806622fc8fe8ff908b639c4933900109e6012422c803322a2021c0f7818300ea3f643908fe288b747f47fc84590c6a00cc0de8ee9264601fc043817303063cfc7ec80b109ea1c8422d8fe3160a120c235846d2002402c458861f0fa92c167ec859503e6167c0ff9001201a1d1c0ce83dd16093f8e0de8ee926463fbc24b802f2636347e435852088b7116c232846120023f8c2ca8d1d886e120a0dec1bd22063e0a0dec039037a22fe8669008837b06f40548e70837b43dc7fc845922b6375c45f90010072347c68e804908f2027c04e82b9037a0224880829f03123f6439083db058647e4805812d0c3e47dc31f826911461fec16c515ba20602ac7c1486f904621ba45fcfef22063e0c45f93288fb31f6443748bfa20205e479f91031f06065c87b8ff90ae213cc01c93231a3a456c9968003266212548ee924310ca10844268fe308d2013c45f84191ce212b4232854ea66343dc997c4551ff14cb688081791e7e440c7c190f71ff24c8c22a84f3032e04fc85b886523b9456e20f845522b54cae201886b0a354c8e991815922014c8e0ac93231f06021c01993298156375a991cee902b24c8c7fc8163264b4c9479f532783564672992c7b1010e375c00780a71ce2432623790c8a6473ba40ac91fd010e375c00893211fb2058479f874b0356029c7385321855a022a98fc1ab22a14c76015842f24a54c6e20f840309323fba98cc2530bda09d298bc243048e18248984a678c32299a98ac6ab0dcd4c4e333931184ca177a987c023230a097c192530d81f60764091530b8e0e1c2422943bd877a1d42984c5e904694c1e00780190495176e21c804f0bb54c160c28536a6071abc37653018e0645c297fc3c123dd4bf60ff839907dd495e02a9256a5f71acc199837922c14be63c283d10cd6447289fc6ad09c2048489f86eaa5ef1dbc97ac3b307c54bce34686910aae12f418d8762a5e319943b252ef87620f8a976c6610ec131de264882e98e70e948bd4c7189b21baa5b6c0c102410d7e0a3835e96d731c45b68b6b0bd22da2638cc730bee17c46384c7398ee17b463952eb876245063bc83350dd645041f152e98e0a1d8a8dac4f323694b9e27c847708a54b962fe87a710894b8e385829aa5c30f4c3b352df82fa022a96ec03b232d19a640788990c7d112e22586690aca0f4c3b052db8fe2200a96cc4ff0a6d) (ReplayFast.packedGroup 6 0x4f6a175d3ef028701046f687b1008237b4237919d006646f40248d3d1a8246e4086841f1f324a7481d815902fa05e481992ab1df101060558f9900823d440b993e51d0e06ac8de8011001e032e0a88449013901060558f990082115c22a9043201240ca020c0ab1f3201048818ef9093240a2020c02b0082100c2179028808320dc3df80ab1f3200ac8818ef9016201047ee803b010e05649f4404181563e648818ef90162029c743846f107601f441b87bf106242dc41c87f9005634ec69f93fb02b2058c0458087041e40cc14f800f032606d42cd91c7216a40ec20f82b909ee09b40a1937505b2044c1d680cb00ce0bac020882707c54fee0558f9922063be405888370f7e00ac9f4d3e9018d4fe624a91a4a7ef034c01153f588a647061fc91c0852305f427f846f010e022c008801502aa0a44229529f82b64a7a9f9c62f053149e60ad9278a7e3465c7cc53efa7ca3a1a9f6c6bf0de14fae279845d101d4fa608c9028a7cf18ac14b5235829a48d295fd2bf08094f960438033014e37b29f1c03901194dde24384baa51b07dc03a506389e64a32822c46b26ed2c1e5838d3d1a8200cc3d8843b27ba3a1c027901d208a4f6a583c43b20c62c1a822cd3d1a8200cc3d8843b27ba3a1c33c904502b2440c0b98ef91ea202c49f2859527c54f9633c9045090611ac9f1d03b27c30aec3d94b079a7a350401987b108764f7403a93e123fa440c0b981ef03fa40cc77c84a31ea2120c24d8b0708d64eaa9f0d3db1d0d4f760249151236601d40f7810ca0c74f74831903ea7bb10b48145063a7ba40a4210901d009e418a9efc0b10f654f760198077009e40742109028a7b702a47cc51a988de02827bbc4d501fa3ddc40384b68ea30ee4381835511ba1d420e3d3bf038e3202107c08708de46a20a7c0b5029d01661fb8059041d497e22e925ea5ef041c099482d8dfa20b497b53d99e4e06747c853d78e021c929eac6b705e14f4e2a38124a5171b34073928aa7a31aac2fb93cf86721ba299cc33b26714f3602f811ea7430ee49d053cb80c2048a9e4c1db25dd4f1e35486eaa78b03f40904a678d7e299a9e1c6b505e120b641687228def1a3437b53c18c2a43c29dfc6af05dd4ef636382f88f2b1e541a490d0a777037c09953b989ce4ede3578f76a76b1aec37853b38e0245c29d8c3d10ec94ebe3b793ad8dfa1d4a9d5ce87033a40ea2e2c5c5266d45063549140a7531cdc29c53a78e061d4a9d2c1991eb94e8e19f86cb04720bf29d0c7030a921d4a9cec6c127394e7e1a182faa73b0d0c37b539b86861b0417c5399a73239640cb8e96a73306740ca8faaa72f20d442551db87ee0fe401e410d879e01d403b810d23b604b412c83249dd311a477453958d7e2e020dbc75b036e15aa9c9cb8521e201ea43ec7b510f91ece0ce88b10f662baa9c8ca6b170a01ca9c7c39b07e11dfe1ee871f0efd4e36019935aa717063c9be538980ea185c039473d8e7a1a92021c4f908d64e12020c04100854e1e02a8022a70b16342b5538382f6022a9bec03b26f94e0601d82b301114dfe2278670a6fb0acc046537b855202229bcc47500aa232420c8193095a153a9bbc59509054dd68cb8185001e082c85a83d505720b629b9c2ed02c22a1a9b8c34105ed4dbe0278076a6db011c854536b8c160fd29b4c44f00454d9e00c85cb08354d9622f841291af117c46b8412a6c711a421b9361809e106a9afc469238d16a62d485dca3af019c8eb80c48353044c2b78208816f02dc0d48150a6bb0cfc17b535b83060212910c09d013e064c15c9220a6b311a421e481385ba0edc4094415882a1814894535784a617662d185d8a6ab0e743a35353885e43b28f2c2ab23c94d4615b808aa69f01248ed9150a69b13d40af813e901705ac2ba84f308b2202a9a5c03326930ab4044534783264b2a445c04923b64672310c5a30b62188444582348827011420953458b1a120a99ec40310d6146296cc8390ada18e293ec10f097949ee30090e4a30310dc03a8419020e460290dc1b5119140064348b6d906a1002417c29f01110c061968b6c824b03fc417411f824a0c0408f4f77865e1baa02bc05724f530460be92d898132314376404380861eb2208c45f08212abe242849c84334b6c179410187ee486a078c5a30499017602a8475083100f608384be801b1ce4399803d1c46003429887b0807b0034080853100b6166c8808130801b1cf439986c30d8a1ce436380f1020200f471181132086302487b8185260a3c8404384ff004e00ec7bb9011010202c40b082ed018a2a1c55787bf00ba08640064c0d801e49f2604c101007a43dc0984a0d88d6120a01ec7390e6600f45064a37838e0bca01ec101022603c439e87390e661b1c361803d00de47f47e7802f20861c64043808902b205f47bb8a3705da0aa48084a3781620a7c06287c110420f6c51b403d8e321cf439986c30d8a1ce436380f10202044c821802f23fa00cc0438fcf011201dc0ac817d053e00647bb82490162404417680c50f8220841c181ed181230341fe8c10803b00f4079801d049128f693e8072946f0e0c17690012021040639c87330202283687b8f20820303c439e87390e66410c36386c50d7604047118a371f9e0614043803b20220bb450681611eee13fc51cc59b0a6d2836506805f150d28de08080ab1c45))) (q (q (ReplayFast.packedGroup 6 0x18faa53c8370f7e033aa52c5c90c35528e8ba8bc8888b1114a14d0db0a414896a148404998348949274cbf998232fc19254a189c21bb2a4fc59b0a71527638e863aa93716e42d8804ca933166c0c08538a92f187c31c5495a2b6385aa49c5b92852436261fc76f0ed630faa48c20b0206081aa47c61f244510e621c936ea91b490495146418b7219026f9cdff084237caa45cdfd084237c2a44ce07092a38428f8c71b23e1521e76884951da552166cf849b1c1d520e01a947ea90336bc02a83f7006a4614a3fc049236604348a852858b1a4a12a3ed0770b6a3fc286ec61f21b93f6624d84f31fb151ee0c0853ca7df11749f7547980922c1a109c3fb0426008a64bc2650bc516163a98c970b0951de19e8324a44f13d4913535b80764d6a065c0cb237951d624a8d1f26a551ce23193eea4a700bc92954718232058c063546f8c3e493c87d91fe9023187c408546d9b6a40246d247d9a8ce1f64805546ba31218eaa34d24f10d6519a065c00f002206ac0b980caa8bf43642dc82a728bd519e27a849b02c6146a9adc2b326b551969f78830a8c743ec9155461854a1c8431d545f8e4250a2a2ec849114d516e39081650a3d51661c383910415515e3c4911ca8ab0964141545387860fb2a28c457080a513e87d8640a89b011492f527f8fa249faa25c00900cd512630f845f101d4d4e22a9352a88f126493c5255a49e445492a54458f3e0fc2508c1691421510e15287210cd151061e38764a87f208c1c1543d8962505aa1dc03903120ab4042531ba49e126c0b4931b106d50e624d84991f5150de7d487211f1950d624a8dbea86743dc6c652c789f24b1a31fc61f0c7d50c644688c0a1c3117c8705417822e505aa17c0b102b64a22870c5d321c146461d08248a1c316c430f8457080a1e8c8c88839058e43829a6c003216e4d32a16c03326f550ae30f941ca85320e42b6863a90a7020442954278b724afaa12c3c507360faaa11c2d323213e0e2dc85b11f0550861d683632281507e2dc9408a83b00c42dc82a30f45506e17082e5049129260f681e914915066119833f07420bdaa0bc02f09322182928c03124a1505617082e50d261a842e0824884f709ec13b8324a82712c42a754118012497aa07c1030649503641e90a8a8171d3486154098c3e1e8a6d7c4751b5d49560af802b022a02c492a51ff854a47fa8f1c4790376478aa02c4f52809501e436856d245519a630f86689047208c451540582be146aa01c0310b7240243f68226a80315b4320454f832e13dc2a747d5810213dc3ea929ea317202c390918aa7070ab49c153ff816a05e407753ef81024fba31ec5b9054618f29fec2c324ad46768ce810d23714fee0bd81c4a7f3012402a843ca507090494153f18aba107295ec051257936be36d86dd00aa10726a9c4f509e636ba673d24f0f9e402a672cce7093612546724ce799ce12646a953ef89ee203a9f4c2e705c605528f0c479037602723a5c177035647843a553e5809237b29eec29b247a0a5a9edc479036a02829e9c0150042090a9dfc6cb05f14b1634686990b8d4926450924885bf1b74087832484530b7c16d92c50451485e2319216a75f040c09952bf80624afa416c76f10594ca60169328a44f00bc9135289805e4a2289bc459226d3dde3578f76a27f0cec89f52eb8d524baa908c03124211ee60ad87b88c6f110c31b48b78dba22da69dc4571a754eae22a93f8838f0cbc0e3538589f24e120dbc597036d456e230915aa6a700ac9a952fd867a4bf2638c6ad18e142ee01490baa013115c80450e7805e439a45ac2db11694e9e26293d2a6eb0cbc9df535787664eba996c3b9274d34762348d1ca60717b49ab53018b3a4cb295bc457256d4aae1979302a5230ee498050af82c642ba8f2c62b23c91e4e3c991749ff30d047fc4c738d8e31ca93bc10722c545fe36e917ea2af1af48ab52658f9e10128eec62b0ca146c61fb8452820313fc0805181884642a285cc3c30589410e34886f4a07f09f403d503b8d961702819c469086e471a814c4f90b2214da80ec1590f61402615192909f3305a49554f51856e022277cc579096211742a74e878ade49b26f6c035236134ee24c92b6960f00dc85c48bf869e1bd20a1c5d3232101060a18f511a763be40588b07083e01046f68033005e1ec421b903b02b240a480e883f09323e649f8903309ea493c22a8831106e42dc3df90db2016031c28d8193099e45447438095117d3e6658380411bda40a43d881591a763be420f8143207e3d4269dd02921ee40cc24a8455160e107c0a18f51008237b421b903b2206402480e883f1f32219443490b7106a100c000800324be34ec9a6503f8f72064c0ca91511d0d40ee58380411bda40a43d88159083e050c7a8803310ce1eec41990091df202c4927802f206649dc9f85009808237b481487b102b2050c7a8910321ee3e648198d4189ea34f622a91dc9a7740ec0a18f51008237b40c9819524ca3a1a583cb071f3234ec0208ded0066350469e8ee9a7ba1ec2583c1431ea201046f691fd206613d48148b070066350469e87b1220641149ee8ef920764eac743900b08ca15c43e987d1108221cc8ad854f203a12b47744fdd88d2106269fc8bd10312c1e81480411bda2c1c216903e9a7702a474342eb8066013c23491808287050c74382eb02e6) (ReplayFast.packedGroup 6 0x294019810c814b024473f81a91bca45440c9804908de025420f84830ade02948158455263e37b47a587d91de506a604a842f204102560488e7f08de02948158455012a3794055802b1f22440c0658ef31e96126c9278163016206a46738839106e0f540c987f90f7e027405080c7001e0ae402f8089053e0b6204ac095006246bc7eb4095814a40ac6988d2f012239fc04a8f91006651fc81084950afe10ec81a87b102b2491414f84552656110c95282b1206d02560488e7f22a2064c052902b263e3d2c67391031de50246052902b08aa029c0548de51f221ec488194e702b23bcc7a5802f0162219c41f9039249e51a467388370ade024404a87bf1a3a405c94a9020a073029c6f287b101523e44a9581fd1a3a40e2a95c41f014e37940198075009e40e2433c0a91f22440c77980a71bca539c7a580b1014a40ac017849b0f62056422a88670f7620cca3380c7249e139481055298546089aa93c3e1008140e680b84212041129634f868f094902960528f91207247f46f25525853e52da81cd039014e39fa81cc0a51f22166c936841f2a4a40d433c867f207240dc30f941d25ba3f5aa92d19b207202947c8859b24da107ca928ef3004e48bc14f82b1296e40da8cdc46f235a18bc16180190036114c05092352335549605291031f21029687b80a501563792052cef3039a02947a58033015239fc9a791512042107ca91c1930f71547e20f856f090549ee333927a814b02941488e7e814b547c7c8817d0f6202946f25521840a081c1a38134aa3f1d2c73f94e7014e37923a5c46f0e9521262ac92468a1f16c430f8457113620cc424850f292d547638d951b8e4201028d2c4210ae213cc8d2883f24be000480e932aa34b219c80e91a4aa3300bc0d455178932125477e551585c20cfc450528da2a201249465513a6da233e46795118ba6187c22f8658aa1f0e6c1c4829aa3233a242118e98848f4644123550d8cd60f443b0550b86564b6aa3ed49b28f954261e4829aaa0f1a7c84f4c518ed61dc46285505a0da126c786523f868a514a91dc7b10066013c0fe80748cdb017402a846f0836232485a810f247e4c4a2d5c66d04ca16aa743c41f1d0d3be692f923b1df12eae15b8baaa3ff187c22c91fea68b11ac9a25503874e1d1aa80c08900264f72a7fc0331ea153f6464926d0ab20172a7dc17b26f916b613085ad0bc1302607d84e910263022a7cc261004553de0eb92eea5b70bbc96d8274a2cb0cb406082f2904b182487141058206041404e44898212051406c84888eb313e43ac9165104953d604f83cf013953ce3818354a9e305fc3d8448d891a042c05c54ef8d7e1bd2a76c05508ea106a865c009219553ae17282e100760ad412154e983064d429c3c2e505ce0fdc9c346278c4e4b9aa73c1730f61539631594b8a9c70bb458d4d438d460c5c6a184bd00b9497617282e324b901b617282e3233635aa034c06d00d2008aa70c2e305c22acc5564b0585ca0b8c58254df80661a8434982e505c20acc125824304fa1702a6ec3771675536e1548295862a0c4c17282e3052a0a6c31782c4a7d318ac9f454d9998a09b46924cb7996e09b468a53e985ca0b8c158829aa2d700cc8b54ba18c6a1a8434982e1042e0bb415385b90b922e828b5c2e505ce0fdc8b551e382fa4fa2560c50523c52ace560836d1565535e35a93d6a7d313fc9f454cd82d653322d5c5ab0bbd503636491128b5352dc86e8001281a2262144c2890b52172c12354a7a94e100aa54c197253e13dca6b43df82ce0bb4153871d07bd208e21285b50ba609c4411536588b252a2972c5d3085609c42d98823a5ca4d921efc3df104618eaa66c7210a45319e36382fe92b7117c3a785770962154a43ac64d0a71103e213840e9083256c10f89608fa31a6c3a1454f820e1302255cc6f0956319a287c50f0801057625881970a9e13dc0ae887310ea1f4442094cd027d22a645388a9106621042028001215132562408c9499d733ac6748324a57b11e495e54d78fa221cc2a841438b6a050a3f4c7bf0fd153562bc943ca6474dc403d5251a4a216d499146478e561ce432393f4a9a735ac6b68324a90f534c90c869b0d1a129a685cd0b1a1a0c92a1cd439290d1cf62ac84bc8e5f1cbc39e51258d2a4492a69c4492432468429c54d18932125478851cb8e3e472a52ac05f14a943ce371858321e52b465478ad10be22b4aa67c49b093241a20d4d24f106e436c3df849b19ce02c4a3381930352031a7eec04f086e3f722edceaf0bb63a32a66c00724bd5316a629252a997046424c8a4ea6b3013c21b8deca5c74b8c9ee51b1a6b246c421e54c989c2136c5e44c9b896215dc3a78c9aa98f085414e54c5a482456a902c58d2409490e23384f7033a490aa61c34f0265530607b86f50d7a0922a5fc2e105ca090a9b7c43726dd52f62c98fb4a9773ecc2588fc4a8ef0b84a3b43df8e3a0f7c1c154b985c60b9414e54b78c3e4a92a04d49b281152d638e863ea96710bc2108df89be737cc2178425209151462dc9450a917522c2178425208d52c618c85e4a17b20cc929500d8b7216c48064dfba17a381c2108dfaa17b10bc85e54afa95e10b42119046a95f419c21090549beb52bc6fa842d084637ba6fad4af1c0210846fa54af886210bc212904aa95b37442108dcea95716e489b54a98e36)) (q (ReplayFast.packedGroup 6 0x4dec17c5427878a07125c9c34101a62e4aa12c37115392b7e55a8abb09b22ada29bc44d0a6d2a6e54d8ab506e22b52092c54b02492b2e5618acb0a222b122b4c56914f20242563cad109b22b7c2f88a90951b2a342f785fb15292a3654685f1158d124624887170d494eee36c83c728ed2bb61e186db04ca51da564cac9152e17cc57650a783f64eea654c34102652e2e06f90a695072a2454c837115052dae5c58b6a97270bec34880b897172e2c2f585f90bea2e4a5c5cb8b0bde17cc5c64b8b971617ec654541395da17b454b4adb84c22b6a9fbc44f00420a7256cc3c115b24dc41a082f90d1a4bfc07191bd07d52b6e133825a95b30d041e083eb03f6470a53cca7915b62b642a58ae495b715242a38ada94f329ec53c854515014fd638592fea7c7014c04d425b81c64fda12bc25b04ad498621093ab24c2497a9ecc6830b4249b29e2c027092e51c2954c45925514e962c98684a7331c6c8da532f80aa11a499792569df315e477c539388aa4a82815c23320554e1626a93c4a69b01c41a58617050d095e12b8022a63f1c343af44eb896215dc275531384b20b12950c1632a311306464809d00a2130294dd3991e564e94723410990120f4c0e181c9240204240aa4299898e0a647d8874f1f550a66a5d8fa684571abc640929b117508963158298800b08ac0028224a52b1c549ee4f95a52a3e546e9529584de09b4705527fa2b6490486c415d88ba057277cc4f7032e109c22e94131df221cc003927ea50f0fdc21e523b8ab24a3a34cc69f0d32142a907d429113d3e0e7c1920f1f8d400622a84952002148a8d3c45721b2489c41b8443234d489e0189450a3bf1a3434c85c89427477c0ed81e714254886081855b0389476623791d92169105e1fb8416a41f16c42da8f84a4174f6472a517f9e6206747e0441788d2114a088d17f0046105c08884c0a3af17e48d2c21f009940e60c49038a3070c64185828090d3440c43490f71f7921a601c90cd22063f3c4348dcb00724acc043943b1e6a056402084f50e423ecc8b2c45528e921a688187b121ee4acca1d81591f7a3cd40208fb308aa13d424a92591f9e1c842908869106a4adc8d78f888e730ab414b46458e56191439c93f4a2b311a421a91c6a257006404c829ca1cf02c40b080c6a08310848ad503d81623bcc0238461252940be90d856788f206d495e93db0b2a40bc25f8566a0730adc9f15037855a064281ac457284d40be34d85012a1a15aa2b3c5670ad2140ca864a6594ca45c2815c33f27794036806909aa04b180c9895021876e448280cc32922564bd260acc15032a1c6c80f4c158e3a1c7c8344c0f95fa303c2a58c14a02f1abc8ac8c809fb70ac4a804f919f223f5e1368f9584e601327c8cde704de37323ecc4550fb131463b98c509e9b0db4a6b4f4b866653da2d4c4230b513bd622a94669de71154a344e83886e520273fc1f1284937b622a92269a63164469846b98d7245926f4c3b929e5379621d94789a6f003c9564d3588aa439a424c10f1091042e08592868c43118c91045b78b6e1882697c02723ad222e019888a98c311449504b9f8e1a114a433d335276202823fcc429289906568128195085e10842168de9203240f4232d3630066181c9b7419588ca3e548128195205e1fe46f4886701523a0a433c7b102b200cc7ca857f08aa34dc69a915128fe064c21b901910ce3d3494e92b3012250f477a48678afe125422a84f51a7a4cac9a688648ff311940558f94832b11947ca902524164abc0ca90f71e9a3a0c77a952322a111963fc8e8308ca029c6f4446588ca47f4817446588ca10dc80c902510ce40f421687f91d062e7c418883d18c24db4020867b208131868128867207a10b42be84552206539c6978ef4973f493c6f24465a04a219c81e842d08ca166c2cf902f00824e4c24a86e318c253c425144658ff23a0c822809108ca4094433903d085a120c2368469208240642e982bb26da21144578659032a440c220902f173e4692433d02508761a0c822867900820244820874f0aee219c24184692032108425884aa90cf10ec433807b03fa1ec2433c43b208a02442cd902f09e6409424a84550d0601042bb827d1fb600c43d8923b02b24064210932a8ff334dc69a88670ff237a48a8843b036606bc936920f03ee01ea3fcd0250ff240bc24a802b26a620dc3df910301963bd47a680b128e1219e3fc846f204a40f4216886701224b3c2ca93f90905219e81788671bd24d4c418883d289a4064464819303563d346738de5a2063bd2433d31f22a23d340c98ce729e23bd23fcc7f923fa37a23fcc46f238e1fe421a86832032219c04884f9259e4af40da93db2306006c25f93850d360f4497647f980b611bc8e3903d087a4fe413988c924ae486c0d78de5057e37b420e90e50bbe1a7c34791af21ee3f6c9a18b9f094e1fe45bb4ded8b3612f427d8487260937961fb86630cce114c20e84fb09790656019919721ee4abc7ca8ef51e9a06543dc4c69884e31a2698c4f9260934bea348f4c90cf409443390f71de9219e022842924be211c03e80270232019c055826d1f2a4b747ed47f98b6a16e481e44398c3e118c32c41a984fa10e2086c2b10c5602242298013246a0a6a052d2e30ca1025630f92b924e902466988d2f012239fc04a841f035237948a880492366) (ReplayFast.packedGroup 6 0x2b64025805901a630cc61c8b550a260bd2069c19b0682054c18c83ed0ed20fac0fa8201039a2b6428b80d31862269c5818b5305a60b3c5d48be50f1e098c12f8c3b04b6084c9b882fb098a08ec3488c2b1726427a069c19b0a2e0d040a9831907da1da41f581f50402073456c80d3169e2bd426c82130f1e2d5a109c6fd0a920efc2c240d38a2e0d040a9831907da1da41f581f5040207341278ad901a6084c4d082d3059e2e9c5ef92b10f1e2bb4131825f185a30d4617825b0bee4f441df937105f622e411d8691111245bc5c985d9275a102c2a584c31851084e1a0815306320fb41f581cd0a2e1da417a40d38ed20bd4580405980960d040a9831907d6066c1f6876900b2145c359837306b2234c3ee80d30425069609d9290829f0edc1ab40d3839a02ec0b8405985ba012c0cd834102a60c641f6876907d607d410081cd049e053c6518b8713ea2c5c36786ad06720edc09e832101c6034c56d8ca10be24f3c45c88c111121f7c3d687f101fe32641b782f9042e016413a854f014e14fc0d2436f8d221b2c25f8c9f08161762190c33906824dc417d82170d96327c2fb93d111821fc413a805b0269053e0cd804b0a260d040a9831907da1da41f581f5039a053c58c8afb05eb136428084e2829f066c02585130682054c18c83eb03f60804945853d03ea2b6409e82f5172e1364a26814f1eb50bd656c834102a60c641f581f503f60804945853d0a260fb4109814f025636b413986831ecd084e1a0815306320fac0fd944c8097066c1a0815306320fb43b483eb03ea080456c928b009632346488c2516222dec09e821306de2f1c9588c8f27a222e48b793a10f1e324a109c7690f1e324c9d088dd2521012e1a0815306320fac0fd8201251614f40cd83ed0ed207d456c804b16ea322c5858c1d0d520edc09e83730e0245c440c881d05a622f44698bc127a20d6495882f48097066c1a0815306320fb43b483eb03f607d456c928b0a2a012c5878c23076e04f41b9870122e23d2440e814f11a60bec35383588097066c28a834102a60c641f6876907d607d4100832115b24a2c17086a904260ce42b485f70be2161c1b9835911a209bc13988bd1faa378c375804b006e04ac17d86910d96320c3c78b928b0f4a2c1a0899d183e30843658adb05f515a635485150ed207d49e788b9117645bc43d835915fe1e3c613847d8a920efc9d6435986e64f5a109caf7169a0edc09e83730e0229949eb419b8682054c18c83ed0ed20fac0fd81f504022b64945821306b211f40cd8ab514ee2b3c5698a8f0d524f3c45c916f27421e3c56b419b8682054c18c83eb03f6080423e835904260fb40fa824f15b21e3c38c8a9b0ed24a2c0cd8a75157e2adc56f8abb077e2a7a0cdc7191536073416e87010ad229ec5708ae515220edc3678339279e22e440a916f0f5a066c3a945698a2215a453e8af10a924e8446d88830b0d15a628887191536136437385019186220c2c5447d86b2084c1a0815306320fac0fd81f504020fb456c928b0f322af456a8a9b0f1e29e21acc34102a60c643ce83ec8427179c9ce82130682054c18c83eb03f607d410083ed25162a5457693e30f322b7429e8a97154a2a1454c8a73151e144426c80931d29084e2f3834102a60c641f6876907d607ec0fa8201039a0c8456c928b0d964efc11892b104820bec069939d00b21e3c3cc83590426099c546847d0a02220454145018ad2024425f85010ad522065688a9d15922b1c27188810b112a962fb82cf15492a5e55382cf152d2a5654a941315d12a565618a930bd22a52561c5f10bee2b9a554c44726fd026e024809a953f15243738a9f11722af48b793ac954708cc303828294f32bcc56a90a715c62a7c57743598a7e153c53c419b83360d62550c05b026d2a7e26c877123892a7655d8aef06e22a7a54dc6ad0d662bba540d16f2659054e5c5815294ff0ce4128827482a7054c87b944c89c70ce4638415382a650a41a093bd0d8e31cc93787490e0e44620a9cca926f60f14a1493bb15b24a2c1a0815307e208040fd8a7f01ee2b7c2718a8115de13645714a8181ee2a6c5728aa315c213743b58ac500820dc41678a9d15022a4254dc4d90a2229f4578918d0eda152475493db210d138e07b8acf15422b5456b8ad30eda138c0208ac315360b3c5478a818466185c1414a7f87e207ec10081cd251629fc55a8a77159e2b5456b876d0a924e8446d88830b1129fe1f881fb040229fc07b8a8115de2bcc5548ae3214e1dc4049907527b63a7a540c0f715022b945518ae101261dac1078e9e9503144483687770eda2bc253fca8114fe29ec3b6851120d9429e5718a7f0a922bca564cab7284a2b8a0a9c34105c24dec18e918702a604da546ca8d1591054e0a982e126f60c748c390a70f61463653e8093154d429e06f819082a74dec1e28ad90682463422890a702a546361a090a72319471637388d526592b765708add0bee2a428c6d42915b24dec1e2814f231a4dc2248c20128890bd617a85130a2a323a17acc870a2e327a109c2f501a6038c170825b0426113422791db092132a60ac910128a232a25c9c15926e247145c9808d045e008c223844d0ad551468818159289b470c9b8543d89b21ddc836537b868251dc34582f905f6038c9bd542986820f0ca3b868b05f6038c1e194770d16)))) (q (q (q (ReplayFast.packedGroup 6 0x1a418a8313058a536c2f381c105320a540538584852b070414c86350bce1a4c35085c30bb20a54599429999ba523c656417f80d20c540e086a123261794341867f053245ac0bf429983820c5435085e522d607048c9867f0c02173403480a7198a330c15d84670c3e1964453889b0ad24024659422b862a0c4c1848317053208ac34186068fbf060c990422b86260a6418a8309062e08ac303ccd9014e32fa115c1c10c0e08ac14ac2bb014e3312115c3150626070416282950cfe029c1568cc3198e1a743498313061232d41f687430455181e33f806902ff0b94170817f118e333a0bfc295195a337c66d869d0d2602ac1568ccb0e8605fc668429980d2536c14c86070cfe1a0c21d86a10d26529437ac69306121bd2303c069062a0c4c0e082c51ace3364a7282bb009a1a8434985c31aca16e459982d717cd0a6603483150626070416282e505c60a6414e86071ace0aec66c460786260c2421d868307e601ec10090b28533536c03483150626070416283090c0e10ec34183f300f6080414c4607862a0c4c0e082c50c0e33640e0831306121f7c34094e907e51f7e34283e701523422303c04d0d421a4c189830905c60b841f68d330d021e642e18d650b722fec5f0836d17a9161e12992da85cf2ce416b8bea80d301a4184831529b60a0a14cd0b3297101a60e086070bce183430a86170d0619fc8d7806884570f7438e8bea80d30c54184828126c60c54184828106260c5c3d8806929a635c46928cdd015216e46878587030634e2034c31506120a043d88159006601a46678d15057602a467d9103237a41146708cf127be346a034c31506120a04189869d0ec209a4162806904560a6453e910319d10a6617182e108ae187c31e85b911462ff45f08bf917aa1fec19782d906c61dcc80b422b85762a1466d8cdf0b72161a034c31506120a043d88313058a1a7434982e5062e0b8c17380bb04564d148f18185031e07141f98743053a1874227888100d229f43ef82990576332a53ec31506260c2418b8cdb0152342a14cc6a3062e130c189869d0ec216e4a0e87df17fa2fdc14c8bee84570c4c34e8761062a0b1434987410456357c6ad8cd50b720aec5fe8bf90ed62fea115c69301761a8c254869d0e821ec401983130ec20c54162830905c60b8453e83f309362a0c1768a8517de2f745f98bf117ea16e4380876b04552a1615d934b19a12a0e5e982d1180529f634986a30d3a1d041898761062a0b14172831705c646f482281830986072c14e861d14f60bb453e87210e3e35ba53ec2e1181e2f6457e809319ad29eea5581948c0f181c8c94a799a2609b465a4a7385c60b8453b8a8b0f3a29cc53c836d06e62a1a53cc2e305c22cec1bf8a8894ef0b8c1708a7706ce537253bc2e305c22a1c1b18a8894eb14543924a7386c21da4189830905c60b843c787990f3e0fac5cc8b55168e2e5c5c3836b19022a6445c81f122de4e8457d4a6585c60b8459e836d1695284e5b18b8f172a1e742f48b9691bb0b8c17091bb05c60b841b483791675236e38e94e118320dac602469787ba0f8467e4585862a0c4c18483170b6232fa0e0c6770b0a19e40e0867b1ade0c2434986f322d635246b286a1062a178401983130d2e0c5c17385c10846236c68583f301520f8466d91b300924c3c4da89b90bd226da46dc7b102b200cc18a831306120c5c8fe9103237a060c6ad8ceb19ee0fb422a95188383161433c867b24ba07043d888dd2206062446d48dd8d461a4c25086a10b8249143d8916b00660c5418488dd29be0e6c1418ce529362ddc16b8c4491bb0c4c18483ed11b646f453288dd1ad2353c6af8cef142633e2532cd2b19c634cc6948cf31427116421192a091bb1a8c34984a10d3a1d0438e83dd19ca311a46dc6930d42170446e80a919be336446d8cd083831ec4350869d0d260c4c1848317255e47f487b818f03820fcc3a185c102661f7c46ecd1119fa342446dc5b10b0d220634986a3094d1f7e0548a1319be1c7466846e78bde27ea2c3c69d0d260c4c18482e305c20d8438e83ed0e8631546098363186d161633d85850b0e029c33b925d19b5161e33b8cc28b0b19e41848315050e16142b485d90d261bcc18983170dce331c65f8cb30b66161c5c646e78c6a15a433c869d0d26029c05586e70fbe1d0c440925d199e337c665817f8e3a05fa440d25d19a11f7e2d887dd855a2c8a373c0a724ba33622eccfd7062a0c4c1848317197e09bc65945878dc632e22c2c309062a0a1c2c286a10d2653ac2e345858d261a842e045698076506a0bfc31306120b8c17083ed19a20f746028c1905da0dac664817f29c1158e2b183d3021e1d8c34d84c289c70eec07d87ac86df34fc376425f848208c436582e125064da412f83578e2e4702190c43b07e90bd61e183f284c70ce426e85fb0dd9038e56580e30a2e144c63640e398c6145462f409b878a0f0c04d40858a024c52025c04b072e0e641a080e3010a04d2071c04b072e4e34025839707320d04099808581c6021212fc44d0045096e8c183f284270d040738132833706743ec4153892a126c76040d3889e194202cc2010f3e0fca025c34102a60c641f581fb009644049b882770269012e1a0815306320fb43cc834102a60c641f581fb0096470c9cd404b8682054c18c83eb0402066c1f68769039a) (ReplayFast.packedGroup 6 0x1bce19a81d383a64bba092c6ad0992049440386ea8607078405f84e10ef24504181913e8d471ab424288948d430f3ca0746978d6a0de417746878d7e22fa30cc6b9225e0c021d2c3a50e89181e01a80748bb303f4091458580ca04722b4c333100a1ffc3d48829216204722b3c6c1273d14ae360834305f9127635584e90dd90c5e30c939c84331adc10f821904e90c561ca92c286131acc17888050f562154469849d0d0e1c92173c0a71b7d0b960c79350853300440a842958a5a1282122d241208108ae162829c83831c6c631406980d20a7c58281c1045601a414a82a3054a01346898069053e1a74349831306120b8c170868304890a560e0822b00d20a7c34e869306260c2417182e11aca348434182a1032a0916045818f03061d041f983a8838301a414f8b05048a0704034829f05ca0b8414a860d0076092a14ac069053e0b94170803b04850706034829f062a0c2414381c0848b085c1158069053e00dca5f827d27d20a546b2422b8bce08ac9f48245052b01a4152829f0d421a4c18a83090d46491414381c10bb2344c2e1808b2876063ca4d84a919c2346424d8b76848b01a414f8315061234840e09245050d08ae034829f160a01a414f831506260c2418b822b054249140ca8cc3270633dca1d808b19d2063c0c184311ab64954685422b854601a20e0c6a10d260b842e0824480db17b48d24069a7d20704034822b0d421a4c18a831306120c5c8d7806d055a50ec04585c9031e060c14c8295198602ac6854299996602ac67d42958d261a8c25485b919ca2f0a036c315038201a41158309235e0a04350869305ca0b8c0368089053600e42e4861d052a0b9c53c82991a250b9e18a830905020a5435086930b921a7418982e305c20b9c6599223009a1a0c3a183ed17390b9e14c826d174232ba14cc5b916450a561708cc31a420654674826d29c501b618a81c100d208ac18491af050211bc350869306260b8403680872202003c00a85c9013e0a3c2298295198634840ca8ce904da0bb453b8b3d16860fb42da8a72852b0704034822b062a0c241409101052a0c4c18b861f053232d46898ce314f65074696841f085e109427c8d4285331a8434985c9062a0c24140869d06260b8c17082990bb21a0c3a183ed05ce0f7446d42e78a56331a14cc31306120b8c1708a7715160fb43418a730f32464c2d88a1315720dfc5a142958d421a4c2e4831506260c2418b82e129b2534c6928d3919da0bb42dc8b4280db07040348309235e11bc34e83130d460c5c041938700da006c14a80a105720a3c229829907d60fb4065859f030a1e3c8f9850a85330b9c18a81c100d208ac1848313062e0a642b38d39196a06546948a791a264b9416c8d3301561fdc3418cfd113601040c293651a59159e18a81c100d208ac18482810ace29945b1456780d20704115869d06260c2418b85d929b232dc341845f0ec2159c136805f015634846938cfb0e3a440c09a8a4a8acf13c46618cc70e3a31744dd874f0cd232f422c84f919750a661738315038201a4115830905020a6416b88dc8a5709b469342e78d3a1a4c295874885330704034822b0d3a1a8c69c8cb5032a34a468992e51a661a0c0208697019606142b3850a852b070403491af00da0c543508083270e1794115830905021a743498313062e0b8c04c912b1cfe187414a86830ec21d0c14c82d711ba344c0208697220606146718a7b1a590a6617182e1053229e41678bd117b60db4173429985c60b845988b4b16c22cf45b28b630cae0db469c42958d421a4c2e185d9052a0a64a4d8b5e8533176416882e305c22ccc5978b2d0b0a0d8c69c8d291a264b9469942958bb20c5435085e5198635946b58d490856174c46b82d116c101b6041831504560c24140846f0d421a4c17182e1013a46142e48e7f00da0a5434185d9128225144a1949b06c6065214ac2950b72330c0ca8d6f07ba09b44a242958d261a743a18d211a26349c1ee871d137908ae350869d0d260c4c18491510092491401987b11cfe461415482ad0b9201b414a8d210b62013434193890ec2349c3a181ef0dea08aa14ac2950b7216d46b242958d3a1a4c189868327121d843a181ef0dea08ac2dc8d6e84571a5c4dc89bd02ff1dac4df406d8d3a0c54189830905c60b844d189b5131e0b5c1b1894f0506185434189fb0ec201043b989fe80d301a418a831303820b143498309062e05fc11585e7052a4d8c14c806d0ad2181ca6986810de635c46ac86e329d62cdc1378d248c0f15a40e0806902fe08ac14a9363053201b418a8313058a0c2417182e10f62491430385d3166a2f8c5eb82d717d20e6c1f686810f3206541b68c008c0f15a40bf829526c60c5418981c1058a53946a44569838201a40bf822b052a4d8c14c806d00fe179c18a8313058a18d4342856908ce1ec4303888101523402440d1fd29ce060c6a38cf51a521c8422c84f50cd1181e2e99513166a17ec16b8bff0f3a2fa22b4c6350bce0c5418982c50ad200cca0a45698c6a179c35086930b86349413785b3166501b618a8313058a0b9417182bb29ca0a746a6806d0c3a536c692842328390a660bf829526c608ac18a831303820b1466e8cd329ca16a466d4295862a0c4c0e082c5052a0a64a728cda8533029c14a83150626070416294e519850a560bf822b0382)) (q (ReplayFast.packedGroup 6 0x8dc1198c7518164f0463e877918fe193434287090b36165423f866718ca1d1c63c9361074e17a42a792ab099231aa350c32715d904ae5728827102a20ac45e880118860b445f682d716e20b545df812b14ae1a84187833f069a302c63e93b926724edc6378c6509aa31ac2ca92468d431a8412c82830466302c5748ae68d43179c30a860d18fa31d435586e882570b445f682d716e2096416a8bbf06960a3460d86a115d2302c119812b15c52ba61b18ae88d430d2c034825906c22bbc3508b0915e2302c574cae918fa446c30a8c7f0506085c34b4af186c20e841d18acd110231fa577c34b0d161b5c63e8ae9181608cc17e812b82560a02574cc8126ea179c10b828295cb310c1688bed05ae2dc416a8bbf039a2ba41a58ae515db0ca419a8c0b18fa08cc30a945495d3310c1688bed05ae2dc416a8bbf039a295c1998ae595ca2b9e1468c1a95cb0eb41f1836106c60da4605902b18fd2b8e119935c95c30d141f641d596e2295c03d805f03aa36ea56ac1fb236d1716632852d0b891c1e3838742864b03e40818ad50f5903961a283ea81ab0cbc4e993b718e2139c2668c6514ae31ac97b92770dba041c24380e501aa015c19294f908e12b7e1468add859a2fb256dc33d072e0faa56cc24f04a21a845f64ad7859a306c1468bec95ab0eec5844ad384a617cc13a4ad189f214e2567c6d5060e217425b4acb973e4bb20d1c13d03452b260328ac48b0f087c0328586958f0cb49e14ac58d6e087c96d4ac38da609542714abfa862175a55dc0fb10252ae627386ec956f0cf41cb83ec824f049c02542658db6099419245e18ef61df416b8c7f18fa446c5b845ad8b5a17841fd80229503011408c806690ff2a0443f4ab58ae6066a553c0b127c12a962248482953f0964350454f8a9e48ec1014a9d8b6210b49124a9b8f424b84103459d8b3a4ea254cc7670f412a5e2109252919f233c2074a9589e2527a0a1c26f02852a462f1912904ce42d239fc73f0e6e1a124b0cca5194e1de4629473b81860bc2384d3370e0f1c24383847f08a51cc63988bb90ed62eda398c7730ede2f3a393c18926f9191e176826d26490e961e1829c856b0acc15a417f85620ad2069c015219a0e9473086471ca60a8ca49871921b220e42b690091cc619e433d83f501a605fa33ac0152691034e33a86471ca6333466580d31cc20a8c156896081a71cec15b80d28ceb191c72985b90b6a398433f8e5e8c8f0aa415a4645865e405a1d2c3f7074a395a144c3f71cae0a241d2c4211cb10a2614482b5135a0e944da82a926d50e961448e61056a16e41548e52856b00540444289889e11340108015088e3334665864712ba023433a8e5505120a8415a8e5305361924322870b074a092a33ac647002a0fe46668ccb0e7640e45d580d31c52396c24d922d135d191e1578289089a0fe42238ccd1996191c72d8675135e1b142504675892a396215ac7270e624702144c17f0512394c1588e5505422572144c3f71cae005415a867d0cea397c1448e630ba626da1c0c2b10ca105fe72a8e6502fe2a4438e82b11cc105fe72a8e6507ba0fc4548871f1cb625741c0837d06e2243c4c2899902fa4b542b390ab02fe26e2548ce651caa0fc41ee89bc8e771cb439d91c08c7320dc86d88390ada05b43908521088618e2546c4f30e3649c2544c18f2641085610a82bf27cd2a1636382fa950702c427a849b249e20c441b90b70f7e436c7f14a7da616468253dc31906160a1a53cc55d24f929de12a8657046929ce06f937083470edc8b881a30fc71f8c40d4a13875e450237fc39123b9169635886ff0b4a1a22277c11709dd237605893c491b7116438d946b2731231ea8e8c8e91031c040a7482384b20a023e7c29f0f9e065415090fd1f091f3e14f9383041a1f3c730846f0112022ca1d800f031e3b6404e8fb90326339c74387d88f9f029c9228dc68e7342bc3e78d3486b710b4929420d86b63cbc106829f21fa3c94151888086b7083416982d50bce0a7c92290fd0112368c7928285001e004c01c808b014e0a8c1508ebf1c7e3cc479391ad216a11bc1ad862b031e3ccc872829b1e5a208c1c4849b1e522d6ca06841c841b1ce479788c714263cc446d8da3235e083479248db91b638fc5098f310e723cbc8d982c31e6652dc2d4802f1e523a0c75f48db91b600c446e48db8e723cbc5098f310b62115ca5b84051e6620e42b6863b11b6284c798934b1e4e1c7433d8f3494cb53d40e24a1394260d6e31582b1219e1944045829b062a0d6c9714a138e723cbc509841f14ca29cc71f846f21fe3c94962826f006229dc14282b10c56433c044808b2a0224f414d803902b2063c2298389072a3afc79684f1163a1a04594845509363cd43bd932a94ef49645324a7394ca029c92c8da294cb1ce48d783f494271ce479788c70e7246bc1fa8f2f1e4a09bc3259245050a2c7a4ddc2b127cd1ce639c88dc835300dc0d448dda35e3c9246dc0a71b451ce639c88818cfe3cc239cc8811b461ce42178f2a91031ce423288811e511ce622b85b921b220e42b6927511b508362dc845721b220e42b692751e6618bc13692bf014e083471f82c30e72466a46dc6791e65235e3218132918f10b4795488188423caa3a2c00700cd19b6a7e866c8e4b0b6c1d890bf0d2d1bd63578819100222f49ba826f279d) (ReplayFast.packedGroup 6 0x96411b920d0506020c18581bd009219ec16240e79886039c2f382d105ae2fb45b8833f04665152073c0eb074203540428c7d18860cd40f28c7f0d521de437488c3118a1ea489982d716e20cfc571823301be03a452b8c6509c2079c07340eb81aa021463e8c4301d631fc09a8c0b0ef21aa4566833503a61ba4375821314ae0c0c26a8c6518d6212458486f3104e20544408c1b071a01040f0830f067e491c2cb81d483c307849588c748427179c354834103c231d4365823d0c9609049df85c31ff2232c1c6869f18ca205460d822f15e22c220f0d3d10bd22dc463c825d1545074e3bc86a9159a0cd445d88c510f644cc0e98b0903c2295c0fb81030426319428b835915d107863bc8335118a44cc0e98b0911861ea40f0830307c631941d68849183631ac1c6938501762b8c11d4241847a0d047fc93bf18ca0e3428b8359183504d663e8c4301d631fc3bc86a9159a03540428335026a1ba480b88c52266074c584825704770b5c5b8413598fa021406a8acd01d631fc0348c430ef21aa419a85e704822c241648c75047604d45b8823704ae0d9c9068a5700b607842b4436786965154573423b85de085c11d42c998fa310c3bc86a9010a0cd416b85e916e231e436d82c9276e22ec3ff825705e10b261648a570606135423f8c6485930d2c54f8ae684af02ec05e8a5703ee0d2c9d742418bce31f406a8acd01d631fc62187790d520cd4379882b10020bbc1788217017a295c11d8c7505ae17a45b88c790696116a11dc5e70c960fd2075c08513a61e5c32680eb0e123192075cacd055a03aa117c4e10992295c6358559213d03ae63e8c43010a03540f28c0b0d5e0cd439d88050fb6030c3cb804101d614341f0817083cb19343cb89d30d8e0e8c38340d5810a310c63e836101aa31fc0f28acd06ce0ddc60d8c0b0e161b1c3cb913a83cb31f4621808501aa31fc1b0812f8a6203ae3cb914281b7193c90940d586c20cd43bc837b06f20da45668c0b1836035452b8adf16e20cfc571823301d20be4632868d26720d7c4618b090f5203ec0eb85c481ab0b844e981fd0682037c53992b115c6085c11d822f18ea2dc432193d10bee04bc460805b0fe24c6453f8c7917da0f2413240859886035460580eb04822efc04280db18fe0dec1b48acd1836037ca0c8adf16e1036e639854f159a2dc41b38ad6810b09045df80d5181603ac1a08c7d188631bc3be80db18e6153c1d18acd16e24a2c95881e518ca31d426c85130bee021206dc241177e31f406a8c0b01b622ec43d8c4318de1df463f87a10d5201041c683a118362b3428a93d684830b546214231875a4482075c0eb16e20b5c62140eb9886035460580eb04662bba075c0d518160cfc6378c4314ae07ac63e84e701b6231489988c30f521df419a80e706c20bdc17c93bd0d9a31fc3d08c650a2250f4a3d8fb281cf0f8c85883af02462fb402d882281b7310c637877d066a274c6388c6501ce295c27386eb0dde1aac2f38c7504622dc49d1833f0472036c0758257050508c619a86eb0d5631d437781358be231e493d8adc81cf310c19a8c6f0efa31c463289d306823fe4073837516e24f442f08c75177e08c41208643026a4f4463a83350dde17c463c927b05922fb21bacc43066a1df46388c6501ce4e8c63a86ab0dd61334171c10718d5035663e8c4318de1df419a8af301aa31c463241078696041c08f813281ab31f46218c6f15da295c3be8af3276e13346358c8106ea1abc19a82e30ffe20a40f680d485c7179c4e982ef05e2085c13780bb16e20d2c22d88b681ab310c1ba877d066a0f8c62183ad18360b8c1d58aed14ae1df408f82d701aa0d2c5b84af3988631bc63e833506ea2314899877d03da0f8c1d783ad17da306c1468aef85aa2efa576c3750d5e1df419a84e7277207ac45d88c3118a1ffc3d4913305de0f8c8588217075e0eb40918bed1836016c136828d16e22efc14290a10c1a31d21bac37506c62efc574cc1b051a2b9e1688bec95cb14cc88646a198860cc463f8697043e31d435e860917010d4e3b4877b06a5178663893d118ca31d411e8ff8826b133409a8c6b00ee013c93b45c5817603a409084e118c911fe4248c6a87af1e6c9e04147828e0f2c18a4353a1a231fa095c6b506524bec0954203899a4eda095c73b14ae07f4566411f98860b5c16882d516e22fb45df86a102561da42f08c6f06a60d3463e877918fe193408f859b0e8d047e62182d5177e0b5c5b882d117da1a84095876907ba17846378353067e302c1a58a57069a31f4357877918fe19341eb87ff117620143d481cd074e2b3410180bd270a31ac4248c65294213842f3811f00b64e0414243d7a2c20bc463280bd0a5a540c566435398860b5c5b882d117da0b545df86a10256178463783dd04b20d4c45d87ff07ae0a0c10b8237046631d460586b705dd0f5e3b486150c1a31f463a87790d5631fc326854f18160bbc9ea821701760a041eb83a7159a1cec2e243d7a3fa1d1a1a9cc4305ae2dc41688bed05aa2efc350812b0bc231bc1eb83dd0ed211fc30a860d18fa1de463f828d18360d4c605854f874640aa1a9c5e718ea19341a98c650a5a43bc99b43538d56528452b81fd03ee2b34584813d0e761ff440a835288ff310c16b8b7105a22fb416a8bbf0d4204ac2f08c6f0ed209644e98283050e))) (q (q (ReplayFast.packedGroup 6 0xd941b4896686a725741b889bc864b0054044839b010d0c0680682e38b6a4042135c0f701e5099613582e304c90bce22382c9a50e120a132c26507ee0bcc6fd826b060207344e189d7087a179c164832513ba0d4c30b894886a70fdc82888e500560fe419c86ef1172230c44488830b16162422a853f08ba100c25d883113aa20f49f585470a8a104c49689e10b4e094c1e985d70ca61d92192c021002a29ac07b860f1292262412489d9043e3fd2164c2f307ee0c046fd89c3087a09ac309830884cb0fdc1798dfb04d60c0401080151c0e09944e18309087a29ac07b860f1292262412489d9043e3772132c2f31c0e0c04a44849904ca06046d0426b8b360c04179910307ee37ec164826a860b060c043430382c20c0a180c0152206465c25142f386020c1417943018602166c00a801b20da021c88191bd08aa07f40ff8f0d1eca01d420f92a085e7005404383f907ee0c042ca84bb002a006c17981fd13aa01d403988f714d613544ee430993ae00f44ee430186020c1688191fd09450c06223848308760c04171841f089a00544eb89dd007a4c140439103237a060c83681591e1a3d94020830388aa00bc5414301802a006c9c8403d87f20fdc27384cd11ee00f44ea42e38926113498282e285e747f4171d1030593541424c84951e2909ae24089c284cb113451c425d921e26641b989bc84af0c3c8b44241a53213b211ecab304770d8c1bc8abc84631a443e8415d8af20572117c53501d214e210cc45509e615cc99e421388aa4cf20f5c4552635079622a8d1f1a6907863c19155061644720efd39d221603ca0eac64d0f221d1a0e9c45f11c106f61a58a9e831b1aa437e8a7482e30f140f883ea826f03045634135945e136c2738bc4826725fc3bc897c82571e1488e412196da212a08fc38906bd041e19686b7043e17e41798219100a0c143d4858481d70f141e180a081cf1ab4a5040e383d2048a042c6a90eee1baa02bc6a70d761afc36086bd181631d416d8085069e015c62180eb16e20cac10f80e7170a179c3018c790da6094c07182f517da041c05d813302620c9402d87ef2631041e10f832b05b60bcc10c87fd00b60c9409b40e38656319463f81cd03f6080456680e306fe1cec06188050fb605c2075d3c101cf015c3ce8c4280af1af463a86c118161aec63f832900ae1a5c10f810716e1015e0428057170a03ac3fe888901ce2c240428057170a1aec63f86c118160ca435e8c750d22087c3018c790da64c0c129840b0e4a00f407f8c6a820f021402b86151709039e0428057170a179c3608c0b06520f541a786bd18ea1a4c36b8103023e4ebc09b80bb00b6039c075c61516e1039e56c821880af02141a786c118161afc63280570176030c56680e7161207bc9d740e780ae02ec3b486bb18fe1b04605837906520f5404286bf18ca0ec43cd8c6f03be0f8c415880110b61a849d382e316e1015e3b486bb18fe1b04605837906521a9c17887ff105204ac35386bb18fe1b04605837906520bc43d588d30ed202141a786bf18ca1a4c34886d70206039c1848f4d18360f2c3cd8c6f098a31ac84f803d0ac2015c20d90ad04ca2b745b840e78d7e319435d8c7f0a221e6c63740858d82302c16d86bd18ea1afc63286bb18fe1a9c34889d114ae0304042876901d6310c97d80e70ffa20143d581eb03ae447c42a8c6f1612041c63586d50996121407e84b3096a2abc2d283ff08ba13cc92d855081d71e7404240e7865a03041bc92fb100a1ffc3d48829025e3d2c8588c6b1612048408384db18dd02163608c0b0d7e319452b80c10d7631fc3538691010a310c97d87fd100a447c42a813501d6039a09ac1cd03d6075c637818d161103ae1a68b71061e1b0460586bf18ca1aec63f92fb100a1ea43fe88890d7a31d4348812f18d612fc205930318f21a3c166902517d9039e0428c4314ae1be407581351612075c07341358d82302c35f8c650d7631fc97d880510aa1ff488f80c10d4e1a4409a81eb18de06360838c6b0996121407e84b3155e14fc28685a0826b1b0460586bf18ca1aec63f92fb100a1ea4348812f18d6041c63784db06a63eca097c4cb01fa0c02083c10f0e7903ae042811e81cf1b0460586bf18ca1aec63f92fb100a1ea419680c10d7a31d407d811d2782180c5b88c79043e09ac3698724810b1b046058a57065a1afc63280c10d7a31d435d8c7f21ea179c0428ac710061fc49e0860316e231e410f805f26310216196836106fa0db45df8c1b07822b841468b7117da094402f821881070214075808318fe03561d3812e8107020c0738c0b01aa31f4621810715d104ae9e48b08820f1de464088b9102a08c2041cc7d01ce302c07580d5010a310c0418391074e306c63f83ad0ef2041c37a9120820f310c1d38c7f0722306c1d681070ffa205489041078722306c1d38c7f16e2063462187790e020eb42f386af066a0bbc178821701760adc0838c65094a468c09a8c74820f1abc621833505e202ec5b8812b22c2295c1a58c43020e4ebc6358b090992076c975418d98861de435783350a1a06342978f4d18ca234440088bd22c24edc52b84c905c5020e63e80e7181603ac06a808518860b5c5b88c4315ce310c0978c7f0ef201042f386af066a020c63a828d18360eb43808135a242206440e880111a60bbc2d987228107) (ReplayFast.packedGroup 6 0x94c1b18ac481e31afc1239130814709941fd83f70ef6222c05181f301e2244c2e2866f2a1a0e444f8868d0e2227bc8b689a1129a18241b4833104a617b430989c710d21a1c47d8065158a2634123c34301d20bec12382fc81e307cc44580a30a760e4424085d70e121c941e8866b2a1a4cd43b2868d0df61c4429f88bf22da03c428983b10ef225244ed88f713aa2674198825301fa134c36a477987fa253c4fc88fd13ca268c198825301fa132c36ac40d05ba2b3a078c9471386272447a89c51336272c19882530d6603f436a848505ba0eb4078470993a627fc1fe89e08c1318244f783918e120e42304c5af129a008400a913109da09244c6806d13e114ee1fc86bf0de614ec2504391a2ae18241c847098c961b9a379c3f90a5e1bca2c2c97907fa25ca289c93307fa24b20f9c88b01460b449e081d785ae24fa0e4c3fb07ee272c8af8946814709943bc83d51232169c05189a70e22543441540a3839209941ea8779089e00841a8870106d2075c28980a306620ca41be899301be506414d40a384ca07cc2b082dd07aa169c2c289370762006c22380a307a24ec42ab89e901fe0d5440c87a5049e1c22051c56103fa24dc1ea801b088e028a0f9c56103fa24dc2d383d50036111c33580a38266028c36d41d786d21c0416e83d504ca1de42b085a70b0a072449b83b10666075c07d81f30f4a234e46886650cd60dc412a813291a3093c13283fb07ee17941b8825502660f449d8853f058a023c0d387e306a9161613283fb07ee1b4c36a837113d219942f2855706321d920f9c2650ef2072449b83690762206489041c984ca169c2b083d50ef20fdc1e981f30b0a193c2ad856325e219ac4d389e906e23274099909d05ba0da412a81c911fe0ccc07e87a510324ecc09d88cb8e0e070a0e4c2650ac2169c2ad83d302061c1c0e448b787a607dc910488b82b219d2434c9d70c120ff44f7485587fa20a2425c3f910931b3425448418b8a26fc4de876d136520ae1688132905312041b347d18fa2481a411c44d003e055432781508b4f169c3bc87731415207603491c090071b141fc84a08fdf0fec81d46e787f61b9a3e8c7d113ee1dcc4f947d18efa1dd4504478387a219ac989473d8e4a26c2123c021002a182430a82468e4b0fe41fb845a8e47113c010950d0e220a6a384c09d05891c1e00d8447013a027c33593348deb0b5c4aa46f38d7e1282373c6bd0c12170236dc1db0126034a29dc265089a00541fc801f123614ec3bc89190d0e03dc35f86a181da129a34bc59510110c0601080150d860c0233ac015010d08ae33c84b304ca113c010801b0bf20f1c3b094410e224b3c1154667889e0084a87464f8ab62022323c44f00420a6a276c3fb07ee13b2321c955139e27f48eb89948bf317e432189f70ed627d2321c7710eee282a2fcca0714121db44f945e1870a0a6a2ebc3fb07ee199c852421d9082086c10e898e86270c4c4e745c58b8a282c3ba89f48b8b1dec3b789f68ac31584503877d13e9170e26489e28b7b25343ba92f912ad0a5636282948b4f28243b78a068b4b0f4c88e458584ca15843bc876f266a28222b4c265137a26e43b58777137e4cd44d945618ef21dec4f9451391fe1de447944ed8cca1772125c24b28a912ce18690f8894b0fec1fb89b722ba251223fc3fb07ee27e48ae894e88b7155c25d441b8db21c148e04413937217a44da43ffa47e453c55443af93fa17ac4e7438d871a1b9c4e4438d8bd60e321d5c5f10be627321d1c9cd139e1dac4e94133826625ba1bec37d12a90e461fd8021002a4c5c35e85c6871b17a44e6437186e2280a1bec9450ef2254a1b8ca010ef226da1b3c9ad139a1de44e7431380ca2402180c6c704910b8e00a8089271e021a132c17f04c90ad6305848284cb099418082e306260e341be82b500820a94154895c856b0ad41714313889e1134010801507e24df4159839907120e7c9e9824b068a0fcc18e8313078e29ec38b85bd2381096e1a2825a85c70c0417185e7071a0df413283fb002a0224043938f06ce16e44da85c90d861b2c36486bd137a26144d789b9190222ec43d8371065e0d841c890171332126c7a64371802a021c1328089271e0df41c6830106ce16e44da83fb0b921b2c4c286c3137a113c226804106da0bb44cc8371051a02a405591d91b110e361808e2304ca08b21bec26506fa0e347e783db07450e361be838d07474e04020438d84ca0fdc1ed8fa70602372c212802b06e2115c16b8fb3152e4874540437d860209941fb867500820f6c1be82a51f9d0df61ed8fa71f9e372c7c4837108ae00ac21285b90c8d0d9e7c480ab1bb90b8e1fa8265050a0d9c1be82e3129d0df6139826f1bb90d9e70f80ab1f950c06180934b00810b8ea4d82e286030054866924505521ec41329245271e005400d844706ce0dc41ed8301087601d403b8483135a18344da83fd135e0dd629780e109450dc64348edc86030fd44da949b06010d9e3d88265248a4e3c1b3837107ea3f2c80683db13690dc605d87b1248a09949c7836706e20bb41b08015003610ec03a807714e618344c2898f07b616e47e7437184ca111c7c4804d0876222c0548e7686cf09942f383f506ce3e2480883db293626d21b3c0bb04de16d41b39419129d0d9e17685b5131d0d9624089b286b30d8c020435386a6)) (q (ReplayFast.packedGroup 6 0x264c03c89f3078e023419681cd07ee047409180bb018202f426789dd123227a42519163030e0c3c1f6408d80b6017c0308953139a185c943407983f207fc1008937123223fc1bf832d017a4f0c3fe881511021a5c4d3405980da09943a681370bf201643b589b900f2264c04681cd03f208040ff893711fe246407d832d017a0dfc9e188050f520474030848113990236061801507e20e1c1c4808c818709943b589930dfa1b44227844d0042007c4d383b907e2191c1cd891902aa030c4a9834505ea0a72061c25706da1ad416d83f70656068c4be825101860fcc1e28937029e04f440c820d10021e940e7873b01fe23fc4ee927713d1030e16d830b068e23fc05e93c30ffa138c06187ac83470cac1b682db0786175c17a8a01068e094c47f80bd27861ff440a87ad029e030e07e893713d202fe2ac81c480f304dc036826500b21dac4dc874d0bf2113c010833d00f20bd414e833d07820e141f74079867a09943b581cd03f208040ff893711fe246407d807905fa269a03cc6fd07f20fdc1b981a30a7e152c25d89e880b3099409b874d0bf2120422d89df00da26f4061833d04ca04dc3a680690bf20e8c1fe89fd0d960d5c97e805912361b2c4ef833d002a006c00f890101de02fc89e93a30f960e144aa807904be0c4c658445b8e9a01a403689bd01861b341ab8015156e02221abc44f089a0c741e0835685fb0f041c283ec81db0fe445640c3826e281c03689bd04ca1d342fc83fb07ee265419786af0186277c076834522be280c22d85e70c1a185c4fe83a305fa22e445d88890ffe29dc4bf83c3247e0bd402c836103fe240417880bd1235116e13281370e9a0fec1fb80ed22be280c06189df140e17e400a801b09020e8c2f78df500ea49dc304853a81db04dc132874d0bf203b424083a3077f005400d83f7077d03b609b82650e9a17e4076848112aa186c2eb83b1859e25fa076c0c313be04dc503806d137a09943a685f9089e00541fc8447003e0fdc300860b0d92280c1d184a7094214bc0768347040249dc17a89eb12fe19c4268840d0cae413a061c137140e09943a685f907f6005400d83f70186457c1d884810c020e8c1dfc0771be90ec61fd83f722be25544ca8021002a27f412483fd0bee087c4e786050099030e13281370e9a17e450180c3076227f41fe8481139d0ec609b8a0704ca1d342fc801500360fdc240860d074637d426e85ef0a7601d2061ca03132a099409b874d0bf2255424083a300c604dc50386af04c622ec3ff88c10fe20cbc03689bd04ca1d342fc801515a6086c4b380c305e20d848b38086818701b44de80c30182246c48081fd271d04de1d89145072204dc4fe83b10692273c1fe94ef13bd04de1c883b106921d34132844f088e0fdc3b6813713de07cc24080f713b227241df8201170a0bd48ed860312f219c44f289f90cae131c206904e877f0e444c78481139207cc4ec80150036007c47e80f309be030487a861500f2253c0328d94826f0ec48a282650eda0ec41a48137077e116ca7789d688b70ec41a4874d004200541fb81f301ee262422d8201170a0bd49e091db2982180c5548973129227544ed8657043e10347f3445b83e60d244c488f70042005400d83f7278253044a48079043e0194a5643bf938e07cc4e1413784ca1db41d883490da20fe41fb83fd138e43d42f386030c2a272c4a3825301ee261c16d832b043e04dc4e284bf23b648ec07c88f512561ae41df90be826f087c19582650eda0ff44e386b10dfa121422d87ab026e0bbc47a83610921116e2d186d1111e1a2453b82db05ba25c44c3899b070a514a09bc7ab0f9a04dc0978361039a0fc21d8c74d00da099442082cd83e626bc1c88235890226d4051c3fd135901b613283d500da1d343b788410b4e12040f98391139e277c1fe89fc80db028c505826500da15841ea8a07066a0b344fe8829140e09941fc83f70bea0ff44ef82fd11722314444911f046a4cd449c83cd13520ec422d89ea87631b3c26880ff10260cc613283fb07ee093c2f2837104aa103409984b70a7e4ec211ac6530cd61994099837104aa08d217ec5f50d560fdc24e86ed1202134493b89ea859b0b3413283d500da028c50585c506e21584503833505fa0cc41be834306ce0f44335950d0eca4cd4388853f0aae24e44d489eb07620b74268840d01fe2b3a166c26507aa01b40518a0b0ac2281c19a82fd06620df416681328b8b1804276434384a609441b885d702650cc613283fb07ee18348af837106620954099866b0e46192c3424331940e09941b383fb07ee457c1b885ef0c1a0d0c2e289df24ee0cc4304c4d113d517162f784dd0a770fdc8ed853a8687281c132836707f60fdc8af83710bde1834367890109d20cc44ef80e7118a0d0c29dd33113d50d0e1fb85570ac6202449c8abb13510cc630683fb07f21b2488491230b8e192c4d4821704720d4c45a899485fb01b413284810ac101b61c8806c83e700541fc801f0d0e1afca7786f306861a82036c0a314160bec50189fd07f60fe403686150c2625544e783fd13be1afc89181f3135101b60518a0b05f6280c89882fd139e29ac4ca89fd004200544aa824900d90bf689889fd0042005420f83fd13be1afc8b682490c850bee30184ec848f184c9f641f38d0e2404199806503e603dc4ca41f38bda) (q (ReplayFast.packedGroup 6 0xc411440c385424ca203cd173061a19ac38390b880cb019403c82e2817b08744a78941044224f2051c25104a625ea032c05900da0fec1fc89bf00ca2614051839105f6048c4da89b711e60cb405e83fd0bd626bc35f912322da26644a2836d04a62b2205ec06d014602f44d9812311e6019422689ad048e14d40f48106817b028c03682cc814701b41fc83f7017a028c25d89b0814709940368059137e01944c286b513720cbc3bb89b3017a20244cc836d09020d9c38084d10186028c2b488b70cd6199409d813306e20ed42f7836f22e1028e061806d1372099402c89bf00ca261435a832f0eee26cc05e8809133212041b384d11252028c1ba89af07fa26d42e28371081a17bc45988070dd9030e132806d00b226fc03289b90eee26cc2408367018603c44d740ff833a0832078c06d00b226fc05e8809133209944dc8777136601e42d0852f0e0e042405140c391e626e42688985002a007c1fb849301820ff40798efb136a10342e289b6817b01b413289b90eee26cc0328985065e1ad416d8059137e14fc2ab855b136224a406189990e0202f4479882900da26e426a82db065e030c4cc80ff0d9e0994078885f10ba204c46183432556179c2f784a481e301b44dc84d501fe1b3c02c89bf096e103421189b71812199419840c381fe01b44dc86cf04ca01644df83fb07f21c4489183cd2a1a194c332813306e20eec12a880d060e223442e930918ee26d436489ae817b01b402c89bf04ca26e43bb89b30aae26c42ad892901fe14fc0328985065e1b3c16d80a306ea26bc63b885710b2217c2f386a3102613b42e8837081470d440368929137203c4487406580b201b44df86d904ca0fec1fc82e101ee26e435487771366019448780a32382448c37d899904ba030c4d8811d0a7e156c49480bd029e03fc0e7881911e6216c0768c77135d04760368059137e01e407b89b90d5209943bb89b300ca208c08e88cb125104761fc83fb00b201b44df80a3224603dc4dc86a904ca1ddc4d98065121e064c078c1d10179030e1fc83fb00b201b44df80a3224603dc4dc86a904ca1ddc4d98065121e0fdc2ab8563213e24a405e81cf11e5028e03680f7137209943bb89b30d9a1b2c4d7885513690196132882900da028c4d783fb083e0ff403289b50d96171c11c83be81470fe4074852f1091019603689b904ca0b8402c89bf0db2113c1fd802107f20ff44da86cb0c1a4704891837d1332098c46087f100ca23cc8bd83a105350196132860d06fa0d0c03689b90672179c3678065181209d449482170ad219cc8ef408da2620e4430980f1014626d203cc06d089a073403c808d018626cc091811d0a7203dc083411d80da023403c8391136a047489880f10c26028e05189ae823b01b403c808d018626cc09181cd130a04740834123872226d41a78687135e0ff44d686130df1041e4c28015003e23cc08389af01e6144426d80c11e05041e1c889b507f21afc12384a922da26b405d894500ca041a08ec06d011a01e40618391136a1ac402c89bf05f626dc2268535030e05dc34386bf048e42ac479916d135a266419689450be60db42c340c380b201b404689bf00f21c944d886750b3607f40f98015003e09ac0f989af03fa23cc26586b3039a099407b8985065a04bc06087c71e061ffc38f9160811b02340ff8674811b01e42239145090501e613280790eee073402c806d011a26fc4d980c30e2220241e6864f2a1a14fc2ab86530cca24a409989b106e20eec07f82550126069c3f087f50579030e13280790eee01b404689b300b226fc36781cd07ee266416e80c30ad2158c0fb866b0cca26c4479813306e203f426a833b076a095418387a9024604dc0308366818701b4046899905ba099403c8777136601644df86cf039a005400d8929076e02f40fe88f3067603ec061836d06a6261408e87c50f5a093c1a18945067e08cc8a5411d8676047405d941906fa017c09184e1135e14bc42540c381f60cec380826500da1b3c06187c5026e0d9c27493ca826f09943bb8364823b0cec9c2873c818703ec1db82dd00b201b44df82650f5a2344335866502662b0c1b840bd80da24a44cc8701121e09740a7813d1032206c40087db02de143428b89af017a23cc076898509460cbc05d93c2817b0edc16e805900da26fc13280fb11a62e92046c26500f21ddc22780210036111c44580c3011a17e448983c703e202749fb866b058a0a6c1cd84b2811b1b3c02c81f903fe0804482891d121a239c04680bd0676194c332890b122e095455d888f05960b3c9848909120e2454306864b046e0fd2061c059089a007c08e81f903fe054448e80c32155047613285f912261c441e683892a1a19941ff8977059e253205ec66b011b1654a20407980b201b42278021137228241e38079067a2adc2f083ec80f3264c03689b900b2282403c836106da453c4d389530e225434167897c80f301b44dc80591412264c03c86b5002a006c223808d023a23fc1968ac705de02f448c8667229e254c039826d04de087c6f382b513f5047603689b9002a07ec04340c3889e0084061408d80da26e402c8a09078e113c01087fd102a023447f834703ea07ec1f68937123222044d380c38e220e1ca868296811b016450483f7011a03ec07e89370ac627a2046c8050f5201b44dc80591412) (ReplayFast.packedGroup 6 0xfdc2f78d571f5a37d40548ee92321072613483f7140227344dc89e905ba10340ed8d45209624dc19f82d505a206f41fa823712b103b6032879f0f360fec1fb8233052e03b450089cd137227a4263840d13ba0dd48848919071a078c7d040ed80ca1e7c3cd876907f60c7c0e489ad138a13244e180ed2212128c4c3838d06250c7e032876909a213744d889e713aa17bc07684a313160c4e05d83790c890a5e00a801b07ee01d46fa88f4846708cc4e684d313d108ce26a84e91389055e187831f050d03e6032867b07f2111c1fb848301f20a5c0ab8313064a12ec25f810f05fa1d6c95e878b26260d1411988f311d21b6c4764345936625dc36d8930865f0c2419784e109b627ca197c8fb007a23fa192c24b14ce0c6e18d88f906de23da18dc31b06de133c4eb431b93c6136c4ea43138f3a1e3c17e824b8626092c4f184e713d10c4e47d88ff099a23e217ec44d07f2111c1fb84bb05b712fc087856a84670fe41fb824b03d2139c069897d13d2024c25f810f126d055e14b82fd060e019402c867b01f20fec1fb915f0f3a1e3c1a28447089a005400d808701120c9473f83eb013a15ac18c83c307820d9c1418157046e08cc94d836505b624c449d854501210bf607c80650cf61a0402c801507ee3eb47d88f9b1f5e20bc2d442dd87ee3eb47d88f9b1f5e0b542d44297888e120c02c82dc836f0cbc51b93b681f3111c241805907ee03e4038843c81f3111c07c8065052e19ec1f2801b013a4c4c0db93f6852f03e41a2806507ce0c6a0e5c3f907ee043c2614157889a007c0ab817102a906de02c80650d0203e43ce82f507ce0f943c783450cf61da41fd83f722be0a5c0e582fd23de0d5c1b389e713da23e44f189e912ea1bf427381b711aa0c4a1b3c3f907ee12ea17ec0650d0201641fd868d0b820bf21abc44d088e06b42b542fd80ca03e41f3878f068a111c226801506ae0bf42b5435780ca03e41f283e70cf60d140e582970f1e1e7402c83fb07ee457c1fc835709760d964f389ed13c627a44ba89e5125e195c2f4854921250d5e1a2831b802a0bf60b880868397113c010801b088e4c4c146809d21924b3c0e5429780b2019434080f90f3a0bd41f383e50f1e0d1433d844f089a008400d8447095a159414b9313051a027486481cb835e072c9ee42f587f61a9c35486b10b8227ea14bc447089a019407c878f095a15941f3879d068a073434083fb07ee457c1fc829701220bf417a92ff0d1a43bca4c84a685fb113429a888520ca1c8483842f5802a46f214bc2971206151447d429784f601943b4824b036e22e4461916f11060a5c4f889f712ee1bf4189429780ca1da42a285470b1624ec28a8171123909ee504854513e506de19d86ea81f30734032867b07f601a4227802107f2006c105820901f21e8417a86d907a606dc13d853f259e1d5c98986a50d4e0bf41af9459052d0bf603287690636092c1b383650dd6230c441858906ad09ee032867b039a03e43d0820905ea06dc22384830d0201641fd924d25c21a342e082fd06360d9c13d86a90d6227ea1b3c33b066626e213dc1cd0636092c032876904f61bac1b2c9b9064f0b444be427b849607341fb88c30f5209ea18dc8f311f623fc47888ed099a0da450942fd80ca19ec104924d0db2073403482590f062284a8a832705fa23cc47d88ff11de23c4266942085fb073412582fd088e120c1fb827b8bb209de02d843c8497135426789f2836f01943b488f913c627a44d883330d52139c37588b91186205444185890a7e493417d899e81f308240e6844709060194340876900b201a4227844d07f60fe41fb86d7069a299c3c586e70a6a092c38b86a50d4e1b0407c831b06320f3c0db84bf0506085c1b8827713c2275c47b84cf06cd09de1b7836d06ca03f448140f9888e120c94380650cf601a422780f905065154a6340f9841207340328769042e09dc13d88a105be03e40d8931306da0dc64f688f9136227544c580c106f240621b6c36d06de275c26788f686df132c26288fa86db0d9c48189e10c32265a1b3c365135e0b444b9436586a60d5e4d9835585a225da1a9c5450a224192125c34d0dae08241058069089e0fec010801507f20d4c352835f0d825164125829686a70d3437b41cb8036111c89281cb04b2027a1a1c3c923c90cfe1c6847f139617d45004331802a021c1928ad48627195c1de4307860e079c0f489b2860f23cc0f688fa85fb01943b487c50f9a205446293c713720bec4d340598c2e0bf41a286830cf2019402c8a0b22e60f1c822876485fb1a0c03642fb8e020eb41b4835485eb0fe41fb91d080db01b403289bc85c7019402c8a0a85bb01c494342db924e0db449242bd92820de44a242b5a73a0922135c4510895098e21094d4834705b40d1425f84724d3a12ec78d0e0d00f626c803c84770ddc11d4251830e1672127c4591519091e19d8ab884734a349364109822e0422114c76d08f9039e19d80e684431ab4131421d84b24d32100c03927fd07fe9ac8e8283f7122c53c41f9878e515a032c71900c907d622a8cc083e7187c2db41f1805e529a0e8c03124a1073e22a932a834711647ec417788b251ba0b7c4592315054622b92c0829f163c3ac413d88b2533209bc42f299504ce22c91f0825f4f94a41411d88ae18f2084c02f288d041e151940281e3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e44a88a010f3a0b5c4db407987f60fdc302867b0bb900f603c804b00b2005400d806500ee01b4039803d0d0625348ed894b099a1a041fd8021002a0fe41fb867b0bba254404280a301da049c45691090491049e4a6844d129214d4077c51120cd03b61fb83fb0cf617744a8894d1296133436f86810ed2113422385e901da253c3c791090aca255c4a4853506a5028e0268ff30ba63f7a042c3f707f617744a8841f042e040c9b58170807b0b5c036868300f211342238059002a006c032807323b601b4042878f0aca0fec1fb86810cf6177401e85f113e228144f382d30a8a133483890730b52412201ec3f707f601b4032867b0bba021419c807900961aa43b4805b279e23043f8803d04ea094c05189f105a6072201ec06d00b2005400d806500ee19ec340878f00f21b7c0258769083e01cc10b8321020600f44f782d3043e03bc4c6403da3b60fe4266803d13ca22b410f898a8207085c83b907900620a8ca044085867201e436786df00b2005400d806500e6476c025806d00ee107c02d89b30f4226c416982cf099a25bc04285d70cd623044db87f104a617c413a8217020641e43408031281241da081c25323b626c44d9841f089a0fe433e860b136a087c4c288ad0a6a26bc288848520d235440f9941c80f3016400a801b00ca120403b404b80b2005400d806500ee120402589bd00b21bd2025c9f500b225540368769002a006c03280730f1e1e741a38a0b140e06340db8079024e0fac1b081290206012c4ca93b7117222ec8b787ff265a4dd44d4821b070e259a094c07900da1e3c3ce8a07036e27d4505818d089a111c2b5893903ba3eaa093c05912aa0f0c1d8407980da016400a801b00ca01cc1f2833080db016400a801b00ca01cc03682e3078e0cc2032c059024e019403682e312aa0b3c4bf866b288204a42ca80788253049c09482e300ca01644aa82cf12fe19ac34285e700da0f1c1698967156e2654a86844d088e27d424186130c16281c4fe821f02ae0d841cd88b50a7243bc01e415780da08ac1f84127824e179c0ab81da83bf1e7437389b483b7049c2f38059088e0b241fb83fb0bce19ec2ee89510f3612044a985ef128d03b64a289550bce254c17a83350bd21bac4a788bb26d61fbc3ff8217128203b4177412783be0164094812712aa076c2b78015088e19ec3418483083e07a470d82051c3907a605580a71cbe3acc18291971d021c8475141df80b204a4093895503b615bc47180150036111c04f809d057219ec3418483083e07a40e5894b041202ac0ef8fbf060a465c04890830e4242420efc54503be255c3c789448413386c7098e1d08ae15142a085430c3e517486141e9888e006c04f8059259e08246e281ed03d2251406f88ea841304a400a80ab1f8e3f24102c61f01125074154804c83c714fc2a281cb1295077e29f81cb129615144ab878b249a254c4a184cd075a0da48a041db8ed225343cd879f12a6251435482d105aa0cd4374893f127a22e440a828d05f6250a0e4c7690bae26dc4b1878f0f3a281450086a9279e22e48b78229126a0724996828d1349072629f85450396279a0dbc9f5099a0bf44f5418d8a7e15242a28939039627aa093c18d05ae0fdc3418127090237d44d6418d8f3e049a077c1b712be25944b493d1117222ec8b7887b0452248407783610732063448441b7867a113c010839705f20bdc346910325662b6c97f83a482531a0431a805900ca01b41718955078e0b4c167896712fe2adc32585d7132a27f4501832b043e1adc2f685a304a616ec44387ab0fe60bbc13a836100be04a41a3890082e317a44a74157a50e0fdc1fd85e70cf6177422384830f360eac4e585fb1401049e34182f281df0f1400a801f067a0be417b83eb02e21b3409380ee8253453417140fd802a006c0398129009503e635781b681db0af44aa40e787f6171c87f85c081c71af400a801b00ee01cc3078b8081bf0f0c19840d3875a205c17d405981da037c02c83f907ee4a1c0388481120227d40f480e313d612ec25f810f05fa4af449c878312fe024c0698209040a453c1cd82cb12cd038e06f80ed00b20fdc24089f5250e01c448081e900b60fec8af8a03089a0fe407e84cf01f2281c19d80e30f8a1f1c3e6911f118a039c0e485e902ae27f47cd86c9094e526425041c993ea11341fc824725561a9c4ca84a7045e12820abc44d07f60fe42e985e913fa44243648677094e1284a4c8fb081cf281c19d89f5099e03f4369844d0a6a277c356848518e231dc07384b50ed217e429f85730b9e01b41e387631aa21bec44a40f9a50e01c44808015003e299c18b861103be277c4ca89fd0c32030499d40ed81be01641fd83f722be273c07680f913d6134c26884c71202281c9ca89de81f300541fc801b01f103b606f89cf07f60fdc8af8a0300b200541fc801b01da10344f580f9a3b611c403a815681db273c1fb904b075e17bc3088a0681bf01641fd83f722be01a4134801507f2006c03286810cf603e4240879b0f3e16642cf8593097603b406f8075052e37d44d681e705b9037e1fb83f909760bd40328769069607241898233135a0b7419a81db03c61bac495891111764ebc3ff80bb01be08dc4c3431380ca1da44db82dd066a076c0f186eb126a245c45d93af0ffe02ec06f8991046f0de49e14233802a) (ReplayFast.packedGroup 6 0x1e6025853704ca021403c803d089a111c36e8323063a1b5c36c919501d203bc4c689d713ee278c4f98329276e049445c8931102a051c0f789a1038a0d8c0d240ef84ca1b5c04280790096143401e81ed01de0cd4280820481df113422391950db21b5c18e86dd003e28244f4818d0a8a051c18a91f71a0d03a636b86dd01fa040c1844085810a03a436e86d7110a0214226806d060e012c9828d0281d300f402587290e662072042c079009600f4399801507f2007c29986a080f300f402587290e661cdc03683fb07f20b8435286dd06221b5c5428079060e092c04285330416340a042c6d70dba092c29b81811a0501e62268c732291012e01e80150112012c17086c70a9e106c03c808501830b5c4ab408580f2012c01e80150112153c077803d002a0224043804b0d8e01e4639854f01d2030404280db85ae2522060c2d711d5021601e80150112021c1d3804b0d8e05c403c817f0e921bec170841b0a9e0ccc0ef8c7105ae00f40258015010e02242a783a703aa254a03cc171007a012c17086c7083600540438c7301f201b418380890a9e03a41d389b300f223cc4d78945137e266419b808511b222f43e48c71279a26e405d856680970054866806d009600f400a8089010e0e9c06089bf0f0a1d1a060c015011200f4326874d00da012c03c8999130a26cc01e80150112021c1d387470ed2021446c88bd05fa26c40ed82031371021638183b90e9a4e843a98157125101e603689b3007a00540448087074e113c226801b088e1c2c0a3828d01b60274494896f136a0774049828902e642ac4df856b223243342a48ead0b7239ba025c03d002a022404383a700962634194817104ca05fc0ea878513e627dc357807915ca049c37588b9102a02144d0828d06a902161b18de880f3012c0b88265007a26343c289f7076600540448087074e07544f986af06521a3437d870b13420d8c03c8127018222e445d88c5102a1ffc899917105e20f8c09d80bb039a064203cc06d007a01e404280bb060e40620b8c03d002a02240b88086809700f400a8089010e012c0b8c7690391012e01e82650f0a07b401e81d700961a3437d870b03e603e40ed8a3f031a030445c88c522de44cc1f1817106c6265c3a993a10a7e151449281cb131505c64d587530a7e15242a28171124d076e01e80150112021c1d381d481f30bf4401831a81831bac9db86ef0d56179c073898e8097075c132817f007a00540448087074e0fec00f83f715ca036c3a480f30d760cbc16886830cf61774025897d12d625e44b988ed12f603042f480f90b723c72025c26502fe00f400a8089010e0e9c0eb8ae50e921a9c35d867b0d060b5c51f832f03da0a340c686eb1182230c3db88830b12012c154828528aa016c18580ad011e4c4a0c6c993031a269a0ebc17f03ae07b401e80150112021c1d381d503b608240c6899284131c2c0f9869d0d2a07b419a8205117223148b7913305a20f8c16b821a83b700f400a8089010e0e9c0ea870b03e61bec1fc89a7130608244d593b7117245bc3a9853f0a8a427c4cf41d783da00f400a8089010e0e9c3a486bb03ae264c0c689a7051a0c9a0c6c32914120d8c97a882722de4cb49d0853f04f6063449b41d7807a1aec3538015010e02140f68335024e1bac45c88c522de44cc16881d703e60f8c16b81db0d261a2c10dc3631282265c4b593a1037a24920edc44712da250c10e848283af00f400a8087010a0b4404483fb07ee051c14681db22be075a104c2fd1006267c262899c840b021407e93b70dd61ab44c441f387660eb44d541e98d0610f2032c3fb00c9078e16b895281d303a403c41df876622e48b7875305ae012a0edc44707f211342b5909f066a03f437588b922de077c0ed82d11301076e19a83b30a8a076c3aa89db0cae25ca0efc2d112e9076e2a281250eaa24d432b892283930e9c8a141b785a20b5c2de893e831b072c4f441718396267a0abc53f0396038a094c2a50f9d049e19780fd8612476c07e410393e613144f440fd89b2170a077c2d7129903b636b86d90fa1038e4d88545137d012e025895681c300f406fc3f90529021607086c500f30fe429984a880db0054043806d0f3200f2036c03d073e0fc401e839f002a02248cb914280cb19242e44059872212044a783fd128d012e0f18549123d00f6025806d00b2005400d806500e601dc02d91db00f2021401e879b0f3a038c309939d17021a9c07680df098a252c16b89b081bf25344f7898d1366094c2f6821f01bd03b602c8015003601940398077007a184c9ca806d0f3a252416b89ae81bf0de4a85403d80b200f44a980150036019403982cf05ae25f406f89b8810b01b43418079007a016400a801b00ca01dc03686810096107c01083f70cf612040428103014603bc07685af0492254c032805905a60b3c16b896512fa26e41e180fd15b503be03280590042005407182b481db11341fd89f313f6442429a80ef13b902160368059002a006c03280770cf6120401e868100e6476c2268447010a41f42d880ed05ae077c4dc89e90f1e09ec2b2907281db019402c80ec810b01e402c80150036019403b806d0d020fdc33d803d083e174c826861f0b625074051808501db254c071894e810b0fdc82685b105a60b5c0ef82a912c901e601e8059002a006c032807700da)) (q (ReplayFast.packedGroup 6 0x13cc7aa419f8a9a06840cf84af048d0cfe42387b515d50cee145802286734a7c9358108842712541094249885a092219bc61f00350cd622e92b50ff109161228a96866705a41784331834621ac927432f8c3e126400d432b884249fa18cc495256e21ac18c432983b64624a3043279b3a380c08b8dc6864b046476c42e385160b8a191ce6d0b663a8a186cd830b6635e2133c28f035e0a2c13380f8858b0c34162432184de16cca94431fa51e130218ec27b11b9026e04d8ad4863716ac20e431989e611642b887210a310c5e23d81568623126c188924e800b51843f68004862b1f0c29042fda63e1d7c38780f8844b49349d88224812f119c0ce924310fa025a09ac13505f909761a193128493116412e42298afe09220edc45903b5050e0a18228810b3f5c042407989f201e20fac08103e9095622c825481cf1144073406d8ee601b2184c429061106de31981b686270e2c9fa431188b218e2185c4571539087610e91ee8613009c54040ed88aa03b2183cbcd17661dbc5e54301865220b217eca3129922f0217dc48d00450be67b28f0d060641b211ec23d15562ac41b48aac85eb0f4c04642f392c23144651876f189d06662da819885e316d407442ef82d203a2170c2e116b90b8e0c682dc85c32e1c3b78b8885bb299404e42cf885a0a5a0ccc1991a6903a622a8d3510d603a20f2c49b03c90b362b984f30593126c01781ce857b13d40e742af805a0bb406187e9019906de15781b683a309bc15082ed03a10ad69a992410ff10a760b683dd0e3e46d443781d4852f15fc144415d884205720ccd0d5018503fe0cc80fe852b4b1434c850b0d22171a144c495039d09ee935900a84eb0dec5a34267804602e624780b884cb126c21184551a3e493a130c62f02ae0844073425d892a16c4200425589ea516a129cf3f107d080e3148202849b057c27a81328127024c2d6424b891612ea124c49709dd091e37286e1049908de27f8156846b02c40b080cc81a70da406941ed83da082a119c2a3054a3732117c62f024908ae15882a91ff508a623b81570c5e039a110c30b05ed08761ca86fe8437126c6ca420986063d0a052c2b10c56433c052420582e64662101c50301f1080615c940a83e713e423c80f881cb026c07241ed867a0bda0f1d3831ccd077e024919c83bb35d49c18d7a83b71c848cf41d787b6549a0eac2a105da1c7c1c141cb82d6057c6d340f5840203d41a093bc836f0d7414d4015802a2b2a0d2c01514f9063600a923282ff005446b4111802a0442086c015021905c600a862682af00548df4143802a434a095c0152309049e00a930a824b00549734123802a4aea081c01521ad03f600a866081f3005422940dd802a0372011c015004503be9ae932281db347c20040e98936146a073d2950535038e00a924508f213e48fd91b881c300c40a140df855a466a06dc2c3219e26ea067c3c70f124ba2064c4f925ad030627a820c817b4acc1064003819e000c0644093802a09841338022811b00549008b9f0ec5021670e826f1bb501e600a846b0b1a114c8e7919518c101b635483350dd223549ab40659d02062471b4059a99e5344784404b861e475201ecfaf022a3c22010cec7032a0594788401f88ae18fa00dd2b721f6047200ac03d0036007c03280152236021416b8058802b005401e801b004214c404340218096037c032801f007a00844ee8079226a078a010c04b01be019400f82650ee6008403687088043019419a804b01be01a400f801b007a1c143c392f904ba106c97991530042179c046853f0182012c032801b0a26024c2ca86da8127012c2c2408d8cf2451a010c02104d2023406f801f007a1c148a980690836006c979825d25f21e1c19f8093228e1d8c33b80bd27021d1a049c04b00ca0cd429f80930183270c4e293331255024e02580650036144c04985950db625ca05ec31906160a0a049c3f707fa13748c8809312f10086046801f007a1c148a980690836037c180861b16d60084026408d807a0fec1fb8665296204aa010c01f007a1c148a9806908361b1c97c844f004202f48a183930539021602580db00c901e64e683fd13f501b601e86c301ce1834034841b0182019600d806d007a019436289af0d8608d2032c01b09020234036801b007a26b403289450c1a0212032c06d011a26b407089b7003e006c16689b9007a09a419c80630c36019410b8ad30fe62314110807881c301b400d803d0c02021604289b4811b023406fc4810035023603680e7136a006c01e89ad010b0ff403cc0df135d012e070801a803f00f43cb801b80da00f403c801b04ca1e444dc806d00f2006c132803d00961ca439989b3089a0fec1fc844700d21e1435286dd232a26c40718084803703a40368079009600f41fd83f90ed203b4034872f00361f444dc870508364be489c86c50d8e25bc4da89af024e26141fe89ad136a26e41fd83f7059e25148af8617136e1a1420985a304aa194c55f92aa80371da400a808700da01e401e911b128a048c479805f002a006c03980e90dce26d40258021003e14cc04689af130a0924079912c81d3012c036803d089e0fec223873504ca03b4034920880f301e4036803d036e0b4488d87d125f225dc3be897c80f3012c01e83fb002a0fe413287330e5201a435280790a66021a042c4cd1aa9) (ReplayFast.packedGroup 6 0x1a0c33f86c522fa521c0aa839d040d0cfe00691fd245e0ac419f4207840e0f4c105433f8ca6061406691592386440c19f839307ca09b4a158e391d5a3a4474d83e30ff10f967158e731cd639bc73483ef0ff10e4e6bc942b1b090cfe05382bb0ca60614066922f053e021c012801122b2470c881859b07ca0cfc96983af18221c2c1c983f6867f0fcc70a8e031b6637dc8ad819d067d0f966c783c71baa37446e7849907c90fde36286830e850fce233807f0c3e115c86c922710621c6454a880e87df49041f6c45726390f4ea489179220903368ac84f90d0619fc1e980cc87cb52348ad43e3908e01f418443d38b36527c2d281f9040d0f3622b94c4877f058411a926b11610e862588c6a872f01d49b380dc868710c42168dbe847f10ac2138dbe801b194c1a1800d047e440c72d8039010e029c6e0804f26c610dc2e580dd0c0d08fe87b800c82234d8c21b8fdd0b964d14088418188ce15dc1cb40798302481424f8078801b0d0c329800d047e0bec175423f847e029c7518e95027200ac21883a121fe43f4a928ea487433a8c736833706de3a9437186811d5108fe6cb8e0b1bfa00bc24c842d047e43fc87e95251c1908fe705842d1ba60cdc1b78e0d0dc61a04708400d88d20034175823f014e397c72c8e29086600ac24c83a11cc243fc729836f0d021b8c73243a1a96e0cdc14f90fd1ca508fe6c68dc51b7e00bc24c842d047e371c17283a0847f52dc19b829f21fa36e2006c4692066465c91791c7004a00ec14f841f2812003411f80a705623aca11fd22f0562386a006d22f053e465c01d8469238e107c012903328120a140c28653077e029c1588273083e00940078685047e39c474d8e731c721da424c83c502322ddc2e68a25083a4444889800d258d0efe917829f232e00ec23491c7083e00948199409077e0aec1588d84877f48bc1589033232e00ec1428469238e107c012800f0b3648bc1e3823f190a380c6ce85b509322e0c59983c506de0a3c2e684e7082e107451284fb09f2427a1b7c26f0b6a17fc8c7840685f711a4019804f086e539c17d434386de0efc87b8e5b1f6e3e747d482bb00720d0c1e1c08905623ee21dfd10306dd0b2e0d885a9059654421b7c3bf07860dbc74580a724b237c21b7d0ff295e0dbc7198ea31d2a04e4736802f0ba60f121b7d0ff014e0dbc92c8e0a86df0aec02385d306de4db40e98feb1dca20fc22090bc87870f341e18e57014e49646de43cda1fe0f0c1e68e5f1cb238a472985d3084600bc24c83c4879b029c1e692591b890f3687f842306de49646dc43c58b6a09bc44b8406877f0f14a5783cd20aa3a2c82b8efd014e187c01783bf1be10f361e68e331d4a3a8c01790e0879b0f34844861f283a0f3e8d7804c879b0aec1b79513235e3fea1e2c3c5079e0f347d043cf878a0f3c7cd8e571f463b3c21680a70c3e00bc6de83bf877e4a921e7d1fd232e48bc6fa8025053e0f3ca5b80a71bed0f161e283cd1f8e397c7d6861f014e1084a0e8dc5285a01321e6d1fd232e48bc6fa802500760a7ca048e1b014e3aca1e2c5d308460f341e78e29078a39821e7d1fd232e48bc21e802500760a7c1fa8e71050a52dc6428b68879b108c2e9845f014e0aec9b6836f2a26211442388af0f6a1974575874d03260a64021917f078f47f48cb803b1bb10f1601785a908ae16c4a1143c3a3fa48bc0c2859b087a2a9443a43c189f211ac08143bf853e49120d8c5b108ae22a2066c58d08d613e402185650362458c25f80cd071f08c4942425da1fe394a121c38f04ba090a1dec2ed04690eee88a8234875f13fc1d7439789ee0e5a1dcc2a7093605b41bf40e5893603921dac49b092a3b8a1d9c71b03d50ec609482a31ef10ebe0be8538867b0a9c19e414384220aa40a143ad9bce16cc6e64005854600121d5c50501f10e9e1d3811b02323b6a1d3cf0b022a3ec2111c7e904450b1616285be82034e2c239862f02ae0844154810101cd0a660be84ff05324ab21d2c71d0f010e8e6d281f51b1d0e8631582b102064b7c27e9500873f0a2c06e43818c560e021cccedb09323ec21cbc07f0c3e496c92143959b6638349c98d9c83970c940e58dba87231c741c6c2a729250e2e20e86050831053ea4d863a819306148bb8d310b2213e423b9195034a03240a741259512466a064c1250c5a11cc0c28d310b2245dc63081a509720322066c18720510316058802d05da058445887d30f7a033426f80c4870f1b14889424182321fe42588240870b02c40b082ed1a5d0c960b581650419076638981d8807b00f408d8324870750143e1927883b31c5407c40e5816200bc27a815f01d234d46f681d9222d026e02480e5013601ca1bfc72106fb11542dc92b706fa20e4221940086fb115468f92b686ef1084876437581620dce8ad929311610d560588354818716cc0614371890e14d219ec5b929390bfe17f939b05ee0cf43468a9886df0aec07080470ba611040e9436da3d639f21b4d0fb28c1038621180e086cf2e1407b90f121c628f21b2c71b0e3a39f21b1c45725b234d21abc5b103c90cb627a80b1201642bc29080c7019a408419688190f924c3217dc41926ce0bea1aac4270b66030c13782af0fca1f9c41e8893268213242ff43538f7a13940634345892a11121a1c4272a25091e210830282eb05d410341a189ea))) (q (q (ReplayFast.packedGroup 6 0x13c1cb40c1892a02a405380971b8e081c8e1872702b205e46dd80c106890e6e22a92971a790e56315841686ef062c3d842fb88d60eaa162c45924e9048623581208557126477241f18e42116476584950729071e0b48117005e15fc22a849508420ddc0f581f1106e1c6c3908863038e08a2101c46b0245025e04b90ff012e066ea74862b0562433c04593e7053619fc0b9950923de4b1405240f18c560aac8f2910f042249cc1e482c4812f46bc17d8097011e073400691030406029c2b884f308aa12546ce8dd9033603c46d98e1b27061a0c0ca829d1c45080e17d80970406029c70a42fb812e023c0e6800d08aa1254233807f0c3e0bec2798571259a418c1e192d102b220c438d91c304924d4c02686831bb90bee8d78097011e073400684950406029c19b8dd485930fd4286839a812f023c0e6800d2206080c32980330f624914a73830502b2025c0ca81a105920aa406242c988ca0bea062d3ab10ca20f4820857109e63f9477f8f57018a0b220d0cf171eda0c0c21684212122119482d40978f62056422a849508ce01fc329861f259a02441bf834509ea3cf47628097034206a62108176812f00dc0d4809687e710ec81f4097886e013c7ee936326de025c03a43ef8ae2066a1a2c45508ce01fc30f872106890e562dc92b7054e513a101c3ef072a11ac05b820329d20e8e3158fda872b023c0e6800d0a1a0fbc24a9103208a02dc20f80a7074636746d9839507e63bcc0ca857d07ce388a1d1d10308ce187c19b83f727020e8a1fbc3f71b4e05dc6c543f78c3e119c03f84f503ea0f4c6c843f39b3a0c0c6d9439b8e8e0e6a0d6c45923fe1c8490740b7a20616540d6850502e602dca9043efa35e073404790450066440c044829f060a46f42ca8d1d001a433421d841f07de06541f98f7306063c721f9c45507e63bfc0708eea87e706641818f4087df187ca4d942b226e01341658ee08737526c463432d82c60cb20d2c46b0349026e1cd809a86df00c41b743e5804e4b221e1c45707850f8e21190e086ff0a9c1bf4327807a0c9a1b3c03706cd07561ee81d48363108c0d8437788aa0dda1e9c459288507560b681d4879b1efc46e43c5824e1d02079c885021603ca1e1c46700fe187c1e1419f814e3702090d3a5090503c6018846700fe09bc2da842d01e2102409083c506de20c431186250da6175432a884d033e15421e1d397256d0e4e291843f0a390cfe054800c865f046c08b8d8e800746bc001432b8c3e0a94911411188ae50ba001c0a900060cbc001832b00060a14088826f085a43dc0e6813102ce28742408a230156160c1c986811b11059e08d81171ae504460b380038ca600cc001804d1d3204447478155219a3aca001c0330ca61ec492290f70222063c14f80031cd63a242da91910785000e19f83cd1c5e000c73c43cd884e0f0c8668e708787174c13783738bfa224c44887e7107a432c854433f9cd216a48668e72865f02ac6c1432b815635f20b3c0ab1af1000e2da842d0062045c0b382ed0932101c88a80028533029c6e84263885a1ee212ec45704c50556210942a822716345684097aa0e428a006c00d0022025c72d91af1f523dfc0538dc1006611947ce842128560f0a077c43b01de301a04bc00d002246bc04b8e95220639b409c83370cfe3a9204bd1af012e044c0538dfc8227025c88181550226025c33f80a7065e383204bd1030f62119421d94e702b2411412e843b208a539c232868322060a6477e8f0f1d86025c78a42998876440c3d8818301de4114a7384650d0600cc08984a305320cac86690571ed2423c04bc2bb008e025a195c32b2a2e0cda14cc09120a612641768421180d044e08980a71ba5044e88187b10876539c0ac904502250976781904720ca2a9c7ad4155814e365a04bc577012d044e7728ff71e760aec05887b3014e3f842328dd280230034008811321ee05520d2c58d240a069456841558d06119412e8e591aee399471484990cfe39841f68457066e20e4729856d2716055472a425d886a11a434184650ca64d1417e825d271619fc1f880a71b7e372c6c68dc71b8636ec24c874f0aee0f7438e8c4918a614b462e425d8cfe04da0aac129296904de0538dbf1b1a126410341138226395c72c815521ee4d147148e5d096209746bb8131085204645289377026d097672b8e59084200cc8668e610c3e5074a168e5282ab10ec6bb90f71c52055472e87f9107e211c419807d07da0c24730826d04b9055620f84f908d603e433f861d1cc250748d78e5282270cfc9a2811302aa0b9a0c0d1af1ef905560aa829882270cfc9a290f70f6200cc92292af02b20a7c10681810d0619fc08941819f363b445538faa8227044c2108fa31f3e06047d3411386e609f4583903f2182044c0bf8341181a16bc1ce8ed91daa3b740c0c45703010e7601784990162445c203437386e63b3c76c8ed506563b2a1b9c46700fe00bc058839d06e613dc7d181511ef50e767e0941f1f010a6605390f7073a43fc1728dbd1b1a370c6dd8db9005e12648ad82bb05da20fc42387bb0f6a08d4575820d03260a621cec0a71b7a36346e183cd1b8d0cfe21d867f05ce43dc19f80a71b190cfe8d78499014e081e6dc83371b8d0556210842f1b790046006833f083e47f40c2859b22064114043922f238e2a940089219293e) (ReplayFast.packedGroup 6 0x9bc33d8b231c0e0f7c1568de081db36dc38e8da6819b07f417540b790d64aa204bc0b701da066c04b40b7a1fe025e05b80ed012e03340d2908d0342440c78f803303fa539c18290611eea091c0ca41a5819a070c0769103235e02dc04b87df014e06920e1c0b701da025c01991bd220607f40e1841f084241147ac90591e020fbc82e41c381da00cc043815903fa440c8de8305016e025c8d781c31e263bb41178ef68387115c05b8097005e12649298831106e20f43df81c304760ee4104423b805e02dc04b901b207a3d3a0e1d0311ffa0ef47b541a59c1e367c6ed83b91bd5033605b80ed012e47f40d080ed220603b48fe8185016e025c043922f004a0a7c0d28719019a107c9af94b2819b029c22b80b701da025c6cf830b24a638744189159019a20f4a4a8df8834b03b40c291fd08ae021c012859b22ee527c29e83af154a124c20f8403106242dc05380b701da025c6cf8db51c2e02c445887df02c237aa0d0c0a71c41038624c8f12816f19dc05b40c98b6a09bc5bb40c5847a08ec13a40b781da19ec88180e1235e03142ca86790192143402c84a3016e06543a391cb1e4240440cc909a816f11540769045083e440c0c183050f62009405b8403106e436c0538e231b6636742be8ef48193038407680c50cf201a4822841f235e19ec88181a10192423c7fd94d1038642220d0c0e101da031433c9045083e19ec88181830f62029c1218e0c818b46bc33d80e1034a06840ca80ed22061154062824483430aac0d280ed03061ec407081a101da060c3d8867b220603840538e231b66367470a816305990aae07681a501c246bca7387df032a03b433d910301c21154122c0a71c46367470a829d1bb10686217842d0cf2386a062c7b102b203b4a7381fd220603140d041a5a35e03b488180e1034a1f7c0ca82451e223fec8428f6929a200bc05882ed077d0916076867b08da440c0708679238e107c0538243a3fa0f1c7118d9d1c3612640e1c6e306dd069607680e129ce04dc0538e0c81c319e4070850d01da19ec0e19103094646bc24a82c881c346bc33d81c3034a19e43a380ed2206128c1fa80e101da07f4076910308ae526c12282ab295e436441c856d067a422c0e88f1483fb00cc3d8824303fa3472155c0411de240b43718499068509162518fff05563f5438e8c8e834b070c8d780ed0cf611b4881818523fa166c0d291970cf2471c9178137004a0fd420f829f08ae526c2028839106215b485b863b048a0c5438e80a71c3e07446d04315850a01040488f910aee2e0a122c0a71b4a37546e6933f1b1d070e3ef80ec81c33e54142949b16ee029c070419f892e0c5446e416589ea05948b240ff8e364722076c097015203b40e192590152025c07681c3012e02a4076819f1f923f3407f8fbb0f62491421d846502b20a7c7d28047084249847e1846b0d06120c7e8938f039215bc38d8c41234e0b5c7c3827d16dd067e054809701da3f340e180a901fe025c0768fbb049220e42b685b128c24d2c7cb40ed8cee03b40cf80a701520df2073c72701cd067e07680ff0152179c216819f092a11548d78f83080220e42b680a71b8e36e4151922b0cf6372a076c46d01fe02a433c87b12696055c0ac91af09e23e0c0768fb71f8e3e4c026822f892a0dfa076c0ff015210b4117849508aa03b4200883721b6146c2be867b1f9e47a4020422f885a03fc0548fb91f1e3dfc1c6867b23d1081e6e581191db903b624a80ec81ff43dc04b80a901fe081c11783c11f9908be07f80a9012e3b6c0178207038611ac27c80f90c3a49149a2829f083e10ec9528fc8840f43dc07f80a9012e070c054809701fe3f0c76d820724b23f32103c097015203fc22b82451f4a0e1c0e1c0a71b9103fe11780fe820319ec07e80430aca08c4243928481ff029c87b80ff01520404210837d0cf20bac7d04101a1ee02a41be80a9255e19e43d882eb041a3efc76b815906ea3e8207fc0a70152040421680ff1b8636f433d90411b96210c371886309d61264a1940ff8f62063c0c58159011e4abc0e180a9041a19dc080846d0bce055c8d784fb0a4a14a41fa8f830976081c07f920b1f023b547e083551f3d081e58a8b0d098a2c4a080c677070e370c2f3808f1b8e16c409b8101038603fc1fa8285040e36e21c3c7b103160baa1bec6791b890d1627f80f8868710b41b74243886e48e211bc67b07e10846390816b092a0df2073c2a90422470c0ab817901cd081e1378af883e319e421e9344822748141c381128087163427c91d30085073e13785b5144906a6879835a826f11b411b40f19b160ecc6db40efa3124aa2070c4991b2d025e04780a9001a025c01990cd01c1025e07090ff012d03068f2910f0422090c078409781c2029c05480970182363424b867f1b7237141a1836f0dc61a046e540e181c250b404b80a90182038428682eb2696128c09b8f851db23e8c0ca805905da011c22a9211084203bc7e341378182025c17580a90c3e04dc0e7849703520cdc7bc41cf83e23b3209bcf7b1d9e0ee47c540e1a35e025c0548137018300e486680a9012e125406087b1269605640bc91af041a13d40708337068a3de2070c653009e02a404b87b102f2083427a8159092a11547c280311f46011c070842124c23f1c0e78fc1087615bc506404f8f6200e42328469086e)) (q (ReplayFast.packedGroup 6 0x6dc10e924b27e20a5205ec047013635fc87f846f0ca6102c33f8e0b1f2a0a142e990cd0c560ac408190cf001e085414d808b013a178c38a811f164a0b545b0409b817a194c04d92590766415a096c48118d5026e92c81c9236602f40ef86530816325c8a881931ab6357484485d3028a3ee401992450f62068404d90690472421494e92bd1ed2098c788943b032a0f6c24091af23f208ac62683f5025a16d45244239881614fc2bc84b1251e32520efc43b0cfe356c6ae80331dd1072602380bd24b23a92095c1cd001902f605e81c9087600cc006804908de08e40958d0503bd072605e8653248a0ecc14f800d028a3edc2d48f9c828b46cc8a8846f0092491401993272206099a05ec0470ca602f40e6924507660a7c0a28ea30b523a2a0a2c7b10766491401986350d0a026c0d0841f090246cc8a8846f00921ec49228033235e4d2c145828f0046063407c810b0912051405382dd01ba157c0399455069a1e8444287191fd60e3480f41a1a366012401991cd04b246bc86340bd8d0649143d881c9248a07343d8938f0ca60ecc019843b017a01248d9825f073e01d205ec0471d523a2c74a83e102aa10847368c4105660d92054c29f054643f46e9402d85da00b41dd92b6812f02f407c408f8876120a023c047011e0cfc16481a1012e02a41be91fd04a5007e00f90fb25450b2605482c885b71fb431d42c98342011c04b808f001a41aa15dc02f07c50a6690f855284eb13dc0a84245a4c6319c1c041fd800600320cec721188102f6135804f0ac9029e05387b0808f02a402340a7a696064203fc69b0a06013c16d8564809f140c38680f8808f025c03f80471f5a013c1aa407f80fe013c04b867f014e3d84a738274814f025c881804f00fe19fc784802f0a1a01643ef91af032a3fc41768303033a107c822907080ff013c0238097075641da027c047012e0684027807f20f2068404b825322060dd40d0809729ce1a0c21d8f632102411455a907280ff013c3ef80bd03fa029c2338459008e143404b807f1bc2408c9228683053e0b2433441fd809e011c04b84f509e6029c0fe40bd809e011c04b91ff1132029c8d780bd048a13d427981fd83fa539c1028dfe848b119c03f815083fb3d7c6d58f5d030310ec82240bd88b2025c03f83af1ba25124a7384f51e71013e04b818106fa119c286807f02a20cdc27a80bd2871011e04b85e7048a18d40d0804f008e0df40fe84f31f560aeca89841f024107f6122804f008e01fc230837d0ba6116415d8810808f440c02384610342025c03f842303fa0dd414c87b129ce060c7b18303204d0a660d0809704a7029c70241fd88460e0c8c0404f848a068404b804f220607f48278efb0c3e16c41b191370e420a7c14c901483fb440c0fe80a704a50a660c1808a84a7068404b8e051b2a187c2d8849b226e0cdc14f90fd0531013e04b8f9b009e0bac173404f8342025c02782e6848b09141298097034241f2129c097072e011c1228faf2206094c7844245875649641224397872e194c04b80a707563e6c6df83b3809e03321d7cdd103fa3f7a1d5d0ff03350e5e04b904d1f5e07f413ac0a71c0505a60b4827484f70e5c87d90de846b187c90b419d833a09ec11a41a389e6115430f81a2854f4ae415341b1836254421cbc5b1292d068e94b81a28727126c19b42a7854e19021c1c50f107d08160b9923704090dd604b837486fb025c0d08fb086eb068478543558cfe3eba1a1c49b1a6a21ac1c94253a302108c12941dba3fe46240ed433da22a237209ec13d231247fa19ac4f706690c562bf8382821305a408487c31a810c2e1368384859b020427a83d2859318d460a951b20d90aae194804084eb0a8ca0392a884cb05ec3d842479fae38041378dd0848b025c05482e6834306848818097048a11b40d080970c6a43dca1d867b046e1d1c05494371f1a3ecc1ee867901ce3e0c1fa8c54848b02a433b8fae847b21fc2c4422f9b52108c6d841a18cee06820a1d35b028502de22b80b708050686053823d045e091c11e81a1012e02a46df8245208903c66db858101e1091e11e80971b2a08f40d08097005e091c6fe8dff093619ec703871b043219e46fa424788da08f40d08097015236fc8e382458cf210f211ec1a1012e08f41228f090cf2091c04b8f071df6108c8d7934b1dc6517c7774247812e3c0a122c1a10cf200cc11e8097048a091c83b904d084602a47d794e7060a3d841818194848f025c8344245834219e411e80a9048a128c33d87b102b2025c1238f9b20a2412ca73871b1ea613d41ab42478936115c0179245053e1ec40ac809704ea16c42118247254a34d418884430c6e20dc13287bf21b61c6c1968fb329ce3d9213ac0331f5a0c148d782c8848f00bc2d88423254a110c07442458cf200cc04b8245060a19eca57901f20da1c741c691af1fd5091622b802f1f6e3e742d88423080a20e48d7934b0fd63dfc0618f8e847b025c11e80a923fa3b4211ec09701521ec433c91fd031e3eb47d78f9b1f1a108c22b81d1030108ee2d89230845f025c70142098cf2526a0e1c1370419068606680971c06033404b8d95235e033404b81a11ba237f40d2c5b9077237843ef93831b7e03946d541a188ae11cc04b8dd10b7219e470081a11b7e471c3ef841f03a237820d0c0971ba20a8c1fa82851c02) (ReplayFast.packedGroup 6 0xeea0bbc167042e0a8c000861f0c6a132489b416781de08e4006c0ab000b05f400080ef02ce111c0bb849102f2099c006833704da16e41ef849305d200120bcc16702ee12440be8179238505de0b380ef088e05f400081b504ce53ec1ef8177085e11020dac3930001059e0be817301160a7c8de803b040a440c000845901de059c1ba83e3093e09b408385b908c613cc005809482cf46f401d82050002059c000849b237a00ec19b81e282cf126c0b683b902ce06d211cd1af089d07d69c0818309920a140c5c3f515250626a1d83de82fb46bc00080ef02fa0f8c19b84950882440c208417d89360cdc227847b00061132006c0010c3e099c15185b9287644dc2484003867a0fb2000c00101de00340c480030316113c0db938b08b60a9422b90f7008e0dd40178499238605f423f90e70f8215b4a5a81c18d0607220c5c0ab0019047620f84e68003085c08e85e7001a000c01f842b086600020c4c00d015600fa08ec00d03a603bc30f80ab036e0cdca15811d0932135c26e889f06ea50ec438868303ae116c1d281c882ff02ac1e440efa48a0a7c32983b300b6187c0c5803f02fe03bc0c4913708b211a4247841108421c8409c944f08010626922829f0ca60ecc159818908d210440aa844a8313187c89b40ef82fe016c0c5803f0c6a03bc20f843b09924e042d8841902ee0fba0bfc05b031600fc3d881590ca60ecc881818902f205fc24a81c107be083427a81ac838315fc30f849503ea35040e0886d08be15b48ff83f683eb04f424441c1810213d41cd417f88ce0fe4263845f059903be02d818b007e1ec40ac9245053e194c1d9803303ea11ac822848301aa164c0e085b902fe10440d0849b01dd05fe2d7805b007e16c409c80ef04a605fc17341c189460e042208445027210840e041f58316128c11c827d0b5e016c01f84590f62056432983b30066187c2d885b9027207d48de826702fe0b520fac1f5078611f42318081259907d622f842113824b3424f81f508e509f602d818b007e194c1d980330882119c20883c729ce0c1422f84c707f202040d142398ca60ecc2dc91af0471062e922829f0f62194c1d980330a1a465c0c5817d001a000c21d934509da13ac2d7817f0b7208e20bfc43b04fa0fcc58390c102fe0d0460644ed8c3e119c20883c7098e115c22f87d489d7187c22b92751132227441a84eb08d2127c9f7849c89d700bc4664239847206d4225825d08990b1e9a580908003000416344e789ce00060008653285608e41d980ab089d139e05584e687c70f8c13344e789ce50ac22744e788760b1a1f1d10308950b1ea15804c83a707f42134001a35e174c00090a9108a1e9c30f81d30bce18d426485fd058e16a2000c00107c51396651848118f5138e36283c489c321ac12441e582c6079226fc2a50e3a0f74a1f94b4866713cc2ba8332859f13d40af8031059d0da62d8836921bd03be077936482cf13cc0d64047808e059a26ac0470bb50db6023836c86cb011c1b2430d808e0c32191c0470645077602381dc83c7011c0f14065808e0192269c047232113260238e708273011c09c44c7808e391a25dc0471ca112e60238d84896f011c6c344b5808e3a920d3c047034d12ce0238e90895f011c73044a9808e38f2252c0471c7112860238e32893f011c71a449d808e389a248c0471c51123e0238e2c891b011c749448b808e3a12244c0471c8512160238e4e88ff011c6ba447d808e391223dc0471c8111de0238e4a88e7011c7244471808e39f2234c0471c5d119e0238e8888c3011c745445d808e35fa22dc0471af5114e0238e66889f011c6bc444d808e39aa225c0471c5502b602380ac888f011c6bb4445808e3992220c0471cb110fe0238e4c8857011c74a4427808e3a8a20dc0471d5110660238e368827011c71d4411808e38c2206c0471d5d10260238ebc8807011c73143ff808e3a721fdc0471d4d0fe60238e7a87ef011c73c43ef808e3a021efc0471ca90f260238e5a878f011c74b43c3808e3a321dfc0471cb90ef60238eaa8777011c6c043af808e3a821cfc0471d590e5e0238eb08707011c7474381808e395a1bec0471d710dd60238d7286ab011c74c433f808e3ad2175c0471b050b9e0238eb685ab011c72f42c9808e39d214ac0471ce5099e0238e5284a7011c73b4239808e39a2115c0471cd908560238e9a8403011c75d41df808e3aca0e4c0471b1106de0238d7c836b011c73741a1808e3a7a0a2c04719b9047e1128bba81531d1c1f88b6281371d3c231857b295100fe04d803f1be237f405e8e0d02aa02a201fc047013600fc6bf811f086a53f49ec411f813637f405e8e0d1c1610b4a1580a9a35e374a01fc047013637f405e8e0d015235fc01f8df100aa486c8648e091b5a118c04084f7023e382c22b85b10129047e0238463013635fc92b82b9017a383430f843529da173432c88ab10ee4de42bb81b4807f011c04d8dfd017a38346bf846f034200fc85a92cf057238244678e0b028a047c0dac6831c210686023845f0816026c6fe80bd1c1a35fca458145107e229c92f84111c1212b40da93db040222920a2c09b017a383422b8833152e440c6cb411f90e6229c4ad9347046902f6023809b1afe11bc32990ff017a37c433f810380aa53d446492570c560ac408190cf057e043414d808b0292)))) (q (q (q (ReplayFast.packedGroup 6 0xacc0ce423384660eec27b8197000a12dc236867909060bac2b785b104c611743ec832906ea50ec22d4263a1ee0dd413181b684674d1422e815f000a12dc0db86791a82138417541f181da07c433f86790d06388c1198df71c061084710826b02ce4d1487b8e1501363672135c4f502be0a5c0188251a35e3762119c4b908de073405f926c83e307c411781cd08de49b405f8df4845f00ec25c41f1814a46bc70d828507ea32146ec85b516d103b617281f1039a11fc237926d017e36a411786790d0636d46db83e104a250ac6d2938121fa470c07683f101aa3102117c63503e2073423f846f24da02fc6d8822f046636b4135867b1b6e03c438d83e128761d1c1f88c4084d708bc6d88da9059636d2128c4211b5502fe02a88c900ba53d408780be83e30b940f88dad1b5612540e682510396369c1bf82cc84a307c46d682511b62107ca1d868301e109466d5847f0bce16c4124843d107215b4a308da727024ff4a3641f1883e02946d982331b6210d422b86831b5636dc2c1847f08de43dc1288d8b03e216340f9941700fe12b4135423388ae11fc2d890f71b1600bc2028839151246bc8cd856d046649d46da4251a1ee0944172c0a51b65094623f846f1b1636ac0e68251059b46bc6d2425188fe126419b82511b690ade6c98d8b1df2366a14ccda70122377c14c8de085670acc1ed8de085670f6c6d380911bbe0a6677c8de684fb11bc8e342538d0610d404b9163071e12fa0c3c683030d08fe09180db1b86094c6e486810cfe372c6e2874f1b7e15dc6df823f04a6372406d8dc308c6111c23785e704fa36f402a925711920ae40c982b310f222bc14c85cd083a07ec8d8861d0cb50ace2a8855309e212b418d91b08533111c92b82b904a6372406d8dc308c6197213ec4630962174c2078845108622bc43b854d0aa6110c0c992cb0cbd08fe09180db1b86094c6e4844708de09f46de82991b960bf43a7867f1b8a2a442e9823f18f10a66340812284fb111c02e8123119207ec1ca412384a6372406d8dc308c6111c6e38dbf024609f492b88c900ba53b415c8193095a043c25e869f26221a0c6e5874f0aee0a6411a427d85661a0c13e42b39b7a36fc21080db1b8612c41298dc9088e11bc18f81231b961d3c2bb84ab10ce31aa13ecdbf01b6370c6de84b104a63724223846f063e048c6e28a9118d1048e20f82531b92371c30f941d235e36e206dc44708de036c0459101010e470c6c6800f1b72027c22382b1055a0a3c6e38dbb03e60ee46e040db84a63724223846f235e048c6dc827d151250ec06d8dc11b1a0e4c6e3427d888e11bc0918159037608341298dc91b760e8c6e3827d1b8213d4a1a81ac84fb094c6e4844708de048c0dd83a31b8e187c8d78db9268a107ca0e41bb88de06ec56082fb05260282129c447003346b400c80df23d909460ab821d858646b4050801900a23fbc6eb81c482971d840df814a83c7078c10e857104a211bc34081a084a308742b8846d08de08e610a800507fd08961b487df09150876237846b08da10340fec03b000a0e7a0f1c46b0ae611bc2be83c6830f061c2cd86850e7e094496383e709fa2a9454d8187228a082c5c29395260106d602d813083370f4404640a58076066c31481e308de03e428480a5036a066a0f1c629056e1cb432881b5a1fe19fc962419b8076036c1728291074505de970876702970f4405040db8c56036a09ac2d30269036e01d846f01f2036c348869f0a0e052c01d90ff056e4d447a8800f002611bca7a867f0b8e087414d40db807611bc07c80db02ee052e01d846f01f20ac4867829b0746052c0454177807611bca7f93511ea205ec007850b013a1554936867f020610f20b3c03f1c1d040e01d90ff08de040a06dc0db007719dc01d816721fe0b220b3c03b24b212dc0b3816f8156100a0b3c2170335047e217843106a903062178288817b0f7c02080910136122201dc03b01561a0431580c105f60eac1df938307be0ac432983f1088a0f743a7811f21fa02f2060c3ab00760ac492280c10cfe1a040b390ff07e20a147eb8b1d03ae0f7c1ee844482cf1a0433f8167075600ec81c90ff02ee08341338491088a0b540b184f5093610c42da82f102de1ddc1b74179841a13d40b7416781820eac01d82b1248a05e487f8167045609b434083c908e20f6c1f88b1d0cfe0a120b3c2b121fe03041d5862b00764914002865325aa0f04340824507e208940da867f050a3f5c5948b1b163a2cac35a837903ae0c02060c16702f243fc060817c83832d943b68b62836b1caca80417d88e20a841154179a9d205dc17283c882ef02ac01d41678c5600ec158850d21fa022404590cf033600e49f3829b2a1206441a8835d043a16bc055816682df12440f2820c82cf124439c820c817b0f7c150826680770ac408e82b1248a00ec33f82ea8077030405e82b1248a059c22d83750ca6066401d844e818319fc006403b8076030493741678cfe0ac4922837521fe0ac492282eb06c2113c2da8167001a02f20b3c2b1248a07740cd80e5088d047601c808881df493c20c400d8a1a07f2002c0050156059c2dc80ef001a00140b382a30002116430f9275113e436c151811d226e0dd208ed2b308fe09340e0400d800a059c10b811d05460004077861f0c6a194c0bb800d06ea50ec22d816f0242) (ReplayFast.packedGroup 6 0x3ee1b0910300f2029407d80ff1c2a36748cd8e210206388c0ea85730e9e207c46f877e8207440c6ce86830332386a07fc07901f6032c6a983612206116439083b91b32362c8cd80811b3e187c23182a681f7440c03c80a5097208cc1dd837508b219ec14e81c881b7036c0528e0281b706dc22b80db1bfa43dc6ca80fb1bc20a446d58161235e466c6e88e0505da50ac26f841f033a381a07dc0db151237f206dc0991bc24e04a1d8dd1034a365204cc361036e0264436856d23fe466c7024099836e11bc06d856f24da107c1b080fb013203e206dc635036e095406d8dab02d6032c09140fb8c3a50748d78dd081b706dc390845904aa147c6d584f3037637fa04cc1b708a2026406d923523e9036e07d80999bc2029470181b705720b0c70291ff1132213c04c80ff1bfe08d421c8e07119237bc34185d31c0102666f080a51c0606dc1618e0523fe227c86d8899109e187c15c845908de02640fd80db1bfe10e440585cd024610740d58def27de36aa06dc1b71bc2029470182c31c0a47fc45187fb113e436c15c84f108a20a9403c82fb01b6072c1ed813305b2381c34191af048d03fe0528e03036e0b0c702845105f636ac04081f31bfa116427880ff1bc247fc44c9449119237ba07fc1b708a207cc6fe81b7058638140528e03270250ec6e8821b066d03ee8d481b6815b14342f3810280f3062c01d8205031602b421f807901f611da03cc18b098e01e42d88249107215b4a3087df091103ee0c580050cf21212056d103015903be33c8354818f10bc10a40ad8b2a01e40c580ad094a126c01781630162411420f924f0606339c41b819503261efc0c19215018d02b605680fb01fe01e40b184f503164114002841f01de19e400183fe81df116419f80ef093619ec41b82e721b643a207fc07902c6016c27a818b0bce09cc00281f506ae089433d951c81f7062c0568411031601e422c84f5092a03ec9a98419106e436c07f8683095102b603c818b015a0dd420880fb0302106207dc5b1049220e42b694610fbe123a056c12b028601e424b80b102c6116427a81cd0a7e00bc822841f24a6339c4188837216e1efc0a080c7076e03ec3f087b70159050e0c581b703020d52095c53f039a062c03c812b0fbe058c27a83f906ae16c421687391bda0e741db90210fc603ea095c16309ea1c841ab409789ea067a03cc0790b2e04ac27c81850a7211ac07c80690f0a18c404b85648257062c03c803b096a19ec0fc40fb81f6069a04bc4f908d64654902848718c101e60a18079031604aa03cc46b09f216540ab80970316051403c81850225050e0c5841b040e12d411886850316109c0a191030fbe08ac191817d09420d9423882db018508ee01f867907f508c60c58207096a19e40fc4207831600ea0fcc00507f507a600284b483c308c41b8418b831640ba069cb5f171e034c5a8418b8b2e499c967805503d249b209dc03b032a12d40b5816d095e440c25240cf819e120451140cf819e04ec51540cf819e062c5148613144e1df450d867903f1062e3bb8613144d033e3b480cf14521ddc3bd8a2721ea286a067c769276a062c513877d25f219dc50d80fd019e141427c831326aa4fca0c5c1e103f2289c3be8a1a82771db43b887751452289c3ca8a1a822b016c09d811502363c3209dc2071f6500a613882170bce016c01481a11e1a10c42da813b03163d94107808b0326339c836827d050a088c0d88a928447192c9b5418b8196068209dc1a10276032c7b2413b886204ec0c1818505f20102014c029025d056e0048222805310cc014815b0952032c0c58ec902b2061427b8f1503ff15c4144418b895211bc043800f0116027c16182b11e4650ac790415b8b6a10cc1388029023212642038839106e20ec3f587bf00fa019c0048007044e031c0aac29f02b2022a097c1551c32056c0978f1b072e032c7b8818b036305843ef8040831746bc80381b1212a16d40aa82851c3209c40ff8041014a060c0c541ffa35e401c0d890950b6a04bc78d839701963dc405882af093241d20d8c1b11f8a055411d41b1a0ea06c482f91af200e055470c812f1e3609b418487af106641d48d79007025e3c6c69d867f212d0706212942a8363055470c91590382421a0aac155014a425a0aac12f02aa033482f4155872e06c484a8de5200e19e483a8155213106c61cb8049025e3c6c15d91ad213104be1cb8d631ac207fc82f826b212e098c70c91b3025e0ae421d9095058606c484c426b84c6496470c4263a206056a0ffd103072e3f140ff823b815638620e0c39700aa41d486488c91ee2064c18e91031e35056e0558fc481ab07043bd87751731026e2868233033a026c14880ec813708cc936934508de0bf40e690f7026204ec05f831f013637fc6f98d9902b6126408b8a4f0a5e283a04dc19701aa026c3dc8da11b3e364c3a783a0813737ec21094b30136364a119c22f000a12da06ac53f027607340db926d046616846fe868301aa3802119c1cd027606dc237926d017e166487b8e071b2a00bc04d929f1c0a1f4c33c883503e237d411d8e00833b19ec0b3859924d903560f885b10aea03b40cb87d902be07c4119846f039a49b405f80d5056e365206ac1cd01da07c4119846f24da02fc2ba815f09ee14fca1d91010072022414f80d511b60aac3cf8df50532)) (q (ReplayFast.packedGroup 6 0x9400d802708da19e433d848309920fd41428fd7083e2e0c54987a3080a187441c83450ada053c38c853d27da2e343bb84a9036212ea088c491000a100c544811104ce11b4154813704c1044654483df000a100c2208499005a070a006c29f245e12bc09482a307be4e2c133400180021044021849f039a00ec2528005082603ec95787b1070e19e424e815908d23be420c400181f6010c000800d0cee073495783870cf219ec0888421085a0e0a088c111067210fc23b84bb08ae0402088c39f022211ca05ec421085a13541de400d878e19dc10a8457005e073495783870cf2131c1aa84d3253e16c493240018076010c0068465255e044c000848d06fa097420640018f62063c9578465039a143400081fd0d0602f4259815d087d044e1ff84ed042900360e68387001a12341be840d04ba0ffa080c499022e06a2021c079008613e4235803b095e00140ab840280871634235803b0256102c021808f255e1ec4006818f268a107c07e83ff06fa104c088848481fb163427c846b0201010e27c846b01e204ac205803b0b1a19ec07e85650086044c0c781e0825700ec03c812b09660e1c07d412b89f2001409580f107661232095c46b02ad04962bb8240824710b406d41038d3e1a3c25340ff807e0fea078c097004e03c42f3803b0002003425a40f1812e009c0e980270cfe001403c80ec818f024403c83de812f025c8808027012e00ec00284a50936006c015850d042a128c08c842f018e12bc0988a10818f0014286807903fa036c3ef813a812f009c002803b0036025c0ca80f1220605cc252843f018e0c0a078c027000a00ec076c0fb095d025e0c18005007602ac2574027803600ec1be80f107f611641ff80ed004e125c08c80ff012e122c0c1817b08060c54242409782b200ec1be84590e42025c242817302dd03fe07883fb01fe03ec3ef840281db006c076841281ff122c01d837d2386440416483b9082503c61ff80f10826006c08c802700760df407d8403245e4b7414f82c904da115c69d85b9085e20ec95f807d289503ee055801a81e3006c076d10302dd03960d5817481bf13849d540db89e607fa061c46302a102a60968c9a81370f2c0a681c481332f249da8306812b10b4800408584420bfa023c5b50ba6108c1b9404188de03e200dc0a5003609448d78041010a19ec88180790036113c6e88d8f1baa377406585771b4a13dc0238dd302c6082407440858082440c03c801b046611bc06591af0fbe37646c78ddb1baa36946e6845702c20204231861f0346214c01f81932355010600d823f00820264a1d92b3010a03b407f857f09ea02548d78dd91b9a076c6ed4095813200e4044801b235e025204cd1af00820264042823f0036113c6ec8dd31b1e37342bf8497027a466c6ed4099808208fc00d93811ba2374c6c79383021203b204ac0df089d02166fe8e0301323782020c041235e011e00d8125089d010687b823f003608cc06d91af1bb2376c6c7832f08ae00bc04d841f285e369496f81bb053e3754a048579093200bc20f8435285e21846e78da5096206ec6ea401b803601040528047042e08bc237808502464d0c91782230e9636cc0c2859b235601e420f90f71b3a380c04a8e1b048609bc2da867b1526061c0b08194812b380c70a846f086a1a0c33c8df7063e388c17a8c9b1c41021600d8041014a011c117846f21ee085c0e68e0302620c9c04286831c460f842c19343019e0b4c240936b1462291c53480eb156e087c51d4085842e386c14283f5039d011e117846f04fa08fc0f8809b068a34dc331809e8083006c87b80a5042e0104042823308da19e48e3828505d60c3411f826f036e04c41fa804714490216020801b21ee029410b85b904fa036c098823f013619e4997828507ea37d45b48a53022e4a9a020c01b083e021404a90d9285620e43f580a90082387454480c301f501060208094815343dc0928d9e812b021420f82eb003643dc1ba845703a22a2422d4085810a19e41194085883e010400d8a8921ee50ac07d82911b3e38146da849900590106092801b8036117400c816680370104052801b006208bc11f80db092a15fc04292b30376367419384a30262385452d83330b421a0c70d408581da07c427a815f083e0a5a00dc0a928760a8c020823f014a085c2dc801b083e4364a1588390ada48ac04a936b268619ec34180850fb902566d080e5270603c200dc5b9015250ec04a846f008208fc0528217090615bc09581030cf24cbc14283f50036126c6cd92a71b26108c5b4401b8b720a8c95b801b1072110c2b682ef24563682095c23f0d061e7c06d84a302620fd424a8a5d03ce3112081c5b90206367ca4281691c49040e2dc82a30c3e402489b889f1b424e0c86d824d01d902a604a80a9233637ac19b849501b503eea15919b1bd502a6151804101f608fa04ac09508b61c8405440fb8422036a054c041047e116c1ed8233014a085c33c82eb050a09bc33d80a8812b010411f836128760dd42dc80e503b9010607d810300821f7c22d4041a206029423780cb008236746d981950306083c0c98ce72a3e1f62020c0790196354c88182a308b21f7c6c88da7012202040b18095008216e446d409580f2024415182170cf61a0c6f583ad08c60252081c0fb0fbe378a07dc36101f603fe22e919b02cd) (ReplayFast.packedGroup 6 0x29c00080790076010c23c809d001e022481b80868087000400d803b00f2010c08d811900ca49b4251943900d64e040528ecb268600f49b585b900be2dda035c0792872128c769801b03223b348e183252686017c54740658036010c08d807902323b4c01d800100f2006c2c981150ade046c106811908f2120405f8ecf085213d400d802b04261c6c05283268087000423c806b010e022c007809f0086000423c806b010e003c04f84a32386022c03c813124da01bc038810d00c901c60008613110a0a3c2ae804080df01ac990406d898a2882035c0790262006c251806b0ab201b4055943880db006c52c806d09020f5c52784d114bd01b650f80630902293a035c001094600ec03c8191014a4e040df813108f214fc936936b00d6296c52e9343143e01bc21a86790d06184c03f8a5f0ec2298c3b8806c80df3e0c2bf8f9480db17dc9e888b922de4cb45208147071229840368a4480d7000493684a3270201e4098806b268601bc156813480df289c26c8a2280d7000493680a5270201e43098065a6d604c400d93431fae28940558f82808715541478040807706ec000402581c241aa006d1e10001001e00081f300f243dc0719345235e2a249b59343000a10f47c19257051e006c0988fd7144a0c9c1d88b22800b000495e93450b1a11e427c8252800300ec0028001001a10aa000c00d000a0004012800700350096012800500d6109a012c005000200940069103079100962168024804f10dc00d4025804e02ac00d81cd0bce0014000934b248a43dc07f84710b620f6c33d823708361d1c1b68583004a31041118c54804f0004055801b000a0ddc25a400580860014013801b0002440c05583690311010e0218027800a009c0009103256601bc257843f059e0192037d1af248a0a7c00092b3269600142f3802722061324038872100dd01c61ef8453059e1222037c63b113a20d412440438002440c0764005800a010c032d1af0529010e01384950002440c00284af0afe077c01880ab003619e41d9901d256612cc21f8421057900160009103000a010c16a86790805010e0218027000202ec151806f042202ac03287b1003501be01382a30cf2001404b934b0422122a021c0050002010c19f804d08da039a021c0050cf2010a013c215000a0ffc07782150002440c22080fb000200141ff846d220611049a583f92566131c27a80e7089a16cc19485810cf60682012c7690dc60d9c3a384e4801b43dc0004007a20605fa000c025000210ac0128001001a109c037801b094204e4003400d801a009c037c025000210ac0378427085a016c07f800d00f20f24250803b096a19ec22b8101083501be012800100d7016c11d4025804a01ac07d4025801a01ac07886770cf6006c01280790a7e0b54257811106d216c4063938302f101ae01d80950cf601ac2528005082501ae04a867b0472000425180950cf600342c9802500f201ac0ef8005067d01ae80e808f08aa0d6c41b8863085a125c2bf81172512505c1148c5f14b602bc256843700de01ac03890eb012617c46444095804a003403c80b7017a042404a81df095e10b42bf81ea812b003403c8025016e042480e80950afa0d0c2d885b905aa071c0668382812b0b9c22280e90afe0252084c11108aa0424089871b2a3a099425d411383be08042168100817b02dc012800d017a085438d81a0822312bc38d8444817b407403c80bd05aa12bc1ab85b108860d8a05ec0bd042a16c41aa40e985ce16c410040bda03a02f42c082e704020d8c2218356817b40741a140b7804a003403c84190922129425485b10e36160480e8095082100960068079007619e4012808f880600142574025817a1ec4006846b011e164c03c843b248a4e3c06686790076009480e8001094600bc24d80b7042a080425983e1084230f205bc00507fe12342048421016d02f6013800c804b00ec01240278cf203c2006c03b017a0034012c4a5000a19e4209400d817a00ec0068025005e044c2798571023e036c074842f0842006c33c80cd004e044208fd01d0cf2025a089c1fd0cf2103205ec00d004a00042518139022600bc08f80bd00364d4c2178119106e20ec06d87bf00fa0ef41f282730e8902f6012800d0076044c01780010272128c08f8123000a033409583bd017a16c418882c68257036c06f84210705048e1cf812303bd047e0ac901d003600ec8e183f509920a147eb8b76822700ec0068001004a04e424f8419094a092400288370826436c127867b09510036000800d022619e42134113a35e00041158025085a000409c84a1005e16d42038831107a20e43f5800700360ebc01d80cd096a1184a088320800f10b40178119235e08ac2da8271080e20e441b883b0fd61efc03e80670012001c113815507c90036000800c804b047c012811308220f1c33c803b042a134c7cc833108821f7c1fc411f804a0f1c089811f0cee085208fc411093600bc066801b0cf6068438d82190cf2047a089c03b047104461be85b9008746bc1644011883e0042013c00509650096000842a802315bc0f18482801b00ec0f483fa8003000401d80430a1a0034257839f23fa4b7400d829504da0094008837c804b4b748fe859b0cf219ec26483f5050a08045c1857704290036000803b001a115c00281110b36465c8fe818525ba))) (q (q (ReplayFast.packedGroup 6 0x3c348368029093601240bb80c9028a414407192691eca108c9c94025800601c433f868320fd000e8d78003004a115c033802f2206032c00c82a30fbe02c430f8337058a44dc0a9889928e6023a058cf0b0772409a033c5b9005f01e47f684f32206032c00c83b51dc63ce43ef8ff302c606b47e94003a35e0094001802f00cd01f60b981710235019e07f8067009200cc04e808702b207bc06f80730036185c02640678fbe014c065910309e615c403480ff005610bc15a821302d61c84a8e819d1e6e4e4c76f402f804a000c24a8319256e0cdc065883721b64eac0ac9103003204ac04387df032600cc7a7831d1ded000e24a80ff00064adc19b8831216e032c0048049013a064c03c910300323c648058f6e80134adc41d807d066e0a8c0188079085e09b481a80092206006403381191e31000e03c800301963cf2001c49500f203fc0018049013a064c8818ee7005e058c80587d919ce02c41a987d2800701e400191031dcd009603c81552206032c00c91af0fbe067c2178025285606847fb40259ed600947fe9031005a3c4a0d0c42f08ae187c231942b1dca3ceca3283ec833f46bc00c80cb00f23fac832906b1eb6118c040827482ab05540c09103235e06840cf4155830200fc8818154834301240a2803f030201947fe8f6b005a1f7c818419f807e0194789415580ca00920a1c1fb02850456217867f00e1044e0898109014103a60aa80e880a7014c08a8110833b03ac1f4813280b7038c02d419b9ef63b2c7be8f89024a3e020cbc4a307ea50e47c18b76831706547dc820d1f5e3f3c04b8164818300ac0604189836a00f450f8103015648a47d78a25085e3e0c50e8683019e3f3a0c3cfb928563dfa051c89d10a220d4038818100660224039828d04d217f4032828f23ce4364051415f8082057c331868483070604101923c81fb012c0c14005a68a03f413b867f0009060e1a38aa0830303fc024809e82ff012401a833b013d05f60248035013a027c0bcc077037a006a0bbc0270199016e02d828682eb016c140407580b60a1200dc075003501de03b801a80e701cc00d407b80f6006a0b9c27f003505c613c801a820310ec00d40338066006a01ac035003500de01b801a8093012400d4099a20e026207ec17101f903160628a8a810b319c042404784de011a05ac3b10f9d005e05a8016809f013c17e40bf820202fa0aac44902a905be27a81e481e31494078416d82020e2a03ac04900e901de024807680e701240394137826e352a0b5c1371a2d05a602a81010839058602a80ff02c1059e02d806300c228d450a8a3304b61dcc5164161883a07ec20b415788ae09ea0a5c431085e01ba059c0ff02ae18cc3878040802f005c0598146809f013c0a54125884a1264092415f8c56010206ac0d505c1057652a8b6e818f03ac1a483ea8107020c61f80c681cb13e4125408f811e3c12000c0e5000102fe05f800082af05dc0004155843a00020a5c14b00010106020800082a309f4000414f83e600020a6d3fd0001051e16e80008033006400040eb81d600020a2d0c90001050e260800082831d2c000413da3360002082c105000104eea7a800082734af4000405d80ba000209bcdaf000104d68d68000826749240004131a7f20002096c291000104ae10780008197032c0004123a4da000208fc6210001046e4508000822f46ac000409f813e0002029c0530001045615f800082270b04000404980920002050c0a10001027604e8000822342d4000410d835e0002084c1b30001040623a800081ff11bc000405580aa000207dca1b00c6290a077c545047903a618b800080db01b407480ef16e903c62aa81490d3103be2658b7c80d701ac0778a710ef62932077c76d0eea292a076cb7f172215145c1406d80da288a074c4db099e2dca036c06d143d039e0ec835e81c7000402982592169038600082f503360282049c2f301261ddc3b8877d18b9024e04987750ef632aa049cc590eda316a038c00100de01c40c2829108de024c8a891b3248a0004019804901c60b8a049c06f00e2061407d8fac80e3000403790f71e0e024c1488f5f204605848e187b1009a0a1412382ed150e498c122947d00e1024e544806f81d23eb483380a520ee01bc01d80431ebe50ec81180e10126160483d4093a0ee1c8433d8121083e46bc1c6804c80df41bc07392b31e0e03a47d690670aea13cc052907701260bbc20f949b00de03346fa40e781d20294073907681d300040658f5f01d2029483b40e9a0ce440c783816301d2408c1dc83ce81d3440c78390672702060c3d884a3050a091c24d8a8e81cf419c7af8fad032e15d4070902328761f6478340e1800213d40ed801920f10336336800080430654010816d02c23da2063c4e50ee6310205ec081066902de18792808153232400040a7a4ae000204bc71f0e36065204ac74f085212c4054405798fa015c3784051800201440dc809c81273c1c7cc906e811f010c049808f0035024e0718000811f01e40558ed080ff000421a94fc80e3006c1428fd7152501ae5378a6d0ede291a021c04300d6470a037c001006e097a035c00100f206ec9c0819080870294021807900d63ebc7be9439066e16e47d8867b1f523ebc7be94391f664adc151946280d7000403c80ab003606ec053406585860002021c0790076) (ReplayFast.packedGroup 6 0x148a140378aaa00da01ec03500d203fc36b804d020205f201bc181051e0102018c005008500b600287690126010c2d0402180261da415683f08027001407f800300420274009876921fa022404580330072010c070802f17760b5c0168b2b0246185c03a402f87e2095c0bd9426805b00143b480ff011200e402180e1006643f4001801305ae2cac24080e3278205d45df834b02cd004e0028001000a03fc00980eb0ed20fc412b8021013a50ec02193fb01150086007808880271da4016803127821cc40108773005e2ef401e801300b601841a58a32802700f407180ff0092060404e815f0aaa004c87e90c48027001402480e30302057c22880ff013a006c009803705060c3c14d8001013500f6002913527822ef4071806901fe19fc1e2868b0d8e0b445cd803d009205f404e804300fa168201ec061146606f41a5809d260e05d2010c005005a1da49e08731226a00c407f8bad176e2ed42fa80210cfe138c1fe8bae80434f045db8bad00d203fc038802109d213440248181145a2ec404e86dd037900c63b48617090200bc5d987710eda2edc8938bb8805f1dbc3ba87731796446c5e4402d8e9a1da40168481005e1dd43b98bc90c260262017c02f0ed228b458e8bb300be1dc43b68101176e4ed45dc402f8ed200bc5d987710eda2edc8ba8bb8805f1da43b787750ee6528c5e5402d805a00bc3b787750ee60b5c5908b270f262ca2017c00501fe00b43a68769163a2eb4031804900ee027401a8043005e2edc3b8910703ee1682017c0ff175a018c024809d020a048c0fb94c2805b01ec016805f05ae03ea016ca1500c22c7a00ac0e1000f03fc027875d002a19ac2af80a0800b0014055802e800b000c017812d000a107c00f80bf024500160528003005a3ebc002812d005e43dc8d780191db23e1402980a9000e126413680b702ea0622016c00500aa04b4017803100d203fc00180a521ee46bc00c81b500ce014c054813b000e02dc16f817500ba05a421a85df1fae473c08180f100d9001687b8003025a08340178031014a46bc0c780051f463b640ca803d1f0a0114185400580060064018818f235e04b4106800507323b6c7cb802d1f0d001601780a5000646bc018818f016a0014015942b28121a0c0cd40679efa50ac7d84031800600bc01890f7036900c6018802f00060294055806121ee46bc00c803d074e187ca0e8f7d02323b2a018c08b005e03fc00180ab21ee46bc04380531512003c0968111013a00c4146830f0272043c025817505ee019c341816d0336007c1368a1d142e033c50c83591435019e001802f014a3f5c1fa8f83144901660a6867904ed00be001802e809b2e149e080728063027c0a3828f029d00be01992ad0112012407f8181013a0a3c145814f031a051a014c0a50d09009601a8072804310bc2188070803f10942178f9a80130d3c55040038046029400c802108ae00ac0008151083e050403c80ff21ee465c91791af0fbe003c14f811105720a3c02084f10006187ca159409086a1a0c00480251fda3b9c04884990e3a007a012c61f046a1d3c453811f113615dca5a8fd2801304bc7a28fe9017a3fd2001c001245e465c0078111051a166c87b81850fbe46bc0188151044601e407f8113004a008400487690d06526c7eb800316862d445498b9106d61d42004c001245e465c0078111051e01040a891af04461f7c87b807901fe044c0128021083e166c34284350c2e0394014802f20e6401424c8008805f00bc7f39013024a3fca017c5b904da03b2014ceed1e460e4477b402581fe02cc33d808c80430734000859b02a201e407f811721ee06148cb922f235e043400782ad003202cc0888195051a0a3c02084fb0042009434284350c2e184c01884c3005e013413682ed005100c601882f6809b3fc4801900f1fca02548084031868207b2017cf091e2e3bfc78f80951e4100a65a08b3f168a2cec5a48771099a03ba012c1950b36050403c8683010a000c7eb8f731e3a4dcc0264021800248bc8cb800f02220a3c020805300320a34156819500f202cc0a891af04460a7c07f81170212061487b859b00d2179c13980030d0a02140108133033a082c0628143069e149c5bc907128fa03b2010c1371a46011c6b6400380b60d2c9014001814a000400180792206032c8d794d10fbe06540108023005610bc0128f111ed23fec08c826d05420bb4873815b07090096217802b26a6036c41b8f6d079a3c5a011c0cb220603fc024818100660274044810d05160a3c01180b90081000600180a50052032c7b080010b5e440c8d78f0907ea1f7c0b785e7182a0092014c003006100068d780008023339c00887d88003000401480790006440c024814501fe02740c980a520e241a47848f610ae61f62014d103000200bc2518003005200c60529068805300a40528f08805301e424d80290ae641c433f807100ea0322014c0ff005202740a281930fb202947b04029893601540148031022a10948264031801e493c77988391042032c18281d51e8d00be00180a51fe100a602485e7026210c4139807516cd000600180011fe21a047fa4001a206128c0018031004a179c2da802920d23c2402c907f08aa066469a80c90b3e0654418883700ea038c9348c87216e1efc86d8001065a3d82014d103004a179c25180790d02)) (q (ReplayFast.packedGroup 5 0x4a1d81d6801f00040558001039a002c00a4009815600060028001000a002407f80a528760ab49c0804301d202249c1800f041a02740c9801d1f6a004476a401d800a020427b801d00223ee47bf80c31f75007676c8ecb01863b6a005c0332691002600e8009003e04f405291af001600ac0168005000e0084a5e8fbc805b001c7e885931f8500ae0038fcf0b263f02010c56f23fe227444f883521b64d4c12a820d00763eaa005c56f000a002c7e68fbb1f620c647c3400b800a118c0108fa91f5e3df427983d304da002c0834021800a10bc0c3842f09e600ac060837b0425007e00e801f00b2048a00fc01d003e002400280071fa23ef47d99353107215b409191ff1f9e19fc13b80ad1f95007e1ea801d00120f6400280090d0219ec341801f00423ee47dd832b1f6d00860028007001203fc0108fc704e646bc091807507ea3e0c098819701a6027407391008043008420f8122803f1a0c33d868101fe1c643c8802d024e007a016c0051f723eec0ab8fb680430da4a2f83ce803f007c7d7836900e1007e00287490d22443438c80ff02ca08348d780f5007601440da8ba2803b002405280050092007401f81351f75007603480ff0252007400f8d0d1db205f48d78101004e04f47c28fc71f46011c7e6401f809203fc04e8193006646bc0448087002600540bf8159041a02bc06884f5027e006c3eb81010ada3e0ca30401d817600560028033010e0644009c04901fe02740c080330112021c147814901f1002600480ff009202740c08cff19fa02940198195235e05e409e8f79083e50ac7cb4009814a06548d7813d1ef23e5ca15842f1f19001e003801500060a7c044808b014a00cc004817b015602d2004c00501fe001c14f8089001e027401c80430026005400180090ed202dc0458191005e14ac1d4835d02220a4c02090430a1500260028007053e022401c804301fe003c04e801300061da4045802f001200b2009c013002b001c14f90fc802700140018007053e03fc3b48089014a003c01980390e8e02749c18193015608343e782a31efe0044765400981fe0052003c00500020014009876900420ab48a18005009a010c3b48007007a002407f8049006e0272004c005009a010c3b48007007a15bc01d80ab0012120405f801f0105002600280ab009a010c3b48007007a00ec09c82ad0012120405f801f000a1da441293c102ba007433f818b012e1c747c7401d8ed203dc36f93ed00ae00743b78fd716b100f61568769008a048c0498a6b0c2600f406a8b8500be01aa026c005055a03fc3b485a101c20114091809314d6184c06a8b8500d6017c019804c808b) (q (ReplayFast.packedGroup 4 0x88c013804101ba042c06c855f004a49a4141834d110a51f40158001005a292400340138022001400780090066022414580230026063401b40038006005c002800b0066005404380890036034401d4017800a004408080650051003e004800e802300140c04009809200160558019235e007c00280090006005c00881c10039007e002868304ee002431a91af02460fd47eb807529361e7c010400580aa102c00486350156029c0548035003e000c8d780cd07ea3f5c03a8f83000a0084a1d92b3023a03f401c804b006e0a3c56d8a25171a14fc0b08b43005e10545bf401f800610d403f8683003e048a004c0a5001100160028196807703fc0bf403981fe031a003c007047900de07f8146806b03fc09d402f800e3dda000c00118ad00b60008c4a8057000460b402180022d7a00fc0050b4100760038fd0802f001c7d34011800e3e22007c0ff013900260048683000e000c116400980321a140028001235e01d47eb8003029600240988111057202ac7dc87cf1f0a115416c87f7106642ec7e340098002048c3cf8b58800300041ed80110d02003c0048001039a007400886830cf600140ca803501fe440404491af02ee0a7c0bf8053002e035c06c80d10b260484012841f05060d34079806f2936409c05190dc803b50ec0074011801e) (ReplayFast.packedGroup 1 0x880030012003c00280a5002614fc2c9800d001600cc0438089235e00c40918183051e0a2c01d80530d06)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31353 : (runProg 6 (evenMask 217) (s31353,get4 s31353 0) p31353).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1.H4 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3910 := (m.poolC true [19] [4, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [41] [4, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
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
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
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
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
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
  have Z4545 := (m.poolC true [31, 61] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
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
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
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
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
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
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h24 h34 h70 h85 h88 h98 h104 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u104 (R u101 (R u70 Z1935 70) 101) 104)
  have u40 := (R u104 Z2011 104)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s31353 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3566,Z7557,(R u1 Z3 1)⟩,⟨Z822,Z4700,Z822,Z822⟩,⟨(R u34 (R Z1733 u33 33) 34),Z5579,(R u34 (R Z1733 u33 33) 34),(R u34 (R Z1733 u33 33) 34)⟩,⟨(R u120 Z2674 120),(R Z6865 u108 108),(R u120 Z2674 120),(R u120 Z2674 120)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3760,(R Z7832 u108 108),(R u37 (R u1 Z212 1) 37)⟩,⟨(R Z1036 u88 88),Z5072,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u120 (R u104 Z2054 104) 120),Z5789,(R u120 (R u104 Z2054 104) 120),(R u120 (R u104 Z2054 104) 120)⟩,⟨(R u120 (R u104 Z2899 104) 120),Z7124,(R u120 (R u104 Z2899 104) 120),(R u120 (R u104 Z2899 104) 120)⟩⟩,⟨⟨(R u91 Z541 91),Z4116,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1365 27),Z5251,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u101 Z2313 101),Z6314,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z3112 57),Z7263,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z710,Z4420,Z710,Z710⟩,⟨Z1520,Z5394,Z1520,Z1520⟩,⟨Z2451,Z6743,Z2451,Z2451⟩,⟨(R Z3290 u56 56),Z7406,(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3603,(R Z7713 u108 108),(R u65 Z33 65)⟩,⟨Z901,Z4944,Z901,Z901⟩,⟨(R u34 Z1820 34),Z5675,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R u37 Z2708 37),Z6881,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R (R Z350 u69 69) u72 72),Z3816,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨(R u24 Z1106 24),Z5106,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R (R Z2164 u98 98) u108 108),Z5845,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u121 Z2943 121),Z7158,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z588,Z4196,Z588,Z588⟩,⟨(R u91 Z1391 91),Z5320,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2354,Z6390,Z2354,Z2354⟩,⟨Z3178,Z7291,Z3178,Z3178⟩⟩,⟨⟨Z744,Z4488,Z744,Z744⟩,⟨Z1543,Z5437,Z1543,Z1543⟩,⟨(R Z2484 u108 108),Z6763,(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3313,Z7457,Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3645,Z7730,(R u1 Z90 1)⟩,⟨Z929,Z4993,Z929,Z929⟩,⟨(R u37 Z1876 37),Z5715,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2778,Z7054,Z2778,Z2778⟩⟩,⟨⟨Z475,Z3862,Z475,Z475⟩,⟨(R u85 Z1188 85),Z5146,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R Z2221 u108 108),Z6016,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2976 121),(R Z7181 u108 108),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z643,Z4264,Z643,Z643⟩,⟨(R u91 Z1423 91),Z5345,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2383,Z6532,Z2383,Z2383⟩,⟨Z3205,Z7317,Z3205,Z3205⟩⟩,⟨⟨Z771,Z4553,Z771,Z771⟩,⟨(R u91 Z1580 91),Z5474,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2588 u98 98),Z6787,(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3418,Z7480,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3726,Z7794,(R u8 Z159 8)⟩,⟨(R u91 Z977 91),Z5027,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1971 37),Z5758,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u120 Z2834 120),Z7079,(R u120 Z2834 120),(R u120 Z2834 120)⟩⟩,⟨⟨Z498,Z3890,Z498,Z498⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5175,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2239,Z6178,Z2239,Z2239⟩,⟨Z3066,Z7206,Z3066,Z3066⟩⟩,⟨⟨Z677,Z4348,Z677,Z677⟩,⟨Z1500,Z5368,Z1500,Z1500⟩,⟨Z2426,Z6686,Z2426,Z2426⟩,⟨Z3259,(R Z7380 u108 108),Z3259,Z3259⟩⟩,⟨⟨Z789,Z4620,Z789,Z789⟩,⟨(R u24 Z1626 24),Z5526,(R u24 Z1626 24),(R u24 Z1626 24)⟩,⟨Z2644,(R Z6832 u108 108),Z2644,Z2644⟩,⟨Z3464,Z7533,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3572,Z7561,(R u1 Z10 1)⟩,⟨(R Z828 u72 72),Z4728,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u34 (R Z1737 u33 33) 34),Z5610,(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,⟨(R u120 Z2684 120),Z6869,(R u120 Z2684 120),(R u120 Z2684 120)⟩⟩,⟨⟨(R (R (R u70 (R Z296 u69 69) 70) u72 72) u102 102),Z3784,Z7837,(R (R (R u70 (R Z296 u69 69) 70) u72 72) u102 102)⟩,⟨(R Z1041 u88 88),Z5076,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u121 Z2100 121),Z5797,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2929 57),(R Z7138 u108 108),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u91 Z550 91),Z4132,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1378 91),Z5276,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2322 101),Z6334,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z3137 121),(R Z7275 u108 108),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u70 Z714 70),Z4436,(R u70 Z714 70),(R u70 Z714 70)⟩,⟨Z1529,Z5402,Z1529,Z1529⟩,⟨(R Z2460 u40 40),Z6747,(R Z2460 u40 40),(R Z2460 u40 40)⟩,⟨Z3294,Z7410,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3615,(R Z7717 u108 108),(R u1 Z38 1)⟩,⟨Z907,Z4950,Z907,Z907⟩,⟨Z1827,Z5680,Z1827,Z1827⟩,⟨(R u101 Z2734 101),Z7038,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u24 (R u8 Z361 8) 24),Z3821,(R u24 (R u8 Z361 8) 24),(R u24 (R u8 Z361 8) 24)⟩,⟨(R u85 (R u70 Z1127 70) 85),Z5113,(R u85 (R u70 Z1127 70) 85),(R u85 (R u70 Z1127 70) 85)⟩,⟨(R Z2168 u98 98),Z5854,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u57 Z2947 57),Z7162,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z596,Z4212,Z596,Z596⟩,⟨(R u27 Z1395 27),Z5325,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2362,Z6498,Z2362,Z2362⟩,⟨Z3187,Z7298,Z3187,Z3187⟩⟩,⟨⟨Z751,Z4508,Z751,Z751⟩,⟨Z1548,Z5451,Z1548,Z1548⟩,⟨(R u121 Z2516 121),Z6770,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3337,(R Z7468 u108 108),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3661,(R Z7777 u108 108),(R u65 Z115 65)⟩,⟨Z933,Z5006,Z933,Z933⟩,⟨(R u101 Z1895 101),Z5724,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u120 Z2790 120),Z7063,(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨Z482,Z3868,Z482,Z482⟩,⟨(R u24 Z1203 24),Z5154,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2226,Z6102,Z2226,Z2226⟩,⟨(R u121 Z2980 121),Z7187,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z648,Z4280,Z648,Z648⟩,⟨(R u91 Z1427 91),Z5351,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2392,Z6590,Z2392,Z2392⟩,⟨Z3209,Z7347,Z3209,Z3209⟩⟩,⟨⟨Z775,Z4568,Z775,Z775⟩,⟨(R u91 Z1590 91),Z5491,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2592 u98 98),Z6791,(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3434,Z7484,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z175,Z3745,(R Z7820 u108 108),Z175⟩,⟨Z989,Z5036,Z989,Z989⟩,⟨(R u104 (R u101 Z1985 101) 104),Z5763,(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨(R u120 Z2840 120),Z7086,(R u120 Z2840 120),(R u120 Z2840 120)⟩⟩,⟨⟨Z504,Z4056,Z504,Z504⟩,⟨Z1307,Z5180,Z1307,Z1307⟩,⟨Z2243,Z6222,Z2243,Z2243⟩,⟨Z3074,Z7211,Z3074,Z3074⟩⟩,⟨⟨Z684,Z4368,Z684,Z684⟩,⟨Z1504,Z5376,Z1504,Z1504⟩,⟨Z2431,Z6698,Z2431,Z2431⟩,⟨Z3264,Z7385,Z3264,Z3264⟩⟩,⟨⟨(R u8 Z795 8),Z4640,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨Z1651,Z5537,Z1651,Z1651⟩,⟨Z2649,Z6836,Z2649,Z2649⟩,⟨Z3493,Z7538,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3578,Z7565,(R u65 Z21 65)⟩,⟨(R u85 (R u65 Z862 65) 85),Z4912,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R Z1787 u33 33),Z5632,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨Z2688,Z6873,Z2688,Z2688⟩⟩,⟨⟨(R u8 Z305 8),Z3793,Z7843,(R u8 Z305 8)⟩,⟨(R u85 Z1077 85),Z5081,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z2112,Z5814,Z2112,Z2112⟩,⟨(R u121 Z2933 121),Z7142,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4152,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1382 91),Z5283,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2341,Z6346,Z2341,Z2341⟩,⟨(R u121 Z3144 121),Z7280,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z720,Z4452,Z720,Z720⟩,⟨Z1534,Z5407,Z1534,Z1534⟩,⟨Z2465,Z6753,Z2465,Z2465⟩,⟨(R u120 Z3301 120),Z7439,(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3632,Z7721,(R u34 (R u1 Z45 1) 34)⟩,⟨Z918,Z4959,Z918,Z918⟩,⟨(R u34 Z1834 34),Z5690,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R Z7046 u108 108),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R u1 Z411 1),Z3830,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u85 (R u70 Z1131 70) 85),Z5125,(R u85 (R u70 Z1131 70) 85),(R u85 (R u70 Z1131 70) 85)⟩,⟨Z2175,Z5964,Z2175,Z2175⟩,⟨(R u57 Z2951 57),Z7166,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z613 u108 108),Z4228,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u27 Z1399 27),Z5329,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2371,Z6516,Z2371,Z2371⟩,⟨Z3195,Z7304,Z3195,Z3195⟩⟩,⟨⟨Z757,Z4524,Z757,Z757⟩,⟨(R u27 Z1559 27),Z5456,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u34 Z2553 34),Z6775,(R u34 Z2553 34),(R u34 Z2553 34)⟩,⟨Z3359,(R Z7472 u108 108),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3668,(R Z7781 u108 108),(R u65 Z125 65)⟩,⟨(R u27 Z941 27),Z5013,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1901 101),Z5736,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2804 u102 102),Z7067,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z486,Z3876,Z486,Z486⟩,⟨(R u24 (R u8 Z1209 8) 24),Z5160,(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨Z2231,Z6126,Z2231,Z2231⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7195 u108 108),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z666 u69 69),Z4296,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1447,Z5357,Z1447,Z1447⟩,⟨Z2406,(R Z6629 u108 108),Z2406,Z2406⟩,⟨Z3233,Z7352,Z3233,Z3233⟩⟩,⟨⟨(R u8 Z779 8),Z4585,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨(R u91 Z1597 91),Z5510,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2598,(R Z6799 u108 108),Z2598,Z2598⟩,⟨Z3443,Z7488,Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z187,Z3750,(R Z7824 u108 108),Z187⟩,⟨Z1005,Z5056,Z1005,Z1005⟩,⟨(R u101 Z1995 101),Z5774,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2858,Z7091,Z2858,Z2858⟩⟩,⟨⟨Z508,Z4076,Z508,Z508⟩,⟨Z1330,Z5191,Z1330,Z1330⟩,⟨Z2276,Z6238,Z2276,Z2276⟩,⟨(R Z3099 u108 108),Z7242,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R Z697 u6 6),Z4384,(R Z697 u6 6),(R Z697 u6 6)⟩,⟨Z1509,Z5381,Z1509,Z1509⟩,⟨Z2436,Z6710,Z2436,Z2436⟩,⟨Z3270,Z7391,Z3270,Z3270⟩⟩,⟨⟨Z806,Z4656,Z806,Z806⟩,⟨(R Z1656 u88 88),Z5556,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2656,Z6850,Z2656,Z2656⟩,⟨Z3512,(R Z7549 u108 108),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3593,Z7702,(R u65 Z26 65)⟩,⟨Z887,Z4940,Z887,Z887⟩,⟨Z1813,Z5661,Z1813,Z1813⟩,⟨Z2693,Z6877,Z2693,Z2693⟩⟩,⟨⟨Z343,Z3810,Z7848,Z343⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5086,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u34 Z2132 34),Z5821,(R u34 Z2132 34),(R u34 Z2132 34)⟩,⟨(R u121 Z2939 121),(R Z7154 u108 108),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z580,Z4180,Z580,Z580⟩,⟨(R u91 Z1387 91),Z5310,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2350,Z6378,Z2350,Z2350⟩,⟨Z3158,Z7285,Z3158,Z3158⟩⟩,⟨⟨Z733,Z4472,Z733,Z733⟩,⟨Z1538,Z5417,Z1538,Z1538⟩,⟨(R u104 Z2475 104),Z6759,(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨(R u120 Z3305 120),Z7443,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3639,Z7725,(R u70 (R u65 Z66 65) 70)⟩,⟨Z924,Z4982,Z924,Z924⟩,⟨Z1854,Z5705,Z1854,Z1854⟩,⟨(R Z2774 u56 56),Z7050,(R Z2774 u56 56),(R Z2774 u56 56)⟩⟩,⟨⟨Z455,Z3858,Z455,Z455⟩,⟨Z1148,Z5132,Z1148,Z1148⟩,⟨Z2207,(R Z6002 u108 108),Z2207,Z2207⟩,⟨(R u57 Z2956 57),Z7170,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z617 u108 108),Z4248,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u27 Z1403 27),Z5338,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2379 u102 102),Z6526,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3201,(R Z7313 u108 108),Z3201,Z3201⟩⟩,⟨⟨Z761,Z4544,Z761,Z761⟩,⟨(R u27 Z1566 27),Z5462,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u34 Z2560 34),Z6779,(R u34 Z2560 34),(R u34 Z2560 34)⟩,⟨Z3412,Z7476,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3718,Z7785,(R u65 Z130 65)⟩,⟨(R u91 Z967 91),Z5021,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1913 37),Z5750,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨(R Z2829 u56 56),(R Z7075 u108 108),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z492,Z3883,Z492,Z492⟩,⟨(R (R u24 Z1223 24) u56 56),Z5165,(R (R u24 Z1223 24) u56 56),(R (R u24 Z1223 24) u56 56)⟩,⟨Z2235,Z6154,Z2235,Z2235⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7199,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z671,Z4316,Z671,Z671⟩,⟨(R Z1473 u21 21),Z5363,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2415,(R Z6646 u108 108),Z2415,Z2415⟩,⟨Z3245,Z7368,Z3245,Z3245⟩⟩,⟨⟨Z784,Z4600,Z784,Z784⟩,⟨(R u24 Z1617 24),Z5519,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨Z2618,Z6803,Z2618,Z2618⟩,⟨Z3449,Z7518,Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z191,Z3755,(R Z7828 u108 108),Z191⟩,⟨Z1025,Z5065,Z1025,Z1025⟩,⟨(R u101 Z1999 101),Z5782,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u120 (R u104 Z2891 104) 120),Z7119,(R u120 (R u104 Z2891 104) 120),(R u120 (R u104 Z2891 104) 120)⟩⟩,⟨⟨Z512,Z4092,Z512,Z512⟩,⟨Z1355,Z5202,Z1355,Z1355⟩,⟨(R u101 Z2304 101),Z6290,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R Z3103 u108 108),Z7247,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u70 Z702 70),Z4400,(R u70 Z702 70),(R u70 Z702 70)⟩,⟨Z1513,Z5387,Z1513,Z1513⟩,⟨Z2442,Z6734,Z2442,Z2442⟩,⟨Z3277,Z7400,Z3277,Z3277⟩⟩,⟨⟨Z813,Z4676,Z813,Z813⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5574,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2663,Z6854,Z2663,Z2663⟩,⟨Z3550,Z7553,Z3550,Z3550⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3568,Z7558,(R u1 Z5 1)⟩,⟨(R Z824 u72 72),Z4704,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u34 (R Z1734 u33 33) 34),Z5599,(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,⟨(R u120 Z2678 120),(R Z6866 u108 108),(R u120 Z2678 120),(R u120 Z2678 120)⟩⟩,⟨⟨(R u70 Z290 70),Z3762,Z7833,(R u70 Z290 70)⟩,⟨(R Z1037 u88 88),Z5073,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u104 (R (R Z2059 u72 72) u102 102) 104),Z5790,(R u104 (R (R Z2059 u72 72) u102 102) 104),(R u104 (R (R Z2059 u72 72) u102 102) 104)⟩,⟨(R u120 (R u104 Z2902 104) 120),Z7125,(R u120 (R u104 Z2902 104) 120),(R u120 (R u104 Z2902 104) 120)⟩⟩,⟨⟨(R u91 Z544 91),Z4120,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1372 27),Z5255,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u101 Z2316 101),(R Z6324 u108 108),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z3118 57),(R Z7272 u108 108),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u70 Z711 70),Z4424,(R u70 Z711 70),(R u70 Z711 70)⟩,⟨Z1526,Z5397,Z1526,Z1526⟩,⟨Z2454,Z6744,Z2454,Z2454⟩,⟨Z3291,Z7407,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3604,(R Z7714 u108 108),(R (R u65 Z34 65) u69 69)⟩,⟨Z904,Z4945,Z904,Z904⟩,⟨(R u34 Z1821 34),Z5677,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u37 Z2712 37),Z6882,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R Z352 u69 69),Z3817,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u24 Z1108 24),Z5108,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R (R Z2165 u98 98) u108 108),Z5850,(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨(R u121 Z2944 121),Z7159,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z590,Z4200,Z590,Z590⟩,⟨(R u91 Z1392 91),Z5321,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2355,Z6392,Z2355,Z2355⟩,⟨Z3180,Z7292,Z3180,Z3180⟩⟩,⟨⟨Z747,Z4492,Z747,Z747⟩,⟨Z1544,Z5441,Z1544,Z1544⟩,⟨(R u57 Z2490 57),Z6764,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3322,Z7458,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3647,Z7731,(R u1 Z91 1)⟩,⟨Z930,Z5002,Z930,Z930⟩,⟨(R u37 Z1885 37),Z5716,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2779 u56 56),Z7057,(R Z2779 u56 56),(R Z2779 u56 56)⟩⟩,⟨⟨Z478,Z3863,Z478,Z478⟩,⟨(R u85 Z1190 85),Z5148,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z2222,Z6018,Z2222,Z2222⟩,⟨(R u121 Z2977 121),Z7182,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z644,Z4268,Z644,Z644⟩,⟨(R u91 Z1424 91),Z5346,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2387,(R Z6574 u108 108),Z2387,Z2387⟩,⟨Z3206,Z7318,Z3206,Z3206⟩⟩,⟨⟨Z772,Z4556,Z772,Z772⟩,⟨(R u91 Z1584 91),Z5475,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2589,Z6788,Z2589,Z2589⟩,⟨Z3420,Z7481,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3729,Z7795,(R u8 Z160 8)⟩,⟨(R u91 Z979 91),Z5028,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1972 37),Z5759,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u120 Z2836 120),Z7080,(R u120 Z2836 120),(R u120 Z2836 120)⟩⟩,⟨⟨Z499,Z3910,Z499,Z499⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5176,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2240,Z6190,Z2240,Z2240⟩,⟨Z3069,(R Z7208 u108 108),Z3069,Z3069⟩⟩,⟨⟨Z678,Z4352,Z678,Z678⟩,⟨Z1501,Z5371,Z1501,Z1501⟩,⟨Z2427,Z6688,Z2427,Z2427⟩,⟨Z3260,(R Z7381 u108 108),Z3260,Z3260⟩⟩,⟨⟨(R u8 Z791 8),Z4624,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨Z1629,Z5527,Z1629,Z1629⟩,⟨Z2645,Z6833,Z2645,Z2645⟩,⟨Z3465,Z7535,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3574,Z7562,(R u1 Z13 1)⟩,⟨(R Z829 u72 72),Z4732,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1765,Z5616,Z1765,Z1765⟩,⟨(R u120 Z2685 120),Z6870,(R u120 Z2685 120),(R u120 Z2685 120)⟩⟩,⟨⟨(R (R (R u70 (R Z297 u69 69) 70) u72 72) u102 102),Z3786,Z7839,(R (R (R u70 (R Z297 u69 69) 70) u72 72) u102 102)⟩,⟨(R u85 Z1069 85),Z5077,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u121 Z2102 121),Z5799,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2930 121),Z7139,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4136,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1379 91),Z5278,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2325,Z6338,Z2325,Z2325⟩,⟨(R u121 Z3138 121),(R Z7276 u108 108),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u70 Z715 70),Z4440,(R u70 Z715 70),(R u70 Z715 70)⟩,⟨Z1530,Z5403,Z1530,Z1530⟩,⟨(R Z2461 u40 40),Z6748,(R Z2461 u40 40),(R Z2461 u40 40)⟩,⟨(R u120 Z3295 120),Z7435,(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3616,Z7718,(R u34 (R u1 Z39 1) 34)⟩,⟨Z909,Z4951,Z909,Z909⟩,⟨Z1828,Z5684,Z1828,Z1828⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7039,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R u24 (R u8 Z370 8) 24),Z3822,(R u24 (R u8 Z370 8) 24),(R u24 (R u8 Z370 8) 24)⟩,⟨(R u85 Z1128 85),Z5115,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R (R Z2169 u98 98) u108 108),Z5872,(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R u57 Z2948 57),Z7163,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z602,Z4216,Z602,Z602⟩,⟨(R u27 Z1396 27),Z5326,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2365,Z6510,Z2365,Z2365⟩,⟨Z3192,(R Z7300 u108 108),Z3192,Z3192⟩⟩,⟨⟨Z752,Z4512,Z752,Z752⟩,⟨Z1553,Z5452,Z1553,Z1553⟩,⟨(R u121 Z2525 121),(R Z6772 u108 108),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3339,(R Z7469 u108 108),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3663,(R Z7778 u108 108),(R u65 Z116 65)⟩,⟨Z934,Z5010,Z934,Z934⟩,⟨(R u101 Z1896 101),Z5732,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u120 Z2792 120),Z7064,(R u120 Z2792 120),(R u120 Z2792 120)⟩⟩,⟨⟨Z483,Z3873,Z483,Z483⟩,⟨(R u24 (R u8 Z1204 8) 24),Z5155,(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨Z2227,Z6110,Z2227,Z2227⟩,⟨(R u121 Z2981 121),Z7188,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z654,Z4284,Z654,Z654⟩,⟨(R u91 Z1428 91),Z5352,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2401,Z6592,Z2401,Z2401⟩,⟨Z3210,Z7348,Z3210,Z3210⟩⟩,⟨⟨Z776,Z4572,Z776,Z776⟩,⟨(R u91 Z1591 91),Z5492,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2593 u98 98),Z6792,(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3437,Z7485,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z176,Z3746,(R Z7821 u108 108),Z176⟩,⟨(R u24 Z995 24),Z5039,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u104 (R u101 Z1986 101) 104),Z5767,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨(R u120 Z2841 120),(R Z7088 u108 108),(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨Z505,Z4060,Z505,Z505⟩,⟨Z1321,Z5181,Z1321,Z1321⟩,⟨Z2244,Z6224,Z2244,Z2244⟩,⟨Z3075,Z7212,Z3075,Z3075⟩⟩,⟨⟨Z687,Z4372,Z687,Z687⟩,⟨Z1506,Z5377,Z1506,Z1506⟩,⟨Z2432,Z6702,Z2432,Z2432⟩,⟨Z3265,Z7386,Z3265,Z3265⟩⟩,⟨⟨Z796,Z4644,Z796,Z796⟩,⟨(R Z1653 u88 88),Z5540,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2650,Z6837,Z2650,Z2650⟩,⟨Z3495,(R Z7546 u108 108),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3579,Z7566,(R u65 Z22 65)⟩,⟨(R u65 Z866 65),Z4935,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1788 u33 33),Z5641,(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨(R u120 Z2690 120),Z6874,(R u120 Z2690 120),(R u120 Z2690 120)⟩⟩,⟨⟨(R u8 Z308 8),Z3794,Z7844,(R u8 Z308 8)⟩,⟨(R u85 Z1083 85),Z5082,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨Z2117,Z5816,Z2117,Z2117⟩,⟨(R u121 Z2934 121),Z7143,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z565,Z4164,Z565,Z565⟩,⟨(R u91 Z1383 91),Z5286,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2342,Z6358,Z2342,Z2342⟩,⟨(R u121 Z3149 121),Z7281,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z724,Z4460,Z724,Z724⟩,⟨Z1535,Z5409,Z1535,Z1535⟩,⟨(R u104 Z2469 104),Z6755,(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3302,Z7440,Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3633,Z7722,(R u70 (R u65 Z62 65) 70)⟩,⟨Z920,Z4963,Z920,Z920⟩,⟨Z1838,Z5691,Z1838,Z1838⟩,⟨(R u101 (R u85 Z2746 85) 101),Z7047,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R u65 Z434 65),Z3835,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u70 Z1138 70),Z5127,(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨Z2193,Z5974,Z2193,Z2193⟩,⟨(R u57 Z2952 57),Z7167,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z614 u108 108),Z4232,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u27 Z1400 27),Z5334,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2374,Z6518,Z2374,Z2374⟩,⟨Z3196,Z7305,Z3196,Z3196⟩⟩,⟨⟨Z758,Z4528,Z758,Z758⟩,⟨(R u27 Z1560 27),Z5457,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2554,Z6776,Z2554,Z2554⟩,⟨Z3384,(R Z7473 u108 108),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3670,Z7782,(R u65 Z126 65)⟩,⟨(R u27 Z945 27),Z5015,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u102 102),Z5737,(R (R u101 (R Z1904 u69 69) 101) u102 102),(R (R u101 (R Z1904 u69 69) 101) u102 102)⟩,⟨Z2806,Z7068,Z2806,Z2806⟩⟩,⟨⟨Z488,Z3879,Z488,Z488⟩,⟨(R u24 (R u8 Z1213 8) 24),Z5162,(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨Z2232,Z6134,Z2232,Z2232⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7196,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R Z668 u69 69),Z4304,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R Z1468 u21 21),Z5360,(R Z1468 u21 21),(R Z1468 u21 21)⟩,⟨Z2407,(R Z6630 u108 108),Z2407,Z2407⟩,⟨Z3234,(R Z7363 u108 108),Z3234,Z3234⟩⟩,⟨⟨Z780,Z4588,Z780,Z780⟩,⟨(R u91 Z1598 91),Z5512,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2600,Z6800,Z2600,Z2600⟩,⟨Z3445,(R Z7515 u108 108),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3752,(R Z7825 u108 108),(R Z188 u72 72)⟩,⟨(R u24 Z1008 24),Z5057,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u101 Z1996 101),Z5776,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u120 Z2886 120),Z7092,(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨Z509,Z4080,Z509,Z509⟩,⟨Z1331,Z5192,Z1331,Z1331⟩,⟨(R u37 Z2278 37),Z6250,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3100,Z7243,Z3100,Z3100⟩⟩,⟨⟨(R u70 Z699 70),Z4388,(R u70 Z699 70),(R u70 Z699 70)⟩,⟨Z1510,Z5382,Z1510,Z1510⟩,⟨Z2438,Z6731,Z2438,Z2438⟩,⟨Z3271,Z7392,Z3271,Z3271⟩⟩,⟨⟨Z807,Z4664,Z807,Z807⟩,⟨(R Z1657 u88 88),Z5557,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2657,Z6851,Z2657,Z2657⟩,⟨Z3515,(R Z7550 u108 108),Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3595,Z7703,(R u65 Z27 65)⟩,⟨Z894,Z4941,Z894,Z894⟩,⟨Z1814,Z5671,Z1814,Z1814⟩,⟨Z2697,Z6878,Z2697,Z2697⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z3811,Z7850,(R (R Z347 u69 69) u72 72)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5093,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u34 Z2135 34),Z5822,(R u34 Z2135 34),(R u34 Z2135 34)⟩,⟨(R u121 Z2940 121),(R Z7155 u108 108),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z583,Z4184,Z583,Z583⟩,⟨(R u91 Z1388 91),Z5314,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2351,Z6382,Z2351,Z2351⟩,⟨Z3172,Z7286,Z3172,Z3172⟩⟩,⟨⟨Z737,Z4476,Z737,Z737⟩,⟨Z1540,Z5428,Z1540,Z1540⟩,⟨(R u104 Z2476 104),Z6760,(R u104 Z2476 104),(R u104 Z2476 104)⟩,⟨(R u120 Z3307 120),(R Z7454 u108 108),(R u120 Z3307 120),(R u120 Z3307 120)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3641,Z7726,(R u70 (R u65 Z67 65) 70)⟩,⟨Z926,Z4984,Z926,Z926⟩,⟨(R u104 Z1863 104),Z5706,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R Z2775 u56 56),Z7051,(R Z2775 u56 56),(R Z2775 u56 56)⟩⟩,⟨⟨Z459,Z3859,Z459,Z459⟩,⟨(R u24 Z1158 24),Z5135,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R Z2217 u108 108),Z6006,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2973 121),Z7171,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z618,Z4252,Z618,Z618⟩,⟨(R u27 Z1404 27),Z5340,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2380 u102 102),Z6529,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3202,Z7314,Z3202,Z3202⟩⟩,⟨⟨Z765,Z4545,Z765,Z765⟩,⟨(R u27 Z1570 27),Z5463,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2563,Z6782,Z2563,Z2563⟩,⟨Z3413,Z7477,Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z141,Z3719,Z7788,Z141⟩,⟨(R u91 Z970 91),Z5022,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1958,Z5751,Z1958,Z1958⟩,⟨(R Z2830 u56 56),Z7076,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z495,Z3885,Z495,Z495⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5171,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2236,Z6158,Z2236,Z2236⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7200,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z672,Z4320,Z672,Z672⟩,⟨(R u85 Z1475 85),Z5364,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2418,Z6662,Z2418,Z2418⟩,⟨Z3247,(R Z7377 u108 108),Z3247,Z3247⟩⟩,⟨⟨(R u8 Z785 8),Z4604,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u24 Z1620 24),Z5521,(R u24 Z1620 24),(R u24 Z1620 24)⟩,⟨Z2626,Z6804,Z2626,Z2626⟩,⟨Z3456,Z7519,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3756,(R Z7829 u108 108),(R Z192 u72 72)⟩,⟨Z1029,Z5066,Z1029,Z1029⟩,⟨(R u101 Z2000 101),Z5786,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u120 (R u104 Z2893 104) 120),(R Z7121 u108 108),(R u120 (R u104 Z2893 104) 120),(R u120 (R u104 Z2893 104) 120)⟩⟩,⟨⟨(R u27 Z518 27),Z4096,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1356,Z5206,Z1356,Z1356⟩,⟨(R u101 Z2307 101),Z6294,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3105,(R Z7258 u108 108),Z3105,Z3105⟩⟩,⟨⟨(R u70 Z705 70),Z4404,(R u70 Z705 70),(R u70 Z705 70)⟩,⟨Z1516,Z5388,Z1516,Z1516⟩,⟨Z2445,Z6737,Z2445,Z2445⟩,⟨Z3280,Z7402,Z3280,Z3280⟩⟩,⟨⟨Z815,Z4684,Z815,Z815⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5575,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2667,Z6855,Z2667,Z2667⟩,⟨Z3551,Z7554,Z3551,Z3551⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3569,Z7559,(R u1 Z6 1)⟩,⟨(R Z825 u72 72),Z4708,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u34 (R Z1735 u33 33) 34),Z5606,(R u34 (R Z1735 u33 33) 34),(R u34 (R Z1735 u33 33) 34)⟩,⟨(R u120 Z2679 120),(R Z6867 u108 108),(R u120 Z2679 120),(R u120 Z2679 120)⟩⟩,⟨⟨(R (R u70 (R Z294 u69 69) 70) u72 72),Z3763,Z7834,(R (R u70 (R Z294 u69 69) 70) u72 72)⟩,⟨(R Z1038 u88 88),Z5074,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u57 Z2067 57),Z5793,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u120 (R Z2907 u88 88) 120),Z7126,(R u120 (R Z2907 u88 88) 120),(R u120 (R Z2907 u88 88) 120)⟩⟩,⟨⟨(R u91 Z546 91),Z4124,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1374 27),Z5266,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u101 Z2317 101),Z6328,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z3132 121),(R Z7273 u108 108),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u70 Z712 70),Z4428,(R u70 Z712 70),(R u70 Z712 70)⟩,⟨Z1527,Z5400,Z1527,Z1527⟩,⟨Z2458,Z6745,Z2458,Z2458⟩,⟨(R u120 Z3292 120),Z7408,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩⟩,⟨⟨⟨Z35,Z3613,(R Z7715 u108 108),Z35⟩,⟨Z905,Z4946,Z905,Z905⟩,⟨(R u34 Z1822 34),Z5678,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u37 Z2714 37),Z6883,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u8 Z358 8),Z3818,(R u8 Z358 8),(R u8 Z358 8)⟩,⟨(R u24 Z1110 24),Z5109,(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R Z2166 u108 108),Z5851,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u121 Z2945 121),Z7160,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z591,Z4204,Z591,Z591⟩,⟨(R u91 Z1393 91),Z5322,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2359,Z6394,Z2359,Z2359⟩,⟨Z3181,Z7293,Z3181,Z3181⟩⟩,⟨⟨Z748,Z4496,Z748,Z748⟩,⟨Z1545,Z5443,Z1545,Z1545⟩,⟨(R u57 Z2493 57),Z6765,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3323,Z7459,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3649,Z7732,(R u1 Z92 1)⟩,⟨Z931,Z5003,Z931,Z931⟩,⟨(R u37 (R Z1888 u33 33) 37),Z5719,(R u37 (R Z1888 u33 33) 37),(R u37 (R Z1888 u33 33) 37)⟩,⟨(R u120 Z2781 120),Z7059,(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨Z480,Z3864,Z480,Z480⟩,⟨(R Z1199 u88 88),Z5150,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2224,Z6022,Z2224,Z2224⟩,⟨(R u121 Z2978 121),Z7183,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z645,Z4272,Z645,Z645⟩,⟨(R u91 Z1425 91),Z5349,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2388,(R Z6576 u108 108),Z2388,Z2388⟩,⟨Z3207,Z7319,Z3207,Z3207⟩⟩,⟨⟨Z773,Z4560,Z773,Z773⟩,⟨(R u91 Z1585 91),Z5478,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2590 u98 98),Z6789,(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3432,Z7482,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z161,Z3742,(R Z7818 u108 108),Z161⟩,⟨(R u91 Z980 91),Z5029,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1973 37),Z5760,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u120 Z2837 120),Z7081,(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨Z500,Z3938,Z500,Z500⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5177,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2241,(R Z6206 u108 108),Z2241,Z2241⟩,⟨Z3072,Z7209,Z3072,Z3072⟩⟩,⟨⟨Z681,Z4360,Z681,Z681⟩,⟨Z1502,Z5372,Z1502,Z1502⟩,⟨Z2429,Z6690,Z2429,Z2429⟩,⟨Z3262,(R Z7382 u108 108),Z3262,Z3262⟩⟩,⟨⟨Z793,Z4628,Z793,Z793⟩,⟨Z1642,Z5529,Z1642,Z1642⟩,⟨Z2646,Z6834,Z2646,Z2646⟩,⟨Z3488,Z7536,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3575,Z7563,(R (R u1 Z18 1) u33 33)⟩,⟨Z830,Z4908,Z830,Z830⟩,⟨Z1773,Z5618,Z1773,Z1773⟩,⟨(R u120 Z2686 120),Z6871,(R u120 Z2686 120),(R u120 Z2686 120)⟩⟩,⟨⟨(R (R u70 (R Z298 u69 69) 70) u102 102),Z3789,Z7840,(R (R u70 (R Z298 u69 69) 70) u102 102)⟩,⟨(R u85 Z1070 85),Z5078,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u121 Z2106 121),Z5800,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2931 121),Z7140,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4144,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1380 91),Z5279,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2329,Z6340,Z2329,Z2329⟩,⟨(R u121 Z3142 121),(R Z7277 u108 108),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z716,Z4444,Z716,Z716⟩,⟨Z1531,Z5405,Z1531,Z1531⟩,⟨(R u104 Z2463 104),Z6749,(R u104 Z2463 104),(R u104 Z2463 104)⟩,⟨(R u120 Z3298 120),(R Z7437 u108 108),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3619,Z7719,(R u1 Z43 1)⟩,⟨Z910,Z4955,Z910,Z910⟩,⟨(R u34 Z1832 34),Z5687,(R u34 Z1832 34),(R u34 Z1832 34)⟩,⟨(R u101 Z2738 101),Z7042,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R (R u8 (R Z375 u6 6) 8) u40 40),Z3823,(R (R u8 (R Z375 u6 6) 8) u40 40),(R (R u8 (R Z375 u6 6) 8) u40 40)⟩,⟨(R u85 (R u70 Z1129 70) 85),Z5116,(R u85 (R u70 Z1129 70) 85),(R u85 (R u70 Z1129 70) 85)⟩,⟨Z2170,Z5958,Z2170,Z2170⟩,⟨(R u57 Z2949 57),Z7164,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z605,Z4220,Z605,Z605⟩,⟨(R u27 Z1397 27),Z5327,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2367,Z6512,Z2367,Z2367⟩,⟨Z3193,Z7301,Z3193,Z3193⟩⟩,⟨⟨Z754,Z4516,Z754,Z754⟩,⟨(R u27 Z1554 27),Z5454,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u121 Z2529 121),Z6773,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3341,(R Z7470 u108 108),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3665,(R Z7779 u108 108),(R u65 Z117 65)⟩,⟨Z935,Z5011,Z935,Z935⟩,⟨(R u101 Z1898 101),Z5733,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u120 Z2794 120),Z7065,(R u120 Z2794 120),(R u120 Z2794 120)⟩⟩,⟨⟨Z484,Z3874,Z484,Z484⟩,⟨(R u24 Z1206 24),Z5156,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2229,Z6112,Z2229,Z2229⟩,⟨(R u121 Z2982 121),Z7191,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z660,Z4288,Z660,Z660⟩,⟨(R u91 Z1429 91),Z5354,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2403,Z6594,Z2403,Z2403⟩,⟨Z3211,Z7350,Z3211,Z3211⟩⟩,⟨⟨Z777,Z4580,Z777,Z777⟩,⟨(R u91 Z1592 91),Z5493,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2594,Z6795,Z2594,Z2594⟩,⟨Z3439,Z7486,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z181,Z3747,(R Z7822 u108 108),Z181⟩,⟨(R u24 Z1001 24),Z5040,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u104 (R u101 Z1987 101) 104),Z5772,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨Z2845,Z7089,Z2845,Z2845⟩⟩,⟨⟨Z506,Z4068,Z506,Z506⟩,⟨Z1324,Z5184,Z1324,Z1324⟩,⟨Z2245,Z6226,Z2245,Z2245⟩,⟨Z3076,Z7213,Z3076,Z3076⟩⟩,⟨⟨Z690,Z4376,Z690,Z690⟩,⟨Z1507,Z5379,Z1507,Z1507⟩,⟨Z2433,Z6704,Z2433,Z2433⟩,⟨Z3267,Z7389,Z3267,Z3267⟩⟩,⟨⟨(R u8 Z797 8),Z4648,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R Z1654 u88 88),Z5550,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2651,Z6838,Z2651,Z2651⟩,⟨Z3496,(R Z7547 u108 108),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3589,(R Z7698 u108 108),(R u65 Z23 65)⟩,⟨(R u85 (R u65 Z868 65) 85),Z4937,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1799,Z5652,Z1799,Z1799⟩,⟨(R u120 Z2691 120),Z6875,(R u120 Z2691 120),(R u120 Z2691 120)⟩⟩,⟨⟨(R u8 Z309 8),Z3795,Z7845,(R u8 Z309 8)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5083,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u34 Z2128 34),Z5818,(R u34 Z2128 34),(R u34 Z2128 34)⟩,⟨(R u121 Z2935 121),(R Z7152 u108 108),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z576,Z4168,Z576,Z576⟩,⟨(R u91 Z1384 91),Z5292,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2345,Z6366,Z2345,Z2345⟩,⟨(R u121 Z3150 121),Z7282,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z726,Z4464,Z726,Z726⟩,⟨Z1536,Z5410,Z1536,Z1536⟩,⟨(R u104 Z2470 104),(R Z6757 u108 108),(R u104 Z2470 104),(R u104 Z2470 104)⟩,⟨Z3303,Z7441,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3635,Z7723,(R u65 Z63 65)⟩,⟨Z921,Z4965,Z921,Z921⟩,⟨(R u104 Z1850 104),Z5692,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2753,Z7048,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z437 65),Z3841,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u70 Z1140 70),Z5129,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z2194,Z5986,Z2194,Z2194⟩,⟨(R u57 Z2953 57),Z7168,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z615 u108 108),Z4236,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u27 Z1401 27),Z5335,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2376 u102 102),Z6522,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3198,Z7306,Z3198,Z3198⟩⟩,⟨⟨Z759,Z4532,Z759,Z759⟩,⟨(R u27 Z1564 27),Z5458,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u34 Z2557 34),Z6777,(R u34 Z2557 34),(R u34 Z2557 34)⟩,⟨Z3390,Z7474,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3713,Z7783,(R u65 Z127 65)⟩,⟨(R u27 Z954 27),Z5019,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 (R u34 Z1910 34) 37),Z5741,(R u37 (R u34 Z1910 34) 37),(R u37 (R u34 Z1910 34) 37)⟩,⟨Z2817,Z7071,Z2817,Z2817⟩⟩,⟨⟨Z489,Z3880,Z489,Z489⟩,⟨(R u24 (R u8 Z1215 8) 24),Z5163,(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨Z2233,Z6146,Z2233,Z2233⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7197,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R Z669 u69 69),Z4308,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R Z1469 u21 21),Z5361,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2412,(R Z6636 u108 108),Z2412,Z2412⟩,⟨Z3236,Z7365,Z3236,Z3236⟩⟩,⟨⟨(R u8 Z782 8),Z4592,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨Z1606,Z5515,Z1606,Z1606⟩,⟨Z2601,Z6801,Z2601,Z2601⟩,⟨Z3446,Z7516,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3753,(R Z7826 u108 108),(R Z189 u72 72)⟩,⟨Z1013,Z5061,Z1013,Z1013⟩,⟨(R u101 Z1997 101),Z5778,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u120 Z2887 120),Z7093,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z510,Z4084,Z510,Z510⟩,⟨Z1353,Z5196,Z1353,Z1353⟩,⟨(R u37 Z2285 37),Z6258,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R Z3101 u108 108),Z7245,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z700,Z4392,Z700,Z700⟩,⟨Z1511,Z5383,Z1511,Z1511⟩,⟨Z2439,Z6732,Z2439,Z2439⟩,⟨Z3274,Z7395,Z3274,Z3274⟩⟩,⟨⟨Z809,Z4668,Z809,Z809⟩,⟨(R Z1658 u88 88),Z5558,(R Z1658 u88 88),(R Z1658 u88 88)⟩,⟨Z2661,Z6852,Z2661,Z2661⟩,⟨Z3540,(R Z7551 u108 108),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3596,Z7704,(R u65 Z31 65)⟩,⟨Z896,Z4942,Z896,Z896⟩,⟨Z1817,Z5673,Z1817,Z1817⟩,⟨Z2700,Z6879,Z2700,Z2700⟩⟩,⟨⟨(R (R Z348 u69 69) u72 72),Z3813,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5095,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨Z2140,Z5829,Z2140,Z2140⟩,⟨(R u121 Z2941 121),(R Z7156 u108 108),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z586,Z4188,Z586,Z586⟩,⟨(R u91 Z1389 91),Z5316,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2352,Z6386,Z2352,Z2352⟩,⟨Z3173,Z7287,Z3173,Z3173⟩⟩,⟨⟨Z739,Z4480,Z739,Z739⟩,⟨Z1541,Z5431,Z1541,Z1541⟩,⟨Z2477,Z6761,Z2477,Z2477⟩,⟨(R u120 Z3308 120),Z7455,(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3642,Z7727,(R u65 Z69 65)⟩,⟨Z927,Z4985,Z927,Z927⟩,⟨(R (R Z1868 u98 98) u108 108),Z5708,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R Z2776 u56 56),Z7052,(R Z2776 u56 56),(R Z2776 u56 56)⟩⟩,⟨⟨Z471,Z3860,Z471,Z471⟩,⟨(R Z1174 u21 21),Z5136,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R Z2219 u108 108),Z6010,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2974 121),Z7172,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z621,Z4256,Z621,Z621⟩,⟨(R u91 Z1421 91),Z5341,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2381 u102 102),Z6530,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3203,Z7315,Z3203,Z3203⟩⟩,⟨⟨Z768,Z4548,Z768,Z768⟩,⟨(R u27 Z1571 27),Z5470,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2582,Z6784,Z2582,Z2582⟩,⟨Z3415,Z7478,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u8 Z147 8),Z3722,Z7789,(R u8 Z147 8)⟩,⟨(R u91 Z971 91),Z5023,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1969 37),Z5752,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R Z2831 u56 56),Z7077,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z496,Z3886,Z496,Z496⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5172,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2237,Z6162,Z2237,Z2237⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7201,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z674,Z4328,Z674,Z674⟩,⟨(R u85 Z1482 85),Z5366,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2421,Z6664,Z2421,Z2421⟩,⟨Z3257,(R Z7378 u108 108),Z3257,Z3257⟩⟩,⟨⟨(R u8 Z786 8),Z4612,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨(R u24 Z1621 24),Z5523,(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨Z2641,Z6805,Z2641,Z2641⟩,⟨Z3458,Z7521,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R Z193 u72 72),Z3757,(R Z7830 u108 108),(R Z193 u72 72)⟩,⟨Z1031,Z5070,Z1031,Z1031⟩,⟨(R u120 (R u104 Z2043 104) 120),Z5787,(R u120 (R u104 Z2043 104) 120),(R u120 (R u104 Z2043 104) 120)⟩,⟨(R u120 Z2896 120),Z7122,(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨(R u27 Z522 27),Z4100,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1357,Z5245,Z1357,Z1357⟩,⟨(R u101 Z2310 101),Z6306,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z3106 57),Z7259,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u70 Z706 70),Z4412,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨Z1518,Z5390,Z1518,Z1518⟩,⟨Z2447,(R Z6741 u108 108),Z2447,Z2447⟩,⟨Z3283,(R Z7404 u108 108),Z3283,Z3283⟩⟩,⟨⟨Z816,Z4688,Z816,Z816⟩,⟨(R u34 Z1726 34),Z5576,(R u34 Z1726 34),(R u34 Z1726 34)⟩,⟨(R Z2670 u56 56),(R Z6863 u108 108),(R Z2670 u56 56),(R Z2670 u56 56)⟩,⟨Z3563,Z7555,Z3563,Z3563⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3570,Z7560,(R u1 Z9 1)⟩,⟨(R Z827 u72 72),Z4724,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u34 (R Z1736 u33 33) 34),Z5608,(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨(R u120 Z2680 120),(R Z6868 u108 108),(R u120 Z2680 120),(R u120 Z2680 120)⟩⟩,⟨⟨(R (R (R u70 (R Z295 u69 69) 70) u72 72) u102 102),Z3783,Z7836,(R (R (R u70 (R Z295 u69 69) 70) u72 72) u102 102)⟩,⟨(R Z1040 u88 88),Z5075,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u121 Z2093 121),Z5796,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2924 57),Z7127,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u91 Z548 91),Z4128,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1377 27),Z5268,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2320 101),Z6332,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z3136 121),(R Z7274 u108 108),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z713,Z4432,Z713,Z713⟩,⟨Z1528,Z5401,Z1528,Z1528⟩,⟨(R Z2459 u40 40),Z6746,(R Z2459 u40 40),(R Z2459 u40 40)⟩,⟨Z3293,Z7409,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3614,(R Z7716 u108 108),(R u1 Z37 1)⟩,⟨Z906,Z4949,Z906,Z906⟩,⟨Z1826,Z5679,Z1826,Z1826⟩,⟨(R u101 Z2729 101),Z7037,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z3820,(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨Z1113,Z5112,Z1113,Z1113⟩,⟨(R (R Z2167 u98 98) u108 108),Z5852,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨Z2946,Z7161,Z2946,Z2946⟩⟩,⟨⟨Z592,Z4208,Z592,Z592⟩,⟨Z1394,Z5324,Z1394,Z1394⟩,⟨Z2361,Z6398,Z2361,Z2361⟩,⟨Z3186,Z7296,Z3186,Z3186⟩⟩,⟨⟨Z749,Z4504,Z749,Z749⟩,⟨Z1546,Z5447,Z1546,Z1546⟩,⟨(R u57 Z2499 57),Z6768,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3326,Z7460,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3651,(R Z7776 u108 108),(R u1 Z101 1)⟩,⟨Z932,Z5005,Z932,Z932⟩,⟨(R u101 Z1894 101),Z5723,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2788,(R Z7061 u108 108),Z2788,Z2788⟩⟩,⟨⟨Z481,Z3866,Z481,Z481⟩,⟨(R u24 Z1202 24),Z5152,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2225,Z6026,Z2225,Z2225⟩,⟨(R u121 Z2979 121),Z7185,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z647,Z4276,Z647,Z647⟩,⟨(R u91 Z1426 91),Z5350,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2389,Z6578,Z2389,Z2389⟩,⟨Z3208,(R Z7346 u108 108),Z3208,Z3208⟩⟩,⟨⟨Z774,Z4564,Z774,Z774⟩,⟨(R u91 Z1586 91),Z5479,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2591 u98 98),Z6790,(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3433,Z7483,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z165,Z3743,(R Z7819 u108 108),Z165⟩,⟨(R u91 Z982 91),Z5033,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1974 37),Z5761,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u120 Z2839 120),Z7084,(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨Z501,Z4052,Z501,Z501⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5178,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2242,Z6210,Z2242,Z2242⟩,⟨Z3073,Z7210,Z3073,Z3073⟩⟩,⟨⟨Z683,Z4364,Z683,Z683⟩,⟨Z1503,Z5373,Z1503,Z1503⟩,⟨Z2430,Z6694,Z2430,Z2430⟩,⟨Z3263,Z7384,Z3263,Z3263⟩⟩,⟨⟨(R u8 Z794 8),Z4632,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨Z1648,Z5536,Z1648,Z1648⟩,⟨Z2647,Z6835,Z2647,Z2647⟩,⟨Z3489,Z7537,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3577,Z7564,(R u65 Z19 65)⟩,⟨(R u65 Z859 65),Z4911,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R Z1786 u33 33),Z5630,(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨Z2687,Z6872,Z2687,Z2687⟩⟩,⟨⟨Z300,Z3792,Z7841,Z300⟩,⟨(R u85 Z1072 85),Z5079,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u121 Z2109 121),Z5805,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2932 121),Z7141,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4148,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1381 91),Z5282,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2335,Z6342,Z2335,Z2335⟩,⟨(R u121 Z3143 121),Z7278,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u70 Z717 70),Z4448,(R u70 Z717 70),(R u70 Z717 70)⟩,⟨Z1532,Z5406,Z1532,Z1532⟩,⟨Z2464,Z6750,Z2464,Z2464⟩,⟨(R u120 Z3299 120),Z7438,(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3620,Z7720,(R u34 (R u1 Z44 1) 34)⟩,⟨Z914,Z4957,Z914,Z914⟩,⟨(R u34 Z1833 34),Z5688,(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z7044,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨Z406,Z3824,Z406,Z406⟩,⟨(R u85 Z1130 85),Z5121,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z2171,Z5962,Z2171,Z2171⟩,⟨(R u57 Z2950 57),Z7165,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z612,Z4224,Z612,Z612⟩,⟨(R u27 Z1398 27),Z5328,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2368,Z6514,Z2368,Z2368⟩,⟨Z3194,Z7303,Z3194,Z3194⟩⟩,⟨⟨Z755,Z4520,Z755,Z755⟩,⟨(R u27 Z1558 27),Z5455,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2541,Z6774,Z2541,Z2541⟩,⟨Z3352,(R Z7471 u108 108),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3666,(R Z7780 u108 108),(R u65 Z118 65)⟩,⟨Z936,Z5012,Z936,Z936⟩,⟨(R u101 Z1899 101),Z5735,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2797,Z7066,Z2797,Z2797⟩⟩,⟨⟨Z485,Z3875,Z485,Z485⟩,⟨(R u24 (R u8 Z1207 8) 24),Z5158,(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨Z2230,Z6114,Z2230,Z2230⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7193,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z665 u69 69),Z4292,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1430 91),Z5356,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2404,Z6598,Z2404,Z2404⟩,⟨Z3219,Z7351,Z3219,Z3219⟩⟩,⟨⟨Z778,Z4584,Z778,Z778⟩,⟨(R u91 Z1596 91),Z5506,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2597,Z6797,Z2597,Z2597⟩,⟨Z3441,Z7487,Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z182,Z3749,(R Z7823 u108 108),Z182⟩,⟨(R u24 Z1002 24),Z5041,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u104 (R u101 Z1988 101) 104),Z5773,(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨Z2850,Z7090,Z2850,Z2850⟩⟩,⟨⟨Z507,Z4072,Z507,Z507⟩,⟨Z1329,Z5190,Z1329,Z1329⟩,⟨Z2249,Z6230,Z2249,Z2249⟩,⟨Z3077,(R Z7241 u108 108),Z3077,Z3077⟩⟩,⟨⟨(R Z695 u6 6),Z4380,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨Z1508,Z5380,Z1508,Z1508⟩,⟨Z2435,Z6706,Z2435,Z2435⟩,⟨Z3268,Z7390,Z3268,Z3268⟩⟩,⟨⟨Z804,Z4652,Z804,Z804⟩,⟨Z1655,Z5553,Z1655,Z1655⟩,⟨Z2655,(R Z6849 u108 108),Z2655,Z2655⟩,⟨Z3508,(R Z7548 u108 108),Z3508,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3591,Z7700,(R u65 Z25 65)⟩,⟨Z883,Z4939,Z883,Z883⟩,⟨Z1811,Z5657,Z1811,Z1811⟩,⟨(R u120 Z2692 120),Z6876,(R u120 Z2692 120),(R u120 Z2692 120)⟩⟩,⟨⟨Z326,Z3799,Z7847,Z326⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5085,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨Z2130,Z5820,Z2130,Z2130⟩,⟨(R u121 Z2938 121),(R Z7153 u108 108),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z578,Z4172,Z578,Z578⟩,⟨(R u91 Z1385 91),Z5296,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2348,Z6368,Z2348,Z2348⟩,⟨Z3155,Z7284,Z3155,Z3155⟩⟩,⟨⟨Z728,Z4468,Z728,Z728⟩,⟨Z1537,Z5415,Z1537,Z1537⟩,⟨Z2471,Z6758,Z2471,Z2471⟩,⟨(R u120 Z3304 120),Z7442,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3637,Z7724,(R u65 Z64 65)⟩,⟨Z922,Z4981,Z922,Z922⟩,⟨(R u104 Z1851 104),Z5696,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2758,Z7049,Z2758,Z2758⟩⟩,⟨⟨(R u65 Z443 65),Z3854,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u70 Z1141 70),Z5131,(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨Z2195,Z5994,Z2195,Z2195⟩,⟨(R u57 Z2955 57),Z7169,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z616 u108 108),Z4244,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u27 Z1402 27),Z5337,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2377 u102 102),Z6524,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3200,Z7309,Z3200,Z3200⟩⟩,⟨⟨Z760,Z4536,Z760,Z760⟩,⟨(R u27 Z1565 27),Z5461,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u34 Z2558 34),Z6778,(R u34 Z2558 34),(R u34 Z2558 34)⟩,⟨Z3395,Z7475,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3716,Z7784,(R u65 Z129 65)⟩,⟨(R u91 Z964 91),Z5020,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 (R u34 Z1911 34) 37),Z5742,(R u37 (R u34 Z1911 34) 37),(R u37 (R u34 Z1911 34) 37)⟩,⟨Z2824,Z7073,Z2824,Z2824⟩⟩,⟨⟨Z491,Z3881,Z491,Z491⟩,⟨(R u24 (R u8 Z1218 8) 24),Z5164,(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨Z2234,Z6150,Z2234,Z2234⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7198,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z670 u69 69),Z4312,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1470,Z5362,Z1470,Z1470⟩,⟨Z2414,(R Z6640 u108 108),Z2414,Z2414⟩,⟨Z3240,Z7367,Z3240,Z3240⟩⟩,⟨⟨Z783,Z4596,Z783,Z783⟩,⟨(R u24 Z1615 24),Z5516,(R u24 Z1615 24),(R u24 Z1615 24)⟩,⟨Z2616,Z6802,Z2616,Z2616⟩,⟨Z3447,Z7517,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3754,(R Z7827 u108 108),(R Z190 u72 72)⟩,⟨Z1018,Z5064,Z1018,Z1018⟩,⟨(R u101 Z1998 101),Z5780,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u120 (R u104 Z2888 104) 120),Z7094,(R u120 (R u104 Z2888 104) 120),(R u120 (R u104 Z2888 104) 120)⟩⟩,⟨⟨Z511,Z4088,Z511,Z511⟩,⟨Z1354,Z5199,Z1354,Z1354⟩,⟨(R u37 Z2291 37),Z6282,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R Z3102 u108 108),Z7246,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z701,Z4396,Z701,Z701⟩,⟨Z1512,Z5384,Z1512,Z1512⟩,⟨Z2441,Z6733,Z2441,Z2441⟩,⟨Z3276,Z7396,Z3276,Z3276⟩⟩,⟨⟨Z810,Z4672,Z810,Z810⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5560,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2662,Z6853,Z2662,Z2662⟩,⟨Z3546,Z7552,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3599,(R Z7712 u108 108),(R u65 Z32 65)⟩,⟨Z898,Z4943,Z898,Z898⟩,⟨Z1818,Z5674,Z1818,Z1818⟩,⟨(R u37 Z2703 37),Z6880,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R (R Z349 u69 69) u72 72),Z3814,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨Z1095,Z5099,Z1095,Z1095⟩,⟨Z2150,Z5841,Z2150,Z2150⟩,⟨(R u121 Z2942 121),(R Z7157 u108 108),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z587,Z4192,Z587,Z587⟩,⟨(R u91 Z1390 91),Z5317,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2353,Z6388,Z2353,Z2353⟩,⟨Z3174,Z7290,Z3174,Z3174⟩⟩,⟨⟨Z742,Z4484,Z742,Z742⟩,⟨Z1542,Z5432,Z1542,Z1542⟩,⟨(R u104 Z2481 104),Z6762,(R u104 Z2481 104),(R u104 Z2481 104)⟩,⟨(R u120 Z3310 120),Z7456,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨Z88,Z3644,Z7729,Z88⟩,⟨Z928,Z4988,Z928,Z928⟩,⟨(R u37 Z1875 37),Z5714,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R Z2777 u56 56),Z7053,(R Z2777 u56 56),(R Z2777 u56 56)⟩⟩,⟨⟨Z472,Z3861,Z472,Z472⟩,⟨(R u85 Z1186 85),Z5137,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R Z2220 u108 108),Z6014,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2975 121),Z7173,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z640,Z4260,Z640,Z640⟩,⟨(R u91 Z1422 91),Z5344,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2382,Z6531,Z2382,Z2382⟩,⟨Z3204,Z7316,Z3204,Z3204⟩⟩,⟨⟨Z770,Z4552,Z770,Z770⟩,⟨(R u27 Z1572 27),Z5472,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2585,(R Z6786 u108 108),Z2585,Z2585⟩,⟨Z3417,Z7479,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3724,Z7790,(R u8 Z158 8)⟩,⟨(R u91 Z973 91),Z5026,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1970 37),Z5754,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2832,Z7078,Z2832,Z2832⟩⟩,⟨⟨Z497,Z3888,Z497,Z497⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5173,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2238,Z6166,Z2238,Z2238⟩,⟨Z3052,Z7204,Z3052,Z3052⟩⟩,⟨⟨Z675,Z4344,Z675,Z675⟩,⟨Z1496,Z5367,Z1496,Z1496⟩,⟨Z2424,Z6670,Z2424,Z2424⟩,⟨Z3258,(R Z7379 u108 108),Z3258,Z3258⟩⟩,⟨⟨Z787,Z4616,Z787,Z787⟩,⟨Z1622,Z5525,Z1622,Z1622⟩,⟨Z2642,Z6830,Z2642,Z2642⟩,⟨Z3460,(R Z7532 u108 108),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3758,(R Z7831 u108 108),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1035,Z5071,Z1035,Z1035⟩,⟨(R u120 (R u104 Z2045 104) 120),Z5788,(R u120 (R u104 Z2045 104) 120),(R u120 (R u104 Z2045 104) 120)⟩,⟨(R u120 (R u104 Z2897 104) 120),Z7123,(R u120 (R u104 Z2897 104) 120),(R u120 (R u104 Z2897 104) 120)⟩⟩,⟨⟨(R u27 Z531 27),Z4112,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1358,Z5249,Z1358,Z1358⟩,⟨(R u101 Z2311 101),Z6308,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z3110 57),Z7262,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u70 Z708 70),Z4416,(R u70 Z708 70),(R u70 Z708 70)⟩,⟨Z1519,Z5391,Z1519,Z1519⟩,⟨Z2448,Z6742,Z2448,Z2448⟩,⟨(R Z3288 u56 56),Z7405,(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨Z819,Z4692,Z819,Z819⟩,⟨(R u34 Z1729 34),Z5578,(R u34 Z1729 34),(R u34 Z1729 34)⟩,⟨(R Z2673 u56 56),(R Z6864 u108 108),(R Z2673 u56 56),(R Z2673 u56 56)⟩,⟨Z3564,Z7556,Z3564,Z3564⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31353 ok31353)
