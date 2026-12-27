import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s36724 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304359002353) (lf 6493947549655459119124) (lf 57349)) (node (lf 125906229436549) (lf 1135002772938129454) (lf 125906229436549) (lf 125906229436549)) (node (lf 106115557171377) (lf 8855337967672552390696) (lf 106115557171377) (lf 106115557171377)) (node (lf 135255904018598) (lf 1062963869255565392) (lf 135255904018598) (lf 135255904018598))) (node (node (lf 9887652997285959254020) (lf 3195173) (lf 103364428267546) (lf 9887652997285959254020)) (node (lf 1062946280693858444) (lf 1144052853146370172) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1513262256791076936) (lf 9298167925027583557696) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 61030076833839) (lf 936833390257324040) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 14429708439) (lf 3293533) (lf 8781587017975575740452) (lf 14429708439)) (node (lf 93091568025196665124454420) (lf 138550008840236) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 16711950549) (lf 806229005090111500) (lf 16711950549) (lf 16711950549)) (node (lf 2007219) (lf 5682263784414951669772) (lf 2007219) (lf 2007219))) (node (node (lf 8117414155484147122316) (lf 17046790270) (lf 990895278289109052) (lf 8117414155484147122316)) (node (lf 68723570860061) (lf 6641584557038233780252) (lf 68723570860061) (lf 68723570860061)) (node (lf 105785658228184424664121374) (lf 98416626024474) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 68727329366077) (lf 8781713105571002810380) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 1138823) (lf 9482770506747171700960) (lf 8707601874500905631764) (lf 1138823)) (node (lf 11745419427) (lf 1080966174479351866) (lf 11745419427) (lf 11745419427)) (node (lf 15302459524) (lf 6862999537914772619308) (lf 15302459524) (lf 15302459524)) (node (lf 6778593321) (lf 1071986461069115443) (lf 6778593321) (lf 6778593321))) (node (node (lf 927837190347636870) (lf 3522869) (lf 936833390257684506) (lf 927837190347636870)) (node (lf 131403519221903) (lf 92369446043676) (lf 131403519221903) (lf 131403519221903)) (node (lf 14698586323) (lf 9150666047623862812768) (lf 14698586323) (lf 14698586323)) (node (lf 8855513644349823500462) (lf 12616957960) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 85232590957989897477251082) (lf 3309933) (lf 122057602613296) (lf 85232590957989897477251082)) (node (lf 1515671) (lf 138550948364346) (lf 1515671) (lf 1515671)) (node (lf 6241869907) (lf 1112511163147206668) (lf 6241869907) (lf 6241869907)) (node (lf 7852433461) (lf 7674539165976971395084) (lf 7852433461) (lf 7852433461))) (node (node (lf 122608365592731) (lf 837755301926486044) (lf 1071986461069115462) (lf 122608365592731)) (node (lf 139100906021037) (lf 8855301932278463594524) (lf 139100906021037) (lf 139100906021037)) (node (lf 53332690051153) (lf 990890335318802468) (lf 53332690051153) (lf 53332690051153)) (node (lf 139104664527037) (lf 7674539167076483022862) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1155205) (lf 3260681) (lf 8781442893991406600212) (lf 1155205)) (node (lf 3825541129) (lf 1080973871060746312) (lf 3825541129) (lf 3825541129)) (node (lf 876623) (lf 9150620983040286703660) (lf 876623) (lf 876623)) (node (lf 15906726115) (lf 1062926485121237000) (lf 15906726115) (lf 15906726115))) (node (node (lf 15944596496403) (lf 3547567) (lf 8781650062872800903194) (lf 15944596496403)) (node (lf 11216124835161333678124) (lf 94568603549726) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14832804051) (lf 98415820259336) (lf 14832804051) (lf 14832804051)) (node (lf 7584194641) (lf 1071960072789655560) (lf 7584194641) (lf 7584194641))) (node (node (lf 4093878299) (lf 3473785) (lf 17180917830) (lf 4093878299)) (node (lf 3825541145) (lf 131955623329876) (lf 3825541145) (lf 3825541145)) (node (lf 9224371956933029675162) (lf 999897533097164814) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2040055) (lf 114358605185036) (lf 2040055) (lf 2040055))) (node (node (lf 6509797401) (lf 900806796221415454) (lf 8781713149551467921500) (lf 6509797401)) (node (lf 9298010295745849426076) (lf 8855473070163815612446) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 141302345490641) (lf 14899634270) (lf 141302345490641) (lf 141302345490641)) (node (lf 140204578824415) (lf 114358739402766) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 9740061028098481635332) (lf 3195157) (lf 8781641052375011262484) (lf 9740061028098481635332)) (node (lf 33538124849165) (lf 1080987065200279648) (lf 33538124849165) (lf 33538124849165)) (node (lf 5436465167) (lf 9298023803242437673012) (lf 5436465167) (lf 5436465167)) (node (lf 139104396091627) (lf 738671705165299720) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 7822122132367603810436) (lf 3342673) (lf 8117360116132747804708) (lf 7822122132367603810436)) (node (lf 1466419) (lf 116559507521576) (lf 1466419) (lf 1466419)) (node (lf 12618104419007622332438) (lf 12013060104) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 141303419347121) (lf 1062971565098647560) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 51131384569877) (lf 10604339230) (lf 8707709976285125509168) (lf 51131384569877)) (node (lf 94905178124558541550665754) (lf 138555109113976) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103322218709) (lf 98416223371284) (lf 139103322218709) (lf 139103322218709)) (node (lf 17114833147) (lf 999876089399001100) (lf 17114833147) (lf 17114833147))) (node (node (lf 55528894308389) (lf 963862688562855976) (lf 55528894308389) (lf 55528894308389)) (node (lf 12819325087) (lf 8412499016312405999656) (lf 12819325087) (lf 12819325087)) (node (lf 130307497681061) (lf 120958292295750) (lf 130307497681061) (lf 130307497681061)) (node (lf 70927023743041) (lf 1152999578522927118) (lf 70927023743041) (lf 70927023743041))))) (node (node (node (node (lf 90119) (lf 141304358904001) (lf 8117261028144852451348) (lf 90119)) (node (lf 8412526037914533249156) (lf 963869285632622644) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 869299194305118384) (lf 8486529186987256873000) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 6913040425) (lf 1153035865829670992) (lf 6913040425) (lf 6913040425))) (node (node (lf 94567463469188) (lf 3440943) (lf 122056126218266) (lf 94567463469188)) (node (lf 1433647) (lf 94568200896536) (lf 1433647) (lf 1433647)) (node (lf 132506252353743) (lf 9298239982621621616704) (lf 132506252353743) (lf 132506252353743)) (node (lf 110620845065368920025317422) (lf 1071941381091704840) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1677910037) (lf 3277151) (lf 8781641061171104284708) (lf 1677910037)) (node (lf 134702591025301) (lf 125356003328046) (lf 134702591025301) (lf 134702591025301)) (node (lf 16711852185) (lf 1112485874379390988) (lf 16711852185) (lf 16711852185)) (node (lf 2056419) (lf 6936642381429482881036) (lf 2056419) (lf 2056419))) (node (node (lf 6375596059) (lf 963853892469833752) (lf 990906273405468742) (lf 6375596059)) (node (lf 68723839311901) (lf 8486258964412544385052) (lf 68723839311901) (lf 68723839311901)) (node (lf 140202833862871) (lf 999897533902471194) (lf 140202833862871) (lf 140202833862871)) (node (lf 141304224768237) (lf 6051198666989325418510) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 1335435) (lf 9482770504547611443392) (lf 9932685332) (lf 1335435)) (node (lf 15503515783) (lf 954868683447631936) (lf 15503515783) (lf 15503515783)) (node (lf 56630687948871) (lf 9297996777246626889772) (lf 56630687948871) (lf 56630687948871)) (node (lf 8120770601) (lf 1153051258992459884) (lf 8120770601) (lf 8120770601))) (node (node (lf 1812111379) (lf 3473719) (lf 1071941381092065306) (lf 1812111379)) (node (lf 1071961176731410598) (lf 102265050841116) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 981902380739747986) (lf 9372063005305799114848) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 1974385) (lf 14898937864) (lf 1974385) (lf 1974385))) (node (node (lf 120407194837147) (lf 3309935) (lf 12617039932) (lf 120407194837147)) (node (lf 1466519) (lf 123158187999296) (lf 1466519) (lf 1466519)) (node (lf 8255168603) (lf 1071933685114978316) (lf 8255168603) (lf 8255168603)) (node (lf 16712114357) (lf 8781343810401557757964) (lf 16712114357) (lf 16712114357))) (node (node (lf 999886538786652302) (lf 1008892087766876188) (lf 8707854109065387671632) (lf 999886538786652302)) (node (lf 139101174472885) (lf 9150485866255372320796) (lf 139101174472885) (lf 139101174472885)) (node (lf 6510338129) (lf 1112519960850972708) (lf 6510338129) (lf 6510338129)) (node (lf 9445872513900345131196) (lf 9445426598155821203470) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1105927) (lf 3195149) (lf 990873288056553492) (lf 1105927)) (node (lf 828759099802173604) (lf 1008922874092453972) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 12175328519692063621130) (lf 8486403089496225153070) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 1126030764565946594) (lf 738668406630367240) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 46732801187861) (lf 3293511) (lf 9445804907121590779930) (lf 46732801187861)) (node (lf 106114751783081) (lf 105563719991326) (lf 106114751783081) (lf 106114751783081)) (node (lf 16443482325) (lf 135800021008392) (lf 16443482325) (lf 16443482325)) (node (lf 62129722499121) (lf 129749620408328) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 51129237069845) (lf 3416479) (lf 130855843250256) (lf 51129237069845)) (node (lf 12416622761) (lf 125359358771296) (lf 12416622761) (lf 12416622761)) (node (lf 68725718605909) (lf 1153019920428040206) (lf 68725718605909) (lf 68725718605909)) (node (lf 2039929) (lf 130851279847436) (lf 2039929) (lf 2039929))) (node (node (lf 1297089471254331416) (lf 1035914785042776094) (lf 9445795937305731367006) (lf 1297089471254331416)) (node (lf 4362592287) (lf 6862963506918730334248) (lf 4362592287) (lf 4362592287)) (node (lf 17248821457) (lf 15973376110) (lf 17248821457) (lf 17248821457)) (node (lf 9445881521099734106302) (lf 130851414065166) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 9740205152083657170950) (lf 3408153) (lf 9445732846229017837588) (lf 9740205152083657170950)) (node (lf 103915728511141) (lf 1035953267949748324) (lf 103915728511141) (lf 103915728511141)) (node (lf 7449862223) (lf 8855473082258443518004) (lf 7449862223) (lf 7449862223)) (node (lf 139104127639725) (lf 81368558239752) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 7822230220957885309060) (lf 3490133) (lf 846766894597242916) (lf 7822230220957885309060)) (node (lf 417811) (lf 131952670539816) (lf 417811) (lf 417811)) (node (lf 122609976631447) (lf 120958292295688) (lf 122609976631447) (lf 122609976631447)) (node (lf 1085498367919390896) (lf 1153051255569743880) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 121506572230805) (lf 12080734260) (lf 1062946276331012144) (lf 121506572230805)) (node (lf 1126004373065261234) (lf 7084252369413516525592) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1135030266232520916) (lf 936830094340128788) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 17114816747) (lf 8117504218126684389388) (lf 17114816747) (lf 17114816747))) (node (node (lf 88255274378863047984037892) (lf 1080956278874701864) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17114325151) (lf 7084360464600666636328) (lf 17114325151) (lf 17114325151)) (node (lf 15906676901) (lf 129754385449030) (lf 15906676901) (lf 15906676901)) (node (lf 70926889590849) (lf 8781587005880947834894) (lf 70926889590849) (lf 70926889590849))))) (node (node (node (node (lf 155659) (lf 141304224751809) (lf 9445426601454356086804) (lf 155659)) (node (lf 3154452519) (lf 1035926879670681652) (lf 3154452519) (lf 3154452519)) (node (lf 1153027620231119024) (lf 8855473075661373751336) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 8121016393) (lf 1062970470351863900) (lf 8121016393) (lf 8121016393))) (node (node (lf 9961448981879698046982) (lf 3244337) (lf 792718201510559770) (lf 9961448981879698046982)) (node (lf 61026049777679) (lf 105563317338136) (lf 61026049777679) (lf 61026049777679)) (node (lf 131955422773448) (lf 8486529204579442917448) (lf 131955422773448) (lf 131955422773448)) (node (lf 132507192090799) (lf 90164651393032) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 3825410057) (lf 3514795) (lf 9445732855025110859812) (lf 3825410057)) (node (lf 9002857885867424759972) (lf 139649654702126) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1117015867253227720) (lf 76973800472588) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 1728691) (lf 8191020978444014092300) (lf 1728691) (lf 1728691))) (node (node (lf 6375596047) (lf 1116976279800709144) (lf 1153035862406725702) (lf 6375596047)) (node (lf 95509714830349899516968988) (lf 8264916049926136627228) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 140202699579551) (lf 806241101328810020) (lf 140202699579551) (lf 140202699579551)) (node (lf 139105067049149) (lf 7674512145478718750734) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 872488965) (lf 3318163) (lf 129752305074196) (lf 872488965)) (node (lf 2751782921) (lf 1035933476740448320) (lf 2751782921) (lf 2751782921)) (node (lf 98531217821735768159698950) (lf 9150449846254446313516) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1925227) (lf 738667307118723080) (lf 1925227) (lf 1925227))) (node (node (lf 10134659219) (lf 3391803) (lf 8707800036183045177370) (lf 10134659219)) (node (lf 1071961176664227982) (lf 123155772080156) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1531287651155091538) (lf 9150666049822886068324) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 62129856946225) (lf 96761721257992) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 6862900449933387776138) (lf 3424627) (lf 129754989428796) (lf 6862900449933387776138)) (node (lf 1368215) (lf 138551351017536) (lf 1368215) (lf 1368215)) (node (lf 14832853203) (lf 806229005224329230) (lf 14832853203) (lf 14832853203)) (node (lf 16443547861) (lf 6936714439023520940044) (lf 16443547861) (lf 16443547861))) (node (node (lf 8191210140077751713934) (lf 1116978478823964700) (lf 8781650092559614853200) (lf 8191210140077751713934)) (node (lf 103915996946589) (lf 9298167905236374257692) (lf 103915996946589) (lf 103915996946589)) (node (lf 8657838173) (lf 12617932860) (lf 8657838173) (lf 8657838173)) (node (lf 9445872510601273245884) (lf 738668408912248846) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 4764803079) (lf 3326221) (lf 1153002877057810452) (lf 4764803079)) (node (lf 101166882300068) (lf 1008923973604081750) (lf 101166882300068) (lf 101166882300068)) (node (lf 1925339) (lf 9150611976940543574062) (lf 1925339) (lf 1925339)) (node (lf 68726792478765) (lf 78070023307272) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 83418980840614172431630340) (lf 3244363) (lf 114360215797796) (lf 83418980840614172431630340)) (node (lf 132504104607917) (lf 138549069316126) (lf 132504104607917) (lf 132504104607917)) (node (lf 16443482325) (lf 974856) (lf 16443482325) (lf 16443482325)) (node (lf 70926083956785) (lf 999913472794427400) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 1946329101) (lf 3408255) (lf 130856648556636) (lf 1946329101)) (node (lf 12953526425) (lf 139653010145376) (lf 12953526425) (lf 12953526425)) (node (lf 12839366271999406669852) (lf 806234503185203220) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 17249018041) (lf 8117360102938608271372) (lf 17249018041) (lf 17249018041))) (node (node (lf 1335331) (lf 1144001176099864606) (lf 1335331) (lf 1335331)) (node (lf 4228243487) (lf 8264916056523206393896) (lf 4228243487) (lf 4228243487)) (node (lf 15772475619) (lf 1112503468981616688) (lf 15772475619) (lf 15772475619)) (node (lf 2105473) (lf 8191147080333092323342) (lf 2105473) (lf 2105473)))) (node (node (node (lf 221195) (lf 3293467) (lf 90170288537626) (lf 221195)) (node (lf 130304812916909) (lf 1080990363735162982) (lf 130304812916909) (lf 130304812916909)) (node (lf 16040730831) (lf 9298023806540972556346) (lf 16040730831) (lf 16040730831)) (node (lf 139104127590573) (lf 1062930883167813640) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5838725143) (lf 3424599) (lf 990882084149575716) (lf 5838725143)) (node (lf 1466515) (lf 95669054717996) (lf 1466515) (lf 1466515)) (node (lf 16711868629) (lf 129754385448968) (lf 16711868629) (lf 16711868629)) (node (lf 974965) (lf 6493893502061884063756) (lf 974965) (lf 974965))) (node (node (lf 103914386137229) (lf 14228217940) (lf 8707800048277673082928) (lf 103914386137229)) (node (lf 35738222026805) (lf 8265006119719660945432) (lf 35738222026805) (lf 35738222026805)) (node (lf 1135030266232471708) (lf 1062947928283119636) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 16846119099) (lf 9445669791436188024844) (lf 16846119099) (lf 16846119099))) (node (node (lf 99517413499043) (lf 837764098019508268) (lf 99517413499043) (lf 99517413499043)) (node (lf 4362575921) (lf 9297996775047603634216) (lf 4362575921) (lf 4362575921)) (node (lf 6913024071) (lf 140749501890630) (lf 6913024071) (lf 6913024071)) (node (lf 70926621089889) (lf 9445723835731228196878) (lf 70926621089889) (lf 70926621089889))))) (node (node (node (node (lf 1106053) (lf 141303956250849) (lf 738671707447132180) (lf 1106053)) (node (lf 11342766243) (lf 1144013270727770164) (lf 11342766243) (lf 11342766243)) (node (lf 15369674953) (lf 9150666016837537234984) (lf 15369674953) (lf 15369674953)) (node (lf 7584129097) (lf 1062971569863491678) (lf 7584129097) (lf 7584129097))) (node (node (lf 96217938911367) (lf 3391797) (lf 8707655920994969059354) (lf 96217938911367)) (node (lf 97318524477583) (lf 136349643374616) (lf 97318524477583) (lf 97318524477583)) (node (lf 5704933395) (lf 9298194951023394340936) (lf 5704933395) (lf 5704933395)) (node (lf 140203907735727) (lf 1062939679260966920) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 101165338640532) (lf 3178861) (lf 103365904662576) (lf 101165338640532)) (node (lf 93696104730989123072213014) (lf 136351522422836) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1117015867253129368) (lf 936825696293617676) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 8121131093) (lf 84671790792716) (lf 8121131093) (lf 8121131093))) (node (node (lf 87421577519247) (lf 756690508633669660) (lf 1153042459476590662) (lf 87421577519247)) (node (lf 139101174472891) (lf 8855247889082935050268) (lf 139101174472891) (lf 139101174472891)) (node (lf 9371954918371161129118) (lf 135800692457508) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 141304224653533) (lf 8781316789903305113614) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 2483134469) (lf 3383707) (lf 7674638249566820237332) (lf 2483134469)) (node (lf 3825541157) (lf 1144019867797536832) (lf 3825541157) (lf 3825541157)) (node (lf 4899528713) (lf 9150593961442522431532) (lf 4899528713) (lf 4899528713)) (node (lf 7449960547) (lf 76970511663112) (lf 7449960547) (lf 7449960547))) (node (node (lf 14161207443) (lf 3309885) (lf 8707854079378573721626) (lf 14161207443)) (node (lf 35737416622121) (lf 136349911810076) (lf 35737416622121) (lf 35737416622121)) (node (lf 1531287651155091476) (lf 76969236594696) (lf 1531287651155091476) (lf 1531287651155091476)) (node (lf 70926084202577) (lf 1062946276330831880) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 8043618172539877081226) (lf 3375481) (lf 14764703814) (lf 8043618172539877081226)) (node (lf 4362543157) (lf 126457259802696) (lf 4362543157) (lf 4362543157)) (node (lf 16846151899) (lf 135799216062478) (lf 16846151899) (lf 16846151899)) (node (lf 991351) (lf 8707601870102859120652) (lf 991351) (lf 991351))) (node (node (lf 4362330137) (lf 774706006654812190) (lf 9445804936808404729936) (lf 4362330137)) (node (lf 7084401006900703232156) (lf 9372026939125384740892) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 123710025212113) (lf 13960110160) (lf 123710025212113) (lf 123710025212113)) (node (lf 115457138711704186634616894) (lf 9445471634152094990350) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 10134610055) (lf 3260687) (lf 8781587009179482718228) (lf 10134610055)) (node (lf 59926672416805) (lf 1135024763170685014) (lf 59926672416805) (lf 59926672416805)) (node (lf 1695823) (lf 9297996781644673400884) (lf 1695823) (lf 1695823)) (node (lf 13429788193594314407980) (lf 1062927584632881160) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 99516339658901) (lf 3211601) (lf 130852890460196) (lf 99516339658901)) (node (lf 1080961229026328744) (lf 98967321215016) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1761367) (lf 103358119960584) (lf 1761367) (lf 1761367)) (node (lf 141303419363537) (lf 999920069864292360) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 6241361933) (lf 10201686040) (lf 140752387571806) (lf 6241361933)) (node (lf 16711622809) (lf 131956831289446) (lf 16711622809) (lf 16711622809)) (node (lf 123709890978005) (lf 16577101844) (lf 123709890978005) (lf 123709890978005)) (node (lf 8389615723) (lf 846753700457709580) (lf 8389615723) (lf 8389615723))) (node (node (lf 1017911383462019235) (lf 837761898996252712) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 12953575599) (lf 9150359772062875484200) (lf 12953575599) (lf 12953575599)) (node (lf 7315693667) (lf 1062952878165819452) (lf 7315693667) (lf 7315693667)) (node (lf 70927023841345) (lf 990869989521670158) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 1155085) (lf 3211553) (lf 7674584209669826576410) (lf 1155085)) (node (lf 130303739076749) (lf 1117024658312331376) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040714383) (lf 8412724209487914467392) (lf 16040714383) (lf 16040714383)) (node (lf 1135037413930598572) (lf 10334978056) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 14429659287) (lf 3178845) (lf 1153011673150832676) (lf 14429659287)) (node (lf 33538661720085) (lf 123156845821996) (lf 33538661720085) (lf 33538661720085)) (node (lf 16711868617) (lf 806222408020246540) (lf 16711868617) (lf 16711868617)) (node (lf 2023669) (lf 8190993956846249820172) (lf 2023669) (lf 2023669))) (node (node (lf 846763051944411276) (lf 16107266160) (lf 8781641067768174051376) (lf 846763051944411276)) (node (lf 33539064504349) (lf 9372026936926361485336) (lf 33539064504349) (lf 33539064504349)) (node (lf 69825498701855) (lf 1153057304226037780) (lf 69825498701855) (lf 69825498701855)) (node (lf 70926889492573) (lf 9445723834631716569100) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 125905692598437) (lf 1035922481624170540) (lf 125905692598437) (lf 125905692598437)) (node (lf 8657575985) (lf 9298023796645367906344) (lf 8657575985) (lf 8657575985)) (node (lf 131407143526567) (lf 990906275217506384) (lf 131407143526567) (lf 131407143526567)) (node (lf 116061638510497148659695712) (lf 8781713106670514438158) (lf 116061638510497148659695712) (lf 116061638510497148659695712)))))) (node (node (node (node (node (lf 155653) (lf 141304359002337) (lf 6936669407425293664276) (lf 155653)) (node (lf 6641602578041397330052) (lf 864790093830291508) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 141300197728441) (lf 9150485872852442087464) (lf 141300197728441) (lf 141300197728441)) (node (lf 7584145509) (lf 1112518864292118608) (lf 7584145509) (lf 7584145509))) (node (node (lf 95118293049477) (lf 3227941) (lf 10335338522) (lf 95118293049477)) (node (lf 1062952877965025420) (lf 1144052852273938499) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1513271052884099144) (lf 9371954901322555981888) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 69826438324271) (lf 990876586591076360) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 14429642887) (lf 3342685) (lf 9445669804630327558180) (lf 14429642887)) (node (lf 103916265447589) (lf 102266258800686) (lf 103916265447589) (lf 103916265447589)) (node (lf 15101239449) (lf 1112473779751305228) (lf 15101239449) (lf 15101239449)) (node (lf 2056439) (lf 6051198665889813790732) (lf 2056439) (lf 2056439))) (node (node (lf 990895282651824268) (lf 756688309610414104) (lf 1071960072789737532) (lf 990895282651824268)) (node (lf 35738221977645) (lf 7379454319987958022172) (lf 35738221977645) (lf 35738221977645)) (node (lf 123710025195735) (lf 135800021368858) (lf 123710025195735) (lf 123710025195735)) (node (lf 68726792364093) (lf 9445795892225754628108) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1204359) (lf 9482770506747171700928) (lf 8781388850795878055956) (lf 1204359)) (node (lf 15503515811) (lf 1135009370007896122) (lf 15503515811) (lf 15503515811)) (node (lf 125358554284164) (lf 7084360466799689891884) (lf 125358554284164) (lf 125358554284164)) (node (lf 8121098313) (lf 1071986465699643500) (lf 8121098313) (lf 8121098313))) (node (node (lf 927837191354310794) (lf 3359031) (lf 990876586591436826) (lf 927837191354310794)) (node (lf 131403384938639) (lf 94568469331996) (lf 131403384938639) (lf 131403384938639)) (node (lf 14295916691) (lf 9298240000213807661152) (lf 14295916691) (lf 14295916691)) (node (lf 9372026984762365821102) (lf 573448) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 85232590957988797898440714) (lf 3342701) (lf 129754184122416) (lf 85232590957988797898440714)) (node (lf 2023609) (lf 109964048269376) (lf 2023609) (lf 2023609)) (node (lf 8255152219) (lf 1062947927746248716) (lf 8255152219) (lf 8255152219)) (node (lf 16980582645) (lf 8117261023746805940236) (lf 16980582645) (lf 16980582645))) (node (node (lf 122606218043535) (lf 864776899690758172) (lf 1153051255569743942) (lf 122606218043535)) (node (lf 139100906021021) (lf 9298023790048298139676) (lf 139100906021021) (lf 139100906021021)) (node (lf 70925010329693) (lf 999897534573559844) (lf 70925010329693) (lf 70925010329693)) (node (lf 139104664395965) (lf 8191048001141289992206) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 11074183301) (lf 3293449) (lf 8117414150532183326740) (lf 11074183301)) (node (lf 97318121824421) (lf 1117002668079775816) (lf 97318121824421) (lf 97318121824421)) (node (lf 647179) (lf 9371981911925203976236) (lf 647179) (lf 647179)) (node (lf 16846266603) (lf 1071933684510195720) (lf 16846266603) (lf 16846266603))) (node (node (lf 29139004497941) (lf 3162439) (lf 9445732849527552720922) (lf 29139004497941)) (node (lf 11216124835161333678120) (lf 95668115193886) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 121510330785941) (lf 135799215603720) (lf 121510330785941) (lf 121510330785941)) (node (lf 7584194609) (lf 114354578571272) (lf 7584194609) (lf 7584194609))) (node (node (lf 6241361947) (lf 3187075) (lf 120960238452816) (lf 6241361947)) (node (lf 8120639529) (lf 123159664394326) (lf 8120639529) (lf 8120639529)) (node (lf 1810525) (lf 1062947927880466446) (lf 1810525) (lf 1810525)) (node (lf 2089207) (lf 120955675049996) (lf 2089207) (lf 2089207))) (node (node (lf 6510092317) (lf 954849991749959710) (lf 9445795936206219739228) (lf 6510092317)) (node (lf 9298023808193998979228) (lf 9372026940224896368670) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15101305041) (lf 15838576691) (lf 15101305041) (lf 15101305041)) (node (lf 140204578824383) (lf 120955809267726) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 9740205143286557491204) (lf 3227925) (lf 9445723839029763080212) (lf 9740205143286557491204)) (node (lf 59927477723173) (lf 1117015862219309152) (lf 59927477723173) (lf 59927477723173)) (node (lf 6375989319) (lf 8486403092794760036404) (lf 6375989319) (lf 6375989319)) (node (lf 132507057873069) (lf 9932275720) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 7822230220957885309074) (lf 3342675) (lf 8191147092427720228900) (lf 7822230220957885309074)) (node (lf 434227) (lf 123156577386536) (lf 434227) (lf 434227)) (node (lf 14967038163) (lf 16576462856) (lf 14967038163) (lf 14967038163)) (node (lf 132507057660081) (lf 1071978764487606280) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 51131384569869) (lf 11275427880) (lf 936845484885590064) (lf 51131384569869)) (node (lf 105016045559963) (lf 139654620758136) (lf 105016045559963) (lf 105016045559963)) (node (lf 123709890928797) (lf 135799618715668) (lf 123709890928797) (lf 123709890928797)) (node (lf 16980599019) (lf 1062926485121712140) (lf 16980599019) (lf 16980599019))) (node (node (lf 55528894341157) (lf 1008898684836642856) (lf 55528894341157) (lf 55528894341157)) (node (lf 17114325179) (lf 9150368779262130241576) (lf 17114325179) (lf 17114325179)) (node (lf 15369789605) (lf 135804450734150) (lf 15369789605) (lf 15369789605)) (node (lf 70927023611969) (lf 8117504219226196017166) (lf 70927023611969) (lf 70927023611969))))) (node (node (node (node (lf 155655) (lf 141304358772929) (lf 8191048004439824875540) (lf 155655)) (node (lf 8412526040113556504708) (lf 1008905281906409524) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 9445602264933595545776) (lf 8855464068462118993960) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 8121098343) (lf 1153035862407045200) (lf 8121098343) (lf 8121098343))) (node (node (lf 94568470126730) (lf 3457327) (lf 129752707727386) (lf 94568470126730)) (node (lf 26941189316623) (lf 95667712540696) (lf 26941189316623) (lf 26941189316623)) (node (lf 132506252353737) (lf 9372026958916594040896) (lf 132506252353737) (lf 132506252353737)) (node (lf 110621361578709332567638062) (lf 11006148616) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1677910025) (lf 3318163) (lf 9445723847825856102436) (lf 1677910025)) (node (lf 103915996881045) (lf 126455514972206) (lf 103915996881045) (lf 103915996881045)) (node (lf 16711950537) (lf 846775145632071692) (lf 16711950537) (lf 16711950537)) (node (lf 2056371) (lf 666609715362562060) (lf 2056371) (lf 2056371))) (node (node (lf 2080563215) (lf 1008889888743620632) (lf 999913472794427462) (lf 2080563215)) (node (lf 33538661785629) (lf 8855193845887406506012) (lf 33538661785629) (lf 33538661785629)) (node (lf 140202833862863) (lf 1112518860668239898) (lf 140202833862863) (lf 140202833862863)) (node (lf 141304224768221) (lf 81373390077966) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 1335443) (lf 9482761497348356702400) (lf 114359142055956) (lf 1335443)) (node (lf 8486285992611741450374) (lf 963875882702389312) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 98531217821735768226848834) (lf 8412580083304722071596) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 13282196226605658701896) (lf 639588113840177160) (lf 13282196226605658701896) (lf 13282196226605658701896))) (node (node (lf 5570207763) (lf 3506487) (lf 1153006175592693786) (lf 5570207763)) (node (lf 1071953480082833550) (lf 105563585773596) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1744981) (lf 9372081019704308629600) (lf 1744981) (lf 1744981)) (node (lf 7584211053) (lf 15838576648) (lf 7584211053) (lf 7584211053))) (node (node (lf 102814874558611) (lf 3482023) (lf 114361826410556) (lf 102814874558611)) (node (lf 1564839) (lf 126456722931776) (lf 1564839) (lf 1564839)) (node (lf 6376087579) (lf 1112519959240359948) (lf 6376087579) (lf 6376087579)) (node (lf 16980549861) (lf 9445426597056309575692) (lf 16980549861) (lf 16980549861))) (node (node (lf 999903581552459926) (lf 1008892084880957468) (lf 8781641085360360095824) (lf 999903581552459926)) (node (lf 106115557073053) (lf 8412724189696705167388) (lf 106115557073053) (lf 106115557073053)) (node (lf 8657838175) (lf 1153019921904435236) (lf 8657838175) (lf 8657838175)) (node (lf 9445872513900345000124) (lf 90169483231246) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1006706695) (lf 3244301) (lf 999880487445512212) (lf 1006706695)) (node (lf 96768366002340) (lf 1035944471856726100) (lf 96768366002340) (lf 96768366002340)) (node (lf 1794255) (lf 9150485876150976970798) (lf 1794255) (lf 1794255)) (node (lf 1941613) (lf 9529573384) (lf 1941613) (lf 1941613))) (node (node (lf 83417800140907063963435012) (lf 3342663) (lf 96768029491236) (lf 83417800140907063963435012)) (node (lf 132503030849705) (lf 116558836432926) (lf 132503030849705) (lf 132503030849705)) (node (lf 14832803989) (lf 98417296834568) (lf 14832803989) (lf 14832803989)) (node (lf 8657969233) (lf 130849266253832) (lf 8657969233) (lf 8657969233))) (node (node (lf 33537051025421) (lf 3441021) (lf 140751448047696) (lf 33537051025421)) (node (lf 12416622745) (lf 131956428636256) (lf 12416622745) (lf 12416622745)) (node (lf 68725987057749) (lf 1152999578523328526) (lf 68725987057749) (lf 68725987057749)) (node (lf 8658034805) (lf 140746884644876) (lf 8658034805) (lf 8658034805))) (node (node (lf 1297089473536049180) (lf 1080950781316562974) (lf 9445804944504986124382) (lf 1297089473536049180)) (node (lf 4228341807) (lf 7084324435803647606824) (lf 4228341807) (lf 4228341807)) (node (lf 1153045214564942032) (lf 17181335680) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 9445881521099733975230) (lf 140747018862606) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 9740205152083657170948) (lf 3162395) (lf 8781713109969049321492) (lf 9740205152083657170948)) (node (lf 97318390243469) (lf 1080989264223535204) (lf 97318390243469) (lf 97318390243469)) (node (lf 6375989263) (lf 9298194940028278063156) (lf 6375989263) (lf 6375989263)) (node (lf 139104396091621) (lf 936830091722391560) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1237015) (lf 3539285) (lf 8117414159328276348964) (lf 1237015)) (node (lf 1482931) (lf 136350717116456) (lf 1482931) (lf 1482931)) (node (lf 1108007568553951382) (lf 135804450734088) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9445818464107209818288) (lf 1153052355081388040) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 103914386186381) (lf 12483387450) (lf 1071953475719970864) (lf 103914386186381)) (node (lf 1126003273486450842) (lf 8264843990133075312664) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1008927827197329564) (lf 1112503467102568468) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 17114816731) (lf 8191291194421656813580) (lf 17114816731) (lf 17114816731))) (node (node (lf 88255274414891845003001860) (lf 1134999474403246120) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1581121) (lf 8855247895680004816936) (lf 1581121) (lf 1581121)) (node (lf 16443547813) (lf 135805524607046) (lf 16443547813) (lf 16443547813)) (node (lf 70926889525345) (lf 9445669792535699652622) (lf 70926889525345) (lf 70926889525345))))) (node (node (node (node (lf 286739) (lf 141304224686305) (lf 90169885884436) (lf 286739)) (node (lf 6912548903) (lf 1080962875944468532) (lf 6912548903) (lf 6912548903)) (node (lf 1153027620096901296) (lf 9150620980841263448104) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 8121016361) (lf 1153042459476590643) (lf 8121016361) (lf 8121016361))) (node (node (lf 9961593097067773902854) (lf 3309873) (lf 7674638252865355120666) (lf 9961593097067773902854)) (node (lf 61027123585039) (lf 109961363914776) (lf 61027123585039) (lf 61027123585039)) (node (lf 131956429430990) (lf 9150611991234194735176) (lf 131956429430990) (lf 131956429430990)) (node (lf 140203907735783) (lf 936838887815544840) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10330428896601853558792) (lf 3228009) (lf 8781713118765142343716) (lf 10330428896601853558792)) (node (lf 9002857885867424759956) (lf 102266661453876) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1008923978503880856) (lf 135799081844748) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 9224480056518695862450) (lf 8707529812508821061644) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 52228882915343) (lf 1134990678310223896) (lf 999920069864292422) (lf 52228882915343)) (node (lf 106115557187765) (lf 8855211860285916020764) (lf 106115557187765) (lf 106115557187765)) (node (lf 9371954918371161194702) (lf 1112485875990003748) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 141304224719085) (lf 8117234003248553295886) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1409359877) (lf 3416479) (lf 130851816718356) (lf 1409359877)) (node (lf 26940786647049) (lf 1080969473014235200) (lf 26940786647049) (lf 26940786647049)) (node (lf 1646665) (lf 9298023798844391161900) (lf 1646665) (lf 1646665)) (node (lf 7449976939) (lf 9395339272) (lf 7449976939) (lf 7449976939))) (node (node (lf 10403094675) (lf 3522875) (lf 8781587012478017601562) (lf 10403094675)) (node (lf 1450033) (lf 125354795368476) (lf 1450033) (lf 1450033)) (node (lf 1531274456545771540) (lf 9150666050922397696102) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 8657969263) (lf 936845484885409800) (lf 8657969263) (lf 8657969263))) (node (node (lf 8043492070650799079562) (lf 3506547) (lf 130854501072956) (lf 8043492070650799079562)) (node (lf 2023591) (lf 139650862661696) (lf 2023591) (lf 2023591)) (node (lf 16846135515) (lf 806234502782550030) (lf 16846135515) (lf 16846135515)) (node (lf 16443547829) (lf 738667309400621068) (lf 16443547829) (lf 16443547829))) (node (node (lf 2080612377) (lf 1134992877333479452) (lf 9445732879214366670928) (lf 2080612377)) (node (lf 139100905971885) (lf 9371954881531346681884) (lf 139100905971885) (lf 139100905971885)) (node (lf 8657838161) (lf 16577429564) (lf 8657838161) (lf 8657838161)) (node (lf 2089087) (lf 7674584203072756809742) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1543626759) (lf 3162383) (lf 8117504222524730900500) (lf 1543626759)) (node (lf 1417261) (lf 1026938372113596502) (lf 1417261) (lf 1417261)) (node (lf 1794187) (lf 9150620984139798331438) (lf 1794187) (lf 1794187)) (node (lf 68727060930605) (lf 936826793187459080) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 83418980840616371454885892) (lf 3260747) (lf 120957285662756) (lf 83418980840616371454885892)) (node (lf 132504104607913) (lf 139648580960286) (lf 132504104607913) (lf 132504104607913)) (node (lf 14832803989) (lf 2023432) (lf 14832803989) (lf 14832803989)) (node (lf 141303419363565) (lf 1062963868517138440) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 4093878293) (lf 3441023) (lf 140752253354076) (lf 4093878293)) (node (lf 16711688377) (lf 131956697071716) (lf 16711688377) (lf 16711688377)) (node (lf 12839492374438441861148) (lf 738671710735466516) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1153058410315284664) (lf 8191147079233580695564) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 2617548835) (lf 774711504212951080) (lf 2617548835) (lf 2617548835)) (node (lf 8523341871) (lf 8412490009113151242280) (lf 8523341871) (lf 8523341871)) (node (lf 15504007331) (lf 1112510066051481648) (lf 15504007331) (lf 15504007331)) (node (lf 70927023841401) (lf 846754799969337358) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 1155211) (lf 3326235) (lf 6493992588950267789338) (lf 1155211)) (node (lf 130304007577741) (lf 1117019160754192486) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027448463) (lf 9298167921729048674362) (lf 14027448463) (lf 14027448463)) (node (lf 1135039063399416036) (lf 1071938082556772360) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 10268893331) (lf 3473751) (lf 999889283538534436) (lf 10268893331)) (node (lf 1482805) (lf 105564659515436) (lf 1482805) (lf 1482805)) (node (lf 14430150809) (lf 130853897093128) (lf 14430150809) (lf 14430150809)) (node (lf 1007733) (lf 639588117598289932) (lf 1007733) (lf 1007733))) (node (node (lf 121506572181645) (lf 14362435670) (lf 8781587024572645507120) (lf 121506572181645)) (node (lf 35738222026797) (lf 9298023787849274884120) (lf 35738222026797) (lf 35738222026797)) (node (lf 1826911) (lf 1112518860265586708) (lf 1826911) (lf 1826911)) (node (lf 9372081034554964132026) (lf 8191345237617185357836) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 125905692565667) (lf 864785695783780396) (lf 125905692565667) (lf 125905692565667)) (node (lf 70922862567473) (lf 8265006128515753967656) (lf 70922862567473) (lf 70922862567473)) (node (lf 7449927751) (lf 140754065293382) (lf 7449927751) (lf 7449927751)) (node (lf 70926621089857) (lf 8707863079980758712334) (lf 70926621089857) (lf 70926621089857))))) (node (node (node (node (lf 1138821) (lf 141303956250817) (lf 7674584206371291693076) (lf 1138821)) (node (lf 11745435815) (lf 864793392365174842) (lf 11745435815) (lf 11745435815)) (node (lf 15369674885) (lf 7379481350381815316524) (lf 15369674885) (lf 15369674885)) (node (lf 7584129065) (lf 1112518865231642718) (lf 7584129065) (lf 7584129065))) (node (node (lf 113811198828687) (lf 3424565) (lf 846761397039104026) (lf 113811198828687)) (node (lf 131403519221927) (lf 138548666662936) (lf 131403519221927) (lf 131403519221927)) (node (lf 6107619411) (lf 9150666034429723279432) (lf 6107619411) (lf 6107619411)) (node (lf 140203773452463) (lf 1071946878649925640) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1269787) (lf 3195245) (lf 11811733552) (lf 1269787)) (node (lf 1515699) (lf 138550545711156) (lf 1515699) (lf 1515699)) (node (lf 1117015867118911640) (lf 1112503466565697548) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 8121131061) (lf 6493947545257412608012) (lf 8121131061) (lf 8121131061))) (node (node (lf 122606218076311) (lf 774704907143184412) (lf 1062971565098647622) (lf 122606218076311)) (node (lf 103916399665325) (lf 7379562406379015110684) (lf 103916399665325) (lf 103916399665325)) (node (lf 9371954918370892693662) (lf 936847139790258212) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 141304224653501) (lf 6493947546356924235790) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 2483200005) (lf 3178761) (lf 8117360107336654782484) (lf 2483200005)) (node (lf 2751766537) (lf 963880280748900424) (lf 2751766537) (lf 2751766537)) (node (lf 5436416009) (lf 8486529189186280128556) (lf 5436416009) (lf 5436416009)) (node (lf 8255299691) (lf 936825693675814920) (lf 8255299691) (lf 8255299691))) (node (node (lf 14161240211) (lf 3326269) (lf 8781641055673546145818) (lf 14161240211)) (node (lf 62126769446959) (lf 138548935098396) (lf 62126769446959) (lf 62126769446959)) (node (lf 14832804051) (lf 98415686025224) (lf 14832804051) (lf 14832804051)) (node (lf 70926084202545) (lf 1071953475719790600) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 1286173) (lf 3408249) (lf 14898937926) (lf 1286173)) (node (lf 3825639465) (lf 131954818023496) (lf 3825639465) (lf 3825639465)) (node (lf 14967070875) (lf 936847138313863182) (lf 14967070875) (lf 14967070875)) (node (lf 1040503) (lf 96766418878476) (lf 1040503) (lf 1040503))) (node (node (lf 6509813785) (lf 810734803673841694) (lf 8707863122861712195676) (lf 6509813785)) (node (lf 9298023808194401697964) (lf 8855220868584682405918) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 141302345490653) (lf 16577593424) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304358985967) (lf 96766553096206) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 11208351879) (lf 3293455) (lf 9445669795834234535956) (lf 11208351879)) (node (lf 33538393350157) (lf 1144031962425442390) (lf 33538393350157) (lf 33538393350157)) (node (lf 5436465223) (lf 8265006135112823734324) (lf 5436465223) (lf 5436465223)) (node (lf 13429788191944845590572) (lf 1071934784021839880) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 117108525703317) (lf 3244369) (lf 140748495257636) (lf 117108525703317)) (node (lf 1080969475564880044) (lf 102265856147496) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 52232641470535) (lf 103366105989128) (lf 52232641470535) (lf 52232641470535)) (node (lf 141303419363505) (lf 1062970465587003400) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 6241624093) (lf 10469212171) (lf 130857722298476) (lf 6241624093)) (node (lf 9150449853405299277976) (lf 136355548954736) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 139103053766869) (lf 1112485874916261908) (lf 139103053766869) (lf 139103053766869)) (node (lf 8389615675) (lf 8117414146134136815628) (lf 8389615675) (lf 8389615675))) (node (node (lf 1351717) (lf 864783496760524840) (lf 1351717) (lf 1351717)) (node (lf 12953575583) (lf 9297933724652820332584) (lf 12953575583) (lf 12953575583)) (node (lf 7852630117) (lf 1071960077420576828) (lf 7852630117) (lf 7852630117)) (node (lf 70927023808625) (lf 999877188910628878) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 1206980094170578948) (lf 3244321) (lf 8191093043734633545754) (lf 1206980094170578948)) (node (lf 130304812884109) (lf 1135039056821846128) (lf 130304812884109) (lf 130304812884109)) (node (lf 1712209) (lf 8486511185782886891584) (lf 1712209) (lf 1712209)) (node (lf 1135039063399366828) (lf 792718200033984520) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 10671546515) (lf 3195229) (lf 8117504231320823922724) (lf 10671546515)) (node (lf 93091568025198314593337380) (lf 125355869110316) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430052505) (lf 1112467182681440268) (lf 14430052505) (lf 14430052505)) (node (lf 2056437) (lf 8707502790911056789516) (lf 2056437) (lf 2056437))) (node (node (lf 990878240020267148) (lf 16644137080) (lf 8707863098672456384560) (lf 990878240020267148)) (node (lf 68723570860085) (lf 6346391615862070296604) (lf 68723570860085) (lf 68723570860085)) (node (lf 69825364451415) (lf 738675004706947098) (lf 69825364451415) (lf 69825364451415)) (node (lf 70926889492541) (lf 8707863078881247084556) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 125906229469349) (lf 1080958477897957420) (lf 125906229469349) (lf 125906229469349)) (node (lf 96718788228421268288241712) (lf 9371810772940340330536) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 135255904018658) (lf 1112511167710609488) (lf 135255904018658) (lf 135255904018658)) (node (lf 116061638510497148122693696) (lf 9445795893325266255886) (lf 116061638510497148122693696) (lf 116061638510497148122693696)))))) (node (node (node (node (node (lf 286725) (lf 141304359002305) (lf 693635711173345300) (lf 286725)) (node (lf 8412526040113757855906) (lf 900818890849321012) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 141300197728433) (lf 9298059825442386935848) (lf 141300197728433) (lf 141300197728433)) (node (lf 8121016421) (lf 1112519963803762768) (lf 8121016421) (lf 8121016421))) (node (node (lf 774704907278172292) (lf 3260709) (lf 114359544709146) (lf 774704907278172292)) (node (lf 1062952877763625100) (lf 85772107743256) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1513271053890756686) (lf 8855464081656258527296) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 69826438291503) (lf 999883785980035080) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 7895918115861830975622) (lf 3162463) (lf 8191345250811324891172) (lf 7895918115861830975622)) (node (lf 103916265447573) (lf 105564793733166) (lf 103916265447573) (lf 103916265447573)) (node (lf 16711852233) (lf 12013633548) (lf 16711852233) (lf 16711852233)) (node (lf 2023651) (lf 81373255860236) (lf 2023651) (lf 2023651))) (node (node (lf 1302559) (lf 864774700667502616) (lf 8707854098070271393852) (lf 1302559)) (node (lf 68723839311925) (lf 8264898035527627112476) (lf 68723839311925) (lf 68723839311925)) (node (lf 140202833862875) (lf 1112503467505221658) (lf 140202833862875) (lf 140202833862875)) (node (lf 114852675792889672658419772) (lf 9445804899425009385484) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 1335431) (lf 9482770506747171569856) (lf 96766955749396) (lf 1335431)) (node (lf 11745419399) (lf 1144016569262653498) (lf 11745419399) (lf 11745419399)) (node (lf 15302557828) (lf 9297969755648862617644) (lf 15302557828) (lf 15302557828)) (node (lf 8121098281) (lf 1071986461673111660) (lf 8121098281) (lf 8121098281))) (node (node (lf 7600842271574514024582) (lf 3408183) (lf 999883785980395546) (lf 7600842271574514024582)) (node (lf 131404458745999) (lf 95667980976156) (lf 131404458745999) (lf 131404458745999)) (node (lf 14698602707) (lf 9372026976508780085344) (lf 14698602707) (lf 14698602707)) (node (lf 9372026984762097385646) (lf 13959299080) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 87421711769747) (lf 3162479) (lf 130853695766576) (lf 87421711769747)) (node (lf 1564851) (lf 116561118134336) (lf 1564851) (lf 1564851)) (node (lf 6241869851) (lf 1112518859728715788) (lf 6241869851) (lf 6241869851)) (node (lf 16712114405) (lf 8191048000041778364428) (lf 16712114405) (lf 16712114405))) (node (node (lf 122608365592719) (lf 900805696709787676) (lf 1153052355081388102) (lf 122608365592719)) (node (lf 106115557138605) (lf 8412616103305648078876) (lf 106115557138605) (lf 106115557138605)) (node (lf 6510338141) (lf 1062947929356861476) (lf 6510338141) (lf 6510338141)) (node (lf 139104127525053) (lf 8707556835206096961550) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1220741) (lf 3326217) (lf 8781496937186935144468) (lf 1220741)) (node (lf 101716705222821) (lf 1144024265844047944) (lf 101716705222821) (lf 101716705222821)) (node (lf 745539) (lf 9372062976718496792620) (lf 745539) (lf 745539)) (node (lf 16040943843) (lf 1152998479010824200) (lf 16040943843) (lf 16040943843))) (node (node (lf 46731190542357) (lf 3211591) (lf 8781713113267584204826) (lf 46731190542357)) (node (lf 11216124835161333661736) (lf 98966650126366) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 14295916693) (lf 98416222961672) (lf 14295916693) (lf 14295916693)) (node (lf 70926084186193) (lf 120952453644296) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 15944730714125) (lf 3219847) (lf 122059750096976) (lf 15944730714125)) (node (lf 8120639513) (lf 131955757547606) (lf 8120639513) (lf 8120639513)) (node (lf 53332555817045) (lf 1071955127135223822) (lf 53332555817045) (lf 53332555817045)) (node (lf 2023655) (lf 122055186694156) (lf 2023655) (lf 2023655))) (node (node (lf 6510092313) (lf 963857191004717086) (lf 9445804943405474496604) (lf 6510092313)) (node (lf 4362592315) (lf 6420241649148895789096) (lf 4362592315) (lf 4362592315)) (node (lf 17248821469) (lf 15839158380) (lf 17248821469) (lf 17248821469)) (node (lf 140203773386943) (lf 122055320911886) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 9740205152082650513412) (lf 3277077) (lf 8707863083279293595668) (lf 9740205152082650513412)) (node (lf 59926403915789) (lf 1135030260728823904) (lf 59926403915789) (lf 59926403915789)) (node (lf 7449731143) (lf 8486511179185817124916) (lf 7449731143) (lf 7449731143)) (node (lf 139104127639781) (lf 792714901499052040) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 7822230218758660702340) (lf 3375445) (lf 8707655926492527198244) (lf 7822230218758660702340)) (node (lf 483379) (lf 125355600674856) (lf 483379) (lf 483379)) (node (lf 14430134423) (lf 114361222430728) (lf 14430134423) (lf 14430134423)) (node (lf 141303419117745) (lf 1153043558988234760) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 86322065875085) (lf 11543863340) (lf 990888681219342384) (lf 86322065875085)) (node (lf 138001394393243) (lf 139654889193596) (lf 138001394393243) (lf 138001394393243)) (node (lf 139103322218653) (lf 936830091722645524) (lf 139103322218653) (lf 139103322218653)) (node (lf 16980599003) (lf 1071933684510670860) (lf 16980599003) (lf 16980599003))) (node (node (lf 88253503491431971867082756) (lf 1026913083346157608) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12819226783) (lf 9371729708147047514152) (lf 12819226783) (lf 12819226783)) (node (lf 16443613413) (lf 122057803939910) (lf 16443613413) (lf 16443613413)) (node (lf 70926889590897) (lf 8191291195521168441358) (lf 70926889590897) (lf 70926889590897))))) (node (node (node (node (lf 286727) (lf 141304224751857) (lf 8707556838504631844884) (lf 286727)) (node (lf 8412526040113757855876) (lf 1008905279020490804) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1153027620231151800) (lf 9150611973642008690728) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7584145481) (lf 1153057308252569680) (lf 7584145481) (lf 7584145481))) (node (node (lf 774704907278172292) (lf 3178801) (lf 130852219371546) (lf 774704907278172292)) (node (lf 34637904994319) (lf 98966247473176) (lf 34637904994319) (lf 34637904994319)) (node (lf 1080987069898670280) (lf 9298276011418640646208) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 132507192090855) (lf 792723697592205320) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1677893641) (lf 3342687) (lf 8707863092075386617892) (lf 1677893641)) (node (lf 134702859460757) (lf 131953073193006) (lf 134702859460757) (lf 134702859460757)) (node (lf 15101141145) (lf 76970511982604) (lf 15101141145) (lf 15101141145)) (node (lf 1859795) (lf 7674512144379207122956) (lf 1859795) (lf 1859795))) (node (node (lf 6375596055) (lf 1035911486507892760) (lf 1062963868517138502) (lf 6375596055)) (node (lf 68723570810925) (lf 9150341751067296202780) (lf 68723570810925) (lf 68723570810925)) (node (lf 140202833862815) (lf 12013830180) (lf 140202833862815) (lf 140202833862815)) (node (lf 139105067180253) (lf 6493920524759159963662) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 729663413244969092) (lf 3162371) (lf 120956211920916) (lf 729663413244969092)) (node (lf 1384489) (lf 1008911878976176192) (lf 1384489) (lf 1384489)) (node (lf 98530627489893313900199942) (lf 8486367059599694495788) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13282160192310947151912) (lf 666609712007053320) (lf 13282160192310947151912) (lf 13282160192310947151912))) (node (node (lf 1812127763) (lf 3522871) (lf 8117504225823265783834) (lf 1812127763)) (node (lf 1071961176731410574) (lf 109961632350236) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 51132995624981) (lf 8855473108646722584676) (lf 51132995624981) (lf 51132995624981)) (node (lf 70926084202605) (lf 15972810760) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 120409073885339) (lf 3359091) (lf 120958896275516) (lf 120409073885339)) (node (lf 1564823) (lf 131954281152576) (lf 1564823) (lf 1564823)) (node (lf 8255135771) (lf 1153019920293822476) (lf 8255135771) (lf 8255135771)) (node (lf 16980549845) (lf 90169349013516) (lf 16980549845) (lf 16980549845))) (node (node (lf 999903581552459918) (lf 1035913685531148316) (lf 9445723872015111913552) (lf 999903581552459918)) (node (lf 139101174472877) (lf 8855446047466539712540) (lf 139101174472877) (lf 139101174472877)) (node (lf 70925010313297) (lf 12013928496) (lf 70925010313297) (lf 70925010313297)) (node (lf 9445872513899808129212) (lf 6493992582353198022670) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1543577607) (lf 3260685) (lf 1062930883168223252) (lf 1543577607)) (node (lf 101166412513444) (lf 1117009265149542484) (lf 101166412513444) (lf 101166412513444)) (node (lf 1925327) (lf 8855446057362144362542) (lf 1925327) (lf 1925327)) (node (lf 68727060930667) (lf 792711602964119560) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 83418980732527781374738436) (lf 3162443) (lf 103365099356196) (lf 83418980732527781374738436)) (node (lf 132504104607919) (lf 117658348077086) (lf 132504104607919) (lf 132504104607919)) (node (lf 2007253) (lf 135800692178952) (lf 2007253) (lf 2007253)) (node (lf 8657969201) (lf 140746078863368) (lf 8657969201) (lf 8657969201))) (node (node (lf 51129237069837) (lf 3359103) (lf 122060555403356) (lf 51129237069837)) (node (lf 16711622837) (lf 136354475212896) (lf 16711622837) (lf 16711622837)) (node (lf 53332555767837) (lf 1153057303823384590) (lf 53332555767837) (lf 53332555767837)) (node (lf 13872528070710259515448) (lf 792710504929165324) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1297089473536049176) (lf 1116979578335592478) (lf 9445804952201567518828) (lf 1297089473536049176)) (node (lf 4228341791) (lf 7379472340983537303592) (lf 4228341791) (lf 4228341791)) (node (lf 15504023779) (lf 846775148047990832) (lf 15504023779) (lf 15504023779)) (node (lf 9445881518900173848766) (lf 792711604440793102) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 106507) (lf 3195163) (lf 9445795896623801139220) (lf 106507)) (node (lf 130304007577765) (lf 1117018061242564708) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449731087) (lf 8265006138411358617658) (lf 7449731087) (lf 7449731087)) (node (lf 132507057823917) (lf 990873288056143880) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 2080579607) (lf 3359063) (lf 8781496945983028166692) (lf 2080579607)) (node (lf 1532083) (lf 138549740404776) (lf 1532083) (lf 1532083)) (node (lf 15101255893) (lf 122057803939848) (lf 15101255893) (lf 15101255893)) (node (lf 1153054011731607728) (lf 5682236762817187397644) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 121506572230797) (lf 12886040640) (lf 8117504237917893689392) (lf 121506572230797)) (node (lf 1126004372998078618) (lf 6346436649659320827928) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1135030266232520860) (lf 990890334245060628) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 17114816699) (lf 8707800028486463782924) (lf 17114816699) (lf 17114816699))) (node (node (lf 88255274414894044026257412) (lf 1144006673658003496) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4362592305) (lf 9297969753449839362088) (lf 4362592305) (lf 4362592305)) (node (lf 1099008066820260004) (lf 130853897093190) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 70926889525313) (lf 8707854072781503954958) (lf 70926889525313) (lf 70926889525313))))) (node (node (node (node (lf 548883) (lf 141304224686273) (lf 6493992585651732906004) (lf 548883)) (node (lf 3154436131) (lf 1116991672963498036) (lf 3154436131) (lf 3154436131)) (node (lf 581699) (lf 9298194933431208296488) (lf 581699) (lf 581699)) (node (lf 6912811049) (lf 1153042462899437660) (lf 6912811049) (lf 6912811049))) (node (node (lf 9961593105863866925062) (lf 3326257) (lf 8117360110635189665818) (lf 9961593105863866925062)) (node (lf 11142328850567662002214) (lf 123155503644696) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 131956429430984) (lf 8855473093253559795784) (lf 131956429430984) (lf 131956429430984)) (node (lf 132507192058031) (lf 990882084149297160) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10268893333) (lf 3309929) (lf 9445795905419894161444) (lf 10268893333)) (node (lf 9002839869819446395028) (lf 105565196386356) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1117015867253227672) (lf 936825693676134412) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 8389599349) (lf 8781316788803793485836) (lf 8389599349) (lf 8389599349))) (node (node (lf 52228882882575) (lf 1143997877564981272) (lf 1062970465587003462) (lf 52228882882575)) (node (lf 106115557187757) (lf 9150359765465805717532) (lf 106115557187757) (lf 106115557187757)) (node (lf 8265145767599913156766) (lf 1112492473059868708) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 141304224719069) (lf 8191020979543525720078) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 2483101701) (lf 3514795) (lf 140747421515796) (lf 2483101701)) (node (lf 3288670245) (lf 1116998270033264704) (lf 3288670245) (lf 3288670245)) (node (lf 5436416071) (lf 8486403088396713525292) (lf 5436416071) (lf 5436416071)) (node (lf 7315742819) (lf 792710503452475400) (lf 7315742819) (lf 7315742819))) (node (node (lf 14161191059) (lf 3195197) (lf 9445669799132769419290) (lf 14161191059)) (node (lf 26941189365801) (lf 126454307012636) (lf 26941189365801) (lf 26941189365801)) (node (lf 12544308438262509879316) (lf 9372026979807314968678) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 7584211025) (lf 990888681219162120) (lf 7584211025) (lf 7584211025))) (node (node (lf 8043618172539944263818) (lf 3539315) (lf 140750105870396) (lf 8043618172539944263818)) (node (lf 2023575) (lf 123158724870216) (lf 2023575) (lf 2023575)) (node (lf 14832853147) (lf 12013649934) (lf 14832853147) (lf 14832853147)) (node (lf 16443416757) (lf 7674584201973245181964) (lf 16443416757) (lf 16443416757))) (node (node (lf 4362330141) (lf 1144000076588236828) (lf 8781713142954398154832) (lf 4362330141)) (node (lf 139100905971869) (lf 8855464061865049227292) (lf 139100905971869) (lf 139100905971869)) (node (lf 12987084341976450695248) (lf 1466438) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 70927023726687) (lf 8117306060842591354894) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 2617368583) (lf 3211535) (lf 8191291198819703324692) (lf 2617368583)) (node (lf 33538393350181) (lf 1035945571368353878) (lf 33538393350181) (lf 33538393350181)) (node (lf 1925259) (lf 7084387492795500675124) (lf 1925259) (lf 1925259)) (node (lf 13429788193594314408036) (lf 990869989521211400) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 83418980840616371656237060) (lf 3342667) (lf 122056797306916) (lf 83418980840616371656237060)) (node (lf 864788446912544936) (lf 94569274638376) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 134705007206549) (lf 98418102239240) (lf 134705007206549) (lf 134705007206549)) (node (lf 132507192107217) (lf 1071971067906097160) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 6241361941) (lf 3539327) (lf 129757271130206) (lf 6241361941)) (node (lf 12416524441) (lf 136354743648356) (lf 12416524441) (lf 12416524441)) (node (lf 12839492372788973043740) (lf 1112479277846396948) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2056315) (lf 8707655913298387664908) (lf 2056315) (lf 2056315))) (node (node (lf 11208532131) (lf 783718703467708456) (lf 11208532131) (lf 11208532131)) (node (lf 8523341855) (lf 8486276985408123666472) (lf 8523341855) (lf 8523341855)) (node (lf 1053968771944571042) (lf 1112511165563125808) (lf 1053968771944571042) (lf 1053968771944571042)) (node (lf 70927023841393) (lf 8117414147233648443406) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 1171595) (lf 3440927) (lf 6936714446720102334490) (lf 1171595)) (node (lf 103915460010125) (lf 1135033559263707238) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040845519) (lf 9298059838636526469184) (lf 16040845519) (lf 16040845519)) (node (lf 1080994218402152620) (lf 1153002877057400840) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 10671562903) (lf 3490135) (lf 1062939679261245476) (lf 10671562903)) (node (lf 31339638464533) (lf 109962706092076) (lf 31339638464533) (lf 31339638464533)) (node (lf 15101255881) (lf 135805658841096) (lf 15101255881) (lf 15101255881)) (node (lf 958547) (lf 7674485122781442850828) (lf 958547) (lf 958547))) (node (node (lf 121508719730837) (lf 15033524320) (lf 8191345257408394657840) (lf 121508719730837)) (node (lf 68723839311931) (lf 8855446045267516456984) (lf 68723839311931) (lf 68723839311931)) (node (lf 69825498701911) (lf 1071955127537877012) (lf 69825498701911) (lf 69825498701911)) (node (lf 2072701) (lf 8707854071681992327180) (lf 2072701) (lf 2072701))) (node (node (lf 125906229436579) (lf 954857688331354156) (lf 125906229436579) (lf 125906229436579)) (node (lf 8657575997) (lf 8855301938875533361192) (lf 8657575997) (lf 8657575997)) (node (lf 6912794663) (lf 990906273405468723) (lf 6912794663) (lf 6912794663)) (node (lf 70926620958785) (lf 8781650056275731136526) (lf 70926620958785) (lf 70926620958785))))) (node (node (node (node (lf 1204357) (lf 141303956119745) (lf 8117306064141126238228) (lf 1204357)) (node (lf 11342766215) (lf 1008908580441292858) (lf 11342766215) (lf 11342766215)) (node (lf 15302557896) (lf 8486285994806401679404) (lf 15302557896) (lf 15302557896)) (node (lf 8121000009) (lf 1153043562411065438) (lf 8121000009) (lf 8121000009))) (node (node (lf 783713206178758790) (lf 3473717) (lf 8117414153830718210074) (lf 783713206178758790)) (node (lf 105015240155279) (lf 139648178307096) (lf 105015240155279) (lf 105015240155279)) (node (lf 102157552558725185994768402) (lf 9298276015816687157320) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 9372026984762366017742) (lf 1153011673150554120) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 32437673631771) (lf 3244397) (lf 114361021104176) (lf 32437673631771)) (node (lf 1564857) (lf 105565599039546) (lf 1564857) (lf 1564857)) (node (lf 1794139) (lf 990890333708189708) (lf 1794139) (lf 1794139)) (node (lf 8389566549) (lf 6936669403027247153164) (lf 8389566549) (lf 8389566549))) (node (node (lf 105014032031887) (lf 783712106397941788) (lf 1071978764487606342) (lf 105014032031887)) (node (lf 139100906021045) (lf 7896071240443822080028) (lf 139100906021045) (lf 139100906021045)) (node (lf 9371950412022486253726) (lf 936838890433151012) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 141304224522429) (lf 6936669404126758780942) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 10000375941) (lf 3211529) (lf 8191147083631627206676) (lf 10000375941)) (node (lf 3825606697) (lf 1008916277022687304) (lf 3825606697) (lf 3825606697)) (node (lf 1712329) (lf 9150611975841031946284) (lf 1712329) (lf 1712329)) (node (lf 13355992209000642732130) (lf 990868890009567240) (lf 13355992209000642732130) (lf 13355992209000642732130))) (node (node (lf 7748434236364146507923) (lf 3350935) (lf 9445723842328297963546) (lf 7748434236364146507923)) (node (lf 11215908654132681343016) (lf 139648446742556) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1745107) (lf 76973799997448) (lf 1745107) (lf 1745107)) (node (lf 62129856716849) (lf 103358791122952) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1946378261) (lf 3424633) (lf 15838576710) (lf 1946378261)) (node (lf 8120639541) (lf 136352864600136) (lf 8120639541) (lf 8120639541)) (node (lf 14698569883) (lf 1112503466699915278) (lf 14698569883) (lf 14698569883)) (node (lf 974951) (lf 103363488743436) (lf 974951) (lf 974951))) (node (node (lf 6510092319) (lf 837756401438113822) (lf 8781650099156684619868) (lf 6510092319)) (node (lf 9298023808194401697948) (lf 8855446048566051340318) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15101321425) (lf 14765416540) (lf 15101321425) (lf 15101321425)) (node (lf 141304358887647) (lf 103363622961166) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 91269532598407) (lf 3326223) (lf 8191345242015231868948) (lf 91269532598407)) (node (lf 59927477755949) (lf 1026943869671735392) (lf 59927477755949) (lf 59927477755949)) (node (lf 6376005711) (lf 8486367063997741006900) (lf 6376005711) (lf 6376005711)) (node (lf 13429788193594314358828) (lf 1152999578522468360) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 117110136316053) (lf 3260753) (lf 792723699068698660) (lf 117110136316053)) (node (lf 1080969475564880040) (lf 105564391079976) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 52232641372183) (lf 103362079457288) (lf 52232641372183) (lf 52232641372183)) (node (lf 132507191877809) (lf 1071977664975962120) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 33537050976269) (lf 10470121500) (lf 140753327095916) (lf 33537050976269)) (node (lf 1531963) (lf 138554572243056) (lf 1531963) (lf 1531963)) (node (lf 121510733455517) (lf 846775146168942612) (lf 121510733455517) (lf 121510733455517)) (node (lf 8523833403) (lf 936825693676290060) (lf 8523833403) (lf 8523833403))) (node (node (lf 29140078370853) (lf 900812293779554344) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114341567) (lf 9371720700947792756776) (lf 17114341567) (lf 17114341567)) (node (lf 7315693605) (lf 114361222430790) (lf 7315693605) (lf 7315693605)) (node (lf 70927023808609) (lf 1062927584633339918) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 1206988890263601156) (lf 3277089) (lf 8707601877799440515098) (lf 1206988890263601156)) (node (lf 846773498580074636) (lf 1144046256076603504) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 53331750412361) (lf 8855446067257749012544) (lf 53331750412361) (lf 53331750412361)) (node (lf 1957999) (lf 846761396367736840) (lf 1957999) (lf 1957999))) (node (node (lf 14429642899) (lf 3244381) (lf 8191291207615796346916) (lf 14429642899)) (node (lf 93091568025198314593337364) (lf 131952938975276) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16711868569) (lf 806225706555179020) (lf 16711868569) (lf 16711868569)) (node (lf 2007267) (lf 8781289767206029213708) (lf 2007267) (lf 2007267))) (node (node (lf 990895282651873428) (lf 16643981379) (lf 8781650074967428808752) (lf 990895282651873428)) (node (lf 33539064438813) (lf 8855148809891132719132) (lf 33539064438813) (lf 33539064438813)) (node (lf 69825364418591) (lf 806234503587856410) (lf 69825364418591) (lf 69825364418591)) (node (lf 70926889361469) (lf 8781650055176219508748) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 99517413499013) (lf 1144008872681259052) (lf 99517413499013) (lf 99517413499013)) (node (lf 141300197744829) (lf 8412616109902717845544) (lf 141300197744829) (lf 141300197744829)) (node (lf 1108016365720846502) (lf 1062963868517138483) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 116061638510494949099438144) (lf 6051225691885624573972) (lf 116061638510494949099438144) (lf 116061638510494949099438144)))))) (node (node (node (node (node (lf 548869) (lf 141304358904033) (lf 7674539170375017906196) (lf 548869)) (node (lf 8412490009117514285188) (lf 954862086377865268) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 141300197695665) (lf 8855446054063609479208) (lf 141300197695665) (lf 141300197695665)) (node (lf 6913040457) (lf 1153035862406725683) (lf 6913040457) (lf 6913040457))) (node (node (lf 85771370446980) (lf 3309861) (lf 120956614574106) (lf 85771370446980)) (node (lf 8707709976289488437388) (lf 92369177608216) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1513271053890756680) (lf 9150666030031676768320) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 110621361578709332567834702) (lf 1062934181702746120) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 1253401) (lf 3211615) (lf 8707854084876131860516) (lf 1253401)) (node (lf 101716973625493) (lf 123156980039726) (lf 101716973625493) (lf 101716973625493)) (node (lf 14295834777) (lf 16577036300) (lf 14295834777) (lf 14295834777)) (node (lf 2023603) (lf 6493920523659648335884) (lf 2023603) (lf 2023603))) (node (node (lf 2080595983) (lf 900803497686532120) (lf 8781641074365243818044) (lf 2080595983)) (node (lf 68723839311917) (lf 8412471988117571960860) (lf 68723839311917) (lf 68723839311917)) (node (lf 123710025195679) (lf 990890334647713818) (lf 123710025195679) (lf 123710025195679)) (node (lf 114852675792889672658288700) (lf 5682263785514463297550) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1204363) (lf 9482770506746634698944) (lf 103364025614356) (lf 1204363)) (node (lf 15503581351) (lf 900825487919087680) (lf 15503581351) (lf 15503581351)) (node (lf 47834058006599) (lf 7084387488397454164012) (lf 47834058006599) (lf 47834058006599)) (node (lf 7583899689) (lf 1112519965682810988) (lf 7583899689) (lf 7583899689))) (node (node (lf 1204243) (lf 3424567) (lf 1062934181703106586) (lf 1204243)) (node (lf 855780697969049742) (lf 98966515908636) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14430134419) (lf 9298276029010826690656) (lf 14430134419) (lf 14430134419)) (node (lf 9372022478413690945710) (lf 14764703752) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 102815008792731) (lf 3285391) (lf 140749300564016) (lf 102815008792731)) (node (lf 1466535) (lf 117660629778496) (lf 1466535) (lf 1466535)) (node (lf 6376087635) (lf 1071955127001006092) (lf 6376087635) (lf 6376087635)) (node (lf 16712114389) (lf 8707556834106585333772) (lf 16712114389) (lf 16712114389))) (node (node (lf 855771350710796430) (lf 954848892238331932) (lf 8191345275000580702288) (lf 855771350710796430)) (node (lf 106115557138589) (lf 8486403079600620503068) (lf 106115557138589) (lf 106115557138589)) (node (lf 70925010329681) (lf 1062939679999754276) (lf 70925010329681) (lf 70925010329681)) (node (lf 9445872513900345131228) (lf 8781343811501069385742) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1351813) (lf 3178765) (lf 936830091722801172) (lf 1351813)) (node (lf 828759099802173604) (lf 963886877818667092) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 876635) (lf 8412616113201252728878) (lf 876635) (lf 876635)) (node (lf 16846282987) (lf 666610811518697480) (lf 16846282987) (lf 16846282987))) (node (node (lf 46732801155093) (lf 3227975) (lf 9445795899922336022554) (lf 46732801155093)) (node (lf 132503030849709) (lf 102265185058846) (lf 132503030849709) (lf 132503030849709)) (node (lf 1810645) (lf 135799618306056) (lf 1810645) (lf 1810645)) (node (lf 70926084186161) (lf 122052099489800) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 33537051025429) (lf 3375485) (lf 129756331606096) (lf 33537051025429)) (node (lf 12953526453) (lf 139652339056726) (lf 12953526453) (lf 12953526453)) (node (lf 53332555816989) (lf 1152999578522771470) (lf 53332555816989) (lf 53332555816989)) (node (lf 2023639) (lf 129751768203276) (lf 2023639) (lf 2023639))) (node (node (lf 1297071879068287000) (lf 1008893187278503966) (lf 8781713150650979549278) (lf 1297071879068287000)) (node (lf 4362592303) (lf 6641602578033813061672) (lf 4362592303) (lf 4362592303)) (node (lf 141302345474257) (lf 15838666860) (lf 141302345474257) (lf 141302345474257)) (node (lf 9445881521099734106334) (lf 129751902421006) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 79791760605869319544422404) (lf 3375385) (lf 8781650059574266019860) (lf 79791760605869319544422404)) (node (lf 59927477723149) (lf 1144037459983581280) (lf 59927477723149) (lf 59927477723149)) (node (lf 5302181903) (lf 9298167918430513791028) (lf 5302181903) (lf 5302181903)) (node (lf 130307900350637) (lf 846758097832804360) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 7822230220957683957892) (lf 3391829) (lf 8781442902787499622436) (lf 7822230220957683957892)) (node (lf 417827) (lf 126455112319016) (lf 417827) (lf 417827)) (node (lf 14967038103) (lf 135803645329416) (lf 14967038103) (lf 14967038103)) (node (lf 1153054011731837136) (lf 1071986461069115400) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 103914386186389) (lf 11678081070) (lf 999895880608301104) (lf 103914386186389)) (node (lf 855787295844221082) (lf 6346382606463792283672) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 139103053717661) (lf 936847138716516372) (lf 139103053717661) (lf 139103053717661)) (node (lf 16980598971) (lf 1152998479011299340) (lf 16980598971) (lf 16980598971))) (node (node (lf 88255274414894044227608610) (lf 1035920282600914984) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 17114325167) (lf 6862999535715749363752) (lf 17114325167) (lf 17114325167)) (node (lf 134706081079461) (lf 135804584968262) (lf 134706081079461) (lf 134706081079461)) (node (lf 70926889590881) (lf 8707800029585975410702) (lf 70926889590881) (lf 70926889590881))))) (node (node (node (node (lf 548871) (lf 141304224751841) (lf 8781343814799604269076) (lf 548871)) (node (lf 2751782947) (lf 1026919680415924276) (lf 2751782947) (lf 2751782947)) (node (lf 1153027620231151792) (lf 9371972902526925963304) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7584145449) (lf 999920075568562268) (lf 7584145449) (lf 7584145449))) (node (node (lf 1171471) (lf 3211569) (lf 140747824168986) (lf 1171471)) (node (lf 61026184060943) (lf 102264782405656) (lf 61026184060943) (lf 61026184060943)) (node (lf 123159329751240) (lf 9372081002112122585152) (lf 123159329751240) (lf 123159329751240)) (node (lf 140203907735787) (lf 846766893925957640) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 3825410069) (lf 3440993) (lf 8781650068370359042084) (lf 3825410069)) (node (lf 6936804533563976614036) (lf 136351119769646) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16711950489) (lf 98415686500364) (lf 16711950489) (lf 16711950489)) (node (lf 1859763) (lf 8117234002149041668108) (lf 1859763) (lf 1859763))) (node (node (lf 4228112399) (lf 1080947482781679640) (lf 1071971067906097222) (lf 4228112399)) (node (lf 95509714830349899919622172) (lf 7084324429206577840156) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 140202699612319) (lf 792723697793630244) (lf 140202699612319) (lf 140202699612319)) (node (lf 139105067180221) (lf 666610814874189838) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 1089541) (lf 3195139) (lf 122055723565076) (lf 1089541)) (node (lf 26940786663433) (lf 1026926277485690944) (lf 26940786663433) (lf 26940786663433)) (node (lf 98531217785703672605851654) (lf 8855301941074556616748) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13282196226605524254760) (lf 693631310173929480) (lf 13282196226605524254760) (lf 13282196226605524254760))) (node (node (lf 5570256915) (lf 3359035) (lf 8191291202118238208026) (lf 5570256915)) (node (lf 8781505959783715618958) (lf 116558702215196) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 64327672045589) (lf 9150621013826612281444) (lf 64327672045589) (lf 64327672045589)) (node (lf 62129856946257) (lf 17180917768) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 120409073901723) (lf 3391859) (lf 122058407919676) (lf 120409073901723)) (node (lf 2023615) (lf 136352327729216) (lf 2023615) (lf 2023615)) (node (lf 14967087323) (lf 1153057303689166860) (lf 14967087323) (lf 14967087323)) (node (lf 16980549813) (lf 6493992581253686394892) (lf 16980549813) (lf 16980549813))) (node (node (lf 999903581552427150) (lf 1080949681804935196) (lf 8707863116264642429008) (lf 999903581552427150)) (node (lf 139101174472861) (lf 9150593952646429409308) (lf 139101174472861) (lf 139101174472861)) (node (lf 6510321745) (lf 16577331248) (lf 6510321745) (lf 6510321745)) (node (lf 9335178535360133824700) (lf 6936714440123032567822) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 2617319431) (lf 3293453) (lf 1071938082557181972) (lf 2617319431)) (node (lf 101166882300070) (lf 1144030862913814612) (lf 101166882300070) (lf 101166882300070)) (node (lf 1695883) (lf 8486529190285791756334) (lf 1695883) (lf 1695883)) (node (lf 68726792478821) (lf 846754799297871880) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 83418980840616371656237074) (lf 3195211) (lf 11006427172) (lf 83418980840616371656237074)) (node (lf 132503030833321) (lf 123155906297886) (lf 132503030833321) (lf 132503030833321)) (node (lf 1745045) (lf 1466376) (lf 1745045) (lf 1745045)) (node (lf 7583965233) (lf 990906273405468680) (lf 7583965233) (lf 7583965233))) (node (node (lf 51131384569883) (lf 3383707) (lf 129757136912476) (lf 51131384569883)) (node (lf 12953526441) (lf 138553498501216) (lf 12953526441) (lf 12953526441)) (node (lf 12839492374438441861204) (lf 738671706172063764) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16712114361) (lf 7674638245168773726220) (lf 16712114361) (lf 16712114361))) (node (node (lf 1297089473536032792) (lf 1134993976845107230) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 8523341883) (lf 7822194198753371848744) (lf 8523341883) (lf 8523341883)) (node (lf 15772459235) (lf 135801497763888) (lf 15772459235) (lf 15772459235)) (node (lf 9408965512754617893054) (lf 7674638246268285353998) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 122891) (lf 3277083) (lf 9445804903823055896596) (lf 122891)) (node (lf 103915728511117) (lf 1144039659006836836) (lf 103915728511117) (lf 103915728511117)) (node (lf 14966989007) (lf 8855301948771138011194) (lf 14966989007) (lf 14966989007)) (node (lf 139104396091565) (lf 999880487445102600) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 5838675991) (lf 3408215) (lf 936838887815823396) (lf 5838675991)) (node (lf 1466531) (lf 139649252048936) (lf 1466531) (lf 1466531)) (node (lf 14430150857) (lf 135804584968200) (lf 14430150857) (lf 14430150857)) (node (lf 1153054011597390000) (lf 78074720927756) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 121508719730843) (lf 13422911560) (lf 8191291214212866113584) (lf 121508719730843)) (node (lf 1548349) (lf 8855193843688383250456) (lf 1548349) (lf 1548349)) (node (lf 1135028616763703452) (lf 999897533499818004) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 16846250171) (lf 8781587004781436207116) (lf 16846250171) (lf 16846250171))) (node (node (lf 88255274414894044227608580) (lf 810742500255236140) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 4362575929) (lf 7084387486198430908456) (lf 4362575929) (lf 4362575929)) (node (lf 1892455) (lf 135805658841158) (lf 1892455) (lf 1892455)) (node (lf 70926889394241) (lf 8781641049076476379150) (lf 70926889394241) (lf 70926889394241))))) (node (node (node (node (lf 77978150488493595035746308) (lf 141304224555201) (lf 6936714443421567451156) (lf 77978150488493595035746308)) (node (lf 6912598055) (lf 1135006071473012788) (lf 6912598055) (lf 6912598055)) (node (lf 680003) (lf 9371981909726180720680) (lf 680003) (lf 680003)) (node (lf 8121098341) (lf 1153042459476811868) (lf 8121098341) (lf 8121098341))) (node (node (lf 9961593105864873598986) (lf 3375413) (lf 8191147086930162090010) (lf 9961593105864873598986)) (node (lf 11142328850567594819598) (lf 131951596797976) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 5839167571) (lf 9150620998433449492552) (lf 5839167571) (lf 5839167571)) (node (lf 140203907735759) (lf 999889283538255880) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 12416393365) (lf 3441003) (lf 9445804912619148918820) (lf 12416393365)) (node (lf 9002857884217955877012) (lf 131953475846196) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1117010369560772760) (lf 936847138179645452) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 8121131109) (lf 9445399575458545303564) (lf 8121131109) (lf 8121131109))) (node (node (lf 86441664369572064459407374) (lf 711654512359882780) (lf 1071977664975962182) (lf 86441664369572064459407374)) (node (lf 106115557187741) (lf 9297933718055750565916) (lf 106115557187741) (lf 106115557187741)) (node (lf 9371954918371161194654) (lf 98417297113124) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 141304224719037) (lf 8707529813608332689422) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1409392645) (lf 3547567) (lf 792714902975676436) (lf 1409392645)) (node (lf 31338833158153) (lf 1135012668542779456) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535120453641) (lf 8486511174787770613804) (lf 44535120453641) (lf 44535120453641)) (node (lf 8255283307) (lf 846753699786227720) (lf 8255283307) (lf 8255283307))) (node (node (lf 10403111059) (lf 3277117) (lf 8191345245313766752282) (lf 10403111059)) (node (lf 35737416622125) (lf 131951865233436) (lf 35737416622125) (lf 35737416622125)) (node (lf 1531287650685304852) (lf 9298276037806919712880) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 7584210993) (lf 999895880608120840) (lf 7584210993) (lf 7584210993))) (node (node (lf 8043618171440365453450) (lf 3252619) (lf 13959299142) (lf 8043618171440365453450)) (node (lf 9076653869361316282518) (lf 125357748158536) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14967070931) (lf 98415820718094) (lf 14967070931) (lf 14967070931)) (node (lf 9298276040562678857908) (lf 8191093036038052151308) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 6509813789) (lf 756691608145297438) (lf 9445795929609149972560) (lf 6509813789)) (node (lf 139100905906333) (lf 9150620974244193681436) (lf 139100905906333) (lf 139100905906333)) (node (lf 15101321437) (lf 2023494) (lf 15101321437) (lf 15101321437)) (node (lf 115457138711704186634747966) (lf 8191093037137563779086) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 4764852231) (lf 3244303) (lf 8707800032884510294036) (lf 4764852231)) (node (lf 26941055082509) (lf 1080981567642140758) (lf 26941055082509) (lf 26941055082509)) (node (lf 128657491869834) (lf 8264979113515059462196) (lf 128657491869834) (lf 128657491869834)) (node (lf 13429734148749317144620) (lf 999877188910170120) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 99516339626131) (lf 3178833) (lf 129753378816036) (lf 99516339626131)) (node (lf 8855301943827497320616) (lf 95668786282536) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 16443416725) (lf 135801497583624) (lf 16443416725) (lf 16443416725)) (node (lf 132507192107185) (lf 1153035862406725640) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 4093878285) (lf 3309953) (lf 130856782774366) (lf 4093878285)) (node (lf 16711622825) (lf 138553766936676) (lf 16711622825) (lf 16711622825)) (node (lf 12839492374438441811996) (lf 12013699092) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 8523849851) (lf 8781442889593360089100) (lf 8523849851) (lf 8523849851))) (node (node (lf 15235063971) (lf 810740301231980584) (lf 15235063971) (lf 15235063971)) (node (lf 12953575611) (lf 8855211866882985787432) (lf 12953575611) (lf 12953575611)) (node (lf 1876069) (lf 103366106071100) (lf 1876069) (lf 1876069)) (node (lf 70927023841377) (lf 936826793187917838) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 1269899) (lf 3178785) (lf 738675005982015514) (lf 1269899)) (node (lf 130304812884133) (lf 1144040758518464614) (lf 130304812884133) (lf 130304812884133)) (node (lf 14966972559) (lf 9298122889031309770816) (lf 14966972559) (lf 14966972559)) (node (lf 1135039063399415980) (lf 738675003700232200) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 10268893319) (lf 3539287) (lf 1071946878650204196) (lf 10268893319)) (node (lf 64325255864341) (lf 116559775957036) (lf 64325255864341) (lf 64325255864341)) (node (lf 15101255833) (lf 140749501890568) (lf 15101255833) (lf 15101255833)) (node (lf 111830139851395718072385586) (lf 8117206980551277395980) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 121508719730829) (lf 15301959780) (lf 8707854091473201627184) (lf 121508719730829)) (node (lf 33539064504365) (lf 9298167903037351002136) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332690001951) (lf 1153019920830693396) (lf 53332690001951) (lf 53332690001951)) (node (lf 68727732019293) (lf 8781641047976964751372) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 99517413531813) (lf 1008900883859898412) (lf 99517413531813) (lf 99517413531813)) (node (lf 4362543153) (lf 9150449844055423057960) (lf 4362543153) (lf 4362543153)) (node (lf 61029808365639) (lf 990906279244038224) (lf 61029808365639) (lf 61029808365639)) (node (lf 70926084087873) (lf 9445732842930482954254) (lf 70926084087873) (lf 70926084087873))))) (node (node (node (node (lf 1335429) (lf 141303419248833) (lf 8191093040436098662420) (lf 1335429)) (node (lf 15503532199) (lf 1035930178205564986) (lf 15503532199) (lf 15503532199)) (node (lf 14228717700) (lf 9150368781461153497132) (lf 14228717700) (lf 14228717700)) (node (lf 8120999977) (lf 1153057309192093790) (lf 8120999977) (lf 8120999977))) (node (node (lf 927828394254614662) (lf 3506485) (lf 8707709964190497603610) (lf 927828394254614662)) (node (lf 131404458762415) (lf 86871887822876) (lf 131404458762415) (lf 131404458762415)) (node (lf 14430150867) (lf 8855473106447699329120) (lf 14430150867) (lf 14430150867)) (node (lf 9372026984762366017710) (lf 11811553288) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 85232590831888008332066826) (lf 3260781) (lf 120958090969136) (lf 85232590831888008332066826)) (node (lf 1515687) (lf 131953878499386) (lf 1515687) (lf 1515687)) (node (lf 6376104027) (lf 999897532962947084) (lf 6376104027) (lf 6376104027)) (node (lf 8389566517) (lf 693631313126834188) (lf 8389566517) (lf 8389566517))) (node (node (lf 122606218076303) (lf 810733704162213916) (lf 1153043558988234822) (lf 122606218076303)) (node (lf 103916399599773) (lf 8265006121918684200988) (lf 103916399599773) (lf 103916399599773)) (node (lf 1843297) (lf 1112503468176310308) (lf 1843297) (lf 1843297)) (node (lf 139104664527069) (lf 693632412638461966) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 11074117765) (lf 3227913) (lf 8707655917696434176020) (lf 11074117765)) (node (lf 3288670217) (lf 1035937874786959432) (lf 3288670217) (lf 3288670217)) (node (lf 745551) (lf 9371972904725949218860) (lf 745551) (lf 745551)) (node (lf 16040960235) (lf 999876089398525960) (lf 16040960235) (lf 16040960235))) (node (node (lf 1220629) (lf 3408193) (lf 8707863086577828479002) (lf 1220629)) (node (lf 11216124826914795126824) (lf 92369580261406) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 14295916693) (lf 135799081369608) (lf 14295916693) (lf 14295916693)) (node (lf 8657969261) (lf 990895278289027080) (lf 8657969261) (lf 8657969261))) (node (node (lf 1946378253) (lf 3449251) (lf 15972810822) (lf 1946378253)) (node (lf 8120705081) (lf 139651399532616) (lf 8120705081) (lf 8120705081)) (node (lf 16846119067) (lf 990890333842407438) (lf 16846119067) (lf 16846119067)) (node (lf 974935) (lf 9395814412) (lf 974935) (lf 974935))) (node (node (lf 4362313753) (lf 864777999202385950) (lf 9445732885811436437596) (lf 4362313753)) (node (lf 9298023808194401632412) (lf 9371954882630858309662) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 17248821471) (lf 16577691740) (lf 17248821471) (lf 17248821471)) (node (lf 141304358887615) (lf 9530032142) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 40134926082057) (lf 3178773) (lf 8707854076080038838292) (lf 40134926082057)) (node (lf 59926672416781) (lf 1035951068926492768) (lf 59926672416781) (lf 59926672416781)) (node (lf 7449747535) (lf 8855301945472603127860) (lf 7449747535) (lf 7449747535)) (node (lf 132507057873125) (lf 693635708220506120) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 6641530511650192507012) (lf 3293521) (lf 7674638258362913259556) (lf 6641530511650192507012)) (node (lf 1080969475564863656) (lf 109962437656616) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 12618104422856248672278) (lf 135802302988296) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 141303419347153) (lf 1153042459476590600) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 51129237020685) (lf 10469531676) (lf 140753461313646) (lf 51129237020685)) (node (lf 11585104751533025091634) (lf 139654083887216) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 139103053766813) (lf 1112492471986126868) (lf 139103053766813) (lf 139103053766813)) (node (lf 8255266875) (lf 990868890010042380) (lf 8255266875) (lf 8255266875))) (node (node (lf 55528357437477) (lf 954855489308098600) (lf 55528357437477) (lf 55528357437477)) (node (lf 12819325103) (lf 8264925063722461151272) (lf 12819325103) (lf 12819325103)) (node (lf 15906676963) (lf 135803645329478) (lf 15906676963) (lf 15906676963)) (node (lf 70927023808577) (lf 1071934784022298638) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 1206988891270258698) (lf 3326241) (lf 96767358402586) (lf 1206988891270258698)) (node (lf 1062952877965025444) (lf 1144050654123114616) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 12396716473473078771784) (lf 9150593972437638709312) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 69826572574827) (lf 84667093172232) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10671546503) (lf 3277149) (lf 8707800041680603316260) (lf 10671546503)) (node (lf 93091568007182266614972436) (lf 136350985551916) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 15101239497) (lf 1112470481216372748) (lf 15101239497) (lf 15101239497)) (node (lf 2007251) (lf 9445372553860781031436) (lf 2007251) (lf 2007251))) (node (node (lf 990895282651873420) (lf 16912572540) (lf 8781713125362212110384) (lf 990895282651873420)) (node (lf 68723570860077) (lf 6346436651858344083484) (lf 68723570860077) (lf 68723570860077)) (node (lf 105784551419033653416149022) (lf 12013748250) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 68727329366109) (lf 9445732841830971326476) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 125906229502117) (lf 1035923581135798318) (lf 125906229502117) (lf 125906229502117)) (node (lf 141300197744817) (lf 8486403086197690269736) (lf 141300197744817) (lf 141300197744817)) (node (lf 135255434215590) (lf 1062963873282097232) (lf 135255434215590) (lf 135255434215590)) (node (lf 141304359002361) (lf 84672327663636) (lf 141304359002361) (lf 141304359002361)))))))
set_option maxRecDepth 524288 in
private def p36724 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f9c4f54a1794161f9c50b51f794a224ea53bca7714ca1fa45164a778fce1fd451b4a7181ea0fa40d34a038996039a0d6c3db034d06a60d4832d0359270e03b80731406270a52dc74324e1294e0e488491453251443c41b187d206c2507d003029a410a504c72f0f55270e03b80731385280e92b92589387495c80448ed88a601dc039817b02f20ed42b4472787ae0d9a0d8c07700ea04040d844f9868e1cd41758029003613e21acc35912f513e61d483110626132c3d8866b0cde081a1acc9630e820d644c384f90a0a1c9c2808a050ea6282c18f83530c2a280c50887f70fc618045098693143113e64c3835909f213643a0896308a6113c03b80751386282c50787250ea60c741908353140628243f188ed1431283e4c38a0b09b2009c22984a90e8211540148a0f14521d4c18d831d06a6280c50487f70fc6284c50c87610e261f2434985d494531d0437d87231412285c3f587d7142628641ee87c90d26182450849c3930e142c50286151422270c3108a0e93871d043929263063e1d4a4c3c7410e520d343a943598e82006c1ac87530e4a1c9c21248678d2626321acc96305e613e426c874108a6113c03b8075004e006c18d831d06420d4c3a78359130e142c28280e510ce270c5148a2d130a1c8406380ef14a6286c52d8a3911da28a451684530ad228dc2a5902c94b71cfc1e78a2a94a701dc1b687670eda28dc3eb8a3893871364013845309520c8418e831b0e7e270c07781c514921c840638a5b0e12294c50e876724a629943ec8a6694a71c8439f8a5294b701dc1b68a1d14a70f14515492d907224b437b49c388a6113c03b80751385219e27c84d908a6261c282850b06b20d4c190831d12c60cec3a0844f00ee01d452988671387493c4c587e3132a23b63b092610f95219e18e833b138603bc171873f00ee125c39080c70226219c4348839106623b444c88e723b60bf425a836f06e2168c5fb8a1c94a71cfc5148a2d130a125c39080c701de044c4338869107220cc47688e723b6168c25a498786b20d4c18f831d0e82258c5298501130e296c30a8a711462498c3108a2e94e30c7c53891f724b6498c52f87e314ed498e2e685fea4b7188453787e314b929c63138a710bfe17343108a6aa3ef0c7c8fb81c514bd47de349860094b7289c0e28a3c930f2614927898b130e1fdc3f1898f132a1d843e486930c2a263252cc8bf14a3252444c4a3b86420c7403b8075034d270e190831d00ee01d40dc81a7138528ae19d82e3047608c48fb82fe931320e4451831889f3006c27c85010a16107a27cc74113121d4c1ac8353145613e493b4a2b8e8226243a98353063a258c52984f11456294451d87ef0fee1f8c52c8a5714b61d843e486930c2a2952529c01b083d282650b87ef140526264b187250e5226245048a0f09f2188450249898e4a262427c9262948f00a401087c90f961a6434984e724b5262639287230df61d044b18a5314b2262452887ef0fd61f5c5158a5714b60f7430487c90d2629524c4c72514a607843938a4700521ca400d8209004e143c28580e5131228ec063805f1cc149de5158989038a294293ac2270d2a1802939c7230ea549c61ee876124d21f2a936c077136a27444fe926d144949be1d7817ea4db04741be9080a4d71c2c19b526988a6113c03b80750052008400d859501e6069a933c07700e6009c00d83a701ca05ea932c50f12f5498e00d8420a4c3069c2ca525f8ec21e9c13887aa94c728d43fb8a62a4bb041419b525b84560cda92cc1591e01495e09f81431e1d495603b80731cbe04fc71641b18b2206c2929c2ed0e861db4389525185d60c4218ac2eb0629493e4c589930fde2612926d0cb2246099479d524b84ce44621afc2e506bd49264a788ec855b1d843e442ab85560cac15640dd81ba1092923c92710c9491629a8132861f0bac18747b18f621bec3d6524385da1d9c1b552418e561ebc91fc7090bd92fde176836688271cb43d7440f88260c742074bf397f62fcc3ee8bf6a47b0c74195824ca477134c2b55239816604ca91bc80b07ba1f2a91ac03f242948ce039803d010d245620383ff066d20c64188914811301cc13c803f011148c61a7824f245f0cac205522d807a05cc043522b80821082914c889244f24fc453492b80e60104044488b84d60222128c92b1115092e125831f04a103ce07a80f30b2a114c016522580ea0282911c6110c52279a910c2270b9a17f251fc9dd0c2628fa4fcc9f90c26274a90fc03904ae487603e921b857e48664248945111d485e21c91fea42b01cc0445213909a484649388fea41f177411d81e8a41b00d411d8064a41718fc22b52098dc6124a443c90b110d481e36a863f0ce948161478094a40711cc24852018a76115a8f1c03923c601f6036807ca3ff0144032409580de0252461c943118547f644091fb928a20f28fcc6b10cad47de18c8897129e228a8fac10d039147ce02b8094a3e31b548f7c471092147661f4876123b147b642391eb9286214a8f4c94310d5479e436894510a94796490890b109d478e0f4884b110724dc44151e188e602828efc5dd0cad47761e282e506e60d7a8edc49709bd47663a1858d10061f2a8ebc4750d4947563a2821f066d474e23c80a4a3a34744659861b182547463018609183103e627580f90a35473e19c837107f5) (ReplayFast.packedGroup 6 0x153603b807302f61532062ca07018a267a3aac21312f116263f989788a2f26fc3f989ca85c319ac3d8421385c226e43b08743042616dc2b287c70d26145c4518839037215360d989a28a2f15344c142138ec21d0c3a482130a2e1f1c2de82e10b11145e19687610e861f142e5848b0daa1e9c37f872d09d6145a2c4c3e70dda1b9c33782d484270b844dc87610e8626743e487cb0d261a642b9858912ce0d14476854d04260b9450d81b9137915364ed81b9136d0b864dc876112c61d0c91b8589144a0f744ce85730f921a4c4b388ed068a084c17082e3135e0d1c53742138e72184c4ff8a1f14aa08441e58319115620d447a91db0c52292c27f8a3e81df1d0c0f1835910ce0f74077899d0a8616dc4dc92370f9a1c2c3aa854d144a1a4c50587ad0e2a084c4b3c9831147184c4c64213842626dc41cc6131391084e10989d90c26287a109c0ed068a1ce417283cd042627544f38217063222944558833106a24bc47a922313ba13fc27a89df13c2125c37b85f109c1084e1a2873912ce20e44518319042608444ff4967804e008447286290c2628fc27f84f51496041452a8497096a0cdc0638347142115361ac854d14f60d64312896690cf0d644bf87e912d91eb64f5861314e903be433896506b203bc3d6496793d61f944f440ef81de28944b340ef83c60d640778958818b03144e149738c522902077c3dd133a0d1439c896312fe25ac10882e506fe1d6c1e5835f116220cc45283190c5203bc4b784f512e526e603b80750b1a06a24d7c743004e00843e487cb148e282c2c6925c933b01dc176876d06d9219e4ac886703c60d644ce89790c4a258a4cec01b004e0e941d580df072a0dbc1ee8a2505a2258c2088a3b133a26864dd81b3133d26761a2873905c61c6c1be899d1342265c10883cb01da0c644518839112e0bf44cdc0c70c52269c27f89a490cf0d641ee8867068e102c16887ac91db03bc07689c490cf1eb41ccc07305a20e6414147ad92fe15363f28978873301cc014801b05a219b4104827c83c7078c4ba43799e06299c3ed9271073229820f1c1e311da0d643f887e70fba1eb42a68379143a2a044fe83ad24b515364f589d313d20e661d6866f0f610de61ac87e712fe1eb41ac87f103c623b403b80730052006c3b0839913f60eb439387b124f61eac0c08a210ce21cbc4d7820914d6284c1bc81e11e610e663d683dd0e861d843e481e311da0d643a486930732145439687ab075a27e21ccc7ad07ba1d0c3b087c90d26078c4768359036215341cc872d0f560eb44b2454d87ba1d0c1758347148d0e66013801b01ca0e643d8866f13f10e6603b89f707320eb44fa899b13e226e44f780c90a9a047480447ad86b21fd43ee87f103c623b453b89f3146628e433787610f5a0edc92941e386b2078c9388867135b28e43fa8a6690cf0d640f1886713c628b43f9927914c124f649f893c90cf0d6453b87610fe21fd4519839793b61d0c309861f146228bc1a1c6930b9a17f419587c883c723b41ac81e3135a49f43f38343074e29a44d9434393163c0c5128a0107ba1d0c927834303c60dbc50b886705c61c6c0ee89b305f6184c1cb889714ea288c41c8693079622bc3e4875506bd49f61ac89ad1e06262c92792798e86184c30f8a5f14ba1a4c930c5cd0bf53c0e5408a670fa62992540c7e70fba2a02534c9750fce07044c94a2580ea0b349304a0b8052008434986990455262e4c58a610fce29ea4c5c7e50fe22992433c13b249e078c1298029004e006c10180df142e0f044c5886707ae1d0c3b687c8935b0d6447681e304a600a400d83af0752080c51289ad1317006c01380df1e0649e43ee898b14d2282a93cc995143229a606181dd14d13c0e4d487dd136926b600d802701be1d0c1ee87610f923c0c43386250c2626bc34989ac9e07282c3f88a130d2629be3098a1090cf0774312861314d2030c433898e94d301dc039901d1ffa05347814a258036009c1ac88ed03c60ebc1d480df130627964cc89d706fb030c4e141e384a601dc039802900361c9c4ba87f10fce1f7493c8a2513d627644f687b10ec249ec33587ab0302081c4f2872f1332275c1be81e31e61289612989750fe21f9c3ee92790e4e29bc5118a2507ba29a2537c25312ea1fc43f387dd24f249f453783dd14d225fa798c07700e63cc2534c7430f621d8433587c90d26184c30f8a6894df094c03b80730052006c4da8a8106fa1ec4335820714de077c798d0eb20ea0534798527d930201cc03b818112fe49ee013801b0ec21eac396872f01c949e622a8a7d14f61ec43b0867514931cac3d548ed86b21d2422980270036131c2b5851511da05d40728a49068e10341ee927792ea1f744c04a49a4e22924938898b145a299c0d881b9138d28763f887dd14fa0b444fe48ed86b2131c22985690ad601dc03988ed02f227de1d783b713ed23b61ac8749098e145422985690ad601dc039817911da0ebc1d19271143a29263fa8985147206c40dd89be943b094c014801b04061d2428a873913c629244c58a67143a282c51687190362077406383c5138e3a2c0768a2a862f0bac18b52718fba1f7c51652618d320aaa393c07705da1c9a92dc07314fa27f43378282a4b326bc168899aa4af19ac3d4438b87160ddc4d05253930a07044d149f793e61fd44fb524f93c6)) (q (ReplayFast.packedGroup 6 0xf64164431181be03120d8c7430ec20f743d587a705920ab41d681b08193030c109834f01ba25cc013801b01921d0c3b083dd246e16dc20683a901ce03be062895c8193030c109834f01ba25cc22a8077004e006c3a980c905d61cbc1d489830686490c18880e103ee143433a840f081a1ea4121832f07b61c242ff926d0fb620d2064c97309e601dc03a80270036039c2a685b7035203243ed883301de2742064c07700ea06a45268a15139a0324077454d804e006c4b980e7018a13ca27cc8f512f513ce4d887db13690d0e395834f05d60ea40fd831084270d0c06e80c30ea628d43ed8a3904261cac30b8a2e842747644df87610e861d4c51a8213063a0d543e589850b6e1534311858909fe289a109c753146a084c3118a26842713fc2868985042616dc2c4854c842713fc013845309ea12a428687610e8611543e584f3064a0cac38985cd11421594109434381ba030c22980270fe60d0c3a1876109f2226427f850d09ea12a41cb87cb09e60cac1f489cd11561bf42ff439780ee01cc2db8589072d22ae3a184f913221d8422a87cb09e60c74192832b0e2617344508565036626c2450c7610f5622843d348998e8613e441a821f1131228633a827724be092244cc83514861d0c931861914d920d6521860d14e50e5e062839689e71d843a18455089e13ca1cbc17b13610d0e3f087f301861d4c53f40dd81860d0c06e8753072d0b2610d82c9054d03761a180c3069e25e406e874124e5037606e897a8687030c1a182d3069e1044195824e86870d0c41a487589761c4a434c72b0cd61e9a41ac835018520de1ed8410906b25ec3a9c74109f30d5c93944f38f960df41ccc3e70d410e5e1cb8a6114f21fd4519439794c60e5c3f88a2c872f1fcc3fa8a6086f31cac92b435986560c74127434392ea1fd44b642e18e821d4a0d8c6a10cea044e10f926281bb1fc44ba40c386b20b843fa87dd0fe2037408980c306860de493b835107ba06c41d7840c86f327a453e88a309f6296a0d8c35108a61d0c52d83dd0ec213cc0d887c9082220d42b586d70f4d0d0e1cb883685c3037408980c306b200a400d89e3068621a453387db14c20b84309861f14be29742e6872b0cd617b410183ad07310b860898359018603744f1834310d2299c3ed8a6106a2114c014801b05d61cbc4c184f90752036420783110ad60de4170820690d3296c27d862914790d0e1ac811313c6037441b8a2d0ec21fcc53087430c26187c52f834314b90e5e5198761072d219e18c922710e920de93889ac906728640648a4e86f3094c50e8378874f058479140dd8226030c1ac8a7713163c0c41983a701ba20da115c01b09e613ec20f40dd87ba2674512874306a200a4010801b081a104416883c105d6031408a80dd066e08ac5059260906f26a43f389b2818b03144e143a790660d640898a771e060f743a180c306a2262c03b807500e600a400d817f02f610441d383ab01b6045410181a7106a109420f84fb24d21f2c3e687090dae17b241ac74308a6113c37d87010f96291c2ca48338226114c3d6c4c70ad10e2e41b88a085fb0b8c17e411381861434089835886fb1d0c3b087c683c71d0c3b087c723e21e9a089c11312c507760da896c822718a44b740ef80ee01cc0778f11027e402a077c07700ea06440c48f8681d7252447340c580ee01cc41940c381de26041ac80c30fa625fa061c95910ce078c4b9807700ea257406185b7035206cc4b040c383c6219c4b9895d01d6260c061837d0189030e43380eb1306030c0f18973095613fc3d6805f140a0df44d240eb83c6219c4b980270036037c061886701de078c1ac8027003625cc07084ab09fe13e43d6805f1155030e1ac834510ce078c013801b03ba25cc06180bf01be038408983a9068e13b420683db11d9030e0f1886706b20d140ee897300ee01d44c180c3022603ac0769255035a265a061c1e310ce0d644b9807700ea01cc0618a3b03520f6c2db840d106a0e2c419c151027a0554791438b9336267a061c95d018626320eec35910ce03bc0f18869106622644738967131e1c642558345004e006c4b980e113060e2c0ee498f8fb618944f641dd8e320d144f481dd1426228c2a180c709ea12d424b8a56871712ac013801b01c201dc03a86a903ba16dc0d4838b134126360d989ba87170b8c06382fd06de1c9c1cc838b12c9077625580c505c60df4063899905fa0bfc1b781dd24b2103a4b3c86703c6259c4c689738aca25ca4c6c027003603844d38983140e030c92a498385d60ea41a3872f0625259e3d6835910ce078c2b0897309fe259c451497380ee01cc937496789fe259c31489a492cf13fc2b08027003613e406f837d0c5228123d6c86701de078c1ac807700e6009c00d89ed13be1f6c2b089e9106a13e40bf87ac91eb1f6c4c048ab948a1f6c52048a38c4a25ca433c0ef06b225b441cc7df13011d563a292628b1301dc03980270036038407283b502fd145e039807702f61f7c4ca81bf1369084e03b80750352268c4c281b3137d03be0f183590e8603bc3b082130b1216dc2b289b9246e145c3aa89a3036626123aac7f30372263a2c4c35903c603bc109807700e616243aa898313b60f7441a927b081a05fc1a389e4906b260c013801b075e0ea43d6c99913ae037c1be475586b2078c07786250ea9) (q (ReplayFast.packedGroup 6 0x8fc76349cd8eda0da24e5c087011600fc13f49c9813e006404349c7895615524ddc075138e067c4dd49c78276055c4dd81530a7648e478549c584ba096c7b149c3917a21424e0c4c70ad5264e2218992937f14bc0b985bb247521f6493887c937b223c16049bb82ae050478f49b9928a23ea44dc3f113351bc6453889b06321bc417f49b78082175c21249b5847e01924d9c91f2422154a4d7c65912362514447899a935b16fc2cc49a98a5e16624d3cec71d963b344d2c52f0f7a16ec2cc49a3a252268612e913c933f056c2a9499d8876121a4cdc23f0589265e03b80b32489259e0188966932b0fe4160499382ae01fa4c8c0b30a7604ca4c7c03100f9263624382c51132237a4b3c44112cd262e3a387430b3926162cf856c93031d1c3a1859292ff0c9c38785fc92f701ec423884912862514435883d023e002c03249778062019228bc13f103a02a428b486f924e21ba4b9c6db0d4525c63de859892d70a9c3534969846a487a4b3c8e700f9259622e913a92b3133c07049518f06099c0b1865923ca01fa4a7c659129b202c48048ed85e20bbc01648e7a3ca196246ac23303c922ae018823f24392286415869910492266485889290a71ef4410408d804e00740464839808a134c20f481d80da00dc0a8807a902f16bc243480f806e02048f286569017242c490459b808e108a2cbc59b0896165a3e5c44d08a216523dcc6970d1e115a393c7430f95194e1d087670f5115361ab824e84570bb411544558db2124a1cbc853128620ea1b3c8d508910d8603e833f89020c4642888bd11c108ae1f0836683bb10f424741ad9096047603280f3926e20fa06ec11d12fe03cc06e83af035a103a079c0f301ba0c440ee81ad8456037440281ad0e4d0c461cb822b823a25fc07980dd102e07762a6896081e72284079895d036e0d842db897481e7228406e811d01e606b44bf83af100a103a079c0dd023a25cc4bf40dd92da01dc03a80f30352114c06e844f03ba164c188822b12b10c460e289748427251448d40c98fa203220eec07700ea03cc0d4811d12fe16fc064912681e7037408e80f3224e077410980c9146d084e893811d08a6113c10988a10b3a13dc18842138192273a0eec0f3224e0374229844f0b3222844e389bf0fc62742079c0dd08a6113c07985990e4d03ce4b683110fa2047403b80730e4e25840ee897f0b760f240bd817f0746203c05f80db01b20dbc4b5897b12e225a419f8719239e296417e40dd81ba0474079897912fe200c109912681bb047403b807508aa20044038a3714ca06f406e8a71139d1156893811d019225fa079c0f312d906b62298077089e01d42cc859309ce06b21eac4cb02f10e061ee88090821047608e877508aa114c03b844f00ea25d41c083d50e4e1ee44ac81bb12c228ec1ed854d0812069c1d584e712ca164c40489790cee194c89147b98e4e0e0408e822b08a6113c93483dd0b251c9e03b8075035222aa1eac11d0eea0e5e229895d0ada0d821c0c11d00ea25d43ba845300ee113c4b687ef01e60e5c0e29127104a06a44ac84fd0b25047641c896d0702228408e88ed08a6113c1ea841107ba167439387b90b6e103c4ae84ed24cd1ee60d989588e4f23b422983811142113c08e83d508220f7427b859c87ab0474893834f01850e064768960823b20e408e896c86c301dc03988e71e36056484a411d903a207c40587d111da01dc0398961130225e44bd889911421cec1ea87570e2a16ec3dc894d12a2253c4a489471162259c0bf872712ba25ac1c082e5023a0d824b3c36f0f0e1e14329896507560e544ae896b028623d6172836091db01dc03a81a90b7e20e44b6854d80ee01d42a6483991da449c3ec88391372260241cc83912c123b641c807700ea25842df81a891cf04fc0a18f50915f253c4a6483990720fac03b8073030a0f2445787d1062207740bf817b06de02fc06c80db12d225c419c872105fa29641fd48afa24e1fa40c29265062120e62db883911572584450c07700ea226484b81871fa1226603b8075031206447cd483980ee01d44dc81a90b76449c3ec8980906b14ac0c9811e90670cb420845898152047a2a6c3db08220c840d34517823e13e68f4884689e7231c49b885681e701dc014801b0042113c03a8397035216441f481a701e625d40e28958872f25840de8974862325840dc895883c724fc44d4113929e22ba06eca65038a264a064c4f301920374089848b12dd044e2798113018603243a980dd03c60e5c188850d12dd0e5e03b80750352172c2b281dc862301dc03985b7072e16240c2817b03b9078e229844f12e60d3c169841106220f741ed85cb03c6167427a89a4872f16dc03b807309f214342c4817b072d13e65138a4313821f7c8ec8a44872f16dc2c48397018a268c4cb91d90a2d13ce089801b0866107a0eec1dd12b90c46169840f0f4a1bba0eec1dd12c1078e013801b081e03141d480e68227037427f85610a061cb406180c90ea6044c2e581e309e6172c0f18753004e006c4bd89810fbe25b44b9840f07520c444ae411381ba113c27f85610e5a030c064875308aa16f4089897b12ee18744b744f385a6087e4b6883912f506c610f85fe822719ac3d386ef0dce1c0c3b082cb02261a9a064c97901ba030c22a844f00ea084c06485010e5a15840d884f88593) (ReplayFast.packedGroup 6 0x118c22d8443088223fc8d38f6b12a246ba47fc6eb08fa119c22d8443088223fc77a8fe312a23f9a47fc47d08b6119c1f8846508b227b423e845b0dd6119c52083f108ca110421f825d12e206140cf817f137a1e0c32c89191236247c4908943128a249c485886b10f222dc47f884f138e28da4decdf91bea3da451a90ac92e311f422d86eb04ba0fc4159828312e216fc20787b118661dec3c191ac92e30acc22d8465137e11645008283054a097452083f1147605fc29d8971137929060ab815b1ed128ee5c78b7b172210240dd835116cd26fe2218441235625447b746eb88fa118c22d91450b6e1baa4c9c1411e411bae23e89bf0dd6116c2338fc08dd7118c22d91450dd6261622d91468dd714bc4c980730566103c22d8459088209741f88a3b0cb2246448d8943128a21ac43c888f130a06140cf86eb245a290a375c45b07e201cc1598459165a1bac5208173174615ac51ec4570e5a191c3d44985930a28f251dc45b0ef6452a4c9c46708b6110451d8a451dea3f9c7f5825f0ef6239c4c94a3b88c6116c2208f6b236646bc12f877b11ce28ea522c46508ce116c22c852f07e226f44f6cdfd1c023db412d8993109e242c44982c1051228040c2819f146a42c24dec3f108ca119c22d844104ba26f40c2819f13da1dec32c89191236247c4908943128a249c485886b111e22dc4278993058a0b0468c8f21028228fe108846508ce110c21f838f07220b9419d83cb023e02b450249ed9ee2382c7038a35216926f612e83f10566119422d8459088228042cc828913da1dec32c891b128a26f24f6c40f13da46e251cc44300fd26fe23e845b137e451a51ac14107e2110c21f825b1326213c42388491216250c4a2889310d621e416082c5023e04840e38211079602b41a08a05863248a414b49bf88fa1194233846308b61164220825d140a196448c891f1286249c43588b7147201cc51a8d3d1a763f947f4852f134a0fc40c289bf1f22054c2c4838f1f420d740b681370ada02ec3ca89ba946b28d4220825d0cb2247c49388b71236251444788791232250c435846508b6116451f89a5030a067c4df8a4194860fc45204a438282054c8034a41838e2904803810d1d0129062c4902a947f0fc422c8443087e0b0416282891daa08cc880803f147a06140cf90b3028227fc08f8391038e416405382f3020e05cc06f4a3d80e6028a51dc46308b6264c7b54a3988fa09742208a050cb22484485884f08b6264c7a04a37888610fc4c98f210282162408f8391038e3c3405382f3020e038a502c77508fa281451ac45b08c64512519c425123628c62eb865688fb11f48944a2f8f821c4a516c551144f26e446c49a19236251446c498585120b0223ec9a108fa2612512c83d10c32514430406b80d60004034432d865a102223ec47d0b86274423e4a23907e24dc4484a1b943615a2510c4d10982269a3d6c7750f59287e22c8454943b213443e81ce9437134450cc4c11375285e277848e942b1b643de848d09de164a509c82710420d4c2044863926e218a487c74d127a243a478c93f11e128462778594941716e4503c775140b14bc3d6436985da0da223ec47d226d27fe086858913f3071c4d6c86b128621da23ec9a108fa26164c2913c9347242c449899a930b1e0c89c487f8f7a26b223ec47d12c921962e2856c89e3238424fc8bd10fd11f64c2845f08c226843ba84590a5e11f47ee8fdf0ef63f842dd89a50f7a15b42b4859302da04040d383db13f111f622f898513421dd423e8185034a067c432852f00e60acc22c89a3093e37c46f990ab07e20504278905102e615bc26a84c3137513c62c4886b128621dc0e3810d1d99127e29785bb0f7a15a42c98747093e13c4264882508120c6c4ddc457134f191c3228712934714bc8d290a90b760fc40a0856d02e6413c2c4886b128621dc0e3810d1d9511f64d08775130a268c23e88658ef644f223ec4591376116422f845d134e14bc03991a50b760fc42b68569027605cc0b684ab209e42a408680a9006603344318865126e249c448887b10820b040e7828908fa02940248062930b26842218441130a27fc89c8951227926d621d89b4940301d405149ff9ec61e0c7af49fb87e2072a4e2c019004a27124fcc4f1104927161418206937726948a04985938a26144dd8f5d13260fc4427890b11260b144e7c23f1d8526ee4e2845d1ec20fc44c9884f1216224c4e782c4930b44dc4e282b308b2118422f89bb13f63f747b191a107e2264c424894510f226144fc85b313fb06140e549fb88c214bc4d087750ef626147f085bb0f59261623089bb08be14bc4e289a10eea116403a89fb07e2264c427884912162514449887905820a244c280a293f714bc7b38f650b7626942b68569033e0f524c2c185033e072c2cf898507aa15a24ddc9bb02ae3bca4fcc9a513ef103c4fac28315e527ce2078283171d27c64f7918f08d2462a4f7c45f08ba46724f6c69913d70a0c61749a1934244a24f4c0a90195279e8fd891a93cb154c2cf81dc93c71f142cc49e18d22115a4efc7bd0d45277636c89db85062e4a3b3c76706d126864d083f1088244f432c891b128a223c162823f1d4522d64478945116927665f8837117d9275e48d865893ab0d4420449d38b46154a183c30701c91626221843f0b11274622c81dc939f)))) (q (q (ReplayFast.packedGroup 6 0x682400c0731395068609d82b30342200445b892f02a6056c9198f92925f055c0ad8ef6916f04ec03a88b71396243e0ab814102b63c8a45bc53b033e01d409981350b32278c17889cc900304ec40088b7121e056c7f7490f80e6067c4e448b78282056c85d480182ae056c7bb41a1827614bc2b6856b03421cb450a87a90f82285c2c941a18a5e04ec0ab814102a620046a28efd1f4e3e6403980b3248a04dc0d08766900314bc03a88b7100248b40cf900e916f01d47948f15033e48e244dc77d135d16d6220843f0f0624ba213c77d16610de61bc84590dd616d444d82b3081e109c1f8889b0f624574598877d229d109e22c82b30dd616d41bc889b0f62103c1f884591136109c22ac77b1661109e1f8915307ab1e0c598437986f21bac2dc852f07aa01cc2da845908aa124c21387b90b2622dc0b6856b147a15b245bc1010e8e1bac22c83f10566103c23e8467034e0c747e5848f09de15a493988088de31c2432385ff0d4d109e03987b90b310de637585b90a5e0f5403985b5056611649168493091e1b642078427030a067c1bc83f108ae1ee4323859309de15a43d487230de220265998b290fba2cba378d0c71dd227fc836437988b216d41ea80730a5e1bac2dc849305661b64247844104ba0fc44f091e10032009490a84570f72191c2c9827f09de15a43ba87a906f219643978209123608b44a2888f0589109e05186990b310f562da86eb08fa119c22c83d50de2109c77d8fed04b628e442888bd12061a3444d8ffa8d1b10fc3be85838b62154a213c6f107aa16d41f885830dd611f41598427033e05fc4ee89f2884f0acc22c88b7081e1a34213807513d62784051468d85661a32378c3d50b060acc22c86eb0b6a115420783f1056627d222ac5b908a9160e12d8f4687ab16d4375847d08ca119c159825d07e20f542c18809121e1bc24d7c5b11901243e37585b508b2226e2e08454901306141f8825d0566067c0bf89dd081e1ec45d1877b0f06385c7bc8e13146a42f22c1c3f104ba119c15984590b0620242e086f090131154378c40f0f6220243bd87831fe1160e1f8825d056611642de868c884f14ec2c1817f173a2e84213848b17351a3644d840f0d1a14ec0bf8aaa8d1b1bc42cc43d584ba16d4375847d08ca119c220852f0b72243c0c283d5135e1a3432c89211216213c51c8eee8d1b11643ba877b1a8e353477f8d491a9628d47d4807714350f5648786eb0b7214bc1f8825d0b6a0acc22c8075033e26bc20789eb07aa0a0c22b86470d1a1ea41bc8c2d0e4630ac3028c3087ab14bc1ea49af8b72287a487c6eb0b7214bc1f885b5056611644d28599081e25b43dc8b2c8de301d437848b78b82226e3de86d90b3214ec0bf89da90130a0c61946f185061ee461745b58dd611f4232889b0b6a456c2338465030a1bc475647ad991231dc245842718e91e063c191508de311643788a41138d1bc61f8825d0882196448d891f128a249c43c888f116e071c4e282c5071e0e44088810d0de116d644d81850dd611f423284670a5e16e43d685b51ff20fc412e8e5b08821e047cc89ff021a3e9c0e3816d10f215b44a2877513ad1e060b9923a8b6b11f4375889b0f5a01cc0c28465033e48b42da90c520d60fc44ff8ee68b6b1bac23e889b0f5a01cc916819f030a1194231845b088209742da8a330cb224644a1886b1d12162473945b587e2097422089af07e216e429787750ef61e042b485b5219227fc83745b587e216e422c848f092614bc2a1850709de14142c9880916522a4459785b502221ce448747ad8b7214bc23284670882279477e8ff904be28e4427890b12421eb432c49e58b7214bc0c2846508ce067c4f28e211f02389451a90c493cb0974232844107aa1dd432c8a371232246c48f8d291e52250c4a2892707e221ac44788b7138a28fc16243d58ad20f542b6489b8dd611f423284670882282c44d89e51ff23fbc1f8825d0f0628424f2c07308ca116421f809f01460064144921504a628ec8e089c5111e251447d89e508b21df48e68a418b82077251dd21504a611044e885c1138e196448d8945111e27124e3c77b0f0647124e2c3f10581226e505847d08ca119c221844111363bf47fc89511fdd226e23e84650886271c505847d08ca271412e84411135271612e845900ea1194159844308821e0c7bb8edd07e201fc427890b1242224c32b82c1058a175c144822d046602944e2910894171bac23e846508ce11642208a3b10023fe41f8825d1416284632c891b128a223c4cd8e5a900301cc297898b0b721664249848f014628441f3856910020ab251dc47d08ca110c51d89c79f023b9c1f8825b138d28ee23e846508820974519889b8cb2246c4a2888f146e226c7214a3788821964490890b109e28e2519ca0b0dd527b63e08592912b22f444a4971803225c24e3c07f1367268c42749858b6e48ea497c9b30cb123fe11f92168dd711f422d86eb225520fe49786f68dd711f44c288ff0dd620fc23e49bf807a059405980e6937b05040ad90ac8de30f2c10882e3021608cc378893f11120a5a41fc25d08b611044df845b0f063b3c02883f104ba08fc21c82c51122010449b89bd107e414c034c10d00d126fe32c891b128a223c1f8899b1d4926f61f8825d088208fc162888f128a133c5194971804a080a47fc6eb08fa) (ReplayFast.packedGroup 6 0x28ce00a88a6945314940548122943f17cc2174a17885e1a2449488c88def1bdc459835e93df02cc09949e3806201ea4e8c04509a610924e6c2a12449272e0258092934b097c4c749578542252623c8a00928b012c04a49438166038249fc76d07c60da249bc28f142924d60c988351267002c04942158056037a107c215041e0afa378c7030de1145e0388516901f01b440740f98e8e03e2498c45b13a1249622d89cc9243116c4e5447d84ba11f2221c4790885245e23a89e2906b01c441a488b80e6222a26fc73f09bd244e39f91da8e9b1ce43a644e18e7e13823dbc73b0f6d10c620a8430824701c4091412180e20482215c415085510be20a842e823f01c408f409780de025a180c2e306010bee17182fa85ff0b8c17f409180de0242049c06f012510b620a842c92230f148e7407b80da01ea03fc06d00fd020603680808ecf0bb43b348cf919e2482214c4770851233e22d89ee918311d44d248b3918222ca45ec93f119d229649f88a4917722f445d4873917a21ca42ec8bd10b922a64a288a8802f251400b4881928a2202474c91111d120fe4a4883e91632524458490b9216255a45cc90b1171241649b8912918f24dc46348a79286229a416c9431059238e4a1892491a7250c48246f7926a1bda468c9330ded233e49886f68c7b245c31e449d91c61272224c8d30891233646884489153233c22448a7919a112218cc8a9063122964538318905f229418c4017905e005a416c82d002d2856233806f23e506c63a281b0855b1d0c1564a118e8a49d2505c077248927fe3a29220826b01dc09a413180ee04c209bc077026d04e603b8138813b01d404e49f780ea474a052c07501491f1e3a187c686db0bb41b6436b85da0daa3e7c7430f9d1f263a187c8826701dc099408b80e6022a042c07301091f363a187cc817b0bc405e431385d60c4a2ffc7450bfd17ee3a285fa8bfb1d142fe46018e8a18020ecc2ef03b1027e03a809e92ff01d48f0408780e6021a275c74709d5028623c80a08e0f1c1c4bf40c38fa2030a493c07324592426493890893eb011c26889f38bd61092497c533125d27c6225856a93d70a6419b4929921624a24f2c4c70849278623c82a10d41274603689d093bb175c32e462b8be618aa4edc319114e24fc444829493a300c44e849d780c6211645e884493a3272c46c884900f5273621a8482939710dc24149c984ca43324e3c72b0f5126ce2638047083d266e2e3849293271e0c2a9499180a225da106c5bf10510816106801f0409028603a805b054602824bdc199066d24be2988712924327c42318465236121ae435894310ee072a48dc94d0cb523ee0bf8aa2916f055c4c948ad86322304456486d928a21b244dc34f0811224e51488fa8107224c22d80830d86451a449c083226e1b2489e442980ea14ec0cf84289003200478e81431eb5200609f8159213911f612f8f3c8107020c23e880108c644ba438c83d1093251442448018dd616f4400485183f2092a400c9d10dd51eb64248945107a13b23c0c5bd09191a36023842089db00c447f445580ee2642214c1330046027a1eac76b0e4d0de63c18658834300c411f807d24320b12051c03112f5020e05181a108fa118c15980830276055c0ad88011ee5020e05181a10dd611f42328463056611641f8842906f2471c8dd880107aa11542e4840f0f6247243be87ad186613b427a8083083d11561298255246a44321ead1bb09261b6420787b1113647221bcc6eb08fa118c23281a101460acc12e83790b3e16d42e4840f0f6211521bcc2b306f2103c3d883f107aa11561f88455237d0de622c849304ba0fc422086d90f02196448d8945111e0de2214c47d08c61bac0d080a3085221c47bd91bb04b628e442888bd12061a342e491c890e3167c220825d0b6a3dcc51c884f1216248432c877b0b9246fa214c47d034226cc23e846308ca068405186eb08521164220825d09261b64438890b124219643bd8783237d21c6427890114723dcc3468f7e88871efc15286a28853110c22091bd238e25447be40a383421bac23e846708c6028c09d88711a82055c0a081531df23e8c7ca8073085121c623e84630dd60684051813b056601d440081570282054c68f8f251e2210a629a80b3026e04cc1f085c30ece15b2051c6eb0b861bac0d0847d08ca119c2318459088222dc0518ff304ba0fc424986d91fee1dec32c891b128a223c4cd8e5682030cb408c40a388fa118c23384650dd6068445b82b308b224bc400817302da124c36c840f014606140809065217e0fc44ff8ee08203061436c807508c60acc1f8810123c221c402d805903560c74127823f15b904061f882a50d2a06ac080842890e3224c48588711cde16247424429965610a459340a38566116424986d9081e123c03a80a30d2a0fc45648b29165606ec2148a9109f62c9a497c47d0dd606844d9846308ce11944e388b6912709741f884411242224c32c877b125d26ce1f884631ef63b8412d89b31471271e1f882b308b2097424986d913ed24be4cd8ee4916f0acc22c8ff5238e01d41f8825d116e3df4916848f20ce10cc4978185138e43040b689ca938f27fc771492f80ea028c04f8ee30512012408680330582288c03148b784ba0fc451c884f1216224c1bcc99b1dc50686375847d08ca119c22c83790b7a)) (q (ReplayFast.packedGroup 6 0x116c96389309b674b2c6d984331e7a133c8958ea1225200c4212845b213e48e4425885711b601ec240813b027e16a40db89cb21023ef495c912ea13f01440188931124a04ec09f88db01e63f94031810701c202cc84f85e920e94b2e21992caa5bb014469dc0311a754b2e9658f3ca5af1e642b452cb9d4244ac96b92cb109644a491cc45b24714b5e894912b259a409a7c3c45b00624b5c7c392dca5c3231c46d4e138c7e1b5c15084790142384c33a52df862201ea91cc05101e6231c91c52dd80a220f44629238a5a7289c2ab52cf88ee1652963c05100f6211c42588c301e648e6217860f132136ce219912b259e36cc9698f3c9b671b046d98f3ca45b38044d34db3899e09948668db31b624b1c09d813f02b2420489680b3247248b2969d2d322514b6e01892d98cae479403e52d78062249496ac31100f94b4e360892511b221244c78ea0a5a3149445452cfa2561b049678f091eb238dc966c03300a2249496688daa59f409c0a892c6a59b03cc7e852cb9e7a207481352c9806e01f2963cf3d1d4224c4894488da3d62232962c5bb0ad94b0e2358191012d4b068f592a4a57f14ec0d752bd923a248c0798883112a07a4162800d037e018295dc63f0d454ae60cf8454937f01044df52b78a1a27028fec23b23f94ad60f4800d00c9385e70b857ea567041c07251fd806a17747f291fd03d14ac626780e4a55f08b416c52ad8346027a955c00b00c14aa62e68712a54f14e429b928aa54b015c2338092919b231c4664a4b8ca2154a429c6db10a526162978173130926fe05989bf14960212951c28f012d4a8609b8ff1026548162369204a53f05b4043529d851e285494dc857118e287a94cc7790b62155a94ad29501994a5e2b6856b0e5a1d8c38952958016018a949c0a924890f8e3b683e30f914a461f08136a51f09cc90a528d832216948e2525d8a7e14f4945486780e6067c29d809f1402115c011829d24ba04e20cbc867032d4a2e2ef85e50e254a1e028803308724a1a944d21108914a1e7e892859076230c50f528394fe3fec940c85d120549fe494885aa4fb012c863527b8066012c7e8883d107621b48f590c6a4f3119c93bc187139549d62db8568a3f318cc8fc52739092207245ecac9117949c639585eca4df11a445349eb813e27ac912526d89521c4a151c2a3054a0cda934c52f24cf16dc2b552658346069419b49eb87ca27aa53fc5a514fd498e1449224a4c305a40598136a4bf115c09b925d8ede0da292dc52f0ad1496641e884913c513a627484a8a4af14bc22b41f583ea00b292ac23b00d5494e18e81aaa49f075419b5245831214ac08f52438b8a15a269dc1511a763f42183c117060d48ee02c805b066d48e6023853f0a7a28dc212497b833a25ea7f9c0b31fe627ba468c8e911a148de79884569fe704dc0ce8ff2a45b132c02289c10a1a0382914c9d10bc627d449784cb00ea11dc2db84570ad21d8c51b80b51ff1489e49f859ca4470114910c4cf083d487645688f709be244c2908550a3f726b40e451f38a4a061c533811ea3c3009410451db934e29728e9c117022a0cda8e7c251052947167fd91b38392432643e8858928705a44a14ffb88d63fea863c1870b12024a862c0a901993fee0c880929ff3138c2544ff780ae119c0c3813f0f3f024c8f6807a89ab1e7c26a856e9feb18fc52ec07714b93fce3b3856e9fe30f843b34feb9c021c4a593c5e9164d3f9e2f489d09fcb08ec90b4fe38096018a7e8c10d00c53ea621784f301253e9e2d1854e9f4709e401f80849f4309cc0454f9ba48e21327cac25700f9273623c89cc9f2311942f9842a9f0f212403e4f318c863c5632087129e071dd428e85549df31ccc18b4ef5885e0a242f786a09c4b20c43174e21925e1c4c32184569c2f22a44834e138eaa1a824acc04512b1381e521839700c131d62358c749c0302d42544dfd8bd21a32074c42f09e62852071c0e9003a038a6fcc257046637d64c7887112ed353600691e29a97177c2f28419125e15bc33284569a8f095c694cd2909d931de0c2814514c9275e63b807a9197275c4654d3d89da34ee438807a964f18fc1368b269a5321c44c74c77909603cc0314c758326024a618c0470bd2279245ec421083e115c2ef85e5094214e4389463d917a18f2616d1ed142930ae3cc867297e32154424807e974709cc4954ba1908e02025cec0470bd210925cdd1ed01012e4641588290ec21f3a5c7c7ff0f55287e2328a1e96f7133c2124b678eea1552595c63f164f1b5c33a4a4388da290a564c6430c822a0625e84cd0e25048e292812294ff147c2a84a7d938601ea53dc5e50cf21cb42124a79918a212403d4a778e5a1eaa53ac8c3107529ce33c8567084929c601e80e694df00fc13580848947128c05e4a6d8f7a164a535c0a90292047a534d1eb0125299e437885901252996054811e94c701044f24a618ef2297e363865c94bb11d49004a5b8512025252bc7310bd9295601d81ef01a6175c527c4ab084929363bc86c70cb1292e070873303fe0d2c9284a4785562a92522c041010d290e0259204917f186430d8064916322c445f4a418a4a04824aac4c50e2522ce4598954947f057c01b8080947b01142124a3b8cb228e62238552946f178c2f58712893b12b426d80ab093928ce8f485251466047a51ac8a512a5) (q (ReplayFast.packedGroup 6 0x515e93988d8a4b300c4025925900c930a636b8c28a8ab10e49a3545387b61032a28c34d06253bd62338ef4a89f09dc33c544d8dc21e6c33b544b81e6018294dc7a50ced25d64ba802c82030d44080490d80ae4a6a42ec85d121951261d5840ea88f24949a388d6a88b025c44682c0a887056403f5329a6522492a20c177284550fe0b68084a87b096c0b1807e9f2b00e47ca540988c2012c11f9408a8771e8c389543985fa1c8438f8554a76f01349db543782ca48caa1ac25527d150ce521828f285d4e7e235939ea86308fc161542f911a0afaa11c03f284550b64d39334a85710ec24154298b5e1212a13c03f04ea4852a12c19d0166497aa11c275010947d60aa91f4a8432114243540b80a210dca058920a83f06149f3468b8d160252a0ec057143d289e513855280a7014c0c58092a5f74bec031541b80320212a0cc3eb03951a2e42d89290d153f9601a8fe4a82f11949ee54158b9a17eaa09c067144a032a53aca7500cd504621d940ca81f0be458d540d88c2012c241940b908a0192a04c43b090621144bb5407886e24844228990a50b014421c9285242d50161a4830ea807056c4fd54018616080a9ffc16725714ff6909807ea7f74d149a153f98b424fde22e8484a7eb1e0c31988e6a7e7064461353f1831e272a9f7c45f0d5e12129f6c6cf090d4d1e23393468bcf179c2f0892e9deb015c8f588c31dea02529f5c27b01154fa61f882c4a74f16f49d353e78a4a050c08f53e582b6169428f8992a7c7055c04052f5830a4bd29f0c65f0cce2f5a9a3c8c323d6015c9a3809309b24d729efc5c309194f76028842ea7b71dd432a53d98b72123a9ebc25f00f934f60ac8d3ca7ab172424a53d382b229f62a98a7d12054f4605d84a8a79f170436f848c89f313e403d53cd8f3619ea9e5c52f0b764b5a9aac1590deb4d5403f44b98d9e22aa259c4b90dea12ca9e4c0f112254f1e19e874ca78b00dc03d831126f145861fa9160a62305b498853c38662093a9e0c46f09d54efe0258d3aa77b052c49a53bb808210929dcc04b08c24bfe97f806281f303e428853b7809e26229dac465085912d624b84b4a767237424053b187b606ac190840ca2c30fe48b053af867e01ea9d6c84500d54eae1a8840ca7531b2c24351e1803247829d3c46f091d0bfe8fb82fea74b00ac10453a388ce4d1a9d0c46109014e7e0c989caa73b0984040539b82ea038a9ccc7190e9915862b0872d0f4d4e5e2c6939587d21f329c9c1770109229639c834501da229264bca371867011c2124c2384ce308a601cc971806182c5ff4c2984da4ce2613c04b25f60192501c2eb05e2280a612c25b2496448a611c26121ad30866108c33184a0dc46144c219842309c1bd8c2298430dd41c28c20a723097412c90cca71f118404a4a7185d60bc4538538d8f3a15c249ad1e923d611ac49a486f90de23729c5c84911b2120a9c4c23505f207ba9c3c6d326714e1602580571c714e0e07e802ca703114422587450e861a9a048c04b01214dfe2308482a6fb08fc11a8e98a6f711443698672928f044c4a34c978c4a183c64b46238c1a188c3138c12a6f3116c241537788a2112c9bac7450e861a729b9c05700963ac29b8c04b00c94dbe0a5807ea6db10ec025933aa6d7010c06f445388a60ca49b4c05d11d920d68f38834a6cf1b3c492536588e21b6424653638c66117c45353618d9212129afc64d114d29a60258a69108d25ce3de8972a6bb06142ca535b9266047a9acc14d0a4a047a9abc15f26864d569098550a6a7147c22e88a8a6a3015c217527b827a49ea9a7c13f04be01fa9a6c473091d4d2e3da8580a69305dc137808a91cf239c040534780ae10b2535c52514d54d161888484860b0c1406f5343806e057c03d527d80a210b242fc10d027a02a4066885f23d647a493e53418436092209ac53b0269088601688ed04420cda3b2c7630eca115a0c6c3d30f6d009600c8025041504260c6810903914b6601c85dd25b11d5e3ab87b6a67f1ee43e44c939926300c5ff860517f9324e649861f0c263242649cc970c12324a99ec6c912414cee230848325da025299cc63f0ced4cde3b0872693a7147c4e953358a5e4cce23a8456a66324bc3c68568a65f00e4132807ca65b287c000807aa657117c35a8482919b10544665329a5da2852993c5f32645475e3de91d6a64b014450f86b526414c8e316883111914c869708920a63f056496f9238a63b0fa43e7531b8b8a4b5a98cc7750ad14c5e2b585710a3a1dd445389190cb1222e01f888aa62b11343e5c7cb0b260fa43e45291a52227ba989c56b017613d425453118a6a15aa987c4510ad54c3602c8914a61716ec5365309807a05cc0424fd180663f424aac4d712a94c1e29d816513dd4c16981831124714c0e018930182b201ea97fc84509014bf629a813694db11d453652fb94d220ea224c44925f348442a74f158cf619d43b18f14a5ef099489852f585122802979c18511814bc6321864125df134443a52ed90ba2382975c8d723d6272a6d9d1291b663a82974c187012548e62d784809b6748e48958db322322e8c973d13125cb1b0497148cd943e18cc46652e3806a3f944928845908a2382965c8ef09bd48e66d9804124714b1e3de8596a473446444590cc9b6710cc8958db3005e011479e8ea12252427c0a89026a13f) (ReplayFast.packedGroup 6 0x68aa4bc5a5292d14b62968a64ab3314eca7e559782d24ae29c6c17527190c1e0218306ab2b08fc94244f9827e13e4ac5559387f2073aac8c1d70059563e2d583f903994b1e17580e48c7716fc96345298c7614a4453558d8a6a04e2ac5c13f24894d7e9af8552a437486c9eb5589833e05e2ac3c25721e956162d98486ab07095c86b5581929a1972abfc9a108fd55f63a387430b2d55ee12e87830cb955e64c18208aaef17cc31655758f06053c2a949e99342197228cc7410a312276128889c8283050408682f913d155ce319926e93f306244fc9292aae3054c066556f8c661194453556d8c661194454551d861605c401f80e301ce041c015806b045a5472ab1c3dd0f9912fe25f9562aad7132c9cd4a5f8ef6297aab4c2890d3d559e3ca942caacb115c3b7836aaac702d47fc55618d9209749f4555f83ae1752aaec4e314d9551601f9544aa9701c4aa552c58a5e4b12aadc6330cb155663198eacaaaf09743c18a3b82b628eaaaac1730add554e9498ee0aaa301c4a7752b38392029c959554f925a24e2aa6c7b30d4d552e2929362aa930f6c1d58408aa8f0bac1778208aa8b09d4a9f554380064f9aaa0c17704fd08363de820ca9431ad4a50553f82e20212a9ec61f16b554ee18580e4932b1b444ca553982ce04da4e2c25d138954c60c49530a3ef47dc9e3553788ba16a423f553587be0aa2a99c02b04054e6e185939aaa6305044fd437984ba0de2a6ec477033e537409c4a65827a2992a94c5252a5154be36383f92a2e2982a96c1cf1126155a45dc8bb124554ae443948b81e6522aa94c1430aa1549e15281a513ed54961fc85ab0395548e0b785c527195486038852528524d8c46b551f8b6e14bc0bb856aaa3b09d4a00551b8a6a15baa8cc16b04fd15fe0c4852b0afd545ea8b82c4929f4f943c1894eaa2f084c4474c8b8f6a322aa8ac0b302ca03829b5c0b302ce4daa70bc51f0b4a385aa76c07129d9535629d94d4a52f4a5c22b551387b61022a88c1650f0d543e1fc82c4aa1b13242b587a3125d13262b68571099224baa12c5352849498629a9260aa1716c4a84c3f50395541e14e8a0107b60b6a100c151027e056480441f5840207d2a82c2eb05de082aa81c26121a154060c194d502fd4ab602c92aca9ff14940a68552a9fb067c4fb8023027153ee228867693d7016c4f552d5853a28022c6c5a10b5a3b920d1d2d5090504162c685910a2902c602c81a309ce02c408a8104a9f309c494d54f782b229faa7ac67308a215a2a79c45f0d6a11faa78ce6b1d024a4c76854ef88ba53b629588a6a9d7081401282cb244953a60868fd10016032a090c52b03120482a73c2eb05da0f02a72c2f105da04da07dc0fb01ea4daaa71c5a90b6646faa70c5a70901537e23b819f013d5376011809ea9b716f42cc54d98166059c021830b01cd4fde2d493f6a9af114433c542580ea265c0b49424a9ab02cc09c54d3889a19e2a2bd457090d53463999250a4c70124931494184a22502a67c3bb024e0f0aa66c79b266d532e16c82db069e0932a64c5f30d661ed465a54c7862250a29fac26727e94e2601d9388a18f04f486351f3828647ca519c07114654fce23593f2a13f00c484f532588764c9296cc26525b126fe4df93ba90cf11dc433449d882a12724a8c06d12a1235601a88d4a8131b3ca0453e380624f8a42fc03310bd4dbe133936e984b0dbc6124c0384be492a311c6231805272613389c888a70c9c2294f8788723e1aa62c3db2755518619e9460a6a3119c9a853cf88de4f3a7fcc5371ff128a60a48a28a98711dc0d283e701495306020841e96cb2d8c59987e916c952fe07a81aea97b11bc904534b8f4a52c2341c6830b010c162d1934a85cb1c9c3514117822e0c12091c2e905ca048a1ccc3990d3950060219400a9771184a4e54b9821a032a4cbc169132d235617382e311a952de299928aa96b116c21b93dca967170c9a652758a5e49d2a58c53502de15baa57c27b242952b62d294ab8a3e4d5aa54c90313864d0aa53c5b9092552963718490a53b015c94e54a3a8520c44a2154a18be62d622c4c13d0b11527ea38886f25255276360848286bf0d7c2c0549b88ba1684240547188ba51c2a4cc04b1ff5525e28f8552a92b170c2495293827a4a4aa49c2790cf152460b292b8a18b04f4862548f887a48aaa46c9b9042615442238656a9170184a44c00d03d1521e4418890a90b13042ac89baa907117c3578482a55f0a249574b398be62ce2a40c6dd23dd51fe01884ed10e24f5aa3ec4150a3e118c453547b8d421a7c1f486470b1a1c9a466c439119951e62eb841c96f701145bd547794ee19caa3ac43d15bd4ece2a8845d24224eca45ec8bd083d51ce11d843b006a5032975c46125d648e2a38c5a9090151be02084c7083d51b62309238a8d711ac0495469807a0212a33c46f092549be28f926ea38b10d450f490f8872287a459c6330d56195a3aec6c112491a9612b8080879f06448e2435f879e1d741af88b30f6d1a7e352844d0d3d1e1e05981308eb71d6c3c34801921e2002a32c3452731251e8f2807e8f0b1c7c3ad8785128e0d7aa31c71f05f9518638d82faa8bf1cbc92852f7a19a4bdc79e4fa580ee01d47cb81451f49517613290d0a78f1c6c9e348f58eb623d2a2dc3e70f9951662308a6994d2278a345c46d0d15))))) (q (q (q (ReplayFast.packedGroup 6 0x18cc355892f1092084c32a807b0eea04ec263856ea5a7011c4f252cf8af64a1c8298ff991a2572c98147cb889a16dc27187ca8ec714ec0cf92ce8af714a4a5b93251c5a10d49698e41086a1ad40238cbb1c5a32fc03a857b29e654dc2cf85b30b5e38fc7228e3d08ee14bc26389c108ae109493a879d0ec605e451b8f9181763fe22bdc6330be6119420a88d911be235c436892911861a1c50f8f910f66002426c956d0a3a15ec71f84770b2616742db8185033e38f45358e2ea5a732ec65f826d0bd22e7425584c7159238f433c81550b5e4b4a98cc9f5008e10942eb85e30caa24bc98c54b7a64a57629edc5af27f54f2e3ba8556a5a753cc3ba92d2997317143cc94f525e219ca294c5291972406c9438e92997b175c9ed4cb9886a4c94718962b1cc130ee26385c50dc21e6498d94f5146b14c4a5b490f898e4c6a483c84711862346028890e91770624949852b120d1d2e0a982f904c61dec45d4529ac723a942948e3300725754afc45299d4a28d4232867d2c3638b426385f30d6a10d429487a5296249d47178e3f027a16a4b14874b11ae30ea294ce2d007638dc17c85288e97589c228931a8a53054c26384350cfa01d49e588d911be235c430886d1252242c4618a1f1f22002c26c80d30a5238fc23b852f0b6e49d422b931b0f1a1f2a294c43511863e4424b8a1f00121ad42f98cbd1972150c23284150b524a4c2948e2f0a6a4c6c72283f50f6a1ff4343874b0c72234425853cb8d6a53cca9b85b31c7e4f2c722561b9d4a576623286b5086a120c46c88492bb157e6b21807aaaa757e42b84a35946a38cc232955304ca1abcb1255539ce23b6c2d786b527f528d651a8e32a62f49d47fc8790946b119451a84c7262e39c440e8847109247a446c86b91dd2548c3ce8e8724ea554a98bc4c7007201b423284150c661abc132964502764c5c2cf961a946b575cb228a351ce1591601c82650102213c40585dd2b59590e42488d9086a4caa35cc5b30d721212b20c43725b958fe0cf94d4ac7b02cca9c563b8a4a050c2c148cd80a211944665639806a08ec942438f8ef60e3aadec7792b79505e2f986ab087208ec2ee9323282d58de13795c582d6022a53ac43900a208ec53a8a1e9177571445d865cac6b01f4a77c84b01e63f929e2c7830aad2de63da8b78946b054435a93c487df0fbc51a467f8a56062409f806d08d213e403d8015108e212446994ef11b2160433f93f6ac6700e49ce5629a3d2230cb149244ac63246432b562f8b9e192437d85ecac5b16cc242562b903a0c4499556298016287ab13c6e10f3217143399415193d589621a845f03460004b11d37925c2287aabbc4352aed588640e9028a78b10d49e2561f8bba2f4a5cccbb5171607845cc543b8bba50eab0ec03b02a60be4065561b80fa0c449f741ed85f207b2b0cc9a12b5954fe137953e920b18b448288daac2f1aac4a756159ae635c419b52ad88ee4ab2b09cd031a020cdab08cd071a0a0cda923c5af1ebd241e43689070b01076638281d8910b491c4424c3b88fe54dc2d98f7e97a730ec5e98613187905160a2909cabd70564af5560f8e8e1452507ca0f0296058c804560d827e0544806560b8f4a52c427f959ca8bf5344a2f867aac1317143cc88268137112c04d8138ac0f24a434356058c362ceaacec7a52b3950ee13286330d56203a3c8c7912875580eae0913ca9c716bca7156018b62469aaffc15920a52ece5cf8bb10fb22eca935c70324d557f63d495fb8dfa19224e4d34500f912a64e484a8abf314d40bc4da182b2368264dc623193632543098c00abef2adc55587e11579308e0258fd0871f0fd41c74137a57e04da254cc232261091625d84a88487091412183369267061c49993e6a30b055c0ac9184abeb132c9c64225aa0644aa110c221044a0cdaaf9cea104c23a2a57acaf505a22c8a272c4e5095157c62e184949fd7148c2a9458d8b1a3b642d38ede89ab13542b7878d1fd53c56138867b0f423c52af7c77d13a557b623592faabd704fc85c55e9830e4f9aaf3c39d01cd07060db81c125f54abe9bf86a9255d57963d28678a55f4dc49578944abc7064495255698bde55a2af0c3dd0d450a7e0ab912a85370a6c14f52c785e24b1a4f7c16713dd577e17582ef04054f5637293d4853f0a7c19b55dd84ce3a82aedc6dd2929576640e8e62abaf05440ab8e66abab05640a88e6caba7055c0ac8ebe9fe3265c9308ff12a35574621f95a0ab9f1e740bc55cd8b7e29b2adac07d1092236442391eb08c256d44e581bb2741572e4618846ab9309a4a0055c788c2236446b88db109247ac07989e3139606cc7f155c58ef60fd41c855858d8a5612ae1c0f502311f8e3d988090fbe1f8c5a6555b8ef2556aae0c265219d56fe3828336ab7b18cc3568654a5f7012c97d55bb8e861a7a2a7c51f0a9d007e015801f01cd56e62258490aab71ab4aad55b782ba0202adac98f10e23f8aad7c8d9042656baad9c7410e8620a2ad8c461034556be31986af0cb156b631986af0cad56ae2eb865a8ecf1d9c49f8826a7eb058c9fa55a98a92229aad3c14d24b11efe14f87bf0d3d56969778568ab47171c9b255a182b2160aacfc13f031254922c1c7790b054aceac5818925651cee39d873d0d0d567629a816f0ad94dae185936aaa3705a4a8d525b8b72496aacdc6af08be) (ReplayFast.packedGroup 6 0x19fe18d83292c21149e2d993a889c31b6c20287bd0b7e209a06dc5271b5a13844e680191b5a2914445928f05d60bc46ab92b10e1e1c0406d93628a4f36b418d8329017e0464445892b04de0bac667810d151a149c17c8d8c8a4f11ec6eb8db3086e2a4a270cdc908f614a46da40af9b5a149c7fc40ad8a5606242d4845d006219fc27c813f002a02bc05689e3108e213442491e911a653b443e88d9024215fc2c0875f039651c49fb83c50fc21edc21b895311e213827fcc47b064a0ca42b981ab12ae36d42948dc89abb33cc2948ce08a4f36b42938dbd1ff2526c46c88db109226e4079935321364ebc6ae8cfd1fa201446874d5d9372212484d93af00ea2e8c4dc8041064e0c9418d8329148a23b40b580491fa258549f28d5ca75f1c3c3808cc51976055453f892b0082222c255827326c717b42125353999e149c6de8ff908ba0c9c192831b06524c14a1b9610a4df11ec6878d230a5252d469385ef248f0a8423c863f0dae1a8284dc81d260633127fcc43b11bb10d4670452785da0bc49308535120e04e409d816d02de061446e8ff90a4e10ec6624527827616a401b807b109a212443e88d90392072c9fb810d07d6336c1fa8cf70b8a149c3cc86c119e13fe621d8cba91bb16a422e833f1d7a32ec08681c910fa2374a384ebd806e4eba19fccc519fa0cfc4f14d8188764ee2688c53b29b9343629d8138997b05bc483475b8e3e1d6a5bcc27b010926ae05491f2920f14d4a72452785da0bac293890718e60dc4633490785da0bac1ba838518ad149e17682eb18b631b41bd8c80879303841a580e6801314a400496070a4e3cfc357845f0c660f244838ec502b22544a148ebd11b2235c9ff88491cfe592403d49078d5e117c15988390a5e10cc24189a12c510f26357845f298e0f2421d8483120e236413388492302278c9ff87cb827e428a293d607001214a42938f3e8dcf133ca6c45278d5e18cc159806d0a4e33846718ec727ee23644248213265e3a443738ec502b2591c9a946e793a227d42f1892f2c51149e357845f298e44e41e4c0310d5e117c319883909a6274421985d70906241c7fc88d904ce212410989e30caa04fc3ba951b213641dc6c18d8129e50d9605983652a71077e0ad93c4832f49bc42341098f3a44aa026c2670cb5002631985292c0e117c35780091cd238e440e93db109e2124762880b11b24fdca418ec7086632f2004d6070a5200242b994911e161abc22f81091ebe491c0aa942911b226e40268f1f02f6548429289ab0b0616fc7b3404d82aa0434357845f2852238424f81c9039e0f2446d80f31a1a3444047811b08763f44035804f009a09040cb410988ee5244785810d1a1e344c357845f0c6619f403a852f098e49d422b87750eca04247b387cb0d72325c46c88db1e66084c0798cbd0cb2195421981df00d5042626392750eea14bc2db856b08ee1abc22f86330f3a05e421d819f0906166446c88df11b61ecc109892901e61a1c32a860900d50026294960729223c2c7b086af27ee236446d80f30c6604247af843b1fa20024007935282133c2c7b086af27ee236443692931e3e084c08686330c9619f42638535021204ecb22856b0ade1714286837d1ece1b9c5bc41098a863c2c35793f711b2238424f88db01e6218446b85a9006604346868d11039e072408483c908763f4403594e9252a0024007804f04821c849b1882f0a4e590aa63d4c7260532f62638cbd24e95246357949120515926003954aac8f001c03d56458ade32f665e841cac8703ac258549188be5242b15c92d11ca12dab03c529226d566e21d962aa923207442488d928550c0e181840106b54cb62eb8db3245508560798214920f00c4acd4529a65a14a401e928f2a7e249c48396070d6a3aac21a8465082a3a9c2d7847f11b2235c4dc954b1d424f9475494911cf14cb6483932d086a3a92996c9070a520acc03a96071c66590c99588d911ae2124461932cac87590c02288392656236446b88491186287c024800111da01ec0ab8db31d56334cb0d564380da1054a4188d911ae2124109956d11861474b14932d9d4e056499656298d5e18cc41c84d313a2175cad6865504ce1dd46d981750add589e3be83f50ff5581e75289078a52241c01e928f11164c94b139146a56f4adc4a14ff984ca566a483d3250a52241c5bd85e91ff15766b0388c89ff358e486849078a523d0448395d91ff2450aaecc04502ea280cb148e0329e65762b14c175008a280c6dd94f32c4f505c86849079e8244ac0ab8031120e01eaa73c1750f4a539cb0d56258866488ab0dc1750f4a20e426989d11a96112c2b755f98bd22deaaecd63921fd0856018830b008601444c88063045a041c10a9400a9e70c2c0ba883909a6274407185e30a1a54322bdc03d2a7d14a6a7985290af64c94a9bc92b04e63aaa2bdd4f3086a15eaa7ac26f125515ee29494f30af64c94a9b95d908ca3a9c495825304de53d475055d9886a4d2475085dd04c656bead6880b11be4caaa9bd3251d1553d635785af0f0656bc23f4407880e20aaa79c5290af653cc735901b282e2e8c82b54f39d4a0434019857b14ea4342a5bc43328dd4b3e25594c08af7222c294c57b0a5238ec9438f0c848b02ec12245298af63a94018857b0a524b3c9438d6b1ace27d461892d311a2415c2eb85e3118a)) (q (ReplayFast.packedGroup 6 0xacc03f8f950276368413b8d60a5834abc48387a50f361dd495f8ff9056234b470a85af02b2510c4268849242223642a9843f2851241e483867f864e0c94158867e920f4abc7fc80af05da0bac960807f1f2a04ec09f83c104ee36844838d7ca5834afc95780af05123fe417682eb109e212444c88d905820afc1f583bb04ee249411a8d9692d31b3c4b452af815e36c41f882b3255e0c9418d84091aa219bc59692bf8d9e02ba957c0af1ff20acc192831b081236c41f88af29ff30ac40578ff91526096c6d84ff985620c9c192831b0652584405782571b1a347602382771ae92b4617682f11ff6024c5688d1c9c2309546d84d61864a0c6c17682eb07720f043cd841094e30bac1278202856329c4a1380af056636346b0831b064e091c66780af06520c6c53882b1023208cc5228a8702ee04346b64dd9821a2a1a6c3c437259935865388d61056305c41584d619ac229126bbc6c928153586194831b023216bc05783270566091c538892b02d60eac6678325065208cc56e8ae3150e0fe40dc810d1aee2afc2df81aa96e3094c4954b6980662c96367823f28152c5621b8fd094e336c453880af05660c9418d840900821c2c380832905d60fc44958a45162a354413f87af0ace0cfc2128b25023207e45488add018e08fc66241b7836e06ec0d98b9e836f2dc40db8b689aa30bb41758b1d962a2c741bd8b309a3b024c0c38d7e911b22344e24a7192c202bc1598325063610241938d8d1b620fc4124823515b9258602082791ae90ac62678a70815f36b405782b112c1343646c875c92c3258469a4d0b80e601044764d01899e53025dec03108761b040d14a8d84ca37124b0ca8d177a061c09f9459064a0ca408d81a719c23fdc0178327065201744b088ec99d310143d748dd88c201bc17682f105b604ec03f8847109a21248f5921111b2024c7fd8185177e04e468088dc81b7118401884372b8e036c24081c113c52ef66bf8a8d05b633a442391eb1779340628e85af26be50a25dec13b199e0bb4178804b177a5162674c13b103a278c03f8cc519e2059c1338cda977f0bb4178958c977b3fec568c185027214ec6e04a8d94062a320f6c03b03d92b1e137817c951b2b1c1768d01177e0b6c09d8ad124c205bc6858a8d23d62ef2546c87719fa0c6c19482ed05d632ec08c810d151e071c1b88a8c95a3348c2308d1d177a47ac5684ac788c234345638d231a3a1ae42308ad191ae1b04a144ac7864a0ca408d81a7158e04f405f818702362a7ca7a817c90bf49ec42f8433259d2b1e5638ad11ada19346624ad1830e118401e8ad119d216bc0a185250d7221dc47c81c90aa2041c25592c695a3061c23089cb23d6235c21d949c8c9b11840c389cb23d6235c42a89b9009601bc2d781430a4a47cca148553002a19344544ac7830e38446a88d71007a1c2c38082ed05d62b1c562953f1bb21ebc1bd8ad09aa3118405491f300ae37a2686c3250652046c0d38a93269234346ab833f807a0cfa686c18705d62b144458d8d05f236c2158c0af064e0c9418d83291a1a0ac4b088d35027e061c6b046b9a3d647a449942b19a1a36b40578d511b0e0ac45df8d7f103a212446c884d242205440c280bf05da0bc416d8139030614ec1388ff91a7e3504a4b86b927f13fe628e815108c2064470785af27b61ae42a94bbf830a0bb41788cf91a02064409c853b1a3d0ac61588a92977b4a9468746b98eea1aa4a7d42b19aa20ac46bf82db864a0ca417682f102624afca7242b1903a212446c884d242221f40a880bf064e0c9417682f102f6060c1388ff90272147429d8bbd05621ae423082db0d521b84a71848485b709c4a7d83af05b52ef6138847b064a1b5c99c87750f365334a7185cb0396154c5de8bbf0fc238527fcc27100ee054440e884d10fa212446c884723d60c9419481af02523fe4937c63f2665426e3f681ca9ff31ae49528db48d730bb41758d3f1a8a16bc22f86b9039635241f5879b0775361e0578d0d1aa20c9419482ed05e235fc4838535027604e40c281af1fea361c67c8d45103a117c42488d90d72243c6a44d87864a0c9c18d83292c223586a2c8cce9aa30bb46a88d5724c235fa6a8cd512c4a355a6aed2c1108d35466ae8d35197633a4230946d02b2236446b884923d601ec03f8001005e00e41298ffb012606146ba8d611aa135d617782eb0bd2082a6b0c2ed1afa53546d14d5d9ac2012c6ae8d1d13ae35b26aec46105da4bac9828d5c9ac334c469f8cf9260a117c22e8d451fea35026aecd0119fa06140c894d51a3d34360578a03864e0ca4020807326d1237617682f11b0e3434707433f82e6280a06dc03108c2211c425884923d603cc46c92ae815f36b405780db067e10ec46e833f999e0cfc192831b065201d402288ed0092275c193961093af011417582f10062133c07280e7020e04ec4eb433f80ea0bbc1788d5d067e343c6b0881d021a34ec425804901e600b403580470476365a19fcd5d08f614a4028833f1a3e33f46938fd1054220ec07988c311b649bca5a89210d8a17bc35491d71a590cfe22d847b0a520bb496e93051ade35d46b682a1098e16dc29792750ad653f409d8179067e1e742d98d769abb11ec6768cbb198a3574670815108b63af42cf85b30b5e33dc67488c1098e14bc4e0819f2b9e49d2549c327064a) (q (ReplayFast.packedGroup 6 0x592ea3892ed1ff538862ef8e20a3ff00d411991feac9308fc11a8e8ea3f705640a89042984b06248fd4c03984a300a9e2c7df278908260238208990b095c6424d7d88e235f29b6c6c126d926fe0b289be893b147c24e529181664a42122c5310489529e23794a69bff001c6ff525f80ee497a051c0710145504e0199412a52b00cc94a545b8ed2115a9cbd39728b62802b23c43d136559160bc856aa6cb17249b25643846600c47ca91e310960034a254a75806a29d2982c43b260958a636793f8ac2b14ec0cf887eac2312fc51b509f886e427a074c0570f7a11d4351869d051217bc074560788d601bc8f588a7001e3fea8fdd2930b5204f408691faabcf1054ab755cf829a11b40c38a33108e4c04000800323e525ce23a89729807300c898493391b224cc46b4065806a08cc03255b5890621147f1559390922364a5dc43b2975561e0188b24a61b2734050930c9aef08cc6bb52ff88b610dc97f55838e1a17b2ab2c2790ce954fe34e839907a954e61fc9134aa6b1b34a8755218dbe172424654fd8bc62a02910c04524414a8e23692a293ff10f4a3746958d2a27faa7ac5c329db11cc0ee54e987f21b3459654dd8b8614d42638569087a107439589b300ee4f7c22b866b259952ae3359270a93b1de43c19134a923097cac3546b84be560aa22c4f3274550be35585f30c66119434453db87ce1f229ecc3e505514f163e987dd19010256a178094a6830b2c9a05221887a4882946c1552519479e0c98a6b23ce4a92939d27310a94e562d587b5159e4e545a853b98a6a05a42b553afa9ee0564941890300024d7e4e1930086cb14fc1b2535382a2294c40e4cbd997a52c29a7c16d148921963cc8864a6674eec04586710add4c8608683cea59f131c65c85e50bbe24bc98d52678a5e131c93352cd8b9e17b2963c4750d4e1a843de86eea58b540409a52c184f64e4a499c86d23d624ca95fc66d09214abe0b58428a4c305c49195257a9be067c688805b2a6a280290fc6330d620de27fcc6b128893c7623793d89c2b067c2cc4ded887a52026f2c019083d1e4e29b853908a211d43de86d3270e19d434e87932551288651093349bc316bc364942911b226e410995569b4309ec3cd9386949b097ca21884f109a202c9088a4d088e56826bec6d5092535d695384569ae305344f14d6186d61dc4ab24d37806202022e9c16b2845088e11185d30bfd34d60c392a499ab01fc427884d1016484451cca390cb532f60ba80b32bce4982642c2612231317e021830b041503de07a80f7013d2dbe7ad8f0902923c7258fc7d316612c2e3f18b508b174bb424343e5a44a0f9404f45858b16161422b4b098bd2011c1034af18f324e1a568c14d00f5036e018843701b6094cada4a71886e116c982487f88ea21fa07ec5b12b2502f625380fd0179281e2e189fd88e6124a4ebc04b28d5265699094b492cf1b0401c826525b211040d1495390da047a4a5c23b26e12516230894481c7132c07143cb84760f2a483c233243d237631f933484130c9c18d8d75041209b4127467f8cda2ba21e5c23519a9082617782eb0bd2082219dc32706360bbc53842b18096091e21d920c83c30a244b440af8b4252aa003c327064a0c6c19480af056607840038075056233c419d88ed008e01146d282472c2a04641198dd8867707841588cf10cfe01246f4843725ba275c6b842b1815e19fc12f82eb05e20ac446c884900fe4b244c7807d0276331401784cf01cd0ac6057867f04be1b24158848726f2120c2cf845d19c2379440b8967140e3782158c2b108763382158c0af0d922492003c2b1064e0c9418d83292c22078405780071a86097c19d88d9109201fc9a7813b05b634c219dc0af03c2001c6a18d37267a3302003c461000e211c8f58ad100ae36d2003c0af03c2371412f807d269e000400388dd1afd078e0f1895283c302bc7fc8907257e0f2c19d884f1132078415c82bf161a2bc433687071612182458542b99b920a3c69a41e18676212446c83cb257e078415c84850b66372a0f0c1e1257e0cec42488d9124a0f2c6de942908be37b20f0d2af0f360bb417581e107760fac95f833b109e22640578ff9058a4abc68e8785846a36320f0d2bf0676212446c81e127ee198c6e0875b80ea142623b9256867719fc9578ff9015e0acc03f8f95132a04ec09f8cbd1ac209dc6be41e187964afc42488d903c236f4a1482b988be116c6f641e19ff24abc48392bf0f36213c44c884911b24fdc6e08b0d08ee01d42a1852f0b764b142b481e107562bf20f0d2af0f361f4495f836f1ff202bc17682eb07760ae41628c6f18be322419d84570e3e1d6c333894b190a078c0f082fa85734abc17682eb0f360eec13b882b257e02bc5a582b905660714193831b0a1209245b743cb8c964abc1b78907257e27f43e8879b0da60bb41758b1f162e2c345ae83cb0f0927f695780af05660c9418d82ed05d610444fe87a5077a04ec6e58ff90cfe01fc42488d9109a21f44278899257e241c05785b307f2121c24282c50396073c230818500be252466049fd8cfe4afc4ca884911b2368422d8461109a21f448380af1be2378469b85b307f205644fe89489b431214a1485b31c29265633f92af1ff23684057490785620c9c192831b065258440578ff905124b044ca888f10924abc48387a51b43) (ReplayFast.packedGroup 6 0x2a1e15c832508160c9c1548c9308e62804385870f0c9201d4605853506522c3a2c3cc93057211cc03a840b0e1e1c2c193832506520aa4324897f1402302c00c808702522c3c15c8c9308e60c942058327055228044bf8019010e04a438587110a82161c2c78ccf19260ae4192840b064e0aa44bf8019010e11cc500831b242a552438785fd1b5a0ca4127823f15ae2b745738ae315de0fc40e28685150e376c9308118961f14bc0d542b9857236b230ec66d2bbd0ae660e8c39064e0c9420582af19261c2c380831b05722c3c6a18cc10dbe08fc3e482e11a92306c5f2861d17c6122c3ee8bde961f30e4193832508160abc587823f18362b5a587c2b9183a0c9c192840b055e324c3858701063633cc678828f0dbe1f241708cf70c3a122c5838b0f0fba2c4215ccc3908161aa45018c47057233cc6578cbb0c66195c48c892323d6270c902800100f90ae611f804b012a349c15c88aa988f35146608cad19f2307e4c791e523f13076205870698370ae46d6461d8c3a307460d8c4b0cda18146234c1d8c0e184460f866d18a118766248c1d18a619b430e8c4e98730c6c193824e812b0a3c236809497df579c4234be78c6637224ecc2ed05d62fa41bd8bee8db30bb417589d905da0bac1ba838517cd102e64a8dc508161b74649440b999e326c2058dad0dde0c6c193824f05da0bac11f8ad515b22b6c00386d904ea44ac1b8837b15ba205457646d98e1e1c042f68cb11b35102e64d86d906360c9c127870f0e0230e420594270bda36441e58cb18bba2b92205d1270e161c04192831b05da0bac20587a91b9a1dec58d8d5098730c6c38082e1064e093c385832505d632c4a13840b0f5230e411f8aeb15b22b7457683850fd244d2658c70f0e020c9c3c285ed0bfe311261cccf71872336a590c43b1641326e64986d90d52326c6678dcb1a0a0fe40d04caf8bae17746488cca995b175c2ee8c911a65326e36e8dac992b1b54649c0071b7132460239546988b2bac573860515c930fe2e1848e964300c40d14b1b96360dc45904c3987e635424d0c9a126c130662f29236981b2f545e6861117b12ffe5a68b4f0fa62d4232fc65f25992ede29d963c976b05645d7c15120592eae09f81511ffd2ea63e98aee974f0f641668410972b18945ca4b899e86447c12b90d28f971f2c7af420184022e24791813d1e1d2e9612f911e971b1b1c362916c971305540a18f00970f493412c8f2c970b1f4c5ee460d806e18325b7c4612b691f5e3f387d718892d5ea35924c8ae3131c2b849eb866627aa313ce3504763cba306c15f26863e6c06a421d8c4e08743068b8a968f2f7430f8c3e8c4f2e1c5d2862717692d0e5c48b8c95a72d5c5b0861f15d9283e2ff8bfc936314d42b4457d975e2eac30f8b848af3075c38945758afa15e45698575159915e62bb8579168d26661ed81aa828f050c7ce4145828e2664507815f028926660a38b6e904322dc895457d96a22d0c2be8ace8c471d043a188208c2b185464d86230c2218a460848a39362228c4cc4b89974e18443148b88974f2e0c3098ba68c2b326c3118cb30c2a306209bc137034d2e365d48b8d0c2a2eda06cc0d902310e9e0c1958d02f1051e5ff81471e02053c7874147828e0e9a5ffc15d141d2ff66498bfd0c0e188430e8c1297fb2ff4308861518192ff66048629195d2c0e5e8861f187104de09b81308c332c0c8e88cb1195a32ba306c6090c42325210ec21d0c1a183c3138c908c1b08745fe860d18110876301861b0c322ffa04ec05b0532027210cc21d04314d0601f8086a4a34d1c41d5209886a249497093a2a3bb00c4ae351d98c8e115a8e2d35f12052ace21c8d3a93a71de44e94aaf8a5e01cc0b989d109a64ccc2b595550b761d944e34aa98326145a553c7992269229e03791eb114e024c28e935c943b0644af648b180ae10d48e286b526fd1c5e8f68ffa8de7183c90b46778c7e028415092470eaa280435191d90ce5182e239920887f74c0c0ac8a1c811b18fc0b6853504e61b5c04692a10ced0f160c892a2873b1ad4b11434395720d0c55987170e990d0e55c8aa70c162ae43999399155e0d249a0925106861d3210cc21900590d0e1b78aa50de61c5455d8343073a0ecc5558aa9078a2a8c15b91dd11620fea9ccc1fb155f2a8455c8629155a10649cc8aae8c172ae455b860b0c4a2a82305c60b15712a9e9e38aa68c17182c2e68ab48ed31da43e3566585f20012905c07508f2482ab31c43d092107be3cc857083cf00d4030400583de00140f35661acc2438411f8e94acc308d411d8eb4a47f1bec91f565f98ce0dc4640470d8e1a1c242a04a399372084c51c45c18dca170291ed23d05b932b63078c0c981711cc22b4b03960632b46058605182132b630f861319592c0e312860b0c2e30221e2c3c5078e2c0a2e6c5cd036117062e0946698b305c462c565d8326309a91bd2a7246d596e48e91f8acb31184499946cacaf198422b56558476496253cc03114f24d424cec5af0d822672b29c44b1a95594602b964aa6ff4b849bf564f887a4e9a486c90d1a6958663d88b4ea7df58649f752ff80a24bfaab8d34708a23bd296ec43925b951a615289f698b309eca344c5585d60d2419b438d871a0dfc62a444d821a55c21c1c44b089a1dca1b9c373070e0e0c62c564d9ff647ac46b843328e1)))) (q (q (ReplayFast.packedGroup 6 0x11bc29b8456952710f46fe4a8da45653f4a604a878d6e08fca1943e587ca06aa518c4c11c41283e90585330a624a2c53149df945a11fa2aec4790ab90e5e0259371072e4812476c51f14c21de42d192f9123d228e35894328fbb1b04a39455d8ac615742b38a1a8faf18fc36b94f88fa700e4b1a47c992562b1c522478589a252123c0c6ab25b117462e885fe8e5313cc4684711887a529233bc4710dc619dc305470f8b86182a36cc5ad275119263c18a7c8c571aa4243461d88ea1b4c4ef42d9a44a016416c950704850b861a982e085f71c7c1c282fa8c2b0ed450445fd8e5251422f6c12704550c56394834d0629040e08193828b0f10ec995444f9f4617a45ce92f10ace524a20dc4ab136d102e495954114890f2e0bb93ea81c30384072830b02fd0eee319846d06cd0bc60bd8a9e85df0bbc0c881891a7e2efc69842ef9a82383c0c38bbf1b110876237878080bb36b4177800700ba36e2062c13f030e2a7a02ec203087a0314023805d11da113c248405d86520c9c02e40c586520c6c9108119087a082403c82030e1e0c9c192871105da0bc412680c5077612342ff844b278211bc28981af098e04e40bd8201043a017420d88ec8777080c193831b049a10f438787010b920b842ff8614818b488421e844f003601dc9ef848d083e03140bd850111450bbe1018c93049310f49014209800e082468b843d000e08241018d172be2001c1048d1704060c9c192831b0652520424895b9092a349c22c846f0b3e347c12494e52c2617249108d2d19fa0ae63da88ba8493001c1048d170406124423784732b720c9419482ed05e248840d7813902f50826101832506520bb417880411a1636e45d19221111624ac043826f041209242b1843d274e05f424895b908e606bc09c424984060c9c194849308e60172104c70f0e024d8a101c24904120ae412983270636093c1018d8c8493001c17782491b710bbe15c82091c2236b2124c31b05de1b7c19282b90412094c17682eb08220eec33582ef0daa1c1c15c831b064e076c12487010dbe0b841e58c4485df371415c820904b236b215cc2b91a0a082464986e3151a324c3718dc519261b94371870b0e020bbc3d382ef0412094c6c6820305a6324c324820904a60bb417583b90aca05d464986dd0e160c6c38086e505c20c943e483290232333c6e58d57021a1f8c54e42ef8572082412982ed05d6363410182d3077634141338db084070bbc175804704050ae65b882098c3a17b46ff82090bda187400382b91bfe1b84704831b0e020b84192870b08161f2438385fd225609c43c28587064e09346cd823b17aa2f745ec86850fbe2f141668bca8bdb18ac15c831b0e021b9417083250e16102c3e485fd0c3a1b8c8988e290e0e001c3c285870e1e10e42f986d905a20b3c13485ed1b4a2ff411d848b17e6305c3ef8c128db330d46218c4109161f7461b45fd857218742fe86e31b8917f62fe861d041237fa2fec36f0572187400387850b0e102c3878327063617f43158c930dc619241268da5047617cc36c8bd5182a0b444ec46498e161c0437186e50f5118ae30e8007057237743718de88c3b192c518861d05721c3c380888b0bda523a30ec3250e16102c15c8a310dca1f2454982c7059e1c1c2c386330d5218746878ce11be200c431582691bae1dec0ab88e68c57192c38787010bda365c2ee823b150e30243428c0e8c3b0ae45498a3106361c0437282e1059e102c383864b0e1e18742f687d68c3b161c2f984650572283c51886e50c66192c03a840b0d521c3c385861d0c92175c605851d1b962c0c4688439118a232410989291062197434387d30c5528c60038a309527001c5498a319bba0ae467285870c661aa44689417118a366c1098a310c392a4e4958a0f08e6102c2c3864b00ea1aa4387870b0e022a4c2eb85ed008e577c116864908ae147457a8b038c6632ec670806d082a55bcb184af595ea343c46885f308724c8a57ac06d119a36d2549c31b0e020ae437282e1141e11cc2058707064e0baca75824d15ea2a4cb0f8daa95eb30f45ec860918812a4e15c8a0f064e0c6c23982eb29d60934192870b08161b943e48b470572283c193831b08e60baca75824d0e021b94170840b0e0e1f745498bfd09162c0a549c31b0e020b845e94a8786361c041708be118a2184c6274a0f800e36e45018a93199e0ae4507861d0bae161c54386330d524b6a543c2b906361c0437282e1064a1c2c20587c90dc6001c3c28e29087a2a1c21c8de8950f2bd459e87df167d283e19382b90636093437187010e1e17b437282e108161c1c3ebc43d17f91e1667286e319e118760238c91059e54122c3c40b1b910ae61928c9308160ae42398327150e0c6c64985870dbe1c04170840b0e0e36b4193824f0c3a1e1450787d71889283e6d68c930b0e0c6c193824f0c3a1e1436f870105c2102c3838a0f0cda3032507c70f064e283a154c2a914012a1e00c82a924491f5e18d83271926161c127848b0e021b7c17083250e16102c3e4866d0cd62f445ed87d71b95187630e95468b0f161c5438d230816388c6d68de919e22c3e018959495af56240524a878b0e2a1c56b8a931b7a01c42058dad0a4a37246678db517de269256bca8708160ae45f385871b5a0bb46678db51a0a35fc6de89a500da3444423947d1b81) (q (ReplayFast.packedGroup 6 0x408483e930722194b6615092d8933f1e0c4cf442b8e7a1cfc215525f82ca02cc948925ea6ef12aca94536d88ea4ddc4c04a1d821a2872446c937051e2232709c2731c254d8e1f89538a5ff043497f484597ca2114711535f84aa0be43be8390a62b001c0589314828f056c0a3463d9372050c29292d10aa61d6431e52d180e24b429aecedd0d7a3ad294bd29712e54d6623a845b00fa0d84423859f2ae14d1613b878f0cf14c8e3b28540a62b0a8c98a42078cf21d941035315800e49944a4530b8d92068a533c18526b123ee4248a669003200447d51df8d82477a97cc6bd25f120d641a8c7493d31b043ae85dd13d14be6147933a94cf23649b340e98c7e1b4c0744a4194ce2902976cc0927754b8628f85a10aa5053e2ee814e8f0b21844408a54898327d423c80750842107c2f1855d0f0a130296dc5ef13c14b663a295baa56709bc9c94e098f7a4aca2bbc57724f924863ce85708de7235c46d88c301e61bcca5a48a58bae4db457a83d1132a17d4028839d1242236c07988df10621cf421b8e09052a0904444806b114a18ba966d22b09fe4eea959c05123d6230c9c795692969029693280a4a54f09ac150847905b14a5e228887ea4ab14bc985524d84962ba291dd2cf224d48de893922f8da64b3a90dc3f30589480e41c84d302e62744b299332a3f74eec255808b0cf204ec9e551d99656304c03a82a108f2491c9058c090eca1d549458331063e0cac29e8e14a3a32114a4d499382c6264a7d3c7830cb216d4abf4bf38d6a51ca2e6cbf30b9a50027cecfa304f22e742f4844f00e6011c31f926f19ee524c3c98a810c2a075c1054207840e08140eb87350e250ba6059804500590b9e17382e910592dae0c9846b029a1e7a0dbc1b7037a06e40da8b6a9f37149428b4f5b91b226720a7c783029d3cbe2eb948e9e474fec21f935696c31f643ef8b6081ab15cc0c89394819f035400180ce97ab06140c88bd521a93c2602b846723e6000c7fb4e9b9fe21e94a8d422187ce0882714c3d528b61c9a711c43723fd388621d93ec920b1774482875c9b93116c6e4892496a754f45a94e1583560292708c2351d35383e21e936497e304fc5f88d3493b7119c02992a5142a063c4ed4e098d822bd4904932901e20f444ed4dff847e08ec8714d978672365a6f4c3ad0811376e36181a0835b00c40d68d369baf055c133807e9b9b00c46e5c1591a4d14463a385109b934b842174dc584361a82196c321065937067438edb2cb239624dec9bd225536f60b58b789b6b1d04b074b8f8ec21c8c5c743db86460cbc204413787b603d409b4db1a2c617cc8b94dab8d5e3d5a6d2c71b05fd365e1c294629b230c849e142ff867a0bfc9e34345868a1d32226c03308993636228931485df06141774d8984e25132227c961089d0e361c3838c90cf58dc4334d7f807a5452170c72305c1355e09f92b281d3119c0744d518d6a55da6a1c0332971050601a814093f304f44fc4d3f882a55b2474c15b2a15227e12a9388896b12d4474889e8bfb0c54a1185fc9a671c8c3b087a69a630f64af0440d82ca059c0b4840d28a60f5ca804d2d87b20a9a5d3c31f245d0bee19c82fa87030e041a78ba70d4d349e0c8879e9a3f1cd418b4d0f830e2bd2685c4f50b3925ae3a2832f06661d0c4b54933926650a20f2c01303c933f68f68a4299f303cc47f4cf788ee01d4679c53923b107f612e911c83e307c40fe802c90670c844194cf19e423c340a48f6899c30574b194cdb8b7a182a4fdd0c913f5332e22e94e099831b2c8934c5398a6055c0ad81531e1d32f62388cb3844e1d5434e4cb1a9521552288c7410a2132be19585ff073132b611f8ae899571b044ca4ca98d62097c04a828f0002486a38bc7171039285e2328a1687030d3c169838098a747ec6298f5a994714ec23b8e1490230f6c1ec8a0085c320441704ca18ace104a64dc347074a102264ac52f0ad932469c5807e990745940a49036814b48ec052493d927a4f1a113c69d044e1a8a62fc5e90ce9314e0aa815b1e11314601c826100f9313e111802c90bb21742c04b8784b644c25abcb8716ae3d1a5c3cb57170d14663a38518934316b44d08a60829f14940a782632b02154a625c23517ad312613b867a988f27442618a36988714cc3b2856e8f1f1e3c3d08b9d0bd213142bc8bf2939311844e447e99942328c3f48c7c98834d147ca4c3da7ae0c449b042298c022844114897e98731ed423484c98be6576446844bb8992543425d8790898313044979296946b28d4a6b4c37a7ae47b49024c358f364ce260ec2570345306e21d8966982f095cb214c15995232ac3f48c8298271b5c99c4a19925e2862607c321063a06ba06cc34b01b1303602284d319793026953926e97e709dc62f4bef888e1952397c51f0ef23e9a189c72f06250e5e1198035072d2f9e21d925497cb116c21b92388893147c234844897c7118404992ed28d92f86139808497bf16f4a5e4bdd80320b1c9124bd58a7604ca5b7c10d00662dba5e9c7792b02274a5e2c5a10a3e4eca5dfc24305b92d1e25594788f0318cc3c04b3d84be47e448c892323d6270c902800127ad2c460b48535132e4a440d74b038b020a243d986a2873b10d41ce48a384b208cc4514af5a54a4bb43ae4ac7847e50424a9c95310a9130e05a804302ea0c2c26180e6953b) (ReplayFast.packedGroup 6 0x33cc23a867908ae0ed43d085370af2082a66cc17d010d292e0448a2381d240c24d0c0e9205920d602b88348e934094074c92701d10d16711883d068a210a38dc5091d510d16440889910620bf2074c43501d20d1401e888b078f4a3c5284345868a15ec44583c708b648e446d80f311b2084c4dc828b21ae3f94755457f9f563f9472543c79d424b9c8664345807a4a3a074c0e9223e03a41a29545225a03a41a295f91b1e453c753875d04ba08fc46f889927d10d160748a5101d2598462c911f225a03c636790d31d4e50d40288a23048d03a622d80f12a8a57e40749119247223644dc821322460a2e2d7834481d303c407495f92a8a2dec2eb828b26ce236410986cf137216bc20d88db01e6235c46188df1062116c750823f24fa01ac31784d9020e1d242678515137e42040a185250242160c89785bf22690a2eaa2913126ce238424f85af02b60fc40e7940301da237c44c86cf1d56371c6e1823f264a265408883c681e303a4078828a867b177417e428b88b62dec2eb833d051648e21a2c6c108350a2e14590ca867b116c20a936711b226e443685af067a094c045813b02ca05c41a28cd90afe378483a852514964b422bfd36711c2127c46d80f311be20c444c86cf26fa369c8988e9900d63544316811102160f1e2fa8a04868b096412a9130867b4d9c46d80f311be20c444c88d91102084c36780bf08b60bf419e89a111661974745877f047e32ac035862f058a0afc2fa8345078e250414b433da6ce236c07988df1132236443686cf26fa3a64a05806b058a000c08381b927ce133c6bf907c85fb1b3c11a93e9000a18bc162871b067a0bf41fc91f681e303a462c807316f648cc09d816501e2432c22d828b247103c622d923911c2127c46d80f311ae230c46f889911b221b42d78007082a1b3c078857f047e4c94592927d296a01ac001873f0bea04440858cd9140a43b46ca9075181249148974a058b5e0fc4a0182c307a2281266cc1231af515fe7248e8f199a39dca9892d11d2e18c426dc4771ae903c6367845b2472235c46988df1062226446c89b90b5e175c3258007082a08d442294351aa218b466e8ec119be336473e85f118121494a94912f0aa61c742bf84db0c7903a607480f115ea061c5228165210d03c607480f1229d363e36086cf22ed29468a790d3114b4b9475340f1807a4a3c0784455806a085e0c3823b184d03c6afc80e9049659845bd892b0cda447c3678ae881d303c4074845b0b5e48e4b2c954511b226e4109943721161b0420d908081e303a402b80bf08b603c410b85af2472592c5f1965911b206149bf89b904261b0420d857b21990a360b8808a842f03c40748057011e116c2d792392c962f8cb2c81b311b206145bd85d7042e05940b88e7d25d6370210bc5af011609bc10b92eb1d41085e6e084551dc103c607480f1042e43947468d8f0d8222945bd421780ae02fc367936711b2235c4dc821323d64a940c285af2c9659649bf9557042e498483a40f181d2023c22d80f102ca05c42d792392cb206cc46c8e7b1cfa37044dc82130d9e106a078c24b00ae0e74074845b01e20a2c3ae848329361b6475c86a922f6449c123883b1c1245fa145c8db01e63f9474f40f181d202fc3679367046a482499488d911be235c39f828d0516220444c883123d64a940788b7b0116175c12980050c5e0b14171871b067a20bc52882fd1b2e0dbc9208aec81d3022407448f39fea4482074c03d251e03a402b839d000e316403988f31b26439c5bd8c0921c6526c46b84cf23d626fc63a907291e703a40398057073a001c74f8daf224a2deca39803518121bcca3640e980ae0e7436793672652372446f88d7051217bc48591eb2466316402b80bf02ca16bcb258d3527f64224840863f08ea03a4353908f0f66589a128c29504a223caa3cc0891d1551b6a4d912099e711d4679546b8a72115aa29c40f272a2c8a512c051006604345128b14a3af1b6c8eb5227a7fe58fc29d819f244d5146a6a89ef127d51367ff8d871cf150a6b088b7aa823447c753902d0d92361a862c53b2b99289651290c488372fbc0efc41b03bd50066c3903aa7f740cc0b2908ca7971c6449d80eb096d2fbe3c18bef133d4f1e24b85530e3a58aa0d3c335065e069c4c553c38b0218c4aa64ad788f201d4263852f0b6e49d499a89c10c8a49c44e88425003a006498b8ad6a7833904715807511b94d867838d871c69480e0399202985718fc61544f18b524d84278953094db14bc2db951f24ea29b44e353b39c8e14a47324d77806a35da65cc7990c4632e29d4c86102814e6635e823328694e569b1912707ea4462284c0730a114e3e19a832f034e55f2978d2f10ad14e2e53184c724ea19c44955389888e160a9c1c1551e094bae131878302b628e26d5c6c91b5528ee3c185af285223644dc82131475196622386588243105422d85af26c2236428f88e1093e235c469886d1bc2050caa58189024254941af528191b223844dc8861093e155c0678385039d487600981ec92371e0c02094c1084212ac2eb891b03bd3f8e0b58a4497ab578c94093e4846f0acc52295191255085e0b280b317a906ce5f288d723d6285446194b5042e1cf421b845b24fa236c07988d913724bac0c5818f00ae592c03785af082a00d49b88fe305ce08dc0d9921ca6ff))) (q (ReplayFast.packedGroup 6 0xd166de903085eb015c1ce90d921ae3fd486a418ba04640847fa901e81a30bd402b86c11b9217d4904875d11b222044308af50316063c99d88d7073a592c074834509623a5415980d1205912c607896370566015c3608dc90bea1d7446c888110c2084c4dc8af50316063c904933b11ae0e74b2580e9051643340689026868b0bd402b839d068a454402b86c11b9217d43ae88d9110221841098af50316063c904933b11ae0e74b2580f101d2434c258825901a240ea258d1df0c6229748a643458eba236410989b900ae0e74b2580f1051629140b591191d8244bc52e90cd272218c48ef42f58eba236c07988d9042626e407880e925ca308c3af828b1fc6405a14ac39d1d7508e611a865081e308e425880f1052a03a436092e51b0e3ff214ac0f11cf108e6445834481a31cfc8f5805700de105401d85dd05ce0a544ed8889021e0bd411c88f103d6004c48980d089630d140788ba321150d161a2907f01e303c4258852d111606e607486c11b0e06e2296c4b101e20d143a486c11b0d12c629684b101e2222c3ae88d910da084c074847b1cc6392c43785291d5921be4ab89cd030a006453292151d16111c12991de8a5b0d1474f44b19a1e03c21e6d62f14c503c607883cd10de04f405480710a86116c20a8eab00a22c545128c25006620f441d886110da230c1738d4324fa52d4390873f092e17c425888e5249224b49e4852c90df288c1e6cba307991c6e46e8af11dc9158e2949032879b03a41a283cd207e03c4039845b14c63ae40288b15144a3094943883b095645ec8bf88c319e649f426c8a6c879b0f341a2804101e24b0488c844f000e03a453185e5062e158c7dd871b10de014458a9287107a4ea4873486fa82a177c2f2847b19ae3a3475d892f05f21ad42f98c6918c61bb420c931a8e3701cc46e8a0f19ae30946ea4563868a49ec74f43cd868a03c4227800701d240546ad8e651fca58e441d904123d6283c69a8f8c868b0d142b186c90799158e1a286c90ac6361c22d848311ae47ac46c886d042603c49498d3510de51043648a630bae3a8412e86570c621c6c725486f8c96102e159840a8ac7116c1a286c90906237c44c80f101d2158c19e8ffd2882400cab0823f1cbd158e22d83450d92120c46f889911b2084c078886f13ea510400380e908b6409c53185d70c965584278825d047e39bcad68cc70ac639ca19ec45b0d92120c46f8831113223644408259067921be07481b88e7308fc66e4567847e55821a2c0f101d2159c1a28b690566113c81843458082159c07880e914c6175c437873922624e4c1298b69068a408239ccb690e724082437c0f10ace298c159824b047e1b3c33f473984aa0d1233fc67f1255159e15980f10ace1ce42278e868e73159c743804101e203a496086cf14c6397c73b8e7d0bae08d444f94872869159e07887390566113c755456394c601cc5108cf3285a138c536444fa882010423d8fa3173a17a413c844f0ac6159c53987410e860f6c33d863f104a1bb239cc2b301e2102c07880e91cc61bdc9c58ea88def16a437b929281e3047c07480f10e721b043e494011d691ce6078811f01d21ce43e4909481e3047c07482b3282203c2422ce6d264a41823afce6d25ca4072078c11f01d21ce480490b91d060144943823f162a42ec07988db0a4e42f46d0817d213a3e8c0784739823e001c4d080731d4e453c6df8c25144a4a1c8a684ab25da454237bc86f27d918f64d0911f16d23a9a26dc317178d0f36074944c823f03a43e4811e8373404c9728e62823f047c0dc860f1d3d06e608f81b916d239e20dcc1b926ce236443689b9023e2da422d841502924b445358a2902460f342d79529095a12bc10989b90ebe3aac668863505161bda0dcc089037241fc0dc84db21963a7c972912289b7047c0dc84db2195183e01985af25fd15e6307848289b736b4039845b082a16bc91c965911b2236c4dc886d25a203cca9492930c623f942558eb719ae136c72641b9823e18f40dc8b691d164d9c46c886d14d628a41e6841508b64b443af8149024602a402088df1062220443089b90d9e08d42bc85af2a5212ac25684af2776175c317862d0e7217c437b463d823e2da431e8e788ca300ec0b0825505f207942bc463d96d218f474544db89b64eea31ed36711b221b40a48123082a116c32588df106226e436782350b5e54a425584ad095e4eec2eb8d510c5e18b439c85f10c7915e612a82f914a90bf639993ba8373422c73c8d7720e1047e074902501d23ffc9b388d913720bf4074845b082a149496886310af216bc0a1855326ce236c07988df1132236443686cf1cc640c4592823f0ca2000c03582c50372047a2bccfa3173a17a409d84ab16ce524a17ec00708b648e446d80f301d20bf480a8fe51cc90bf607482fd1ffa211472f42fd8d9e116c91c88db01e6237c44c88d910da26e42d780e9082a14940a192d12a52154c25593bb0bae15e417e8e6120422c9411f8651000601ac16281b927cd0bf622d923911be20c444c88d91102211417e82591ce115e6074845b2472237c41888d9137216bca9484ab2776175c2bc93251aa2337611a8e608af3116c91c88d9137216bca9484ab2776050c46d80f310da03a40398cdd1aaa39848118b251812000c922857899bb211473145799cde47fc80f43b58c7e) (q (ReplayFast.packedGroup 6 0x3e1c129824b1b2643842638af125ba449c80a80c3107227446a585df089613544f8454780622c9484f805d027636a488484c725ba408c41c89d10bca177c497856b09ab13d426a44a98a5a427c09d8f87078e151c36086cb220e44542e289210951151e296909f006201441e3843508b650ac46d80f300c6151c5288107098e04fc8098045128641c22bbcdb31072405a2a3d2dd0a5b0f1c74544878da64f320f7c5c503dd0f1e19e843508b6259c25883c71f0e427c7f2823b04a6098441e883b01e6501c42488c311b61aa436593dd090217bc2bb84870a8e18fc923852d0afe36248a98d712936423c52e91588aff18fc21a80c108b611ec6d99223028a297489785a105163f522a3c33d078e121c21a896708b612c47c3825304c2427c09d8fe5107a03cc46d823b280e1aa436585770902167c41d88c327ba17bc0368415226215fc8a7949b0a8e22a431889e122aa3f1c704915c8aff24848ae4487886a259c22d8f8704c2427c09d8fe501e6236c11d94070902167c8ad848714e24542243c5710f4a121a2bbd119224e449461a91228a5b18fc57894f922690f1e22d843500720f1c98f8ea689bb362489744b180721b3c60e43c7807210d44b3833d078e131c2588eab09ba094caf987a501e252c47fb8e8889bb10d4003803908b6068c35486cb0a5912c626383c7086a001c01c833d0962137412982610afe01d42c5807b10922364293892528e21aa438d85768b1704ec09f8e790a6a15bc90587a51d8115fe72d80f11c9d137621a80070072116c03e81a3108e1aa436588c309ba01d42bb88dd054218fc923847924164dd495d85ef0a664b3c217872700920fa4a34457799ea4b3c775452d99a64b3c75744dd99864b3c72e44b192ce3aaa243c6cb154d0f1e21a8967000e00e422d84c7078e24940d188d904a6095c130884919ae3ae488c807b0f4a04ec51a856e878f001c35486cf0d96335c91d8eb8867b11ec4589325078e0cf42948e48867b0f1c21a932b11b221241ce800100f6055c980881d0d6a116c0d1932511623a541298e49067a01d46668e8f1cc2539c74c43c7886a4cac46c8849073a000403d81572602207435a845b0346094c46d80f3264a22c423d89671f2a0f1c294857e878f037488c8eb519ae3ae4a7393b2867b097c74642f5a5162dea171c95325490a5623a9570851747ac46185772549094600e92a084731cfc21842378a7627ba0f6c2f902ba033a0f5c6c52c5906e631884568367116c21b80310221063e0b195ee831718fc30e411f84ae00e436885ad1391044612f930a81e31e9460940c1886a0302074cffb0b52162a068c23f1c210306060934f01e10306068888b01d218f200bc0c1002d03a6068888b01d20344525860f01123ae45b48eaa81d31d7446c89b904260a2c0688435023e174c074860f1d4103a6074902681a310d4068811100820f1a068c04101e204440c580e92cc222940688eb51cda3b6c367803b1b7a063c75f40d181e204440c580d11f862294b308fe52c72210c079889911b606cc6de911f0a4e1b3c9f694350b52461c89a9615225d06ce2938d8f2382470c24385a92c2a46ea0c7c25505f250d40a9888f110207943c2418ba1a604460c781110316116c91c88db01e63f94a9b418b8222063c003804101a203c4074845b08f616bc91c88d911be236c4308881113203cc7f281b31d5636f40dc91191cca056c17c803b03163aec14a86b50be6003400580d309564eec2eb94150bca07b418b8c6918ca1bb4335881f18d60e1c62e418b99ae3fd49058eb70a7a14fc0c58bc4837301046de86cf046a50d475041b380823f8c7268e470472393a088c18f00820444074928f2042183c74c411181a2063c07481111d164c9430790228223116c07480f1247223644dc80070082044474c8e491cc233347fa920b02aa3a5c29e853f14fe062e9458a4e822319f422d80e901e248e4470849f11b603cc46b88c311be226446c89b90b5e001c307927d296a3e248108d4f1aa6355480a818b0e7217d4905863f0d9e1374035853d0a7e04449458a0523f609ec80b418f81e21d7436088d91372084c2d7841b031e4b940d981b92c6e3a820dcd2e51d3d06ce2ee85af0eba237c418889911b2220410986c1067a096411a8a6102aa27a48ef8905058a0014317948d0efe1ddc31a873d07ee0b8c256954f0e99063e0dc8e8a81a3034402b80f101d201040c781b3046e453c128963717c204ec17a81eb073a3b720f5c03b00ae4a1c611810d0476461c41e82f910c22204a0980cf002612ac4db81ea85eb4184b1c8e6c84a3063c11b805701d209441ce917916d23b72128d03b253a418211bc0f101a2063cb28914f1fea45320d9c18f01a203c40749107203a06cc8828ff522124a1c74a41b381d2407402b95e310ae03cc58a8e94831f034402b80f101d2116c5f192392c960e7446b88c326a24e8c39e85f505ea06cc11b82b32c6e0944739818f1d810946b1b82b305ea06cc02b839d01d214b40c7912f1fea44c20c7c8d723d628540c784b104a24f22296ce711fea39ba11bc8df05ea06cc44c8057046e0a5402b839d00821b3c11a943522b636f4899423791be0bd40d98899046e23cc75c44b191ae01bc02b841500760b9c0aa91eb0b5e4a0408789da846f01043678235286a08dc7fa8dbd225d) (ReplayFast.packedGroup 6 0x36c00380c30182249446c821326323d1a07dc7a90dde4e542078c8918de30bc23e837f226102ee060802101b60a0c06189f500ea001c05d817901f614bc92a85bb0e8e28842b540fb804211ec06086ef272a103c07d847d185d02ee67b807508ea14bc0cf88c1131625243d48a21285a0a942b780bb06d20e9a0dac0c319ee036c00380c1036a34246239360836b33dc06d8007018603041a48d07188d069e2eb89e481ff11d429792550b761e743a38a1a81f7030407acf1316d23902010c0c3164e008436586cf01b6030c89385e90d8900860618b27086a008402b80e901823d14010808f086a036c00380c30a5e03c423a88dd1fea25bc0d380f5272a103c4b640f591ba009c23a852f0c7e1bc42f093170b6e13bc4f692ee8043030c59380db000e030c06080210d9e1b2c7788d09224e482c2f386c48043030c06d861d0182010c01080f51e8a16a407d8eed0352062427f8ace81f7030479d80c301b6482c29980fb0b5210d422d848311c2127c0608f192a623cf207dc7a502ea09dc18583c107860f5c1b640f58c7e01dc29a8169132e02cc22b920b252206bc07f80f501f64dac0f881f52542534a010c52f11ba482c0138021005206d230ec0c101b610d430e871b0d9e3bc47838f532416527c29a8f1a8e37030406d84350c3a116c24188d910da3d1438d8f0525263c6238dc53524163bba378c2772bc9187629788dd2416009c010801b0052037436781b592f21b4c77f85b30b6e25d206dc1b501b6015c060839d1e9106d60608f43086a036c02b80c12c96116cb2c923917c6235c0c291eb118628549d19351051213642f786f1086a036c02b80c12c963d1438d843501b6116c91c88d711864d442f793a309b247ac50a828900ae2f8c0c2861d23ae0cf43d980c1086a036c02b8be308b648e446b88c326a21cfc46f890b11b2084c4dc85af036a0304789860f1c811c6e060861d0e363d5436093608e37036c21a845b2472235c46193a309b247ac50a828926a2237c48588d9042626e402b8be30b5e030430e964b0d9e3d142f78185067a1ecc3de8f47036b06d47a5461d81823d0c06d8057086a030422d965924722f8cb2588d7030a47ac4618a1527464d4414484d90bde1874378cf451e320cf429d94508c3b036c21a80572c965964060871b0692037478d8f530beb14ec93743498182187471940db8182036c777412390da26e496886370245036e06d80c11e8504863e086f081b7036c06093251e92036c22d843517ca235c46193dd0bde23644dc85af0c1e030c060841508f20d242fa8f0502420a847a28f47099e4f9414a8f3d29b23c62090c0c1018610d406d85af08b62f9446b88c327ba17d4090863b8d821b3c7aa412181823cec06d83490182030c21a85af08b62f9446b88c327ba17d430788d91e0a133c10989b91e8e555c31d8f1902423d1231dd4d91e7917d627f8b35173a17a42828b490c0a2d321a4c47908b610d45f288d711864f742f7927d11b2183c2fa83490542475c31d473f8d821cfa31dc4d91372030478292271e323d1cb1d8f4a8247050ca94852502464f1a1a4c47917ca2364436860f0186030405083491a123c1c98a84cf060e008c05380b3013e507c78d4349818211ec05085f5086a116c5f288d7118649f426c88db01e6236443685af0c1e001c06181db0d9e08fc592806b0006041c1a486ef2c2a18ec0c2878527ce133c78047858b7e36d428a875124c90d2659d8b4b15d2142c127834f06922d6c5968b1707f236922fac47908b610d45f288d711864f742f7860f00ea001c06180c10c7e57e467f8457173a17a429c85f48bb71dfc2ed8654847b08f41fb82c48ebf09dc24347498b522d2a27fcdfd09fe2e7239fc6cb1f051c6e59380c28d8b1b4c615463da68e20ec47f463593ea011c212955f10e9153e2d0854e8c3b2da478245f58a8e2a022cec5252ae9162e060839d264a015c715457f803a4e922bbc64328d5151e320955e8a5b30c406142958b52234c2958189278655420dac7790ff21fec30281b527121952061c2950186030479642958182030c296857f086a15dc11d8035281a1aa47f2883b01e6236c22d84810b3e151c14a8f448aff14b47f2883b0aee116c21a80f311b60a2c24045778a8e14b47f280f311b64b9400380c3018215dc2bf858b1a4a3bec7bd82a115ae2f947ba458b8aee151c2968fe508b610d441d88c327ba17bc06180c1248e3bba2bfc5770a8e14b47f2843508b620ec46193dd0bde03cc46d92e5000e030c060949b19963d1c9238ef719f630ec77f45778a8e14b47f2843508b620ec461927d09b203cc46d92e5018603042bf85771eea3d5471085a91ef649542938f828aef15fc2a38007018603042bb86cf0d963d4468492368a8f151c060852d2c72030c69592e51f02001c2bb857f0d963ddc61d8f848aff14b47f280f311b62f922bbd2e30a59151e061852d2c72030401a8b251ead14b606180da89ab03047a444a9a51610721e3c6b50d9e3d5a19ec4750b3a114435340f1918249540c284d9288a4a9206dc0c11c65030e2968a710a5a427c1e3833d0952151c31f80c301e2036c365910b1b12055c87540db878e14b4254833d0a8e030c07889950bde491c06d8fb481e33e1c1298031164a427c23d80f125ba055c2bb40c380622c9484f805d0276)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6140d382372ba615e211bcea71d3e0a241a48ccf029a048c73c41a791b2212475380212686398a06dc0db046e069a1a0d5f9018508de06195f909e1069e01081a7078e036c9bc86a900020e74a4d8237006e4d649b38eb6846f4d9c73241a781b64de406184870781036e00080570042030c46c88d7109247ac952818501b5048e4f7836529b212849c0842a81eb4d0c75340db811e130cb2580db2bf2370411b8ee081b720741a040019c9603d43ae81a7000203d406d88d910920acc02e8021018611ec2948123103a33d4a798e728977143425d41a79c9603d468680db0542030c00080f505660084424805d008e11ec40e8dd7034e337c6d984c0834f11e403a81a71cc5000607a80010eb9009603b802489675774ae9807e885728dc5bd4123804211ec2948dd71d81000672588d901ea000442480211bae3a82000cea700ea236442480212686116c46b88c3085603d406d80c3082a16bc98f80011cc6334c216842f004a17c40918e7881eb030c07a8c311d550cf62e2892081eb036c22d80f511b20cf491c8eda867b036c0618b27067a4cac76e433d88b648e207ac84901ea3aaa012c0b3056601740238269061607c4ac885e3004903d6061847b164e03d476e85291ca903d60618b270bd237f4159802108f64d0c07a802108f636cc5bd8163067a39ca07ac2b300ba12cc2f48b2716f614a473940db89aa212446c875d09aa212446c84f10a5a135442488d926f20e7426a884911b213c4010845b09aa212446c80f5109a484406185e9173a12ac2c58e4d2232058c06d932b1d75162e47d84d481b718fc9058f0301b503d626a884911b21d7426a884911b24de435480c3090e0f0407a84f0890f4de4354845b0902030c2d6848709e34d9c75c448784ee121a1e0c3c104ee3b6a243c5e90cf61e6c75740f58bd203d21e0cedb07824d742f4848686830d0473844d58186008422d84d509e215e42c5813b008e04fcae98e79107214d426992b68b17575c01045798692492c03f44f189aa008427885792592398c01080c3027e1b9c73c4579804215be12f8e9e89e31354010845b06923a7a1e3c3c71d3d1356755802101860d049a18c311d4d130e40e84c300fe055cae98c312261130e26195f9170e3ae2261ce6504b6399a259ccc31cb206d472343418bd22dec731431981da52ea108c02100a210dc22d84b281db00844c7803100a210dc036845b082a235c46d91eb11860b9c0798a15254a10ac4bb8063056a084407683d106820c6499291ce8967211c4258849118603cc46c93dd0af225da1e3c25b1d410f0675a86d11dbd0e9e84f8020873b1b3c75a438b89a63fc21bfc0770a6a115a1b5cc2d10390d26364825f19210cf60108435073a4cac00092de854b055c8984295a062057c8a741f186ca2554a6c41b5973a135c2628f310bd24d12078d3d92449036e33986790d52094c64840c182a23af2010c0f11162030401080db0b163bf206dc0c10042036c23d85291e9103fe3c5924281b706d407f80210c96036c061847b098e30cc3749415294106d601080c11eae03fc6d5864b01b6150c06181db08f6131c4d98e4318661ba4219933d1b0e2d042eb823f11be12cc5748899106223ac0fd95610c5e0e2ca308b1681ff036c06180c101fe30c477d40ff8186008406d80c108f606d429480fe836b008406083c7036a036c01080c308f6131c5ce8c330dd217cca0a8b58836b036c0618021018203fe6188f8081eb1e9462440f18042135205dc47500ae116c241933b11ae0a248f588c3254a4e8c9a8818509b217bc4c58a2f0679008601080db018210d405d805701e203d43608af52c9606140c38f25132e3c446c38e3e81eb036c02b808f086a03047bd85a92bc6064407488570e7e03cc2638e410b8a308c5678f13277206a2078c0bb086a008406d80c101e211d439f80db0a5e16dca2340bb81823bbc06180bb086a008406d80070182116c20a807508f20a8407a89f51e8e1d7446b88c301fe06d44e884d31fe2178c7198cab24fa17bc26c81f11a420a5468141f189a624bc9168456836b1b047198d871e0903fe06d847900ea001c06180ff034f2744269883902ea130cab58c430a1a28dc9c0856a81ff1d7446b86c101b6030c4fa804708f201d421a80070182116c20a80ff1956361c2f78cff1e220a5426081f51e0103fe4fa804708f201d40038e2d1c7e32fca4f84c103ea38ba07ac0c301b6001c06080f51a0e27d42978075144250b425f85b709c60914b2240f58182008400380db00ea03fc39f8cf70a5e11e421a80c3124a236446d821301e603d40d385b71301069e03a93350c8a18c44fa8479143216dc98c40f58042036c00380c3018234949e08c4700a23f4478940bb81823bbc0608f3b0042030431d80bb03e2036c23c80750182116c49288e1093e03d423e81a7284a3d1478c84f11e79069e21a892511b2084c06d80c3008e03040d385350369069e22b8631034e195a07ac4790042036c06091311ef616a4a988f27284a03d20fac53502de115c32289a714324c4a0f8c0c301b627d423c80750182001c1a489d102ea130c26985e31886341c38941b59e8a3c6437b8f0481f7134c6218c468177030477780c1036a3cec060802101b60a0c06189f500ea4cd43188cf708f602ecacb84d306d603ec92a85bb0e8e) (ReplayFast.packedGroup 6 0xbb433882eb0ce2316423c863f196624fc000912b15da2b741ba8ada85d7326c17542ed8f7a1dac3698c59007a02149c38bc902ca200c40287ff0a822f2c26284a506e22f1ca2f834b0a290b66895863f08f2103c9ca8bcb0cda19c405d8bf913b2482c31f847900ea4dd416c8cb318120f520fac08901db48840d340db81b6384c33b81a681b7008407680db025b10f48f840db83ea036c096824b000203d417693bb2456141418ccae915ca185c57542ed925611e431f8001225617943388cb3062e24fc175c2eb15d90b669dd86730e5a08563b287aa825b482c35486d3125619bc33693bb24564b3428284cd062e103c125800122560b6410a82ed025a05f2176c40f000244ac1768fe51086226418c82f917d22e041c48bec863340e49ca82c485db43ec80d910302c216c42be412d825a2b4c175cad906f62b6a16cceb31cd63a4c76b82f9046a0fcc5f440db84f2036a0fac63f08f201d4000827b1b4207d49ba8675267232cc05d87650e4e36e460441f5840609ec06d824b00822de46d0920b00ea00040fa821508722f3416c866b075e4eec9668bcb0a0e2f440e28b6c85b3535c5ed8419179e0b645e8854b22850b6631f85cb0a1630242c28bd9170a38320fac0011d4903d610a8ea481db00840d38a9303ea481c13e86d508f218fc54981f50ce61e6c90383b3076e03d41d683a104960b64076869d0bde08047fa82eb00a200cc21c81b3242e20ec461842f08c63d12175c1551c7903d612580f5087206cc098c43d170503d671a8e3101ea3912076c79b08f201d43b2863f0daa482c09882eb06561f14076839885d718fca6685851af904c67fa8727033a51a4011813085b33c1c39c8f170d9a0fe45fa41f588f218fc36a937524162a4c1258075197a02ec0fa818318a609f499c8b9316fe2e3c5ca41f58daa18fc65e81f50ce21dac16c817b06da383c1ea8c0905d60c6c20883bc85b31dac7fa8e0f0e4d07d699c879b299a30247fa82eb05da0c6c0bd8411077103d63668b9881db1c342ff4021804203b40fa800101e907d612981238002048c0fa40ed8042000407680f5a4423f02076c25301ea03b4129923501ea00049108f6c81eb094cafc892b01e90a9612a90d081eb000407a92211e9d085611f823b21bd06ce11f8626834f00047a0402184a6000401081a703ea06cc108cba31ddd07d6104892b054207447b686dd0142532a0e8d2470e8a47620d3c001164e069c091cb271256048a0d3c88b1df5048e15084791eda348c69286dd05b100860108123034d06ce4958efa834f094c4958eee8247094c4958b5704a6048c495805d241618fc23c807500023d3c68486d5240e32f405d8c091c1e0f52091c253000224ac07a41118002434207ac63f08f201d41298f410daa481c9ba9339197a02ec79682551e7a341460494cc81db24ac5ab402184a6000401080ed1f82005c91a8efa81db094c0769235002e3dd47aa8f13006623fc420887d1e2604340aa80fd1c1e3e0a076c25300023d048a380db811611e403a804712c217a45ce863f14f6317c22b949309421b4c3b287ab0c2a174c102820b0a8207547ce8323049d030e6c8835903ae17542fc8c55041502ee19587550731008600082531d4a48d472080178bd2481a000c02100023e1c05d80c308f620e40108001002e06cc1338db302ea069a061c02100023e1c05d8017042a00040108267225a427c360813b01b502ee000801701ea02ec0008051004210dc69d40bb8176000499290328177030c07680210002005c0d9805d0176055c4fa8bab204e3e2c6ac807708f207d44d940ed800200845da909e802f116c00084370042005c10889e3006203b40e08480802f001c01080c3002e0444091883909a627442f180bb0276055c09f9131181a4e6c6c584ba824708540888fed0246005c0108001006210dc84f86f328e24614af593ff2375048e088801700420004498813b01b60a92088c341002f005c0008021022259040914111804200040618c312c82085442240178222085400080210186005c35481d12c8240c20e8cb27186208dc81d911902ba427a00bc111042a0084000803100a210dc061806d08b6501c4988483034608b446c88d711b6094c46180f324fa018c26c80172c823e9409d8007008e417c7cb8d7308f2131c2128c432c1a091451b4017882a2c9c6188b092076074400b42378c7e09dc62f4215804229c400041a78d82036a091c001264a41aa088c0212b0e000207ac2110631036e0108001006210dc061845b0906068c46d8253042902ee1d38001886a000405d88b11d5902ee06d875d018603d44fa80db00020084003805711b2235c42491eb11864a949d1818509b2207473184d313a2265c2f18e7919a624bc63a86c11c0202ec75440f581b61d7406d80c30002008400388d911ae21248f58a15254a0a240c280f51cc63a9c25981231e1239e206dc0c301b62c9c75540db834e08dc3ae8e9f0002235c46193510bde47ac9528185142a0a2446c8213046e192c06d80570042116c23d811104be1b2401b8e6313a2265c2eb8e790cae31d431892c71d5108de06d80c3046e4d9c6188eb8846f236442480db0042030c2618eab0bd218fc37840db81b6069e74f800100ae4be475640db81b61d7406d80010186008422d88d911ae21248f58a15254a)) (q (ReplayFast.packedGroup 6 0x11847ed42ed897a107a175c8d91372153a108c51f02c2277a0f2c63f08ea1e4c22b414b8eca282206ec5352415034e0f280d2802f03740a582731c2601cc36b80010c7e005ca7c9309266a02347e0800100ae084442a885710da03cca78902b296e3f420a5c0dd164e037436b863f029653e400b414b802e00040a58f40832b16aca84414b829601dc31f853524164cd40008225053e06547d980390102212c0798fe51ca50a2e2698e9a832b00040ca8847010234dc01c8e92832b015c00091eb05d9052e000912b02963c8483c8261007222dc040884b01e63f94740414b802e06540a580dd0dae0acc02e8206829718fc0ca9335000244ac7a0814b02f225720d3c039006e406a0cac001225622dc7a080dd056601740008225032a085c7e041958002069c0ca90fc842f1b5c15084792576482c03a863f06da1b143398e290ab60fa4212801913ed069e41a893500062e8206ec217011203740d34217802e000406e8217034e3f046dc8dbb141d085e06e82171fea4d3c00080f51e6a3dac71d803508724fca10bc0010c7e092c07a821712c64cd210bc00101ea092c04781a9157e064410b4241806e56da071c5d70d890376071800101ba3acc0188dd11b5a18fc00b933522de118c9178c31224e10e486f824b01ea16ac1208adf27e62b8c41d8fcf0a16230c90593dd0a6214cc2f7928b1889038e145825703b6005c00080e3049603d431f8963266a2b546728ce7245e131c76b86cd07f254d45748add111e19b4337840f10da2744a5894f081c70a2c12b81db002e08cc1258ad500a2000426380e3087225dc41e88491a6e0a7c3d294b102a204fc80340e3898e20e451e84330bae19c44bb883d1092220469b800502760bcc2b8850d01c50a2e0008ea5002e000431f828b1862366c1258d9f203603d44b1922f09da054408693352206210487e83f910fa16ac0e7428babf2366c1258d9f01ea258c917961b26c6103c56e42319ad6359c38941b387f216c40e5419580723fda06dc03702a22e6c7fd401785d6036c000801700ae01740ca81b32bf208c414586d7040e0d0401c8057000258941a48b6b21090d2676890af0476569a1a0ce9320f243f40188b6a851757e475980f521265894ad3424180023f9475942319fea57e402b8467000208c401c8ff500ae119c00096251b963b4411d815924b108c67498dcd21f9085e23380011da242bc87e80350872085a103cb7b0c7e11d49ba8cb30f8212fc94541958366000400b80db040e2c9c1a082312686211c12084750329090636b863f00023bd421c8ea48463406c7359007047610e4ad34195a686212c079800106920dc49a189c3093a211c037947d006e119c02b815f0f3e065428f91eb142a0f4442580f3082a0b9c0008e931b3a10e490b8a790516090411885f114fa4d5c417871d0eb220fa1a4c0011da23f9487e434181b6005c0d98207164e015c23380011fea0d0438b8ff5000245121a0d01b2bfe415401c8d26836700040d98ba31e81084602b80011ff634d485740178c96005c000821122560d04593838900023ecc1a48e5287130d0436b864b002e0004108912b02c6036c02e863f03a2482c129851d00fe2134908836d0ce61dd42aa84ab084a00644e643719fca3a921b6c6d708f20a8431f9375248e01d460480ed01761d54198831f1c290d0600082112256192c00b80db068240e4afc8eb321be0d2613087d2842b18fc53d86750cf21b4c10a434181b600047e7920b0a3a192c00b82112256058c9a1884b109a03cc9088eb31fca437c2f48b9d095615543ba877d26f6449a108c0db00ba00040d9827103a23f02103c001223906ce00080db2239044611185cc81b700048a181b300e6081c10880570002036c62c8d01099e2dec21989bf21a2044442b80f3241a3a92088c0011b7236ec752908518124e7c8a240db8366010410382b3000203d408894af225600048158ea501b620f47f242ed9ff645120d9c1a70366081e0448207034d0bae0009142857b10cc6fe42118c96005c0d9864b002e081eafc8210818711e403a85e90c7e19e43b28b9d097a011c54080c3040d0846000902b1d4a450c3d69342836700040a3800104ae43420a3cd291d4904c611b8a771739048e0d982351c61036e43088810ca1008611a8161057a0fcc45a935e802f036c7e380db0422048c06d802105d6488417580170496010431f807308e2115c22986d526ea0bb413d834902fa3f0c7dd81310872392a098c017068208d40a38130869303b4a4743419f1239247d78051047e3f444218899057a383c7dc42ed88e218fc36a937500e6481c0459339197a302407680bb299a05f200bc279002d0bae0008fc08247036c77740ed80ee497422b40db81b6048c91080ec8247036c09180ed05b31b74124412381b600840768f47148a24ac09194270756383c12582d9087251d49be823b21c90b6675c8ee91d3208d41fc8adc824724ac0918a44857b1b3490d4123a26204ec23c81231db6417c8bb8051087204347e8823f07e2210c420889910fa0af497a81c68247383ca2487b105b23ba421c812285b344c48b08426824710f4a2940ed8002451a06dc02101b603b433b812304e6069a076d22101d907d6b24911881db03b462c920b03ea18fc23c80012256092c07a8b7b05b21b4c2218cb3127e) (q (ReplayFast.packedGroup 6 0x116e0b1845d192110de2f4808c886b2c9c0464103820613aa1d9c3b30b6616acb00439d8fd60e721e8c8090fc62c2c3fa8b6287970d646c8824f23aa086c35343c18782168c2d6916e878345d42d3916c8767538c8a540d781ae0074a99431186b20d3c188437186e20ecc3f987e116c50bfe5ad8a97162e0bfc5a0416182c244aa1d9cb5b0fbe2d7a1c3caab15760e1c551434980ee0d220a5c66f029608121cec7f10fee32321ccc7e90732329c3f98c8087331fb43f587e518fd0bfe06382fe871b2d945b08b1f165d0e165768ba915d50dde0ce946886eb30549e28ca70fb231fa1b9c3732cbe31ca1b9c373070a0dec636437398ae0dd462d4371965a2cbc3ed8b3286330c645a986250c362d52153c227054e1a8a1b6cb1d16360cfe1ba838516250c466c8824f23aa37120b0c3111ed20584786431182c60574829424796922b8c30f8b4c81bb0374610838d18c20ddc63840dd87d60dcc610408d811a0372071c33f2405030653d84da811b005c86780c101c60f2c00b8ea3002e0304071808d049601cc46e8035048e0c4411d843b06da1b3c33f8a6286db0d048b390912cba3f32188c017018201cc07188dd048e00d4046824b0a6a05b411d843b06221b3c531892b266619b420c8c00862310ec8b393f31f99091e00b80c101c6001c6db8a0e811b01cc46e8e13011a09cc9848ea3006a08ec12382eb08764fca175cf8f184a3e7a123d04b214a217c7ed40e3802e038c86742178ee20da208fc3f10b522632071c0171d460304071827b023e11d46d08c59002e18fc10b843b227216bc03984570a6e001c1dc881711b2236c4dc80f323f62f9c60c810d1ac5085e060800701c609ec08f863f00e611d422b85370dae2cac9ba8c18823f03040718da1002e047c7628ec71d9a316473486cb27f2010446c8dbd10da4a4c73f411f8182038c6d08017023e464c8cc8c59209210ec665820788b6236a0e8c10d00964a3208fc0c101c6316400b80411b7a047c21d81d1227640a437b908283a3459c81b949f2121047e13d808b0276384c609877508760d0491c88d911b626e407992e103a1038e10380c1000e091c08f801701c6030400b8217048e3fd40398cf3000e010431f847508ae14dc69c928b16f63362071c03501c6446a08fc63f00e611d422b8cf30dae09cc9ba811e848f085c00b824685630baca4d4247a2723efc1e0913a842f005c75180c1002e44e48948e13223608cc1e383f10b5e10ec367898c83cb18fc36984431425068e7128842823f079433a8a4929f5030606080dd802e44da060c01701ba3ccc7488d99023e001c21d81a321ba50247d8807524162374299853121e64a2c22e86c516f643e40609018834710ec79980311b32001c3eb839903463ec4ad886cb245e43e20f0c19102ae065206ec0dd040d03062d380c081bb03741b640e38d9e2b1a06ec43b023e005c06e845d03c2085c90580e30316094c7e68af1077251ca10bc00701c6062c12983b31b9e1e9451a41e188ba00d43eb83990b520d8206ec11f002e078412580dd0476258c46e8fdb2812459a06ec007002e01d490580dd11ba14742998531214a379c8b3928b1f2a25a46fc8b7b108e0a24024904b23d231dc4fb41e1806a047c00380170fae0e644c7884b01e6068c11d93711f7d074601a894b1fb5068e03a88dd042d038e11d80350346074407183b883a335346fa411f823e005c86740a3829a1494051411f823e005c89c418b887612c208fc1e106da047c0c581d108f201d42d78039048e3e541888e20848f10ec00380170c7e373c8b3845718123fd428e8b7b2122320c6b88a7d10921dd446c862b0ce507861b6811f0316074400b85a108ba00e421d837106c1074600b8eb11f2a213c44c8257046a0784a9a8ecc8317081c21d823b000e0744129818b1be9081e00b8ea2831701244e6411f802e081c123811f1d8a50247ec411f802e047c15894091fb63e5442488d912d210ec36c828903163f82158cf95109223642d08e20823f394408f8ecd03c33e5442488d92c523b1c0f0818a840f005c31f8247086a005c12382b107a200e400b8437087608ec1038fcd2b4e4242103c017000e1b5c1ce8fdb1f3e081c6b88f8f1096116e079810d17cd0e7611d843b073a496221bc0171cfe394456884610d72211a1e8c0170c7e0f4421acec51fb210d48b243d1802e147c1e89625087639a473f8aa91ca10f4601c949b11b2236c42480f315a239e44a58f9e8563005c31f82b107a229748b343d1802e0f4431f8ff51d8e3f6c11d843b28e64964365816309ba467a158c01705623ac47e683c122c90ac600b82b1086d114e0258dca886f18fc7628fd9086b012c11d843b28e637d43658261233236248c043c1809610aa158c017056210ec75142b1802e526c46d80f31d460ac47df42479de63d7c71c804b08c2091ca39842b10760f047b091eb14b6062a215c247087647421f2c3e5013d109e43c887710da47ac9ad43e98b6616a48cf43838f120e0a1eac46122ca24cc84843d180ee17d48c943c7a19e44a412a911a87831b2c7b34399a19e0e6479f43b98d9e33021d9cc8521ba096c87443a784fa19ea069c2f902ba034a1cec14d21050e6613091288713168428f8a2d27f102be8b380af206d0dc612b911a86db005c79f4349830205144ae434188ba) (ReplayFast.packedGroup 6 0xf54143824b0d9216a49fb88d91102000475180010d9208fc60392cd0bae433c89c8259085600d4a4442878d924fdc46d80f311be226446c8213137200042d48287027610dc96685d71d4644e45f78389047e10ec89484ab2a3a01ac0869028886f1b243a4428780021b24045942304a60a1c96685d70cba44e43c19128850f1b240008ea30116094c11f82c50116301c5d68851050e10dc283922a88b700048144437837e2dd21eac10107aa10d60008f3e87ab0404000838108ba0f5476683e9006230f21eac25f00021b2422e85a9294630f45a580310b8a3b121e8c5dd25690bfe08689f8843f092c56a41018202451a0fbc16327fa264a084c6ff2b050406361810903ee133c10f942722560fc47528b2d02022a5c086902a83ef24ac1438cad1d49051e1a394d082130e040a381f71a2e3dc468d8e3b0d8608fc574824b098e27d461985e3050e24bc57e924304ba04220fbc6c30702051c263825f15fa0a1c57481f7139d0a1e1258851186507de12f8afd0702051c6948ed70b8a07dc2e28e6b2592213c423880b23d253c4a9189b1050e1dd44ee8c3283ef4e34141414783ee12ac26781471c763d7478686c30872043459d8507152d051e12f8147077646220fbc1f71c763d747b486c3087216945a08b3b169613d4286850b168a2a5c5ad8497021a4f2ca3241f78d86051c12f8afd1d86462411f803102b2169428f8ae914fa2d2c125885103ee1dfc0ed859b0a1a142c17f414784be051a1e5c05701b5065e31981968777147c0ac85a50de90ee601893d2876b0ecc5a543a9821a305a1c2c46b1b95040e0158102870309b48a243718b8a57d21a4c6b10c660a3c2368b3d19521824344433d82ee0cf21a0c7af082627ca18cd0f71eca31048b54313a1ee460c17c904e8623140428594c085d311b493b42c98f4a09c4a7c94fb25e10af6292908885770644a4c90c903290ade3b487c70ed6115a153c40f272a31f2136c0012275096e0008ea2848f0aac5864237800244fa051c77d0145087e12580f515d1085e1dc821684374504000914a842f1acc3669172842b085c5fb807708ad08162df955c83cb112ca9f412188ea04820dac5c51971060623284c88207007408140ff8a6603fa0a5cd1d036902be19380ae828b1b6c3df413180ee0ba2014c537005104462f0854681c3010c07040ef80ea1572061c06f077502be19889ea811b0d048c5846b1fad00a605c84e8802f005c0c0808d0c7e051401486d3086a02bc40280470bd2030c23c869d2bf2088c1889578818702bc00b8181028a00a40468435100a1b4c2f482e106320d3c6c883590592475434f40af802e06040a280290da610d406180ef048e023431f84372aca1e243cd8799173a57e425584ff150220a4aaf87bd0d3602bc0c18c5315562adc15d8aa481df0d646c887ff06ae15348ea821b0d3d030e06180290da610dc18c40c3805202343698437057a127425240a382c629f2014c029002e06040a2808d0c7e2e7402385e9018601d423c920b0eca156c0988a77014619bc1d4820b04460e02061c08d1862005c0468b27005206040a280c30cde17a402395f913060814105834f048e36441ac924e81872c9c09882370e121d845d385ff0709028e33782050752052a014c08d0112079400b8181028a0234014807519ee2374098866f00ea23740468dfd08663fd45938017030213fc061957d19c6373c6f18d131b06061411f80a280530234618863f011a2c9c0f2847512d6005c5ce8dfd0a0a10dc0c0814504da19bc0778029228103be04680170302051421b81e5164e011c23a8ff504da19bc354863f12d60f5412d81110f1e03ba014c047042a00a410f820b0f82185210ac04708ea0ed410a426d964e18fc09887090ec232bc15341118c7e11d422b85370aee3fd433787a1076a1c4caaf8a11022208045518aab056e2a9212dc25b1001093e37e87090f55091e1918333049d07960468089011a30c40468dfd08662e745938017030205140f28753048e094c13b866f14ee1d841b8845a848f023459381e5002e06040a2824708f2023459380170302051431f835901864cdc19183ca848f2e7425587532bf20d6405784ff266e0f448c88ecd1fc250247b341e5886e005c0c08145011a18fc0f2866f040a2c2411182470f1a1e944e8863506460c4a123c08d002e06040a281e50cde10dc10289870b960ecc12341e5886e02345ce8dfd0a0a0c620c0c0071bb90516046863f069211d40a281810da61ef46988cb30ebe09b415385bf03c909b636b826d0cf506060468c29028a18fc21b867904ee103a0a2c349011a18fc2438b9d0bd230c4afc84ff1fea19e4283949304ee06040a284b3950a2ac40e28aaa894f15fc39b959124d90d261a486d30c7e10dc33944a5966e581456f43d5a2c60f547e643c187823d7c78581491e3d0f060a89028815f458c7a680af22c9096e894825b22350e16696869e84b7096c79f4103894e040a1a4c08d1862023431f843729262e74afc86730cf209dc1a483850e861a4c34b8e292abe1f0c5404385811a18fc21b9493086a19e413b825309fe129415e8017097648c422d838517fe0f0411f84b28977023415e8017071a116a259c58d1d8512c65088bfc88b746448cc8f67233e44d41dc845a894b0234243849d8a0a2e72243cdfd0119)))) (q (q (ReplayFast.packedGroup 6 0xfa42d4837103d5085641c8433000200c423d805d09020d8446c826704ca21246d989e302ea04fc6218c4720ed00a6150847900ea16dc29793351382260432284d3005205e40cf9599122e0852014c07519e614bc23c85b713024cd432289c1098e49d415087910f3a4c5c1d783b709c600a400e80230b261094a93933f24e2090c16b44d3898e49d44e8922924e111960008de308ca134c8c9845d0b5210ec3608967177a515c8788267209200948c044d388ca0004150819f2c2a14ec4fb9199004604cc09d89e31092236421d958488cb00046f182a100ea1f2c85189e3015a211c424919323d22364232904908761b04ac28483233215fc2c444658002133c25f843b12ce43c46798c9683d72ef4133912e838310d400081f1019607ac7df8001006211ec00b84610096119421d91dd2742149cb2581c12346466c979945888cb012c00085a70ace099423289b32c9a44ea232c04b0002119487941eb88f6000400b8fd9232a378c0f589e31bae4cbc40e87cb230243c4012904883d71184000847b002e4654423884923d623644a289cb293207ac144818523264a5c8cc445b827e278a11bc4d30a6a05a46068ff283e3032c02e823700ea114c21a800103e230c422d8def21ee30ec21d91a50d9616cc293945711b2413c424961b18a2460a22dc5bb2b36116a2ddc00100ea11ec02e88390b0e236442489e302ae04fc6d9961b2c16360a0f8c001098e16ec61985e3227e000423d80091bd6161c46c884913c620740ab813f209a44c40f890a68b7700042dd91a1183643da2ddc00108be1ad4b018b20894b1ad425245b58d6a0434252459d80123d22252d42117cd08de065859d08a6129400085b5227e000411b8c31227908de00082368b6b10d42d3c52f0b6e270409d959313c516760008fbf0096119413645118bbe1794263851126624a2a2bec4d327710f7e1ef82148af3011c64b8a3709de1082065c0cb09d113863958a3c8953190c56484a88197032c12d442b909221b4aa193008457061c7cd40cb8456032a0fbc5e503ed08561b4876f04290c766298183157508ae22f847b04560c7435784e11256094c137842a89c311ec1158009063910ae2d793ef14764cb218ec47b0a520c72126c75104990c7618e8ba322790c762be8f3e845708ac0008fbf000210d4445823797e6433a115c22b0d5e117ca63422b8afa000489e8ba31e7d07de79880ec819708dc06585790b4e07dc00085af08f6150c115842b063a24ac3e4826f1a02106c6d9431d80023c7c7b08525133a23644dc963b0b3a154c7b384e11eb108ae000843510ce44ea0fbc00103ee222c79f41f78ae611e423d801700ea150c0fb8957086a24ac02089cd0f9209bc043822b00b234045bd84c5035626646d9831d29a20db2215c13b0286055478f9233200907de00085af0b6a16ec0fb89cd0092106c21590cc83ef3ccc7ac843b0d821e0c0fb45bb8276056c5228f588b6b58dc79f45798af2169e000847b002e44f2262c765194211fe92093ba83ef098c23f414984ce07da065c0cb098a05242d38461260a11ec00b80011ec5169e23093051e911316262846101964c1421a44c5819615e477740cb898a032c2d7814908c2596493b843310aa53044dc93768293000423d85ac8197131432680cb00023e3c2bd841b1fa5032e08685af015205240198525133a236446d88e11372218443680f3093e58ec2a980cb14522f9c0e782fb14b22442262c05d0b4e131400090a9000211ec00b90a6898b16d4b1b847b000216b402584c5286e413a262c017226237ac826815b137e12ac26b84c52506476c8cd45b588f600cc2d7860f021a36042d6cfdf002e3f722d3c5a70002420a2d3c5a70b5a106cb1b87dd219a29bc0b290268b5b58dc20d8fbc8b4f58dc3079129083716bc360899d11b226e4109841a8b4714ec92f458d8b1a161a103c2070b0d163646d80f317cd162e28f96068b0b10ec3608b6e89c31dd4270457f830a4a5a2bcc579260515f622f93048af321247ad456788c22ef21dac5050b960ed22aec40f0ab71ec4598454f8d62487c1478923112a27122a3c15b0b4a151a2a6c6b11119152e29d92c48a8f06444fd83c486930d247ec44a3a82a180462784250662128a296c77b0efa45da0aec2f902ba032a1a4d19527ae213c49483492329121612f848500f911f623e8c031e8d141637780170dd9052e0008f65232e052c791904e88ff3e9c2da8447144e11fa278c7b51771130e3d883650f4d0d261a49196890b130c427431988a208144d342118b4208420a5c48511b221240008def232e0c64a1e814b23050fbe01c86a4812b015c35b8257046a02521e9cd5d00fd06368b8800122d1025e4d691f480ab11ac2d2851f27ca015447c86332c0d01560c8851f27ca056c47c890323d6234cb03849f1ff6014c04b85810c6e072c02a818d07a60fba080c10109d74474274c0012235137601a8c2689b722fc32d44d58d564fd2264c43924f9130e4948348893b05bc29a849c89774ef4423936e894b00047df449d932e4a44a5f936a892f1b0c162448786520c9c9b444658876592a229c00122710a1e23583d482030a1c0808437800244f21eac03108a50a1e1ea810107020a1c0008ea30d924fdc46f8899000208fcab0833da2520cf48a043898ace44a2143c3810202) (q (ReplayFast.packedGroup 6 0x18ae0008e0a8c4b000471d461f80023c8230ec0011ee1186e0008e0c8c2f00047024615800237ea307c0011da5182600090fe8bf300048c645f58002451a2f8c001235d17be00091b68bdb000482b45e7800245ca2f0c00122d917560008dd08b9b00047b445bb800246a22dac0011bed16ce00091ac8b5f00048d345ad80023daa2d4c0011da1169e0008d688b430004815458d800241522c4c00120b1161e00090528b0b0004735457f80023c322bcc00120b515b60008d6a8acf00046b2455d800240e229bc001236114b60008ed48a4f00048d54509800246e227fc00122dd13a60008dba89a7000480344d18002421225cc0012161129600090b28947000483c4483800242ba240c001215911ee00090b488cb000474044618002428222fc001212511760008ea488b300048a14455800244da229c0011f81113e0009148887700048c744378002462a21ac001208d106e0008ec287d3000487743d180023d721e6c00123110f1e0009162878300046ef4389800246421b8c0011d9d0d860008ed6867f0004759433d800243f2189c00121bd0bf60008e9285d7000486842d7800243ea158c001203509b60008f3484b70004880425180023d3a120c0011a3508860008fe8834700047a0414b82963d12033c23b0bba068c033421f8efa1572108c1870f3d081618c8797104d07c688c852d224d052e3da8f4a81f705d407d411f9372160a071c26521a90006000825a805316642cb8537023d001e3748100800300a4000800701c650247df411f8a7215e2003c029000e1b2411f843b01c6097c59084b9029637d2071c00101c63cfa088c4c700ea11dc29785b724ea270422b8775027618c447340e3887611ec07180290002001c364864b02225104375848311be22641c44111800e192c23d80290876000436481110dd6120c08f90ce822300a421d80e30002001c1b790cf067a047c29340e3887600a411f8001000e1b240f8913908360444894810d01c507c621d80290002001c3649139219e047c40b418b8a6e081208fc8db01e62364440823f04b200d41e84111a75a205a071d5452051030602f8a84800f0004751843700520004159847b002e001c088811f1bde010422780e3258243dc0f89183062608cc12a86cf14c6092c5f593e10cda030208fc111000e00a400082b30d7a298c020844f258208fc12583c728664f847df94b700020acc1e386bd0a120004894811f22750446003847b002e00a400081111eca1b3c618843b281243dc2d6818b120e37e40a5c45924c5044600380291862087a003c00108f6005c89f80070112001c0148001219e00042c3858d11be2264086939920523164894400788f6005c0148001056608845ce84ab0222233c003919d232e1684367814a800f11ec00b8111119e08846fe8433173a12ac2f480290002001c35e95f904823d7c6898f611e162b2415882110eea513c7ac42418d7a37f42198001090623644249029268644e2088c2211bfa2e74023847b002e00a400080070482465c6f78f65006257e4a04904f09fe13bc2d6934300ea11dc3b1884b0aee03cc54089b5022201242514241844237f42198b9d008e11ec00b80290002001c35e95f909fe13bc1208d131e1608fc2c38033281a236c77980f300ea11dc3b189b50aee012454084a30221090635e845f0002120c46c88d7109247ac4f18a4307821d8c7df422188f6005c01480010442465c87b8f651f2a212446c85af1c410886014821f80023cfc867845f031508561598b57050208fc10f4207856608fc92641eb837e2a2a0dcc13f1cf103be29a816d253e09442b640e98e860882014c4e90052096a065c267048100a6065802901d211ec00b843703d6081c229888b08f6298c2eb800100824acc00b807300ba07c47df8479139a255c4958049148a06142f68253027603bca6084331b6640a40868fd1107a2104109887d038e0fac19f836d0cb6157c0dc40ef81de1c1452b420783d600042c2902883d7249c22940e98052032c0748ba3111601042298927253e00040f590772032309487983cd0a1107ae49381ea83e30c5c26882fc83d7000489f8207205103a601480cb08f60174020845328de4acc2198db314c6175c00081eb01d23f7c7ee8d39186230ec0718fb11fc23e3c2d985b481d34d3c000946f0866118407491a11bde42a461880e310be07c2074c04b269e51bc219804101d2000410a8c31209a217c853421588c20004a37843303e2217c08690a71b0641dc2528c3b0b6642aa0f8d00508aa4062074c173130a2f8407441eb800251bc21984c7008207c47ef8d390c661abc0f594832b5e23641298263042650fc7d882eb263216dc7ed41f1800251bc21984c70096592c0f8919d130a16dc827931110be42a20f8c461000201040f594832b5e235c46d825323d603cca1f9277184640120f5c83913a24c2421985d704a656ba074c0e922a9070601a8033203903a635a80e8815b00d40199022805307c40e082a1086a000423d8017019601740f59195098e00a48cd845d015a16a48538237209a04340a893531d7a06142198de513ed07ae23d805d019607c421a81c10002005c232802903d609b422e8215136610cca3888d91092588210ac0012c062ef20f5c47900ea000411b81eb1bce02b46c141eb800225942638001042a) (ReplayFast.packedGroup 6 0x127c7a681b31ecd0bf60138055229a383c910843d29020bf2241c1f71db50bf675391530293526442c887d032211ac2d587d90de6043481d40c5832211ac7878f791c7a16ac08686f280ab11c4a6e4027870201542418079002e023c0c88149035212ec17e813b027e1a4c06284b90902526442a802710924cbc25142fd88d62a7c17e84da89770a1c22e42fd802e05d432b85f508d612ec53484648293133c022808f016604540a4813b02ae0564073865706e216ec18594990e1a0b5a0a4c0b3032211ac26784db050e147c2d2860f0292195c0b394d912b20bf408382650edd136e53483708907120c1c0415d8be2131c4d9841f067a0074132815d0cae05bca9194b10f464bf43298aa2890701542d0819108d60544054ca6908b9015626d80a900aa498422c83810cae005c2fa93e511f247aca4c8bd508350d7e7f189be80ab02a426d80170cfa023c2d686350c6e19342e6846b0322147c2d284830c3e06a43af8625009652644048a4110b21f44484805506bd120e00b8635099e02cc312804b2932215442b89b901e64f9432b816729b2256413681070476079a054c4db0b0a16a42d78483015207442d045af802e3f8c32b85af0702056c0e882bb0bda169c2b380548b5f161c1e685af006619ee21c8a1c8b5315fc2d681d10b99161626d80170c4a183c2d483710b0a106c5ea86571fc6479c23245558286134a054c587079a16bc054848086e7049ca62837289b7136c2aa8927011903fe025920d05d502360258839086602344e884c707a216b412086512932215c07988c7241a132413684d9004e27d42f18657125e380464b80ff0c3a0aec7f8867a8aab150c3b0862489b7068c9a786c08883106c23285a9015216121c8d303109a484442580f3108e47ac42788b910160564018804b04ce1e0c26d8441088e29a49f88053029215540de81bb072201843908a2a8d8b055c1c744e78b06111c3e041159286045458844b5a2ca3ac41439166893b18c43f1420d89ce0832180c46700ae3ea2013c4cb0a86010c0ed80bf011e0dbc185849d02ea06a436280e715962b140138721159a12d4180462780f21b14349879e811b023c233808c8247048c3134835802e17d2417c4670872309a410c7b1081e449c9ca89ae902f4e543ef48098b960ecc5674805924e068a401c23f289621ea400c4332a411fee2d2885c87ab11ac1ea90488ff3015c38b914c8c7b10e431e47f788721fc69288c228fd7188403047e9a37645dc11391c28fcb293483447938b621e4a113c10d03225264864958e841b1ef436d84750d46089c14d89150ea208323f1c46b0322169428f8b0325851f868c987d92331087e0c6865707e216ec10f85ee8fbf195c3d8840f0ef62cc23eec18510fe086a3edc05708ce11644d584d0815302a409e88348fb30644a9240bb802e11c436a863f196602ec71447d785f2319a23fc41308fd1f2e03993348ef71dec3c185b28f8f27d412287128f8b12ac47647c38d86177403289e72af5184e64e8c990c2630123e0c7790d7e195226dc0310f06136c4a847ad830e10ac3d647bfa646115a138c46b1d960f548cb41e58c7e005c23886d526ea36241388f1503ca4ce439592a888fb0fc4159847c818b031473c43a5830e0e923d6c87903650e960a1963b112606ca0efc9b90f06077c51c439597e213420b2c25f034504de0b280b3074a0e5406f81372a2111f6141847d15e51e8622e93bf03451e4e1fc87792a591e4684b885f20791e3e23a8aae890716a42c6885f09051e2eb1b8ebe86831d941a047898c8e19144aa84248b4711d42d147858bba4834975883c8ee300c47fb476f94a601fa39fd0670e7e443a3b5d21328851da6344898e8ec7057488c4761924e0dc2123c6e90d6e091a3afc14302b2187a362c1870d891d7623792008ea71aac5ac47498f020baa39fc15d225d1cde46890a68e6b23448ca472d80fe1c6e8f288b28d2f054434b470da3da4cba382c657053e4e72380d5cb260118463088aea8dff183c3c082fc8dfb3be418b873527751bde51b868c8deb4a1c7b146f3a366272a378c18506ba152a377c46f153a3062376d2d110aa4ba2253d547094d131603984c480cf00d40334341808e0d02069c26101a503563e880d488fb0acc23e41e588a2079236bc7010dad02be18f80ae820714f49e84027804e040a33bc677002d1bae8f880168dab1b5400b40d3806e034a06ac67d01a9008612a80208dcf18cc7a440a588ee0292260c04709811b663b287a68daf1be437f86fb09ae325a369c25f0be90096274802509a11b461558b06890b2534ade41ed9d621214764415d84c23384427884b110e218c0f68b47243a00e40ae46cf8cd61252365c10d0d9300d402582331c0d1b160c884828d83168422e885f09a11af615884a310be0bf235cc3e30a951ad6147893724fe50ba2dcc191030e3c92279c5b9192905862798a42800300040b042a580020a9207ac00101e9069e00081a68463000411846af800236c234ec001137907f600081fc8d3700046784697800257fa349c001104108960008224853f000414f46898002517233fc0012a0519ee00088b68cf300046724675800246d2339c00119cd19be0008d848cb700047014657800244aa328c0011a2d19360008d148c7700047b746378002346231ac0011ed9))) (q (ReplayFast.packedGroup 6 0x47c0e6c43d0dba087208fc2b300ba008400b81cd0a86047c0d1807319e6066c34e81f7099e12fc2748c970bea195c22a82eb04c613440c3852505c6117400991fc83ef010466c419ba4c21b0208fc1cd0042068c7f1865702b6168c29d801708ea066c3a3865b0ce615b44c58981218a06142cf811f0c35066e52e86450b46195c03b8cf30a76150c00b82b300ba2a04a608f91277610cc8ed8c970e4a49042fa84750b42066c0fb859f10a507de0cd859f0b620d843f8838883371174175804b0f09039e05984cf008a14ec03b82b300ba2edc0b389ef07c20f244ac80e703360a6c8e983930736086416a41e5841a43120e6c2b300ba009c062845901c700844c281a2818b01542e6848106e2217c2c34055802e008423a85b70a5e131c93a898100aa01cc3e5951f277633cc32289c70e56062c38940558afe189430f83d1087249ea013c021004e133c1af85cd005f16dc2be402788b2008429d84750b6e4d3c2bf86250fee0f42010c021004e00bc238814902b248845d7402f804e00840628e0f244210f4017805501c608242d881e5006e4d0c0e68847109612ac8f591e901e6107c16d804705f9079681e87ad2015073615e935681c701540178021018a009c7079221087a11c403b86eb0922123c101859f01c641948e48ee122f6070608683f907f5038e707922101c61f9481e40e39c1e10f42389343109e21344059211039a107c20e80470bae139c77291270752444202ac02f0042009c23880c50292383c8ba91bf07f211c40a49175087a3b64375849123761aa45d281a0805f008406280271c1e10f42358055050e4ebc255841f005e372c9808057109a21f49b987d91d9901560138471004203140a48e0f244201540714149887a30fa071c0e320c640240e0903a81c700dc38b881d0016213427c887d212a1f6485e4055818a00840138e0f244210f402a80e30dd6079476d40e38322383c5d2807f07a6213443e87e122c90316013843d08e21b74246859f27be008403c8e0f2442023c07181a902f603140a4820903ee0bc40189303108e212c42691eb23d203cc43e9211068a402c85f8a9305f90d160c394ff21362df217ec04b021a431c030823b20f50bc6737822b1d0907de7549303109e2134405921103ee175c2734209a18608ac83441f7887a11c436e848d0b3e0acc02e8e0f0842107400d81cc81c710f423886dd0566017403b80c50292038c0fb915501db18fc9ba80ec83ef10f423886dd091a167c159805d0842107401784ab097a1334980884d2422154428e84570c7e386c4d340e3887a03140a4807708e21b74246859f056601747078ea92606213490881cd083e107402385d701c633543bc9158839b12ac25e84cd0aa24a6428e8e1f1375052636e8471275e12742558847083e00bc98040c5887a11c436e93df229a10f423886dd27be4884235819114d239b438b80571d8900860138e0f244210f42388021018a04eca40814913fe0104a60922b011612ac2eb8253039a05540a1815b20164004808900311da2de480641cd83ee0734816885f217a217c113909483ef39b409e8e828293488421e8c3f0401031601080271c1e488421e8471018a150ca408149298212ac25e81f705b61e441788a4502fa082417e906510be42fa17ec793021a0e9480542f1a186217c83442db9cde3b9475b8e850b620fe40c3886b14d507de0138e0f03ed0826039863f0daa09ec3df933883ef10f41044149804e488401080c50a86023c0d485b905e1031601080271c1e48842388ded018a27fc0a48ed9039b42dc42f905c829307340a4906310be42f20e6cedf1d6a070474140c5887a031461f8f72818b488421e8c3f018907063ec893510ed0086013922100aa00840e0914d02aa40ba0e0c08f004204ec16d80271c1e488421e8471038205540ad948127060104a60922b011612ac25e85d704a607341a291311abe07da0e6c1cd293221544dc872f2069073673288ed1ce90706047802102760b6c013805500ee383c910843d08e2127c7a194c1245612f40e081cd017607963f4905e839b33ac24141c18276022c129843d2456175c0c88e0f24423a9ca4c885510b2084c43e81c1272a07348318153226907362d581cd021a40ec52f90428383174c910902d24420704a4c885701e6012c086966100c1008601380551c1e488421e82fd03ca127c25d8027087a530425e922b00aa383c23884db0a7a012c01091c91c3a387c0fb4021887a530426684bd2456010491084710b62156c31f86d5152636f49ba80ed225e01746b780211b45156e03b84711c32386c8bd9065134e0fe4019810d08ae073c29f887b0dee37fca25453d99da33bc0fb8ee089b748ac2eb94c10956456432587792532240440584db081e4e542ad44db82d6022c1298a61224112ee7a98f111efe38fc1fc80330b62012c0868803039d127e6f68026823f04348fa86f310f210fc08f41e583ca5204104d4c10956064453f92831206012c02b849f1d9a06cc9b941e588e20794375849109761614255841f083a011c91f824b024621a457687791e95079603b84710dba082426d85850c7e115c9ba853d0a7e07dc0f294770839161672081d11e25136e2d28191093a21dc47c81c913a63c5c0868e44893b47ac469849d0b1512ee2d2851f03224a0c2a880571206) (q (ReplayFast.packedGroup 6 0x449c1c980d522d645f402b85ab26423aea06ac0cb0b860e5406a9166872b032c2e1803700ae3fdc38b90970292131c21e96471d6e27c4871810d02de1d8a1c9c345019508e60658239068b11bc0a4423981960d142638238868b032c07cc5c70292131c21e9647089610742b48495101a042407c42398dbe4c6c225949484231cf411c415d8b4a147c0c8858b0d064b0a069c151006e0842065c45d24e6012c0658021006e0574a4c8537068a149c2638b9d24ea096c3d2865701a61c121a2c10d006e4d0c69d884b086603cc6fe806104cf08ec12d415da50e1152065c5f5067e032c0af8037103a213c423884d101624a490886330b160e0422a846d0c661aac39d85db23d6014c2c588c300de105402b85f32bce4a9417386870862148429181850f66136426f859711de16fc41f821b0bb2139a065c5f502ba0a7c32b84590196212c079826700420d141c9852d04b6012c0694393a8761bfc94383e8868b131c01089b3186610cc2eb8c230e5a14b20aec5f502ba11620fbc4bd1f210576010881d108e230c0ae852d0dfe26cc219834482bb207442391e923d60544010804b021a34eca4c90c7086626cc1c981f702b90e4e252943b0945034e425886301e6213c443823b04c20be490680d3000a10cc5a3439191a2466a176c04705da1bda1c7c021227d0d86010912486bf18cc3558c3886bb057c6584345a83a106a19fc021089d0c660108eac85fb195c178c5f504ce068a171c43d0d190b6e13285dd0e36020216ad21f129a267a15ec6750a5217e214dc59d0c690a1631d852907a1083629b8529086d05360af814d09a508260aa8554840b0e7c688817a83cb11dc92b411d801a04720d3c0f310c64a520cdc233006a03cc441948900c904ce358921f07e2545a08fc46b03221feca4c40e78fa610d2064cab7076e2d72054c9a526861572048c45d08aa1f4c175402785f20c4a010c0212c9e115400b85f50152024401380c504be0e52062c45f0ee20cfa054c455002e17d401380c502b2008429d80a9012213aa062c0270042116464981f7034d02a6526825f0fba0f4a013c0212c9e009a02ad03f1d72217c84c4027802e009c04880a900aa032406283c7083617e41f480e30096340493084330f86195a071c41b08c2217c21a40c987a201560548091002e009c2a1802108ea119c0d18055148a10cc062824b01ea066c32b84c515da1e0c25c860f0c12061c26e40c580e60084679808f0082121c5228543284e05f42749428815301dc0478091002e009c2a18021034601047f1892b090e2974679864504fe02a43a3865b218a205a054ca811f22325a02acd010a861f6c2d040278042593c01380a9018a01541e640c5804e02a432b8017012201542f0837109020fc493c885b047e22642dd825d092d0156010808f0b6e14bc07189c100aa280c0bc40a9815217342da9261018902a601084c701c6547c32880548123047c03c8021039a005c07380910cae1a4c05485f500f2150c0bf81cd0d26257432b801708ea099c3c182048153073400b80c9039a099c03f884708aa07348f584751a6a120423285b70a5e5152048c021039a005c2fa8021023e039c05481cd0266082405481cd05660174106842b10aa07942df87bd0db610149b688270f2e0c644b982890122106a0f2c1e5039a086a106c1cd08c108260c3846083cb14940ac85b10ef2568453e88f9000647a4af44133839a3c2426840c98972183c3b885f8815303240e68133015211840f284590b6e14bc4e081750869079628b843f057903260e682b300ba11d40c281870cde12042db852f098e49d446085950f4611ec27180c9285904ce09d813f24ce1202054c4670151039e01081cd002e17d401081cd01ce195c08f820902b2150c03c82672886213c42688b910fa04cc01081cd03ca1d1c862861a83cb047c1048021039a039c32b82672886213c405878302b2150c03c82b300ba08340c180bf008a0a140f286312b561e22142c3610c560e42106c1cd00ee005c23a820595462aec1a0828482670e3c37888e881cf047c1048021039a005c099860f0cb6012c07385ed1a7610e42fc4133839a0a6c1e08159039a0acc02e80e7040a168440e8133109a12ac908820c82670acc02e8205053614ec0e6806f103a213c423884b109a202c079921105aa086cad0843f088a0b6c2eb81330866308c20d42db82b2139a16ac81d109a4844159805d040a05640e68185057a574410d42058b7e1ef436d8405040a079215eca6908350a6e0ac853b039a11d4233829b0ce6262c0c28a688537073407385a100ae119c0ac853b039a00dc40e879f109a0614908887f053612ac94c8361057a34ea14dc81d108e14ec0ac805708ce00dc3cf818510fe2134908884f101610540e6806f053610cc09985d709ce0af621c83608267108c2cd801d0d1204ca14dc0790f4104ce09c8133073e0e8c57b8afb1602193cad4420da532086a104c11f0042073400b82b300ba082432b81a70b760dc4133898f109e211c45c91eb041a061495283cc841b195c00b85bb04ce14ec03c854b10fe08320d3c65702ae14ec03b84750b6e131c93a8cf31fe226047c891db192e1cac0d3867f083a0204219884710964d1c079841b184610d2106c5b306ba1b12104c021039a11640fbc53b0b6e05bc4e0411f8042) (ReplayFast.packedGroup 6 0x132c93493b9027601ec42391eb148603141e340bf8566017404a80db097e0094047802f0b6e132c9dc9275271e01363c682f4805f116400ec01d0b42117401295f905d6056491184332ca900960268025021e025400e80bf0bda00bc41c85f9097210cc486404d804a01341a2809482eb1d94afe404d88ba043c04a80250c6606ec01885b7099614bc4e889c124ea175c09d81750eea01ec32b804d109d06ee00e85a1017f02541a28025821e023c01280bf03760a3c910867d048d06ee01284eb244202fe012801d204a06ec018810f0096007405f41bb804a043c00e845d022a39c47328b3d1952175c1718738822b488422e4025822a009400e816fa44240b208ac459004b009422e801d2442398a012c0250bea488408a8025804a4884087801d2606211c46188d12051009600e85a10062043c26a8657021e18cc3a495cf0049043e19f80f9ac9e025206ac46f0b7a15dc07c40cb8da613aa05fcc372061025606a9221017e035404a816f003a404c1439647205902fe0658095017e043a08ac01d2061043e00e96390f02413205fc0d51526488404a801d017e043c08a8287203d045606580952c7202fc06a8a9324420254065801d07aa06ea05fc11501aa2a4c9108095019611b400e85c30a6a270409d80bf0377407cb1c904a822b03549108115003a3ffa0b7c01d205d045604a80cb022a211c8f582e8822b116c04a410f803a40b207cc5190e2503561c0809501aa064c065846d027e29a206ac4d107020254065846d011e035406d84cb032204544eb804310aa2124087934b01f1043e32b815714d103e63b485f481ab035422c40db803a168206ac2870129034e28f8304812b1174751801d012a034c9108e7081a74884065801d1cde015c00e806f1ff621544248d3f265e147c73096471cd9025602b80cb08da00749108a931cde398406980951cc9034e00e92211526398401c8cc7198a1b8c6e58ffb1cda21642e18c3b059221f473a81e11ccd032e18c80210062012c00e80cb01a62dac83392210a6d034e18c80210196046c018804b01a6488426785370a4e11ac9cf8193107210ec42b843301e6485c97d8267020e4e6c31340d3819600742c4906720c24e7cb238857204603cc7f2904e8197007404780d3019603542c4906720c2170cb2384c70a6a408c2b5949902de2154822884904c24f8a06ad221099e011408a852681a71294910900e8197012c01880cb003a40ca065d221070a14da055c5ab057100de21e82ec803b02ac00e80571d450076055836b006e032c00e964701a61c5c89782611d2d034e06d8ea8803b032c01b801d0a6a05bc2e189c0803b007423680d301560dac38b8e84809b202c02640ab803a012c1b592870e2e44ea01bc0371d4e007401b92872271014e21e821c806f089c2b9801d01aa09c407c84390ae600dc980884723d628541498291118611b402b821100de105417392a500a6213490881510156043c0dd88ad11ee17cc21884df2792126c2a840ab806e4c0442382f700ae01bc20a82e7109a21f44e1822b019611bc23682b300ba054405584ab095a107c20e801b008e0d2428e83390a92151422b85cf0b7a087432f94ab0e66319a1a4c41508de579c1b386310eba2a747438cc9183102ae2b980372602211c461846d00ae0844037841505ce47ac50a8053109a21f442588631386032c23781510c1a0334055833906ba0d9c3ac871f0c721a0441f92cb08610ce68f58a1505260a44461846d00ae084420a80530ae6111c2f9843109b2137c45388f70b3e22b419c81ce81f300dc980884723d628541498291118611b402b821100de1054173805313864ed49a886810bee0d9c290852309be23bc47b883f01f222b217bc43d019509c6065843d04e2012c7514271806e4c0442580f3109e202c113801d0196035410e86e30dca44f47519141021a34ec3f595bc844f007401b822704e24c04423913b02bb234c8f5846d02b909c6113919303220074236815114d23b12113c03700ae007423687f91b964a1c754401d803a089c138805700420bdc38b91bc85ef00dc02b84671b964b747714271844e00740108270844f007406580d502a200dc1138021232e10f4980821d1d96213c425884d0dc61b94025810d101603cc90891a1234a34ec030862109cd089e010805715663ab200ec0cb068a0544010801d233a3b2c23580bf832229a200ec0210196054401b80bf08ce015c7fb843d098e591c20f801d0e2e1e7c8608ee3030a0434505816f0e7d03e608784af05ee183206ac0cb2c9e0d2402b80f908da035401b839300ae089c38b917487274c046e5884723d64814890434981f2035401b836b06924c0442384b523d6290c1e28ec68693035401080f906d605440658037011e45948c98349078a2a4c42a90f110921a921b5d64f019503e601080d5019603e4b27827184e2467207cc0f9004200dc23380571b96032cb27915683db173c54040f98042454406ac02102a2032c01b80d501f2089c1b59647292207b467e808086d7032c11cc5c30292131c21e844b083a1b3c2b44227851e0daa07cc3930196170c11380d5098e10f4b238149083a112c2b484950cd603e488b91cb234a095c1e5422781aa032c11c843d1e3a46741138eca8473054402b82390726455a11cc7d921923fea06ac1510472))))) (q (q (q (ReplayFast.packedGroup 6 0x2e8c001805d1ba645d421e846f043902e6025800f03b6000c06d808f00aa2e8cb30949910ae03cc0f3810d02dd015602a809581b627fc047c08f018d024e19a832302321462047c003003a3d0c11c80da809b000c22c403d866a0c8c08c8db4801f00f400780c50be900f6007803d01120132042c0b909c9015e001915080ab000c8a7404d807a222c00180212c8e470476d917702c21cd201eca93018d003e175800f003a3cb2007c9ff21a6000e061804d001e000c02a8041087a593ca608421148a4f5425585d7027600f41389158807b030cb278055007a455202ac0030a3e015c08f87b503a200f4061800f244210f402a93d520d9015e0c885a5018601340079221000611b42a1843d0f9224ac9ea963704a6015c3198095123644d202bc03d1d55015600780c3087a4f540c89221000611b404a9034807b01345d1800f800600f40698085126e215c463800f11a23aa2007c03d0006021449b8857118e015c007846d0042030c0268073011e16f402a85f308621364133938f08de01cc020843d090e0872042c0d3010a3b1c007803d01a6000c06192211526412c36590f2810b3a8c02a80c3000600f435b800f051e0134521823f10b6226416183f908de37cc6f8843d0439015606181eb001f000c01e828f001e3aac521885b1132015489883f10d6e50c202ac0031d56290c42b88c711a2000c7558a4310ae231c0268a8704a60154ae2873680ab3aac001804b08da030c4d592212099003e01e80550006228c2a7804d001e021489485d3219d02160f08002801f000c5218857118e2344001800f2105015601e80030d6a3a8a01ec03d03e206a489385b1000611b402a85250286061c00784271d7247d481f4055a0fe00f42a181a90186043c2de81f103da013423791270b62000c236802100e61d7429d826702d64dcc0428599030a024c42c887d01be01541f581cb02aa409206fc6d90eca57ea02ac0210352043c061804d00e616f4133854303e207b40b58085224e16c402a8374810b16441f1813480ab0134061810f00e600840d485bd04ce4dcc2a181f103da05ac01e91270b62000c23684fd0bfa06dc1e183bd0126094c1f188551766084c0aa955b207d00f62a181a90186043c2de81f103da013489385b1004201cc047803d02e2021402a907f04ce4c1c0598bb7026e16441d0839b06ea13f406f405580aa07c602680c3021e16f423781a9224e16c401080730a8615dc0f88c5922324e54207877d19021eac524824f0e4631e463f85fb0c0a31ea0f8c2910186043c02680730b7a06a489385b10042150c0f89119272a103c0be877d0eba320432086650cc217ec63c82a70c0631ea0f8c2910186043c237804d00e615dc2de8dad011e05ac9c7843d245607c437742918186043c2de81a9009a4fac89385b122324e54207815b173d033608680cc84e3121494c41a981a64484061911b04e248840d4805581864884001804d0236003c02a41a99d3e000c2f980c3250e06ec81f8185035109c606181eb887a4f3a0d4d07f08de14eca6d87b30c661aac0c0410fa242034e0c885a50ae6000c2368021018601340478271051e4a8c2a388591212034c08785c90da1043e89a926105562b0c0d48c0f106e043cae181eb160909c62b9804d011e0a448129261286e44640d482711d3d0a460e88e9e84e3056c0c885a501860aec56785c9224d07c621e80ac83db07c441040038042030c91090330a86000c061804d06324884010888b2c9e10f49ea8ba30f9258dc3d894c1099a0c5c13881d1221e471c8978779281d000e1b080c32442000a056c041084207b4a604003871e0c64001804b08ce26ac010908d071e0c6421c8003052600848ab80c308de16f429d87f080070a4c1c783190042030c026807320ce11bc2de823f0872000c807875d0a7618c431e9347015a0a4448c85d320d6411436183788007119c025818723e6000c417429386320744010903285232a4c056428781fa33e443d42718042472c0e8906e84cf11bc3ae853b045736341158592848f5014187834705bd08ae29c945a844f10e459c421d80e6010445e41c9ac6e1f220aec5d72455031e00e8f46812b031c46980d280df03f47c1404d809a0084061801d244201bc7c08e410dea3c4a037c0950186593c03740c791f22464ade8b470e5d01be00e8f450186488400e806f0a3e031c71688cd1e15031e0ae88f910ee06442d2863308da030c21e9221003a01bc0aa81d113a629fc0e48e450956041c06385c9083e146c2898047062a13645068e1684231494944963a809b008400e804d1e8a030c21e93a7018507863948a4282971aec645404d8b4a078400e8f3b009a147c2b9846d018600741e285470322216443e89090b021ecc910814b1e7a3c1436f85c90f360554a0c882683c300740f080211e91078600e8f3f01862f7c7a28e330e5252620ddc4390601030e01780c30b420cfc07cc455250e1172061c0db286e0cfc268800f8186003c23680f901871494319846d0dda030c00588732bd1043e0b58a4681f300548f940db8bea0314175833f08aa58e422e40c5811200ba05fc52d0b12217c25240958042013600e8f48805f00740d1402580960a3c345401d81f2009404a801d01b612fc01783710ce619e4265804d24e900be05f803101b6043c04a802f0b6e) (ReplayFast.packedGroup 6 0x488c219801700ae0a941f882eb0336224416286b7089d009e00b844f1746015c1b780890dfa092c07a8ad908ba07a4013855c83d3168401982f92b2a0fa202bc041295e195c49580570022092432b41b7a63a1f3c1f38a0082bb03c402c81ab055100460ae8011025a005c0db415d83a200465d18010826b0d6444d4133844258e40f5403b80e601d40f34011925609e4104827b045606a411a827904f6030c0b483f104962b7435b840f0dbe081a006c0c302d204d40ed8011043a05740068233006a096435892bd23f10036008813504b20ad41198133006a00ec0ed821d0d6218cca60922b0956175c8fc8919123a247c49188e301e6220c908889511aa00140f482c5001a074c1fb83ed00c2071408585570aa2518c21f88970e76262201dc135056a05540ed8011043a0964a60922b0956175c8fc891d01e6218c0b4803b046607c608692ab005d004609a801104ce505c0ba4011a442064415a8543039208ac31982b5026a07c408680112c9e061a008d3e511f223f400888632c3907c62a1964f039224ac0c08ea104a6169421e891a826b0ad409a81f102d2064c21c821283e3150c0e482c9042e5514127928702e9072691081c8826b0ad4319825d05be07c449582532c9e585c09a42df911606a2164c267111607b212ec169056a08ac11f825c858748843e442b593fe003a10ec433042608740b282590bba066cb2d425d84ba04ca109c2130bae523c06142138be618cc35882c3142e287c4648831118a084c31682b523f10b0e0288168802b0964a974011802a0044ab942bb8ea2101a15cc46309910aae8e294f683b30ccc0ec42a78e6228c20adc15702b6173214bc6db054211e44e68a01261a01640ce8bbe812f16949498189012d000e0018d408527000c72c42918006396a147c003052d09c60018fdc84cf000c726426380063e5a128c0031f25093e0018f8c8457000c7de422180063e3a10ec0031ca1085e0018fac8417000c72a420980063eaa0f8c0031f5d07b60018e4883d7000c7c441e780063bba0f0c0031f3107460018fc88377000c7f741b7800608820d4c0031f75064e0018fbe8323000c7c5418780063f120c0c0031cad05d60018fcc82e7000c7f041718006391a0b7c0031f9505a60018e4a82cb000c7d8416180063ed20a9c0031f8d04de0018e5c826b000c7db411f80063522087c0031a8903fe2bf81690c3d03be11a86b70589038e05380b32b16117a06fc25102ca18d206dc25f128e197206ac69702aa15fa069ccf7146d033610b80170d9a1afc0c640c78f6a11a42d588ba8187000c22940b9802e179c1899639078d02362f68435002e158a026c0090875012e05082a123ae17444b9402f80660332012c209090204f42c3402184ea082a00ecc531685003e7e180038006012c0178025001e008400e804d0b5a3df471f964711463cda026c04b005e008400e83450c7618940f083d0809727fc026804b0a5e16dc32b8177138101364ff804d00962614017800f269e1534071404d93fe012c4c280210099012e4ff808c805f012c017808d804a0e02017c003011a27fc017408d89d600bc445802f00062614046934f0d79023604680b8817f175c531408d811a003ca0b845c817302e4001852f0b6e00bc039800f0042192c22a934908de170478e8457017e13bc0ba925a817f08ac22b40b9878e012e025802e81571ab43a5402f805e009400e8f45068a000a046c003011a007401080251efa0d1431d408d80960cfa026d34f017d012e4ff8003804a000c8a6964f009900960259221011a012c0108003004a249c293408d8096488402580d3004b02ac046800f0c661ac401287b5056615cc063408d8156012c2b98003003a030c05c808d0b99034e010801d244218ea061c04b2442000c06185e10006012c0698481099e15ec4df40d38042000c29380ab03260f342f981ba818702ac069804b0156526442b80f302e629bc680843301fd02e6910804a8157012c00e92210c4a488400187608097012c06a89ff018501569a480ee8097035402a80c50095025613196648097030c02a888b0172000c04a804b00660434a4c885701e6018405583cf0b5608ec88540ab800604ec0a9808b04de44b204ac0950042000c76e40958186015444580b908d6003c0018edf1d2a02ac35685dd1d061d2c3c540558042000c8a88055032202e42358095009600cc086949910ae03cc0308003047e447a04ac003001e3ad475f825d0129015606180b9000601540258033021a526442f885701e6018406f80b900660434025949910ae03cc06d806081bf174c11f909481b7000cb30409587e2025206ac04d018615cc06a934f0881035605c8033018652dc50e40d38ae6003c01085e701a618cc3da86ad03020f1a069c00f018f008432580068187030c01740c5887a4f52061c01d0186000c7a140c38172030c00e9385018a00cc7fd810d10ae03cc4638061003a234411d96471e65031600e8e32818700740108e43006619ec7b240b98172030c4ff85a08187007478240b9800640b204ac00f051e3fe2047c4510c82190c33095a4801f025400740578cda523a007c00f00ab000c753400f8042015c02a80db011e01cc0078003008202e406186c9072e041c08684332982108439885df244212f482e8d6d01a9030e06d808f00aa)) (q (ReplayFast.packedGroup 6 0x1d46698ccf006e011c12e964f087a53b43b28eaf1d524e5c20f859f0ef21ed454184ab089100ee029803a80e7067c651893f0a95014e549845c80773a2c22e8053025a3a7c01d81db04961b7c75682350d6e2ba2029c45d007605a42e4860a8077015c719816908ba01cc01d8cdb1d3d00ee01d80531d4e056412b807f07dd01ce02980731d3e117433e81db049611cc03a82b71d5e3aa43da823515dd01ce22e847300a619f403a82b70dc602bc3008ea304123aa2029c45d025a3ab201dc45d0076076c02b8169025a014c74f80731c863b04068803904ae01dc7759535111e212404081b902a23034739407382d2117403980778dbe084a039c0531d3e11740b4847300ee080c13380c708a2190c320866119a601ca063c25700720dfc0dc808100ff213c44c827301dd01de0298e9f08ba04b413c803b00ae04dc03b87a5253653ec321864100fe32fc65d807280ff014c0ed824b1d3e095c625407783b6092c02b8e37190a07d45eb405388ba1c3c0b4403b88ba05a42398711025a3ab401d803904c2055c74f8081109e22641f880ee8077015c0f38625025a11cc38880571c860dbc0ed8e9f0496048c12a83f10d6e01dc71f8053081e2f2c0a5803a80ef015c7218e9f0d6e048c125847300ea15cc71c85f300ee1b7c72282b7081e07b203bcbd717ea3044a0a8601074e0c7c1958de880a71b7c13e8bd680773a7c09681370cc609ec757825300ae00ec1488e431dc601d423985ab08ae05b424580c70a6a014a01dc12d04f63abc02b80771c7e1ed401d81e708e60adc5999449157901de09b827b1d3e04b4757818104a609e403f8ea70b62510c427884d1132242c43e95351d521ed4acf87fd1cf218a403b82b7023d01fe09b827b1d3e198c757818104a601fc426887d06fe39e4acf8ea8830311cc24481810b5605b213dceaf026e198c13d875b02d109ee09b866304f6031c2458ea70b6205b213dc0770eb905b65949449156104de09b816d28cd09e636686b71dd509ce1fc8eae829704ec1398ea702b2052a139c75b0cd213ca0b6c5bd026d052e02b81e702aa05b471641379d3e04dca748eae826f3abc0969563026e3a7c02b840f289209dc125814b1c86034477185ab0d9a301c5c585c302b23a9a0a5c0571c66052c75385c30ae1052e35d815909e23aa209bc12d1d3e0df43388273052204dc0c083f902960eb491882e1174e180430c42738cd204b474f807508e6115c28e849306fa1dd412980570b3e170c75382731c86391471f83f902960eb4207427382b21dac2a9426780ae38ca123c075181505b602b813b02864ae471740738b86569202bc26700e6015c74f407384f2009c3074057852605a403984732442222c15480570c161b8c7d08273251e0dbc75394a7133605b412380191ac209ec9d8809e855309e4755429388ba09e401382931bda3b9a149c67d04f2150c22e9221004e39c44458e9902d224ac1378ea105f21bf42398a45098a02bc3008ec90be631ac3be80c51dd109e613c845d1256094c1498ea7055209bc750964f1d5a18cc355894f1d510aa613382a51d6e0a4c75d863304f23a9c49582530082021c1548e7b02d6585c75042a984f20a4c7538267054a3adc75d84690c6605a422e892b04a60104043813b031228cc48c955b04ba449a152d64f08b90a4e22e826705261b7474f429382d2092422e427b8116159406e426784ce09e64ff845c84cf09e422e826702d209ec74c8e95125610f4b27948f04ba094ca608e970bae1f1474e427b9d4e3aac22e827b2c9e3aa213dc45d284e3a8491a8253268204ec2d2851f05aa3ab47078eaf0d8e3cbc5e94279a8f2099e133802703b6102a133cea7004e3aac22e8a450276099c79782591d5e593c3638bd31d51099e22e816904bb1724a76424f8a8604ec3af92b901a908ae11d823f21b90876189826d161e096a10bc34f18aa03720a6c41309c21eba06fc69b02a205342c340cb8196037a0b8c47700ea14bc263942d14361cac212413d8fa203342828bd6821f17fc34f40c79bfa009c375845d0dbe1aa473c92212c9e04f40b8934d045252cc2cf8ea702f6031c7758ecd0be62ad2063c45d08e6085c0638e651c5a043c73040c78312031c7cd8e42842f11742398eb71c7e043c74b4171826e0a440b88180821f0fe40874171818e05c2087c13f0072095c08780808427171c4fe413d827a398a105c47300ea595c2b44209a9923aba0f6c7b517f503c6198805901e1075668883e3194506960d292d48397131c288841c836711cc0cf8d11255e0f7c50041af8c8a17fa08fcb51167e122c5af405387f21b34029820b00fe043e427884d113221f416092f50395014e1fc86cd28862934427884d113221f4a9a82c1036608d41448185140207b45498292805700ac0ea8307066d000e10180530006080c21e91ee80070174101811f13fa0acc08f83250e161f3c10183270652000c08782af035e1c1c10486b70b4a0bbc5dd8bc10d0a2f0a104c2b3064a0c9c157810f04061c1c35b8c9f194a1a14626411f864a1c2c3e78203063617241048003021e047c02e82b307f210440a5420988e6080cb3141e9878214a430b40b988ee11bc06140899dc244348cd8a75238d009e008802708e6523c21e92bf1255009e22e80272bf22e8c05c802716f6175c5d195f901ea) (q (ReplayFast.packedGroup 6 0x2b421985f508b200ec0ef85a1107a01a204ec00d078214a496c861680ef003400e802702460acc02e892b10ce58dc129865700ee4c3410680890137113c00686ab0c6614a44a783cc81130af40064077801a00e444580772c6e219c5228041004e048c3b3808905ba026c126809d024a086204dc82910562e443dd847e81130034159805d05420a6404480b70136052203bc00d053a0ffc91e401d818a0034095843d296603a403b801d026611cc057803b02ca4884300813902d33ddc8cb92dd20c104e6113913880ef00342398149027204ccb1b94ed087a523ca60850300ed007600e81690256143428194c082d30034239801d2c6e052409c813300ee523a0b0d129282e44ca096c00d08e6027c5008019058e485203bc00d08e6222c9108003015e3be4a76843d1256054c18894c105a20b3c52b835b2b7d007600680390256150c062813908e604b400e850b0a020d4c3a7834d00ee107c36c8019001a11cc04f9225299e0b1c0a940c1955a030455040778a86031403b8139293a1ec4910831c803b003409683230256150c062807708e6052409c8133015e054c354848b2442058400e82cb059e0b4c62a897f14020064210841f247e1584a678369293a060c629821725ee2e5a00ec00d244204ac0a9848b08e602bc0998543018a03a40b28601025a05a42008183003905a600681530a86031423980af026604ac07481650c02122c5fe8139025a1aa40b0923f10d21f3403b803b071a450486d941722bd05860069221064604ac2a1800308e605240998243008e058420f8c530a060c0a0b0c00d064604ac2cf80c500ee000c23981490266090c02382ed0d1a107c29f85d70956140c123863102c20c0ca4e41618aae253432a412d82a6003403b80c508e60524057800302660cdc910803b02c21de409641619be634bc96e8d78825b003409c8473029202bc0018133066e04ac2458543018a49ac37c87a70e821d1401d812d05a6184c21c8db6825b003423981330a8603140748139029202bc9358003066e1be43d387410e4e0e32095d4ed0019048e37c87032b6633a431140e9801a11cc0cf812d1a2216f46518a010eda0a8407493da80ef003409c807729da170c8a74077818a01da074c00d00721724372800308e605240cf8d1129be10a46518073140204ac1d18019057603a2044c337122a1d445c840778272022403b81330b7a05940b4803b2606213490888471186056401881610556525c255877502a600342de8473029204e424582cd058e107c20e8019008e58bc04f82470252048c1c383bf226105a600685bd00764c0c42388c3006225fc00c8161055612ac0a9848b083d05960068473015e1b741508a0128f617fc384864505c901de0068089027204cc2398157007601dc981884711861f340b0915d0b622d443da915a82c30e448e34157833e055a044c00d000611cc0a48139026602bc01d81530dca1b740b081650f9a3d1c9109637111605a4832810d011105a62a187b102d2473488a906d021a29d48d14169a262052c1fa8c8f0f6a41ac7139113021a0cdc11d8b7306aa2fe20b2c00d0b7a07520b0c00d02720b44166897f003248547a3415794020a840ea4153849200320a5c77d0ef244c20a4c00d00b2066404f4139801a11cc3884133801a11cc14e819d1401022e2f4824a810f00340438bdd011504b60d9800c81870794006406f9eea01bc7aa40bb801a17b4004858880ef003423c86dd092501d61378cd8807301d4006401ba7560392007c25f183d0036006922101850036061800d025a16f421e8138801b061c0078077001a00ea008c0790429003600680c3044210f47078155021a05cc00d81e700225304a40827109561e4c0ba401b82e616940aa80330a3e52b453e84ab0ef2107420f8271003602ea007c133001d0036099800f018610f40068039290206a201cc0c31c1e00ec0c8816f006605540868286801b052401c800d03cd00e625581330072052c1288ea7250e06ea0a5c4150a3e16940a5935703c1052ea7b88f90b4a147c036957326ae098a01cc0c3087a054c21084ab026617a40a58039295a07aa01cc4ab00720aaa0a5c14b1d4d054e0998047007601dc0a5c1d12c7205820a4c191018610f4a6081e7026f4b7401d4133826e04ca09cc0c308e2123a09bc0c308e20522099c03b03a2030cb2389ff03ce04cc943815102ca50ec11c8270823b0994018932f23c60474425412d80ee003c1a280c2822b148420b803100da018441681c509324d5203bc03b03a200340f380312602211c46188d10325014e38088d0801b0744008800d02a500ee0b48115026e3a9c73180770272556409b82672baa117401d812d147e213c405843d083a175c407805323f23ab2029c07700a61aac75d413980ee099c01d82a50272398c0af8a3f109a48444e98ea8827311747078eae826f53d422e412d898e099c255812c825f1b1ca87412d80760a9475483bb1d4d00ee029803b0ade3aaa091c3e1025e06aa08fc6fb2bf503be5588b29075e2d3a068c1390046530a063c7790d7e19642c1407f88e6576a03bc03b1d55015e038821080a7014c753845d29ea05a2029c45d02d2015c16c805280af015c0ac8e3280a7015c71980531d1600e401d8eab05b63ab2029c03b1d563ab431980571c6601b422e816908e6) (ReplayFast.packedGroup 6 0x3dea034c01b004e015c00e964f22a9015e006801b08e6077402b801b244200042e187c880af3cfc7a4801b018a003400d8473015e18047a58039001a17cc2b9801d003611cc3e887b50d660adc65a86e31e8d007600d801d02a5013600682a10d4500f6322810e803b003400e94f50035007600d964f00361b74372801d000200ec373804d007a015c7958f8500e214ac466405788c6105400e800100760d7c79480571eed013600d86dd000200ec7928f7d1ee601c429288cd1ec100f678f8f5f1eca06240a1863308d228cc47c89d31ecd007600d803d001a00e4445804d025a11cc04386dd0dca48843258001125609bc16890cd1ac205f4034836d061e347c92d801c80d300e400684730eca157c3d4811f048d0136445804d219a4d240e4404d948a00341b792210002281c0be403d803600f40264059a442000403a9214809b00345038001058500f600d800105861b74910803b007a40cca0b9028807b000491086e50dba4d2401e803b02c208ec2ee8141110a025201ecfff211e423484085dd0155006e004801b007a068c2fa804d05d6003435480590af6195c00084d108b21154294844f0db6086c2d8814e80b300043e4404d85d6003405693490cae17d449386a90db6086c05f874b0b4100f644581a2803700240d1888b001a02b4006801b013a0acc02e80010542255c4e680a1003a016419b89992479006e05b800d0096086c0068477015e0274159805d034a4ab419b82a1254e00f44e680190046012c4ab800100361f2453181090b6e05c200dc00d024211dc3c7814d16f61d5408486a128f6269c392830909ae006c07f403d84de532a00fce150019007619092528013009c0d14001801a01a400f803d0566007402e800100120e2c03989f525a6178c026847906fe191c3d480890482020430d4089801a00e423c837f0c8e14d426087c709ea286a040c00d003a007c034800905fa00041c5829f007a01cc4fa804d08f20dfc32387a925a6178c023865700760fd404093e3083e26c4426859f09ea21f412281cf021a08c2026c00d00d20074026829a8103131c000407380d2007400f865705e200ec039857f01ce0ac2039c069003a068c00e811680130034000853500d2007400f8657007a00ec325801718620a2c0408133011a0fd414f8225021a4f8c426887d039e071c2cf85ab030a131c2b4820d01a211dc4d44001801a0acc00e805d007a007c0348001002e028c03980090cae00ec04d821b026608343be851f077101ce01c800d08ee067c29d81f70a96115c1f180731a1612a2004c00d0b3e0ecc651819f0d71000600f803d0f62007432b806902b600ec07480090c6a17bc2dd808907ea1df428e8abb16620fec000840d068e041c0598045256103a6006803d003a167c1d9847702ad0026006801d007a01a400480e90b9611dc0cf8a010542113a074c01d007a007c32b877b2c3100060068001030610a42e583b3176101a6006801d003e195c01e803b004e24ac135934f286e291443386fd0f62172c1d980e90ef61684086806916ee0dcc4ab40e98bde18242dd85ed0efa1f5a00fc00d01d2007c4e6816b04de506a00fc01d003e068a099c2850019007e006801f046e0074098c5a1022f00ec96e8454803f007401d801f08aa4b742d040bb87124b742bc401f801a03a4150801d002e00f4159805d27fe172c1d9801f0032016c02c80bb001a4ffc1b2819d0e4e059c059811712f61be43a0861b09862ffa05dc167016627bc3c3938106c6045c19b401f801a0d949ff80e9054200f4159805d06ee1c9c006816708f204c402284cf0446536400f86a70d3e0764186865f0f11013600e8079007602ec96e804c81a3003429d819f07c603441564081801a00f400e80810a1103fe1cc839d01fe1fbc3f38c8681ff0e7464487f5196d028e0f4800c811300c40b18649014617ba040c529071101de01882aa80ab003423c87bb0c8e1a8a026c00d009a0222024ca85152a070c548403d8092171402a8039001a01dc02485c50a6a0acc00e805d023600ec0998795098e27042be803d01020a6c07f810d08f2585401984570b5a269c12283d109b2014421c846311961322040c00d003a01242e2857d00ee00ec04080890176002496e843a8103003401c803b0062007402485350b8a270409d81330f2a1e7403b82b300ba11e4b0a845705fa269c12284d90102211c461845505720e02099c0490a6a0476263924280ef012429a890e80930034024807701d2585409c8133023a007401d843908a904e6074801d1069047600e81390d12047209cc01d00760f441368051047604e208ec00d003a00ec036811d131e211c461823b067a0b5c1f4947d00a2118c217863125b5047600e803b0d12263c42580f313220fa42ee811c8273068c4bb88710ed104ce006807701d2007404e82b300ba0a5a091c00d0656110c0d78144815b02b422740e9803a02de227800d015b14a422a409b801a149c29483cc80ef1b8436d804900ee003400e8009089d01de00e80888093003402486db10ce01a2024c0770b7e0124034c00d003a009c4959637041a0224129809b0cad0126006801d013a01dc2cf82b300ba273405082a112ae0a5c986804929960b74129826f045a003401c8657014225ec3a88479004e2914a1b84c5027604a441184570f76)))) (q (q (ReplayFast.packedGroup 6 0x3e0009221000600ec018801b0bae10f400781592602212c0798863242e00e4023841f095607c404640398076006c2eb80032442000421e800f012a00ec0189301109603cc90b8003021a01ec000803b006201e400d85d702ae0162007c03101fe02fc0a8810d103a212c079886300c2002c01784ab083e011c040826500b10006910800300ba00ec01880790036017c000800f260210f401c80bf0122054421c9285170603040bd86d501d900e621e801b0bca177c02f85c327be024c49780390311003e42580f3000600ec01892170111000e027801b00be000c21e92210b86131c9ef8093001e177c2f2892f0311003e027805f29ba488401d801b0bae00f412b83a9001e58348268051087206b2007d221087a013c01d801b0bae003c045947f209e568c828403d809e017ca6e83452c8e488421e803b0036175c01e825f001e022ca3f90f72b4643e201ec03b00f200f4810910d20fa568c17f83f92229036e96b87992aa5013e910801b009e17a401d80310bae017c06d812f2602213c44c80fd2032095c21e95212a6a414207ec03b00624c04426887d109603cc0ac801b0bd2175c02f810d075203f4035880121f104be82483a921e1036e018807900a223fc21c883d10924c048168151028a06b2027c43d009e488414a803b0062006c2eb80db008e107c255812f10964c048a7412f806203cc43184ed03e2413206dc0db07524b7487a40dba09a351c810404fa44200ec4d2884b10c603cc12f808b0036175c0078031025e054408683a900c2002c0278d430d86068445580db07da0bec44e828e825f10f401d801b0bae003c81a93652065022e4d29219025d0006000808a81870004061406f800201ba006c24f00190576000815d001906760db800c826b000409a4199800208aa0cac25d0019064e123800c8323000410e418d8eb6003209ec001027900e601c82a68313082c00640cb8002032a069c0d30019038e00080e2800f000400340a9800202a20c3c2050019061601c8d60830300e41a0417f8002087a0bec0010fbd05d600083b48203000408040cd800203320b9c039094d05c6000833a81eb000407a416f80024e520b6c3e5001905ae00086ae82d30004196416780020f6a0b2c00103f9058e000951282c333dc006415b800220ca0abc00116ad053e408800c829b00045c6414580022e220a1c00113a905060009126827f51a40064139ac2a003207bc0f7001904ce4a4800c82634ab4006412d85460032091c0392acd04864bd800c823f00044284117a69a0032088c00128910286050800c821f00e43dc4109a44a003202dc05b0019041623c800c81ff00048bb40fb800245a2078c001031903a6000850481cf00042f340d180021782062c0010ba903060009178817f000481d40bd800240f205bc0011ab502ce00090408163000437440af800213fa056c00108bd026604c800c8157000420440a58002103a051c0010821027e0008282813b000413f409b800213aa04ac001204902460009164811b000481b40898002446a043c00104950216000831281030004870407f8002405203dc00121b900b601c802c80eb28040064073813e0032038c97f001901a60008f3a80bf11cc0064035806a223c448888129150166427952b1095015e000939515222c8c02f8adc80ab08fc026d32711a1012e006934d00361cc423984910cbe091c2ac84a1004e48fc025964f0a81012e0008a451256009ca8c403da1ea3ce458791128057003400080f0803f0f641ee803d1a61007619a832f0355006e0068001087a1074a76850108e61244210801912fe1a3412584b080270a04000c02b009600ac0008017016d000601585f5009a0004009802b05d5004e00d813f007600c403d801d09f2004c427888704ca00ec00d8031241d007600e802b07010006026801d00560e0401d801b027e00c403d884723d200ac94985a1009a003401d801b006213e4053802b099e0c1c0c4813f00f62134908887d003a0a8423c82b300ba000427480570cae06549f2821b08b21b6c02a89d113ea325c09185e3125e021400f4057807213a4023884d10fa211c8f4830b01f6355c2d28458809b02dc015c039001a006c03c8001007611ccb27815329da10f412e94f52442520415b86e3045208040bd8aad156a2af40158685154a0b2c06080f70a0637941f2402b807600ac21c91a0805700ec00d800100f20804018807b109a4844427880b02d210e430384e7234900760068677039a17d40068039005616dc23b852f1302007435482b3039a017433b803b003600c403c8001266a288408886450d1e0bf434493170b2603ec05e402b839a13a40e68059009a00340e6801b00b2007436d82b300ba19dc03c800100ae133c015869300e21162015c00d016201a4134830b00e625c4a93802a80e7003405880692b9101c600d8079000205fc3d8949d157501a60068477034a090a02cc00d039a19dc2fa40578262006a026c01b0d120242025c00109a1007600682a1039a0274159805d08ee02bc0d280a500962804090801d0c8a015c2ff82dd0d3e0d4c20093ab0099015e1aa835703621a7c026ca8102090076006803908ee115c2c7804c8037003400e80570cee3d1c006801b00ae273400c807f00b1015e02b80691e8a003400d8cdb00d2015c00e801b2c9e) (q (ReplayFast.packedGroup 6 0x49d4987879d02f200f609c80c28073000c000803b0067003c05d4003800200ec26380290036194430e8241009e00cc01c83d100e220f4436800324ea062c09140038076011402780210b5a4a4c04280032a46187a01cc03b00520004011c04f0066008a01bc25f1bb500d60428a8880530084002402595f22a240e28af28043008401285c30b8a03a2012c03b0052009c01280210daa00f4032803680530004014402b808a2a82014c0290042131c0f780e8805300a42af813b0136009c012845d0a62008410181cb146a08fc2198253035a014422a40298042080c0478193098e008498d80e8804b38cc01280330002013a012c0210daa008e000863b00ee0f42010c0230042086c02b80170042026c007844f08ba0fe408686bb165a022454b4021805600a400b80210f4a58240128667023a06342258533033900ae64981b4805300841fe80170f4a1714ace802507563254432844b0056057402d816c804b00843d294fb023900860108023001e009c2e284c701b50086011809b0cae0fc400b80a5165a017c35b8508803f053c0144005800217d4000845d0136021400f808d0cfa022c274805719261b0c02280250cae0014a2085d308b2134404b838102c216fc0c580211519001604d845d008a1b0c3e882eb0bba00e401a83ed057e11540288fe5087247f4033883d03a622041478005127a2222012c03307e20b14447889110c203cc03580610866002ca6084ab089900860b0804108ba026c219806b107a210c4308899058a0afc1f882890cae09d4a208171004a017464b80d309562a0406781d705e6008202ed38100b90236000844f01f2015a045c45d021a015a044c15b06a2046200fc00108ba026c4958089003e09d407486c300f502264958a45022205dc0b7809b01d21b0c596408596e20004065401581722a1400a8aaa810747840b94039846600e2040c18703050046008801a80ff150c06a407d801e02a203dc207003500fe0d0801a804300fc0104077808a4a12038c045242d01be3ff8d32804b003c0124069801e037a032cb0f0035018e08286a680bf1f44066405d8172260202cc00f0bd9015e00785a080ab003c2c64053801e161a027c00f0afd013600785a68097003c2b34045847e006a01ec001078100de000861680530d3c051402380be525200dc001013500560a78142801f115404d801b0052009c5bd85d7001e008caa280f50bea116410d801505d5008e0078029004e006c00fc16f0095003e22e802916f6175c0078d01086600dc227400f8cfa1f4422e802916f6175c013801b00a23404219800f2a8a0a3407a82530bea0bac22c8065033647f43618843123a22440e982c50cba0afc418823d07da1dfc317828f12821d32007c029004e195c00781650be9003e0148105099e26fc0c2865707e22dec013801b001e021c07a9241013a2f245ed8bcb06f6051c5e3400f8052041426789bf030a006c32b83f108ba2dec0138181001e007c06e81fb047e2f2a00fc00f005211740828657099e48cc1f8802701063404219805102d204d406b83070156058c195801f027e1aa440f881b12e2036428a84d9085a268c464400f8052041400d802703022dec2f18657099e26fc0c28d01008a07fc1b68169001e039401180b5007a05b2025c17d02fd00f636b8161192613a438940038006195a00dc01b100900de35b80548053068c00dc45d006e006c0148010803700dc01480790036117201bc02908ba021401b932f01e2005cb1c80e6806f00a404294ef08b900a604d845d00f200f4014845d13a23f9ca0a80b1006e039c078816b0ea500de587947f0ce900a6014803708ba00c469e8043961e149a01bc45d0062034402980e680531174018807900a2041400b803700fa213c423884b109a202c8f480f32422012c02e80d1018a03c40ac84cf0872031c0318141020e010c05781390f7a16fc05680e10052029c533404380864f94071953b0cad012e22e8079007b34a401bc0170195006e0288017244606442198df8801f143427d850706a202940a1816702c61f44192814f07ba0f5c2cb844b020a38040038a3d07064a2a000c01b007600044958a45023e10f40958195006e53042818111284e015a000c00f000201a201cc259006a0b12007c03b001e08fc043803900962b8201cc03b001e08fc043801b08322b7c08b8039000248842818dd90079012e01c803b001e08fc0438001003612ac21e92210256054c20f8adf003201c434a8ae7007a37642878610807b10e47854039801e10f401bc0410096107a007c03b0036011c21e841f001e24ac52294270256065408f81110a06015a007c00f008e10f420f84ab2c8e488401d823f003617a400085d71e0a043401b8f7502aa3d8c21c804d034e3e0443d8e0f00dd00de01d9221000208fc782810d0066011c21e841f0956591c7a181550f263d2c9b28f49250a3cfa007c43d003617a4000805f0d521b0c366848d0b923e0a001c3f1013e2bcc09a8ad48003488401d8001047e003c04680b700ba000c0238031087a591c01b841f017e12ac9808077108e02f4461816111a202ca007c03b000208fc09b80888007000401d823f047601fc96e81988003000c01d80310072212c0799217001e0004910801b0bae591c04680fb00f60434ae0805880734884001881d0129) (ReplayFast.packedGroup 5 0xfac03a80730032021401c88a1076e2b040de8af88073140c286841e806b000c0088001000a003c015817b0292010408082030e821d4400380a1025a04840994025802200ac000809b07e2195c002804102020fac01a83b71026021401240358006004401580010136001402081010d52117401a810d02160164027805300aa097c01c81c50776201c5a694650e3200ea01cc003000211740868053000a013c015804107d620942cf8038806b000c008800101360fc432b8005001e05ec08d83ed07ee2a6454d87150e9a24e408988f5151e0e7c01a40398022000422e9303109a4844423806d01360fc432b800502021aa402d83ed07ee0434085805900aa097c01c83bb0a3e525c38e803b0e9a2bfc4be8b63076255cc58c87b703c650e201dc001009a012c22e9303109603cc4278899108e026c1f683f7127224ec4c493b701d608bc1078115096d00ae0088001000a0104080805b005600ec40c88071026012202dc0030002003c34b807f0b99012600180110002026c002845d07da0fdc4af895b150a0d0c55e8abb021a24e402c804f00a60154457807d032e1d5a015c00108ba003c01540418006000422e800f07d616fc01e806902f612cc015c01b005500ee1f58049037e12ca01cc7771fd500a60228060803f00840d1401d88aa0194227401b81ee0d5408c40118002000c00d8011002e003c013809b0fa216c422e83f900fe00742e58ab11652060cab180ef16a21f540ba401d800602e4061817b1556007c0154011800600742dd809b000a173412f814d00221f440748afc803b17d4002809b149a068a008c0210fa200e4008801d005211740d1801b01361b1c01d80588073068c01c801a8053006c01481a30073057c02b4029802e004422e809b005209dc01c825b0466021c550403b8b62070201cc01101361f4435d801c8053004404d87d10cae0fcc0528aaa803b03a455b40118022006e0018458802300840d1800f0042006c1c0825308ba04ec69b884d242200443e8818f0cae09dc02f80e900f50046010809f076e0eac008809b07f22cc2008c7d1029603a41d5813b003a0042010c02700090076001801d0eea0edc0648aab2bee1fcc0378ab8803b0014007801d00362adc55587ed1575007600187d10b95006e00180808023017c59680c90fde2d2a001c03b004200140008085098e026c00187d100be03a40088afd186607e40228ae8802300840428003007608fc04380130279000e01d8001098e003c014801b0042000c01c80410b8a0404101801113ea30cc2f1805b1362047449787470e86185400e857480b700843ce881508fa195a020c18d0b6e))) (q (ReplayFast.packedGroup 3 0x1174981884b10c603cc0188005004e016c0868007005e002c0144007800211740869303109603cc018809b000a12ac5ce823f00c201ac0288433083a175c1d483e8800b0044000845d001e001400380bb0c39001e0088001002602e408280068027004400080050082001c0088003006a0094000809b07e2195c002800f005605ec0a4811906960c7c191801b008204041f580190252049c092808500720edc0098047005a04248f087550bd600ec08788248077080c27b88070a06040c4d38062805b0fac34c8691013222843b984f70a0600b40f980828073000422e804515a90066000809b07e2195c0158035004a) (q (ReplayFast.packedGroup 2 0xdc02c40138006003c34b800700f2004c004c03d02f60022009c011006500260028aab000e04c40078015150a100c08c400788ba0024003800b802e0072004c009000f0044002808508ba0404354803f003d00160008005002e009c22e80230006000422e8007000a005c04d80430799001e00080570002) (ReplayFast.packedGroup 1 0x80110006003c0038005011600842e6861d001a0022002c45d000a002c04d8013021a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36724 : (runProg 6 (evenMask 217) (s36724,get4 s36724 0) p36724).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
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
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3977 := (m.poolC true [7, 13] [4] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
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
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 20] [58] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [58] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [58] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [58] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6408 := (m.poolC false [20, 29] [58] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 45] [58] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6437 := (m.poolC false [20, 53] [24] 0 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6439 := (m.poolC false [20, 53] [58] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6671 := (m.poolC false [45, 63] [58] 0 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6703 := (m.poolC false [53, 54] [58] 0 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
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
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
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
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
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
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h21 h38 h52 h68 h72 h85 h98 h99 h102 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s36724 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3292,Z7176,(R u1 Z3 1)⟩,⟨Z929,Z4414,Z929,Z929⟩,⟨Z1643,Z5378,Z1643,Z1643⟩,⟨(R (R Z2645 u99 99) u116 116),Z6619,(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩⟩,⟨⟨(R Z272 u38 38),Z3489,(R (R Z7321 u21 21) u85 85),(R Z272 u38 38)⟩,⟨(R Z1144 u85 85),Z4730,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R (R Z2033 u8 8) u38 38),Z5736,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨Z2819,(R Z6771 u68 68),Z2819,Z2819⟩⟩,⟨⟨(R u91 Z557 91),Z3747,Z7544,(R u91 Z557 91)⟩,⟨Z1332,(R (R Z4811 u8 8) u72 72),Z1332,Z1332⟩,⟨(R u108 Z2261 108),Z6038,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 Z2934 121),Z6901,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z722,(R (R Z4046 u8 8) u72 72),(R Z7699 u99 99),Z722⟩,⟨Z1510,Z5075,Z1510,Z1510⟩,⟨Z2406,(R Z6258 u99 99),Z2406,Z2406⟩,⟨Z3176,Z7034,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3311,Z7212,(R u65 Z24 65)⟩,⟨(R u91 Z973 91),Z4498,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),Z5431,(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨(R u52 Z2663 52),Z6701,(R u52 Z2663 52),(R u52 Z2663 52)⟩⟩,⟨⟨(R Z349 u72 72),Z3570,(R Z7362 u99 99),(R Z349 u72 72)⟩,⟨Z1184,(R (R Z4752 u8 8) u72 72),Z1184,Z1184⟩,⟨(R u121 Z2096 121),Z5847,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2855,(R (R (R Z6807 u21 21) u68 68) u85 85),Z2855,Z2855⟩⟩,⟨⟨Z642,Z3816,(R (R Z7573 u21 21) u85 85),Z642⟩,⟨(R u91 Z1381 91),(R (R Z4847 u8 8) u72 72),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u37 Z2281 37),Z6084,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 Z2956 57),Z6924,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z766,Z4142,(R Z7794 u99 99),Z766⟩,⟨Z1535,Z5144,Z1535,Z1535⟩,⟨Z2437,Z6378,Z2437,Z2437⟩,⟨Z3202,Z7060,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3355,Z7236,(R u98 (R u65 Z68 65) 98)⟩,⟨(R u52 Z1009 52),Z4574,(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R u37 Z1880 37),Z5500,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u101 Z2732 101),(R Z6728 u68 68),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z460,Z3620,Z7390,Z460⟩,⟨(R Z1225 u8 8),(R (R Z4769 u8 8) u72 72),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u98 Z2148 98),(R Z5958 u68 68),(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨(R u52 Z2871 52),(R Z6837 u68 68),(R u52 Z2871 52),(R u52 Z2871 52)⟩⟩,⟨⟨(R u16 Z674 16),Z3862,(R (R (R Z7604 u21 21) u85 85) u99 99),(R u16 Z674 16)⟩,⟨(R u27 Z1402 27),(R (R Z4872 u8 8) u72 72),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2325,Z6150,Z2325,Z2325⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z6963 u21 21) u85 85),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u16 Z790 16),Z4214,Z7840,(R u16 Z790 16)⟩,⟨Z1551,Z5303,Z1551,Z1551⟩,⟨Z2469,(R (R Z6430 u21 21) u85 85),Z2469,Z2469⟩,⟨Z3251,(R (R Z7099 u21 21) u85 85),Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3413,Z7281,(R Z162 u8 8)⟩,⟨Z1112,Z4658,Z1112,Z1112⟩,⟨(R u37 Z1962 37),Z5606,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2781,(R Z6750 u68 68),Z2781,Z2781⟩⟩,⟨⟨Z507,Z3696,Z7506,Z507⟩,⟨Z1254,(R (R Z4790 u8 8) u72 72),Z1254,Z1254⟩,⟨(R Z2194 u44 44),(R (R Z5994 u68 68) u99 99),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨Z2900,(R Z6875 u68 68),Z2900,Z2900⟩⟩,⟨⟨Z690,(R (R Z3982 u8 8) u72 72),Z7640,Z690⟩,⟨Z1470,(R (R Z4901 u8 8) u72 72),Z1470,Z1470⟩,⟨Z2367,(R Z6198 u99 99),Z2367,Z2367⟩,⟨(R u121 Z3132 121),(R Z7004 u99 99),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z898,Z4282,Z898,Z898⟩,⟨(R u91 Z1591 91),Z5334,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2574,(R Z6578 u99 99),Z2574,Z2574⟩,⟨Z3273,(R Z7144 u99 99),Z3273,Z3273⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3299,Z7182,(R u1 Z8 1)⟩,⟨Z933,Z4438,Z933,Z933⟩,⟨(R Z1653 u80 80),Z5403,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u52 Z2651 52),Z6626,(R u52 Z2651 52),(R u52 Z2651 52)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3539,(R (R Z7327 u21 21) u85 85),(R (R Z296 u72 72) u102 102)⟩,⟨Z1148,(R (R Z4736 u8 8) u72 72),Z1148,Z1148⟩,⟨Z2045,Z5748,Z2045,Z2045⟩,⟨Z2829,(R Z6777 u68 68),Z2829,Z2829⟩⟩,⟨⟨(R u16 Z566 16),Z3754,Z7555,(R u16 Z566 16)⟩,⟨Z1349,(R (R Z4820 u8 8) u72 72),Z1349,Z1349⟩,⟨(R u108 Z2265 108),Z6056,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z2939 121),Z6906,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u16 Z728 16),Z4090,(R Z7770 u99 99),(R u16 Z728 16)⟩,⟨Z1516,Z5083,Z1516,Z1516⟩,⟨Z2414,Z6274,Z2414,Z2414⟩,⟨Z3186,Z7039,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3315,(R (R (R Z7218 u21 21) u85 85) u99 99),(R u65 Z29 65)⟩,⟨(R u91 Z982 91),Z4518,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1782,Z5452,Z1782,Z1782⟩,⟨(R u52 Z2667 52),Z6706,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u1 Z411 1),Z3577,(R Z7368 u99 99),(R u1 Z411 1)⟩,⟨(R Z1196 u85 85),(R (R Z4756 u8 8) u72 72),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R Z2112 u97 97),Z5851,(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨Z2859,(R (R (R Z6813 u21 21) u68 68) u85 85),Z2859,Z2859⟩⟩,⟨⟨Z648,Z3824,(R (R (R Z7579 u21 21) u85 85) u99 99),Z648⟩,⟨(R u91 Z1385 91),(R (R Z4852 u8 8) u72 72),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u37 Z2290 37),Z6095,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z2976 121),Z6930,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z772 u80 80),Z4162,Z7805,(R Z772 u80 80)⟩,⟨Z1539,Z5154,Z1539,Z1539⟩,⟨(R u16 Z2444 16),Z6396,(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3206,Z7067,Z3206,Z3206⟩⟩⟩,⟨⟨⟨Z88,Z3373,(R Z7259 u99 99),Z88⟩,⟨(R Z1037 u116 116),Z4594,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R (R u37 Z1888 37) u38 38),Z5546,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R Z2748 u85 85),(R Z6734 u68 68),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z478,Z3649,Z7397,Z478⟩,⟨Z1232,(R (R Z4773 u8 8) u72 72),Z1232,Z1232⟩,⟨(R u108 Z2155 108),(R Z5968 u68 68),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨Z2875,(R (R Z6853 u68 68) u99 99),Z2875,Z2875⟩⟩,⟨⟨Z678,Z3875,(R (R Z7610 u21 21) u85 85),Z678⟩,⟨(R u91 Z1422 91),(R (R Z4883 u8 8) u72 72),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2335,Z6166,Z2335,Z2335⟩,⟨Z3052,(R (R Z6969 u21 21) u85 85),Z3052,Z3052⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z4234,Z7847,(R u16 (R Z799 u8 8) 16)⟩,⟨(R u27 Z1559 27),Z5315,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u108 Z2478 108),(R (R Z6442 u21 21) u85 85),(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3259,(R (R Z7105 u21 21) u85 85),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3433,Z7286,(R Z166 u8 8)⟩,⟨Z1132,Z4674,Z1132,Z1132⟩,⟨(R u37 Z1972 37),Z5643,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2788,(R (R Z6755 u68 68) u99 99),Z2788,Z2788⟩⟩,⟨⟨Z511,Z3713,(R Z7513 u99 99),Z511⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z4795 u8 8) u72 72),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2209,(R Z6006 u68 68),Z2209,Z2209⟩,⟨(R Z2908 u116 116),(R Z6882 u68 68),(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨Z704,(R (R Z3998 u8 8) u72 72),(R Z7657 u99 99),Z704⟩,⟨(R Z1495 u85 85),Z4910,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R Z2376 u102 102),Z6203,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R u121 Z3142 121),Z7010,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z906,Z4298,Z906,Z906⟩,⟨(R u91 Z1598 91),Z5341,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u98 Z2586 98),(R Z6590 u99 99),(R u98 Z2586 98),(R u98 Z2586 98)⟩,⟨Z3277,Z7150,Z3277,Z3277⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3303,Z7187,(R u1 Z12 1)⟩,⟨(R u27 Z941 27),Z4450,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1657 u80 80),Z5408,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u52 Z2655 52),Z6662,(R u52 Z2655 52),(R u52 Z2655 52)⟩⟩,⟨⟨(R Z321 u8 8),Z3547,(R Z7334 u99 99),(R Z321 u8 8)⟩,⟨Z1167,(R (R Z4740 u8 8) u72 72),Z1167,Z1167⟩,⟨(R (R Z2060 u72 72) u102 102),Z5774,(R (R Z2060 u72 72) u102 102),(R (R Z2060 u72 72) u102 102)⟩,⟨Z2836,(R (R Z6797 u68 68) u99 99),Z2836,Z2836⟩⟩,⟨⟨(R u16 Z582 16),Z3763,Z7560,(R u16 Z582 16)⟩,⟨Z1355,(R (R Z4825 u8 8) u72 72),Z1355,Z1355⟩,⟨(R u108 Z2270 108),(R Z6067 u99 99),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u121 Z2944 121),Z6912,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u16 Z733 16),Z4110,(R Z7775 u99 99),(R u16 Z733 16)⟩,⟨Z1526,Z5095,Z1526,Z1526⟩,⟨Z2427,Z6354,Z2427,Z2427⟩,⟨Z3194,Z7045,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3326,(R (R Z7224 u21 21) u85 85),(R u1 Z36 1)⟩,⟨(R u52 Z999 52),Z4534,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨Z1791,Z5461,Z1791,Z1791⟩,⟨Z2700,(R Z6717 u68 68),Z2700,Z2700⟩⟩,⟨⟨(R u65 Z434 65),Z3591,Z7374,(R u65 Z434 65)⟩,⟨(R Z1200 u85 85),(R (R Z4761 u8 8) u72 72),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R (R Z2138 u34 34) u44 44),Z5857,(R (R Z2138 u34 34) u44 44),(R (R Z2138 u34 34) u44 44)⟩,⟨Z2863,(R (R Z6820 u68 68) u99 99),Z2863,Z2863⟩⟩,⟨⟨Z665,Z3837,(R (R Z7585 u21 21) u85 85),Z665⟩,⟨(R u91 Z1390 91),(R (R Z4857 u8 8) u72 72),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2307 101),Z6106,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2980 121),Z6948,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z776,Z4178,Z7810,Z776⟩,⟨Z1543,Z5176,Z1543,Z1543⟩,⟨(R u16 Z2451 16),(R (R Z6406 u21 21) u85 85),(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3210,(R Z7086 u99 99),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3380,(R Z7264 u99 99),(R u1 Z92 1)⟩,⟨(R (R Z1041 u68 68) u116 116),Z4622,(R (R Z1041 u68 68) u116 116),(R (R Z1041 u68 68) u116 116)⟩,⟨(R u101 Z1901 101),Z5574,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2762,(R (R Z6739 u68 68) u99 99),Z2762,Z2762⟩⟩,⟨⟨Z483,Z3665,(R (R Z7493 u21 21) u85 85),Z483⟩,⟨Z1242,(R (R Z4782 u8 8) u72 72),Z1242,Z1242⟩,⟨(R u98 Z2160 98),(R (R (R Z5979 u21 21) u68 68) u85 85),(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨Z2879,(R Z6858 u68 68),Z2879,Z2879⟩⟩,⟨⟨(R u16 Z682 16),Z3882,(R (R Z7621 u21 21) u85 85),(R u16 Z682 16)⟩,⟨(R u91 Z1426 91),(R (R Z4888 u8 8) u72 72),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2351 u38 38),Z6178,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u108 Z3097 108),Z6976,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z830,Z4250,Z830,Z830⟩,⟨(R u27 Z1570 27),Z5320,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u121 Z2525 121),Z6464,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3264,Z7113,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3447,(R (R Z7307 u21 21) u85 85),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1136,Z4694,Z1136,Z1136⟩,⟨(R u101 Z1987 101),Z5661,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2797,(R Z6761 u68 68),Z2797,Z2797⟩⟩,⟨⟨(R u27 Z531 27),Z3719,(R Z7533 u99 99),(R u27 Z531 27)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z4799 u8 8) u72 72),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2252 108),(R Z6018 u68 68),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u57 Z2914 57),Z6889,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z714,(R (R Z4014 u8 8) u72 72),Z7664,Z714⟩,⟨Z1501,Z5005,Z1501,Z1501⟩,⟨(R Z2381 u102 102),Z6222,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨(R u121 Z3150 121),Z7015,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z914,Z4322,Z914,Z914⟩,⟨(R u16 Z1620 16),Z5361,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u52 Z2597 52),(R Z6598 u99 99),(R u52 Z2597 52),(R u52 Z2597 52)⟩,⟨Z3281,Z7162,Z3281,Z3281⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3307,(R Z7206 u99 99),(R u65 Z19 65)⟩,⟨(R u91 Z964 91),Z4466,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u98 Z1752 98),Z5412,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u52 Z2659 52),Z6678,(R u52 Z2659 52),(R u52 Z2659 52)⟩⟩,⟨⟨Z343,Z3564,Z7340,Z343⟩,⟨Z1180,(R (R Z4748 u8 8) u72 72),Z1180,Z1180⟩,⟨(R u57 Z2074 57),Z5781,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨Z2841,(R Z6803 u68 68),Z2841,Z2841⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),Z3810,(R (R Z7567 u21 21) u85 85),(R (R Z612 u68 68) u80 80)⟩,⟨(R u27 Z1377 27),(R (R Z4835 u8 8) u72 72),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2274 108),Z6071,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u57 Z2949 57),(R (R Z6919 u21 21) u85 85),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z761,Z4126,(R Z7786 u99 99),Z761⟩,⟨Z1530,Z5123,Z1530,Z1530⟩,⟨Z2432,(R Z6368 u99 99),Z2432,Z2432⟩,⟨Z3198,Z7051,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3341,Z7230,(R u1 Z41 1)⟩,⟨(R u52 Z1004 52),Z4550,(R u52 Z1004 52),(R u52 Z1004 52)⟩,⟨(R u52 Z1828 52),Z5491,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u37 Z2712 37),(R (R Z6722 u68 68) u99 99),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u65 Z447 65),Z3603,Z7385,(R u65 Z447 65)⟩,⟨Z1206,(R (R Z4765 u8 8) u72 72),Z1206,Z1206⟩,⟨(R (R Z2143 u34 34) u44 44),(R Z5953 u68 68),(R (R Z2143 u34 34) u44 44),(R (R Z2143 u34 34) u44 44)⟩,⟨Z2867,(R Z6826 u68 68),Z2867,Z2867⟩⟩,⟨⟨Z670,Z3858,(R (R (R Z7599 u21 21) u85 85) u99 99),Z670⟩,⟨(R u27 Z1395 27),(R (R Z4863 u8 8) u72 72),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2316 101),(R Z6136 u99 99),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6956,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u16 Z783 16),Z4194,Z7817,(R u16 Z783 16)⟩,⟨Z1547,Z5189,Z1547,Z1547⟩,⟨Z2463,(R (R Z6418 u21 21) u85 85),Z2463,Z2463⟩,⟨Z3234,Z7094,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3386,Z7270,(R u65 Z125 65)⟩,⟨Z1108,Z4642,Z1108,Z1108⟩,⟨Z1958,Z5596,Z1958,Z1958⟩,⟨(R Z2777 u38 38),(R Z6745 u68 68),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z497,Z3690,(R (R Z7499 u21 21) u85 85),Z497⟩,⟨(R Z1250 u72 72),(R (R Z4786 u8 8) u72 72),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2170,(R Z5985 u68 68),Z2170,Z2170⟩,⟨Z2893,(R Z6869 u68 68),Z2893,Z2893⟩⟩,⟨⟨(R u16 Z686 16),(R (R Z3974 u8 8) u72 72),(R (R Z7626 u21 21) u85 85),(R u16 Z686 16)⟩,⟨(R u91 Z1430 91),(R (R Z4894 u8 8) u72 72),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2356,(R (R Z6184 u21 21) u85 85),Z2356,Z2356⟩,⟨(R u57 Z3110 57),(R Z6983 u99 99),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R Z878 u85 85),Z4266,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u91 Z1584 91),Z5324,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u52 Z2542 52),Z6522,(R u52 Z2542 52),(R u52 Z2542 52)⟩,⟨Z3268,(R Z7139 u99 99),Z3268,Z3268⟩⟩⟩,⟨⟨⟨Z247,Z3470,Z7312,Z247⟩,⟨Z1140,Z4710,Z1140,Z1140⟩,⟨(R u101 Z2000 101),Z5732,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R Z2804 u102 102),(R (R (R Z6766 u21 21) u68 68) u85 85),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u91 Z548 91),Z3742,(R Z7538 u99 99),(R u91 Z548 91)⟩,⟨Z1324,(R (R Z4806 u8 8) u72 72),Z1324,Z1324⟩,⟨(R u108 Z2257 108),Z6030,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z2930 121),Z6896,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4034 u8 8) u72 72),Z7676,(R Z718 u80 80)⟩,⟨Z1506,Z5053,Z1506,Z1506⟩,⟨Z2392,Z6232,Z2392,Z2392⟩,⟨Z3172,Z7026,Z3172,Z3172⟩⟩,⟨⟨Z922,Z4350,Z922,Z922⟩,⟨(R u16 Z1626 16),Z5371,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨Z2633,Z6607,Z2633,Z2633⟩,⟨Z3285,Z7170,Z3285,Z3285⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3293,Z7177,(R u1 Z5 1)⟩,⟨Z930,Z4426,Z930,Z930⟩,⟨Z1645,Z5379,Z1645,Z1645⟩,⟨(R u52 Z2648 52),Z6620,(R u52 Z2648 52),(R u52 Z2648 52)⟩⟩,⟨⟨Z290,Z3491,(R (R (R Z7323 u21 21) u85 85) u99 99),Z290⟩,⟨(R Z1145 u85 85),Z4731,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R (R Z2034 u8 8) u38 38),Z5737,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨Z2821,(R Z6773 u68 68),Z2821,Z2821⟩⟩,⟨⟨(R u91 Z558 91),Z3749,Z7545,(R u91 Z558 91)⟩,⟨Z1344,(R (R Z4814 u8 8) u72 72),Z1344,Z1344⟩,⟨(R u108 Z2262 108),Z6040,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z2935 121),Z6903,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z723 u80 80),Z4058,(R Z7703 u99 99),(R Z723 u80 80)⟩,⟨Z1511,Z5078,Z1511,Z1511⟩,⟨Z2409,(R Z6260 u99 99),Z2409,Z2409⟩,⟨Z3178,Z7035,Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3312,Z7213,(R u65 Z25 65)⟩,⟨(R u91 Z977 91),Z4506,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u98 (R Z1762 u97 97) 98),Z5432,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u52 Z2664 52),Z6702,(R u52 Z2664 52),(R u52 Z2664 52)⟩⟩,⟨⟨(R Z350 u72 72),Z3572,(R Z7364 u99 99),(R Z350 u72 72)⟩,⟨Z1193,(R (R Z4753 u8 8) u72 72),Z1193,Z1193⟩,⟨(R u121 Z2100 121),Z5848,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2856,(R (R (R (R Z6809 u21 21) u68 68) u85 85) u99 99),Z2856,Z2856⟩⟩,⟨⟨Z643,Z3817,(R (R Z7575 u21 21) u85 85),Z643⟩,⟨(R u91 Z1382 91),(R (R Z4849 u8 8) u72 72),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u37 Z2284 37),Z6090,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2973 121),Z6926,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z768,Z4146,(R Z7795 u99 99),Z768⟩,⟨Z1536,Z5146,Z1536,Z1536⟩,⟨Z2438,Z6382,Z2438,Z2438⟩,⟨Z3203,Z7063,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3357,Z7242,(R u65 Z69 65)⟩,⟨Z1016,Z4578,Z1016,Z1016⟩,⟨(R u37 Z1881 37),Z5502,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u101 Z2734 101),(R Z6729 u68 68),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z471,Z3642,Z7391,Z471⟩,⟨(R Z1226 u8 8),(R (R Z4770 u8 8) u72 72),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2150,(R Z5960 u68 68),Z2150,Z2150⟩,⟨(R u52 Z2872 52),(R (R Z6848 u68 68) u99 99),(R u52 Z2872 52),(R u52 Z2872 52)⟩⟩,⟨⟨(R u16 Z675 16),Z3866,(R (R Z7606 u21 21) u85 85),(R u16 Z675 16)⟩,⟨(R u27 Z1403 27),(R (R Z4876 u8 8) u72 72),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2329,Z6158,Z2329,Z2329⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z6965 u21 21) u85 85),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u16 Z793 16),Z4218,Z7841,(R u16 Z793 16)⟩,⟨Z1552,Z5309,Z1552,Z1552⟩,⟨(R u108 Z2472 108),(R (R Z6437 u21 21) u85 85),(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3252,(R (R Z7101 u21 21) u85 85),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3415,Z7282,(R Z163 u8 8)⟩,⟨Z1113,Z4662,Z1113,Z1113⟩,⟨(R u37 Z1969 37),Z5612,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2783,(R (R (R Z6751 u21 21) u68 68) u85 85),Z2783,Z2783⟩⟩,⟨⟨Z508,Z3706,Z7507,Z508⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z4792 u8 8) u72 72),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2197 108),(R (R Z5996 u68 68) u99 99),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨Z2901,(R Z6876 u68 68),Z2901,Z2901⟩⟩,⟨⟨Z691,(R (R Z3986 u8 8) u72 72),(R Z7652 u99 99),Z691⟩,⟨Z1476,(R (R Z4902 u8 8) u72 72),Z1476,Z1476⟩,⟨Z2368,(R Z6200 u99 99),Z2368,Z2368⟩,⟨(R u121 Z3136 121),(R Z7006 u99 99),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z901,Z4286,Z901,Z901⟩,⟨(R u91 Z1592 91),Z5337,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u98 Z2577 98),(R Z6580 u99 99),(R u98 Z2577 98),(R u98 Z2577 98)⟩,⟨Z3274,Z7146,Z3274,Z3274⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3300,Z7183,(R u1 Z9 1)⟩,⟨Z934,Z4442,Z934,Z934⟩,⟨Z1654,Z5404,Z1654,Z1654⟩,⟨(R u52 Z2652 52),Z6627,(R u52 Z2652 52),(R u52 Z2652 52)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3540,(R (R Z7329 u21 21) u85 85),(R (R Z297 u72 72) u102 102)⟩,⟨Z1154,(R (R Z4737 u8 8) u72 72),Z1154,Z1154⟩,⟨Z2054,Z5749,Z2054,Z2054⟩,⟨Z2830,(R (R (R Z6793 u21 21) u68 68) u85 85),Z2830,Z2830⟩⟩,⟨⟨(R u16 Z570 16),Z3756,Z7556,(R u16 Z570 16)⟩,⟨Z1350,(R (R Z4821 u8 8) u72 72),Z1350,Z1350⟩,⟨(R u108 Z2266 108),Z6058,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 Z2941 121),(R Z6908 u99 99),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u16 Z729 16),Z4094,(R Z7771 u99 99),(R u16 Z729 16)⟩,⟨Z1517,Z5084,Z1517,Z1517⟩,⟨Z2416,Z6284,Z2416,Z2416⟩,⟨Z3187,(R (R Z7040 u21 21) u85 85),Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3316,(R (R Z7219 u21 21) u85 85),(R u65 Z31 65)⟩,⟨Z985,Z4522,Z985,Z985⟩,⟨Z1786,Z5458,Z1786,Z1786⟩,⟨(R u52 Z2668 52),(R Z6713 u68 68),(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u1 Z415 1),Z3578,(R Z7369 u99 99),(R u1 Z415 1)⟩,⟨(R Z1197 u85 85),(R (R Z4757 u8 8) u72 72),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2117,Z5852,Z2117,Z2117⟩,⟨(R u52 Z2860 52),(R (R (R Z6815 u21 21) u68 68) u85 85),(R u52 Z2860 52),(R u52 Z2860 52)⟩⟩,⟨⟨Z650,Z3830,(R (R Z7580 u21 21) u85 85),Z650⟩,⟨(R u91 Z1387 91),(R (R Z4854 u8 8) u72 72),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u37 Z2291 37),Z6096,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2977 121),Z6931,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z773 u80 80),Z4163,Z7806,(R Z773 u80 80)⟩,⟨Z1540,Z5172,Z1540,Z1540⟩,⟨(R u16 Z2445 16),Z6398,(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3207,(R (R Z7082 u21 21) u85 85),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3375,(R Z7260 u99 99),(R u1 Z89 1)⟩,⟨(R (R Z1038 u68 68) u116 116),Z4602,(R (R Z1038 u68 68) u116 116),(R (R Z1038 u68 68) u116 116)⟩,⟨(R u101 Z1895 101),Z5548,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2753,(R (R (R Z6735 u21 21) u68 68) u85 85),Z2753,Z2753⟩⟩,⟨⟨Z480,Z3651,(R (R Z7489 u21 21) u85 85),Z480⟩,⟨Z1234,(R (R Z4775 u8 8) u72 72),Z1234,Z1234⟩,⟨(R u108 Z2156 108),(R Z5974 u68 68),(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u52 Z2876 52),(R (R Z6854 u68 68) u99 99),(R u52 Z2876 52),(R u52 Z2876 52)⟩⟩,⟨⟨Z679,Z3876,(R (R Z7611 u21 21) u85 85),Z679⟩,⟨(R u91 Z1423 91),(R (R Z4885 u8 8) u72 72),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2341,Z6167,Z2341,Z2341⟩,⟨(R u52 Z3063 52),(R (R Z6970 u21 21) u85 85),(R u52 Z3063 52),(R u52 Z3063 52)⟩⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z4238,Z7848,(R u16 (R Z801 u8 8) 16)⟩,⟨(R u27 Z1564 27),Z5316,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2485 u80 80),(R (R Z6446 u21 21) u85 85),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3260,(R (R Z7106 u21 21) u85 85),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3441,Z7290,(R Z167 u8 8)⟩,⟨Z1133,Z4678,Z1133,Z1133⟩,⟨(R u37 Z1973 37),Z5645,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2790,(R Z6756 u68 68),Z2790,Z2790⟩⟩,⟨⟨Z512,Z3715,Z7516,Z512⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z4796 u8 8) u72 72),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2222 u99 99),(R Z6008 u68 68),(R Z2222 u99 99),(R Z2222 u99 99)⟩,⟨Z2909,(R Z6883 u68 68),Z2909,Z2909⟩⟩,⟨⟨Z705,(R (R Z4002 u8 8) u72 72),(R Z7658 u99 99),Z705⟩,⟨(R Z1498 u85 85),Z4914,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R Z2377 u102 102),Z6204,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨(R u121 Z3143 121),Z7011,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z907,Z4306,Z907,Z907⟩,⟨Z1606,Z5348,Z1606,Z1606⟩,⟨(R u98 Z2587 98),(R Z6592 u99 99),(R u98 Z2587 98),(R u98 Z2587 98)⟩,⟨Z3278,Z7151,Z3278,Z3278⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3304,(R (R Z7202 u21 21) u85 85),(R u1 Z15 1)⟩,⟨(R u27 Z945 27),Z4454,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1658 u80 80),Z5409,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u52 Z2656 52),Z6669,(R u52 Z2656 52),(R u52 Z2656 52)⟩⟩,⟨⟨(R Z322 u8 8),Z3550,Z7335,(R Z322 u8 8)⟩,⟨Z1168,(R (R Z4741 u8 8) u72 72),Z1168,Z1168⟩,⟨(R (R Z2061 u72 72) u102 102),Z5776,(R (R Z2061 u72 72) u102 102),(R (R Z2061 u72 72) u102 102)⟩,⟨Z2837,(R Z6798 u68 68),Z2837,Z2837⟩⟩,⟨⟨(R Z589 u44 44),Z3795,Z7564,(R Z589 u44 44)⟩,⟨Z1356,(R (R Z4826 u8 8) u72 72),Z1356,Z1356⟩,⟨(R u108 Z2271 108),(R Z6068 u99 99),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u121 Z2945 121),Z6914,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z739,Z4114,(R Z7782 u99 99),Z739⟩,⟨Z1527,Z5098,Z1527,Z1527⟩,⟨Z2429,Z6356,Z2429,Z2429⟩,⟨Z3195,Z7047,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3331,(R (R Z7225 u21 21) u85 85),(R u1 Z37 1)⟩,⟨Z1001,Z4538,Z1001,Z1001⟩,⟨Z1818,Z5462,Z1818,Z1818⟩,⟨(R u37 Z2703 37),(R (R (R Z6718 u21 21) u68 68) u85 85),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u65 Z437 65),Z3596,Z7375,(R u65 Z437 65)⟩,⟨Z1201,(R (R Z4762 u8 8) u72 72),Z1201,Z1201⟩,⟨(R (R Z2139 u34 34) u44 44),Z5863,(R (R Z2139 u34 34) u44 44),(R (R Z2139 u34 34) u44 44)⟩,⟨(R u52 Z2864 52),(R Z6821 u68 68),(R u52 Z2864 52),(R u52 Z2864 52)⟩⟩,⟨⟨Z666,Z3840,(R (R Z7586 u21 21) u85 85),Z666⟩,⟨(R u91 Z1391 91),(R (R Z4858 u8 8) u72 72),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2310 101),Z6114,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2981 121),(R Z6950 u99 99),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u16 Z778 16),Z4182,Z7811,(R u16 Z778 16)⟩,⟨Z1544,Z5177,Z1544,Z1544⟩,⟨(R u16 Z2455 16),(R (R Z6408 u21 21) u85 85),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3211,Z7087,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3382,Z7266,(R u1 Z99 1)⟩,⟨Z1095,Z4626,Z1095,Z1095⟩,⟨(R u101 Z1902 101),Z5578,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2768,(R Z6740 u68 68),Z2768,Z2768⟩⟩,⟨⟨Z484,Z3666,(R (R Z7495 u21 21) u85 85),Z484⟩,⟨Z1245,(R (R Z4783 u8 8) u72 72),Z1245,Z1245⟩,⟨(R u98 Z2161 98),(R (R (R Z5980 u21 21) u68 68) u85 85),(R u98 Z2161 98),(R u98 Z2161 98)⟩,⟨Z2887,(R Z6860 u68 68),Z2887,Z2887⟩⟩,⟨⟨(R u16 Z683 16),Z3883,(R (R Z7622 u21 21) u85 85),(R u16 Z683 16)⟩,⟨(R u91 Z1427 91),(R (R Z4890 u8 8) u72 72),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2353 u38 38),Z6179,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R Z3100 u116 116),Z6977,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u1 Z833 1),Z4254,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u27 Z1571 27),Z5321,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u121 Z2529 121),Z6472,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3265,(R Z7119 u99 99),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3449,Z7308,(R u101 (R u65 Z227 65) 101)⟩,⟨Z1137,Z4698,Z1137,Z1137⟩,⟨(R u101 Z1988 101),Z5691,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R Z2800 u102 102),(R Z6762 u68 68),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u91 Z541 91),Z3721,(R Z7534 u99 99),(R u91 Z541 91)⟩,⟨Z1307,(R (R Z4802 u8 8) u72 72),Z1307,Z1307⟩,⟨(R u108 Z2253 108),(R Z6022 u68 68),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u57 Z2915 57),(R Z6892 u99 99),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z715,(R (R Z4018 u8 8) u72 72),Z7665,Z715⟩,⟨Z1502,Z5010,Z1502,Z1502⟩,⟨Z2382,Z6224,Z2382,Z2382⟩,⟨Z3155,Z7022,Z3155,Z3155⟩⟩,⟨⟨Z916,Z4326,Z916,Z916⟩,⟨Z1621,Z5366,Z1621,Z1621⟩,⟨(R u52 Z2600 52),(R Z6600 u99 99),(R u52 Z2600 52),(R u52 Z2600 52)⟩,⟨Z3282,Z7164,Z3282,Z3282⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3308,Z7207,(R u65 Z20 65)⟩,⟨(R u91 Z967 91),Z4470,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u98 Z1758 98),Z5421,(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨(R u52 Z2660 52),Z6680,(R u52 Z2660 52),(R u52 Z2660 52)⟩⟩,⟨⟨Z346,Z3566,(R Z7344 u99 99),Z346⟩,⟨Z1181,(R (R Z4749 u8 8) u72 72),Z1181,Z1181⟩,⟨(R u57 Z2076 57),Z5783,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2850,(R Z6804 u68 68),Z2850,Z2850⟩⟩,⟨⟨Z618,Z3811,(R (R (R Z7569 u21 21) u85 85) u99 99),Z618⟩,⟨(R u91 Z1378 91),(R (R Z4836 u8 8) u72 72),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2275 108),Z6072,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u57 Z2950 57),Z6920,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z763,Z4130,(R Z7788 u99 99),Z763⟩,⟨Z1531,Z5138,Z1531,Z1531⟩,⟨Z2433,Z6370,Z2433,Z2433⟩,⟨Z3199,Z7056,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3351,Z7232,(R u1 Z43 1)⟩,⟨(R u52 Z1005 52),Z4558,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u52 Z1837 52),Z5494,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u37 Z2714 37),(R Z6723 u68 68),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u65 Z450 65),Z3604,Z7386,(R u65 Z450 65)⟩,⟨Z1210,(R (R Z4766 u8 8) u72 72),Z1210,Z1210⟩,⟨(R u108 Z2144 108),(R Z5954 u68 68),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨Z2868,(R Z6827 u68 68),Z2868,Z2868⟩⟩,⟨⟨Z671,Z3859,(R (R (R Z7600 u21 21) u85 85) u99 99),Z671⟩,⟨(R u27 Z1396 27),(R (R Z4864 u8 8) u72 72),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2317 101),Z6138,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z6959 u21 21) u85 85),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u16 Z784 16),Z4202,Z7834,(R u16 Z784 16)⟩,⟨Z1548,Z5231,Z1548,Z1548⟩,⟨Z2464,(R (R Z6420 u21 21) u85 85),Z2464,Z2464⟩,⟨Z3239,(R (R Z7095 u21 21) u85 85),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3388,Z7271,(R u65 Z126 65)⟩,⟨Z1109,Z4646,Z1109,Z1109⟩,⟨(R u37 Z1959 37),Z5601,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R Z2778 u38 38),(R Z6746 u68 68),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z498,Z3691,(R (R Z7500 u21 21) u85 85),Z498⟩,⟨(R Z1251 u72 72),(R (R Z4787 u8 8) u72 72),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2181,(R Z5986 u68 68),Z2181,Z2181⟩,⟨Z2894,(R Z6871 u68 68),Z2894,Z2894⟩⟩,⟨⟨(R u16 Z687 16),(R (R Z3977 u8 8) u72 72),(R (R Z7630 u21 21) u85 85),(R u16 Z687 16)⟩,⟨Z1446,(R (R Z4898 u8 8) u72 72),Z1446,Z1446⟩,⟨Z2361,Z6188,Z2361,Z2361⟩,⟨(R u57 Z3112 57),Z6986,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z883,Z4270,Z883,Z883⟩,⟨(R u91 Z1585 91),Z5325,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u52 Z2552 52),Z6526,(R u52 Z2552 52),(R u52 Z2552 52)⟩,⟨Z3269,(R Z7140 u99 99),Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z3471,Z7315,(R (R Z269 u8 8) u38 38)⟩,⟨Z1141,Z4714,Z1141,Z1141⟩,⟨Z2011,Z5733,Z2011,Z2011⟩,⟨(R Z2805 u102 102),(R Z6767 u68 68),(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R u91 Z550 91),Z3743,Z7540,(R u91 Z550 91)⟩,⟨Z1329,(R (R Z4807 u8 8) u72 72),Z1329,Z1329⟩,⟨(R u108 Z2258 108),Z6032,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 Z2931 121),Z6898,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4038 u8 8) u72 72),Z7679,(R Z719 u80 80)⟩,⟨Z1507,Z5058,Z1507,Z1507⟩,⟨Z2394,Z6237,Z2394,Z2394⟩,⟨Z3173,Z7028,Z3173,Z3173⟩⟩,⟨⟨Z924,Z4354,Z924,Z924⟩,⟨Z1628,Z5372,Z1628,Z1628⟩,⟨(R (R Z2641 u99 99) u116 116),Z6612,(R (R Z2641 u99 99) u116 116),(R (R Z2641 u99 99) u116 116)⟩,⟨Z3288,Z7171,Z3288,Z3288⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3294,(R Z7179 u99 99),(R u1 Z6 1)⟩,⟨Z931,Z4430,Z931,Z931⟩,⟨Z1647,Z5380,Z1647,Z1647⟩,⟨(R u52 Z2649 52),Z6624,(R u52 Z2649 52),(R u52 Z2649 52)⟩⟩,⟨⟨(R Z294 u72 72),Z3493,(R (R Z7324 u21 21) u85 85),(R Z294 u72 72)⟩,⟨(R Z1146 u85 85),(R (R Z4733 u8 8) u72 72),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R (R Z2035 u8 8) u38 38),Z5739,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨Z2824,(R Z6774 u68 68),Z2824,Z2824⟩⟩,⟨⟨Z560,Z3750,Z7552,Z560⟩,⟨Z1345,(R (R Z4815 u8 8) u72 72),Z1345,Z1345⟩,⟨(R u108 Z2263 108),(R (R Z6050 u21 21) u85 85),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z2936 121),(R (R Z6904 u21 21) u85 85),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z724,Z4078,Z7720,Z724⟩,⟨Z1513,Z5081,Z1513,Z1513⟩,⟨Z2411,Z6264,Z2411,Z2411⟩,⟨Z3180,Z7036,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3313,(R (R Z7215 u21 21) u85 85),(R u65 Z26 65)⟩,⟨(R u91 Z979 91),Z4510,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),Z5441,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨(R u52 Z2665 52),Z6703,(R u52 Z2665 52),(R u52 Z2665 52)⟩⟩,⟨⟨Z352,Z3574,(R Z7365 u99 99),Z352⟩,⟨Z1194,(R (R Z4754 u8 8) u72 72),Z1194,Z1194⟩,⟨(R u121 Z2102 121),Z5849,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2857,(R (R (R Z6810 u21 21) u68 68) u85 85),Z2857,Z2857⟩⟩,⟨⟨Z645,Z3818,(R (R Z7576 u21 21) u85 85),Z645⟩,⟨(R u91 Z1383 91),(R (R Z4850 u8 8) u72 72),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u37 Z2285 37),Z6092,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2974 121),Z6927,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z770,Z4150,(R Z7796 u99 99),Z770⟩,⟨Z1537,Z5151,Z1537,Z1537⟩,⟨(R u16 Z2439 16),Z6390,(R u16 Z2439 16),(R u16 Z2439 16)⟩,⟨Z3204,Z7065,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3359,Z7246,(R u98 (R u65 Z70 65) 98)⟩,⟨Z1026,Z4586,Z1026,Z1026⟩,⟨(R u37 Z1882 37),Z5507,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u101 Z2738 101),(R Z6730 u68 68),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z472,Z3644,Z7395,Z472⟩,⟨(R Z1227 u8 8),(R (R Z4771 u8 8) u72 72),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u98 Z2152 98),(R Z5962 u68 68),(R u98 Z2152 98),(R u98 Z2152 98)⟩,⟨Z2873,(R (R Z6850 u68 68) u99 99),Z2873,Z2873⟩⟩,⟨⟨Z676,Z3868,(R (R Z7607 u21 21) u85 85),Z676⟩,⟨(R u27 Z1404 27),(R (R Z4879 u8 8) u72 72),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2330,Z6162,Z2330,Z2330⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z6966 u21 21) u85 85),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u16 Z796 16),Z4222,Z7842,(R u16 Z796 16)⟩,⟨(R u27 Z1554 27),Z5313,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u108 Z2473 108),(R (R Z6438 u21 21) u85 85),(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3257,(R (R Z7102 u21 21) u85 85),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3417,Z7284,(R Z164 u8 8)⟩,⟨Z1114,Z4666,Z1114,Z1114⟩,⟨(R u37 Z1970 37),Z5633,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2784,(R Z6752 u68 68),Z2784,Z2784⟩⟩,⟨⟨Z509,Z3707,Z7509,Z509⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z4793 u8 8) u72 72),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2200 108),(R Z5998 u68 68),(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨Z2905,(R Z6877 u68 68),Z2905,Z2905⟩⟩,⟨⟨Z702,(R (R Z3990 u8 8) u72 72),(R Z7654 u99 99),Z702⟩,⟨Z1483,(R (R Z4903 u8 8) u72 72),Z1483,Z1483⟩,⟨Z2371,Z6201,Z2371,Z2371⟩,⟨(R u121 Z3137 121),(R Z7007 u99 99),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z904,Z4290,Z904,Z904⟩,⟨(R u91 Z1596 91),Z5339,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u98 Z2584 98),(R Z6582 u99 99),(R u98 Z2584 98),(R u98 Z2584 98)⟩,⟨Z3275,Z7147,Z3275,Z3275⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3301,Z7185,(R u1 Z10 1)⟩,⟨Z935,Z4443,Z935,Z935⟩,⟨(R Z1655 u80 80),Z5405,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u52 Z2653 52),Z6628,(R u52 Z2653 52),(R u52 Z2653 52)⟩⟩,⟨⟨(R Z298 u102 102),Z3545,(R (R Z7330 u21 21) u85 85),(R Z298 u102 102)⟩,⟨Z1156,(R (R Z4738 u8 8) u72 72),Z1156,Z1156⟩,⟨(R Z2058 u102 102),Z5750,(R Z2058 u102 102),(R Z2058 u102 102)⟩,⟨Z2833,(R Z6794 u68 68),Z2833,Z2833⟩⟩,⟨⟨(R u16 Z576 16),Z3757,Z7558,(R u16 Z576 16)⟩,⟨Z1352,(R (R Z4822 u8 8) u72 72),Z1352,Z1352⟩,⟨(R u108 Z2267 108),(R Z6065 u99 99),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 Z2942 121),Z6909,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u16 Z731 16),Z4102,(R Z7773 u99 99),(R u16 Z731 16)⟩,⟨Z1518,Z5085,Z1518,Z1518⟩,⟨Z2418,(R (R Z6350 u21 21) u85 85),Z2418,Z2418⟩,⟨Z3192,Z7041,Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3317,(R (R Z7221 u21 21) u85 85),(R (R u65 Z34 65) u97 97)⟩,⟨Z989,Z4526,Z989,Z989⟩,⟨Z1787,Z5459,Z1787,Z1787⟩,⟨(R u52 Z2670 52),(R Z6714 u68 68),(R u52 Z2670 52),(R u52 Z2670 52)⟩⟩,⟨⟨(R u1 Z417 1),Z3579,Z7371,(R u1 Z417 1)⟩,⟨(R Z1198 u85 85),(R (R Z4758 u8 8) u72 72),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2124,Z5853,Z2124,Z2124⟩,⟨Z2861,(R (R (R Z6816 u21 21) u68 68) u85 85),Z2861,Z2861⟩⟩,⟨⟨Z654,Z3833,(R (R Z7582 u21 21) u85 85),Z654⟩,⟨(R u91 Z1388 91),(R (R Z4855 u8 8) u72 72),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u37 Z2296 37),Z6098,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 Z2978 121),(R (R Z6946 u21 21) u85 85),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z774 u80 80),Z4170,Z7807,(R Z774 u80 80)⟩,⟨Z1541,Z5174,Z1541,Z1541⟩,⟨Z2449,(R (R Z6402 u21 21) u85 85),Z2449,Z2449⟩,⟨Z3208,Z7083,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3376,(R Z7262 u99 99),(R u1 Z90 1)⟩,⟨(R (R Z1039 u68 68) u116 116),Z4610,(R (R Z1039 u68 68) u116 116),(R (R Z1039 u68 68) u116 116)⟩,⟨(R u101 Z1896 101),Z5568,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2755,(R Z6736 u68 68),Z2755,Z2755⟩⟩,⟨⟨Z481,Z3661,(R (R Z7490 u21 21) u85 85),Z481⟩,⟨Z1236,(R (R Z4776 u8 8) u72 72),Z1236,Z1236⟩,⟨(R u108 (R u98 Z2157 98) 108),(R Z5976 u68 68),(R u108 (R u98 Z2157 98) 108),(R u108 (R u98 Z2157 98) 108)⟩,⟨(R u52 Z2877 52),(R (R Z6855 u68 68) u99 99),(R u52 Z2877 52),(R u52 Z2877 52)⟩⟩,⟨⟨Z680,Z3880,(R (R Z7618 u21 21) u85 85),Z680⟩,⟨(R u91 Z1424 91),(R (R Z4886 u8 8) u72 72),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2342,Z6168,Z2342,Z2342⟩,⟨(R Z3075 u44 44),(R Z6973 u99 99),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R u16 (R Z802 u8 8) 16),Z4242,Z7852,(R u16 (R Z802 u8 8) 16)⟩,⟨(R u27 Z1565 27),Z5317,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u121 Z2516 121),Z6450,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3262,(R Z7109 u99 99),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3443,Z7291,(R u37 (R u1 Z201 1) 37)⟩,⟨Z1134,Z4682,Z1134,Z1134⟩,⟨(R u37 Z1974 37),Z5656,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2792,(R Z6758 u68 68),Z2792,Z2792⟩⟩,⟨⟨(R u27 Z518 27),Z3716,Z7520,(R u27 Z518 27)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z4797 u8 8) u72 72),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2250 108),(R Z6010 u68 68),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R Z2910 u116 116),Z6885,(R Z2910 u116 116),(R Z2910 u116 116)⟩⟩,⟨⟨Z706,(R (R Z4006 u8 8) u72 72),Z7661,Z706⟩,⟨(R Z1499 u85 85),Z4937,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R Z2379 u102 102),Z6210,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨(R u121 Z3144 121),Z7013,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z908,Z4310,Z908,Z908⟩,⟨(R u16 Z1614 16),Z5350,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R Z2589 u116 116),(R Z6594 u99 99),(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3279,Z7160,Z3279,Z3279⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3305,Z7203,(R u1 Z16 1)⟩,⟨(R u27 Z947 27),Z4458,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5410,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u52 Z2657 52),Z6670,(R u52 Z2657 52),(R u52 Z2657 52)⟩⟩,⟨⟨(R Z323 u8 8),Z3551,Z7337,(R Z323 u8 8)⟩,⟨(R Z1170 u21 21),(R (R Z4744 u8 8) u72 72),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R (R Z2063 u72 72) u102 102),Z5779,(R (R Z2063 u72 72) u102 102),(R (R Z2063 u72 72) u102 102)⟩,⟨Z2839,(R Z6800 u68 68),Z2839,Z2839⟩⟩,⟨⟨(R u108 Z595 108),Z3799,Z7565,(R u108 Z595 108)⟩,⟨Z1357,(R (R Z4827 u8 8) u72 72),Z1357,Z1357⟩,⟨(R u108 Z2272 108),Z6069,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u57 Z2947 57),Z6915,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z742,Z4118,(R Z7784 u99 99),Z742⟩,⟨Z1528,Z5099,Z1528,Z1528⟩,⟨Z2430,Z6360,Z2430,Z2430⟩,⟨Z3196,Z7048,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3337,(R (R Z7226 u21 21) u85 85),(R u1 Z38 1)⟩,⟨(R u52 Z1002 52),Z4542,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u52 Z1824 52),Z5468,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u37 Z2706 37),(R Z6719 u68 68),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R u65 Z441 65),Z3599,Z7376,(R u65 Z441 65)⟩,⟨Z1202,(R (R Z4763 u8 8) u72 72),Z1202,Z1202⟩,⟨(R Z2140 u44 44),Z5865,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u52 Z2865 52),(R Z6823 u68 68),(R u52 Z2865 52),(R u52 Z2865 52)⟩⟩,⟨⟨Z668,Z3841,(R (R Z7587 u21 21) u85 85),Z668⟩,⟨(R u91 Z1392 91),(R (R Z4861 u8 8) u72 72),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2311 101),(R (R Z6118 u21 21) u85 85),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2982 121),Z6951,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u16 Z780 16),Z4186,Z7815,(R u16 Z780 16)⟩,⟨Z1545,Z5179,Z1545,Z1545⟩,⟨(R Z2456 u44 44),(R (R (R Z6414 u21 21) u85 85) u99 99),(R Z2456 u44 44),(R Z2456 u44 44)⟩,⟨Z3219,Z7089,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3384,Z7267,(R u1 Z100 1)⟩,⟨Z1106,Z4630,Z1106,Z1106⟩,⟨(R u101 Z1903 101),Z5587,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R Z2774 u38 38),(R Z6742 u68 68),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z485,Z3670,(R (R Z7496 u21 21) u85 85),Z485⟩,⟨(R Z1248 u72 72),(R (R Z4784 u8 8) u72 72),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2162,(R Z5982 u68 68),Z2162,Z2162⟩,⟨Z2888,(R Z6861 u68 68),Z2888,Z2888⟩⟩,⟨⟨(R u16 Z684 16),Z3886,(R (R Z7624 u21 21) u85 85),(R u16 Z684 16)⟩,⟨(R u91 Z1428 91),(R (R Z4891 u8 8) u72 72),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2354 u38 38),Z6180,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3105,Z6979,Z3105,Z3105⟩⟩,⟨⟨(R u65 Z859 65),Z4258,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1572 27),Z5322,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2537 u97 97),Z6476,(R Z2537 u97 97),(R Z2537 u97 97)⟩,⟨Z3266,Z7122,Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3463,Z7309,(R u101 (R u65 Z233 65) 101)⟩,⟨Z1138,Z4702,Z1138,Z1138⟩,⟨(R u101 Z1998 101),Z5715,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R Z2802 u102 102),(R Z6763 u68 68),(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R u91 Z544 91),Z3722,(R Z7536 u99 99),(R u91 Z544 91)⟩,⟨Z1321,(R (R Z4803 u8 8) u72 72),Z1321,Z1321⟩,⟨(R u108 Z2254 108),(R Z6024 u68 68),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u57 Z2917 57),Z6893,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z716,(R (R Z4022 u8 8) u72 72),Z7673,Z716⟩,⟨Z1504,Z5038,Z1504,Z1504⟩,⟨Z2388,Z6226,Z2388,Z2388⟩,⟨Z3158,Z7024,Z3158,Z3158⟩⟩,⟨⟨Z918,Z4334,Z918,Z918⟩,⟨(R u16 Z1622 16),Z5369,(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨(R u52 Z2604 52),Z6605,(R u52 Z2604 52),(R u52 Z2604 52)⟩,⟨Z3283,Z7165,Z3283,Z3283⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3309,Z7209,(R u65 Z21 65)⟩,⟨(R u91 Z970 91),Z4486,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),Z5426,(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,⟨(R u52 Z2661 52),Z6686,(R u52 Z2661 52),(R u52 Z2661 52)⟩⟩,⟨⟨(R Z347 u72 72),Z3568,Z7347,(R Z347 u72 72)⟩,⟨Z1182,(R (R Z4750 u8 8) u72 72),Z1182,Z1182⟩,⟨Z2086,Z5786,Z2086,Z2086⟩,⟨Z2853,(R Z6805 u68 68),Z2853,Z2853⟩⟩,⟨⟨Z621,Z3813,(R (R Z7570 u21 21) u85 85),Z621⟩,⟨(R u91 Z1379 91),(R (R Z4838 u8 8) u72 72),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2276,Z6078,Z2276,Z2276⟩,⟨(R u57 Z2952 57),Z6921,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z764,Z4134,(R Z7789 u99 99),Z764⟩,⟨Z1533,Z5140,Z1533,Z1533⟩,⟨Z2434,Z6371,Z2434,Z2434⟩,⟨Z3200,Z7057,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3352,Z7233,(R u65 Z66 65)⟩,⟨(R u52 Z1007 52),Z4562,(R u52 Z1007 52),(R u52 Z1007 52)⟩,⟨(R u108 (R u98 Z1855 98) 108),Z5496,(R u108 (R u98 Z1855 98) 108),(R u108 (R u98 Z1855 98) 108)⟩,⟨(R Z2722 u21 21),(R Z6725 u68 68),(R Z2722 u21 21),(R Z2722 u21 21)⟩⟩,⟨⟨Z455,Z3613,Z7387,Z455⟩,⟨(R Z1222 u8 8),(R (R Z4767 u8 8) u72 72),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u108 (R u98 Z2145 98) 108),(R Z5955 u68 68),(R u108 (R u98 Z2145 98) 108),(R u108 (R u98 Z2145 98) 108)⟩,⟨Z2869,(R (R Z6830 u68 68) u99 99),Z2869,Z2869⟩⟩,⟨⟨(R u16 Z672 16),Z3860,(R (R (R Z7602 u21 21) u85 85) u99 99),(R u16 Z672 16)⟩,⟨(R u27 Z1398 27),(R (R Z4865 u8 8) u72 72),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2320 101),Z6140,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z6960 u21 21) u85 85),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u16 Z787 16),Z4206,Z7835,(R u16 Z787 16)⟩,⟨Z1549,Z5294,Z1549,Z1549⟩,⟨(R u108 Z2466 108),(R (R Z6426 u21 21) u85 85),(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3245,(R (R Z7096 u21 21) u85 85),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u99 99),Z3390,Z7278,(R (R Z139 u68 68) u99 99)⟩,⟨Z1110,Z4650,Z1110,Z1110⟩,⟨(R u37 Z1960 37),Z5603,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R Z2779 u38 38),(R Z6747 u68 68),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z501,Z3692,(R Z7503 u99 99),Z501⟩,⟨(R Z1252 u72 72),(R (R Z4788 u8 8) u72 72),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2188,(R Z5987 u68 68),Z2188,Z2188⟩,⟨Z2895,(R Z6872 u68 68),Z2895,Z2895⟩⟩,⟨⟨Z688,(R (R Z3978 u8 8) u72 72),(R (R Z7631 u21 21) u85 85),Z688⟩,⟨Z1447,(R (R Z4899 u8 8) u72 72),Z1447,Z1447⟩,⟨Z2362,Z6190,Z2362,Z2362⟩,⟨(R u57 Z3118 57),(R Z7001 u99 99),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z894,Z4274,Z894,Z894⟩,⟨(R u91 Z1586 91),Z5326,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u52 Z2554 52),(R Z6570 u99 99),(R u52 Z2554 52),(R u52 Z2554 52)⟩,⟨Z3270,(R Z7142 u99 99),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z3472,Z7317,(R (R Z270 u8 8) u38 38)⟩,⟨(R Z1142 u85 85),Z4718,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2016,Z5734,Z2016,Z2016⟩,⟨Z2806,(R Z6768 u68 68),Z2806,Z2806⟩⟩,⟨⟨(R u91 Z554 91),Z3745,Z7541,(R u91 Z554 91)⟩,⟨Z1330,(R (R Z4809 u8 8) u72 72),Z1330,Z1330⟩,⟨(R u108 Z2259 108),Z6034,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z2932 121),Z6899,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4039 u8 8) u72 72),Z7680,(R Z720 u80 80)⟩,⟨Z1508,Z5069,Z1508,Z1508⟩,⟨Z2401,Z6238,Z2401,Z2401⟩,⟨Z3174,Z7029,Z3174,Z3174⟩⟩,⟨⟨Z926,Z4366,Z926,Z926⟩,⟨Z1636,Z5376,Z1636,Z1636⟩,⟨(R Z2642 u116 116),Z6617,(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3289,Z7174,Z3289,Z3289⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3298,Z7180,(R u1 Z7 1)⟩,⟨Z932,Z4434,Z932,Z932⟩,⟨Z1650,Z5399,Z1650,Z1650⟩,⟨(R u52 Z2650 52),Z6625,(R u52 Z2650 52),(R u52 Z2650 52)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3495,(R (R Z7326 u21 21) u85 85),(R (R Z295 u72 72) u102 102)⟩,⟨Z1147,(R (R Z4735 u8 8) u72 72),Z1147,Z1147⟩,⟨(R (R Z2037 u8 8) u38 38),Z5747,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨Z2827,(R Z6776 u68 68),Z2827,Z2827⟩⟩,⟨⟨Z565,Z3752,Z7554,Z565⟩,⟨Z1347,(R (R Z4819 u8 8) u72 72),Z1347,Z1347⟩,⟨(R u108 Z2264 108),(R (R Z6052 u21 21) u85 85),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z2938 121),Z6905,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u16 Z726 16),Z4082,Z7721,(R u16 Z726 16)⟩,⟨Z1515,Z5082,Z1515,Z1515⟩,⟨Z2412,Z6270,Z2412,Z2412⟩,⟨Z3181,Z7037,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3314,(R (R Z7216 u21 21) u85 85),(R u65 Z28 65)⟩,⟨(R u91 Z980 91),Z4514,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1770,Z5443,Z1770,Z1770⟩,⟨(R u52 Z2666 52),Z6704,(R u52 Z2666 52),(R u52 Z2666 52)⟩⟩,⟨⟨Z406,Z3575,(R Z7367 u99 99),Z406⟩,⟨(R Z1195 u85 85),(R (R Z4755 u8 8) u72 72),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u121 Z2106 121),Z5850,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2858,(R (R (R Z6812 u21 21) u68 68) u85 85),Z2858,Z2858⟩⟩,⟨⟨Z647,Z3823,(R (R Z7577 u21 21) u85 85),Z647⟩,⟨(R u91 Z1384 91),(R (R Z4851 u8 8) u72 72),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u37 Z2287 37),Z6094,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 Z2975 121),Z6929,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z771 u80 80),Z4154,Z7803,(R Z771 u80 80)⟩,⟨Z1538,Z5152,Z1538,Z1538⟩,⟨Z2443,Z6391,Z2443,Z2443⟩,⟨Z3205,Z7066,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3372,(R Z7257 u99 99),(R u98 (R u65 Z71 65) 98)⟩,⟨(R Z1036 u68 68),Z4590,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u37 Z1885 37),Z5545,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u101 Z2740 101),(R Z6731 u68 68),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z475,Z3645,Z7396,Z475⟩,⟨Z1231,(R (R Z4772 u8 8) u72 72),Z1231,Z1231⟩,⟨(R u108 (R u98 Z2154 98) 108),(R Z5964 u68 68),(R u108 (R u98 Z2154 98) 108),(R u108 (R u98 Z2154 98) 108)⟩,⟨Z2874,(R (R Z6851 u68 68) u99 99),Z2874,Z2874⟩⟩,⟨⟨Z677,Z3873,(R (R Z7609 u21 21) u85 85),Z677⟩,⟨(R u91 Z1421 91),(R (R Z4882 u8 8) u72 72),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2333,Z6165,Z2333,Z2333⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z6968 u21 21) u85 85),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z4226,Z7846,(R u16 (R Z798 u8 8) 16)⟩,⟨(R u27 Z1558 27),Z5314,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2475,(R (R Z6439 u21 21) u85 85),Z2475,Z2475⟩,⟨Z3258,(R (R Z7104 u21 21) u85 85),Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z165,Z3432,Z7285,Z165⟩,⟨Z1115,Z4670,Z1115,Z1115⟩,⟨(R u37 Z1971 37),Z5636,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2786,(R Z6753 u68 68),Z2786,Z2786⟩⟩,⟨⟨Z510,Z3708,Z7510,Z510⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z4794 u8 8) u72 72),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2203 108),(R Z6000 u68 68),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R Z2906 u116 116),(R Z6881 u68 68),(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨Z703,(R (R Z3994 u8 8) u72 72),(R Z7655 u99 99),Z703⟩,⟨(R Z1494 u85 85),Z4906,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2374,Z6202,Z2374,Z2374⟩,⟨(R u121 Z3138 121),(R Z7008 u99 99),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z905,Z4294,Z905,Z905⟩,⟨(R u91 Z1597 91),Z5340,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2585,(R Z6584 u99 99),Z2585,Z2585⟩,⟨Z3276,Z7149,Z3276,Z3276⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3302,Z7186,(R u1 Z11 1)⟩,⟨(R u27 Z938 27),Z4446,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R Z1656 u80 80),Z5407,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u52 Z2654 52),Z6654,(R u52 Z2654 52),(R u52 Z2654 52)⟩⟩,⟨⟨Z300,Z3546,(R (R Z7331 u21 21) u85 85),Z300⟩,⟨Z1158,(R (R Z4739 u8 8) u72 72),Z1158,Z1158⟩,⟨(R (R Z2059 u72 72) u102 102),Z5752,(R (R Z2059 u72 72) u102 102),(R (R Z2059 u72 72) u102 102)⟩,⟨Z2834,(R Z6795 u68 68),Z2834,Z2834⟩⟩,⟨⟨(R u16 Z577 16),Z3760,Z7559,(R u16 Z577 16)⟩,⟨Z1354,(R (R Z4823 u8 8) u72 72),Z1354,Z1354⟩,⟨(R u108 Z2268 108),(R Z6066 u99 99),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 Z2943 121),Z6911,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u16 Z732 16),Z4106,(R Z7774 u99 99),(R u16 Z732 16)⟩,⟨Z1524,Z5091,Z1524,Z1524⟩,⟨Z2424,Z6353,Z2424,Z2424⟩,⟨Z3193,(R Z7044 u99 99),Z3193,Z3193⟩⟩⟩,⟨⟨⟨Z35,Z3319,(R (R Z7222 u21 21) u85 85),Z35⟩,⟨Z995,Z4530,Z995,Z995⟩,⟨Z1788,Z5460,Z1788,Z1788⟩,⟨(R u52 Z2673 52),(R Z6715 u68 68),(R u52 Z2673 52),(R u52 Z2673 52)⟩⟩,⟨⟨(R u1 Z424 1),Z3589,Z7372,(R u1 Z424 1)⟩,⟨Z1199,(R (R Z4759 u8 8) u72 72),Z1199,Z1199⟩,⟨Z2136,Z5854,Z2136,Z2136⟩,⟨Z2862,(R (R (R Z6817 u21 21) u68 68) u85 85),Z2862,Z2862⟩⟩,⟨⟨Z660,Z3835,(R (R Z7583 u21 21) u85 85),Z660⟩,⟨(R u91 Z1389 91),(R (R Z4856 u8 8) u72 72),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2304 101),Z6100,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2979 121),Z6947,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z775 u80 80),Z4174,Z7809,(R Z775 u80 80)⟩,⟨Z1542,Z5175,Z1542,Z1542⟩,⟨(R u16 Z2450 16),(R (R Z6404 u21 21) u85 85),(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨Z3209,Z7084,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3378,(R Z7263 u99 99),(R u1 Z91 1)⟩,⟨(R (R Z1040 u68 68) u116 116),Z4618,(R (R Z1040 u68 68) u116 116),(R (R Z1040 u68 68) u116 116)⟩,⟨(R u101 Z1897 101),Z5572,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2758,(R Z6737 u68 68),Z2758,Z2758⟩⟩,⟨⟨Z482,Z3663,(R (R (R Z7492 u21 21) u85 85) u99 99),Z482⟩,⟨Z1240,(R (R Z4777 u8 8) u72 72),Z1240,Z1240⟩,⟨(R u108 (R u98 Z2158 98) 108),(R (R (R Z5978 u21 21) u68 68) u85 85),(R u108 (R u98 Z2158 98) 108),(R u108 (R u98 Z2158 98) 108)⟩,⟨(R u52 Z2878 52),(R Z6857 u68 68),(R u52 Z2878 52),(R u52 Z2878 52)⟩⟩,⟨⟨Z681,Z3881,(R (R Z7620 u21 21) u85 85),Z681⟩,⟨(R u91 Z1425 91),(R (R Z4887 u8 8) u72 72),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2350 u38 38),Z6177,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u108 Z3094 108),Z6974,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z4246,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u27 Z1566 27),Z5318,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u121 Z2519 121),(R Z6460 u99 99),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3263,Z7110,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3446,Z7292,(R u37 (R u1 Z207 1) 37)⟩,⟨Z1135,Z4690,Z1135,Z1135⟩,⟨(R u101 Z1986 101),Z5659,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2794,(R Z6759 u68 68),Z2794,Z2794⟩⟩,⟨⟨(R u27 Z522 27),Z3718,(R Z7531 u99 99),(R u27 Z522 27)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z4798 u8 8) u72 72),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2251 108),(R Z6012 u68 68),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R Z2911 u116 116),(R (R Z6888 u21 21) u85 85),(R Z2911 u116 116),(R Z2911 u116 116)⟩⟩,⟨⟨Z707,(R (R Z4010 u8 8) u72 72),Z7662,Z707⟩,⟨Z1500,Z4948,Z1500,Z1500⟩,⟨(R Z2380 u102 102),Z6214,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨(R u121 Z3149 121),Z7014,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z909,Z4318,Z909,Z909⟩,⟨(R u16 Z1618 16),Z5352,(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨Z2594,(R Z6596 u99 99),Z2594,Z2594⟩,⟨Z3280,Z7161,Z3280,Z3280⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3306,Z7204,(R u1 Z18 1)⟩,⟨(R u27 Z954 27),Z4462,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5411,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u52 Z2658 52),Z6671,(R u52 Z2658 52),(R u52 Z2658 52)⟩⟩,⟨⟨(R Z324 u8 8),Z3563,Z7338,(R Z324 u8 8)⟩,⟨(R Z1174 u21 21),(R (R Z4747 u8 8) u72 72),(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u57 Z2067 57),Z5780,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2840,(R Z6801 u68 68),Z2840,Z2840⟩⟩,⟨⟨(R u108 Z607 108),Z3805,Z7566,(R u108 Z607 108)⟩,⟨Z1358,(R (R Z4834 u8 8) u72 72),Z1358,Z1358⟩,⟨(R u108 Z2273 108),Z6070,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u57 Z2948 57),Z6916,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z750,Z4122,(R Z7785 u99 99),Z750⟩,⟨Z1529,Z5100,Z1529,Z1529⟩,⟨Z2431,(R Z6366 u99 99),Z2431,Z2431⟩,⟨Z3197,Z7050,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3339,(R Z7229 u99 99),(R u1 Z40 1)⟩,⟨Z1003,Z4546,Z1003,Z1003⟩,⟨Z1825,Z5489,Z1825,Z1825⟩,⟨(R u37 Z2708 37),(R Z6720 u68 68),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u65 Z443 65),Z3602,Z7383,(R u65 Z443 65)⟩,⟨Z1203,(R (R Z4764 u8 8) u72 72),Z1203,Z1203⟩,⟨(R (R Z2141 u34 34) u44 44),Z5869,(R (R Z2141 u34 34) u44 44),(R (R Z2141 u34 34) u44 44)⟩,⟨(R u52 Z2866 52),(R Z6824 u68 68),(R u52 Z2866 52),(R u52 Z2866 52)⟩⟩,⟨⟨Z669,Z3854,(R (R (R Z7597 u21 21) u85 85) u99 99),Z669⟩,⟨(R u91 Z1393 91),(R (R Z4862 u8 8) u72 72),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2313 101),(R Z6134 u99 99),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z2998,Z6954,Z2998,Z2998⟩⟩,⟨⟨(R u16 Z781 16),Z4190,Z7816,(R u16 Z781 16)⟩,⟨Z1546,Z5184,Z1546,Z1546⟩,⟨(R u108 Z2462 108),(R (R (R Z6416 u21 21) u85 85) u99 99),(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3233,Z7090,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3385,Z7269,(R u1 Z101 1)⟩,⟨Z1107,Z4634,Z1107,Z1107⟩,⟨(R (R u101 (R Z1904 u97 97) 101) u102 102),Z5591,(R (R u101 (R Z1904 u97 97) 101) u102 102),(R (R u101 (R Z1904 u97 97) 101) u102 102)⟩,⟨(R Z2776 u38 38),(R Z6743 u68 68),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z491,Z3689,(R (R Z7498 u21 21) u85 85),Z491⟩,⟨Z1249,(R (R Z4785 u8 8) u72 72),Z1249,Z1249⟩,⟨(R u98 Z2163 98),(R Z5984 u68 68),(R u98 Z2163 98),(R u98 Z2163 98)⟩,⟨Z2889,(R Z6862 u68 68),Z2889,Z2889⟩⟩,⟨⟨(R u16 Z685 16),Z3891,(R (R Z7625 u21 21) u85 85),(R u16 Z685 16)⟩,⟨(R u91 Z1429 91),(R (R Z4892 u8 8) u72 72),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2355 u38 38),(R (R Z6182 u21 21) u85 85),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u57 Z3106 57),Z6980,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u65 Z866 65),Z4262,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1580 91),Z5323,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2541,(R Z6498 u99 99),Z2541,Z2541⟩,⟨Z3267,(R Z7137 u99 99),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3469,(R Z7311 u99 99),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1139,Z4706,Z1139,Z1139⟩,⟨(R u101 Z1999 101),Z5730,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R Z2803 u102 102),(R Z6765 u68 68),(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨(R u91 Z546 91),Z3724,(R Z7537 u99 99),(R u91 Z546 91)⟩,⟨Z1323,(R (R Z4804 u8 8) u72 72),Z1323,Z1323⟩,⟨(R u108 Z2256 108),(R Z6026 u68 68),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u57 Z2929 57),Z6895,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z717,(R (R Z4026 u8 8) u72 72),Z7675,Z717⟩,⟨Z1505,Z5040,Z1505,Z1505⟩,⟨Z2389,Z6230,Z2389,Z2389⟩,⟨Z3166,Z7025,Z3166,Z3166⟩⟩,⟨⟨Z920,Z4342,Z920,Z920⟩,⟨(R u16 Z1623 16),Z5370,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨Z2606,Z6606,Z2606,Z2606⟩,⟨Z3284,Z7166,Z3284,Z3284⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3310,Z7210,(R u65 Z22 65)⟩,⟨(R u91 Z971 91),Z4494,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),Z5428,(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,⟨(R u52 Z2662 52),Z6688,(R u52 Z2662 52),(R u52 Z2662 52)⟩⟩,⟨⟨(R Z348 u72 72),Z3569,Z7350,(R Z348 u72 72)⟩,⟨Z1183,(R (R Z4751 u8 8) u72 72),Z1183,Z1183⟩,⟨(R u121 Z2093 121),Z5843,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2854,(R (R (R Z6806 u21 21) u68 68) u85 85),Z2854,Z2854⟩⟩,⟨⟨Z640,Z3814,(R (R Z7572 u21 21) u85 85),Z640⟩,⟨(R u91 Z1380 91),(R (R Z4845 u8 8) u72 72),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u37 Z2278 37),Z6082,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z2953 57),(R Z6923 u99 99),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z765,Z4138,(R Z7790 u99 99),Z765⟩,⟨Z1534,Z5141,Z1534,Z1534⟩,⟨Z2435,Z6372,Z2435,Z2435⟩,⟨Z3201,(R Z7059 u99 99),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3353,Z7235,(R u65 Z67 65)⟩,⟨(R u52 Z1008 52),Z4570,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u37 Z1879 37),Z5498,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u101 Z2729 101),(R Z6726 u68 68),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z459,Z3615,Z7389,Z459⟩,⟨(R Z1224 u8 8),(R (R Z4768 u8 8) u72 72),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u108 Z2147 108),(R Z5956 u68 68),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u52 Z2870 52),(R Z6833 u68 68),(R u52 Z2870 52),(R u52 Z2870 52)⟩⟩,⟨⟨(R u16 Z673 16),Z3861,(R (R (R Z7603 u21 21) u85 85) u99 99),(R u16 Z673 16)⟩,⟨(R u27 Z1401 27),(R (R Z4867 u8 8) u72 72),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2322 101),Z6146,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R (R Z6962 u21 21) u85 85) u99 99),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u16 Z789 16),Z4210,Z7836,(R u16 Z789 16)⟩,⟨Z1550,Z5297,Z1550,Z1550⟩,⟨(R u108 Z2467 108),(R (R Z6428 u21 21) u85 85),(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3246,(R (R (R Z7098 u21 21) u85 85) u99 99),Z3246,Z3246⟩⟩⟩,⟨⟨⟨Z161,Z3412,Z7280,Z161⟩,⟨Z1111,Z4654,Z1111,Z1111⟩,⟨(R u37 Z1961 37),Z5604,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2780,(R Z6748 u68 68),Z2780,Z2780⟩⟩,⟨⟨Z506,Z3694,Z7504,Z506⟩,⟨(R Z1253 u72 72),(R (R Z4789 u8 8) u72 72),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R Z2193 u44 44),(R Z5988 u68 68),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨Z2899,(R Z6873 u68 68),Z2899,Z2899⟩⟩,⟨⟨Z689,(R (R Z3979 u8 8) u72 72),(R (R Z7632 u21 21) u85 85),Z689⟩,⟨(R Z1469 u21 21),(R (R Z4900 u8 8) u72 72),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2365,Z6192,Z2365,Z2365⟩,⟨(R u57 Z3123 57),(R Z7003 u99 99),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z896,Z4278,Z896,Z896⟩,⟨(R u91 Z1590 91),Z5333,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u98 Z2573 98),(R Z6572 u99 99),(R u98 Z2573 98),(R u98 Z2573 98)⟩,⟨Z3271,(R Z7143 u99 99),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z3475,(R (R Z7320 u21 21) u85 85),(R (R Z271 u8 8) u38 38)⟩,⟨(R Z1143 u85 85),Z4726,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R Z2032 u38 38),Z5735,(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨Z2808,(R (R Z6770 u68 68) u99 99),Z2808,Z2808⟩⟩,⟨⟨(R u91 Z555 91),Z3746,Z7543,(R u91 Z555 91)⟩,⟨Z1331,(R (R Z4810 u8 8) u72 72),Z1331,Z1331⟩,⟨(R u108 Z2260 108),Z6036,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 Z2933 121),Z6900,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4042 u8 8) u72 72),Z7685,(R Z721 u80 80)⟩,⟨Z1509,Z5073,Z1509,Z1509⟩,⟨Z2404,(R (R Z6242 u21 21) u85 85),Z2404,Z2404⟩,⟨Z3175,Z7030,Z3175,Z3175⟩⟩,⟨⟨Z927,Z4402,Z927,Z927⟩,⟨Z1641,Z5377,Z1641,Z1641⟩,⟨(R (R Z2644 u99 99) u116 116),Z6618,(R (R Z2644 u99 99) u116 116),(R (R Z2644 u99 99) u116 116)⟩,⟨Z3291,(R (R Z7175 u21 21) u85 85),Z3291,Z3291⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36724 ok36724)
