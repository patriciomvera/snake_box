import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s25265 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 900827138327379996) (lf 155653) (lf 155653)) (node (lf 15772115119) (lf 806232303625043980) (lf 15772115119) (lf 15772115119)) (node (lf 134155184283858) (lf 10335322138) (lf 134155184283858) (lf 134155184283858)) (lf 2056371)) (node (node (lf 1220629) (lf 1116999922052169780) (lf 1220629) (lf 1220629)) (node (lf 1482931) (lf 129754385449028) (lf 1482931) (lf 1482931)) (node (lf 8265136760400524181660) (lf 990882084149657636) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 141304224768237)) (node (node (lf 51129237020685) (lf 8264852999531353325596) (lf 51129237020685) (lf 51129237020685)) (node (lf 8523341871) (lf 8191147079233580695564) (lf 8523341871) (lf 8523341871)) (node (lf 130307766132901) (lf 1153043558988234820) (lf 130307766132901) (lf 130307766132901)) (lf 3260685)) (node (node (lf 1008911880453079192) (lf 9298167906335885885470) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 15570903238) (lf 7305703364793423233038) (lf 15570903238) (lf 15570903238)) (lf 1941613) (lf 3277145))) (node (node (node (lf 4764852231) (lf 963877533244899358) (lf 4764852231) (lf 4764852231)) (node (lf 15906218125) (lf 12013649934) (lf 15906218125) (lf 15906218125)) (node (lf 5839167561) (lf 8707601881097975398432) (lf 5839167561) (lf 5839167561)) (lf 16980582645)) (node (node (lf 810733705035423890) (lf 1116999922857476160) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 516135) (lf 1153057310265835630) (lf 516135) (lf 516135)) (node (lf 8265145767599913156766) (lf 1044931877553078320) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 115457138711701987074490430)) (node (node (lf 1302559) (lf 9371720694350722990108) (lf 1302559) (lf 1302559)) (node (lf 11806492703664302850080) (lf 1044912086343778316) (lf 11806492703664302850080) (lf 11806492703664302850080)) (node (lf 9076870068535266394278) (lf 1062971565098647632) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3309861)) (node (node (lf 88255274414894044227608580) (lf 8486529186987256873000) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1925339) (lf 1044913185855406094) (lf 1925339) (lf 1925339)) (lf 1135037413527748780) (lf 3408231))) (node (node (node (lf 13691617421) (lf 1035935127954047016) (lf 13691617421) (lf 13691617421)) (node (lf 131403519221927) (lf 135800424005664) (lf 131403519221927) (lf 131403519221927)) (node (lf 12691900407449786155032) (lf 891800691847757856) (lf 12691900407449786155032) (lf 12691900407449786155032)) (lf 2089207)) (node (node (lf 88520954929301) (lf 1008923977362178134) (lf 88520954929301) (lf 88520954929301)) (node (lf 4362543157) (lf 8117234002149041668108) (lf 4362543157) (lf 4362543157)) (node (lf 6510321697) (lf 15838576708) (lf 6510321697) (lf 6510321697)) (lf 8658083937)) (node (node (lf 122606218076311) (lf 7896107269240841109532) (lf 122606218076311) (lf 122606218076311)) (node (lf 1630403) (lf 8707854071681992327180) (lf 1630403) (lf 1630403)) (lf 66527500738633) (lf 3522869)) (node (node (lf 6912598055) (lf 9298185928430976794668) (lf 6912598055) (lf 6912598055)) (node (lf 129757137707148) (lf 90169885884436) (lf 129757137707148) (lf 129757137707148)) (lf 7449976913) (lf 3473785))) (node (node (node (lf 3288604687) (lf 954870335063883822) (lf 3288604687) (lf 3288604687)) (node (lf 3288703017) (lf 655411) (lf 3288703017) (lf 3288703017)) (node (lf 68725987057755) (lf 792723699739787300) (lf 68725987057755) (lf 68725987057755)) (lf 8523833403)) (node (node (lf 120409073901723) (lf 1144040762276560998) (lf 120409073901723) (lf 120409073901723)) (node (lf 16711622825) (lf 8560009903114404757516) (lf 16711622825) (lf 16711622825)) (node (lf 15369789603) (lf 140752253354076) (lf 15369789603) (lf 15369789603)) (lf 141304358772929)) (node (node (lf 6509830173) (lf 9371954881531346681884) (lf 6509830173) (lf 6509830173)) (node (lf 8486466157489772093634) (lf 666610815545278478) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 1117020816129425576) (lf 3227973)) (node (node (lf 11879653543) (lf 9150548947436481200212) (lf 11879653543) (lf 11879653543)) (node (lf 14966972559) (lf 1062930883168206868) (lf 14966972559) (lf 14966972559)) (lf 7047094321) (lf 878297595049787416)))) (node (node (node (node (lf 548883) (lf 1026927927893983260) (lf 548883) (lf 548883)) (node (lf 128655344107682) (lf 12013633548) (lf 128655344107682) (lf 128655344107682)) (node (lf 134155184283796) (lf 127553684439066) (lf 134155184283796) (lf 134155184283796)) (lf 9224480056518695862450)) (node (node (lf 46732801155093) (lf 954870335869190202) (lf 46732801155093) (lf 46732801155093)) (node (lf 1482805) (lf 127555362160720) (lf 1482805) (lf 1482805)) (node (lf 9298167940976408625308) (lf 9445777891021384646692) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 141304224719069)) (node (node (lf 86322065875085) (lf 6420223628153316507676) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953575583) (lf 9395798028) (lf 12953575583) (lf 12953575583)) (node (lf 1099005867797004452) (lf 1071986461069115460) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3211535)) (node (node (lf 1351843) (lf 8412553059507934543912) (lf 1351843) (lf 1351843)) (node (lf 876623) (lf 8707655914397899292686) (lf 876623) (lf 876623)) (lf 59930565189677) (lf 3277149))) (node (node (node (lf 1638568) (lf 1116999920575774750) (lf 1638568) (lf 1638568)) (node (lf 130303739076749) (lf 1062947927880466446) (lf 130303739076749) (lf 130303739076749)) (node (lf 8120967255) (lf 8191147090228696973344) (lf 8120967255) (lf 8120967255)) (lf 16980549861)) (node (node (lf 2080579607) (lf 1026930679290298440) (lf 2080579607) (lf 2080579607)) (node (lf 1515687) (lf 639588117464072204) (lf 1515687) (lf 1515687)) (node (lf 9371950412022486253726) (lf 990888681219424304) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 140203773386943)) (node (node (lf 52228882915351) (lf 8264925057125391384604) (lf 52228882915351) (lf 52228882915351)) (node (lf 106115288670369) (lf 8117459182130410602508) (lf 106115288670369) (lf 106115288670369)) (node (lf 1908841) (lf 1071984262045827152) (lf 1908841) (lf 1908841)) (lf 3457321)) (node (node (lf 99517413531813) (lf 9150620980841263448104) (lf 99517413531813) (lf 99517413531813)) (node (lf 6241787981) (lf 1044913185855504398) (lf 6241787981) (lf 6241787981)) (lf 8523735087) (lf 3285391))) (node (node (node (lf 3154239495) (lf 878300894926897196) (lf 3154239495) (lf 3154239495)) (node (lf 11745419407) (lf 1112516662047604768) (lf 11745419407) (lf 11745419407)) (node (lf 6241869907) (lf 1062937480237973536) (lf 6241869907) (lf 6241869907)) (lf 8658034793)) (node (node (lf 101715631349909) (lf 1144031966183538774) (lf 101715631349909) (lf 101715631349909)) (node (lf 4362543145) (lf 6493947545257412608012) (lf 4362543145) (lf 4362543145)) (node (lf 141302345490653) (lf 122059079008326) (lf 141302345490653) (lf 141302345490653)) (lf 70926889590849)) (node (node (lf 122608365592719) (lf 9298059818845317169180) (lf 122608365592719) (lf 122608365592719)) (node (lf 97926681115943860034904130) (lf 8707863078881247084556) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 7047028777) (lf 3359035)) (node (node (lf 15503515811) (lf 9150611976940543574062) (lf 15503515811) (lf 15503515811)) (node (lf 7449747535) (lf 792714903646765076) (lf 7449747535) (lf 7449747535)) (lf 7449944113) (lf 3375485))) (node (node (node (lf 5436088333) (lf 1035935128356700206) (lf 5436088333) (lf 5436088333)) (node (lf 532529) (lf 16577691740) (lf 532529) (lf 532529)) (node (lf 68725987057693) (lf 11006509092) (lf 68725987057693) (lf 68725987057693)) (lf 16980598971)) (node (node (lf 981886983818403986) (lf 7822122132363240767512) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 11585104751532957909018) (lf 90169349013516) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 57731139264581) (lf 140753058660456) (lf 57731139264581) (lf 57731139264581)) (lf 141303956119745)) (node (node (lf 88521357631641) (lf 9371972895929856196636) (lf 88521357631641) (lf 88521357631641)) (node (lf 1646665) (lf 87970459942926) (lf 1646665) (lf 1646665)) (lf 1925227) (lf 3162439)) (node (node (lf 11879653541) (lf 9150593984532266614870) (lf 11879653541) (lf 11879653541)) (node (lf 663625) (lf 8560280123490093989908) (lf 663625) (lf 663625)) (lf 13577380159482652917808) (lf 963877532842246168)))) (node (node (node (node (lf 1597603) (lf 1144021518205829148) (lf 1597603) (lf 1597603)) (node (lf 59926672416805) (lf 135799081926668) (lf 59926672416805) (lf 59926672416805)) (node (lf 122609976631495) (lf 84667764604954) (lf 122609976631495) (lf 122609976631495)) (lf 8121131093)) (node (node (lf 83418980840616371454885892) (lf 1135014320964337722) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 93091568007182266614972436) (lf 130853897093200) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 69825498701855) (lf 120958090969136) (lf 69825498701855) (lf 69825498701855)) (lf 1153060609606975724)) (node (node (lf 121506840682645) (lf 8486258964412544385052) (lf 121506840682645) (lf 121506840682645)) (node (lf 17114325179) (lf 122055186694156) (lf 17114325179) (lf 17114325179)) (node (lf 61029942616135) (lf 1062958370958999622) (lf 61029942616135) (lf 61029942616135)) (lf 3277077)) (node (node (lf 1351717) (lf 7896161319033439420456) (lf 1351717) (lf 1351717)) (node (lf 1679555) (lf 9530114062) (lf 1679555) (lf 1679555)) (lf 8389500973) (lf 3277151))) (node (node (node (lf 122891) (lf 878297596123529256) (lf 122891) (lf 122891)) (node (lf 11142328850567662002214) (lf 1112518860265586708) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 6510256153) (lf 108862389141536) (lf 6510256153) (lf 6510256153)) (lf 16443547829)) (node (node (lf 14429659287) (lf 1144024269602144328) (lf 14429659287) (lf 14429659287)) (node (lf 1466535) (lf 8559928838321111941132) (lf 1466535) (lf 1466535)) (node (lf 70925010329693) (lf 8707908134668730171440) (lf 70925010329693) (lf 70925010329693)) (lf 9408965512754617893054)) (node (node (lf 105014166282395) (lf 9297942725255005323292) (lf 105014166282395) (lf 105014166282395)) (node (lf 869299194036617376) (lf 9445624755439914237964) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 8121032807) (lf 8781695135152958406748) (lf 8121032807) (lf 8121032807)) (lf 3440943)) (node (node (lf 810742502202319010) (lf 8412616112101741101100) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 7315497029) (lf 8781713106670514438158) (lf 7315497029) (lf 7315497029)) (lf 1144045712696983758) (lf 3482023))) (node (node (node (lf 11678236815) (lf 1026927928967725100) (lf 11678236815) (lf 11678236815)) (node (lf 8781505959783715618958) (lf 12013928496) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14967087323) (lf 1044923081460154400) (lf 14967087323) (lf 14967087323)) (lf 1153058410315284712)) (node (node (lf 32437673631771) (lf 1135030264486920288) (lf 32437673631771) (lf 32437673631771)) (node (lf 12953526453) (lf 8559982881516640485388) (lf 12953526453) (lf 12953526453)) (node (lf 140752589668572) (lf 15570108496) (lf 140752589668572) (lf 140752589668572)) (lf 8658034753)) (node (node (lf 8191210140627843104910) (lf 9150539909450900865052) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1630279) (lf 8781695091172493295628) (lf 1630279) (lf 1630279)) (lf 136904835915977) (lf 3350935)) (node (node (lf 57727649128485) (lf 8265042170506912530496) (lf 57727649128485) (lf 57727649128485)) (node (lf 5302181903) (lf 120956211920916) (lf 5302181903) (lf 5302181903)) (lf 8657936489) (lf 3539325))) (node (node (node (lf 1543675923) (lf 878304193998700596) (lf 1543675923) (lf 1543675923)) (node (lf 106114751766697) (lf 17181335680) (lf 106114751766697) (lf 106114751766697)) (node (lf 105181121531399715726917660) (lf 129753378816036) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (lf 9372081034554964132026)) (node (node (lf 18143888236557) (lf 9150539907251877609496) (lf 18143888236557) (lf 18143888236557)) (node (lf 1564735) (lf 8560027917512914272268) (lf 1564735) (lf 1564735)) (node (lf 57731139018789) (lf 108857020432452) (lf 57731139018789) (lf 57731139018789)) (lf 1157564758855778496)) (node (node (lf 123708011454623) (lf 9372080982320913285148) (lf 123708011454623) (lf 123708011454623)) (node (lf 5436416071) (lf 8560009904213916385294) (lf 5436416071) (lf 5436416071)) (lf 16040960235) (lf 3195211)) (node (node (lf 12416589993) (lf 9298276029010826690656) (lf 12416589993) (lf 12416589993)) (node (lf 14698602707) (lf 6051252716781923729434) (lf 14698602707) (lf 14698602707)) (lf 2056437) (lf 1135014318682636312)))) (node (node (node (node (lf 4630618117) (lf 878300893987373086) (lf 4630618117) (lf 4630618117)) (node (lf 11879686285) (lf 1153057303689166860) (lf 11879686285) (lf 11879686285)) (node (lf 1108003719927611542) (lf 6493992592248802672672) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 8389566517)) (node (node (lf 99516339626131) (lf 963877535526600768) (lf 99516339626131) (lf 99516339626131)) (node (lf 1098979476296319140) (lf 1112518865231642718) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 140202833862815) (lf 130853695766576) (lf 140202833862815) (lf 140202833862815)) (lf 1153060609204256988)) (node (node (lf 990879889489084564) (lf 6862963500321660567580) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 70922862469153) (lf 140746884644876) (lf 70922862469153) (lf 70922862469153)) (node (lf 131407277777095) (lf 8707908146763358076998) (lf 131407277777095) (lf 131407277777095)) (lf 3195163)) (node (node (lf 55528894308389) (lf 8265105207707556298792) (lf 55528894308389) (lf 55528894308389)) (node (lf 1794255) (lf 129751902421006) (lf 1794255) (lf 1794255)) (lf 1135037413930598572) (lf 3391845))) (node (node (node (lf 81000834017453136196747268) (lf 954870334661230632) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 12819243183) (lf 806241101060374560) (lf 12819243183) (lf 12819243183)) (node (lf 8120967241) (lf 127554087092256) (lf 8120967241) (lf 8120967241)) (lf 1040503)) (node (node (lf 963857191877664914) (lf 1035944475614822484) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 1368215) (lf 6493920523659648335884) (lf 1368215) (lf 1368215)) (node (lf 6510338081) (lf 655428) (lf 6510338081) (lf 6510338081)) (lf 70927023841377)) (node (node (lf 105014166282383) (lf 8412553052910864777244) (lf 105014166282383) (lf 105014166282383)) (node (lf 9445602264933327044768) (lf 1062926485121794060) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 66527500754985) (lf 8781713150650979549278) (lf 66527500754985) (lf 66527500754985)) (lf 3391797)) (node (node (lf 1026919682631073957) (lf 8265096202707324796972) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 7315496973) (lf 720657308803399700) (lf 7315496973) (lf 7315496973)) (lf 1144045712428351662) (lf 3375481))) (node (node (node (lf 113261375897743) (lf 1144021519279570988) (lf 113261375897743) (lf 113261375897743)) (node (lf 3288719401) (lf 1112516663121346608) (lf 3288719401) (lf 3288719401)) (node (lf 14967070875) (lf 8560289137286418513952) (lf 14967070875) (lf 14967070875)) (lf 1153058410315186360)) (node (node (lf 85232590957988797898440714) (lf 1135032463510175844) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12953526441) (lf 6493974566855176880140) (lf 12953526441) (lf 12953526441)) (node (lf 6913040483) (lf 122060555403356) (lf 6913040483) (lf 6913040483)) (lf 141304359002337)) (node (node (lf 4362346527) (lf 9371909845535072895004) (lf 4362346527) (lf 4362346527)) (node (lf 98531217785703672605851654) (lf 9445804899425009385484) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 136904835899561) (lf 3522881)) (node (node (lf 10920940896786848227366) (lf 9150611991234194735176) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 14966972615) (lf 140747421515796) (lf 14966972615) (lf 14966972615)) (lf 8657936433) (lf 3473791))) (node (node (node (lf 10134659219) (lf 963877534721294388) (lf 10134659219) (lf 10134659219)) (node (lf 105564995961000) (lf 16576544836) (lf 105564995961000) (lf 105564995961000)) (node (lf 123709890928797) (lf 1062939679261229092) (lf 123709890928797) (lf 123709890928797)) (lf 14020102025499227619436)) (node (node (lf 51129237069837) (lf 6420178592157042720796) (lf 51129237069837) (lf 51129237069837)) (node (lf 8523358271) (lf 96766418878476) (lf 8523358271) (lf 8523358271)) (node (lf 130307766132963) (lf 127550328799300) (lf 130307766132963) (lf 130307766132963)) (lf 3547567)) (node (node (lf 123708011454617) (lf 8486403080700132130846) (lf 123708011454617) (lf 123708011454617)) (node (lf 57729796874309) (lf 90169483231246) (lf 57729796874309) (lf 57729796874309)) (lf 16846282987) (lf 3162451)) (node (node (lf 8560118009301034123428) (lf 9298276031209849946212) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 6241820741) (lf 8781370839695903424538) (lf 6241820741) (lf 6241820741)) (lf 2023651) (lf 878296495806578716))))) (node (node (node (node (node (lf 155655) (lf 954870333855924252) (lf 155655) (lf 155655)) (node (lf 102266259734690) (lf 1112477078286237708) (lf 102266259734690) (lf 102266259734690)) (node (lf 120960574963860) (lf 10335420442) (lf 120960574963860) (lf 120960574963860)) (lf 1859795)) (node (node (lf 29138736029715) (lf 1135014320561684532) (lf 29138736029715) (lf 29138736029715)) (node (lf 1532083) (lf 135805524607044) (lf 1532083) (lf 1532083)) (node (lf 9298167940976811344028) (lf 999889283538616356) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 141304224768221)) (node (node (lf 88521223397525) (lf 8412426952121298173980) (lf 88521223397525) (lf 88521223397525)) (node (lf 8523341855) (lf 8560081960708442816524) (lf 8523341855) (lf 8523341855)) (node (lf 134706081079461) (lf 1062977062656868420) (lf 134706081079461) (lf 134706081079461)) (lf 3293453)) (node (node (lf 1008911880453062808) (lf 8412499016312405999656) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 647245) (lf 792711605111881742) (lf 647245) (lf 647245)) (lf 7315742821) (lf 3178845))) (node (node (node (lf 13490266265) (lf 1008913529518686238) (lf 13490266265) (lf 13490266265)) (node (lf 97318390243469) (lf 16577052686) (lf 97318390243469) (lf 97318390243469)) (node (lf 8120885333) (lf 8781388857392947822624) (lf 8120885333) (lf 8120885333)) (lf 16712114405)) (node (node (lf 954848893111279762) (lf 1135014321366990912) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 93696104730989123072213014) (lf 5903597691702104670220) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 9371954918371161194654) (lf 1071953475719954480) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 141304358985967)) (node (node (lf 18144022454287) (lf 7379481341585722294300) (lf 18144022454287) (lf 18144022454287)) (node (lf 106115691323553) (lf 1071933684510654476) (lf 106115691323553) (lf 106115691323553)) (node (lf 9076843046387410583718) (lf 1071978764487606352) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3375401)) (node (node (lf 99517145063587) (lf 9150611973642008690728) (lf 99517145063587) (lf 99517145063587)) (node (lf 1053962173398220994) (lf 1152999578522910734) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 1957999) (lf 3424615))) (node (node (node (lf 112161730035853) (lf 1116999921246863400) (lf 112161730035853) (lf 112161730035853)) (node (lf 105015240155279) (lf 98417028759584) (lf 105015240155279) (lf 105015240155279)) (node (lf 12691900407449651839000) (lf 87966299488288) (lf 12691900407449651839000) (lf 12691900407449651839000)) (lf 2023655)) (node (node (lf 10268893333) (lf 1026938375871692886) (lf 10268893333) (lf 10268893333)) (node (lf 3825639465) (lf 8559955859918876213260) (lf 3825639465) (lf 3825639465)) (node (lf 53332555735073) (lf 15972810820) (lf 53332555735073) (lf 53332555735073)) (lf 8658083905)) (node (node (lf 105014032031887) (lf 8412616103305648078876) (lf 105014032031887) (lf 105014032031887)) (node (lf 1728707) (lf 8781641047976964751372) (lf 1728707) (lf 1728707)) (lf 66527500738601) (lf 3359031)) (node (node (lf 11745435815) (lf 9150620983040286703660) (lf 11745435815) (lf 11745435815)) (node (lf 1695823) (lf 738671707312914452) (lf 1695823) (lf 1695823)) (lf 7449976881) (lf 3539321))) (node (node (node (lf 5436088335) (lf 963877534318641198) (lf 5436088335) (lf 5436088335)) (node (lf 401453) (lf 1466448) (lf 401453) (lf 401453)) (node (lf 68725718605909) (lf 8117360116132747804708) (lf 68725718605909) (lf 68725718605909)) (lf 17114833147)) (node (node (lf 837756402579759250) (lf 1135043458626453624) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 16711622809) (lf 8707583855704349605900) (lf 16711622809) (lf 16711622809)) (node (lf 15504007331) (lf 129757271130206) (lf 15504007331) (lf 15504007331)) (lf 141304224751841)) (node (node (lf 4362346521) (lf 8486529180390187106332) (lf 4362346521) (lf 4362346521)) (node (lf 963883583378350274) (lf 8117234003248553295886) (lf 963883583378350274) (lf 963883583378350274)) (lf 1049465172316979368) (lf 3260741)) (node (node (lf 128104984289447) (lf 8412724220483030745172) (lf 128104984289447) (lf 128104984289447)) (node (lf 16040714383) (lf 1071938082557165588) (lf 16040714383) (lf 16040714383)) (lf 8657707057) (lf 878300893584719896)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035935127148740636) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128655344124066) (lf 16577036300) (lf 128655344124066) (lf 128655344124066)) (node (lf 1761367) (lf 129752707727386) (lf 1761367) (lf 1761367)) (lf 2007157)) (node (node (lf 46732801187861) (lf 1008913531397734458) (lf 46732801187861) (lf 46732801187861)) (node (lf 64324987297813) (lf 135805256138832) (lf 64324987297813) (lf 64324987297813)) (node (lf 1826911) (lf 11811717168) (lf 1826911) (lf 1826911)) (lf 141304224653533)) (node (node (lf 121506572230805) (lf 7822176177757792567324) (lf 121506572230805) (lf 121506572230805)) (node (lf 17114341567) (lf 108861046964236) (lf 17114341567) (lf 17114341567)) (node (lf 1099008066820260004) (lf 1153052355081388100) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3244303)) (node (node (lf 15235063971) (lf 9150422822457658785832) (lf 15235063971) (lf 15235063971)) (node (lf 876635) (lf 8781442890692871716878) (lf 876635) (lf 876635)) (lf 68726792478765) (lf 3162463))) (node (node (node (lf 13423149208) (lf 1135014319085289502) (lf 13423149208) (lf 13423149208)) (node (lf 1062946280693858444) (lf 1071955127135223822) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6510272537) (lf 8560081971703559094304) (lf 6510272537) (lf 6510272537)) (lf 16980549845)) (node (node (lf 5838675991) (lf 1035937878545055816) (lf 5838675991) (lf 5838675991)) (node (lf 1515671) (lf 7305550241306580729868) (lf 1515671) (lf 1515671)) (node (lf 1843297) (lf 1044931877553176624) (lf 1843297) (lf 1843297)) (lf 9445881521099734106302)) (node (node (lf 52228882915343) (lf 8412499009715336232988) (lf 52228882915343) (lf 52228882915343)) (node (lf 141300197695665) (lf 8560181039900245147660) (lf 141300197695665) (lf 141300197695665)) (node (lf 7047274597) (lf 1153049056546455632) (lf 7047274597) (lf 7047274597)) (lf 3522857)) (node (node (lf 125905692598437) (lf 9298194933431208296488) (lf 125905692598437) (lf 125905692598437)) (node (lf 7315529805) (lf 1062927584633421838) (lf 7315529805) (lf 7315529805)) (lf 69826438324327) (lf 3375473))) (node (node (node (lf 3154370575) (lf 878307491996762156) (lf 3154370575) (lf 3154370575)) (node (lf 12819226767) (lf 1112518861070893088) (lf 12819226767) (lf 12819226767)) (node (lf 8255152219) (lf 1071944679626932256) (lf 8255152219) (lf 8255152219)) (lf 113643749955258445950943288)) (node (node (lf 12416393365) (lf 1026943873429831776) (lf 12416393365) (lf 12416393365)) (node (lf 4362543129) (lf 84671790792716) (lf 4362543129) (lf 4362543129)) (node (lf 123710025212065) (lf 140750776959046) (lf 123710025212065) (lf 123710025212065)) (lf 8658067553)) (node (node (lf 7010483411371519295630) (lf 9371846795140289593372) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 97926090784102505085681668) (lf 8781650055176219508748) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 136904835916005) (lf 3391803)) (node (node (lf 15503581351) (lf 8265096210403906191418) (lf 15503581351) (lf 15503581351)) (node (lf 5436465167) (lf 8117360107336654782484) (lf 5436465167) (lf 5436465167)) (lf 8657952849) (lf 3391869))) (node (node (node (lf 5436219405) (lf 1116999921649516590) (lf 5436219405) (lf 5436219405)) (node (lf 97318524526761) (lf 15839158380) (lf 97318524526761) (lf 97318524526761)) (node (lf 68725718556701) (lf 120957285662756) (lf 68725718556701) (lf 68725718556701)) (lf 17114816731)) (node (node (lf 981886983952621714) (lf 7822131139562495524888) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12819325083) (lf 738667309266403340) (lf 12819325083) (lf 12819325083)) (node (lf 64328745951333) (lf 130857722298476) (lf 64328745951333) (lf 64328745951333)) (lf 1157564759124410592)) (node (node (lf 106113677910173) (lf 9150620974244193681436) (lf 106113677910173) (lf 106113677910173)) (node (lf 44535120453701) (lf 720654010268516366) (lf 44535120453701) (lf 44535120453701)) (lf 7449976939) (lf 3227975)) (node (node (lf 128104984289445) (lf 9298167937122211463254) (lf 128104984289445) (lf 128104984289445)) (node (lf 794705) (lf 9445732846229017837588) (lf 794705) (lf 794705)) (lf 1007733) (lf 1008913529116033048)))) (node (node (node (node (lf 13020446866) (lf 878294296917508126) (lf 13020446866) (lf 13020446866)) (node (lf 59926672416781) (lf 1112516660705427468) (lf 59926672416781) (lf 59926672416781)) (node (lf 122609976533143) (lf 1071941381092048922) (lf 122609976533143) (lf 122609976533143)) (lf 8121131061)) (node (node (lf 83418980840616371656237060) (lf 1144021520219095098) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 101716973625493) (lf 135805658841168) (lf 101716973625493) (lf 101716973625493)) (node (lf 69825364418591) (lf 122057602613296) (lf 69825364418591) (lf 69825364418591)) (lf 1153060609606975708)) (node (node (lf 121506840682637) (lf 9150341751067296202780) (lf 121506840682637) (lf 121506840682637)) (node (lf 12819226783) (lf 127552744914956) (lf 12819226783) (lf 12819226783)) (node (lf 61029808365639) (lf 1071965570347958342) (lf 61029808365639) (lf 61029808365639)) (lf 3326229)) (node (node (lf 29140078338083) (lf 8265096200508301541416) (lf 29140078338083) (lf 29140078338083)) (node (lf 1794253) (lf 120955809267726) (lf 1794253) (lf 1794253)) (lf 110016824868412175078228012) (lf 3318163))) (node (node (node (lf 221195) (lf 878300894658461736) (lf 221195) (lf 221195)) (node (lf 11142328850567662002190) (lf 135800021352474) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 8120868937) (lf 10738073632) (lf 8120868937) (lf 8120868937)) (lf 16443416757)) (node (node (lf 10671546515) (lf 963886881576763476) (lf 10671546515) (lf 10671546515)) (node (lf 1564839) (lf 8707502790911056789516) (lf 1564839) (lf 1564839)) (node (lf 53332690051105) (lf 8781695110963702595632) (lf 53332690051105) (lf 53332690051105)) (lf 2105473)) (node (node (lf 122606352326811) (lf 9371729701549977747484) (lf 122606352326811) (lf 122606352326811)) (node (lf 1153027620231119024) (lf 990868890010124300) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7047274569) (lf 9445777921807710224476) (lf 7047274569) (lf 7047274569)) (lf 3457327)) (node (node (lf 1026915284316102818) (lf 8486403088396713525292) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 5167947789) (lf 84672327663636) (lf 5167947789) (lf 5167947789)) (lf 1144045712696983726) (lf 3391859))) (node (node (node (lf 13825720463) (lf 1035935128222482476) (lf 13825720463) (lf 13825720463)) (node (lf 1450033) (lf 16577331248) (lf 1450033) (lf 1450033)) (node (lf 14832853203) (lf 1062937480238071840) (lf 14832853203) (lf 14832853203)) (lf 9445854497302812360888)) (node (node (lf 85231410240267290920763402) (lf 1144037463741677664) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12416622761) (lf 8707556834106585333772) (lf 12416622761) (lf 12416622761)) (node (lf 123709958095008) (lf 15838576720) (lf 123709958095008) (lf 123709958095008)) (lf 70926620958785)) (node (node (lf 8191210140627843072142) (lf 9298113862040845713436) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 56630687899719) (lf 9445777877827245113356) (lf 56630687899719) (lf 56630687899719)) (lf 136904835915945) (lf 3375425)) (node (node (lf 89464347826477860678582308) (lf 9150539933640156676168) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 7449862223) (lf 122055723565076) (lf 7449862223) (lf 7449862223)) (lf 7315726417) (lf 3359103))) (node (node (node (lf 1812111379) (lf 878307492533633076) (lf 1812111379) (lf 1812111379)) (node (lf 864788446912544936) (lf 17181892736) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 105181121517887267174711324) (lf 140748495257636) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (lf 2072701)) (node (node (lf 51129505521691) (lf 8265105198911463276568) (lf 51129505521691) (lf 51129505521691)) (node (lf 4362592315) (lf 8707601870102859120652) (lf 4362592315) (lf 4362592315)) (node (lf 59930162274341) (lf 1062958370958917700) (lf 59930162274341) (lf 59930162274341)) (lf 1157563659344150720)) (node (node (lf 106113677893785) (lf 7822176178857304195102) (lf 106113677893785) (lf 106113677893785)) (node (lf 57729796874311) (lf 8781370833098833657870) (lf 57729796874311) (lf 57729796874311)) (lf 15906726115) (lf 3244363)) (node (node (lf 128105521225897) (lf 9150621013826612281444) (lf 128105521225897) (lf 128105521225897)) (node (lf 14430134419) (lf 87971265249306) (lf 14430134419) (lf 14430134419)) (lf 2007267) (lf 1144021517937393688)))) (node (node (node (node (lf 2483200005) (lf 878307491057238046) (lf 2483200005) (lf 2483200005)) (node (lf 15906250925) (lf 806232303759261710) (lf 15906250925) (lf 15906250925)) (node (lf 1108007568553853078) (lf 90170691190816) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 7852564565)) (node (node (lf 99516339658901) (lf 1008913531800387648) (lf 99516339658901) (lf 99516339658901)) (node (lf 1098979476296319124) (lf 1112519965414375528) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 140202699612375) (lf 140749300564016) (lf 140202699612375) (lf 140202699612375)) (lf 2089087)) (node (node (lf 990879889489084556) (lf 8412490002516081475612) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 11806492703664705568816) (lf 891789696731480076) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 131407277777063) (lf 999920069864292432) (lf 131407277777063) (lf 131407277777063)) (lf 3244315)) (node (node (lf 55528894341157) (lf 9150548923247225389096) (lf 55528894341157) (lf 55528894341157)) (node (lf 1925327) (lf 130851414065166) (lf 1925327) (lf 1925327)) (lf 1067481769849749676) (lf 3457381))) (node (node (node (lf 112711552966797) (lf 963877533915988008) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879702671) (lf 1112485875721568288) (lf 11879702671) (lf 11879702671)) (node (lf 6510157849) (lf 129753110380576) (lf 6510157849) (lf 6510157849)) (lf 974951)) (node (node (lf 1253401) (lf 1117009268907638868) (lf 1253401) (lf 1253401)) (node (lf 2023591) (lf 81373255860236) (lf 2023591) (lf 2023591)) (node (lf 53332689952801) (lf 14764703812) (lf 53332689952801) (lf 53332689952801)) (lf 8658083961)) (node (node (lf 122606352326799) (lf 9150422815860589019164) (lf 122606352326799) (lf 122606352326799)) (node (lf 1153027619828400288) (lf 1071933684510752780) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 8121032805) (lf 9445804944504986124382) (lf 8121032805) (lf 8121032805)) (lf 3424565)) (node (node (lf 1368103) (lf 9298113870836938735660) (lf 1368103) (lf 1368103)) (node (lf 15906611405) (lf 8560009907512451268628) (lf 15906611405) (lf 15906611405)) (lf 9372022478413690945710) (lf 3408249))) (node (node (node (lf 2214715405) (lf 878300895061114926) (lf 2214715405) (lf 2214715405)) (node (lf 4362477615) (lf 1112519961656279088) (lf 4362477615) (lf 4362477615)) (node (lf 14698569883) (lf 8707908125872637149216) (lf 14698569883) (lf 14698569883)) (lf 2056315)) (node (node (lf 85232590957989897410068490) (lf 1144039662764933220) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953526425) (lf 87970325725196) (lf 12953526425) (lf 12953526425)) (node (lf 106993846205060452603936802) (lf 127558113624156) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 141304359002305)) (node (node (lf 6509830175) (lf 8412724189696705167388) (lf 6509830175) (lf 6509830175)) (node (lf 118211393167559) (lf 5903624714399380570126) (lf 118211393167559) (lf 118211393167559)) (lf 128108474212521) (lf 3547567)) (node (node (lf 10920940896786848227364) (lf 9298185943824139583560) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 16040714439) (lf 81369229721620) (lf 16040714439) (lf 16040714439)) (lf 7315529777) (lf 3539327))) (node (node (node (lf 10403094675) (lf 1008913530995081268) (lf 10403094675) (lf 10403094675)) (node (lf 105564995944616) (lf 135804584968260) (lf 105564995944616) (lf 105564995944616)) (node (lf 139103322218653) (lf 1071946878650187812) (lf 139103322218653) (lf 139103322218653)) (lf 14020102025499227619420)) (node (node (lf 18143888187405) (lf 7379409283991684235292) (lf 18143888187405) (lf 18143888187405)) (node (lf 4228341807) (lf 792710504794947596) (lf 4228341807) (lf 4228341807)) (node (lf 128108474425509) (lf 129749620490308) (lf 128108474425509) (lf 128108474425509)) (lf 3383707)) (node (node (lf 864779649745649816) (lf 8265096195010743402526) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 7047028805) (lf 738668409583337486) (lf 7047028805) (lf 7047028805)) (lf 1958123) (lf 3408215)) (node (node (lf 11745468579) (lf 9372063007504822370404) (lf 11745468579) (lf 11745468579)) (node (lf 6241820693) (lf 90170288537626) (lf 6241820693) (lf 6241820693)) (lf 2023603) (lf 878297595318222876))))) (node (node (node (node (node (lf 286727) (lf 963877533110681628) (lf 286727) (lf 286727)) (node (lf 128654538801314) (lf 806241099718197260) (lf 128654538801314) (lf 128654538801314)) (node (lf 134154714497172) (lf 120956614574106) (lf 134154714497172) (lf 134154714497172)) (lf 1859763)) (node (node (lf 29139004497941) (lf 1144021519816441908) (lf 29139004497941) (lf 29139004497941)) (node (lf 1466531) (lf 130853897093188) (lf 1466531) (lf 1466531)) (node (lf 9298167940976811278492) (lf 1044925280483409956) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 139105067180253)) (node (node (lf 88521223397517) (lf 9150296715071022415900) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953575611) (lf 8707655913298387664908) (lf 12953575611) (lf 12953575611)) (node (lf 1099008067021611234) (lf 1071984262045827140) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3326221)) (node (node (lf 1335331) (lf 7822257249148155150376) (lf 1335331) (lf 1335331)) (node (lf 745549) (lf 8117360104038119899150) (lf 745549) (lf 745549)) (lf 8389501035) (lf 3195229))) (node (node (node (lf 1376408) (lf 1026927928028200990) (lf 1376408) (lf 1376408)) (node (lf 130304007577765) (lf 98415820800014) (lf 130304007577765) (lf 130304007577765)) (node (lf 5839167513) (lf 96767761055776) (lf 5839167513) (lf 5839167513)) (lf 16712114389)) (node (node (lf 954862087250813074) (lf 1144021520621748288) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1515699) (lf 6493893502061884063756) (lf 1515699) (lf 1515699)) (node (lf 9371954918371161129118) (lf 891809488611885104) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 141304358985951)) (node (node (lf 52229017165851) (lf 7822203199355556839452) (lf 52229017165851) (lf 52229017165851)) (node (lf 141300197744817) (lf 1152998479011282956) (lf 141300197744817) (lf 141300197744817)) (node (lf 9076870068535266164902) (lf 1153043558988234832) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3408169)) (node (node (lf 99517413499043) (lf 9298185926231953539112) (lf 99517413499043) (lf 99517413499043)) (node (lf 1679437) (lf 891790796914212878) (lf 1679437) (lf 1679437)) (lf 8523735143) (lf 3539303))) (node (node (node (lf 112161730035853) (lf 1135014319756378152) (lf 112161730035853) (lf 112161730035853)) (node (lf 131404458762415) (lf 135800424103968) (lf 131404458762415) (lf 131404458762415)) (node (lf 1794139) (lf 999887084515262496) (lf 1794139) (lf 1794139)) (lf 2023639)) (node (node (lf 10805780631) (lf 1117010368419266646) (lf 10805780631) (lf 10805780631)) (node (lf 3825639449) (lf 8707529812508821061644) (lf 3825639449) (lf 3825639449)) (node (lf 8657838161) (lf 17180917828) (lf 8657838161) (lf 8657838161)) (lf 70927023611969)) (node (node (lf 122606218076303) (lf 8486403079600620503068) (lf 122606218076303) (lf 122606218076303)) (node (lf 1859779) (lf 9445723834631716569100) (lf 1859779) (lf 1859779)) (lf 8121032777) (lf 3424567)) (node (node (lf 15503532199) (lf 8486457132691753697326) (lf 15503532199) (lf 15503532199)) (node (lf 5436465223) (lf 738671708118220820) (lf 5436465223) (lf 5436465223)) (lf 8657952873) (lf 3187075))) (node (node (node (lf 5436219407) (lf 1008913530592428078) (lf 5436219407) (lf 5436219407)) (node (lf 4362477609) (lf 974928) (lf 4362477609) (lf 4362477609)) (node (lf 68725987057749) (lf 8781442902787499622436) (lf 68725987057749) (lf 68725987057749)) (lf 16980599019)) (node (node (lf 981871590655615122) (lf 1144050657881211000) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1531963) (lf 8781370831999322030092) (lf 1531963) (lf 1531963)) (node (lf 8634112179769926238370) (lf 130856782774366) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 141304224751809)) (node (node (lf 6509830169) (lf 9150611967044938924060) (lf 6509830169) (lf 6509830169)) (node (lf 1035941177416278210) (lf 84671925010446) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 1117020816129196200) (lf 3293509)) (node (node (lf 15637749927) (lf 9150593983432754987092) (lf 15637749927) (lf 15637749927)) (node (lf 1071978770998018190) (lf 1044916484390387732) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 13577380159482921549872) (lf 878307490654584856)))) (node (node (node (node (lf 1335443) (lf 1116999920441557020) (lf 1335443) (lf 1335443)) (node (lf 1417261) (lf 135799081828364) (lf 1417261) (lf 1417261)) (node (lf 6376054855) (lf 130852219371546) (lf 6376054855) (lf 6376054855)) (lf 8389599349)) (node (node (lf 83418980732527781374738436) (lf 1026927929907249210) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11363716797751741530148) (lf 129754385449040) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 69825498701911) (lf 108863462883376) (lf 69825498701911) (lf 69825498701911)) (lf 139104664527069)) (node (node (lf 121506572230797) (lf 8264898035527627112476) (lf 121506572230797) (lf 121506572230797)) (node (lf 12819325103) (lf 9395896332) (lf 12819325103) (lf 12819325103)) (node (lf 1099008067021611172) (lf 999907975236288582) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3178773)) (node (node (lf 1368227) (lf 8412616109902717845544) (lf 1368227) (lf 1368227)) (node (lf 99740291233317385855844362) (lf 9530015758) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (lf 8389501029) (lf 3211615))) (node (node (node (lf 13423149208) (lf 1144021518340046878) (lf 13423149208) (lf 13423149208)) (node (lf 1433647) (lf 135799618699284) (lf 1433647) (lf 1433647)) (node (lf 8120885273) (lf 8781442900588476366880) (lf 8120885273) (lf 8120885273)) (lf 16980549813)) (node (node (lf 5838725143) (lf 1117002671837872200) (lf 5838725143) (lf 5838725143)) (node (lf 2023609) (lf 639588118269378572) (lf 2023609) (lf 2023609)) (node (lf 6510338141) (lf 1062946276331094064) (lf 6510338141) (lf 6510338141)) (lf 9445881521099733975230)) (node (node (lf 88521357615255) (lf 8486285986010308657180) (lf 88521357615255) (lf 88521357615255)) (node (lf 141300197695649) (lf 8707754992490189996044) (lf 141300197695649) (lf 141300197695649)) (node (lf 66527500755045) (lf 1071986461069115472) (lf 66527500755045) (lf 66527500755045)) (lf 3359023)) (node (node (lf 125906229469349) (lf 9371981909726180720680) (lf 125906229469349) (lf 125906229469349)) (node (lf 5436448781) (lf 1152999578523009038) (lf 5436448781) (lf 5436448781)) (lf 69826438291503) (lf 3441009))) (node (node (node (lf 81605370723245044522893318) (lf 900827139401121836) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 16040452239) (lf 135800692441124) (lf 16040452239) (lf 16040452239)) (node (lf 6241869851) (lf 8781541979780278698016) (lf 6241869851) (lf 6241869851)) (lf 141303956283625)) (node (node (lf 12416458905) (lf 1035951072684589152) (lf 12416458905) (lf 12416458905)) (node (lf 8120705081) (lf 693631312992616460) (lf 8120705081) (lf 8120705081)) (node (lf 141302345490593) (lf 14764703824) (lf 141302345490593) (lf 141302345490593)) (lf 8658067521)) (node (node (lf 8191075032088930599054) (lf 8265096193911231774748) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 97926681079912863791333380) (lf 9445732841830971326476) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 128108608659657) (lf 3440955)) (node (node (lf 1035923583082487970) (lf 9150539925943575281722) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 6375989319) (lf 9932668948) (lf 6375989319) (lf 6375989319)) (lf 8657952817) (lf 3416479))) (node (node (node (lf 5436219425) (lf 1135014320159031342) (lf 5436219425) (lf 5436219425)) (node (lf 106114751783085) (lf 15973376110) (lf 106114751783085) (lf 106114751783085)) (node (lf 105181121531399715726983244) (lf 122056797306916) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (lf 17114816699)) (node (node (lf 1286173) (lf 7896161310237346398232) (lf 1286173) (lf 1286173)) (node (lf 16845856923) (lf 738667310071709708) (lf 16845856923) (lf 16845856923)) (node (lf 59930430971973) (lf 140753327095916) (lf 59930430971973) (lf 59930430971973)) (lf 1157564759124410560)) (node (node (lf 106113677910169) (lf 9298275991627431346204) (lf 106113677910169) (lf 106113677910169)) (node (lf 4899528773) (lf 720654011073822734) (lf 4899528773) (lf 4899528773)) (lf 7315742819) (lf 3260743)) (node (node (lf 12416524453) (lf 9298185957018279116896) (lf 12416524453) (lf 12416524453)) (node (lf 102157552558725185994768402) (lf 8781713109969049321492) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 111830139851395718072385586) (lf 1035935126880305176)))) (node (node (node (node (lf 1409392645) (lf 878296495940796446) (lf 1409392645) (lf 1409392645)) (node (lf 59926403915789) (lf 1071955127001006092) (lf 59926403915789) (lf 59926403915789)) (node (lf 1108007568553951430) (lf 1044919782925271066) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 8389566565)) (node (node (lf 86321931657363) (lf 900827140743299136) (lf 86321931657363) (lf 86321931657363)) (node (lf 134702322458773) (lf 140754065293392) (lf 134702322458773) (lf 134702322458773)) (node (lf 105784551419033653416149022) (lf 127555160834096) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 1153060609606910172)) (node (node (lf 121506572181645) (lf 9297915703657241051164) (lf 121506572181645) (lf 121506572181645)) (node (lf 17114325167) (lf 129751768203276) (lf 17114325167) (lf 17114325167)) (node (lf 108203214782563847118798886) (lf 8781641079862801956934) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3490073)) (node (node (lf 29140078370853) (lf 9150539916047970631720) (lf 29140078370853) (lf 29140078370853)) (node (lf 1925325) (lf 122055320911886) (lf 1925325) (lf 1925325)) (lf 139104127590573) (lf 3342687))) (node (node (node (lf 1155085) (lf 878304193193394216) (lf 1155085) (lf 1155085)) (node (lf 91277957943850287122137102) (lf 1112518860668239898) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5704851481) (lf 120957017227296) (lf 5704851481) (lf 5704851481)) (lf 9298276040562678857908)) (node (node (lf 14429642899) (lf 1008922877850550356) (lf 14429642899) (lf 14429642899)) (node (lf 1564823) (lf 8781289767206029213708) (lf 1564823) (lf 1564823)) (node (lf 6510338129) (lf 8781713125362212110384) (lf 6510338129) (lf 6510338129)) (lf 70927023841401)) (node (node (lf 88521357582479) (lf 7822257242551085383708) (lf 88521357582479) (lf 88521357582479)) (node (lf 1153027620231119008) (lf 999876089399083020) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7047274537) (lf 8781713149551467921500) (lf 7047274537) (lf 7047274537)) (lf 3522863)) (node (node (lf 1026919682362613922) (lf 9150485875051465343020) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 7315628109) (lf 693635711039127572) (lf 7315628109) (lf 7315628109)) (lf 1076488969238724782) (lf 3424627))) (node (node (node (lf 13825851535) (lf 1116999921515298860) (lf 13825851535) (lf 13825851535)) (node (lf 3288719405) (lf 98418102501424) (lf 3288719405) (lf 3288719405)) (node (lf 16846135515) (lf 1071944679627030560) (lf 16846135515) (lf 16846135515)) (lf 1153058410315284664)) (node (node (lf 85232590831888008332066826) (lf 1035953271707844708) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12416622745) (lf 8781343810401557757964) (lf 12416622745) (lf 12416622745)) (node (lf 140752589668512) (lf 15972810832) (lf 140752589668512) (lf 140752589668512)) (lf 8657838145)) (node (node (lf 1318945) (lf 9371900838335818137628) (lf 1318945) (lf 1318945)) (node (lf 98531217821735768226848834) (lf 8781713105571002810380) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 128108608430249) (lf 3408193)) (node (node (lf 10920940892388331929636) (lf 9298167929425630068808) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 6375989263) (lf 127553281785876) (lf 6375989263) (lf 6375989263)) (lf 7315726385) (lf 3383707))) (node (node (node (lf 5570207763) (lf 900827139937992756) (lf 5570207763) (lf 5570207763)) (node (lf 97318457409704) (lf 135802974158916) (lf 97318457409704) (lf 97318457409704)) (node (lf 105181121531399715324264476) (lf 90165322743844) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (lf 70926889492573)) (node (node (lf 15944730714125) (lf 9150548914451132366872) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362592303) (lf 8781388846397831544844) (lf 4362592303) (lf 4362592303)) (node (lf 107598678076773038304280644) (lf 1071965570347876420) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3162371)) (node (node (lf 123705863938201) (lf 8264898036627138740254) (lf 123705863938201) (lf 123705863938201)) (node (lf 7047028807) (lf 9445453619753585475598) (lf 7047028807) (lf 7047028807)) (lf 1941739) (lf 3260747)) (node (node (lf 15637815465) (lf 9298194966416557129828) (lf 15637815465) (lf 15637815465)) (node (lf 8043744303020015894674) (lf 720660607338283034) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2007251) (lf 878288799225069596)))) (node (node (node (node (lf 4630683653) (lf 900827138461597726) (lf 4630683653) (lf 4630683653)) (node (lf 11611185293) (lf 806241099852414990) (lf 11611185293) (lf 11611185293)) (node (lf 9076798001593970114710) (lf 738678304382681120) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 7852564533)) (node (node (lf 117108525703317) (lf 1026927930309902400) (lf 117108525703317) (lf 117108525703317)) (node (lf 516153) (lf 1112519965682810988) (lf 516153) (lf 516153)) (node (lf 140202699612319) (lf 891809487940780080) (lf 140202699612319) (lf 140202699612319)) (lf 115457138711704186634747966)) (node (node (lf 990878240020267148) (lf 9150359765465805717532) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11806492703664705503264) (lf 76971183210508) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 131407143297191) (lf 1153042459476590672) (lf 131407143297191) (lf 131407143297191)) (lf 3277083)) (node (node (lf 88255274378863047984037892) (lf 9150593959243499175976) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1794243) (lf 140747018862606) (lf 1794243) (lf 1794243)) (lf 1135037413930401964) (lf 3539301))) (node (node (node (lf 11544002701) (lf 1008913530189774888) (lf 11544002701) (lf 11544002701)) (node (lf 16040468655) (lf 12013797408) (lf 16040468655) (lf 16040468655)) (node (lf 8120967193) (lf 130852622024736) (lf 8120967193) (lf 8120967193)) (lf 974935)) (node (node (lf 2214797333) (lf 1135023667417153620) (lf 2214797333) (lf 2214797333)) (node (lf 2023575) (lf 666609715228344332) (lf 2023575) (lf 2023575)) (node (lf 6510321745) (lf 14898937924) (lf 6510321745) (lf 6510321745)) (lf 70927023808609)) (node (node (lf 122608365609119) (lf 9297996768450533867548) (lf 122608365609119) (lf 122608365609119)) (node (lf 565315) (lf 8191345237617185357836) (lf 565315) (lf 565315)) (node (lf 7047258185) (lf 8781713156148537688168) (lf 7047258185) (lf 7047258185)) (lf 3473717)) (node (node (lf 3154452519) (lf 8486529189186280128556) (lf 3154452519) (lf 3154452519)) (node (lf 14832738445) (lf 8707583860102396117012) (lf 14832738445) (lf 14832738445)) (lf 7449976937) (lf 3424633))) (node (node (node (lf 3288457229) (lf 878307492130979886) (lf 3288457229) (lf 3288457229)) (node (lf 4362477615) (lf 1466436) (lf 4362477615) (lf 4362477615)) (node (lf 16846119067) (lf 8781713116566119088160) (lf 16846119067) (lf 16846119067)) (lf 8523849851)) (node (node (lf 102815008792731) (lf 1117019164512288870) (lf 102815008792731) (lf 102815008792731)) (node (lf 16711688377) (lf 720652910756888588) (lf 16711688377) (lf 16711688377)) (node (lf 15504023779) (lf 129757136912476) (lf 15504023779) (lf 15504023779)) (lf 141304358969569)) (node (node (lf 2214830105) (lf 9150593952646429409308) (lf 2214830105) (lf 2214830105)) (node (lf 127007486189767) (lf 6493920524759159963662) (lf 127007486189767) (lf 127007486189767)) (lf 136904835670185) (lf 3178821)) (node (node (lf 97318121824421) (lf 9150620998433449492552) (lf 97318121824421) (lf 97318121824421)) (node (lf 13893165199) (lf 990873288056537108) (lf 13893165199) (lf 13893165199)) (lf 8657903697) (lf 878287699444989976))) (node (node (node (lf 10403111059) (lf 1026927929504596020) (lf 10403111059) (lf 10403111059)) (node (lf 434227) (lf 127555362160708) (lf 434227) (lf 434227)) (node (lf 139103053717661) (lf 891802891542118436) (lf 139103053717661) (lf 139103053717661)) (lf 14020102025499227553884)) (node (node (lf 51129505521685) (lf 7822131141761518780444) (lf 51129505521685) (lf 51129505521685)) (node (lf 4228341791) (lf 7305703363693911605260) (lf 4228341791) (lf 4228341791)) (node (lf 130307497681061) (lf 130849266335812) (lf 130307497681061) (lf 130307497681061)) (lf 3178765)) (node (node (lf 1008894837821505688) (lf 9150539910550412492830) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 7047094345) (lf 96766553096206) (lf 7047094345) (lf 7047094345)) (lf 1925347) (lf 3211609)) (node (node (lf 12550791341) (lf 806222408020246540) (lf 12550791341) (lf 12550791341)) (node (lf 5704818709) (lf 738675006653104154) (lf 5704818709) (lf 5704818709)) (lf 2056419) (lf 878300893853155356))))) (node (node (node (node (node (lf 286739) (lf 1008913529384468508) (lf 286739) (lf 286739)) (node (lf 128655344124076) (lf 1112485874379390988) (lf 128655344124076) (lf 128655344124076)) (node (lf 1098999269653364884) (lf 122056126218266) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 1728691)) (node (node (lf 46731190542357) (lf 878307492936286266) (lf 46731190542357) (lf 46731190542357)) (node (lf 1466515) (lf 135805658841156) (lf 1466515) (lf 1466515)) (node (lf 9298154428528259072156) (lf 1062939679261327396) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 141304224719085)) (node (node (lf 121506840682651) (lf 9371657643955939688476) (lf 121506840682651) (lf 121506840682651)) (node (lf 12953575599) (lf 8781442889593360089100) (lf 12953575599) (lf 12953575599)) (node (lf 1062977070778040484) (lf 1153049056546455620) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3162383)) (node (node (lf 11208532131) (lf 8264979106917989695528) (lf 11208532131) (lf 11208532131)) (node (lf 745551) (lf 8560081961807954444302) (lf 745551) (lf 745551)) (lf 68726792478821) (lf 3244381))) (node (node (node (lf 1638552) (lf 1035935127282958366) (lf 1638552) (lf 1638552)) (node (lf 130304007577741) (lf 135799216144398) (lf 130304007577741) (lf 130304007577741)) (node (lf 6510272585) (lf 792721500716531744) (lf 6510272585) (lf 6510272585)) (lf 16712114357)) (node (node (lf 954862087519248530) (lf 1008916280780783688) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1564857) (lf 78074720927756) (lf 1564857) (lf 1564857)) (node (lf 9371954918370892693662) (lf 8560181059691454447664) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 141304358887647)) (node (node (lf 52229017165839) (lf 7895990175650529263644) (lf 52229017165839) (lf 52229017165839)) (node (lf 141300197744801) (lf 891789697402585100) (lf 141300197744801) (lf 141300197744801)) (node (lf 9076870067985174806694) (lf 1062977062656868432) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3424553)) (node (node (lf 125906229436579) (lf 9371972902526925963304) (lf 125906229436579) (lf 125906229436579)) (node (lf 5436448837) (lf 8191246159524894654478) (lf 5436448837) (lf 5436448837)) (lf 7449927727) (lf 3309933))) (node (node (node (lf 1171471) (lf 1144021519011135528) (lf 1171471) (lf 1171471)) (node (lf 131403519221903) (lf 1044933530578911264) (lf 131403519221903) (lf 131403519221903)) (node (lf 6376104027) (lf 1044923081460056096) (lf 6376104027) (lf 6376104027)) (lf 2039929)) (node (node (lf 10805780629) (lf 1135024766928781398) (lf 10805780629) (lf 10805780629)) (node (lf 8120639541) (lf 8781316788803793485836) (lf 8120639541) (lf 8120639541)) (node (lf 6510223393) (lf 13288210502) (lf 6510223393) (lf 6510223393)) (lf 8658067577)) (node (node (lf 122606218043535) (lf 9150485866255372320796) (lf 122606218043535) (lf 122606218043535)) (node (lf 55531042054213) (lf 8560289126291302236172) (lf 55531042054213) (lf 55531042054213)) (lf 8121032745) (lf 3473719)) (node (node (lf 11745419427) (lf 9371900848231422787630) (lf 11745419427) (lf 11745419427)) (node (lf 6376005711) (lf 96766955749396) (lf 6376005711) (lf 6376005711)) (lf 7449944145) (lf 3219847))) (node (node (node (lf 3288604685) (lf 1026927929101942830) (lf 3288604685) (lf 3288604685)) (node (lf 401449) (lf 2023504) (lf 401449) (lf 401449)) (node (lf 53332555767837) (lf 11006410788) (lf 53332555767837) (lf 53332555767837)) (lf 16980599003)) (node (node (lf 981886983952629915) (lf 1144052856904466556) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1414197357364863026) (lf 6493992581253686394892) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 1876069) (lf 140752387571806) (lf 1876069) (lf 1876069)) (lf 141304224555201)) (node (node (lf 6510092321) (lf 9298185919634883772444) (lf 6510092321) (lf 6510092321)) (node (lf 1035945575865442498) (lf 6493974567954688507918) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 1117020815994978472) (lf 3342661)) (node (node (lf 101716705222821) (lf 9298185950421209350228) (lf 101716705222821) (lf 101716705222821)) (node (lf 6510223433) (lf 1062930883168305172) (lf 6510223433) (lf 6510223433)) (lf 13577299093589848621104) (lf 954870333587488792)))) (node (node (node (node (lf 1597587) (lf 1135014318951071772) (lf 1597587) (lf 1597587)) (node (lf 26941055082509) (lf 98415686582284) (lf 26941055082509) (lf 26941055082509)) (node (lf 103367511432038389123694614) (lf 140747824168986) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 8121131109)) (node (node (lf 83418980840614172431630340) (lf 1116999922454822970) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11363716797751741530132) (lf 135805524607056) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 53332690001951) (lf 11811815472) (lf 53332690001951) (lf 53332690001951)) (lf 9445872513900345131228)) (node (node (lf 88521223348365) (lf 8412471988117571960860) (lf 88521223348365) (lf 88521223348365)) (node (lf 12819325087) (lf 120955675049996) (lf 12819325087) (lf 12819325087)) (node (lf 1892455) (lf 1044943972181082182) (lf 1892455) (lf 1892455)) (lf 3227925)) (node (node (lf 1859747) (lf 9150485872852442087464) (lf 1859747) (lf 1859747)) (node (lf 1695949) (lf 108861181181966) (lf 1695949) (lf 1695949)) (lf 7315693613) (lf 3244383))) (node (node (node (lf 106507) (lf 878296496611885096) (lf 106507) (lf 106507)) (node (lf 61026184060943) (lf 990890334245060628) (lf 61026184060943) (lf 61026184060943)) (node (lf 8120967253) (lf 10737975328) (lf 8120967253) (lf 8120967253)) (lf 16443547861)) (node (node (lf 10671562903) (lf 1135017070347386952) (lf 10671562903) (lf 10671562903)) (node (lf 1564851) (lf 8117206980551277395980) (lf 1564851) (lf 1564851)) (node (lf 53332690051153) (lf 1071953475720052784) (lf 53332690051153) (lf 53332690051153)) (lf 9445881518900173848766)) (node (node (lf 88521357615247) (lf 9150368772665060474908) (lf 88521357615247) (lf 88521357615247)) (node (lf 141300197630113) (lf 8781541968785162420236) (lf 141300197630113) (lf 141300197630113)) (node (lf 57731273498665) (lf 9445732885811436437596) (lf 57731273498665) (lf 57731273498665)) (lf 3408175)) (node (node (lf 125906229502117) (lf 7379481350381815316524) (lf 125906229502117) (lf 125906229502117)) (node (lf 6241755205) (lf 9445723835731228196878) (lf 6241755205) (lf 6241755205)) (lf 140203773452463) (lf 3457393))) (node (node (node (lf 113811198828687) (lf 1008913530458210348) (lf 113811198828687) (lf 113811198828687)) (node (lf 131403384938639) (lf 135800692539428) (lf 131403384938639) (lf 131403384938639)) (node (lf 6376087579) (lf 999887084515360800) (lf 6376087579) (lf 6376087579)) (lf 141303956185273)) (node (node (lf 828750302635278484) (lf 1117015865977405536) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 8120639529) (lf 693631313797922828) (lf 8120639529) (lf 8120639529)) (node (lf 141302345474209) (lf 14898937936) (lf 141302345474209) (lf 141302345474209)) (lf 8658034785)) (node (node (lf 8191210140627843104918) (lf 8412670146501176623132) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 97926681115943859833552900) (lf 8707908114877520871436) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 128108608659625) (lf 3522875)) (node (node (lf 1384489) (lf 9150611983537613340730) (lf 1384489) (lf 1384489)) (node (lf 7449731143) (lf 9932767252) (lf 7449731143) (lf 7449731143)) (lf 7449747505) (lf 3441021))) (node (node (node (lf 1204243) (lf 1144021519413788718) (lf 1204243) (lf 1204243)) (node (lf 106114751783081) (lf 16577839214) (lf 106114751783081) (lf 106114751783081)) (node (lf 105180088500219139439820828) (lf 127554355527716) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (lf 16846119099)) (node (node (lf 18143888236565) (lf 8265096191712208519192) (lf 18143888236565) (lf 18143888236565)) (node (lf 1126004372998078618) (lf 8117306059743079727116) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 59930430971941) (lf 140753461313646) (lf 59930430971941) (lf 59930430971941)) (lf 1157564759124213952)) (node (node (lf 123705863954585) (lf 9372062967922403770396) (lf 123705863954585) (lf 123705863954585)) (node (lf 57729259987013) (lf 8191075022739054264334) (lf 57729259987013) (lf 57729259987013)) (lf 8255283307) (lf 3162443)) (node (node (lf 15637749925) (lf 9298194964217533874272) (lf 15637749925) (lf 15637749925)) (node (lf 14430150867) (lf 9445804903823055896596) (lf 14430150867) (lf 14430150867)) (lf 2023669) (lf 1116999920173121560)))) (node (node (node (node (lf 2483134469) (lf 878297595452440606) (lf 2483134469) (lf 2483134469)) (node (lf 11879686309) (lf 1112519959240359948) (lf 11879686309) (lf 11879686309)) (node (lf 1108007568553951382) (lf 9445804907121590779930) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 8389566549)) (node (node (lf 99516071190675) (lf 954870336271843392) (lf 99516071190675) (lf 99516071190675)) (node (lf 828761849185206420) (lf 1112519964609069148) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 140202833862871) (lf 129754184122416) (lf 140202833862871) (lf 140202833862871)) (lf 1139548161054703836)) (node (node (lf 720662262378037388) (lf 9371702679952213475356) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 17114325151) (lf 130851279847436) (lf 17114325151) (lf 17114325151)) (node (lf 108203214755541699262988326) (lf 8781650087062056714310) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3162395)) (node (node (lf 55528357437477) (lf 9298113868637915480104) (lf 55528357437477) (lf 55528357437477)) (node (lf 1695939) (lf 127552879132686) (lf 1695939) (lf 1695939)) (lf 1135037413930598604) (lf 3309923))) (node (node (node (lf 3020136461) (lf 878307491728326696) (lf 3020136461) (lf 3020136461)) (node (lf 11879702695) (lf 1112479278651703328) (lf 11879702695) (lf 11879702695)) (node (lf 8120868889) (lf 122056528871456) (lf 8120868889) (lf 8120868889)) (lf 991351)) (node (node (lf 14429708439) (lf 1026937276360065108) (lf 14429708439) (lf 14429708439)) (node (lf 2023615) (lf 9445372553860781031436) (lf 2023615) (lf 2023615)) (node (lf 8657838175) (lf 13288128580) (lf 8657838175) (lf 8657838175)) (lf 8658083965)) (node (node (lf 122606352326807) (lf 8264979100320919928860) (lf 122606352326807) (lf 122606352326807)) (node (lf 1153027620231053472) (lf 1044912086343876620) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 66527500755017) (lf 9445804943405474496604) (lf 66527500755017) (lf 66527500755017)) (lf 3375413)) (node (node (lf 1026919682631049378) (lf 9371846803936382615596) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 6241755149) (lf 6051252713483388846100) (lf 6241755149) (lf 6241755149)) (lf 1144045712696787118) (lf 3252619))) (node (node (node (lf 113261375897743) (lf 1135014320024813612) (lf 113261375897743) (lf 113261375897743)) (node (lf 3288719401) (lf 135801497845808) (lf 3288719401) (lf 3288719401)) (node (lf 14832853147) (lf 8560280130087163756576) (lf 14832853147) (lf 14832853147)) (lf 1121531563521933496)) (node (node (lf 85232590957989897477251082) (lf 1117018065000661092) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 16711622837) (lf 9445426597056309575692) (lf 16711622837) (lf 16711622837)) (node (lf 140752589652128) (lf 17180917840) (lf 140752589652128) (lf 140752589652128)) (lf 141304359002361)) (node (node (lf 2214846493) (lf 8265105201110486532124) (lf 2214846493) (lf 2214846493)) (node (lf 98530627489893313900199942) (lf 9445795892225754628108) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 136904835899593) (lf 3440961)) (node (node (lf 10920940896786378440740) (lf 8486529204579442917448) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 7449731087) (lf 129752305074196) (lf 7449731087) (lf 7449731087)) (lf 8657936465) (lf 3441023))) (node (node (node (lf 5570256915) (lf 954870335466537012) (lf 5570256915) (lf 5570256915)) (node (lf 105564995961004) (lf 12013142084) (lf 105564995961004) (lf 105564995961004)) (node (lf 139103322218709) (lf 990882084149559332) (lf 139103322218709) (lf 139103322218709)) (lf 68727329366109)) (node (node (lf 51129237069845) (lf 9150593950447406153752) (lf 51129237069845) (lf 51129237069845)) (node (lf 4362592287) (lf 9445471633052583362572) (lf 4362592287) (lf 4362592287)) (node (lf 107598678076773038304280612) (lf 122052099571780) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3514795)) (node (node (lf 123708011454621) (lf 9150341752166807830558) (lf 123708011454621) (lf 123708011454621)) (node (lf 5436416069) (lf 6493992582353198022670) (lf 5436416069) (lf 5436416069)) (lf 16040943843) (lf 3342667)) (node (node (lf 15637881001) (lf 9371981942711529554020) (lf 15637881001) (lf 15637881001)) (node (lf 1744981) (lf 8560009910810986151962) (lf 1744981) (lf 1744981)) (lf 2056439) (lf 878294296783290396)))) (node (node (node (node (lf 4630814725) (lf 954870333990141982) (lf 4630814725) (lf 4630814725)) (node (lf 15906218149) (lf 1112485874513608718) (lf 15906218149) (lf 15906218149)) (node (lf 6510272597) (lf 8191093047033168429088) (lf 6510272597) (lf 6510272597)) (lf 7852433461)) (node (node (lf 117110136316053) (lf 1035935129564659776) (lf 117110136316053) (lf 117110136316053)) (node (lf 466983) (lf 1153052358504087662) (lf 466983) (lf 466983)) (node (lf 9371954918371161194702) (lf 96762392510512) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 115457138711704186634616894)) (node (node (lf 990879889489035404) (lf 9297933718055750565916) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 96718788228421268019740704) (lf 990868890010025996) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 9076870068535266394310) (lf 1044957166320730192) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3326235)) (node (node (lf 88255274414891845003001860) (lf 9298167911833444024360) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1925315) (lf 78070694838286) (lf 1925315) (lf 1925315)) (lf 9298226494919463764140) (lf 3359079))) (node (node (node (lf 13691486349) (lf 1026927928699289640) (lf 13691486349) (lf 13691486349)) (node (lf 97318524477583) (lf 16577200160) (lf 97318524477583) (lf 97318524477583)) (node (lf 12691792315561036808216) (lf 140748226822176) (lf 12691792315561036808216) (lf 12691792315561036808216)) (lf 2040055)) (node (node (lf 10330428900450345598996) (lf 1144030866671910996) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 9076653869361316282518) (lf 666609716033650700) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 8657838173) (lf 15570108484) (lf 8657838173) (lf 8657838173)) (lf 70927023808577)) (node (node (lf 87421577519247) (lf 7822320292945868685340) (lf 87421577519247) (lf 87421577519247)) (node (lf 581699) (lf 8560280119092047478796) (lf 581699) (lf 581699)) (lf 7047258153) (lf 3506485)) (node (node (lf 6912548903) (lf 9150611975841031946284) (lf 6912548903) (lf 6912548903)) (node (lf 15906480269) (lf 8781370836397368541204) (lf 15906480269) (lf 15906480269)) (lf 8657952877) (lf 3449251))) (node (node (node (lf 5435940877) (lf 900827139535339566) (lf 5435940877) (lf 5435940877)) (node (lf 401455) (lf 2023492) (lf 401455) (lf 401455)) (node (lf 1810525) (lf 96768029491236) (lf 1810525) (lf 1810525)) (lf 8389615675)) (node (node (lf 102815008776339) (lf 1135033563021803622) (lf 102815008776339) (lf 102815008776339)) (node (lf 12416524441) (lf 720652911562194956) (lf 12416524441) (lf 12416524441)) (node (lf 15772459235) (lf 130856648556636) (lf 15772459235) (lf 15772459235)) (lf 141304358969537)) (node (node (lf 4362346525) (lf 9298167905236374257692) (lf 4362346525) (lf 4362346525)) (node (lf 127008023060679) (lf 81373390077966) (lf 127008023060679) (lf 127008023060679)) (lf 1117020816129425608) (lf 3195205)) (node (node (lf 11342766245) (lf 8265105231896812109908) (lf 11342766245) (lf 11342766245)) (node (lf 16040845519) (lf 1044916484390289428) (lf 16040845519) (lf 16040845519)) (lf 8657903665) (lf 878294296514854936))) (node (node (node (lf 7748434236364146507923) (lf 1035935128759353396) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 483379) (lf 135805256138820) (lf 483379) (lf 483379)) (node (lf 9298167940976811344076) (lf 8560181053094384680996) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 14020102025498824900700)) (node (node (lf 51129505521677) (lf 7895918118056491204636) (lf 51129505521677) (lf 51129505521677)) (node (lf 8523341883) (lf 8117360102938608271372) (lf 8523341883) (lf 8523341883)) (node (lf 134706081112293) (lf 1071978764487606340) (lf 134706081112293) (lf 134706081112293)) (lf 3244301)) (node (node (lf 1008911880453079196) (lf 8412724190796216795166) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 15638012103) (lf 792711604306575374) (lf 15638012103) (lf 15638012103)) (lf 2056427) (lf 3227993)) (node (node (lf 12550774947) (lf 1112467182681440268) (lf 12550774947) (lf 12550774947)) (node (lf 51132995510293) (lf 96767358402586) (lf 51132995510293) (lf 51132995510293)) (lf 2056403) (lf 878307490923020316))))))
set_option maxRecDepth 524288 in
private def p25265 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6241018dab073615fc17780569ccf0f8c6ff4e659bea09bc0284e6386da32e26e6c0ed14ce102c2068ccf08a2128c60180f51cbe2f3a251c13302fe128425180e706460f7c6e64e618646091413c4e5f818e00926d9cdb303a539766b88cd09cb7062472a4e5987fa2f3a72bc1f5005939562bd823d0409093e12780549ca715342d84e4f8c521a5a6aec13f057d114e22986089a4735747274d139a260f341e78d229ca307dc15f4e218dde388437847198f8e1c62727c24d1c6d384610e8e109c470034052457d8afa388a61ac14500a52fce5f98adb159603cc5874bf397e603c407f8c0497e730d407c8bf29c9b0d0c1d14e4b997619d46624e4985063572723c89b114a1af445047898f121ea43b1466b8cd61ab2722c24b057d0bbe141830f05dd390e1268d58932b18fc4ca4e4185060bba71fc21d1c7b062410444198c8a10623d1c7bf0f4538ee0bf817d05b60cca71cc2db004938ce0658024971f2e3c1e283d117220f3c7198cd48f671ecc2f64e378af616da71ac24d00ad38ce1e18e149c6313042374df7815e37da717c1451c0538b6205843e8c6b18d4304470f8f6e1c3a38bc7170f8a1d72715c189036937b61a2857d07452f262288dec8af319145e445778af215dc3044d139a2e344c1e98d0c9a2f0f241e38d16971f2e3c6634e2988a2384c6e484a49c4f2c9c02e8ba49c4b11640734e23831e082a6fcc4cd1bf11aa635484a49c43188434b4e1f843a011270ec3450c11386e2bd83a29c3308746d54e17831206c2707c2db066112c625884709993032c15f4c4d818e009a382c7510e092e3e1e58b8f1c1e0f1c626813b199131361e483c300da313470ac24d00a91e163e387849c27114435384c909493846126857b1b55383e1e58b8f1c1b0f0c0294e0b8c561a42704c6290ac1381e03d86989c0b15ec1054e0380f611640724da3877a368a700c6450c8212a2302c6450c82127a158c2b10c0a14826ffc24700a91c763d4871c9bfb06241154dfb8312082a6fcc6a7094934961ca838f0a3216c268ec327065a0afa68dc287050a004a59ec4bd167913162628d1b096a12f46974d1b898a34742568d24898b12dc26284bf1a3535fe1dd8d7e9bef00a401382df019d37d609a8139057d1e9e0df8d3e894f1e4c3d34417894e0e6425140b5816a105a3a1c64106221d0a356c6410d5937ce33486909be3197431c86b70b521a726f7c28101360b5414d4ded899612123bbc777071937ae18583328cab18fc32a44098c7e102232cc63f0cb1374e16c80248fa7374c3e94d758c7e35d26f4c2e31ae90ba613f80d105d1379e13f82e89bcb1f543e94de3889e04ac06a475f8f8e1d7a6f0c0d51bbf359437e44098aba10225e4c3ef08312d7638287510ecd1d663ac875b0fa11cee3df873a8e931f543a44ab996ba2f2402f8ab8994f017c6214bb581f22ed2650ccab194e0dac6504ddd838a148a6edc4f90c1137660a8828e9baf18fc2ac86528e83027c24046f98df21d02147c27d051d375614082d10c5a0a6a6e9c7d50f7137466e381d88e531ec43944dcf8eae1ef63df87bc9b9b19b43554dcb8c521a4a6c9c04b1b25372633186909b8f1ca43d887c097a30a04168829a82a31ce43dd414d829a0ad40a84bb3976603e45e84dc58cc61a4a6e1c6f90eb1370626e85049b7f18fc3118dbb0552194a6dec63f0c4e0b5c3294dbb89ba148a39cc7cd0e711d0e33686ac8df71bec3a182a28e4f1efc393479f8faa1e7a3d7c7b10f5d36e630082be9b6f198c304471581720afa37bc6f70e2936d614186410cda182214cc28105310b9e13f82e69b671e7c3ea87229b63198c3554daf8aea36aa6d6c111030536ae0c482049b53061c0e64da78ec61c463d487108d33115c072429785020a5a34ac6990be21a52478c63f0c4623c2286c62b0d2d141e32181c909c6148219dc5070be6143219bc33b054e0cda6d2c07b01c9368e089803e9b431b8418586ac9b3f043c01f4d9d86560c9415f4d9b845236661df80408ec31edc3b04d97877a045401f4d9585ba19623bec75f0f8e1df26c9c23505461cc43df874486cb0d041b2499d8c7e102617086588807100c2fa8408933717c42ff840091ef088c02047338f621cca47ac1c50a4923c6170865691df23bc47888f5083e23da4ccc09f080926561718658932323cc4cd899d083e2652479c8f31332108c4c948f3885210bc4c848ef91da23cc21188ee91db10a421788ec9b23072c26e85209b1f188c3284d8d80a601540148027016e0c4c16f8d5e9b1708f42da4d8985a20cd26c3c7011b0b1ea43c44d83867a0ec4279801f0699360631486089aff15d41d14d7d818e02826bdc7650e431e4c3904d7986260afa6bbc459074535d6310865483a3007c0e884f1033935ce11d80549ae307d40144d6f85be07e26b6c2db06711da63e287689ad707a40144d6983de00a26b1c3170cc6358a383c7c50e0d359e06282be9acb1f1438b4d638c82126436c86ac812b02540094d6187be16e26afc643038a0afa6aec3110cda0bba6adc61b0b1e35226acc3e300b1355e16d8173019d355632085af1aa7072c2934d518b4e07041184d4f8a5614fc4d44d4d838a14826a5c1c50aaa0d7c2914d498a56136427b4d47858209f40cd828c9a8b02c420b4d4383e6078c15f4d4185820c6a69fc4d90a29) (q (ReplayFast.packedGroup 6 0x120c1fb8cb900320d2c1a7836909ce158a3dbc7b70c423822385c13b199e0f4c70a8cd486c3334c5318a6706c2348c267817119ae17442df85d919a23354647870b172204e409a82471a8609e2385ccd31a46133c66b85d9191e174466884cb199e0d840b8816f02423564385876b03ea00b41bf8cc7081a37826acc1f504f200b4116837f009a00846634d2386c21044669803514c6356466a8e6317220f8c0978dfd1a4609343e24dfd9ab237f466a4e638f9a37f61dc89991bfa05b41978cd70ba2334472dc1f5004937f65318a67030602bc06380cd179e38a43e58dfc9c53048409e8131199e300c6fcc44f0f6935662df85c30b7a335c6478cd1065e298c53381f5030609e405780cd062608dc15f43618822334c5318a6706c21dc42678cd70ba216fc2ec8cd119aa323c0fa8e61004a03340bc80c51bf91dc63b88cd51c261f343b88cd50772298c533899902fa05fc06380cd018a0c8c1978bcf057e1f2c66b80150482174401c8cd101ea146c60181cd001a1a624ccc20d042a396c63447718b7e170c66b8df9191d032606080c9057d0d862088cd30dfa1dc44cc84cf19ae17442df85d919a233546478d590996333c2558a6314ce0d84601869900fa07d40128e61019a05e46fec2bf048209e21b0c12b089e1254205840d198e0f6c28c837f06c1266666989990b8633546fe8e139c862e426fec05d133135665c882471ab1266666984111bfa323c5318a671c26300c34c800d00fa05f40bf80cd06460cbc15f87cb19ae09040e6851b1331384e37f870f02fa02ec0638bcf002a03d4039808d07fa32e26fecc8f19aa16fc66b8df9865e05fa6f8c39b040901661ee80589bd3146c0e647c58af638146fe82068823334c1dc8107180610441c383c30f8a176410985c319ae39dc66a81211a2f1d4466783d50f8f014c5c847c587860e1c0838c0302222f3c1dc8a6314ce323c3e28b9107ae0f441ea8cd5198e333c3e38121027a05ac09b87b50f961f56106827a8f8f11442658751094a128466b84130ba21f1c66885af1a811f1660183b91c1a39a43e2441182222f3c0838cd311da10442e18cd51a2e1f526f1c51906c9345e60183b90f8a390a208ccd3077204445e788ed020e300c64784111a2d35061bf83648f8f11442658a6314ce1d443548cd70f96174413c8cd102e60dfc016441181da041c6018cd3077204445e7801511da00e437e8d6500e61ea466784510996323c37f870f0e0e298c53384110f8e04840b4813d02d604dc3e5802d04f208b411e804d19aa00842de8cc706fe33423e5c1e103e20afa3e3cd410941104607681071806334c1dc8111179e005447680390dfa359403987a9199e1bfc3b08769081637846638413082201fc3e38c690f9632e41fe834e9bc3008473183569a83334c1ef8cd50b7e335c1978181197202ec69fc3fd0119345e5c887c51869344e1ee8052986b08ec02849998ba23342476c20d042a084c6348c8f0312395466a85bf0b7a335c668832f03d609ea3eac05d17211f3602e8c8e8f9713cc65c47c7868239d23e2c12102761ed43dfc44f199d1ede1ef8e288f6b00546f047b3842e39ea3d8c3df1bf11aa61ef86a88f5300cc6f147a78c761e9a3cdc63313311e6621e88ec8d3f18ec69f45178c76145a28ac63b0a290d2e19e834a869f0cf41a74349867a0d221a6c33d0699103e31e840e8c9718dc32546398c721a7a350c6390d411a7631c869c81b700cc06d40d38066034a06cc03301b1035e01980d686ab0cfc1aa4359867e0d6206ac03301a90a3613e828c852309f4148404d806201321abc33f06ad1e5e1798d40807300bc01c475b8eb6344a3c9c3e118691d6e1e28d168ea30f7c709474f8eb61d3a39ac75b0e691cae3ad872a8bdb1efc2f646f58f7e1bd238fc7510e3d1c4e3a887128e8f1f1c3a3478b8f621e6a3c0c7cd0f651dfe3e687ca8ef31f343cc474b8f9a1d2a396c7d50e59136e3c984da8eeb1ea43c047738f6e1dfa3b5c7b70ed50fb63e283ec8e8b1f143a2400b8f8a002a3b8c7c50f1517b63da85ec89b71e5c26d43ed8ef20fb21c6c77507191dbe3b9838c8e8f1dc41c647458ede0e32151c74705451bd63a282a280171bd40054ddd8c7e37a26ebc3011be136fe3218ddc816b0fcc05a4db18c8236c26ddc2e11bad152e2a58dbe9b43190c6dd4d958c8236826c7c63f1b1d364631f8d949aa7190c6c848f58c8623d21b0c34106c10d9e1a083668d63190435846ab8c821aaa1fac34307e9195e31f86568ca718fc32946518c7e1942357c6410d5d01fe143807e85370a0414d45238c86148a6a6c6431aa5149e32185268a3f190c28f4d478c3a351a6a5c6431a99148632185208a4b190c292436386820d8a272c34509c935163228d4a8bf719146a244158c8a105220ec6450839106e322841a849f0f8c12742b18bf60ac26d7c21f1b5d23c62ac88f09cf708ec0978057073636aa73cc3dd1ae51e463d487909bc300bc07a8de09cef00bc0768111179e00546f0c0731bc200e20ffc00d03fe03a25e8c2171b5511560d8863117a1114e22a84529cbb0da472e8cb89ceb06240094e5d86f63972739c0c71ccb00940f881e11bea39940bd4e71871e0e642404e69842a39a46344e6f825e1a640bf807d06460ca40288e6d847e0afa734c20d1cd139ae10b8e698476) (ReplayFast.packedGroup 6 0x11cc3c48e828263334c38180c919720a2c1ca80ed00122c3401d81051806043c5e780d9191e01cc0188393076a04c438f87a90bb2333c3d88cd681b30074039844d076a08f45e8820718d20b9427980d90bdb1c5c741456f8bb239fa2b6ce83069a2f3c1b48c4c87db19d466b428b8e06384c65c833d19a603241da870300122c345308a650062367c01f8041179e03b4082821d003a0ffc6018c69089a01cc2798e830eba1d8c6b287450e2236146fe87a901aa15b42b780911cd211cc17e8ccf051619d41738cd70e9a1a9c2f6841708160fb26a0c2191ca9345e3ae844d0e891dce1ef8d768e2712b4237470380122c346698cd50b86323c2b18cd519a6170c64785bf19ae0cbc3818b911a26331c3e38ccd076a1c4c3ea817f02f632e425584cd0176333c1fc840d06da11bc21f87730f0d266602988ed871e00fa3eac44d088e300c3c98cce8e271c0c5c88009161a344c663833f19a61f1c66683b519aa15ac082810f18062f3c019844d00e61ddc3a287130eba10ee3c18cb9003a0ffc046846f08760d2a3e3c0091b462c32381ccd319aa002458685c3191e158c66985c3191e16fc66b832f01920ed4018856b0e0605fc65c84ab099a0cf4667844707f21d143b8c78308dd1c0e66980c9076a00c42b58009161a04140878c03179e113465c833d003a0ffc3a2875d0f063a0c2c684728e0307bc0124593843a00f22b1c21906c1146610c803c894f13cc63443899d0206021b0c0ed007904c665c833d0eee11346018105007903260048b0d1b463332004ccd306c2333400483c30192129c66a81311c2a2e42098c4a719aa26641c483b907a20f546638ccf0266300c07c8de102621f32253c3d307ae333c09d8b90819300241e18361199a334c1dc80c919aa266425387c707aa37847148cce894f334c00483c306c233343e380c919aa0f0c1c483d107aa331c66784710262323a238c5d90baa335c66886a70f621464231c3a10b6104c638184a713320ee46a0859309ce04c466881f50a320dfc2b1413189da32e2064c3d71c1a2e42004c361199a334c1dc8a6314ce118c238899900123a1c5e78131172204e40978c0301f200e400b824f18d237d406484b183da0092098ccd307720d846668471133200247438bcf08c6298c5338de101f2300c098812d0ee21f3203bc23d04f10026238846302420d8466686fd00ee0022238ccd508e21bf466985c3191e16fc66b832f0b7a33442318361199a298c53384b101f204046018bcf026204b46a18e5e896312c40fa87d488e3334c2b5846306c233341dc847080132e4409d812f199e300c223800888e300bc73a8e6301f2300a231c4631c86334c1b08ccd11da0ee45c884711d0e2f3c0638de101da345c02e8c8f1d1215a6197817a88e32e442318cd306c233345318a670e023614701847101da03e40808c03179e369403d839d08b6117406380a3014218cc304818f002511c62c2838b077211c42568ccf0ad233443e6823d03ea3a2c25f8cd68ad30f7c2b485d10baa335c64786a7047a16da704c32f0301380e3808d850dfa118c6698361199a0ee40178e031c1139f62568cce9c070ee4222844d1cfa300c66b8e910cea2f3c08084bf1c053a460818da488c7334c66a85c3191e16fc66b832f06c2333447683b908c63a1c5e780c702f603b46f04e8f84720afa231ccd319aa0d8466683b90dfe1d842de8cd10b86323c0fa8cb900320fe41a5846186d200a2220c673088a111c2308463199e133425086f30302102c32380bb08813a361fc834e9bff07d413c400986c2333407c8cd3077200d40178d650012035c2b582e519aa09341f18dff0f8939fe73e8cd69c5303b468b4d418cea39fc2668cd68f6b061c00944b187723a1c5e780c70072005c6a0407786c2334c38186fd0e021c846c284b1179e01dc3e644eb889a035a03bc0c7199a298c533807701f2300c098812d1cf501de0908707018e35944cc83b9005e298c5338e75071615a42b6856f047a2f44634801700ee300c098812d020601ec3e580a31d160fdc66b867508e501de5308a6501ae0354003800300ee013417d802505ce073c0fa874d033a334427585ec89631bf43808d8519a60d8466687cd077226647148101024200bc5318a671cea0e2c3da8c03047a04cc0968ccf0f963a2c66b867509613a2e19782789d1313440be4e878202005401c4999842626646474e8588b21ec2741c3ff069d3a061978cd69cff19cc33a8cd7065e1a9c3774e69895639a273ec445088e1ec46674e7b8f96009273bc217036539d609080091806398e0998e6280133594226800901a939a61fd846e801300243a24e63999e111c704c745067a32e2701c3fb08e937f6226807301b1378601c80191971356628883589a831edc6344d2383d209ea68bc0f90202300c7018bce971f031c3dbc1e9004910466f7802486c3334c1b083c30822323c2ea85c319a233545c785191a811046208836107861edc5c8813b199e0f4c6ff8cd48f6f10440908361070e334c1dc8a6314ce0f5c1ea8cd5199e2664099813d026e300c3da8bcf0ee31f2c72f441186c20f0c6698411191e17642e18cd71a2e3352208c3610786104466983b914c6299c7068b9107ae0f441ea8cd5198e333c26584510ea21aa4250877119ae104c37f85d10ec233446a185190f6e))) (q (ReplayFast.packedGroup 6 0x1e843bc84f68d1b0eec2cb86858d1a1a142298e4d0c1115be07a856e9a8b08342ba859a80930024024876d877e08840204713875e1c4a358c78d09290126024876d172101265868cb90766006402480ed00721bfc3b08d450d62298c6c6c3dd0f630d946c683628edb2c343e68cb9161a00641d9804901da00e437f87610d6200243d88cd104361db26bbc3dd00a9359e10d81f504e935166638cb9161a00641d9804901da00e437f87611a4a009c02480ed161a32e400c83b300721bfc3b086b09a4b031c5e7836d138f0ff41a549c586de1e42475c169027204d473d47c787761a2c2cb47b1804e0dec06387b08d630da41a583f90d611ec672c834a8f2313c41a6471387fe0d2a387c1cf03ea06742788cd0861b089418646b187fa2f3c0888ccc8b5701cc60144eb862219b435844d189fe376a220c4dd0a41104e36b869287130e3c1cd859a809300241068d9900910d6e2b8859a809308340048a6314ce01245c8835b0712323c6d7824d0496092466a80c9004a07bc2e48cd0871307a4387435b80922e44586820d18d2083c647823b00a205ac13b4049961a08340048a6314ce01242b8835b041e323c72a823d001a063c0c6820704ea09dc0f8832302d60cbc0b982bf004e02e46a285b50b660f7c3a1435b841a298c5338c690f9a0c360f482751cc2067e120819381920092024cb0d061a31a41078c8f19aa32e41d98019041a1e44663804919a207d41bf827b02e600b2024c04918d10476223846e819303346b34091882602e2041c4470e25002e04881930015012665c84f1161a00641d98cd50f22331c0768a6314ce1ec40f081f106f60d343ae87631aca1dd46c280c9199a012411c826f057e031401383f90106300c226846f095612b40c08137199d020e666807d025a02e40c0835b082612ac268846f088211d2024ccb9161a00641d98cd50f22331c278837b069a1d746b280c9199a03b43b18d850eca1c843b08a6714c61ec40f881e1039e14a4004857507ae081c10282e5001a0614283819f051201240418103018e029460183f7089a11bc06b84ab097e04841c44083999a33545868cb907660cf40178a6314ce2f3c08e83ff01ba0bb417582bf018a02e42098403199e1ac44e289c7088e16ac3b7404985ca35940648ccd161a32e400c833d005e03b4024804b0016020c08184eb1805020e6668cb914c6299c5e7811d07fe020c06e82eb057e031420188ea81930d0407680090222041c5e78c0300e61ea406447b1804a05cc06680c504e608dc747479187ae00842f68cd10edb07d4387c27b0e1705cc012470388220d2a2f6c4f106de17b2208c7690eb90c36023820d001215d46d7818904120c3420881e903be0942208c1b30362140c20845ed869a14443ae876906b116261868e40887712541c1c7910ed9036619784cd04ee09ec11c87cb018a04dc70440c9999e11441ec8d7e801303241e1838300122c3406c80c919a60f5c1e883d519aa331c6678519191e10ec01f44718bda161a21dc5d90baa335c66886a71a490e1e111803c81b303241e180d907072e443858e0d019103660048b0d020a300c0878bcf00e603b43e38ccd01920e1c1c180d90242162438d8d650e1e1d8421d40d981920f5c66a83d5199e0f446638009161a043c5e78105180603b43e38ccd0786334c65c80d908e2323a06cc57b04320362098c6a7093d032666980c9172204c42b58cd5076b0f8c70a41318f8e33346698009161a03245c883b519720ec419e81310276333c0978c03089e00cc3b78761007a0874634801f09e63a322c3c07301ee03521dac13101922e4409d8ccf025e300c227803300122c340908cd301da044c0878589199a2f3c38f83b50b0d19be33782ee8adb02cc00940c98192334c1da8009161a1c0c65c803d041a086410e8c8f18d2007c279856d0eca1ec43908005004206740e88cc7039e33446a1c37f00511ec60048b0d0e0632e4669813102420324145803d043a31a4279801f0432323c106803f07220cf41da80310eca1d7439087071aca1d14026856b04ae08b466a819d000e061470282e501b6300c06f80128e0704c4064828b19a60ed4018812100122c34076810f0b122f3c38f858799720cf42c387768b1303b4082810f18062f3c2b7c07301a90a2e2268447180604cc66741318e060a2c1c781311c6a2e42098c28b072632e419e8cd301920ed40048b0d006204c42b78bcf1b4a300c2268589043a31a400f84f30f621d14063817d09560fe41a78763138336144ddc58508d91ec61da875d1d1916260988009007a2c322b7c009161a1c0c0988519191e0a2c1c98cb919a603241da801d07fe16241b0856f043a0e2c63484f31d061d8c6c285d919ae1ec4667858519a60ed438bc4ad08d916260648cb907fe00740048b0d0e0604c4145839319a60ed42b7838b007a087463484f31d061d8c6c2846f08e619d466b87b11cf915be65c801d026200c419e8cd301920ed43818009161a00f410c821d191e31a42798e830eba15bc3a2413185160e541c98cb90192117c3818009161a334c0768105021e00ec6018bcf089a01cc1ff81310b12161c6fe87a905ca333c1048e3f0f62063c6348cd70d2a13cc33a89c11376162e317850a8b0f0ffc00e83b50e3635943b087831d06161c239458987fe00741da858b0b12) (q (ReplayFast.packedGroup 6 0xf8466784b9081a1dac601807b0026061c15f8143048601423b5c0f1089e049424a878d0f1e1c643b580d500060d5a3e6c0530f9a01526accb0d001230cc0338c8f161a32e41d9800918662f3c07d80150f6e02ec6b5836903d20ff41a587630ece1c44382809300720a241068e169a8b0e046b54d2585aa0a6a5e4ccb9076624fe1fe808d1b4e0d2a124c2491c8923a60a38149057d1f5602980550196030c3e6c3131cd91dde1148b91161a00bc1e183e107c6333c66a844f0ad61dda1f9c3f308310476259811c8e43042c387c07b01d117260d380128b57049422780d48ae70f3c6ac44b782863572125c1bf1b661e9a114cb0d0012016c61941d1831a0afa0d0c6fb0e460762046c3fd017a023206dc1891ced01261ed8de280170efc114804480130024024800b00870efc11080428017002c0d08b9103a2033406d8a6314ce07940648df504960142251c36d198d068606d800b03ea0682005c00b0051074600580268343323c02e8b0c8307189c701400b81b62c34024800906d20dfc65c8cc700320ecc0058b911a7e333c1e6840d030602ec0638d25179e1d743b183fd0ed21c443ba843f06ae12ac25684b70006333466b808d07761a2c07a8e0d0909060e0058b9101b601240048a6314ce060c01281f703ca156c6fa805300a205ec0be838f07360c1c0e883328307002c5c8804914c6299c732400b961a036c65c83b300320dfc6638369009200241e8802100ba323c0fa8183018e03346928bcf0eba1d8c3b383fd0ed21c44382835706b2143c0d08c6900163334201810111d23a1a0d0c501044a15840dc86270535060e72d80da8017036c1bf8cc7081a333c2058b0d19720ecc00c836907fa0d2c3b387050ec61c443ae81f5067a00bc024800914ce0eec5e484cb08a21a2c6e684a3007216ac00540db94c6299c66881830ae603344788cd501b61724647417f881a0d5206dc573018e036c6688b0d009232e41bd81a119a215cc06d81831a7e299c53180cd19720dec05d80c7179e0ff46678d6b18d213c4586801507660d343b187751c86335c1978049005207842678df502fd060e06d8cd1161a01245c88cb90ae6031c1bd81a103061f320d0ccb9179e0ff46668403020224fa0c1ccb919a21c3c2b980c7161a0ecc00c837b179e0ff41a587650e42036c00483bb0306331c0d080288f7f08dc102418380120eec3878c69161a2e4465c83b3003233442b9837b018e2f3c1fe834b0ece1c143ae876900920f440108e0903060d5c66a840d1a8a333c01c8bc909961a2c6e6470f961a2e4406d8d6b0f99161e0508633014515ce06d8026897f19a417741a18e1e393466a83650436352c2b98e3e830707a46348cb9076600646688021138a38243b28cd50e421c3a06dcb0d0092060c06d8ccd1a7e333c65c81a1018e2f3c1c0840302020ffc2568d1302de25320d0cb0d1972006406d8ccd076e12fc647818306d233440248a6314ce161c5e78025039e1efc634820f09e20d343b287670e421c140d08039051203e4050807b18051efe0f681df1bea1efa2c3c01900921f541db810107fe0d2c3ae87631aca361423784ab02fa04840978587180534fe09d83e100a523c61f1824f0c9337d402941d18dce165a06dc18306d22c3465c80190766036c0638bcf07020ff4689834b024204ec097875d199e300c6b2844f0add036e5868cb90766006425f8c8f03060da466880490012298c533864918d2083c278834d0eca1d743908d6503a2001c0c285750f7e048409d812f199e300c22780db05ca082c12685c919a91efe68983808c93192401247a9899e121238bc18d002519260ef81ed1bea01440bd817d060e133c19944bf83063344024800914c6299c73984bf0c92060c7338cd514ce298c00480491ce612fc6348b0d179e00541b48cd119720ecc278834d0eba1d8c6b287110f5239bc38b8c03017601cc07a8d3e8f5333442678e348e2f01245318a671cde05f4601812102761efc2b74355879e14441aa44bf844a07a43db80cd0702398c68981871be9060e5868b9103061f32145c5730c11060e5868cb9076600641b48cd1009200243d48ccd1cb231a4278834d0ec636141c0834107f2086c2ba8649018e00940f8871703060a2c07c8c0300f611ce05080a3088b18cc14c428b801211142378393051611347144183809212ac25f8e81030511162ce83a30ce611142394717871e0f642ce8ccf0ce6111c38b4649997233341fc8369161a00641d98c6909e20d343b387050ec636143888049179e100c0808e87129e020c667864911d302ec0118093032a242a324c049004a23a447889510c9210f466b84cd12993966004822503d21edc06380cd0312398a3d4cb0d19720ecc00c836919a200241dd87a9018e1edc0128c6909e20d343b287210e1e335410d85751c7d1c3e6348cb9003235143878185043639523d4cb91161a32e400c83b307020d041b48cd100122f3c1fe834b0eba359472c8d7f08a2115c6678c0300e603d43d44d458ae208346a2859d0c5239540c785089cc706c40d98503053539660048e4d87360f6c66a821b1c7d390e32484b7088538fe1dd859d0d1638d62e28cd69c533a446014e158436166a709c7470f19383622b8c029c130f3c2f64e0385ae19526f0c00d0365376e2ba821b040936be1268dae9b33) (ReplayFast.packedGroup 6 0x8be3348e40828f32e4663836d1972013c0a3821d18d2007c0038115199a024c667800918660fe403841478076051c6b9822e845308a46474147871e01040274093809e024c3b68cd28127001c5338a630076024c1f08053028e1ddc117cc8f00aa08a612685c319a906766bd819c8283004c04c81b6824f1f34091c14700a500ee027800918660e341d283bd199a32e401d87090f0a048c66784470451048e093803b0e121d7c027838d077e334c65c83bd199a0e4c1c883a5000e298c5338123180601ec6d280e9061e050411780cb057e0fe400981ff030e31a2117ca6314ce028c05083f703fe31a414987b5057d07fe00f84f3069d048e01d87090f0a013c1c68cb9077a33341d28009024630ca093c03b0e121e14003804f071a32e41de8ccd074a002461981091806048e22682288077001c01d8c03009e0424091403b8076013c091cb91001230cc0308719007900061b483f900e20004259403b809e0e341de8ccd089a001c5c8812319720e940048c3300760f5c1e88cd5198e0fe411487830f0e35943b080d500020d2c1b4837b1ab900ee0048c331722013c1c6812700760ef4666844d000e048c65c8395074a013411682290f06359406b82e5040d049e027838d077a333422680071722048c65c83a5001230cc00180d51aca1e0c1144123801230cc091812718050526084803e824f013c0848009186604840938da508b2333a08ec1af053102362b886a70b61001e5318cb9000e0da40468d8d09450436029831300a9024e1f0814900a502365c8800918661e3c72e800680eb07fc0094007809e2f3c65c801d001230cc1178cc7000e0e34689803f02420ff43868c03021a1e4c6668ccf00e30ebc08e834a800f08bc6638bcf1972007419e804f001230cc5308a65071e0e941de8ccd07fe1c4c1f687650ec61c443ba8d85017a1304046809308de11d421f800700ea01c41c5844b0c32102c207836706c61dec287837f0f02334427484da871b0f0c5c8422f809e32e45e7800918660e341178b910f26333c1f68ccd08870ef4086803e87db0ebc1ff8713023b1e2408e422f871a013c65c822f074a0ebc01f810d199908be1e8802119722f3c02783c3071e0e4c1ca83bd077e333466983ff0e261d743b187070ed236141ac83570a1e102c1178cd507da0484026822d0b690fb60048c33023a333c25084a909561a9c1f68474845f0024619804f07860ef46668cb9179e0ffc38987631b0a0474667802107a21d743b4835708160d6438383bf19a60e541c9838f00620e3419e85730a2615ac3a284490896110c2508121009a08bc647821908e200f2221c009186632e45e783ff0e261d8c6c287750e2200745308a65095611d433b86750f021eec05e84430126129e163864a88e3048406e804d045a081a1e1c009186625043c7438d801230cc5e78cb9180611c45c8804f094e0ef41c68db300a50e360278041006632e419e8bcf001230cc1e183e107c6333c66a85ab089e1c746e6838d076235626e6c04f0ad63562253c04f179e300c0398cb90012333408c8713089a00fc3ae838f1aca014c09080d488e32f3c6018cb9003a013c0048c33024601846478941074a0ef41df8ccd0232334c2268471070e129a6d9c1210e1b01cc00e808d127e1c341c28d6501a935760248cd08b5701cc2d543118cda0c443554713803a1c4a6acc22119a52c363bf8678844f089c020494189a6013a38cc219191d1ac638c86b08f6337dc013478f80c2323a269c219008108a61fc8e30809f2c340048c3304522e4402783dd0f61013e5868229172200246198a6314ce013c07680f101fe03ec6018ccd179e01ec34c813f0286134c6ae87778f9a1f2c71944d3961a0024619804f01f62f3c0788c0300f608a45c88a6314ce0e5c6ac404f809e2c3400487b1186505161dd859a809f2c3402783b31971013e1148b91072e1e3c58680091866298c5338db304522e441f084d3197208a45c883e319aa0f8466783990f1e331c58680091866298c53381451806042c6d2813f0286013c20d836d097210344ab8941124e13541c080670ee2323c13c86e10b5225620a2c22917220f8c66a83e1199e0cfc5868145002e00246198dcd19a21ddc66982471ab91dde5868145002e08543bb8705007137364e28e090eba000c6b285aa9b6701ec6acc013031a357411d8051179304fc0a187cb0fab38cc15f44d38012134c6638ccf081a30cc25c8c03023604944ab8901016e106a3c7cb0d001230cc3c787b19aba08a46b98b908f1f08a45c883e1199e2f3c6638b0d028a005c0048c3319720ecc1b680bd07fa12e4206877d86961df421f477183ca3942259c44d0b5612cc6b28770848f08ec6b34145961a299c5318229172231a43c783dd028a1f54647800900ce30ca0a2c22917221e3c1ee8a63179e1ec45868009186603ec00a8d5904522e443c783dd06820da41bf8bc9197201bc05e83fd0766004c1a5876300ce1dd46898055191e05141238ccf0a0e12e471683669ab308a45c8878f07ba31a458680091866298c5338d590faa35760338c8e8fab1f543db4d59961a00246198c0301e208a45c8878f07ba298c5e780730f622f265868015001230cc1b48bc88f1f31a41148b91161a00246198a6314ce331c0338c8f1ad61edc1b48d590196030c3e683c3072e)))) (q (q (ReplayFast.packedGroup 6 0x160e183825086fb18c4282410b8216381a1a5c0ed007d0d2625c840d079a125206ac56f07fa1c6c3b08cb88007000c66b402f85c61952001c34916320eb41a58c3f00d6017c64d8b9d1cce34fc6778ce70792331419e8e791996000c67484b5081a30d47338cef06922c640178121025e303c22784950f1a1d1c2b5824719d9000e1a48b1900be2e740358c9b1cce33bc2948cc507920d2c61f8d3f19ce0eb4665823b00a204840978c0f089e000c6a28c7280070d2458c80191cce33bc5398a71138a17b43ae80031aca03542b780ed1ce62f621b8c23b1ab10d2e1a4806916310d266628cd706922f6400e8e4d181e01cc1b88369074e0d2c077893e86970e9c1a48bd91c9a303c1b883691ca23384226871307fe03dc3b18d85097a11ba1a4ccc51c9a303c6cb8ce1089a29cc53883af07f2000425e834908de03b40798e45008630fc5ce8ced1ce62c121a4c33d06e20da47268c0f00661e0c3c3876106960d2400f8c731b3633b42768ce906fe332c1e285830e890dc61b88c3f06fa2e740318cd686fb398c1b8ca7314e20dc4722803f173a0e3c01484e900a604346ca43719b46338400084bd07523934607844d06e203b40878bd907f611bc3c387610e2633121b8ccd714e20dc41be8ccb19d236340148b9d03ea019464d4e4d9cca2e7472681051cd630fa726ce651c9939ae03180009cd30dac6c14e658ee2398e61f80010d3201b464d4e5d812e004a0a2c575028938761a18e1c8b5703bc2d54e598af6081a728cda3187d39367228b9c9b1715ec6c5466f867e111c1e68744828f11640a340e181c219ba0cec19d069939160008065007a086464d45b982da2eaa2d9c5b9073616ca0a8ce3102a2129a33dc07b01c5112611e84488cf3197c33d46338c2a197c2c68678851f1874147409f8c66027c692469f8382169c34f4e438c1e150c71fc2cf0c9538f62d1869c9c6b18342a3864a9c6718641474e318c260a32716c2d11c5718b414c4e298dca0b746ba4e0d8136033a701c09b022d37de0f481b29bdb16a4361866108e118e632e86389bd7060c4ce81b49bc71d4c666cde50d391c2638480248caf189c32b46f58dea333232bc2d70cad377e16b8627053137361b383809b670d041a18b9093330b7436f8dea8ee304bc08289988e3300a438c87709b2b009c38c81c31af70b7c15f4d79881226540124d6f843a010214bc2d5052d35861ca8208998f0e7c00946998432331a2bec07b1d22116c34c85870802028a292c51f0a4a17f42be8ded056611647204d5d89ba147a6acc1f103c237d4028412d80fa04b40724cd585a60a5a669c07901860292668c50309fa182228bc4d90a2d333e10f8e3c999b1f5c31c4cc780820e3c6b94cb9876600641a54c8f8312080a236c34b0f1211b2638c13b1a2531a63b08348986738ac1154c03869e0a425e7c3dd06c52eae16d8334972302c420c435787a20d5a5c4c499062e1aba582c5db0bae326a578c187073a004a533c9b10a7626d2532c3b1074e2ce2531cddf00711c7638e8afc944f289c4ff80651421289e02e806b144d277e4c789de94c301945534a55962a017c5cc49e98ba62c4a4f0c05f16f9277e52a8a1d00be28124c7c98f00ba01ac512498f941e01944fe498d963a0194554494180ca0002477c4f908a51dce322863f0ee516ee32186410b751ed63da8b051566019459c47b58f6a32b402f8b888f6b01ac02e8baa8f67085462f420f992e083c638479995e213cc5a7404d809a2cdc1d38b20809b0ecc1d68cf8804300841e8804c8f1f01745cf4785972a1d7e0328c928a27007428945498a921d7a108c21304222ba2253c613094d1e063de87ac8ef71d243e447758c8619042d8477391de1dcc3ba842b084a27923bac9e1086227a23b9c4370f3210b44ef47658a9a36822a4c5450a9214f44d1475f8ebe14fc2a389d88ebf263c29d898c8e3b103458044898ad60f243a244838d4e16da1acc02106b10bb6241839309110bae17582ed0d551c66057802681bb19a406e4711804e00a40e18d6e8e1b0ef42694709827a04dc3e54677881a0d5e01083568c0315d4104408387f6020a2d0c6fd007116661a5878908dd11ce0638323065211cc03c8e7a8ae704bc0294513874e0d2a27bc027005202bc3e544e991da0152113c3bf044d136e2f88654898316641ca85a08967198c251c4971b29071e0098d1b038e0afa23ac6010bee072c6bc447186021a72225c52d0d3d01261bf804882270ef40898480889315ec5e8443f860a3902207c17706690bbe32e869c81bb037417743ed8cc61ab21ebc45107be0e8a1e1c6a71ac10e363d98e6a871719a41044045844601121a7c7290e790a2e0e9828b09ed0a4e083845709010a2e3bc8724849b0e842404229899204c61ef8130828f040c0998da4823b18fc2b041158b42166c332828a81270cbc13d407580d22c4a027c0690001002622c81528003013c00080ed001230cc01f803d07220e4c1de8ccd01fa03cc5e78c0300f601d201dc57b0ee5001e318811c8003013c5318a67000e00ec000803f007a0e3c1df805300aa043466982290eee09ac0578024800300ec0278007001230cc5318115021233346018093199e051c65c83af000236320a3c093199e013c0038115199a00246198cc71972051c6698d9b18d2007c1fc836d00e1) (q (ReplayFast.packedGroup 6 0x1bfe1d980190dfd1d8662d8e8d18411bfe07d80390dfe1d840348c871cca349a5b0cbe700d22ef25adc0510436339c18784f686f73ab473c837a944317dc6dc494787320e3c7388e0b0909251602882790bdb02bc16d80ce89f32514298894688ab302c07c8cdc80130024074434d9a46079e0f4818908aa3aa20eec1e703ba0afa0f9c5ed172e17b475e81f31d9207d45b08e9c83e707d47608ebd076600641dd8ec709ce0d343b3870503e62d6c7688039041a15d471b859d0d163a8a0f9cebd1d8200641d98ec709ce0d343b3870509fe13e40fa8b5f16c200e407680f51442288c5b2845303e52d86106827b1c6e0cbc75141f3825a359c10d8237047207cc15f4b5b96c201a45ad4ed181f62da2760c5ed1d813b3e02f8ece87170e2c2c44ecf80b63142766c6210d253b2e10d859c9d933a5c0004ec787763652762c3a1090d3b0e06387b708e53b067588b989d7f0dfc1b14ebd8bda013c5cb81f51cbe2da20e8c341004a004c06180cb03a13aee0fa8bee9d2f01a474b4eb98306195431181b49d6f0afc74082791d6b0c2c2db4eb383ea350a758ceb1009e000473383650b8230f2085c71702153ac600080691d613a061208e809d2b0a1c74a4eb186ca3a5e02f8b689d1f33bc67641b185020a140d84e81848a0afa71bc23d04e924fe49f805297df08ec5f74dff929216344a14d3b9aea1954312848699130a047474c71847a381260bc23d1c6d2fbe10b8274952b1b8c0c143659d2e2a541b28d771bfe0dea54ace971bfe0d946bb8d451d2e0d94028813500aa0e6c6dd8581152a0cbc13c832f1a561f2c31f8e9b099e3a0254fcd7719d92a5674b836500a204bc0908dff1cce34fc75880190766322454a8c71069a2a7c69d8c170eba35642278d651cbe15bc5f74dff86ca3a84550c32f1bfd2a5654a85c115413a062f785f70c823a02695c283050a082a638c5c11a55035622780d486cb08ec74b42b19b76399c1ee8e311aee31c41b2823f05620322758c5d700013abe11d82749d5b0da46b84c8989e613b46444d2b8b7a16fc6954eab86ee000268bcd170e253aa60c482171bed3a9e27984ed18dd3a9610b82089d47000400185cb17353a5e74b8ea180023a7e2eb80029d3b2d7c5ae8b929a1f139c06d437b86ee0dec1b68d0e9d3718fc32086f09d33346c0644e978bda000474b85d3172d3a5e000805f00ee17045cd4077865e07d403b4ba586ee0db45d24dad818e36b2728c2171a4538562878d8a8b4301a461243ef9ca210542fa83ef0532334a066c0f507a6168205ac0cd1a7e0d047188d1b016915de1d083f50aed33a606688f08757041c70a407980f20eaa1e6c3cd19d117562e185d51a51062e1a2818b00253a5614080a49d2718a42854e918fa61a722bfc57f04093a3e16882be9d1b13c40ce4ceb99d600021e9c3d319d1271e00e89c69d17132c22886a88b5f16bc2b04e898e261e24743c44d07fe03dc2374ceb876a33ac6d8c5db0b823262675c3b5192e173c67544b18db636c209cc09f053618b417640b586820f746bb8d13027237d40e381cb016a0d9a066c0cd09613a1618383329d0701e40094109821200f2631c3f918c51dae206876a9b33102c3b543ab80f6053a019c03307551c3e084870e8a2b13646cc85149d031a5c3764e7f86820e02709c033089e384c092476b817a39aa077c07301de1daa73ecce9159d0eae22683aa9ceb12d473a4e7786120cc273ac40d1cd539be35384c90de139b603e80129b8f371c3254cd583523352735c01d07fa1df21a5c3bd0695399600f879083db07b40ef82be9cc702bc15f4e51818601e405c40df831202ce02a839707360f84009820b00a202cc06f410b896e042a726c5d30b8232ca722c5cf0bc234f26c6c3411a36363271ac00d036138c61ee8dfc892b115c2434125824a113c24a4e1588ae039a674c03319d1037e18780df029d382659b836f164d1c8622b8720999f0c2413b411b823e333c08d4c1597fa13c460a4e0787260e842ce4dfd8c8619141b34dbb848604e40284c718ada00b2303cd77048608fc63883dd0ada0dfc1b28363005a190c2fd8607019107ce19481f304f528be1fc83fd145d2d763898b5d173936562ba8e1498af315c0808bba99df15b46bb8243047e344c1ee8341187e009468d80cb0eee32e432183668adb07c40fa8d77048608fc68983dd0682399c68d8cb906ce190c283856c99db0e040144747871e1d1a674c44f0e89049e1f0812681af113c09280d699cf15d411d820699c30a1c14180e88e5b1c8c39682348b1308242c4820482770f8409d805699af00440d84ccf80f603aa665c631053133162f885fd0a1132e632280b7057d0476321811c9937359c11b82390325034e07a80d28adb15b43e54c738c521422289c3fd0a2530fe0618024927f02bc3e6457d815e033a0cec01f0339040e081857c8ed7007449f4489879a1daa1d5c3ab091130d600f8e0882a30b1c0a846778d8e38d21e8c3d10ced1ece10987b2881f0b442074c0f803a3a0a2dcc3090b711a7e295869e97b30b1c718435987a20d62532c3b314c907fe1d881fe973b0edc7434b1982663a12539c0f71bf91e9e29787a694e315d466749c58dc637723c6c62d1bdd15e60588578816b191405a47878c4636ea3a3c39b0b391c6e1bf8527030615822f6c05f0001) (ReplayFast.packedGroup 6 0x2cda062c5c1017a04d400287d4817b04d453280b50ec233bc002833d03ea009461f80bb019602f45768a11141e2ce459386ff15be007c093856b1b060e5c59a875d097210341e6877d159e0fe403d810b166502f62e08135000a2c5205ac2b106c6067406280b5000a399c59d819d018a02d47338005026a2d5405e85d316a102f6733819d018a02d409a800516aa0ec450a8a1705621edc05e8dbb031e0322158c19d018a02d40028e670d322bd2062c3691ad600a42b681f5018a32141b78c7c818b0dac1bc8c7e816b1a6415883d30f6e031405a80bb1b7634fc09a800507ba063c2e08a11141e03220c7c1e90f6e08fc0c743dd94ca2ce45628b2d1cea2d221e9c19d000a2bb400281350b822bca158c69905610d8e47b838f00a6088c1c387b7015e07a46ab827a8563067409a800514ca0f4c57681e9056208ec1b142b1957e2b7c6a182b10f2603bc56743d38b8204d4532819d000a2ce45798ac515c635ac0778ad30f26171c25f837f169d067634c819c86f70dec693836f1a210dee1b583791a310d8e6bb837a833b0d8c7338005162d02f65728ac7017a131c0778e6b15aa102c3c9819d07ba3afa1b1c13514ca1dac1b185131b061d742b58d3f000a0cf411d8051025e170459a83d3159d144e2898135000a1f5459c451386c634fc002833d1cce181c3ad88f50ad6360c3ae823b00a22a8409785131cfa2cd2289c36300a204bc6c1875d0ad634fc002833d0a260f4c58848f586c604d40028b390b962d5c11d8aa08fab171c5a7436386c60f846b943638ed600141b187d51cf20ac23eac005026a39e425f8ac30b7a2b123b5c00506ee0db473c8b2686c700143b58adf166a2afc15884b906c51dae09a80050ed61704562476b800a04d473c84bf897e17045a444bf896a1704571876b16590d8e1ee837f1b320d8a1b8ccef097e313209ac135044e001473387d511ea285c50a837091eb1f540fa856d07020014113823b0aea34ac5ad8a130b8e28423eacd7307ba091c67647b18476376a289c5cb15ad13861a28391073e1674639859a826b04d46b9402d870217b401641358a26083427087b11d1e07a474781e103e20e5c68d81350486333c02847b18a2608340fa8eae8dff01541218a11141e1dda289c2270a261d8411d86fe8ec333bc00283691ae216aa37fc2470a2633bc7338e8f07021bfa2fcc40d1c2516ae704836b06f22caa289cd7309c30f742704511874e0ebc59944e18476091c1bdc05107021ec20cec19d15c90ac656f8abf164e2cd425c876a833b2b1c5a5819d165d08be2ee8b58833b131c3b54169968e2b0c2d58ae080e7090c1588050803303d46024005803205a472f8cef00e600120b4c22f003234fc002837b1d620ecc73381690a22144c270819c8a2734b45f68d351a72144c3c4808289c30064000823b15421382288cbd702023372270c5cb000505a6002819d003207d411780251ae608ec0288aa102de05a44a38e710bfe17c420244bf80e6397a117c005048e067673c8380831f01440b68278830b30fc3ea4135872e0e243a386290a1217e42708e83057d035e6658e2b0981034e5d5802480e707d41c04019800a399c6b9823b071e0e6c0288bd10032083447a818d031e035c0f881f5004601cc0ce804f04760834103830f1d62061409a8c3901a626d209acd9518a501ce1bd823b1ae60e6c0288019041a23d40c680d703e2399c09a800100d208ec106820705ca04845e8818500e6171c6114073876639943ae8d65045e01cc2e38bbe845f171c5fc41859a5628fc25b40d3845e167a039c07301a504d611d801901ae07d400080691871035e1068274803335cc1cd823b17a201441f0838f000a0dec75883b3026a073c0f881e103ea008c0598185031e25140ce80191d1a035c6ca83b300d21d8206bc23b1a562f446438a4f0436339c2cf84b7097d006611d8d2b17a23ac400c80d70a21067628486310c5e388a06bc21b19ce0c3c11d8d2b0b3e19a40348a49096e390200cceb1076600646428d2718a22a2c68f819d0436339c25b8c1505ca03c453180d6928b08ec1cd8d2b17a20f841d989451d1a26bc4d98069176d26ce09083e1076601a451b8c1f096e37e45f849af8242293c5e28c83096e37e45fe494587c20ecc4a2806902422eec62c8df91365251609083b3190a2a2c68f8be5033a12dc6fc8c14826b00947588d731cf200141c08247149608ec028839b1a5602bc059818d026a032c15f82b1861209e209ac23b1289001611d80051b760ac401481e103e2014409a8a21025e01541cd820d1c82081a47acd73047637c2158cd71000a0ac46268d3f06f63ac41d98e671ae608ec1cd80511a560484097802911ea35644d78a99146a37e4518400584760012061c0c3004d14460348c5a800b35c46b5837b1d62399c02a80050a22000402a839b1a562d6c0348a3e8a230e6c6bb89b700d20cec1068d2d190e3444693820509e2144428389d6800b00146bb8d7106f6399c01486ff91ea26ba002cd771ae235ac1bd8eb10766399c4db86ff16c23a3c0e780691a5a321c6888d27000a321c7468d26936f316c62989b58b8e31724d9ca49148e12dc5fb49af80aa0f841cd8d6b1cce086c6738d2b16b626bc4d984eb0bde17e431f89b70a1226d42d689b10a5a2a6a525ca8f00d2292a002c0051869))) (q (ReplayFast.packedGroup 6 0x83c57c43f3992a0ede2e38c9886df107c1b7433f87760cfa065c3a7019501361db804c87cf0ebc74343e18bb617521eec3af1d110f562ed8e4487a7176c72643cf82d639da0d8c61f0361061617f8184879b0624752413d827a3a2a1e4c2cf0ced0ee61d78c0e8767020c52143b181de2a321c6c001071a3302095c12b089e12d4153438d86ee049c5cc83a707662c541d88c3b071a368c5eb8cdd00ca12f464b8e891816041428c43b1824e018c5cc438d824e2e641c683b1192d0ece01a812714a90e36093838c8763011c7608b15074b043c28c439b891e00ca1c6c065173104c6287840b0d4e04c41ef846283ff0f7c2414033800200cc58881ff1926001402f8b9483ff0004019806b162100ce019876d19c500ce0198b950b02049a019c0010ebe0864018800103fe0f240318041007a30dc65e83a5077a0efc0768105021e0cf466c8ce3180e2f4c01983ff0ad6113468b878307ce11ba1c2c1ef1a850b966cd812683ff07fc67280011c2211243c241ff99ca0004636838519c632f40938b9500ca018c6498c371b4633641c681ff0eba359410c8519047a3964082810f05ca301c5398bd2871b368c1fc8cd8870b00041138c93076a01945ca4383821e0e1a1bac67500050dc622684ad02560a9a0bec0ed02f90dbe213842913a5083e3d9820e86c70c4c65c43558f3213b42788af2869f26f44d88537137d04961df812486930ebc1b684ad1d110cfe34587a8861f07242718522856300140f942a787aa103421d835684e7151c253424781620d7c1f985230392004a121c2dd0c460856374865483db05e45d58337060e09d20d8c2c501120a420cec0010b422be20c7c0af00a503f65878abb01ee2b2a07dc0fb18ae2b8207dc0fd167e03ec5f440fd81fa03fc56141858cc20b9a0bfc1b31cda07b20a1c6250ca904fe18583050ce103be077814300be05fc09f8a2882ff050c035800514a105a61418a70828703bc504413f81be277a077c0ef14d504e62b883bb07ad049e0028cea824b041401f412388a2121a041c123010601b40358a008247020c129806d00ca286c0778cea8217165428540ef8aea0a1414182210411020e04180ef00c628f2041c005010503be0418a1b00d227f41138a29050a17046a08a2a81d70a141418c70819b089406640df850a0a0c10d8600819b07a40d840cb86ee03ba041ca39010601a405e8a0481870e4c07540bd8eda33aa041ca1d00c628e203dc34f051901e627f88ee805b0ecc288401b85aa04e200bc2cf03a50016002838d000a08ec06f4005800a399c00b8a87002e001403c8017000a00b453c8a4d075a006c2e38a7e803700140fa8e5f145a34fc53d8e3114ea0cfc11d824700a22a0c097801b146500b600b8005148200b403cc699141900b600b800500d229e200bc0051cce005c542802d002e00147338e7919e901ce22786b10add01360808b9d1b0e020a016c017000a399c0168be300e601347338005189601a467e402d9cce001400b802d009b1a64591402d9cce001400b8c7b06a233f40348c4b009a0854684824700590136733800500d2312c69f8cff075a08ec0288121025e37e46094017802e346c1cb8d728037006c2b582150199005e34c801700e6013467780051636005c039804d002e01cc6778005188233bc002806919e101ce0398cef1b76397c73987cb03e223ac1f7407387c2048c09382a70eed0136026801700f2001458e810b0b8e01cc5904079802e01ec03c805500a20e5c38b8bc8809b005c002823b00a202cc0c68bc9017a0eb40268c42817b005c11d8051016606345e48d7307c20e6c002810b061e081c10d80c30b8e02f400283cf019615ac66040c3879e33dc67d856b0185013660883ad000a01e402a83e119ee103425c848906d20dd46b8804c8197001406180cb00e707d4039410b80f201541f0805119de13dc0a7838103ea30fa061c33f1886304425c85f8817b042c67b407999de08fc121818503ea1f2c1c080c2805b08ec6ac8cec802f005c03c823b1ab22a7a00bc699017a005c11d8d771615005e05e801700f200b42e3802d079e0834570823b00aa0f845a384bb00aa0f845a3805115c205fc20681f103c212dc5688169024a1c7c3ca402d841a2cdc11d805507c22cd4028812115be05fc1ba81f103c2063c25b844f159d005e73c801700f2001401681358b8e2c82016c01700f208ec028812100aa0f841d6800500d22ee46228df917ea050c09f87cb005a09e200bce79000a2c746218bdb00f2005c678823b000a01541f08cf700a2048467c80fb06ea04d41c2818f881a0d241c18354826b001467c8039026a1bf20bfc0250bda09ca09ac76902fd042e0348c44819701a462340c59092066442840798d3201e205ac0b1083501e600280b500f2170458e4079816a001406280cb1b7634fc05a80051cb6032411f8051024204bc5e683b900f1032e05e8005161102f605e8000818b085463340bd800a01a461740b5800a091c6604079997a37e46004017802e2af400d8aea802f005c00a8bc2800b02d40028d6b19de0e0475d80058d32001473380bd142a285c05a823b00a203147338005017a04d45aa823b00aa0f841cb8b3b00a2285450b80b50ba62d440fa8073030a01e438b40c591d639ca05ec0bd06e202d205ec135000a02f40628b390b7a) (q (ReplayFast.packedGroup 6 0x13c46a7851313e5051e14b82d5028d040e182801d052e0b5414c85ef191206340928103028f031c198412586823972081c30505aa007414c85ef191217c40c682371bb610fc2fa8297013638b46ef809f172205fc24581471c5e11645d581e10a3239741c8839f01c2040c24381ff02fa11ac0c288bb0dc204920bec17d197506162358469116905fe644818d01360a04239809b000a39740a9839d1b4902ce0c680b282fb3b045a08b430b822cca097c063166d0496306812f084620e445f812510c104be46488631076049616785d4820722f4463842311c5038640288030846203200ec2d5060a00741988189042e038451082370afd038616a8305003a0cc40928103025e06b40708bef02a50386182801d175605f407086e70c82190c16a81890662049410b8071025e06b422484c9070e03fc0bf8e5d07221fe4408880b101e16742c885a5153905fe100827482fb0b54182801d0662062410b8071052a0a0470e8e5c81c30c1400e82d50662049408180e10312085c038817d0f62054c30283971cb905f604f8305003a0b541988125020603840be86410c7e062410b8071052a2eac34b86ea82fb39c4126860517a208ec0a9412f9d520cc2092cdef0c623aa2081c12505aa0c1400e83310312085c11b80710afe040c21f412585aa0c1400e8331191228842f7843f053637bc6d2821707260e846d580450476282c511805b147d03fe5058a6901fe28fa081c1031b490076063801c82070e7472e40bb8176040c4ab849312c1040e248848f12b102ee48088ff091a241a047c23f00a101ce035800080df2bfc0328aae803b05b403981fd00a205cc10b8593003a00b6016898d00d61e3a016cafb193e017c5bf401d813e0b5414d85f10bde17d4182817902da05cc03982171c7607f40d48593087e32243138dd50036062405d828900520734065802906d2014401680d50dd613ac22c80e500de26441338ab907fa00740478da7138d03560e68de90a3a33b2065c35f083101ce18282d5053617c42f7843f0c6206241408073001e05fa03eccc104262c22039c16d02e60b5414d83050bde32242f8843f15e20392038c2d5053618c46fb404f8b92332a026c2810f95010e3a4818480730bec12a823105ce1d2c39740158002010c57c804f184a005469f89e0802b010c57c800113c20054646803919160da4026803300862be40278c251a26397c090812f178e03545ff4039809a00a200ac04d0066010c57c804f184a000402f8b7d1cbe2f1c64580cb1922005401c80f517fd0136000804d03de32540278c2514a629440388b7d19d20eda026c04315f200044f0807300020134646837f076a0fca026c35119d601cc000803300862be40278c2514a629441c081f703ca156c6fa805300a20e5c1c4820d03f6092400983ef00fa2f1c5ff804d01ea00546484073809e30946268bc700862be40008033078e040c646807116fa344c5e78121025e102c5ff83eb00e5040e0218af9000227840198001076a12d40198001009e30946268bc7191633ac08180030b963262081c58100862be40658c9106d6013c6128a5314a21acc267868b13aa0c843e88dc3053a274416c832711e232642e38c9503ca00546fa80c902f9032e22384af071501c6021805f15f1010e645804f184a368c648807116fa34fc3b8803317fe12b40218bc707ba0d241b4819c8087043c02140718062013c6128da3192200040388033095e111c1bb80cb071a174c6d88c9500923234153812506e204845e38bff018e040a092c447095e0ebc1ff87130eba1d8c4e0866e8197013c6128da3192204941df8bff1b3e0f745e3407180020ddc3b6804f184a368c6488001071a01c45e384bd0e261d8c6c2804f184a0f9c5ff8db116322c12038c38d009e30946d18c9100020f2c01883af067a051c5ff844d00e21d743b187451b0a0fe425e89ba80e3013c612810f071a360c2c98c5e809f322c0388c91009e2be42218d9717fe2f1c065800080e30004645806316fa01c41b4836b033b3634646407187f201a457c806316fa33ac1df803f01da0b9462f801f09860ea40388599006611343c98bfe807300e464c83e30ae6168201cc03508ae33ac0ce85cb020e0cfc001401599160dac02f8b7d19d60eec1d68015138e1d9c3828039041a0ed42ba8c990b3a172c3458002871704041d6801506d60ffc2cc421f8aea087c53881890b36167428184fd071619a470e860908b60e8a127c6511b1e18842cb418f87c6093c0138029021a063c6bd460780be2e32300cadb00c62a9a2fcc23d1cb10b4e0d482d28bdb183c29d864a8bab16a435d83010c961f4c35045bd929e10cc4b2425183860942126c3950499010e0218cea8adf0b7469d456d88f61a522b5c613094e2c343dd44118aea081a1e8c3d10822360a29bc5f10bfa142a289c5351345118e231864a89e3151c298853b134113b62768c2109e23122276c4ed09de3072288c5531b7d13de2d284b689c712dc263c5a31a9912fe2d4854708c609ca25dc661097316a425bc69d0bd21ebc3ec448986da0f42241c7a30f59118e3c085e8889f1b3418d87590c6510ee3bd8de6884f06f412b81d885a70b4c715436383860d8a190c67d0bd619fa18ec30902e2054a14ec321053a0c7220dc6131bb2129a108c31b1b9e129a107c38d0422) (ReplayFast.packedGroup 6 0x17bc6ea8297001201d41b4801d050205e4191816d02e60cbc1d581dd1c4a1ab407f85fb041a02ec1f38d2f169a2fac5ae8d00801300e400e82d5050203b40808009038e0fd41b88297053601c40d380fb0bde18c419181dd01fd0dc60e380ed003a025c33d872101d205b41c9837087eb04041b041c7820203b401e800900720fd40bc80c70815013616a804d038e09d2205c0ed003603f20d7cab500c62b920d3c2d5089903fe33d80e31bc20a5a004c1f501da01d400e82d5035e18c466581a70aae140414d8009056e17dc32080ff08161a5c37585b9175619ec1c38a0b14be0d9422a440b85aa07d40d78ccb034e18c414d800901fe025c076809f0b920e8e1c8839d090103fe15b80ed013e05e45d583871cba1b9c07f8391073a121a004c2d503ea06bc318829b199613ec0d3810101da027c140800908a639741c88e1d0902121c34181ec80130b540fa81af0c620a6c6658097020203b400e82d5050209d418380c7001106be0808281023a06bc2b08ddf0366060c0c38d9c835f102c080c0ed035e05e41d18101018e006a1d1c387018e0a5a080c01d007201d41b4826d035e0c8c0b6832f0746031c07ec0fd176600660808018874703b41d580e70cf638941cc8393074219ac02b803f0b6e0e8c000800308b3172c58b43a383e60e8a0d7c0ed003a0b540d7839308b203a404b80ce88b3116410c8bf288b306bc1ca8391071e00e41de83f5075b09c416a8281019e350c72e8097034a013c14c8ddf023a17cc2b0818d1d6e149a0d7c0ed013e06bc1d6803f17e6121c1ce81af075a09c40768039013e0b5414082ed08a2033c01f8e5d012e0fd40d2804f023a377c26a84590ac10eb6076809f092a0dc616a80cf01da007416a8281012e00fc07f8370835f03b400e82d50c5a38ac6ea8225012e06bc39080e908ba1a5a0d7c0ed05aa38ac1c381a5075a08940d78dd50c5a09c401c809f05020fd45f9811d090209341ce866708a61a442728459830a36721d6cdd50dce39742dc8bab072e0e746d9830b095213521d4ce970c010dc633d80e902da0dc410143a399762c240808bcc86930e5476240758072007404f83a90c5a189c3188d6b052e026c1a487211b2e0e8c6cb82ed02f20eb41388567000201d461c43ad89820e346ff83e900010e8e176817907ea07d42b34349875235ac14b809b0bde0a0423983ad1ad60a5c04d8097075218c4313862d0bde00e400e809f05020d24192845886932eac22d82710ace08645d5830b06920f9c1d18d0688b70c2c01e834907ce000a1d6c3a90bde0a040bc8459064a135a1d1c005040619ec1fa8459060e0eb41d144598f9600a21d6c25305e20c2c1d685bc889b006c0bc80ce88873a841c643a3800a248c47d82b10745102e1c4827487eb2c4c60480f118710fce725838c87df25b435d897087cf0f8c36586b712c10f8e4b686cf12bd0ede2bb85b6875b0d1c4a8892512aa24d41f486bb09750ea616a8d6b05310e8e0258ab080130e1c00440398a52195c01c400997e603a4004837187321f321a7c51d0ae20f6c0be85b685cf0b9c2a3853112210b9e489853512d5080e184834e83930fd4338860882fb19041858c8880e30b5414d85ef050216e46ce818700e100e60e4820305ce00e41b88275035e0b540d283a31cba05f414d43a38a8e20fa0bec039052a17d410182e706e209d40d7854902fa027c12481790196151c479438b812e062c72e83410a450dc6173820305aa0e240be86310536025c2a385311082013a173c20305ce0e241b8817c87130c1c32181cb19110dc601c82e7040614a416a82810c620a6c04b8371071214d442185c8871323742e443718c863a046a942e7807200741738c8e869f00240a5434986120c8c33d8bf285cf072401c81a5035e089446b8e5d05aa0e342e88003065e033a172c1731c19080e01c801d04050a9e01b8a0a839300e400e81c9040709bc13881a304050a26295853d0a762772059c4e70a7602ca124c2d5019d08fe11d8b6b00d22e7a11dc05b194d08c656e8b1d00c62aa2109cae304032ce40318ab28393343c01c417f8136355a0a3c2d505020a6c2f780c9030e37da06bc29b0bea01fa01cc2d5053217cc2f782970136025c7168ddf199614a400e8281028e32246ce830906160c1c19180e30392083406b80390bf2148201cc20d007a05fc01c89f313ea27dc0fbc6b5000500e60fb85391312260c4d289a70cbe07042d6803883ef273c4fd89a3139227e432f85ad037e00e20bfc00302fe14bc2968913131625dc01b80d1159505fe0bf854313561ad44d6417f92d626a401b819715d1035e16a82990be60a5c04d8ddf199614a40bf80d7004607dc0fdc1fb0a6615144f941fb93b214c44eb41f789da14ac29e84f902ae25e20e4c30b05aa0a642f98ddf199614a40e482710046299c0bf834f0a5615044e1417f9a9605fc29141c986160b5414c85f31bbe332c294817d0a4614840bfc3db182d051e14b82d51996377c00e814702fd06764b5852f1225002600480e2830b072472e414780220e7c0a3826f0415051e0be81cb024b0e7c081c011041502ce421853f11ad007616a8305003a0a5c14c809b0bde17c4644843f031a04940818529028e08dc0bf839707220e741cf8da5040a16e40b68271016607340a981ff0a4905fe0c68e5c82fb))))) (q (q (q (ReplayFast.packedGroup 6 0x1bac19b413b83a2254a05dc043007a002c091809f02520bb400d804f061201c40be82d5019e0c9c09d40b5891602d405d404385aa010c02782b702fa007404f86271bbe0a6c0d2805682530b540218007007a002c091801b009e0c24178807102fa002400e809f02f20cdc35986e903da04a449288f9126624bc495861b029e242471f87b91bca18e4177848b0926168c2d28927125a17ec05a860306be159c290414f85aa001c495809f124a008c02881f7124504a616a809f05e2001c0f6814f1272240c4b4894f12ca05fc094890f0b7a008c4a141f7868e00b2094c65f04fe18dc0de82cf1c7e1ee43a48de50df618e40948de6829f0b5404f82f1000e07b430a81f712de053c48b81bd059e38fc12c8dd0829f0b54003809f004601440a7802c83ef16342d48dd70fb21ebc12f85e483db24f44b8893112a6259c4b686610c3616a434e87d70f7a38fc219891500462522021c03d0016048c00d807102fa002400e81ed03ee07ec48f89211232247435a80430f9218ca0fdc411191e083a0f6c03d0016048c00d8071001200740f641f7991e377a0f6c01505aa07b44958255123507b66478cca82ff184430b896c824705cc701400b82fe002c1de8d97024507763308961125225344ae890d0c2216a474881c78a8e38fa005c1c700e20b54715862d0f1a002c34b86651c3107262d483eb096d071e00d804f061201c40be8009013e071c19b817902e6060c09dc1c9027607464b6842f12bd04ee0c1813b12c207dc4ae413b885e1194482896f028e1ae42488baf027634ba0e4c94d12a6255435c8002838f00f4140804f056e347408b800900e213a4047414f92aa252c1a38968828f2414025892e8247387c14b41178136046201ec04f0612007416a803d07420b9407340fb81f6045c030806518a1045e5d4806d16e1023e000801500da023a01ec2d505ca00f207dcc2b170e018c65540f3989e30a40328b6e81c725744ad8543121900f6038801d009e0c2433d8dfb052d006e0278309003a0b54076801b02f200f433d80ce80ff0a240fd403d813e006c0048179066e1b9c076807f072a0b5400e8071007e00f203fc2d5013e00740048071003605e419b86e7007a01fc1b08007071a0efc2cb407f85aa027c00e800902fa01c400d8179066e1b9c01e834b01c616dc03f40e381da23b203fc01500fe170c606407f80fe170c61e407f81e6170c66f403d81da2fcc1a4803d040e37ec115403d8f8e001c1dd859c803703b4027830900e2007404f82d5003601fc33d803d17e60bb41268dfb1c55025e04b846708d2279a04bc9e308d627b202bc295012e0a0472e818b073a0e7c6d981c8807b013c18480ed00fe002400d8071013e0b546cb803f007a0e3c1c8805701c638ac0d28e5c81c7038c047815702c225ec2358980811f0054000806516d101fe00d824880df01fc0378b328037013c18480710012007406380ed0036023c01f838f0726015c07380c38186038e00a89411725030e00080c301c3019400a40c396be03dc5b2408f81da102c07180e7001a0e84105407f9726017400a4075871e0e4c252404f80120b54027407180120b54183804f866232242f7804d818e0a6a01cc16d0612053a004c08f072a007416a80e10186146403f801d018601c406b82d5011e0e3c03a82810bde1f34027804d0c5a189c2fa839300120da401c8023022e17ec07d817d1b3a0f9c0ee41178942129420c830b03a1035e16a809701ad03861e68298809f05b4101404d81c20c94047839105aa01d40bc80cf012e013c011838f022e09d402683890c8a04746e6411781c2023c1c882d502f2033c04b8e5d003a0a040d282990bde045a070c08f07220b5403a8179019e00140118395071e0da401c84d71b2e07b41d6812f0201023e16a80e1053217bc03f8097003a0a0404781179b3a03ee11b818d198e082a047c5b905aa038414c85f5013e38b46ef80c3007e002403a8369007203ec0478047038e045c0a38323004608346a18b9103ba135409184d6841b341c1588b52828f051c03f41dd8176105c5a681f31a01071e03f830b028f031c5d541178d8e0fba047c0fb00ea16e416a80e1053217cc2fa85ef199638b46ef80c3007e00241b480390502023c0be8c89064600140118101022e350c38d83e709aa2e441ef8eb7074212a2047c5b90566023c5d58179022e1b1c1f14117974607cc55b40fb8b720b5407082990bde38b46ef8ccb00fe030c0048253003a203449d890512ca25b407d82fd125e012c08b81470376061411a85a712d5051e00480c300fe03846ef82d519962594716896d022e16e4482804b003a24ec17e825302fa25bc2d48232822f203439887350f461f6c34f8dd712d625bc0c2817c81f7025c13683070099038616a809f0012030c03f829501c2200c6d988050846107c4068215100d03860c48e5c80ff01c416a829b0bea01fc31886270bde01d406182970012027c1408023019e0c8c0a380c904da06946d480cb01c2004a061c07102e6026c08c8117052e0ef447b407180ea007407d8023038e37bc04d8631052e088c47b80711bc2030a0e3c03f070e0e4c387829681f7007407d8097013619ec0b68005040503ee16a80fb019d04be07f8ecf025d04060028ab105622e8207fcb711d9e2b8207dc2d5053618c431385f10bea) (q (ReplayFast.packedGroup 6 0xa16634876e84c315346ae40bf8dee02fa12dc30704de0ce212cc58f0719095e0ad804b16d9037e14680df1a91035e16180d684ab1b34132831a849b057c14e42498b2a393a123c47d0a1908fe12d82f5063d08ce0b98e0e842b0b641388330841f0b6c015420d860e09b41984207859a0c7c6e785ec8407169c34f84830bd107ee1f5800083ef37441e441ed858a38ca060c0c10011072e2d881cb0b6d077e60b850680270c3c2918345002500e6057803881cf070c07340f5800203d40eb800500be2d920ebc06b0029074660083650719072605783171abd06e61988e0f1ba5069e1cf8011034b0c14183820a83470b1c20d419d8c5610020c5c1fd0ce1061634086871c3905fe316829a8137026c14b41538612054a0bec00118ce0ddc3868c6b097a05f460d8519021e04140bf8bc082fb05f4000417f87ba2fea0bec69900c62de20a7c1f5028f086471b413b8d2a0dd44f34129844e0e32091c6df0d55045e0dc81170f6d03de675800a81e70b7432940eb87520002073c3131cc5038e312802e81bf1e2c39e40d78c3a066460181d6819f009c01481e50191030e23b8400816b294414282830186086405a40c394a2037c52e83b1000a033c1b280c2819f294406f80cf0762170450740cf94a203ac53640c381060ecc02d8a24817705c402940b59ac2134a04fc72b0f8638fa04bc281050e35f203fc127131d010e07780008037010c00d407580c62a92038c6711c3901be1c8859d0a1501665d68ab700d22dd2028cacd163e03dc55e4043808628ec0358a44809f065c637404d99d61ed2021c06700d2295a01ec1f3047d00762d58b208037280c503806d1421002e034806b00be2d9a004c2d50012002c15983310036031c0ef829680370b54004800b05660cc402182d50012002c1598331007a013c00d8009003a0144026898a80a30b54004800b05660cc40bc801d00a210bc4c340518012013200dc04f05aa002400582b3066205e400d83330d6605b4028846b0c2e197c33c87cf0f921ef43a480c7053618c402b8059085e25d4721897e80b3002400a82d500160acc198816d04ce25da02bc2fd05d1014613f804f05aa002400582b306661acc198816d02f206ec02889f1133e23444c086370c220b3c17e8057030a27bc29c8e3f0f721f043cf86fb0e5202b44f58059053206440eb40598bea18c420c89ed06a2145a02bc2cf05aa0a5c14d81910c6227b42a18e430f821ca40eb40518036013c00482d500160acc19880c7003a002416a800b05660cc40b6817302f2027c176829700a2102c6cd8ceb0185014623380e707320e4c029803f00dd013e004809f009e01344cb404f85aa002400582b3066205cc0bc809f05da006c19986b302da0074027899313ca25ec4e5860d05fa034432f8de7002a1d343a782610f7a1f444dc8e430cf2001c04b404f80360b54004800b05660ccc359833102e605b400e809f08d2013c4be89cd05fa034432f8de7180a1d3c33d87d10536182c33c404f803611a416a800900160acc19986b3066205b400e809f0c1a013c2348050809f25cc4c282fd01a2197c21d867880370b54004800b05660cc40b9809f0036242c026c2670029006e16a800900160acc198817302f2027c027867305da013400d83330d6605fc02b81bb12ba24340e38267059e374202bc465085e244c028c3eb04ce32a2027c04d05aa002400582b3066205cc0bc809f00a238ac6ea8187009e3972028c09f0275013e4018807085e2032026c2d50012002c1598331007b189c026401b8a52195c00d82d50012002c159833102e605b40bc809f00ae0e24028803d0087031c6ea403d81c60bb403880590175006e16a800900160acc19886310099002e02185290cae010c01e800b0246035c00d8009009e14a416a81f9004606b40d1807500fe1504406801280ff202400940759002004a02cc54312ce24ac481894f08ca012c02c407192a225b449781471226119402cc2571709015e02b819d12c9015e02b890f0a5a244202bc5390a86258a027c043007a002c091801b00e20b54027863100b2332a027c01b007a002c091804305ce14a40388009003a0b5402782990be61484291834f0f89013e00d803d0016048c021854905ce14a4027830900e205f416a80570536069c2f985210a460f6c1af85b7074212a40678179064e1314071405780ea010c294803d01ae013c15b807102fa007404f82950502015c0c58011061e141c123835d076d01d600d803d0016048c02182d51c563754038862d00b201d429481a300460e2c03f4075803600f4005812300860b547158dd505ce14a40c4838a80b314a40d682e71b421374290834f1b81010e16a80430c5a0164372865480b3002402181a5007a002c091801b009e0c2415b807102fa00741408129029e347435982d51c5618b404f805900a20bc407d81ef1a8607440e480f300ea105c20c85ff0c060fc435484810a4e1a5c280856080b302d402c838501f507762d4847083a324dc0ee89608393056c21788fc829f0024021814f1ba906960bc86e7066d04a600d803d0016048c0218dd50012257409486b3029f031c19b41298036013c01e800b024605f44b7801d12761984038892f00860bc40e482d51c56323c497809f05a6095c48980bb885e242a021c04302fa04a400480bb018e) (ReplayFast.packedGroup 6 0x30605084048167000c1ce839109ce02cc0bb80c10616044412084cb0ade0fb41f742418222139c059817703c7087c34a83f3101d044627380b302e205dc007839d01ca03041858391007e05e4001811106660b44050834f0032132c1f6411189ce02cc0bb800f073a05c407280c11c920e7c008820b09ce02cc0bb800f073a05c407280c11c920e7c008826d0411030627380b3043e000c0bb8391007e02ec1cf8397099e16dc11e802c81670304059821f0006090426740c189ce03040b9821f00060fc434a811108fa37540f188cf0fd610dc45a41e38d9e22043f781e3117502ce273821f052a0b741c880c102e60e7400780b31bbe050c23f80a507e6220c46887f1117a078e1f5808917b502ce4cc80b303d61392060c4e7043e000c1cf8397001e078c267877509d20a0416880c10146161c70e82bf0cc6050c1f842bf8006087c26784e905a20afa274c003043e133c0f184e7001e028405384e905b618ac3488663057f135c15f833283c70e740f1821f07221a5424084eb8c560d0c20242bf872e305a120c39709ae0b7460b833283c7139c059821f00060e741c8801107e218fc16e803f09d6133c670812d09ae0afc19981e3048237a21a7c34f09d70e741c884850032203c365880689d3000c00780a1014e05e407183f089cf0e7c00884e7040a0cdc137830701a5139e19b80b30a5209c41fa82190461139600882dd1d710d86008862906c113760088e5489af0e7c1cb83071d69133e26785d70b7e33f2267ccfb0b963422264c58d10a113161c8803e89870c1c10244bb8d8e2152118c02906d200f411844b7873e004410244ad89321d0a1a7c0bb005902ce001821f016617442eb8cf88167340c2ee8cfa80a302cc1a7401980320142110c34119d902ee1cb80ba843f0884133821e8907236c35d88d688ab220435d8884889b0eb4001429f8332319a015c02f0aae00aa0edc0d1180107560ed829f03a903160628195032e21f2205c8a300060d0c1a083ad0a961b2c35b889f113622941a9841711310b4e44a85570759087e10f8c8a851f377c441425d88462302110c22104ba188431f839f07220d141a18397001e35d40c18ddd054a0b843ef86851066100441c80a501122f3212ec48304420974226840b0b02000c1cf8391068a0d0425684551aaa166c2b0855f05a61b441a188d711ba220436a84d90582187446784f50f3a1be41478081096e22ec3158477080d12de04480230fdd11560018455076d12b622a8003076e08842ca844d09fe0e7c1a28011068636d4104448388aa20dc1108003090612841db448388aa088441b825d00060c541f6848309422282241c3430d9e226c24b88990846225c061c62b0185088610f848304422c240398c8a84bb115412e883700060e7c0088d2b041612b417586d1108512b600186cd10890bae31f839f07220d141cb86690d0a3b3212ec44d073e0d1400883971a56082c12e863f0ab212a434686691d9909761cf8011041611542268003068a0d0c12e88a1076e39243a18db505d6125431586cf112e226c24b845a84bb113422a84ad043e097464544ad873e00441058003072e2174361886f1c920bac2da86d10aa621aa254c39f072215642cb44a185c235d2239c26910b90c666458319185d115610f839f002211cc16c8454892b0e7c1c883970b6a153c2cb4483873e0e442ce4125860a0492239c21f1c72069a236c6bb08cb38a4421445d8846225a22dc4231131115674284530665069e0d3833288a70c14105444d881632fa21dc3450682227c6df883688370d141a088d51b7e20fa20bc4970829104646e853b11a9102e001821f0bbe177464f43cd8c82198c70e434b81122f0a127c6230a11087e12980b50722000c1e6824f043613841a58397043d0d2e53f85c5150d0b9646e86bb11c10aa643586c710d9093e1e6839f07220e5c1a08775049e0aa453e834b05ca102c7654385873e0e442ce826d0759093e1cf8391049d04561c883450686335c284811485530e5c70a8341079a094c05a8397073e1dd4154834b08160b921a5c3911b290aa600183cd04a602d41cf8391068a0e5c1a0859d0b2e0eb41c282e50a460c2c154834b0669102e1cf8391068a0e5c34286631b950f36001839f072e0f3453c87750b962a1a09fc39f073a0b7409f833487eb0e5c136805487e30f9c46786c711a10f361cf8391079a3b2a1f7c80f0d8e20321f3c6cb0d9e238a1e6c253016a0f321f1c87b0d8a22121eec8590d7621521e6c3cd073e004410d8208876f0edc36186d111c90f361c883430cd213446ca43bf8d861b3447343b7914a1aec45043ad8756228c36388a087571b4436688e287431b4446743999712014a1c5c4f710a5096e16c825a871314c429a8842870b0e7c1cb85b511ba09ac2a3884086e3071429343618c5a06d21afc227066d0d7623c809d08050d3e41f854711ad0d2e1cb839f0eea0d141a08ced061a36fc2da826b09c10d261c884d2862f22d445d831386860d0421e84290fce2e4445942fd8c521412176c423086e1fa2174c5dd0005006600c8bb517b90b9e1d7846c85cb072c6d085b081e71b94079429b81de2a2214bcddf0149032e28482250a0902c605880ca81cf0b7c07342958cc6188436b8690851b0c0412f84b885130b1c2f641ed811207b2143cdc703b5))) (q (ReplayFast.packedGroup 6 0xac34d83be805700ac16988e700060d141a1834101c61e1c311854b108a36d446f814d059209940df88910c7614d41fd802f04fe0bcc46387f101560682071c2d30032000c46c814d011222f430d8347115e35e420485290aa221140c188df059209940df888309b206640e9828b08fe1c8a044c343001e038c312814301120b5c06040b39162236c1a388be81130d0c23c834e80570eac00140198006022407a83bf005603b400c80f503b607ac08880b3043e000c4518873198219d45ee808501161f94071889683c7092c20b40f583c6006431081db0c7e00ac076839d0722003c69d803f054a387433480e9179a03d458441db8222006401580ed001e029c07180a08113022400c802b01da087c1ce83910c42198c1e6868f054a34ea044c019005603b410f839d0722076c071848707e600ac0768111001e00640ed80e3014e0e441ce8487110622f40458bdd08ce2344022808883b7076c01580ed0032044400780a1055607ae1ce83910686121c312840483b700ac0768111001e02843f88883010a2f320a6c6cd086504460c1801881e3399c0a64087853e391a00cc00300320d2a022c39d001e03a425680e4803300ac076821f00060e74007808702220a0431681eb01d20f3402280f10d7e0a7c0ed8019063211dc3f98437117d076e07684c481e30a0431683cd0166087c00188a50d7a226c34a8d2508ee1f9421b8896808b087c0f5802b0166000c34a82810c5a0f3400780ed073a03a402288a5110e1af444d84770146226c0768391007e300458480d101e2206c0b78c2e808b0a0431683cd001e03b41ce80e907221afc14f889308ee028c16a8c0103b60a64022882c822300ac07680b30006003c1a08111014e02842bc83e308ee1b4444c842911350f8e01580ed001e029c1a9c62b06861002088c0b306a621cc0888403112e0e8621b84230fca36cc44c41118006087c059802b07c60e8445286bd113611dc08843e395020eb62ec80b48743198c3208e1d0c560446088889686a7000c1a186bf06a618ac202435386a6078a044c0ed072202221a9c02b01da0e741c88481179a03b41ce800f06a6358c0728e490742076c438808b11110e8640c808b103d0d4e45f808b1109021e01580ed0166000c00788a106a6078c23b88bb010e2204053811181162f32043c003005602cc450835308ee22ec10f81eb02220c643f7808717990c663168d24822303b40078111014507ae3168df282230b54316835301da0e741c8800f01d2223c14c8c0101a220a4022c16f063230bc02280f11611022601f8018805702cc0018111011200ac0f583ad08f60d4c00186d100550d4e36a88ce83d700ac0448111043e000c0f5847b052a092e36a86c311a507ae125802b00061b340f5424b8496377c125802b0112044410f800307de11ec3168dc9053d092e059800304960eb4125802b01120444001847b057f1b541d0429f853e234c35f88ce853f1b4c36288e48497092c14f8111011211ec015800309421b5441e429f84960444044847b057e00ac10f8003052a0a7c1f1424b857e0d4c441824b115e00ac04481110006133c23c88bd077e0fec21088c6899f000c219c6d511a1092e12584091089092e01582c1043e000c0cc8c79086631bc2a888df04ca16fc12544338ba2000a205c1cf00510d4e01582d38d9a000a15fc02b01120444059821f00060d4c1d682bf05a50d4e1a2847b06a63a4c46586d311ad0d4e15f88cb0d8a0a5446d42d38d9a2362015c0b3043e000c1a2802b06a6142c19d82bf0c5218bc16988a10866225a1a9c0b3113a00ac04481110166087c0018341099e228c1d6858d19e631e41a988370332377c43943538166000c1a9899c80571394059802b113a228c10f800306820eb436586b70b1a226c4528cf307f6226427381830815139e0088dea89cb022408880b3043e000c267c47b11361b0436788a5052a228221ac42f114100ae04481110166087c001802b08f618a4348889b0cc6105e36088a4805702cc10f8003068a00ac1d64089811202cc15581e311450d4e2a9855d113e225436586b706a6226c45283fb1131102e001801108160b4c44a855d0369102e008840b06a606d42a9889e8113087c1f9808887f70d0c1a084168113078c04483ef80060d2e05983ac852f0d140ca819711062364318850a8113078c0f58ddf03d6220c16083ef05c2195410f82bf11b2003c31288bd07f61fc41a5829701122f842778bdf0aba10d445743fb8c4a22f41a18341172210244638421115d0fbe441821f057e236430e800306860d04422819918f231dc1f782e301c622f432c8b91118e10841fd88af0522154439b88df08ff1e7c2df87a687df0d0c1a5834f8c4a10021a5c7f1001e22f414b834a857f0d1415f41eb843e0d140f5802b8f0e188c015850483d7004446c8183110606d41708143081222f445781eb086a1fc20f5c409115e1874160819100060d0c1a0899503d6154c5c888df118e037c1a985d919390afe311850a83c7087c34a41118222078a155c21f07e509060ac804b16d1044605987ff00060444368880c822302cc3ff8111043e000c12088070d8a0a54408424181661ffc08889c50fba11dc401839d07220d0c1a08d3b0556106421288048223000c1ce83910686003c40784870d92203407181830c4a) (q (ReplayFast.packedGroup 6 0x32c02788d9108a0e7c1c8839701ea215c020859f032e163c63c8af31ae63b0207ac0cb009e236400b88e3108a03d40cc828e81eb032c02788d9002e238c4228029051e094c07887230e4a1c9c3cf87790eae187412983450686154446f869f1a921e9c43685bf0b4a09b400188e7114619346da8797112103c629481d48197013c06d40bf860212e2037c397045a169c02a8d051d822d42027c01711c60e7c1c883450c46013c06580578b3a1412027c04f002e238c2ab8d68809f005c4718623068a14242ab8028802f211412982cf009e005c359805710da06f413c82750a8e0cac00388831ba209ca02bc017108a0b3c3238253068a0d042a3805704da1bb46aa88df037e374442285470d660b3c32584a70c22220c45e81110049015e4228547002e1acc02782cf04a60e7c1c8834510ae167407a805700de182c1434057802e21141c8839f0b3a215c07a85470d660b3c1298cd700ae22f4308828680af04443db4017809e21143238253068a0d0c1a08003005602a405a88a311ce190418580bf04da35541f8838510ae237c2a381bf01ea005c39187490306335c318840f0c1236d440780450cb6224402b882b02e212640788b8883070e7c1a2853700de128c31788c7084622f207ac191052d02fe43680a911ce02fc188889105f609fc01588a306161abc42281bd00060b3c31b864707e22e2424b85471056231c05680f50545013e1cf8011009e060c05f80a911ce0c441054183908a013c43681bd11b2150c0c1404f908a23642a1864704a60d141a0804f0d66390c3e087af034206ec0df88df0a4e35542d186ed0bca09b42c788568343236442286470a86013c0c1c6b31c861f0439482cf04a60762027c8d9108a0d140088341005602a445188e704da35542b088570366013a04bc0971d8501c6185807082df12ac0f1414d885e0c4a0a1c2df039101fe03f80b4827f1b9c2b640f38c4203ca072c30b096100be339802e81ab0ebc2cc40d3842e079a066c0cd061902fe01788450056228c2d1839f072200441cb8341017e16042ce859704da21b42da854b11c60b3c2a380d307d222bc06a876481a7094c2f387ad0e4e109a05fc0bf005e08f4436802b114602a4473801904ea034c10c8e671d822ab4025882b02e2126426a40d3805e08f44368e67017e00ac45180a911ce006418580030bae3b0407284c502ee034a072cab30402012c57180df82e220aa05fc23d000600bc46883e7073e0e5c2da80d107220d042a58597017d03461a283410a2102fe01783eb0682152c46c88450a7e02fc2a88028817f00640088dbd1a4e06d4753402f8006034401783f0810b066446d402f80061b1c072839f07223b2c1c884d3003204fc1cb80551d82034400182a90152037c042839f068a0d0401785290ba217145598b55009616d4414852309320ae418e402f817e0da400c813f072e015476080d1000600bc1cf81030b7e16342eb88d7167616d42a68b12827f034400180a901be02fc1b48085005e00641c88345072e0d046aa88dd01ca09bc1368385071212ec02085910206399c1cc4123872e0b6c49f410383e6084a05fc0d1010a00bc054800301be0c2c05f833905b2083a072c085005e0cda05fc0d1017e22b4042801900060e7c1c883410816210c13884bb0b3a16440fa837a81bf1b1c47240d181a2022404282dd0c7e00bc0548019068a0d0409f8335055e0acc18584d71c3a060c293860b0c4602cc20480de818b031441f8833033620ba06fc84711c2236c442858d0586066406f40d1810a0b740178003015203441858334817306f40df8868810b00ac0018085089a00ac05c88730c32000c07288951af210242ab85290aa220dc44e889f058606640df858d09b20a2c2e6851481cb00ac05488a507f622640448421112d02e60c1844c81170fec22d402f8056000c05c802f010b1b2c44d402f815200ac05c88a5010a0fec44c802f0112225c0ba80e4805f02e401580850112225c05488a507f6226400c839d07220e5c00787ff090e11ac0818183005e26540b78873014e188c2948053007e022c44e8b6315820d1c02e81f31795040e44b80e5884a1f9205cc08501520e741c88103011205dc2438177001e05e40518391007e0e740b880e50c7e03f4408830b13320fec12980b9016a39ea081c0a9073a0d0c1cb834102060ad4185830911a620b4252841d07362322081c103010a0b741994103800602a40688323010a0b7408184db0245040e1cf84dd04da040c00180a901a20e74008800f1c921d0c18881331caa0394138870a81a31b2c46940bf8d8e000a042c0030d8e0212055c45f080d0216054802b11422394185808505a20ccc01588a1000602ac01588a101522394001880d098a0fc40b880bb008a20a4724888f01a22d94565804b03a20e1415440ab82ee0fc2042c00300562284440808507e102a600180ab01c502160aa817102f205dc41487ef101a02a416280851c6602fc39f4071873e0e7415b830500e104461a1879a81eb1ca421340e38d761adc47140ab8032000c05580e3011204440c181431106187c6c8824311b20d1c07a88ae82871adc00140f58812154407a41118d6e22f207ac01900061adc46c8883108a237c16181990b4a1e9c3d083fd0e720a42071c6b70d822342055c02b00061adc451402b8006) (ReplayFast.packedGroup 6 0x15416c81db04be083c2d381c91716012c0f58828841f097c47085a91716012c41381eb82e20cc20e4c25f0b4e14c46598b8b0ab6012c65783e900c620740b88c2c807b156401e418b802e0e7c1a283970682062c01781c90dc21b7c0f585b5038a148c2aa854f092a0804107825f10ca21ac21c885e841f32b42c688a9119610e446b420187d20fac45341f780c2017456f41eb831600bc0e486e103d607ec43241eb83b60b640f3c39700aa005c1c8825f03c623342d38caf1716017c031804b160e30b4411816b007d078e12f839d07220fac6578b830b4e012c41383cf090a202c2348ca883b70d141a0837083a307140e6c5550a4507260d0817483670db464f41a184be11ca0c5c86d04be05d600b801482a7226c43282411045053618b814d086e10c4467414d8fd605343f7412f82a61fa409787e682a7054c097842b1169054e4608431116505260a98149118210f446241538fd61fbc21487e8816f0e741a183970682105420c80b709490526216842b119d04be212841f0fd5048e1c88233007d040e2d684708197032c0b181651135032e3f281670fd502a664f84f3195900ae015802f1145015e01780a911cd00f61cf8391068a032c31181ab00ad005e00b803d06820d142948dbf03d2073c0918e7f0205048e29485330a8a14f446e80cb0835040e29488ab0a6214ac45680cb115100f600b81f5007903fe6e1831a813709c4137820480df0fa4231403d873e0e4401e859701fe01bc10c809a80df0e5c1cf8341068a005c6df80ff04d616d401e83910b2e040c46a8867043201ba081c341068a005c6df83910b1a237c43685a71a0a01bc47b8ea681ff00f41cf83910b2e010404d80bf817e132442b40bf8b22163c46c409b969e00147608d02809f04bc07f8ba900d22ac201ec017013600f40d5804e807b0e7c1c8859d0079026e0fa8016807b07a419d4017804a005c01780bf065e088429486b304a60e741a28343072e36cc01e863f0dd21b7c326849f016a048c304865b01ae026c46988c1104602e624980328137026c05c40d7815e054a05cc3910682208441683eb091a0a3467b8d0d102e0db40f9826d00822cd204dc15b07d6313c248848f119100f605f8017005e088401e86eb0c82094c05a8123065e0cac04d85290292233c1f58103017221ac0ba8257105215f40578029010200242a6888101ae235a0bac86b07d6094c05a832f073e00441cb85b511ba07342d38d9d18aa02bc0ad88288173005c01780bf065e0884294839f07220d141a0826d1aaa01042ce80b910a9040e04d81bd037e040c435414984a6005c1108529005e026c6d9803d0dd602fc32080b5024607240de81bf0206219421488628207005c01780bf065e0884294839f07220d141a0826d1aaa01042ce885301731594118859106d2040a01ec017017e0014017832f064a0cac1c8803d0afa02bc0a5814901d500f600b8221013602fc01786e11b6614a43598253007a0ae40dd8009039223144728829110218f432e80ad0606124c13e82c30de900f600b8221013602fc002802f065e14a40148369007a1b84129839f07220e5c1a48231017209b42ce810302ea16442c685c10342214205cc39f068a0e5c1a085b70316149c05c81b3039206bc43585a711b9072616781f6836700bc35985e9036621bc0dac5a711c106ce01786b30cba0a342d2886883171eb43d587bd1bca0f244358dd711c905d6294802f0d6616442c6881510b22144181865d0a9a0e2a088c1910b02142a07ac63f117502fe05f8221002e00bc1a0834504f21bb46aa827b013614a4129817503fa0b24088875701ea062c0fb888e81eb0b2407a418b85920a8412a41759142227c16783c9037e3742088c7bd0e4e0f240ec81bf11b903d61798254817f094c00b802f044209ec13c80bf0dba18fc05a834506861934304839f073a062a05fc345002e00bc110864d06861bbc6da809b04a600041f483eb114e226c445855705920bcc22788ca8137001401280f5013605d405f822701d502fe04d8017044203d40148025000202fc0d9409b802e00bc110809b04f220dc13d80250a521acc12987f702be0a743ab87550e761ef43bf81111072185c235867903fa20d2088c02f0d66044441982c11c66129c040884303d6100a0d9c02f004a36cc41d817506ba06cc41c86dd0846210a05fcdb310760e4401f835d10720e342c68423107e155c421409b81ea00a41b48221004a001400b802f0a521acc19786e90dc2210c423865d017e026c11881b302060a342c8883104da20ba04dc02f0d660e4447b803f0082026c13688331062129c3e98dd683670014294802906d200f41cf83970462040c2c685c1107e068672981ae817f005c07a802f0dc2211c32e8005044214a40148369065e00f43598253073e0e441cb82270b2e16742a6826d108216c441885a5035e02fa07ac025044200a46d9883b04a602d400b839f072220f41f580f50366165c2ab81a083670fac6d9883b032e06862148842832f00bc1cf83970dbe155c2a88847107e21042d885a50307163469640f5805e0e7c1c8834506860d043798e9b0dde19342ab86090b2e20fc352858d1a42103468840cb868a093a027c21b0675005e422804f11b2032c07a80170a7e31ba00bc0f5009e236400b88e3108a066432b888281eb)))) (q (q (ReplayFast.packedGroup 6 0x6e00380030dca1b6c1a0801b065a33b41a083450026147c001802f007201340388cab07c2349a038c3d507a632c2026c0070b02013414d8184809b0aec52c8a8b03f201ac6cd8a12805f001c1a286290a0a02fc28485950d0205a40c2802f144e287c503805f14ad00be1cf8011072e15cc2c4401b86820d1400386db0026147c3728343005e034401c82d90c52141405f85090d02006c66882af066100be1cb80fb021a06e2015c2cf037e14e404f81d8800f001c0ba40178b4a1a72003c01700560e7c1c8807b05a2099c131882f000e165c41f80a90719005e01581750316039c01786b301be14a40388183094e1eec3bf873900f6005c1a281a302a202040c8818f04ce038c02687df03da20e4055838d0172162c41f40ab805e1acc1cf8391068616042cb84ff01560c820c7c18b005e1acc0a8819104c6099c071882f045616040fe856b0cbe20d20c5c2671065060e133884282e333ac5c541038a9a00a2078c1791ad9039e01582671089038e133825f1061037e1a0802b19d903461c488410a8e237205fc3450a12366c28240b9815206642c68882815316344224013873e0e5c00783410396004c2d8407b84ce09a441b407180560e7c1c8834100520e042ab80710b2e05d4017826704d220dc374819707d620f2038c02b108a220c46c8267058618740cc807b01e1015e6df8038809b0c1c091402b8056005c00a803d8bb60002015c01700560e7c1c8838d0b2e00f4026804300ae00bc37680a900e20c54017839701723314351855b04a21c6402940b986860d0426883810e210136038802b005e015c0e18017073e0e441a28343072e0b6418381f901720ec4026803f0082048c1e78331004e014c6d18d9f02ee15742ad85830806335437587750d4618d205cc0570386005c16c81f9060e00ac017839f073a0e441a1800f0b2e167425484ff0ab6009c0918331046631340bc81fd01d20cfc07e84051b66201c1b7880480e30e441cf8071035616740208017009902a631f86410dd901c61cf83910b2e005c6758d6f0f6900e6208852b0a62235a015c05700e2005c0158269114600e44cc88e305b2008c3f880171d0a1b8421e88d08073015c015826911460c1c1cb839f00721dd40e18017115e0fa40548397004e048c05c89df141e014c03380e28173009c1a0818f019207dc5d240a9872e0c1c1cf8775015101c602b802b04d2228c18382d904c6215c1cb839f00721dd42d181c3002e0d141a088e70b62148c06880b90a52153c45788d907d201c4054ca77004e063c091802c80e3238c1a388bd03fa2244038888303521112015c03900ae070c00b839f07220d141cb8341005616c429180b90a9e22bc2cb88d907d202a46b48c608057005c1a0802b115e0fa40d98ca480570d041a280571aaa237c00b80b5072e0e7c01c87750b460e4473f85290ab615742cb88d911c6183c01586b301ce228c37088d107d632b40548463017e318416380de81cf0b342f687b90f3e112c150820702c605643f880e7105500ae18a800307e20fec01540b9868a0d040e6402b8386003c015825b05b205e40b887148073015c00b839f07220d141a08d4d11be00e42d288e7062a094405c859719d502e61cb801700ae0d141a08d4d11be00e42d288e7062a09440298641038602e42e6826304d2000c42b88a303560b641e786e103f2203c468855b02c21c6401380e382da0eca05cc397002e015c1a283411a9a237c01c85a511ce0c5412880530c8200f44718531017222bc2ad8380817302d41a083690e32328201cc057068a0d046a688df002e02e401e88e30a6200e4659855b115e0fa465740398172015c0e18017073a0e5c007826304d2215c45181fd03560b642c181f900a6156c1e788af004e03a41f4803915262a4447440b980ae070c00b839f0722165c05c8269114633ac2c140df8352220a05cc057068a0d046a688df11b214ac1cf83910b2e005c6518cb5196613cc0f78c6480e3038c17f86611d22129a02bc017073e0e5c0c585b703b6015c3598071007a02e443688df11b2239c12f85a90a56080c65983e90aba22ba05cc39f072201c401e859705c20e5c0c585b703b6005c05c81a101be2384437810311b5037e00b8397073e062c2db81db00e200f41c8859705c202e40d080df0b5232d42c68caf07d20f4c2ae88a881bf21a443385a5039102e61cf83910b2e015c1cb85b700aa005c37480b903ce219443488670b4a0fac0c140b9872e0e7c2db88d303c621ba038c18b00ae0e5c1cf85b703b6015400b83910dda1bac038859701be02e4470886f11b6097c081c5a7039102e6359839700aa040c4348867017216942c68bb1196a018462e41038cba040c46a825f0b5207262c68cb48207040c3eb87a30b5a097c34f8b8b11ae012c2988825051a05c40318c2c81bf015c3598397073e16dc43688df11b2239c12f85a50a56080c5c580630096037c6164071872e0e7c0c585b703b6015400b86eb00e221b446f81c911c501c60c586eb0d660e5c1cf85b703b6015400b81eb055e0bc403883090c62083c10988e103922392109c1db0426209c12f85a900962e2a109c65d02061f64399825f1aa1083e437886b10d2216c2d282ef0a621f4c25341eb85b207ac437833101730d0c1a084cd02e2105440b80b910c507ae1cb839f0b6e) (q (ReplayFast.packedGroup 6 0x1b3c45f88bb008b18841e640238722004c01f8009000e003c011802f117e200c18580e507da011404d8e67014e03f426580ea805f001c015c3430185008e00186bb000e008c0158694804700240038477004500ae12980b50012001c1cf8391068a0e5c015847701ea1a12015c253016a0e44009803f0012001c1ce800f005622ec40189c505d6028c07480fc80570d4c0034013800e0d0c007802f0172094c01580b5010a11ec09f801306be03442078bab033a0292042c0b904a600ac05a8085005e001c00488b508fa020434a835f01a2037a015c085000e00241a1802a81730214017800700120d0c19b802b8dce00ac45a4085805e001c05c80bf0176021419b86db0fe621640b2826307d6309a042c253016a033c04280bb017e00bc00386db030a1fcc0b283eb14890216003802f010a094c05a80cf01a202fc06fcdd3066903461cf839d07220d141cb82b7060a0c24342811a819f02ec003800901a2033c192830b0d2a11f445f40d1817e374a067c0bb005e001c0048343066a1b6c01588be8177001c1a1802b001202e40178007073e00441f580bb01ba082205fc0b9095600bc0038009010202fc1cf801109862eaa05cc02f000e002405c80cf05b61e3410680d10d661b6c372808107d6038c06f88be8103027404040df907221dc43084bf117503460678007005e0214004839d0b722eac182830b023611f445f83eb0175033e017802501730b6410a820d0249021600383430172365c0ce84ab000e002404240bb8d3612ac1ce8397017502e62558009000e0204042c085017202fe37283168177207c252815b0922313a05cc6c1000502160178007001222fc36d800306be1b3c14a88ba805f00bc00340818c56006a017c17302ee0d0c714814d005718ac23e8400804738a445d401b868611f42034009800e38a40044013800e1b9c0bb847b027e0d7c08f4009802614a400d8267000e008c37380b5010a00ac004888105860204058802f0fdd02c60d8873d0e520752040c34506820acc178830709ae0c24185886b0a4e20a40de808100961cb40e940098036001c01181cf07ee026c15a80090049026e6ea86e7001e103c6c48179014500ae00380230dce000c35d86e700560c2c259802f05d902163738003068a0644716809b010a18a428583cd0b2a11540ca83dc813706441a288810332065446b88550c52042a009c01b04ce001c01186e7016a000c0798013032238b404d8629010a22040cc88d6810b064471686e700061aec04284b30162066421188c28163108c43c4085810a115204dc191068a0f3428484550332120a009c0070036073c13380230dce02d407980a90006026c00940a9868a0d0c06880510c86027c3148db68027001c373846101e602d4001839118de0d841e688e50026027c17285a5196623dc5a88007079a004c54d86e700320e5c75881f31a7a043405d83f51b12045204dc1cf0a8e1aec6378361079a00ae21b87f3084636cc46440238036099c00380b500e2008c2a382cf0c22026c0548287000e006c13380b500e2008c04d80b1013e02a43088345032238b46398267005623540cc887e8163008c217801b004618440038267016a01c404d80a9038e1f043d787290f7237941678547039e0d1446980b1017202fc06788cd037e16940e981110bc9033e1a283430682190c1308d4d0c120804432865b051902fe1cf83970b4616c42f4854d040102e61a28343068204742b086090cb619a40ee888b10ca0bfc71e8d4c8163006c0118611000e099c05a8071013602a416785470c5218b4465887b0157066414340a98d761b3c469409b8a8e073c1fb83430db60f3400180190c5218b41b086cf119621ec1a38199114e31bc2b0814d084602c4460402380e2006c13380b5039e001c46783eb00461b6c07283cd0c5218b41b0805111ae22040cc8c6f18c216bc733886b16f6012c41485b90049008e03888cf07d6006c13380b5039e001c1a2834311ca1b0400180230c86027c294809b009a36042b3409f868a0d04009851e8137006c13380b500e2233c47286c10006001c0e783eb0046190c1a283430a52153446b804d0c121a2431683611102066464083f918e901361a283410cb619a4146888f10d60bfc271402391ca02d4003839f07220d141cb85b101a223742d28caf152634a467e81850ac234b43148eb10a1623dc59d401b8036008c026839f0022026a040c5a9036901c67148006809b0b6435981a68047006c011883d000e1b3c23240238046211c185801b0d660094017c1791755008e00d846d000d006e00380030dce1b9400d8023107a10bc4214023800e000c37382d903ea008c32181c503b6155426b820106620b641fb8397005e014c324816d02d63a5453b83a3145d00be01380cf0246277a011c02f000e000c37286e707ee0e5c011805302da0532011c003005e0c9c00386db072e0e7c2d881f50022094410281f5064e001c36d8397073e16c412886e70dca0fdc1c88011041619a421f82930492157c011814c805f001c00186db072e0e7c2d881f5002200bc0f28583096e114c10a402f85b20e5c08683308037001c00186e70dca1b6c1c88345072e0d04009851f00360cbc192802f042a09bc0208055009e07a401c84e105f900be1a083450026147c423883d01a221042d283eb1a51) (ReplayFast.packedGroup 6 0x14601480450026003c00386d90d660e7c1cb81db0aaa153c2d185b700c20b340288613094e118c3dd83e90e7222a46a3884c80c309ac00a405190fa21d4307806e808b09a40094029802609a400780070db2004c321862d068a0d0c14086090cd2029c16686b300521ee43e18de51b860c7c321862d068a0d0c14086090cd2029c32d834102be058c0ac80450f1a1fcc0ee869d098e1f82022c65b10221f743fa81dd05aa02bc23a87fa8053001c321862d068a0d0c14086090d06004c16686b30bda192c308899b116e15342a780288087006c00982cd001e001c36c86b311c209a417c802310fe010c18f87570f7a192c308802b117100de00d8013059a003c00386d90d66027c470826905f2008c43f862d006e1f0c6e1831f0087057c0b1880b0f1a1fb201bc6b3068a17b432588d50c22141445c868b06a5008e16682108037004c00780070db20d14294853b0a8e027c20d88410c52142413481e90029004e00486b3000e003c36c88a500261b8c4508037068a0d0c01186090d060e8400d40238012003c00386d9114a1b8c45086b30c5618a43168897113a21cc14487b90f821e7c6f2878b0046221c021889f0d3e21740fe884b0336356a021c6b30012003c00386e3114218b44398629113a0b1c29d860b008601ec05588368087001c00786d9013e002435988a50dc6228431688730c52227414487b91bca008c44382c70a7618ac44b860b002600dc0c2839f07220e5c0ed85550b4616dc44a81fd07d20d1c020884b00fa118a01bc281050621cc44382c70c26008c3eb87bd038e192c29485310875008e33082ff068a0d040ee869d01362172009c009001e001c36c88a5073e0e5c3218775113e16945438013152e002400383f900370d4c44b40138012003c003864511321b8c450847708b9003e00380130046000c341868900360024007889b068a0d0c74d83eb0c1202d4129807f19d6368c51280610765008e00d8045075a0ec200dc0130012001c1cf8391068a0e5c2c0868b000600dc0218684801f030c0098009000e0d141a180030d121a0c00d8609001e11f40118a3f1b5a1012011c15f02ce201a00dc013000e1a2c03f80011b46020a007c003001e18fc3228071010a0c5a007c00f0ee6003c00480cb000e004c3418689073a0d141a18609016a0ecc12981130171003e00d8013000e1a241a1800f08fa030200dc00700261a0c344834506860a043048645055a18fc0bf8149073a0e443c687408027001c1c88051007e004c140862d0f1a0f34067401380a21db400480a3000e0e44028803f0026229400d88a10cc6021a00dc6630c42104a009c0090146226c003839d072e1a6c01180a100061a1c05b849f0026006a011c69b0012028c44d839100a200fc1ce8397016e127c00980a50be2006e004889b000e0e44028803f07d6008c00d80811b3e032c62740238012008c44d40a5800e00241238022814707ec051887a810f091c04340a38186000c05282c1000e09a405f888b05e60e3400085d30422233c31086d70d2e028c46940bf8186000c0528007001219a405f8e208187011413480b4817f001c1c88051008200fc1cb8e4901ba04140298219011d02ee18f823f05f221ba052c581008602ea051c65b0185014605182530012001c05a8045000602ec0288e210cb619a405281fb1136234c41180a702b202fa052c0a300a2094c05a80450006002405d80071c42196c33481fb0149035e44280d1868a0d040ee869d10b6168c2d28d4d10fd033e05b8353025d029612980b5008a000c00486f11d3602ec44d88d3014e029405fc001017e0a72061c797000202fe1c687530b823332052c00904a602d41cb815501960b8c05787cd01d501460518253016a01140018009000e0e5c36b83cd0c5218b402881fb119e21ec46582cd05121ee43dd87c30f3e1ce46e18d470f2e213c44581fd00aa09e4432823f0d3e055406588cd0286054a028c0070146094c05a80450006002405d86630a1a1b5c028889a808b002400380a1008a029205dc009000e3a6c0c240a38012028c0018e9b000e02e6000801500d601945048aa7030a33aa053c2f905e6224a051c0090146029615f889b0d9e2282051c6b30012001c3108dc5014305bc125889a8137168c2d28d4d113d021e0a68071862e36cc0384085919e107c4624071885e0972028c435112d00de31f8641010d008e44b841f1131004e44c848d114900261cf8011034a008c00380090dce03c46e983328013008c0dc8009002607ec45a4013806e31340038013001e0d0406380a1004a38b40f78380806f13ac0034023800e008c3738325065e1b9436d8391002600fc01b821507ea09b40148369010a026c5b4807104763b04158859500a1026e1c88013007e001c01186db0dce1b941978325006e08541fa826d010a058404d408580520da41cb839f0b6e234c467883d10ca151c2d48231056206bc59d4037800e008c373832f0db60e44009803f00120e741cb834103f6201c45a884f006e2b6c0ae81570fd60214411409b8012004c4018023065e001c37386db073a0e5c1a0816502b61f743fa80858af2127c6b980d680e30fac56f40238046000c04280710d821aec46740858046094c05a8007010a18ac1e6800311a61b3c71488e4810b008c12980b50006002400388b50d82))) (q (ReplayFast.packedGroup 6 0x25c0bd4017827a0cbc74d80170ea239bc09b864f1d0232e428d83c280c308942b880cd03d217bc2fb877501261a4c3a3401d86a20dcc00e405d800a2ad202dc0051735015e11e821b1caa17e413b830f06460cbc6c585b307be19b43564055847a359a029c0c90e2900e601c814480a304141c3403b8af600ea026c57b047a07fa025c2bd056e052c700403980f200e2022c3790f21001e00381388087001c74c4041800e172201fc0071c3500ee00383d68073001c6bf4037800e0252015c00703d2062470b8e5d01a50096015802503ae2b6a015c025000a03aa014c00b15b201945514025986200ac10c802503d200a4069827a8053086411381090051009601b8c2f0056134c1c7802506d605f4734875d0ed217041ac8e15187900de094802a805f07a408b4025804a2da2015c025011d00a60038593043a062402083950b1217c42fe8141012a1c04282402787fe11ba012c6990179008e1fc84bd01a9006e72485f88033001c009803b1c91005e228822880270f7c60b40118b66077c1ed830e801f003c008806b00ba33ac5b64011801e03dc613400f80b601a403381271705002602f8b80800f003c00885290026000c0048007068a0d042ef83b7016a0f34054862900ad003e00885290026003c00389c51af2009a008c017002600640078009000e00940088873113a008c04489c5112e1f941a38895081201ec00d88368047002400880130006003c1db88a10046022c44b4011804a005c00980190006003c00386d104d202d40148d63079a008c31088bb1102235c414834704fa0b040ac82f7115a0fec462863d015a00ac01788dd007e21ac00880370336018442a4011802201840db4037800e004c00c80b5079a188446b8347072e003c6b18053006e07cc01c403f8382169c6c9403991ae001c331801307220c5413586ab008221541ad858f15e500de003800f1ac6004c00c80b5079a1884414839700a62ddc60c804b10d60c541f684cb18c500be1a2834103a100ae00980030da2001c0078017004a00a46b18269016a0f34310882911ae22041cb805300120d141a083611086066463785611aaa21ac13c804b16ed00a6134801300061b0c00c800f0012001c1db88db110a02244e288bf01661fcc204801b108d00960098003001e00240038629005202d41e683b7138a1e1c0124029800e18a4004834500f609a4131884b0356042a011c02f001d006e0cc80b0802f001c3168281079a004c001800f00122a541db4013800e003c371801b004618b401b8045002600a416686b300560be400b831a806f143c1a28529071200e40d68508802f1d4c6f287570f7a004c17c8029059a006c359864b0bd6005a015c023002600a4166800f000e1b643598269006e00ac3e18dc3063e057c0b188110f1a1fca015c0290036003c00386d90a62004c16686b30c96184401588be806f001c011862d0502004c00786d907220d141a182f705ea029c416886f0cd203740fe8609007e20441538858804700a400d8013001e001c36c86b3006e22142988269094e1f0c6e187971126008c17b882d01ba09344084037802609a400982f9006e010c014801305f20b3400d86b30a620842021c01300520b3400d800f000e1b6435988710a62010c06b85eb0c961f0c6e1831f02be05643fe80dd1031010e16687d70fb61ef46e1864b063e18440af816310ee1ff41ae87e2806f004c17c80290036143c00780070dc61acc3308043006e0342021c2cd068a1e5c10887570a5200e439d86290a1206445ec4037859a03fc3ed40298036004c00780070db21b8c35988e504d2169417c8029110200dc44786611bc61e5a01bc013001e001c371802911020b0436c88e505f2006c2d28269072e0e7c28785b10d660d141a182830cd200dc0fe805510d6070402186090c5200e446b82030d3e1e946e18735063e018c11a404394b62a1c10c821b1d82285a01bc6690506220416082f90d660d141a1885506361d5c39d8d4711ae18a453786088053003c00386d90dc6239400d85a5002609a41cb839f0a1e16c43598009068a0d0c140862d0052223c3348609055a296c7288e2a80530be4330869d0fb6370c18d82cb0fde1e34126880c8037004c00780070db21b8c35983450682006c47288dd04d20be404f8529006e196c334804d111e0fa4456855510860b24014831a806f003c00386e3003623743218345068600dc44082810c5a182201bc00f000e1b8c00d88dd0c86004c13486d911ca1acc1a28343006e223c14181850c1218a446b804303fa096442a40438036003c00386e30c52235c009826911ba1b644728009073e0e5c2db886b03b616a41b0827910860664632403785f20d141a087970cc200a63a98de51bda1a74263886a8037004c00780070db21acc00d8037008600a4022805100de221441982f9020621f472182070f72057c0ac8de50ffa206406b80dd0cc221c2037c64300a2011400982cd000e1acc1a283430c26129c3e18dc30f2e01bc31480b5030a1824285866903220a1c41a406f8d660144014806f018a0542037c04500261acc25387c31b861e5c3e087290c260b3403781fd106a02ac446406f8022190c009800f000e1b643598009073e0e441a28397068216dc13c80bb0a4e02d40ac81bb030a30cc105803f01ba204c412819903a5) (q (ReplayFast.packedGroup 6 0x78411c802106ee00642e38af51696285c00f844701920fe4038801b05ce2cbc07686730ad21d1c2608363010a0d9a00cc0030012005410d8055044e007400c40218012001c09a8b228007002400a821b00aa07d40498002803b002400a822700f2086c2c080ef000e01f403d8b21168e0ddc509832f0126111c1fc801f04ee006c173823901da19cc3e58e07025a009a00bc00900aa0054113858101de001c1dd807500fa286400b8d6707ca08e411b837f00dd003e00785c70b96002400a82270b0203bc10d801d03ea359c0498239046e28640c9401d8012005410d82270b0203bc50980d916a5006657b8c6f03ea024a00bc0090776089c2c080ef007201d450c40138eda0022006c009000e0032008c009002a07d42c080ef1935003e00a8009044e001c58b4009871a00240088013001e002400881271d81004e1b280148023004c00880148027017c004c009007900360328c2c80130024009800d000a07d42e08147173500460028b8c801b0024009800d1d66008400e400d801a001400980091d66004400b85c1006600740188da3003205f401184471d560182011ceb303ea051c68a401980d205f200bc5c100c63acc01285d703ea051c0458d0a8027049c0148127154e018c0098009004a01242e08ae480270034019808f0012049c00985c10bae017403b8ab68027002458485290b82004c0248b1680270ddc574806900890026006801713d200542e98009024e0062004c0330ba6004c6d18ea719b6111c2578009074a2f52004c5630011004e028818900fd003600a803b001a008c0098eb3005a00940318e9f0b82013402d402d801a004c0fa808b0885004e00280130ba600665cb80631871004e19d80191d4e003401d802d0026100c25e83f913c6133409d4013989a004c1c0402d8076174c66d401387b237f412980b50025008e01088f707260e3c1c3822300460424046402383d2094c05a800500960464017802d04f609d418387b7006e010404e8187004500861c1808c8033005c002801904a602d474f85c10106330a00cc089185d005e2e98cbe8027031c087870900cd00360408021001a0124021400d802e00841ef8b0900760f0412980b5089215ec11e804d007e16ec34a837500b207d46c580190026398413c851b1c0a126c24e8329001a014a02cc37707020d5419d89da802f00840aa82530892005a01dc059012a0ef401d405980e602442e08ceb012e01b402c4097985a018c0b8409580e60244675800a812301cc38680808113018c5c64081800a0ea2039c073010201240444081802a0204047cb8f011b085c1a6407f83d23aa410b807f0bfa137c2c44081802a094c0aa845f002d01ce6d180218b822c5a00bc0b5004a005469f85c10ba6175c1f48021002e01cc0a78080810707d4730832f1542133474d819e810301346994073963e2abc5948aef168a360c2668072802f0f7c2eb85d30b8234fc00a8da3099602040448083002e2c9455b8d830eba1da470a83588113368c00a8043809a0222010c01500422d0c6988d3703ea022a010c0151b46132c591805d142e2cbc5a88af516b2360c1978aa10eba08b43838021024208dc11c8043030101ce039875c810300546d185a318de175c040408b8432024a044c5d30bae2d4a043c5cf0b8e30aa042c5070f7e1102030c4bd07f20e9c19e801f09e6018203ac68b00e9020e2658b2f002e2cc2040c4cb15ea005c57b407f81b60df470b407d80fa171c117407d80aa2d4a03dcb430b8e2cfa03cc4b5167901d62ba8eca80e71da41ac813106ad005601e876d002a01cc01e80070002173c58b407380e6005201ec015007a0e32038c3af07f212241b6870280d30db41e8406185ce1614142405980ca2dca02ac0010bc6015402bc005002901563b680290eda015201cc21b007101560008055000e116202ac6070bba013e1bb81f280230f14008404596160ac465b402d813238d2014c001002a019403d400b8052002c0368074804f2c4c60480f919b5008e7118cd31991001e1da800680130ebc00440078eda001c075401d80c60092003c76d000d006e1bb802280130ee43c48026800f0004003801b03ae00241bb82b080130024174401b8c0e001e00d80070092038455885e11549006e003802d003a00cc009821b003500761ed85710eea1604077823d043639542fc8c1704ea0074004800d031a1d0c3e580c902660242016c3db0916002410d85f90e86305a004c32f047a086c13b4007800e002402a8056801300247138ca480130024555806515f90026035800880230f1c1e58ba6800f0ed4000800706a20094036806300d200b40038351004a018c0388227009e177402c823d043639540088277061e1b6c3a38d8a805b1db4552401d848a0c8c13b4007800200b46d7800700c2075a003c007005a366c5304007808a01840168d9b00f22b240168d9b154a01c400e812b000e2c0203cc071005a366c02280611606041c22b833f05d10186016807106a23512022c02d1b360184022806500f101160168061002900b61da807106a2015c3b6800103ae2a9c0388001005a075c1b583a706a201945738b03003e01143ae876906ae0d64287871d07be1774046800280e301543b6800100e20ed403c407b80d62a9a03cc1d7154d01c602a80e1000101be0648e5680cf) (ReplayFast.packedGroup 3 0x800300d6015c0018035001a00a40038529009d000e00280030026003c0aa800a8007000c0048227154d003e00a8009000e000c11389ff00222a8a003c0050012000c0078007173500160028014801f00540018009044e003c1bb85c70201003e002800d971a000e00180470012366c01480030f6e002411281e9005609ea001c06300be004c0048003001a001c57285cf15b207d46a18024801b000c004800f044e021c006400f8012001c57285c715c1000e0078009002a089c023858101de001c2ba821b002e01e4001807d00f60cbc049827703e2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25265 : (runProg 6 (evenMask 217) (s25265,get4 s25265 0) p25265).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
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
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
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
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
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
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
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
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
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
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 50] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h30 h44 h56 h66 h67 h68 h85 h94 h98 h104 h108
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s25265 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4152,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u85 Z1083 85),Z6042,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R (R Z2164 u98 98) u108 108),(R (R (R Z7343 u30 30) u94 94) u98 98),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,(R u121 Z2941 121)⟩,⟨⟨Z459,Z4460,Z459,Z459⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z6558 u98 98),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2377,(R Z7540 u104 104),Z2377,Z2377⟩,Z3186⟩,⟨⟨Z689,Z5066,Z689,Z689⟩,⟨(R u27 Z1571 27),Z6977,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2580,(R Z7762 u98 98),Z2580,Z2580⟩,Z3376⟩,⟨⟨(R Z828 u72 72),Z5296,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),Z7109,(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,Z2753,Z3729⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4224,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u85 Z1131 85),(R (R Z6126 u30 30) u94 94),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u44 Z2225 44),Z7408,(R u44 Z2225 44),(R u44 Z2225 44)⟩,(R u121 Z2973 121)⟩,⟨⟨(R Z506 u66 66),Z4544,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u27 Z1371 27),Z6712,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2430,(R Z7648 u98 98),Z2430,Z2430⟩,Z3236⟩,⟨⟨Z724,Z5101,Z724,Z724⟩,⟨(R Z1632 u30 30),(R Z6997 u98 98),(R Z1632 u30 30),(R Z1632 u30 30)⟩,⟨Z2642,(R Z7809 u104 104),Z2642,Z2642⟩,Z3495⟩,⟨⟨Z909,Z5403,Z909,Z909⟩,⟨(R u101 Z1901 101),(R Z7133 u98 98),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R Z2805 u120 120),Z3786⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u72 72),Z4296,(R (R (R Z296 u66 66) u69 69) u72 72),(R (R (R Z296 u66 66) u69 69) u72 72)⟩,⟨Z1181,(R Z6312 u98 98),Z1181,Z1181⟩,⟨(R u44 Z2246 44),(R Z7444 u98 98),(R u44 Z2246 44),(R u44 Z2246 44)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z592,Z4624,Z592,Z592⟩,⟨(R u27 Z1395 27),Z6911,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u44 Z2448 44),(R (R (R Z7694 u30 30) u94 94) u98 98),(R u44 Z2448 44),(R u44 Z2448 44)⟩,(R u56 Z3272 56)⟩,⟨⟨Z763,Z5149,Z763,Z763⟩,⟨(R u101 (R u65 Z1698 65) 101),Z7024,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2661,Z3570⟩,⟨⟨(R u27 Z954 27),Z5497,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R Z1957 u98 98) u104 104),(R (R Z7204 u30 30) u94 94),(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,(R u56 Z2862 56),Z3862⟩⟩,⟨⟨⟨(R u8 Z361 8),Z4388,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨(R u8 Z1213 8),(R (R (R Z6501 u30 30) u94 94) u104 104),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2332,(R Z7504 u104 104),Z2332,Z2332⟩,(R u57 Z3118 57)⟩,⟨⟨Z660,Z4708,Z660,Z660⟩,⟨(R u91 Z1429 91),Z6942,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u121 Z2523 121),(R (R Z7722 u30 30) u94 94),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3300⟩,⟨⟨(R u8 Z792 8),Z5177,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨Z1812,(R Z7045 u104 104),Z1812,Z1812⟩,(R Z2695 u120 120),Z3635⟩,⟨⟨(R u68 Z1021 68),Z5793,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R u101 Z1999 101),(R Z7254 u98 98),(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u56 Z2878 56),Z4068⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4168,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R (R Z6058 u30 30) u94 94),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R (R Z2169 u98 98) u108 108),(R (R Z7349 u30 30) u94 94),(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,(R u121 Z2945 121)⟩,⟨⟨Z475,Z4480,Z475,Z475⟩,⟨Z1307,(R Z6614 u104 104),Z1307,Z1307⟩,⟨Z2381,Z7563,Z2381,Z2381⟩,Z3196⟩,⟨⟨Z702,Z5074,Z702,Z702⟩,⟨(R u91 Z1585 91),(R (R (R Z6982 u30 30) u94 94) u98 98),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2591 u98 98),(R Z7766 u98 98),(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3384⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z5357,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u37 Z1880 37),Z7115,(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2760,Z3746⟩⟩,⟨⟨⟨(R (R u68 (R (R Z190 u66 66) u67 67) 68) u72 72),Z4244,(R (R u68 (R (R Z190 u66 66) u67 67) 68) u72 72),(R (R u68 (R (R Z190 u66 66) u67 67) 68) u72 72)⟩,⟨Z1140,Z6158,Z1140,Z1140⟩,⟨(R u44 Z2229 44),Z7429,(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u27 Z518 27),Z4568,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1380 91),(R Z6891 u98 98),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2434,(R Z7661 u104 104),Z2434,Z2434⟩,Z3257⟩,⟨⟨Z737,Z5108,Z737,Z737⟩,⟨Z1649,Z7003,Z1649,Z1649⟩,⟨Z2647,(R Z7813 u104 104),Z2647,Z2647⟩,Z3512⟩,⟨⟨Z920,Z5409,Z920,Z920⟩,⟨(R u37 Z1907 37),(R Z7148 u104 104),(R u37 Z1907 37),(R u37 Z1907 37)⟩,(R u56 Z2815 56),Z3823⟩⟩,⟨⟨⟨(R u8 Z306 8),Z4320,(R u8 Z306 8),(R u8 Z306 8)⟩,⟨(R u85 Z1186 85),Z6336,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u37 Z2281 37),(R Z7450 u98 98),(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R u44 Z3069 44)⟩,⟨⟨Z603,Z4648,Z603,Z603⟩,⟨(R u27 Z1399 27),Z6920,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2464,(R (R Z7700 u30 30) u94 94),Z2464,Z2464⟩,Z3277⟩,⟨⟨Z770,Z5155,Z770,Z770⟩,⟨Z1733,Z7028,Z1733,Z1733⟩,(R u56 Z2666 56),Z3589⟩,⟨⟨(R u91 Z977 91),Z5574,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1961 37),(R Z7230 u104 104),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u56 Z2866 56),Z3873⟩⟩,⟨⟨⟨(R u8 Z368 8),Z4404,(R u8 Z368 8),(R u8 Z368 8)⟩,⟨(R u56 (R u8 Z1221 8) 56),(R (R Z6512 u30 30) u94 94),(R u56 (R u8 Z1221 8) 56),(R u56 (R u8 Z1221 8) 56)⟩,⟨Z2345,(R (R (R Z7514 u30 30) u94 94) u104 104),Z2345,Z2345⟩,(R u121 Z3138 121)⟩,⟨⟨(R Z669 u69 69),Z4912,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R Z1470 u30 30),(R (R Z6948 u30 30) u94 94),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2544,(R (R Z7729 u30 30) u94 94),Z2544,Z2544⟩,Z3309⟩,⟨⟨Z804,Z5182,Z804,Z804⟩,⟨Z1818,(R (R Z7071 u30 30) u94 94),Z1818,Z1818⟩,Z2700,Z3642⟩,⟨⟨(R u68 Z1027 68),Z5820,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u56 (R u8 Z2030 8) 56),Z7279,(R u56 (R u8 Z2030 8) 56),(R u56 (R u8 Z2030 8) 56)⟩,(R u56 Z2884 56),Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4188,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1108,(R Z6072 u104 104),Z1108,Z1108⟩,⟨Z2207,(R (R Z7354 u98 98) u104 104),Z2207,Z2207⟩,(R u57 Z2949 57)⟩,⟨⟨Z484,Z4508,Z484,Z484⟩,⟨Z1331,(R Z6622 u104 104),Z1331,Z1331⟩,⟨Z2392,(R (R Z7637 u30 30) u94 94),Z2392,Z2392⟩,(R Z3206 u94 94)⟩,⟨⟨Z710,Z5083,Z710,Z710⟩,⟨(R u91 Z1592 91),(R (R Z6987 u30 30) u94 94),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2600,(R Z7773 u104 104),Z2600,Z2600⟩,Z3417⟩,⟨⟨Z883,Z5382,Z883,Z883⟩,⟨(R u101 Z1890 101),(R (R (R Z7120 u30 30) u94 94) u104 104),(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u56 Z2768 56),Z3754⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z4260,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R Z1170 u21 21),Z6224,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u44 Z2236 44),(R (R Z7435 u30 30) u94 94),(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u91 Z548 91),Z4588,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1384 91),Z6897,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2438,Z7682,Z2438,Z2438⟩,Z3263⟩,⟨⟨Z753,Z5113,Z753,Z753⟩,⟨(R Z1653 u94 94),Z7008,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u56 Z2652 56),Z7838,(R u56 Z2652 56),(R u56 Z2652 56)⟩,Z3539⟩,⟨⟨(R Z930 u66 66),Z5467,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨(R u37 Z1911 37),Z7170,(R u37 Z1911 37),(R u37 Z1911 37)⟩,(R Z2853 u120 120),Z3830⟩⟩,⟨⟨⟨(R (R (R Z347 u67 67) u69 69) u72 72),Z4348,(R (R (R Z347 u67 67) u69 69) u72 72),(R (R (R Z347 u67 67) u69 69) u72 72)⟩,⟨Z1199,(R (R Z6450 u30 30) u94 94),Z1199,Z1199⟩,⟨(R u101 Z2304 101),(R Z7464 u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R Z3099 u108 108)⟩,⟨⟨Z621,Z4668,Z621,Z621⟩,⟨(R u91 Z1421 91),Z6928,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R (R Z2482 u104 104) u108 108),(R (R (R Z7708 u30 30) u94 94) u104 104),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,(R u56 Z3282 56)⟩,⟨⟨Z774,Z5162,Z774,Z774⟩,⟨Z1765,Z7032,Z1765,Z1765⟩,Z2681,Z3613⟩,⟨⟨Z1002,Z5710,Z1002,Z1002⟩,⟨(R u37 Z1971 37),(R (R Z7242 u30 30) u94 94),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u56 Z2870 56),Z3879⟩⟩,⟨⟨⟨(R u1 Z408 1),Z4424,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1238,(R (R Z6530 u30 30) u94 94),Z1238,Z1238⟩,⟨Z2353,(R (R Z7519 u30 30) u94 94),Z2353,Z2353⟩,Z3155⟩,⟨⟨Z673,Z5026,Z673,Z673⟩,⟨Z1553,Z6955,Z1553,Z1553⟩,⟨Z2557,(R (R Z7733 u98 98) u104 104),Z2557,Z2557⟩,(R Z3315 u120 120)⟩,⟨⟨Z813,Z5192,Z813,Z813⟩,⟨(R u44 Z1823 44),Z7078,(R u44 Z1823 44),(R u44 Z1823 44)⟩,(R u101 Z2729 101),Z3663⟩,⟨⟨(R u68 Z1032 68),Z5850,(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨(R u121 Z2102 121),Z7293,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z2931 121),Z4116⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4204,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u85 Z1124 85),Z6100,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R Z2220 u108 108),Z7399,(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u57 Z2953 57)⟩,⟨⟨Z491,Z4524,Z491,Z491⟩,⟨(R Z1355 u94 94),Z6680,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2418,(R (R Z7641 u30 30) u94 94),Z2418,Z2418⟩,(R Z3210 u94 94)⟩,⟨⟨(R Z720 u94 94),Z5090,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1626,(R (R Z6991 u30 30) u94 94),Z1626,Z1626⟩,⟨Z2626,Z7791,Z2626,Z2626⟩,Z3443⟩,⟨⟨Z898,Z5390,Z898,Z898⟩,⟨(R u101 Z1895 101),(R (R Z7125 u30 30) u94 94),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R Z2801 u120 120),Z3776⟩⟩,⟨⟨⟨Z272,Z4280,Z272,Z272⟩,⟨(R u85 Z1176 85),Z6302,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u44 Z2240 44),(R (R Z7440 u30 30) u94 94),(R u44 Z2240 44),(R u44 Z2240 44)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R Z560 u67 67),Z4604,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u91 Z1390 91),Z6905,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u44 Z2442 44),(R (R (R (R Z7689 u30 30) u94 94) u98 98) u104 104),(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3267⟩,⟨⟨Z758,Z5132,Z758,Z758⟩,⟨Z1657,(R Z7013 u104 104),Z1657,Z1657⟩,⟨Z2656,Z7846,Z2656,Z2656⟩,Z3564⟩,⟨⟨(R Z935 u66 66),Z5474,(R Z935 u66 66),(R Z935 u66 66)⟩,⟨(R u37 Z1915 37),(R Z7192 u98 98),(R u37 Z1915 37),(R u37 Z1915 37)⟩,(R Z2857 u120 120),Z3858⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z4368,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u56 Z1208 56),Z6480,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u101 Z2317 101),Z7479,(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R Z3103 u108 108)⟩,⟨⟨Z643,Z4688,Z643,Z643⟩,⟨(R u91 Z1425 91),Z6934,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u57 Z2490 57),(R (R Z7718 u30 30) u94 94),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3293⟩,⟨⟨(R u8 Z785 8),Z5171,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨Z1788,Z7036,Z1788,Z1788⟩,Z2688,Z3619⟩,⟨⟨(R Z1014 u4 4),Z5776,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u101 Z1995 101),(R (R Z7247 u30 30) u94 94),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u56 Z2874 56),Z3884⟩⟩,⟨⟨⟨(R u65 Z434 65),Z4440,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1252 u72 72) u120 120),(R (R Z6540 u98 98) u104 104),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2368,(R Z7528 u98 98),Z2368,Z2368⟩,(R Z3180 u30 30)⟩,⟨⟨Z680,Z5059,Z680,Z680⟩,⟨(R u27 Z1560 27),(R (R Z6971 u30 30) u94 94),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2568,(R (R Z7744 u98 98) u104 104),Z2568,Z2568⟩,Z3339⟩,⟨⟨Z822,Z5272,Z822,Z822⟩,⟨Z1830,(R (R Z7084 u30 30) u94 94),Z1830,Z1830⟩,(R u101 Z2740 101),Z3697⟩,⟨⟨Z1037,Z5860,Z1037,Z1037⟩,⟨(R u44 Z2128 44),Z7305,(R u44 Z2128 44),(R u44 Z2128 44)⟩,(R u121 Z2936 121),Z4132⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4156,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z6044,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R (R Z2165 u98 98) u108 108),(R (R (R Z7345 u30 30) u94 94) u104 104),(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,(R u121 Z2942 121)⟩,⟨⟨Z462,Z4464,Z462,Z462⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z6560 u98 98),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2378,(R Z7541 u104 104),Z2378,Z2378⟩,Z3187⟩,⟨⟨Z698,Z5067,Z698,Z698⟩,⟨(R u27 Z1572 27),Z6978,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2585,(R Z7763 u98 98),Z2585,Z2585⟩,Z3378⟩,⟨⟨(R Z829 u72 72),Z5334,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u37 Z1873 37),(R Z7110 u104 104),(R u37 Z1873 37),(R u37 Z1873 37)⟩,(R u56 Z2754 56),Z3742⟩⟩,⟨⟨⟨(R u68 Z187 68),Z4228,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨Z1133,(R (R Z6128 u30 30) u94 94),Z1133,Z1133⟩,⟨(R u44 Z2226 44),Z7409,(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u121 Z2974 121)⟩,⟨⟨(R Z507 u66 66),Z4548,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u27 Z1377 27),Z6886,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2431,(R Z7650 u98 98),Z2431,Z2431⟩,Z3239⟩,⟨⟨Z726,Z5105,Z726,Z726⟩,⟨Z1640,(R Z6999 u98 98),Z1640,Z1640⟩,⟨Z2644,(R Z7810 u104 104),Z2644,Z2644⟩,Z3508⟩,⟨⟨Z911,Z5405,Z911,Z911⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z7136 u98 98),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,Z2806,Z3787⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),Z4304,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1182,(R Z6318 u104 104),Z1182,Z1182⟩,⟨(R u44 Z2249 44),(R (R Z7445 u98 98) u104 104),(R u44 Z2249 44),(R u44 Z2249 44)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u68 Z593 68),Z4628,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R u27 Z1396 27),Z6913,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2450,(R (R (R Z7695 u30 30) u94 94) u98 98),Z2450,Z2450⟩,(R u56 Z3273 56)⟩,⟨⟨Z764,Z5151,Z764,Z764⟩,⟨(R u101 (R u65 Z1703 65) 101),Z7025,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2662,Z3572⟩,⟨⟨(R u91 Z967 91),Z5500,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1958,(R Z7205 u98 98),Z1958,Z1958⟩,(R u56 Z2863 56),Z3864⟩⟩,⟨⟨⟨(R u8 Z362 8),Z4392,(R u8 Z362 8),(R u8 Z362 8)⟩,⟨(R u56 (R u8 Z1217 8) 56),(R (R (R Z6502 u30 30) u94 94) u104 104),(R u56 (R u8 Z1217 8) 56),(R u56 (R u8 Z1217 8) 56)⟩,⟨Z2335,Z7506,Z2335,Z2335⟩,(R u121 Z3132 121)⟩,⟨⟨(R Z665 u69 69),Z4724,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1430 91),Z6943,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u121 Z2529 121),(R (R Z7724 u30 30) u94 94),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3302⟩,⟨⟨(R u8 Z794 8),Z5178,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R Z1813 u67 67),Z7047,(R Z1813 u67 67),(R Z1813 u67 67)⟩,(R Z2696 u120 120),Z3637⟩,⟨⟨Z1022,Z5796,Z1022,Z1022⟩,⟨(R u101 Z2000 101),(R Z7255 u98 98),(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u56 Z2879 56),Z4072⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4172,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R (R Z6060 u30 30) u94 94),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨Z2170,(R (R Z7350 u30 30) u94 94),Z2170,Z2170⟩,Z2946⟩,⟨⟨Z478,Z4488,Z478,Z478⟩,⟨Z1327,(R Z6616 u104 104),Z1327,Z1327⟩,⟨Z2382,(R (R (R Z7633 u30 30) u94 94) u98 98),Z2382,Z2382⟩,Z3198⟩,⟨⟨Z704,Z5079,Z704,Z704⟩,⟨(R u91 Z1586 91),(R (R Z6983 u30 30) u94 94),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2592 u98 98),(R Z7768 u98 98),(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3385⟩,⟨⟨(R u65 Z866 65),Z5360,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u37 Z1885 37),Z7116,(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2762,Z3750⟩⟩,⟨⟨⟨(R u68 (R (R Z191 u66 66) u67 67) 68),Z4248,(R u68 (R (R Z191 u66 66) u67 67) 68),(R u68 (R (R Z191 u66 66) u67 67) 68)⟩,⟨(R Z1147 u94 94),Z6162,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u44 Z2230 44),Z7430,(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u27 Z522 27),Z4572,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1381 91),Z6892,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2435,(R Z7663 u104 104),Z2435,Z2435⟩,Z3259⟩,⟨⟨Z739,Z5109,Z739,Z739⟩,⟨Z1650,Z7005,Z1650,Z1650⟩,⟨(R u56 Z2648 56),(R Z7814 u104 104),(R u56 Z2648 56),(R u56 Z2648 56)⟩,Z3515⟩,⟨⟨Z922,Z5410,Z922,Z922⟩,⟨(R u37 Z1908 37),(R Z7149 u104 104),(R u37 Z1908 37),(R u37 Z1908 37)⟩,Z2817,Z3826⟩⟩,⟨⟨⟨(R u8 Z308 8),Z4328,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u85 Z1188 85),Z6340,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u37 Z2284 37),(R Z7451 u98 98),(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3074⟩,⟨⟨(R u68 Z605 68),Z4652,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u27 Z1400 27),(R (R Z6921 u30 30) u94 94),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2465,(R (R Z7704 u30 30) u94 94),Z2465,Z2465⟩,(R u56 Z3278 56)⟩,⟨⟨Z771,Z5156,Z771,Z771⟩,⟨Z1734,Z7029,Z1734,Z1734⟩,Z2675,Z3591⟩,⟨⟨(R u91 Z980 91),Z5673,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1962 37),Z7232,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u56 Z2867 56),Z3874⟩⟩,⟨⟨⟨(R u8 Z369 8),Z4412,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1228,(R (R Z6522 u30 30) u94 94),Z1228,Z1228⟩,⟨Z2348,(R (R Z7516 u30 30) u94 94),Z2348,Z2348⟩,(R u121 Z3143 121)⟩,⟨⟨(R Z670 u69 69),Z4928,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u85 Z1487 85),(R Z6949 u98 98),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2552,(R (R Z7730 u30 30) u94 94),Z2552,Z2552⟩,(R Z3311 u120 120)⟩,⟨⟨Z806,Z5184,Z806,Z806⟩,⟨Z1819,(R Z7072 u98 98),Z1819,Z1819⟩,(R u37 Z2703 37),Z3645⟩,⟨⟨Z1028,Z5821,Z1028,Z1028⟩,⟨(R u56 (R u8 Z2031 8) 56),Z7286,(R u56 (R u8 Z2031 8) 56),(R u56 (R u8 Z2031 8) 56)⟩,(R u57 Z2915 57),Z4096⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4192,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z1111,Z6088,Z1111,Z1111⟩,⟨Z2214,(R Z7360 u98 98),Z2214,Z2214⟩,(R u57 Z2950 57)⟩,⟨⟨Z485,Z4512,Z485,Z485⟩,⟨Z1347,(R Z6624 u104 104),Z1347,Z1347⟩,⟨Z2401,(R (R Z7638 u30 30) u94 94),Z2401,Z2401⟩,(R Z3207 u94 94)⟩,⟨⟨Z712,Z5085,Z712,Z712⟩,⟨(R u91 Z1596 91),(R (R Z6988 u30 30) u94 94),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2606,(R Z7774 u104 104),Z2606,Z2606⟩,Z3420⟩,⟨⟨Z888,Z5383,Z888,Z888⟩,⟨(R u101 Z1891 101),(R (R Z7122 u30 30) u94 94),(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2778,Z3756⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4264,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R Z1172 u21 21),(R Z6256 u98 98),(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R u44 Z2237 44),(R (R (R Z7436 u30 30) u94 94) u104 104),(R u44 Z2237 44),(R u44 Z2237 44)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u91 Z550 91),Z4592,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1387 91),Z6898,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2439,Z7683,Z2439,Z2439⟩,Z3264⟩,⟨⟨Z754,Z5114,Z754,Z754⟩,⟨(R Z1654 u94 94),(R Z7010 u104 104),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u56 Z2653 56),Z7839,(R u56 Z2653 56),(R u56 Z2653 56)⟩,Z3540⟩,⟨⟨(R Z932 u66 66),Z5468,(R Z932 u66 66),(R Z932 u66 66)⟩,⟨(R u37 Z1912 37),(R (R Z7177 u30 30) u94 94),(R u37 Z1912 37),(R u37 Z1912 37)⟩,(R Z2854 u120 120),Z3835⟩⟩,⟨⟨⟨(R (R (R Z348 u67 67) u69 69) u72 72),Z4352,(R (R (R Z348 u67 67) u69 69) u72 72),(R (R (R Z348 u67 67) u69 69) u72 72)⟩,⟨Z1201,(R (R Z6452 u30 30) u94 94),Z1201,Z1201⟩,⟨(R u101 Z2307 101),(R Z7465 u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3100⟩,⟨⟨Z639,Z4672,Z639,Z639⟩,⟨(R u91 Z1422 91),Z6929,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R Z2483 u104 104) u108 108),(R (R (R Z7709 u30 30) u94 94) u104 104),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,Z3283⟩,⟨⟨Z775,Z5163,Z775,Z775⟩,⟨Z1773,Z7033,Z1773,Z1773⟩,Z2682,Z3614⟩,⟨⟨Z1011,Z5758,Z1011,Z1011⟩,⟨(R u37 Z1972 37),(R (R Z7243 u30 30) u94 94),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u56 Z2871 56),Z3880⟩⟩,⟨⟨⟨(R u1 Z411 1),Z4428,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1248 u72 72),(R (R Z6532 u30 30) u94 94),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2354,(R (R Z7521 u30 30) u94 94),Z2354,Z2354⟩,Z3158⟩,⟨⟨Z675,Z5029,Z675,Z675⟩,⟨(R u27 Z1554 27),Z6956,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2560,(R Z7738 u98 98),Z2560,Z2560⟩,(R Z3316 u120 120)⟩,⟨⟨Z815,Z5199,Z815,Z815⟩,⟨Z1824,Z7080,Z1824,Z1824⟩,(R u101 Z2732 101),Z3665⟩,⟨⟨Z1033,Z5854,Z1033,Z1033⟩,⟨(R u121 Z2106 121),(R (R Z7296 u30 30) u94 94),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2932 121),Z4120⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4212,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u85 Z1125 85),Z6110,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R Z2221 u108 108),(R (R Z7400 u30 30) u94 94),(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u57 Z2954 57)⟩,⟨⟨Z497,Z4528,Z497,Z497⟩,⟨(R Z1356 u94 94),Z6696,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2420,(R (R Z7642 u30 30) u94 94),Z2420,Z2420⟩,Z3211⟩,⟨⟨(R Z721 u94 94),Z5096,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R Z1628 u30 30),(R Z6992 u98 98),(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨Z2627,(R Z7803 u104 104),Z2627,Z2627⟩,Z3445⟩,⟨⟨Z901,Z5394,Z901,Z901⟩,⟨(R u101 Z1896 101),(R (R Z7126 u30 30) u94 94),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R Z2802 u120 120),Z3780⟩⟩,⟨⟨⟨Z293,Z4284,Z293,Z293⟩,⟨(R u85 Z1177 85),Z6304,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u44 Z2241 44),(R (R Z7441 u30 30) u94 94),(R u44 Z2241 44),(R u44 Z2241 44)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z565,Z4612,Z565,Z565⟩,⟨(R u91 Z1391 91),(R (R Z6906 u30 30) u94 94),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2444,(R (R (R Z7691 u30 30) u94 94) u98 98),Z2444,Z2444⟩,(R u56 Z3269 56)⟩,⟨⟨Z759,Z5135,Z759,Z759⟩,⟨(R Z1658 u94 94),(R Z7014 u104 104),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u56 Z2658 56),Z7848,(R u56 Z2658 56),(R u56 Z2658 56)⟩,Z3566⟩,⟨⟨Z936,Z5479,Z936,Z936⟩,⟨(R u101 Z1939 101),Z7198,(R u101 Z1939 101),(R u101 Z1939 101)⟩,Z2858,Z3859⟩⟩,⟨⟨⟨(R u8 Z355 8),Z4372,(R u8 Z355 8),(R u8 Z355 8)⟩,⟨(R u8 Z1209 8),Z6488,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u101 Z2320 101),Z7483,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3105⟩,⟨⟨Z644,Z4692,Z644,Z644⟩,⟨(R u91 Z1426 91),(R (R Z6935 u30 30) u94 94),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2511,(R (R Z7719 u30 30) u94 94),Z2511,Z2511⟩,Z3294⟩,⟨⟨(R u8 Z786 8),Z5172,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨Z1796,Z7038,Z1796,Z1796⟩,Z2689,Z3620⟩,⟨⟨(R Z1015 u4 4),Z5777,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u101 Z1996 101),(R (R Z7249 u98 98) u104 104),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u56 Z2875 56),Z3886⟩⟩,⟨⟨⟨(R u65 Z437 65),Z4444,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1253 u72 72) u120 120),(R Z6552 u98 98),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z2371,(R Z7529 u98 98),Z2371,Z2371⟩,(R Z3181 u30 30)⟩,⟨⟨Z682,Z5063,Z682,Z682⟩,⟨(R u27 Z1564 27),(R Z6972 u98 98),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2571,(R (R Z7745 u98 98) u104 104),Z2571,Z2571⟩,Z3341⟩,⟨⟨(R Z824 u72 72),Z5278,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u44 Z1832 44),(R Z7087 u104 104),(R u44 Z1832 44),(R u44 Z1832 44)⟩,(R u101 (R u85 Z2742 85) 101),Z3718⟩,⟨⟨(R u85 Z1069 85),Z5861,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u44 Z2130 44),(R (R Z7309 u30 30) u94 94),(R u44 Z2130 44),(R u44 Z2130 44)⟩,(R u121 Z2938 121),Z4136⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4160,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z6054,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R (R Z2167 u98 98) u108 108),(R (R Z7347 u30 30) u94 94),(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,(R u121 Z2943 121)⟩,⟨⟨Z471,Z4468,Z471,Z471⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z6562 u98 98),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2379,(R Z7542 u104 104),Z2379,Z2379⟩,Z3192⟩,⟨⟨Z699,Z5070,Z699,Z699⟩,⟨(R u91 Z1580 91),Z6979,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2588 u98 98),(R Z7764 u98 98),(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3380⟩,⟨⟨Z830,Z5354,Z830,Z830⟩,⟨(R u37 Z1875 37),Z7112,(R u37 Z1875 37),(R u37 Z1875 37)⟩,(R u56 Z2755 56),Z3743⟩⟩,⟨⟨⟨(R (R u68 (R (R Z188 u66 66) u67 67) 68) u72 72),Z4232,(R (R u68 (R (R Z188 u66 66) u67 67) 68) u72 72),(R (R u68 (R (R Z188 u66 66) u67 67) 68) u72 72)⟩,⟨Z1134,(R Z6138 u104 104),Z1134,Z1134⟩,⟨(R u44 Z2227 44),(R (R Z7423 u30 30) u94 94),(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R u121 Z2975 121)⟩,⟨⟨(R Z509 u66 66),Z4552,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u91 Z1378 91),Z6889,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2432,(R Z7652 u104 104),Z2432,Z2432⟩,Z3240⟩,⟨⟨Z728,Z5106,Z728,Z728⟩,⟨Z1641,(R Z7000 u98 98),Z1641,Z1641⟩,⟨Z2645,(R Z7811 u104 104),Z2645,Z2645⟩,Z3509⟩,⟨⟨Z914,Z5406,Z914,Z914⟩,⟨Z1905,(R Z7137 u104 104),Z1905,Z1905⟩,(R u56 Z2811 56),Z3792⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4308,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1183,(R Z6320 u104 104),Z1183,Z1183⟩,⟨Z2276,(R Z7448 u98 98),Z2276,Z2276⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u68 Z596 68),Z4640,(R u68 Z596 68),(R u68 Z596 68)⟩,⟨(R u27 Z1397 27),Z6914,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u44 Z2452 44),(R (R (R Z7696 u30 30) u94 94) u98 98),(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3274⟩,⟨⟨Z765,Z5152,Z765,Z765⟩,⟨(R u101 (R u65 Z1704 65) 101),Z7026,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u56 Z2664 56),Z3575⟩,⟨⟨(R u91 Z971 91),Z5554,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1959 37),(R Z7207 u104 104),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u56 Z2864 56),Z3866⟩⟩,⟨⟨⟨(R u8 Z363 8),Z4396,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u56 Z1219 56),(R (R (R Z6503 u30 30) u94 94) u104 104),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2341,Z7510,Z2341,Z2341⟩,(R u121 Z3136 121)⟩,⟨⟨(R Z666 u69 69),Z4728,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1447,Z6944,Z1447,Z1447⟩,⟨Z2537,(R (R Z7725 u30 30) u94 94),Z2537,Z2537⟩,Z3303⟩,⟨⟨(R u8 Z795 8),Z5180,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R Z1814 u67 67),(R (R Z7057 u30 30) u94 94),(R Z1814 u67 67),(R Z1814 u67 67)⟩,(R Z2698 u120 120),Z3639⟩,⟨⟨(R u68 Z1025 68),Z5799,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨(R Z2009 u104 104),(R Z7268 u104 104),(R Z2009 u104 104),(R Z2009 u104 104)⟩,(R u56 Z2881 56),Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4180,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1095,(R Z6064 u98 98),Z1095,Z1095⟩,⟨(R u44 Z2175 44),(R (R Z7351 u30 30) u94 94),(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u57 Z2947 57)⟩,⟨⟨Z481,Z4492,Z481,Z481⟩,⟨(R Z1329 u30 30),(R Z6618 u104 104),(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨Z2388,(R (R Z7634 u30 30) u94 94),Z2388,Z2388⟩,Z3201⟩,⟨⟨Z706,Z5081,Z706,Z706⟩,⟨(R u91 Z1590 91),(R (R (R Z6984 u30 30) u94 94) u104 104),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2593 u98 98),(R Z7771 u104 104),(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3412⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z5376,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u37 Z1888 37),(R (R (R Z7118 u30 30) u94 94) u98 98),(R u37 Z1888 37),(R u37 Z1888 37)⟩,(R u56 Z2764 56),Z3752⟩⟩,⟨⟨⟨(R (R u68 (R Z193 u66 66) 68) u72 72),Z4252,(R (R u68 (R Z193 u66 66) 68) u72 72),(R (R u68 (R Z193 u66 66) 68) u72 72)⟩,⟨Z1148,(R Z6196 u98 98),Z1148,Z1148⟩,⟨(R u44 Z2233 44),Z7432,(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u27 Z531 27),Z4580,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1382 91),(R Z6893 u104 104),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u44 Z2436 44),(R Z7664 u104 104),(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3260⟩,⟨⟨Z751,Z5110,Z751,Z751⟩,⟨Z1651,Z7006,Z1651,Z1651⟩,⟨Z2649,(R Z7815 u104 104),Z2649,Z2649⟩,Z3536⟩,⟨⟨Z924,Z5411,Z924,Z924⟩,⟨(R u37 Z1909 37),(R Z7151 u104 104),(R u37 Z1909 37),(R u37 Z1909 37)⟩,Z2824,Z3828⟩⟩,⟨⟨⟨Z326,Z4332,Z326,Z326⟩,⟨(R u85 Z1190 85),(R Z6364 u98 98),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u37 Z2285 37),Z7459,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3089⟩,⟨⟨(R u68 Z608 68),Z4656,(R u68 Z608 68),(R u68 Z608 68)⟩,⟨(R u27 Z1401 27),(R Z6922 u98 98),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2471,(R (R (R Z7706 u30 30) u94 94) u104 104),Z2471,Z2471⟩,(R u56 Z3279 56)⟩,⟨⟨Z772,Z5158,Z772,Z772⟩,⟨Z1735,Z7030,Z1735,Z1735⟩,Z2676,Z3593⟩,⟨⟨(R Z985 u67 67),Z5677,(R Z985 u67 67),(R Z985 u67 67)⟩,⟨(R u37 Z1969 37),(R (R (R Z7238 u30 30) u94 94) u98 98),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u56 Z2868 56),Z3875⟩⟩,⟨⟨⟨(R u8 Z373 8),Z4416,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨Z1229,(R (R Z6526 u30 30) u94 94),Z1229,Z1229⟩,⟨Z2350,(R (R Z7517 u30 30) u94 94),Z2350,Z2350⟩,(R u121 Z3144 121)⟩,⟨⟨Z671,Z5021,Z671,Z671⟩,⟨(R u85 Z1493 85),(R Z6951 u104 104),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2553,(R (R Z7731 u30 30) u94 94),Z2553,Z2553⟩,(R Z3312 u120 120)⟩,⟨⟨Z809,Z5190,Z809,Z809⟩,⟨(R u44 Z1820 44),(R Z7074 u104 104),(R u44 Z1820 44),(R u44 Z1820 44)⟩,(R u37 Z2706 37),Z3647⟩,⟨⟨(R u68 Z1029 68),Z5841,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨Z2086,Z7290,Z2086,Z2086⟩,(R u57 Z2929 57),Z4104⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4196,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1114,Z6094,Z1114,Z1114⟩,⟨(R Z2217 u108 108),(R Z7373 u104 104),(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u57 Z2951 57)⟩,⟨⟨Z486,Z4516,Z486,Z486⟩,⟨Z1353,(R Z6628 u104 104),Z1353,Z1353⟩,⟨Z2404,(R (R Z7639 u30 30) u94 94),Z2404,Z2404⟩,(R Z3208 u94 94)⟩,⟨⟨Z715,Z5086,Z715,Z715⟩,⟨(R u91 Z1597 91),(R (R Z6989 u30 30) u94 94),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2616,Z7785,Z2616,Z2616⟩,Z3437⟩,⟨⟨Z894,Z5387,Z894,Z894⟩,⟨(R u101 Z1892 101),(R (R Z7123 u30 30) u94 94),(R u101 Z1892 101),(R u101 Z1892 101)⟩,Z2797,Z3757⟩⟩,⟨⟨⟨Z247,Z4268,Z247,Z247⟩,⟨Z1173,Z6284,Z1173,Z1173⟩,⟨(R u44 Z2238 44),(R (R Z7438 u30 30) u94 94),(R u44 Z2238 44),(R u44 Z2238 44)⟩,Z2998⟩,⟨⟨(R u91 Z554 91),Z4596,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1388 91),Z6899,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u44 Z2440 44),Z7685,(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3265⟩,⟨⟨Z755,Z5129,Z755,Z755⟩,⟨(R Z1655 u94 94),(R Z7011 u104 104),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u56 Z2654 56),Z7840,(R u56 Z2654 56),(R u56 Z2654 56)⟩,Z3543⟩,⟨⟨(R Z933 u66 66),Z5470,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨(R u37 Z1913 37),(R Z7178 u98 98),(R u37 Z1913 37),(R u37 Z1913 37)⟩,(R Z2855 u120 120),Z3837⟩⟩,⟨⟨⟨(R (R (R Z349 u67 67) u69 69) u72 72),Z4360,(R (R (R Z349 u67 67) u69 69) u72 72),(R (R (R Z349 u67 67) u69 69) u72 72)⟩,⟨(R u8 Z1204 8),(R Z6462 u104 104),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u101 Z2310 101),(R Z7466 u104 104),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R Z3101 u108 108)⟩,⟨⟨Z640,Z4676,Z640,Z640⟩,⟨(R u91 Z1423 91),Z6930,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R Z2486 u104 104) u108 108),(R (R (R Z7710 u30 30) u94 94) u104 104),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,(R u56 Z3284 56)⟩,⟨⟨Z777,Z5164,Z777,Z777⟩,⟨Z1786,Z7034,Z1786,Z1786⟩,Z2683,Z3615⟩,⟨⟨(R Z1012 u4 4),Z5772,(R Z1012 u4 4),(R Z1012 u4 4)⟩,⟨(R u37 Z1973 37),(R (R Z7244 u30 30) u94 94),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u56 Z2872 56),Z3881⟩⟩,⟨⟨⟨(R u1 Z415 1),Z4432,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1250 u72 72) u120 120),(R Z6536 u98 98),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z2355,(R (R Z7523 u98 98) u104 104),Z2355,Z2355⟩,Z3172⟩,⟨⟨Z676,Z5033,Z676,Z676⟩,⟨(R u27 Z1558 27),Z6957,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2562,(R Z7739 u98 98),Z2562,Z2562⟩,Z3317⟩,⟨⟨Z816,Z5201,Z816,Z816⟩,⟨(R u44 Z1826 44),Z7081,(R u44 Z1826 44),(R u44 Z1826 44)⟩,(R u101 (R u85 Z2736 85) 101),Z3666⟩,⟨⟨(R u68 Z1034 68),Z5855,(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨Z2112,(R Z7297 u98 98),Z2112,Z2112⟩,(R u121 Z2933 121),Z4124⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4216,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u85 Z1127 85),Z6122,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z2222,(R Z7401 u98 98),Z2222,Z2222⟩,(R u57 Z2955 57)⟩,⟨⟨Z498,Z4532,Z498,Z498⟩,⟨(R u27 Z1363 27),Z6704,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2424,(R Z7643 u98 98),Z2424,Z2424⟩,Z3233⟩,⟨⟨(R Z722 u94 94),Z5099,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R Z1630 u30 30),(R (R Z6993 u98 98) u104 104),(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨Z2639,(R Z7807 u104 104),Z2639,Z2639⟩,Z3446⟩,⟨⟨Z906,Z5400,Z906,Z906⟩,⟨(R u101 Z1898 101),(R (R Z7127 u30 30) u94 94),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R Z2803 u120 120),Z3783⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u69 69) u72 72),Z4288,(R (R (R Z294 u66 66) u69 69) u72 72),(R (R (R Z294 u66 66) u69 69) u72 72)⟩,⟨(R u85 Z1178 85),(R (R Z6306 u30 30) u94 94),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u44 Z2242 44),(R (R Z7442 u30 30) u94 94),(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u44 Z578 44),Z4616,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u91 Z1392 91),(R Z6907 u98 98),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u44 Z2446 44),(R (R (R Z7692 u30 30) u94 94) u98 98),(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3270⟩,⟨⟨Z760,Z5136,Z760,Z760⟩,⟨(R u37 (R u1 Z1666 1) 37),Z7022,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u56 Z2659 56),Z7849,(R u56 Z2659 56),(R u56 Z2659 56)⟩,Z3568⟩,⟨⟨(R u27 Z941 27),Z5494,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1940 101),Z7199,(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R u56 Z2860 56),Z3860⟩⟩,⟨⟨⟨(R u8 Z356 8),Z4380,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u56 Z1210 56),(R (R (R Z6494 u30 30) u94 94) u98 98),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u101 Z2322 101),Z7486,(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u57 Z3106 57)⟩,⟨⟨Z647,Z4700,Z647,Z647⟩,⟨(R u91 Z1427 91),(R Z6936 u98 98),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u121 Z2516 121),(R (R Z7720 u30 30) u94 94),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3296⟩,⟨⟨(R u8 Z788 8),Z5175,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨Z1797,Z7041,Z1797,Z1797⟩,Z2693,Z3632⟩,⟨⟨Z1016,Z5780,Z1016,Z1016⟩,⟨(R u101 Z1997 101),(R Z7251 u98 98),(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u56 Z2876 56),Z4052⟩⟩,⟨⟨⟨(R u65 Z443 65),Z4448,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z6554 u98 98),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2374,(R Z7531 u104 104),Z2374,Z2374⟩,(R Z3182 u30 30)⟩,⟨⟨Z684,Z5064,Z684,Z684⟩,⟨(R u27 Z1565 27),Z6973,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2574,(R (R Z7746 u98 98) u104 104),Z2574,Z2574⟩,Z3372⟩,⟨⟨(R Z825 u72 72),Z5282,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u44 Z1835 44),(R (R Z7107 u30 30) u94 94),(R u44 Z1835 44),(R u44 Z1835 44)⟩,(R u101 (R u85 Z2745 85) 101),Z3726⟩,⟨⟨(R u85 Z1070 85),Z6030,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u44 Z2132 44),(R Z7312 u104 104),(R u44 Z2132 44),(R u44 Z2132 44)⟩,(R u121 Z2939 121),Z4140⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4164,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z6056,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R Z2168 u98 98),(R (R Z7348 u30 30) u94 94),(R Z2168 u98 98),(R Z2168 u98 98)⟩,(R u121 Z2944 121)⟩,⟨⟨Z472,Z4472,Z472,Z472⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z6564 u98 98),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2380,(R Z7543 u104 104),Z2380,Z2380⟩,Z3195⟩,⟨⟨Z701,Z5072,Z701,Z701⟩,⟨(R u91 Z1584 91),Z6980,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2590 u98 98),(R Z7765 u98 98),(R Z2590 u98 98),(R Z2590 u98 98)⟩,Z3382⟩,⟨⟨(R u65 Z859 65),Z5356,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u37 Z1879 37),Z7114,(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2758,Z3745⟩⟩,⟨⟨⟨(R (R u68 (R (R Z189 u66 66) u67 67) 68) u72 72),Z4236,(R (R u68 (R (R Z189 u66 66) u67 67) 68) u72 72),(R (R u68 (R (R Z189 u66 66) u67 67) 68) u72 72)⟩,⟨Z1137,(R Z6140 u104 104),Z1137,Z1137⟩,⟨(R u44 Z2228 44),(R Z7426 u104 104),(R u44 Z2228 44),(R u44 Z2228 44)⟩,(R u121 Z2976 121)⟩,⟨⟨(R Z510 u66 66),Z4564,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u91 Z1379 91),(R (R Z6890 u30 30) u94 94),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2433,Z7656,Z2433,Z2433⟩,Z3245⟩,⟨⟨Z733,Z5107,Z733,Z733⟩,⟨Z1642,(R Z7001 u104 104),Z1642,Z1642⟩,⟨Z2646,(R Z7812 u104 104),Z2646,Z2646⟩,Z3510⟩,⟨⟨Z918,Z5407,Z918,Z918⟩,⟨(R u37 Z1906 37),Z7140,(R u37 Z1906 37),(R u37 Z1906 37)⟩,(R u56 Z2813 56),Z3816⟩⟩,⟨⟨⟨Z300,Z4312,Z300,Z300⟩,⟨Z1184,Z6334,Z1184,Z1184⟩,⟨(R u37 Z2278 37),(R Z7449 u98 98),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3052⟩,⟨⟨(R u68 Z602 68),Z4644,(R u68 Z602 68),(R u68 Z602 68)⟩,⟨(R u27 Z1398 27),Z6915,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u44 Z2453 44),(R (R (R Z7697 u30 30) u94 94) u104 104),(R u44 Z2453 44),(R u44 Z2453 44)⟩,(R u56 Z3275 56)⟩,⟨⟨Z768,Z5154,Z768,Z768⟩,⟨Z1726,Z7027,Z1726,Z1726⟩,(R u56 Z2665 56),Z3577⟩,⟨⟨(R u91 Z973 91),Z5558,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1960 37),(R (R Z7227 u30 30) u94 94),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u56 Z2865 56),Z3868⟩⟩,⟨⟨⟨(R u8 Z367 8),Z4400,(R u8 Z367 8),(R u8 Z367 8)⟩,⟨(R u56 (R u8 Z1220 8) 56),(R (R (R Z6504 u30 30) u94 94) u104 104),(R u56 (R u8 Z1220 8) 56),(R u56 (R u8 Z1220 8) 56)⟩,⟨Z2342,(R (R (R Z7512 u30 30) u94 94) u98 98),Z2342,Z2342⟩,(R u121 Z3137 121)⟩,⟨⟨(R Z668 u69 69),Z4732,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R (R Z1469 u21 21) u30 30),Z6947,(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,⟨Z2541,(R (R Z7726 u30 30) u94 94),Z2541,Z2541⟩,Z3306⟩,⟨⟨(R u8 Z797 8),Z5181,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R Z1817 u67 67),Z7070,(R Z1817 u67 67),(R Z1817 u67 67)⟩,(R Z2699 u120 120),Z3641⟩,⟨⟨Z1026,Z5805,Z1026,Z1026⟩,⟨(R u8 Z2029 8),(R Z7269 u104 104),(R u8 Z2029 8),(R u8 Z2029 8)⟩,(R u56 Z2882 56),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4184,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1107,(R Z6070 u104 104),Z1107,Z1107⟩,⟨Z2196,(R (R Z7352 u30 30) u94 94),Z2196,Z2196⟩,(R u57 Z2948 57)⟩,⟨⟨Z483,Z4504,Z483,Z483⟩,⟨(R Z1330 u30 30),(R Z6620 u104 104),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2389,(R (R (R Z7635 u30 30) u94 94) u104 104),Z2389,Z2389⟩,Z3205⟩,⟨⟨Z708,Z5082,Z708,Z708⟩,⟨(R u91 Z1591 91),(R (R Z6986 u30 30) u94 94),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2594,(R Z7772 u104 104),Z2594,Z2594⟩,Z3415⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z5379,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u101 Z1889 101),(R (R Z7119 u30 30) u94 94),(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u56 Z2766 56),Z3753⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z4256,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1158,Z6210,Z1158,Z1158⟩,⟨(R u44 Z2235 44),(R (R (R Z7434 u30 30) u94 94) u98 98),(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u91 Z544 91),Z4584,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1383 91),Z6895,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2437,(R Z7665 u104 104),Z2437,Z2437⟩,Z3262⟩,⟨⟨Z752,Z5112,Z752,Z752⟩,⟨Z1652,Z7007,Z1652,Z1652⟩,⟨Z2651,Z7836,Z2651,Z2651⟩,Z3538⟩,⟨⟨Z927,Z5421,Z927,Z927⟩,⟨(R u37 Z1910 37),Z7162,(R u37 Z1910 37),(R u37 Z1910 37)⟩,Z2850,Z3829⟩⟩,⟨⟨⟨Z346,Z4344,Z346,Z346⟩,⟨Z1193,(R Z6372 u104 104),Z1193,Z1193⟩,⟨(R u37 Z2291 37),(R Z7463 u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3096⟩,⟨⟨(R Z614 u108 108),Z4664,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u27 Z1403 27),(R Z6924 u104 104),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2477,(R (R (R Z7707 u30 30) u94 94) u104 104),Z2477,Z2477⟩,(R u56 Z3281 56)⟩,⟨⟨Z773,Z5159,Z773,Z773⟩,⟨Z1737,Z7031,Z1737,Z1737⟩,Z2677,Z3596⟩,⟨⟨Z989,Z5695,Z989,Z989⟩,⟨(R u37 Z1970 37),(R (R (R Z7240 u30 30) u94 94) u104 104),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u56 Z2869 56),Z3876⟩⟩,⟨⟨⟨Z406,Z4420,Z406,Z406⟩,⟨Z1232,(R (R Z6528 u30 30) u94 94),Z1232,Z1232⟩,⟨Z2351,(R (R Z7518 u30 30) u94 94),Z2351,Z2351⟩,(R u121 Z3150 121)⟩,⟨⟨Z672,Z5022,Z672,Z672⟩,⟨(R Z1496 u94 94),Z6953,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2554,(R (R Z7732 u30 30) u94 94),Z2554,Z2554⟩,(R Z3314 u120 120)⟩,⟨⟨Z810,Z5191,Z810,Z810⟩,⟨Z1821,Z7077,Z1821,Z1821⟩,(R u37 Z2708 37),Z3661⟩,⟨⟨(R u68 Z1031 68),Z5845,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R u121 Z2093 121),Z7292,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2930 121),Z4112⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4200,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u85 Z1122 85),Z6096,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R Z2219 u108 108),Z7397,(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u57 Z2952 57)⟩,⟨⟨Z488,Z4520,Z488,Z488⟩,⟨(R Z1354 u94 94),Z6668,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2414,(R (R Z7640 u30 30) u94 94),Z2414,Z2414⟩,(R Z3209 u94 94)⟩,⟨⟨(R Z718 u94 94),Z5087,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u91 Z1598 91),(R (R Z6990 u30 30) u94 94),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2618,Z7789,Z2618,Z2618⟩,Z3441⟩,⟨⟨Z896,Z5388,Z896,Z896⟩,⟨(R u101 Z1894 101),(R (R Z7124 u30 30) u94 94),(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R Z2800 u120 120),Z3773⟩⟩,⟨⟨⟨(R u8 Z261 8),Z4272,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u85 Z1175 85),Z6296,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u44 Z2239 44),(R (R Z7439 u30 30) u94 94),(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u91 Z557 91),Z4600,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1389 91),Z6900,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u44 Z2441 44),(R (R (R Z7688 u30 30) u94 94) u98 98),(R u44 Z2441 44),(R u44 Z2441 44)⟩,(R u56 Z3266 56)⟩,⟨⟨Z757,Z5131,Z757,Z757⟩,⟨(R Z1656 u94 94),(R Z7012 u104 104),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2655,Z7842,Z2655,Z2655⟩,Z3563⟩,⟨⟨(R Z934 u66 66),Z5472,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R u37 Z1914 37),Z7188,(R u37 Z1914 37),(R u37 Z1914 37)⟩,(R Z2856 u120 120),Z3854⟩⟩,⟨⟨⟨(R (R Z350 u69 69) u72 72),Z4364,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨(R u8 Z1207 8),(R Z6464 u104 104),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u101 Z2311 101),Z7475,(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R Z3102 u108 108)⟩,⟨⟨Z642,Z4684,Z642,Z642⟩,⟨(R u91 Z1424 91),Z6931,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R (R Z2487 u104 104) u108 108),(R (R (R Z7711 u30 30) u94 94) u104 104),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,Z3291⟩,⟨⟨(R u8 Z779 8),Z5165,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨Z1787,Z7035,Z1787,Z1787⟩,Z2687,Z3616⟩,⟨⟨(R Z1013 u4 4),Z5774,(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨(R u37 Z1974 37),(R (R Z7245 u30 30) u94 94),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u56 Z2873 56),Z3883⟩⟩,⟨⟨⟨(R u1 Z424 1),Z4436,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R Z6538 u98 98) u104 104),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2367,(R Z7525 u98 98),Z2367,Z2367⟩,Z3175⟩,⟨⟨Z678,Z5039,Z678,Z678⟩,⟨(R u27 Z1559 27),Z6958,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2563,(R (R Z7743 u98 98) u104 104),Z2563,Z2563⟩,Z3337⟩,⟨⟨Z819,Z5205,Z819,Z819⟩,⟨(R u44 Z1829 44),Z7083,(R u44 Z1829 44),(R u44 Z1829 44)⟩,(R u101 Z2738 101),Z3670⟩,⟨⟨(R u68 Z1035 68),Z5856,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨Z2117,Z7303,Z2117,Z2117⟩,(R u121 Z2935 121),Z4128⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4220,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u85 Z1128 85),Z6124,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u44 Z2224 44),Z7406,(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R u57 Z2956 57)⟩,⟨⟨Z501,Z4536,Z501,Z501⟩,⟨(R u27 Z1364 27),Z6710,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2429,(R (R Z7644 u98 98) u104 104),Z2429,Z2429⟩,Z3234⟩,⟨⟨(R Z723 u94 94),Z5100,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1631,(R Z6995 u98 98),Z1631,Z1631⟩,⟨Z2641,(R Z7808 u104 104),Z2641,Z2641⟩,Z3449⟩,⟨⟨Z907,Z5401,Z907,Z907⟩,⟨(R u101 Z1899 101),(R (R Z7129 u98 98) u104 104),(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z2804,Z3784⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u72 72),Z4292,(R (R (R Z295 u66 66) u69 69) u72 72),(R (R (R Z295 u66 66) u69 69) u72 72)⟩,⟨Z1180,(R (R Z6308 u30 30) u94 94),Z1180,Z1180⟩,⟨(R u44 Z2245 44),(R (R Z7443 u30 30) u94 94),(R u44 Z2245 44),(R u44 Z2245 44)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R Z586 u4 4),Z4620,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨(R u91 Z1393 91),(R Z6909 u104 104),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u44 Z2447 44),(R (R (R Z7693 u30 30) u94 94) u98 98),(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3271⟩,⟨⟨Z761,Z5148,Z761,Z761⟩,⟨(R u37 (R u1 Z1672 1) 37),Z7023,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u56 Z2660 56),Z3569⟩,⟨⟨(R u27 Z945 27),Z5496,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1941 101),Z7200,(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u56 Z2861 56),Z3861⟩⟩,⟨⟨⟨(R u8 Z357 8),Z4384,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u56 (R u8 Z1211 8) 56),(R (R (R Z6496 u30 30) u94 94) u98 98),(R u56 (R u8 Z1211 8) 56),(R u56 (R u8 Z1211 8) 56)⟩,⟨Z2329,(R (R Z7501 u30 30) u94 94),Z2329,Z2329⟩,(R u57 Z3112 57)⟩,⟨⟨Z656,Z4704,Z656,Z656⟩,⟨(R u91 Z1428 91),(R Z6938 u104 104),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u121 Z2519 121),(R (R Z7721 u30 30) u94 94),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3297⟩,⟨⟨(R u8 Z791 8),Z5176,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨Z1799,(R (R Z7042 u30 30) u94 94),Z1799,Z1799⟩,(R Z2694 u120 120),Z3633⟩,⟨⟨(R u68 Z1018 68),Z5789,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u101 Z1998 101),(R Z7253 u98 98),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u56 Z2877 56),Z4060⟩⟩,⟨⟨⟨Z455,Z4452,Z455,Z455⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z6556 u98 98),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2376,Z7535,Z2376,Z2376⟩,(R Z3184 u30 30)⟩,⟨⟨Z686,Z5065,Z686,Z686⟩,⟨(R u27 Z1566 27),Z6976,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2578,(R Z7761 u98 98),Z2578,Z2578⟩,Z3375⟩,⟨⟨(R Z827 u72 72),Z5292,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u68 Z1854 68),(R Z7108 u98 98),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u101 (R u85 Z2746 85) 101),Z3727⟩,⟨⟨(R u85 Z1073 85),Z6032,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨Z2135,(R (R Z7332 u30 30) u94 94),Z2135,Z2135⟩,(R u121 Z2940 121),Z4148⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25265 ok25265)
