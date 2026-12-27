import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1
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
private def s41043 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326229) (lf 57349) (lf 57349)) (node (lf 7084274890716363292816) (lf 9150548916650155622428) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 139101174472885) (lf 12013797408) (lf 139101174472885) (lf 139101174472885)) (node (lf 8255283307) (lf 90169885884436) (lf 8255283307) (lf 8255283307))) (node (node (lf 927837191354318991) (lf 3277149) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 15772115117) (lf 9150449846254446313516) (lf 15772115117) (lf 15772115117)) (node (lf 22012559440) (lf 1044949474772582480) (lf 22012559440) (lf 22012559440)) (node (lf 62129856716849) (lf 8781496940485470027802) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10805780629) (lf 1035913685866692636) (lf 10805780629) (lf 10805780629)) (node (lf 62126769446953) (lf 9371954901322555981888) (lf 62126769446953) (lf 62126769446953)) (node (lf 6241869907) (lf 8707583855704349605900) (lf 6241869907) (lf 6241869907)) (node (lf 140754200477880) (lf 8707908125872637149216) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 8117414157133615890572) (lf 1135039057157390448) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 3825639465) (lf 1112473779885522958) (lf 3825639465) (lf 3825639465)) (node (lf 6510321745) (lf 6936696425724523053070) (lf 6510321745) (lf 6510321745)) (node (lf 70927023808625) (lf 8560280145480326545468) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 10872832134) (lf 3227941) (lf 10872832134) (lf 10872832134)) (node (lf 88253503491431971867082756) (lf 7895981169550786134046) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8523341883) (lf 1062947929356861476) (lf 8523341883) (lf 8523341883)) (node (lf 13429788193594314407980) (lf 8781496937186935144468) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 114910844559501) (lf 3285391) (lf 114910844559501) (lf 114910844559501)) (node (lf 59926403915789) (lf 9372080991117006307372) (lf 59926403915789) (lf 59926403915789)) (node (lf 6375989263) (lf 1062971569863491678) (lf 6375989263) (lf 6375989263)) (node (lf 132507192074449) (lf 8781641055673546145818) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 981886983952629915) (lf 1035920282936459304) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 106114751733905) (lf 9372081014206750490710) (lf 106114751733905) (lf 106114751733905)) (node (lf 1567320846489067610) (lf 8117414146134136815628) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 2072701) (lf 122056797306916) (lf 2072701) (lf 2072701))) (node (node (lf 122606352326807) (lf 6641602569237720039448) (lf 122606352326807) (lf 122606352326807)) (node (lf 16711622809) (lf 1112518859862933518) (lf 16711622809) (lf 16711622809)) (node (lf 141302345474257) (lf 96766553096206) (lf 141302345474257) (lf 141302345474257)) (node (lf 116061638510497148659695712) (lf 129757271130206) (lf 116061638510497148659695712) (lf 116061638510497148659695712)))) (node (node (node (lf 10201727110) (lf 3424565) (lf 10201727110) (lf 10201727110)) (node (lf 11342766243) (lf 9150368779262130241576) (lf 11342766243) (lf 11342766243)) (node (lf 35738222010401) (lf 1112511165563125808) (lf 35738222010401) (lf 35738222010401)) (node (lf 69826438324327) (lf 8781641052375011262484) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1220629) (lf 3359103) (lf 1220629) (lf 1220629)) (node (lf 130304812916909) (lf 9150620984139798331438) (lf 130304812916909) (lf 130304812916909)) (node (lf 131956429430990) (lf 8559928838321111941132) (lf 131956429430990) (lf 131956429430990)) (node (lf 8892402629997261095088) (lf 9445471644047699640352) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 51129505521685) (lf 963865987433283630) (lf 51129505521685) (lf 51129505521685)) (node (lf 1466515) (lf 2023475) (lf 1466515) (lf 1466515)) (node (lf 69825498701855) (lf 9445669791436188024844) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304224653501) (lf 9445804912619148918820) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 8191210140077751713934) (lf 6346436651858344083484) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 9224227824150620029082) (lf 990890334245060628) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15906660517) (lf 8117504219226196017166) (lf 15906660517) (lf 15906660517)) (node (lf 141304224686305) (lf 8781650092559614853200) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 94568470151309) (lf 3473729) (lf 94568470151309) (lf 94568470151309)) (node (lf 11342766245) (lf 9150666016837537234984) (lf 11342766245) (lf 11342766245)) (node (lf 106115557105825) (lf 14765416540) (lf 106115557105825) (lf 106115557105825)) (node (lf 9372026984762366017742) (lf 8117306067439661121562) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 5838659603) (lf 1135001672419401772) (lf 5838659603) (lf 5838659603)) (node (lf 105015240155279) (lf 8265006138411358617658) (lf 105015240155279) (lf 105015240155279)) (node (lf 6376054867) (lf 6936669403027247153164) (lf 6376054867) (lf 6376054867)) (node (lf 8389599349) (lf 129753110380576) (lf 8389599349) (lf 8389599349))) (node (node (lf 121506572230797) (lf 1008911879311720512) (lf 121506572230797) (lf 121506572230797)) (node (lf 1564857) (lf 16577036300) (lf 1564857) (lf 1564857)) (node (lf 8265145767599913156766) (lf 8191020979543525720078) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 141304358887647) (lf 8191345257408394657840) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 88521357598865) (lf 7084333436405832597532) (lf 88521357598865) (lf 88521357598865)) (node (lf 68723839311917) (lf 16577151002) (lf 68723839311917) (lf 68723839311917)) (node (lf 8121032807) (lf 6493947549655459119124) (lf 8121032807) (lf 8121032807)) (node (lf 3178765) (lf 9445777922907221852254) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 548869) (lf 3244315) (lf 548869) (lf 548869)) (node (lf 8265006124671624741008) (lf 9371954881531346681884) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 139100905906333) (lf 990890335050367008) (lf 139100905906333) (lf 139100905906333)) (node (lf 1941739) (lf 8707601874500905631764) (lf 1941739) (lf 1941739))) (node (node (lf 97316511015053) (lf 3211615) (lf 97316511015053) (lf 97316511015053)) (node (lf 128655344124076) (lf 8855401020266358947884) (lf 128655344124076) (lf 128655344124076)) (node (lf 745539) (lf 1071971072536854608) (lf 745539) (lf 745539)) (node (lf 70926084186193) (lf 127553684439066) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 828750302635278484) (lf 864777999537930270) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 11216124835161333678124) (lf 9298239982621621616704) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14967087323) (lf 6936714439023520940044) (lf 14967087323) (lf 14967087323)) (node (lf 8389615675) (lf 96768029491236) (lf 8389615675) (lf 8389615675))) (node (node (lf 52229017165851) (lf 1144052853481914492) (lf 52229017165851) (lf 52229017165851)) (node (lf 4362543129) (lf 806241099852414990) (lf 4362543129) (lf 4362543129)) (node (lf 53332555735073) (lf 8191075022739054264334) (lf 53332555735073) (lf 53332555735073)) (node (lf 70927023743041) (lf 120960238452816) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 1105927) (lf 3375401) (lf 1105927) (lf 1105927)) (node (lf 10773132750418941878276) (lf 7084333437505344225310) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 12953575611) (lf 1112492473865175088) (lf 12953575611) (lf 12953575611)) (node (lf 15906726061) (lf 127553281785876) (lf 15906726061) (lf 15906726061))) (node (node (lf 114910844690577) (lf 3424627) (lf 114910844690577) (lf 114910844690577)) (node (lf 12685025453) (lf 9297969756748374245422) (lf 12685025453) (lf 12685025453)) (node (lf 14027448463) (lf 1153043562411065438) (lf 14027448463) (lf 14027448463)) (node (lf 132507191877809) (lf 8781650062872800903194) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 18143888236565) (lf 783720902826508332) (lf 18143888236565) (lf 18143888236565)) (node (lf 8855301943827497320616) (lf 9298240000213807661152) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1567320846489067548) (lf 114358605185036) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 70926889361469) (lf 140748495257636) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 87421577519247) (lf 9150548914451132366872) (lf 87421577519247) (lf 87421577519247)) (node (lf 11585104751533025091634) (lf 806229005626982420) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 1153045214564942032) (lf 8707655914397899292686) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 141304359002361) (lf 130857453863016) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 106507) (lf 3424567) (lf 106507) (lf 106507)) (node (lf 11745419427) (lf 9297969753449839362088) (lf 11745419427) (lf 11745419427)) (node (lf 35737953509409) (lf 1112519961656279088) (lf 35737953509409) (lf 35737953509409)) (node (lf 110621361578709332567834702) (lf 8781650059574266019860) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 10182836931263069331474) (lf 3506559) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 130303739076749) (lf 7084387492795500675124) (lf 130303739076749) (lf 130303739076749)) (node (lf 131956429430928) (lf 5903624713299868942348) (lf 131956429430928) (lf 131956429430928)) (node (lf 111830139851395718072385586) (lf 8560081971703559094304) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 33537050976269) (lf 1116988374764159022) (lf 33537050976269) (lf 33537050976269)) (node (lf 93091568025198314593337364) (lf 806229005090111500) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 105784551419033653416149022) (lf 8781650055176219508748) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 1153060609606910140) (lf 114361021104176) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 53328528777241) (lf 8486258964412544385052) (lf 53328528777241) (lf 53328528777241)) (node (lf 35738222026781) (lf 1071955127537877012) (lf 35738222026781) (lf 35738222026781)) (node (lf 1941669) (lf 8781587005880947834894) (lf 1941669) (lf 1941669)) (node (lf 141303956119745) (lf 9445777915210640457808) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 9961448981879698046982) (lf 3490121) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 11879653541) (lf 7895990184446622285868) (lf 11879653541) (lf 11879653541)) (node (lf 141300197695665) (lf 15570722920) (lf 141300197695665) (lf 141300197695665)) (node (lf 9372026984762097385646) (lf 6936768489915630878746) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 14429659287) (lf 702645114417414168) (lf 14429659287) (lf 14429659287)) (node (lf 16040452263) (lf 9371810782835944980538) (lf 16040452263) (lf 16040452263)) (node (lf 135254830145686) (lf 8191048000041778364428) (lf 135254830145686) (lf 135254830145686)) (node (lf 1040503) (lf 8191291205416773091360) (lf 1040503) (lf 1040503))) (node (node (lf 121506840682645) (lf 1144019868133081152) (lf 121506840682645) (lf 121506840682645)) (node (lf 1564851) (lf 999897532962947084) (lf 1564851) (lf 1564851)) (node (lf 9371950412022486253726) (lf 9445399576558056931342) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 140204578824383) (lf 8560289146082511536176) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 123705863954577) (lf 7084360458003596869660) (lf 123705863954577) (lf 123705863954577)) (node (lf 68723570810909) (lf 1112511164086730778) (lf 68723570810909) (lf 68723570810909)) (node (lf 8121032745) (lf 8117261028144852451348) (lf 8121032745) (lf 8121032745)) (node (lf 3293453) (lf 8781713156148537688168) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 548871) (lf 3490079) (lf 548871) (lf 548871)) (node (lf 1351843) (lf 9372026939125384740892) (lf 1351843) (lf 1351843)) (node (lf 9298023808194401632412) (lf 1153019921635999776) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1925347) (lf 8117360107336654782484) (lf 1925347) (lf 1925347))) (node (node (lf 14026940559) (lf 3514795) (lf 14026940559) (lf 14026940559)) (node (lf 33538393350181) (lf 9150593961442522431532) (lf 33538393350181) (lf 33538393350181)) (node (lf 1925327) (lf 1112511168515915868) (lf 1925327) (lf 1925327)) (node (lf 70926084153393) (lf 8117504225823265783834) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 85232590957989897477251082) (lf 1116979578671136798) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 106114751783081) (lf 9372081002112122585152) (lf 106114751783081) (lf 106114751783081)) (node (lf 14967070931) (lf 8781388846397831544844) (lf 14967070931) (lf 14967070931)) (node (lf 16980599019) (lf 8707655926492527198244) (lf 16980599019) (lf 16980599019))) (node (node (lf 52228882915343) (lf 6641530511643681980440) (lf 52228882915343) (lf 52228882915343)) (node (lf 12416622761) (lf 9530433550) (lf 12416622761) (lf 12416622761)) (node (lf 8657838113) (lf 9445453619753585475598) (lf 8657838113) (lf 8657838113)) (node (lf 70926889590849) (lf 130855843250256) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 1237127) (lf 3457325) (lf 1237127) (lf 1237127)) (node (lf 99517413531813) (lf 8265006123018195828766) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819325103) (lf 16577331248) (lf 12819325103) (lf 12819325103)) (node (lf 1135039063399415980) (lf 8117504222524730900500) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 1812111379) (lf 3449251) (lf 1812111379) (lf 1812111379)) (node (lf 11611185293) (lf 8486367060699206123566) (lf 11611185293) (lf 11611185293)) (node (lf 1071978771065200782) (lf 1112519965414375528) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 141303419347121) (lf 8781713113267584204826) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 15944730714125) (lf 1008900884195442732) (lf 15944730714125) (lf 15944730714125)) (node (lf 8855301943827363070096) (lf 9372081019704308629600) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 16980386013) (lf 129751768203276) (lf 16980386013) (lf 16980386013)) (node (lf 114852675792889672658419772) (lf 8781587017975575740452) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 122608365592731) (lf 9150666008041444212760) (lf 122608365592731) (lf 122608365592731)) (node (lf 138001528627387) (lf 806241100255068180) (lf 138001528627387) (lf 138001528627387)) (node (lf 1153045214564843680) (lf 8560136005003482988558) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 141304358969569) (lf 140753461313646) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 1206980094170578948) (lf 3522875) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 15503515783) (lf 9150449844055423057960) (lf 15503515783) (lf 15503515783)) (node (lf 96718788228421268288241696) (lf 990895284127760444) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 132507192090799) (lf 6936696432321592819738) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 99516339626131) (lf 3309953) (lf 99516339626131) (lf 99516339626131)) (node (lf 61026184060943) (lf 8265006135112823734324) (lf 61026184060943) (lf 61026184060943)) (node (lf 14698602707) (lf 7674512144379207122956) (lf 14698602707) (lf 14698602707)) (node (lf 2023603) (lf 8117414157129253093408) (lf 2023603) (lf 2023603))) (node (node (lf 88521223397525) (lf 1080962876280012852) (lf 88521223397525) (lf 88521223397525)) (node (lf 103915996881045) (lf 806234502648332300) (lf 103915996881045) (lf 103915996881045)) (node (lf 123710025195679) (lf 9445777877827245113356) (lf 123710025195679) (lf 123710025195679)) (node (lf 2089087) (lf 129754184122416) (lf 2089087) (lf 2089087))) (node (node (lf 10625756950164884652056) (lf 6641602571436743295004) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 68723570860085) (lf 806234503587856410) (lf 68723570860085) (lf 68723570860085)) (node (lf 131407143526567) (lf 9445723835731228196878) (lf 131407143526567) (lf 131407143526567)) (node (lf 9482770506747171569856) (lf 8560289170271767347292) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 81605370723245044522893318) (lf 3178833) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 128105521225897) (lf 7896017206044386557996) (lf 128105521225897) (lf 128105521225897)) (node (lf 9445602264933595545776) (lf 15972810803) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 70926084202605) (lf 8191147086930162090010) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 14429708439) (lf 963853892805378072) (lf 14429708439) (lf 14429708439)) (node (lf 131403384938639) (lf 9298239979323086733370) (lf 131403384938639) (lf 131403384938639)) (node (lf 712729) (lf 9445426597056309575692) (lf 712729) (lf 712729)) (node (lf 2089207) (lf 9445669802431304302624) (lf 2089207) (lf 2089207))) (node (node (lf 103914386137229) (lf 1117010364996714582) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564823) (lf 1112516660705427468) (lf 1564823) (lf 1564823)) (node (lf 70925010329693) (lf 7674539167076483022862) (lf 70925010329693) (lf 70925010329693)) (node (lf 9445881521099733975230) (lf 8781695110963702595632) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 123705863938201) (lf 7084387479601361141788) (lf 123705863938201) (lf 123705863938201)) (node (lf 95509714830349899516968988) (lf 1112518860668239898) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 16712081641) (lf 6936696429023057936404) (lf 16712081641) (lf 16712081641)) (lf 3260687)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277089) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 6420223629252828135454) (lf 1351717) (lf 1351717)) (node (lf 4362592303) (lf 12013830180) (lf 4362592303) (lf 4362592303)) (node (lf 68726792478765) (lf 8781442893991406600212) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 11879456909) (lf 3260781) (lf 11879456909) (lf 11879456909)) (node (lf 59927477755949) (lf 9298239971626505338924) (lf 59927477755949) (lf 59927477755949)) (node (lf 6376005711) (lf 1112519964609069148) (lf 6376005711) (lf 6376005711)) (node (lf 141303419363565) (lf 8781587012478017601562) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 102815008776339) (lf 783718703803252776) (lf 102815008776339) (lf 102815008776339)) (node (lf 132503030849681) (lf 9150621006130030886998) (lf 132503030849681) (lf 132503030849681)) (node (lf 16846119067) (lf 8191147079233580695564) (lf 16846119067) (lf 16846119067)) (node (lf 17114816731) (lf 8707709969688055742500) (lf 17114816731) (lf 17114816731))) (node (node (lf 88521357615247) (lf 8855139800492854706200) (lf 88521357615247) (lf 88521357615247)) (node (lf 12953526425) (lf 990890333842407438) (lf 12953526425) (lf 12953526425)) (node (lf 123710025212065) (lf 8191093037137563779086) (lf 123710025212065) (lf 123710025212065)) (node (lf 70926621089889) (lf 129757136912476) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 10268844167) (lf 3309873) (lf 10268844167) (lf 10268844167)) (node (lf 810742502202319010) (lf 9298239963929923944478) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 17114325167) (lf 1112503468981616688) (lf 17114325167) (lf 17114325167)) (node (lf 62129856929839) (lf 8781587009179482718228) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 10403111059) (lf 3219847) (lf 10403111059) (lf 10403111059)) (node (lf 15906218125) (lf 8855446057362144362542) (lf 15906218125) (lf 15906218125)) (node (lf 1513271053890756686) (lf 1153052358504087662) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 132506789224625) (lf 90170691190816) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 51129237069837) (lf 1135001673762045996) (lf 51129237069837) (lf 51129237069837)) (node (lf 417811) (lf 9298276037806919712880) (lf 417811) (lf 417811)) (node (lf 1135030266232520860) (lf 8191291194421656813580) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 139105067180253) (lf 8781641061171104284708) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 8191075032088930599054) (lf 7895918118056491204636) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12819325083) (lf 12013699092) (lf 12819325083) (lf 12819325083)) (node (lf 1859747) (lf 127552879132686) (lf 1859747) (lf 1859747)) (node (lf 141304358772929) (lf 8781641085360360095824) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 95118293082253) (lf 3326269) (lf 95118293082253) (lf 95118293082253)) (node (lf 57728186064937) (lf 9150593959243499175976) (lf 57728186064937) (lf 57728186064937)) (node (lf 141300197744817) (lf 1071960077420576828) (lf 141300197744817) (lf 141300197744817)) (node (lf 132507191861423) (lf 6493992588950267789338) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 12147957909) (lf 774704902311346204) (lf 12147957909) (lf 12147957909)) (node (lf 11879702671) (lf 8855446060660679245876) (lf 11879702671) (lf 11879702671)) (node (lf 14832787605) (lf 8781316788803793485836) (lf 14832787605) (lf 14832787605)) (node (lf 1859795) (lf 114359947362336) (lf 1859795) (lf 1859795))) (node (node (lf 86322065875085) (lf 1008908580776837178) (lf 86322065875085) (lf 86322065875085)) (node (lf 828761849185206420) (lf 1112492471449255948) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 123710025097375) (lf 6051198666989325418510) (lf 123710025097375) (lf 123710025097375)) (node (lf 115457138711704186634616894) (lf 8191291214212866113584) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 10625756967207516209176) (lf 8264916049926136627228) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 35738221977645) (lf 846775146571595802) (lf 35738221977645) (lf 35738221977645)) (node (lf 1108016365787996326) (lf 9445777878926756741134) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3162371) (lf 8781713149551467921500) (lf 3162371) (lf 3162371)))) (node (node (node (lf 113811198828687) (lf 3342673) (lf 113811198828687) (lf 113811198828687)) (node (lf 11745468579) (lf 7084387488397454164012) (lf 11745468579) (lf 11745468579)) (node (lf 9445602263833815416992) (lf 17181892736) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 62129856913489) (lf 103364428267546) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 2214797333) (lf 711654512695427100) (lf 2214797333) (lf 2214797333)) (node (lf 35737416622121) (lf 9371909865326282195008) (lf 35737416622121) (lf 35737416622121)) (node (lf 8120967193) (lf 7674566187574735667212) (lf 8120967193) (lf 8120967193)) (node (lf 113643749955258445950943288) (lf 8781641058972081029152) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 8117288054694580748428) (lf 1135030261064368224) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 2023575) (lf 1071933685114978316) (lf 2023575) (lf 2023575)) (node (lf 6510338081) (lf 8781343811501069385742) (lf 6510338081) (lf 6510338081)) (node (lf 70927023841401) (lf 127555966140476) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 106113677861009) (lf 8265006121918684200988) (lf 106113677861009) (lf 106113677861009)) (node (lf 103916399665325) (lf 806234503990509600) (lf 103916399665325) (lf 103916399665325)) (node (lf 1117024664621465768) (lf 8560009907512451268628) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3195157))))) (node (node (node (node (node (lf 90117) (lf 3375385) (lf 90117) (lf 90117)) (node (lf 8264866511433774596240) (lf 8855446047466539712540) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 106115557073053) (lf 16577200160) (lf 106115557073053) (lf 106115557073053)) (node (lf 16040960235) (lf 7674584206371291693076) (lf 16040960235) (lf 16040960235))) (node (node (lf 927837191354310790) (lf 3293533) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 12550791331) (lf 9298023798844391161900) (lf 12550791331) (lf 12550791331)) (node (lf 745551) (lf 1112516665268830288) (lf 745551) (lf 745551)) (node (lf 70926084186217) (lf 114359544709146) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 101715631349909) (lf 1080949682140479516) (lf 101715631349909) (lf 101715631349909)) (node (lf 11215908654132681343016) (lf 9298194946625347829824) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 8255152219) (lf 8781370831999322030092) (lf 8255152219) (lf 8255152219)) (node (lf 136905708339384) (lf 8781713116566119088160) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 1302559) (lf 1144046256412147824) (lf 1302559) (lf 1302559)) (node (lf 3825639449) (lf 806232303759261710) (lf 3825639449) (lf 3825639449)) (node (lf 8657838173) (lf 87970459942926) (lf 8657838173) (lf 8657838173)) (node (lf 70927023808609) (lf 8707854098070271393852) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 1409392645) (lf 3260709) (lf 1409392645) (lf 1409392645)) (node (lf 10773132750418941878306) (lf 8264916051025648255006) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 4228243487) (lf 1112518861339328548) (lf 4228243487) (lf 4228243487)) (node (lf 1639378441399517228) (lf 114359142055956) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 11879587985) (lf 3309935) (lf 11879587985) (lf 11879587985)) (node (lf 59927477723149) (lf 6862999539014284247086) (lf 59927477723149) (lf 59927477723149)) (node (lf 7449731087) (lf 1112518865231642718) (lf 7449731087) (lf 7449731087)) (node (lf 132507192074417) (lf 9445723842328297963546) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 981886983818403986) (lf 1080956279210246184) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 132503030800529) (lf 8855473106447699329120) (lf 132503030800529) (lf 132503030800529)) (node (lf 1567305453124927516) (lf 8560136003903971360780) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 68727732019293) (lf 127554355527716) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 105014166282383) (lf 8855211858086892765208) (lf 105014166282383) (lf 105014166282383)) (node (lf 9150449853405299277976) (lf 1071955127135223822) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 123709890896033) (lf 7674638246268285353998) (lf 123709890896033) (lf 123709890896033)) (node (lf 116061638510497148122693696) (lf 130856782774366) (lf 116061638510497148122693696) (lf 116061638510497148122693696)))) (node (node (node (lf 11275468934) (lf 3473717) (lf 11275468934) (lf 11275468934)) (node (lf 11745435815) (lf 9297942731852075089960) (lf 11745435815) (lf 11745435815)) (node (lf 35738221944865) (lf 1112516663121346608) (lf 35738221944865) (lf 35738221944865)) (node (lf 61030076833839) (lf 9445723839029763080212) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 29139004497941) (lf 3383707) (lf 29139004497941) (lf 29139004497941)) (node (lf 130304007577741) (lf 9298194936729743179822) (lf 130304007577741) (lf 130304007577741)) (node (lf 123159329751184) (lf 8707502790911056789516) (lf 123159329751184) (lf 123159329751184)) (node (lf 9445818464107209818288) (lf 96767761055776) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 33537319477261) (lf 1008901983707070510) (lf 33537319477261) (lf 33537319477261)) (node (lf 1482805) (lf 806222408020246540) (lf 1482805) (lf 1482805)) (node (lf 69825364451359) (lf 8191345237617185357836) (lf 69825364451359) (lf 69825364451359)) (node (lf 141304224522429) (lf 103365904662576) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1318945) (lf 6420223628153316507676) (lf 1318945) (lf 1318945)) (node (lf 1548349) (lf 999897533499818004) (lf 1548349) (lf 1548349)) (node (lf 1859749) (lf 8191291195521168441358) (lf 1859749) (lf 1859749)) (node (lf 141304224686273) (lf 9445732879214366670928) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 11544002701) (lf 3547567) (lf 11544002701) (lf 11544002701)) (node (lf 11879653543) (lf 9372026945722454507560) (lf 11879653543) (lf 11879653543)) (node (lf 141300197728433) (lf 16577691740) (lf 141300197728433) (lf 141300197728433)) (node (lf 9372026984762366017710) (lf 8191093043734633545754) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10268893331) (lf 1135006070465912884) (lf 10268893331) (lf 10268893331)) (node (lf 131404458762415) (lf 8855301948771138011194) (lf 131404458762415) (lf 131404458762415)) (node (lf 135254830145746) (lf 84671790792716) (lf 135254830145746) (lf 135254830145746)) (node (lf 8121131061) (lf 130852622024736) (lf 8121131061) (lf 8121131061))) (node (node (lf 121508719730843) (lf 1080969473349779520) (lf 121508719730843) (lf 121508719730843)) (node (lf 1515687) (lf 936847138179645452) (lf 1515687) (lf 1515687)) (node (lf 9371954918371161194654) (lf 8559955861018387841038) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 141304358887615) (lf 8560280138883256778800) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 106113677910169) (lf 8264925057125391384604) (lf 106113677910169) (lf 106113677910169)) (node (lf 68723839311901) (lf 936847139119169562) (lf 68723839311901) (lf 68723839311901)) (node (lf 7047274537) (lf 6936669407425293664276) (lf 7047274537) (lf 7047274537)) (node (lf 3195149) (lf 8781713150650979549278) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 90119) (lf 3277083) (lf 90119) (lf 90119)) (node (lf 8265006124671490523280) (lf 9150620974244193681436) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 7084401006900703232156) (lf 1044933530578911264) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 16040943843) (lf 8781388850795878055956) (lf 16040943843) (lf 16040943843))) (node (node (lf 114908697059469) (lf 3277151) (lf 114908697059469) (lf 114908697059469)) (node (lf 128655344107682) (lf 9371909854331165917228) (lf 128655344107682) (lf 128655344107682)) (node (lf 876635) (lf 1112519963803762768) (lf 876635) (lf 876635)) (node (lf 70926084186161) (lf 129752707727386) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 32437673631771) (lf 963857191340261406) (lf 32437673631771) (lf 32437673631771)) (node (lf 11216124835161333661736) (lf 9372026958916594040896) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 14832853203) (lf 90169349013516) (lf 14832853203) (lf 14832853203)) (node (lf 8523833435) (lf 7674638258362913259556) (lf 8523833435) (lf 8523833435))) (node (node (lf 18144022421519) (lf 5829873772398985314328) (lf 18144022421519) (lf 18144022421519)) (node (lf 8120639529) (lf 1112485874513608718) (lf 8120639529) (lf 8120639529)) (node (lf 70925010313249) (lf 8560009904213916385294) (lf 70925010313249) (lf 70925010313249)) (node (lf 70927023611969) (lf 122059750096976) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1543626759) (lf 3424553) (lf 1543626759) (lf 1543626759)) (node (lf 99517145063587) (lf 8855220868584682405918) (lf 99517145063587) (lf 99517145063587)) (node (lf 12953575599) (lf 11811577904) (lf 12953575599) (lf 12953575599)) (node (lf 16980517101) (lf 129752305074196) (lf 16980517101) (lf 16980517101))) (node (node (lf 7674638256168252850316) (lf 3539315) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11879686285) (lf 7084387489496965791790) (lf 11879686285) (lf 11879686285)) (node (lf 16040845519) (lf 1062977067421630568) (lf 16040845519) (lf 16040845519)) (node (lf 132507057856721) (lf 9445732849527552720922) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 18143888236557) (lf 810742500590780460) (lf 18143888236557) (lf 18143888236557)) (node (lf 8855234388183685070992) (lf 9372026976508780085344) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 15101305051) (lf 120955675049996) (lf 15101305051) (lf 15101305051)) (node (lf 68727329366109) (lf 8117504231320823922724) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 122606218076311) (lf 8486511163792654336024) (lf 122606218076311) (lf 122606218076311)) (node (lf 94905178124558541550665754) (lf 1112473780288176148) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1013431976714698912) (lf 8781442890692871716878) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 141304359002353) (lf 140753058660456) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 122891) (lf 3359035) (lf 122891) (lf 122891)) (node (lf 15503515811) (lf 7084387486198430908456) (lf 15503515811) (lf 15503515811)) (node (lf 70922862469153) (lf 12616958003) (lf 70922862469153) (lf 70922862469153)) (node (lf 110620845065368920025317422) (lf 9445777882225291624468) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10182836931262867980292) (lf 3539327) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 130304812884109) (lf 8264979113515059462196) (lf 130304812884109) (lf 130304812884109)) (node (lf 1761491) (lf 6493920523659648335884) (lf 1761491) (lf 1761491)) (node (lf 2056439) (lf 8707655924293503942688) (lf 2056439) (lf 2056439))) (node (node (lf 51129237020685) (lf 1144009972528431150) (lf 51129237020685) (lf 51129237020685)) (node (lf 103916265447589) (lf 1112473779751305228) (lf 103916265447589) (lf 103916265447589)) (node (lf 105785658228184424664121374) (lf 9445732841830971326476) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 1153060609606779068) (lf 120958090969136) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 53330676293661) (lf 8855193845887406506012) (lf 53330676293661) (lf 53330676293661)) (node (lf 68723839311931) (lf 1112519959777230868) (lf 68723839311931) (lf 68723839311931)) (node (lf 129757943185572) (lf 8191345238716696985614) (lf 129757943185572) (lf 129757943185572)) (node (lf 141303419248833) (lf 8781713142954398154832) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 9961593097067773902854) (lf 3162443) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 12416524453) (lf 8264925065921484406828) (lf 12416524453) (lf 12416524453)) (node (lf 141300197695649) (lf 16577790056) (lf 141300197695649) (lf 141300197695649)) (node (lf 9372022478413690945710) (lf 96767358402586) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10671546515) (lf 711652313672171544) (lf 10671546515) (lf 10671546515)) (node (lf 12819226767) (lf 8855401027962940342330) (lf 12819226767) (lf 12819226767)) (node (lf 794711) (lf 8559982881516640485388) (lf 794711) (lf 794711)) (node (lf 974951) (lf 8560226086891635212320) (lf 974951) (lf 974951))) (node (node (lf 103914654638221) (lf 1008923973939626070) (lf 103914654638221) (lf 103914654638221)) (node (lf 1466535) (lf 1112511163147206668) (lf 1466535) (lf 1466535)) (node (lf 1843297) (lf 6493947546356924235790) (lf 1843297) (lf 1843297)) (node (lf 140203773386943) (lf 8707863098672456384560) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 123708011454623) (lf 8855247889082935050268) (lf 123708011454623) (lf 123708011454623)) (node (lf 68723570745373) (lf 1044933530176258074) (lf 68723570745373) (lf 68723570745373)) (node (lf 16175145191) (lf 8781343814799604269076) (lf 16175145191) (lf 16175145191)) (node (lf 3326221) (lf 9445804950002544263272) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 286739) (lf 3178785) (lf 286739) (lf 286739)) (node (lf 1368227) (lf 9298275991627431346204) (lf 1368227) (lf 1368227)) (node (lf 9298010295745849426076) (lf 806241101328810020) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 2056427) (lf 8191147083631627206676) (lf 2056427) (lf 2056427))) (node (node (lf 97317584773263) (lf 3178861) (lf 97317584773263) (lf 97317584773263)) (node (lf 26941055082509) (lf 9371954890327439704108) (lf 26941055082509) (lf 26941055082509)) (node (lf 1925339) (lf 1044956071842349148) (lf 1925339) (lf 1925339)) (node (lf 62129454063665) (lf 8191291202118238208026) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 85232590957988797898440714) (lf 1134993977180651550) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 132503030849705) (lf 8486511197877514797142) (lf 132503030849705) (lf 132503030849705)) (node (lf 16846151899) (lf 6936768482219049484300) (lf 16846151899) (lf 16846151899)) (node (lf 16980599003) (lf 8781442902787499622436) (lf 16980599003) (lf 16980599003))) (node (node (lf 86441664369572614550798358) (lf 7084252369413516525592) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12416622745) (lf 16577052686) (lf 12416622745) (lf 12416622745)) (node (lf 70925010214945) (lf 6493992582353198022670) (lf 70925010214945) (lf 70925010214945)) (node (lf 70926889525345) (lf 140751448047696) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 1368199) (lf 3178801) (lf 1368199) (lf 1368199)) (node (lf 11611218085) (lf 8855301933377975222302) (lf 11611218085) (lf 11611218085)) (node (lf 12819325087) (lf 936845484885434416) (lf 12819325087) (lf 12819325087)) (node (lf 1957999) (lf 8191291198819703324692) (lf 1957999) (lf 1957999))) (node (node (lf 10134659219) (lf 3506553) (lf 10134659219) (lf 10134659219)) (node (lf 15906218149) (lf 9298023799943902789678) (lf 15906218149) (lf 15906218149)) (node (lf 1712209) (lf 1071986465699643500) (lf 1712209) (lf 1712209)) (node (lf 132507057660081) (lf 9445795899922336022554) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 33537051025429) (lf 1035922481959714860) (lf 33537051025429) (lf 33537051025429)) (node (lf 1466419) (lf 9150666050922397696102) (lf 1466419) (lf 1466419)) (node (lf 15101304989) (lf 130851279847436) (lf 15101304989) (lf 15101304989)) (node (lf 114852675792889672658288700) (lf 9445669804630327558180) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 122606218043535) (lf 9298239960631389061144) (lf 122606218043535) (lf 122606218043535)) (node (lf 12685107355) (lf 1112485874916261908) (lf 12685107355) (lf 12685107355)) (node (lf 1153045214430625952) (lf 114358739402766) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 141304358969537) (lf 8191345275000580702288) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 1206988890263601156) (lf 3195197) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 8486285992611741450374) (lf 9298023796645367906344) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 106115691421873) (lf 1112510066856788028) (lf 106115691421873) (lf 106115691421873)) (node (lf 132507192058031) (lf 87971265249306) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10537312403) (lf 95667175841838) (lf 10537312403) (lf 10537312403)) (node (lf 61026049777679) (lf 9150449850652492824628) (lf 61026049777679) (lf 61026049777679)) (node (lf 14430134419) (lf 8117234002149041668108) (lf 14430134419) (lf 14430134419)) (node (lf 2056419) (lf 8560136014899087638560) (lf 2056419) (lf 2056419))) (node (node (lf 88521223397517) (lf 1116991673299042356) (lf 88521223397517) (lf 88521223397517)) (node (lf 6936804533563976614036) (lf 806241099718197260) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123710025162959) (lf 8781713105571002810380) (lf 123710025162959) (lf 123710025162959)) (node (lf 70927023824991) (lf 130853695766576) (lf 70927023824991) (lf 70927023824991))) (node (node (lf 87046201075363972919820312) (lf 6862963500321660567580) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 33539064438813) (lf 1112479278249050138) (lf 33539064438813) (lf 33539064438813)) (node (lf 1108016365787996386) (lf 8707863079980758712334) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 9482770506746634698944) (lf 8707863122861712195676) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 96216999387271) (lf 3211601) (lf 96216999387271) (lf 96216999387271)) (node (lf 15637815465) (lf 8264952087519248678956) (lf 15637815465) (lf 15637815465)) (node (lf 9445602264933595545760) (lf 15973376110) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 62129856946257) (lf 8560081968405024210970) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 14429642887) (lf 1035911486843437080) (lf 14429642887) (lf 14429642887)) (node (lf 131404458745999) (lf 8265105220901695832128) (lf 131404458745999) (lf 131404458745999)) (node (lf 8120885273) (lf 6493974566855176880140) (lf 8120885273) (lf 8120885273)) (node (lf 2023655) (lf 8191345248612301635616) (lf 2023655) (lf 2023655))) (node (node (lf 121506572181645) (lf 1144031962760986710) (lf 121506572181645) (lf 121506572181645)) (node (lf 2023615) (lf 1062947927746248716) (lf 2023615) (lf 2023615)) (node (lf 53332690051105) (lf 8191048001141289992206) (lf 53332690051105) (lf 53332690051105)) (node (lf 9445881518900173848766) (lf 114361826410556) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 106113677893777) (lf 8264979100320919928860) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115557187757) (lf 1071955127940530202) (lf 106115557187757) (lf 106115557187757)) (node (lf 16175145129) (lf 87970862596116) (lf 16175145129) (lf 16175145129)) (lf 3293455)))) (node (node (node (node (lf 1204359) (lf 3293473) (lf 1204359) (lf 1204359)) (node (lf 29139809902627) (lf 7084306415907579953182) (lf 29139809902627) (lf 29139809902627)) (node (lf 4362592287) (lf 16577232932) (lf 4362592287) (lf 4362592287)) (node (lf 68727060930605) (lf 103364025614356) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 14026940557) (lf 3309933) (lf 14026940557) (lf 14026940557)) (node (lf 59926672416781) (lf 9372026947921477763116) (lf 59926672416781) (lf 59926672416781)) (node (lf 7449747535) (lf 1153042462899437660) (lf 7449747535) (lf 7449747535)) (node (lf 132507192107217) (lf 9445669799132769419290) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 120409073901723) (lf 864783497096069160) (lf 120409073901723) (lf 120409073901723)) (node (lf 106114751766697) (lf 9150666042126304673878) (lf 106114751766697) (lf 106114751766697)) (node (lf 9224371956933029675162) (lf 8707655913298387664908) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17114816699) (lf 8781496945983028166692) (lf 17114816699) (lf 17114816699))) (node (node (lf 105014166282395) (lf 9150287705672744402968) (lf 105014166282395) (lf 105014166282395)) (node (lf 16711688377) (lf 1112510063769780238) (lf 16711688377) (lf 16711688377)) (node (lf 141302345490641) (lf 8707601871202370748430) (lf 141302345490641) (lf 141302345490641)) (node (lf 70926621089857) (lf 130856648556636) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 11342651527) (lf 3326257) (lf 11342651527) (lf 11342651527)) (node (lf 3154452519) (lf 6641602578033813061672) (lf 3154452519) (lf 3154452519)) (node (lf 17114325151) (lf 990890336124108848) (lf 17114325151) (lf 17114325151)) (node (lf 69826572574823) (lf 9445669795834234535956) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 14161207443) (lf 3391869) (lf 14161207443) (lf 14161207443)) (node (lf 103915728511141) (lf 9150593962542034059310) (lf 103915728511141) (lf 103915728511141)) (node (lf 132506252353743) (lf 1153057310265835630) (lf 132506252353743) (lf 132506252353743)) (node (lf 141303419117745) (lf 7674584212968361459744) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 51131384569883) (lf 810743600102408238) (lf 51131384569883) (lf 51131384569883)) (node (lf 1482931) (lf 9372063014101892137072) (lf 1482931) (lf 1482931)) (node (lf 1826911) (lf 8560226075896518934540) (lf 1826911) (lf 1826911)) (node (lf 139105067180221) (lf 8707863092075386617892) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 8191210140627843104918) (lf 8264852999531353325596) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 16845889723) (lf 16577101844) (lf 16845889723) (lf 16845889723)) (node (lf 15504007331) (lf 129751902421006) (lf 15504007331) (lf 15504007331)) (node (lf 141304224751857) (lf 9445723872015111913552) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 94568470151309) (lf 3350935) (lf 94568470151309) (lf 94568470151309)) (node (lf 10920940896786378440740) (lf 9371954888128416448552) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 141300197744801) (lf 13960110160) (lf 141300197744801) (lf 141300197744801)) (node (lf 140203773485287) (lf 6936714446720102334490) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 12147990677) (lf 1134992876326060043) (lf 12147990677) (lf 12147990677)) (node (lf 16040468655) (lf 9298167918430513791028) (lf 16040468655) (lf 16040468655)) (node (lf 1728661) (lf 5903651734897633214476) (lf 1728661) (lf 1728661)) (node (lf 1859763) (lf 120957017227296) (lf 1859763) (lf 1859763))) (node (node (lf 103914386186389) (lf 1080966174814896186) (lf 103914386186389) (lf 103914386186389)) (node (lf 846776247694688404) (lf 9395658764) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 140202833862815) (lf 6493920524759159963662) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304358985967) (lf 8560226095687728234544) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 88521357631641) (lf 8855211860285916020764) (lf 88521357631641) (lf 88521357631641)) (node (lf 35738221977629) (lf 1112492472388780058) (lf 35738221977629) (lf 35738221977629)) (node (lf 1108016365720846502) (lf 9445795893325266255886) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3195139) (lf 9445804943405474496604) (lf 3195139) (lf 3195139)))) (node (node (node (lf 783713206245908614) (lf 3178845) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 12550791341) (lf 9297996777246626889772) (lf 12550791341) (lf 12550791341)) (node (lf 680003) (lf 990906279244038224) (lf 680003) (lf 680003)) (node (lf 62129856913457) (lf 8117414153830718210074) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10330428900450345598996) (lf 774704907478728732) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 62125695688745) (lf 8855446067257749012544) (lf 62125695688745) (lf 62125695688745)) (node (lf 991257) (lf 8117288045344570212364) (lf 991257) (lf 991257)) (node (lf 141303956185273) (lf 8560289137286418513952) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 8117414157133615939732) (lf 1144037460319125600) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 9076653869361316282518) (lf 1112519959240359948) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 70925010329681) (lf 9445426598155821203470) (lf 70925010329681) (lf 70925010329681)) (node (lf 70927023841393) (lf 129754989428796) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 123705863905425) (lf 8855301932278463594524) (lf 123705863905425) (lf 123705863905425)) (node (lf 103916399599773) (lf 1112485875721568288) (lf 103916399599773) (lf 103916399599773)) (node (lf 1925227) (lf 8707583860102396117012) (lf 1925227) (lf 1925227)) (lf 3227925))))) (node (node (node (node (node (lf 155653) (lf 3162395) (lf 155653) (lf 155653)) (node (lf 8265006124671624773784) (lf 9150593952646429409308) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 139101174472877) (lf 936847139521822752) (lf 139101174472877) (lf 139101174472877)) (node (lf 15906726115) (lf 8117306064141126238228) (lf 15906726115) (lf 15906726115))) (node (node (lf 9731956877) (lf 3342685) (lf 9731956877) (lf 9731956877)) (node (lf 102266259734690) (lf 9371810775139363586092) (lf 102266259734690) (lf 102266259734690)) (node (lf 876623) (lf 1062963873282097232) (lf 876623) (lf 876623)) (node (lf 62129722695761) (lf 120956614574106) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12416393365) (lf 1116978479159509020) (lf 12416393365) (lf 12416393365)) (node (lf 91882494649641645491191848) (lf 9371981922920320254016) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 6241869851) (lf 9445453618654073847820) (lf 6241869851) (lf 6241869851)) (node (lf 1153058410315186360) (lf 9445795903220870905888) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 18144022454287) (lf 1135043455203901560) (lf 18144022454287) (lf 18144022454287)) (node (lf 8120639541) (lf 1112477078420455438) (lf 8120639541) (lf 8120639541)) (node (lf 6510321697) (lf 7674566188674247294990) (lf 6510321697) (lf 6510321697)) (node (lf 70927023808577) (lf 8781641074365243818044) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 2483134469) (lf 3309861) (lf 2483134469) (lf 2483134469)) (node (lf 10773096719422698307588) (lf 8855211861385427648542) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 8523341871) (lf 1071955128611618852) (lf 8523341871) (lf 8523341871)) (node (lf 1639378441600868396) (lf 120956211920916) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 14027071633) (lf 3482023) (lf 14027071633) (lf 14027071633)) (node (lf 11068532865974057410596) (lf 7084360467899201519662) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 14966989007) (lf 1071978769118249054) (lf 14966989007) (lf 14966989007)) (node (lf 141303419363537) (lf 8560289133987883630618) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 981886983952621714) (lf 1116985076229275688) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 132504104607889) (lf 9150621011627589025888) (lf 132504104607889) (lf 132504104607889)) (node (lf 12839492374438441861148) (lf 8707709956493916209164) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 70926889492573) (lf 129753378816036) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 122606352326799) (lf 8265105198911463276568) (lf 122606352326799) (lf 122606352326799)) (node (lf 1531963) (lf 1112519959374577678) (lf 1531963) (lf 1531963)) (node (lf 141302345474209) (lf 8191147080333092323342) (lf 141302345474209) (lf 141302345474209)) (node (lf 116061638510494949099438144) (lf 140752387571806) (lf 116061638510494949099438144) (lf 116061638510494949099438144)))) (node (node (node (lf 11275534470) (lf 3522869) (lf 11275534470) (lf 11275534470)) (node (lf 11342766215) (lf 6862999535715749363752) (lf 11342766215) (lf 11342766215)) (node (lf 70922862567473) (lf 1112518862144634928) (lf 70922862567473) (lf 70922862567473)) (node (lf 69826438324271) (lf 8560289130689348747284) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 83417800140907063963435012) (lf 3408255) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 103915460010125) (lf 9150666020136072118318) (lf 103915460010125) (lf 103915460010125)) (node (lf 131955422773392) (lf 8781289767206029213708) (lf 131955422773392) (lf 131955422773392)) (node (lf 9445818464106941382832) (lf 7674638256163890004000) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 51129505521677) (lf 1035923581471342638) (lf 51129505521677) (lf 51129505521677)) (node (lf 33538661720085) (lf 1112467182681440268) (lf 33538661720085) (lf 33538661720085)) (node (lf 69825364418591) (lf 8781641047976964751372) (lf 69825364418591) (lf 69825364418591)) (node (lf 139104127525053) (lf 8560136023695180660784) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 53330676293663) (lf 7084306414808068325404) (lf 53330676293663) (lf 53330676293663)) (node (lf 35738222026805) (lf 1044933529773604884) (lf 35738222026805) (lf 35738222026805)) (node (lf 1941737) (lf 8560226076996030562318) (lf 1941737) (lf 1941737)) (node (lf 141304224555201) (lf 8707908152260916215888) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1171471) (lf 3408201) (lf 1171471) (lf 1171471)) (node (lf 128104984289447) (lf 9298275998224501112872) (lf 128104984289447) (lf 128104984289447)) (node (lf 141300197728417) (lf 14899634270) (lf 141300197728417) (lf 141300197728417)) (node (lf 8855513644349823500462) (lf 8707601877799440515098) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10671562903) (lf 1080987063388209163) (lf 10671562903) (lf 10671562903)) (node (lf 131403519221903) (lf 9150449853951027707962) (lf 131403519221903) (lf 131403519221903)) (node (lf 1108007568553951382) (lf 7674539165976971395084) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8389566517) (lf 140748226822176) (lf 8389566517) (lf 8389566517))) (node (node (lf 88521223348365) (lf 1116998270368809024) (lf 88521223348365) (lf 88521223348365)) (node (lf 1515671) (lf 1112503466565697548) (lf 1515671) (lf 1515671)) (node (lf 9371954918371161129118) (lf 8707529813608332689422) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 141304358756543) (lf 8707854091473201627184) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 123705863954585) (lf 8855220867485170778140) (lf 123705863954585) (lf 123705863954585)) (node (lf 33538661785629) (lf 1112503467505221658) (lf 33538661785629) (lf 33538661785629)) (node (lf 8121098345) (lf 84672327663636) (lf 8121098345) (lf 8121098345)) (node (lf 3244301) (lf 9445795937305731367006) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 155655) (lf 3326235) (lf 155655) (lf 155655)) (node (lf 1335331) (lf 9150666010240467468316) (lf 1335331) (lf 1335331)) (node (lf 9298023808194401697964) (lf 1112516662047604768) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 16846282987) (lf 96766955749396) (lf 16846282987) (lf 16846282987))) (node (node (lf 10805715087) (lf 3318163) (lf 10805715087) (lf 10805715087)) (node (lf 128655344124066) (lf 8486511174787770613804) (lf 128655344124066) (lf 128655344124066)) (node (lf 12175328519692063621130) (lf 1153057308252569680) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 62129722499121) (lf 130852219371546) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 85231410240267290920763402) (lf 1008893187614048286) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 97318524526761) (lf 9298276011418640646208) (lf 97318524526761) (lf 97318524526761)) (node (lf 16846135515) (lf 7674584201973245181964) (lf 16846135515) (lf 16846135515)) (node (lf 8523833403) (lf 8117360116132747804708) (lf 8523833403) (lf 8523833403))) (node (node (lf 34636831121423) (lf 6198808653873847435288) (lf 34636831121423) (lf 34636831121423)) (node (lf 8120639513) (lf 846775145766289422) (lf 8120639513) (lf 8120639513)) (node (lf 8657838161) (lf 8707583856803861233678) (lf 8657838161) (lf 8657838161)) (node (lf 70926889590897) (lf 127557308317776) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 2617368583) (lf 3457321) (lf 2617368583) (lf 2617368583)) (node (lf 11342749859) (lf 8855247890182446678046) (lf 11342749859) (lf 11342749859)) (node (lf 12953575583) (lf 12013928496) (lf 12953575583) (lf 12953575583)) (node (lf 16175177901) (lf 130851816718356) (lf 16175177901) (lf 16175177901))) (node (node (lf 1204243) (lf 3252619) (lf 1204243) (lf 1204243)) (node (lf 15906250925) (lf 9150422825756193669166) (lf 15906250925) (lf 15906250925)) (node (lf 14966972559) (lf 1112518865902731368) (lf 14966972559) (lf 14966972559)) (node (lf 132507057856689) (lf 8781695098869074690074) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 33537319477275) (lf 864785696119324716) (lf 33537319477275) (lf 33537319477275)) (node (lf 8855301943827497320592) (lf 9298276029010826690656) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 16980353243) (lf 122055186694156) (lf 16980353243) (lf 16980353243)) (node (lf 68727329366077) (lf 8191291207615796346916) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 105014032031887) (lf 8855446045267516456984) (lf 105014032031887) (lf 105014032031887)) (node (lf 12819341499) (lf 806232304161914900) (lf 12819341499) (lf 12819341499)) (node (lf 1153045214564941984) (lf 103363622961166) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 141304359002337) (lf 130857722298476) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 221195) (lf 3391803) (lf 221195) (lf 221195)) (node (lf 11745419399) (lf 9297996775047603634216) (lf 11745419399) (lf 11745419399)) (node (lf 96716463925156082222497824) (lf 12617932860) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 110621361578709332567638062) (lf 8781713109969049321492) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 10182836931263069331460) (lf 3211649) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 8707709976289488437388) (lf 8855274923874838855732) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1794259) (lf 6936642381429482881036) (lf 1794259) (lf 1794259)) (node (lf 2023651) (lf 8781442900588476366880) (lf 2023651) (lf 2023651))) (node (node (lf 51131384569877) (lf 837768496401563700) (lf 51131384569877) (lf 51131384569877)) (node (lf 103916265447573) (lf 806232303625043980) (lf 103916265447573) (lf 103916265447573)) (node (lf 123710025195735) (lf 8707908114877520871436) (lf 123710025195735) (lf 123710025195735)) (node (lf 1139548160517701820) (lf 122057602613296) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 53330676293657) (lf 9150341751067296202780) (lf 53330676293657) (lf 53330676293657)) (node (lf 33539064504365) (lf 1153019920830693396) (lf 33539064504365) (lf 33539064504365)) (node (lf 61029942616163) (lf 8560280120191559106574) (lf 61029942616163) (lf 61029942616163)) (node (lf 9482770506747171700960) (lf 9445795929609149972560) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 9961593105863866925062) (lf 3195211) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 15637749925) (lf 6862999537914772619308) (lf 15637749925) (lf 15637749925)) (node (lf 141300197630113) (lf 15839158380) (lf 141300197630113) (lf 141300197630113)) (node (lf 1974385) (lf 7674638252865355120666) (lf 1974385) (lf 1974385))) (node (node (lf 14429642899) (lf 774702708455473176) (lf 14429642899) (lf 14429642899)) (node (lf 16040583343) (lf 8855446063959214129210) (lf 16040583343) (lf 16040583343)) (node (lf 8120967255) (lf 8707556834106585333772) (lf 8120967255) (lf 8120967255)) (node (lf 974935) (lf 8707800039481580060704) (lf 974935) (lf 974935))) (node (node (lf 121506840682637) (lf 1035945571703898198) (lf 121506840682637) (lf 121506840682637)) (node (lf 1466519) (lf 1044912086343639052) (lf 1466519) (lf 1466519)) (node (lf 6510338141) (lf 6936669404126758780942) (lf 6510338141) (lf 6510338141)) (node (lf 9445881521099734106334) (lf 8781650074967428808752) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 88521223381137) (lf 9150395794262824747036) (lf 88521223381137) (lf 88521223381137)) (node (lf 95509714830349899919687724) (lf 1112516661644951578) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 16712016103) (lf 6051252713483388846100) (lf 16712016103) (lf 16712016103)) (node (lf 3162383) (lf 9445804952201567518828) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 548883) (lf 3211553) (lf 548883) (lf 548883)) (node (lf 15235080355) (lf 9372062967922403770396) (lf 15235080355) (lf 15235080355)) (node (lf 9298023808193998979228) (lf 1112485875990003748) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1941613) (lf 8560081965106489327636) (lf 1941613) (lf 1941613))) (node (node (lf 114909770817679) (lf 3195245) (lf 114909770817679) (lf 114909770817679)) (node (lf 59926672416805) (lf 8855473077860397006892) (lf 59926672416805) (lf 59926672416805)) (node (lf 15705260238) (lf 1112516666074136668) (lf 15705260238) (lf 15705260238)) (node (lf 70926083956785) (lf 8560226083593100328986) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 102814874558611) (lf 1144001176435408926) (lf 102814874558611) (lf 102814874558611)) (node (lf 106114751783057) (lf 8855446079352376918102) (lf 106114751783057) (lf 106114751783057)) (node (lf 14967070875) (lf 96766418878476) (lf 14967070875) (lf 14967070875)) (node (lf 16980598971) (lf 103365099356196) (lf 16980598971) (lf 16980598971))) (node (node (lf 86441664369572064459407374) (lf 7895909108658213191704) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 16711622837) (lf 936847138313863182) (lf 16711622837) (lf 16711622837)) (node (lf 123710025212113) (lf 90169483231246) (lf 123710025212113) (lf 123710025212113)) (node (lf 70926889525313) (lf 122060555403356) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 10134610055) (lf 3211569) (lf 10134610055) (lf 10134610055)) (node (lf 12148088997) (lf 8855446048566051340318) (lf 12148088997) (lf 12148088997)) (node (lf 17114325179) (lf 936847140595564592) (lf 17114325179) (lf 17114325179)) (node (lf 62129856929895) (lf 8560226080294565445652) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10403094675) (lf 3539321) (lf 10403094675) (lf 10403094675)) (node (lf 12684992653) (lf 8855401021365870575662) (lf 12684992653) (lf 12684992653)) (node (lf 6510223439) (lf 1112519965682810988) (lf 6510223439) (lf 6510223439)) (node (lf 141303419314385) (lf 9445804907121590779930) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 51129237069845) (lf 1080958478233501740) (lf 51129237069845) (lf 51129237069845)) (node (lf 434227) (lf 9372026979807314968678) (lf 434227) (lf 434227)) (node (lf 139103322218653) (lf 140746884644876) (lf 139103322218653) (lf 139103322218653)) (node (lf 141304224768237) (lf 8191345250811324891172) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 122608365592719) (lf 6641539521041959993372) (lf 122608365592719) (lf 122608365592719)) (node (lf 16845873339) (lf 846775146168942612) (lf 16845873339) (lf 16845873339)) (node (lf 1892579) (lf 120955809267726) (lf 1892579) (lf 1892579)) (node (lf 141304358904033) (lf 8560280156475442823248) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 1206988891270258698) (lf 3277117) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 1384489) (lf 9371810772940340330536) (lf 1384489) (lf 1384489)) (node (lf 106115691421857) (lf 1044938479656304700) (lf 106115691421857) (lf 106115691421857)) (node (lf 140203907735759) (lf 7674566195271317061658) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 12147925139) (lf 123154966773827) (lf 12147925139) (lf 12147925139)) (node (lf 11879702695) (lf 9298023803242437673012) (lf 11879702695) (lf 11879702695)) (node (lf 14698569875) (lf 8191020978444014092300) (lf 14698569875) (lf 14698569875)) (node (lf 2056403) (lf 8707709967489032486944) (lf 2056403) (lf 2056403))) (node (node (lf 103914654638235) (lf 1135006071808557108) (lf 103914654638235) (lf 103914654638235)) (node (lf 846777897163571364) (lf 1112485874379390988) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 140202833862871) (lf 9445804899425009385484) (lf 140202833862871) (lf 140202833862871)) (node (lf 70927023726687) (lf 140749300564016) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 10625756967207516225564) (lf 7084324429206577840156) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 68723570860077) (lf 806241100657721370) (lf 68723570860077) (lf 68723570860077)) (node (lf 9076870068535266394278) (lf 8781650056275731136526) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 9482770504547611443392) (lf 8781650099156684619868) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 96217938927759) (lf 3260753) (lf 96217938927759) (lf 96217938927759)) (node (lf 15637881001) (lf 9150395803058917769260) (lf 15637881001) (lf 15637881001)) (node (lf 9445602264933595480224) (lf 16577839214) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 62129856946225) (lf 8707655920994969059354) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 7895918115861830975622) (lf 1080947483117223960) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8781505959783715618958) (lf 9150548936441364922432) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 991329) (lf 6936696424625011425292) (lf 991329) (lf 991329)) (node (lf 2023639) (lf 8560280130087163756576) (lf 2023639) (lf 2023639))) (node (node (lf 121508719730829) (lf 1080987065535823968) (lf 121508719730829) (lf 121508719730829)) (node (lf 1368215) (lf 1112518859728715788) (lf 1368215) (lf 1368215)) (node (lf 6510338129) (lf 8559982882616152113166) (lf 6510338129) (lf 6510338129)) (node (lf 9408965512754617893054) (lf 120958896275516) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 123705863938193) (lf 8855274910680699322396) (lf 123705863938193) (lf 123705863938193)) (node (lf 106115557187741) (lf 1112519960179884058) (lf 106115557187741) (lf 106115557187741)) (node (lf 16712016041) (lf 7674566191972782178324) (lf 16712016041) (lf 16712016041)) (lf 3326223)))) (node (node (node (node (lf 1335431) (lf 3326241) (lf 1335431) (lf 1335431)) (node (lf 29140078370853) (lf 8855193846986918133790) (lf 29140078370853) (lf 29140078370853)) (node (lf 8523358271) (lf 936847139790258212) (lf 8523358271) (lf 8523358271)) (node (lf 1639378441600868458) (lf 8117414150532183326740) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 97317584773261) (lf 3342701) (lf 97317584773261) (lf 97317584773261)) (node (lf 33538124849165) (lf 9298276000423524368428) (lf 33538124849165) (lf 33538124849165)) (node (lf 5436465167) (lf 1153057309057876060) (lf 5436465167) (lf 5436465167)) (node (lf 132507192107185) (lf 8560280126788628873242) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 837756402579759250) (lf 963862688898400296) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 132503030833321) (lf 9298239994716249522262) (lf 132503030833321) (lf 132503030833321)) (node (lf 1810525) (lf 8781442889593360089100) (lf 1810525) (lf 1810525)) (node (lf 16846119099) (lf 114360215797796) (lf 16846119099) (lf 16846119099))) (node (node (lf 122606352326811) (lf 8855148807692109463576) (lf 122606352326811) (lf 122606352326811)) (node (lf 12416524441) (lf 1044933529370951694) (lf 12416524441) (lf 12416524441)) (node (lf 123710025113761) (lf 8781388847497343172622) (lf 123710025113761) (lf 123710025113761)) (node (lf 70926620958785) (lf 140752253354076) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 11342651537) (lf 3375413) (lf 11342651537) (lf 11342651537)) (node (lf 6912548903) (lf 6641611585233067819048) (lf 6912548903) (lf 6912548903)) (node (lf 9371810785588751483038) (lf 1112510066051481648) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 62129856897071) (lf 8191345242015231868948) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 14161240211) (lf 3416479) (lf 14161240211) (lf 14161240211)) (node (lf 97318390243469) (lf 9298167915131978907694) (lf 97318390243469) (lf 97318390243469)) (node (lf 132505178595473) (lf 78074720927756) (lf 132505178595473) (lf 132505178595473)) (node (lf 9445818464107210014928) (lf 8707601881097975398432) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 18143888187405) (lf 837765197866680366) (lf 18143888187405) (lf 18143888187405)) (node (lf 1532083) (lf 9372081028500401651824) (lf 1532083) (lf 1532083)) (node (lf 69825498701911) (lf 8707800028486463782924) (lf 69825498701911) (lf 69825498701911)) (node (lf 139105067049149) (lf 8781650068370359042084) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 8191210140627843104910) (lf 8855148809891132719132) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 138001528610971) (lf 936847138716516372) (lf 138001528610971) (lf 138001528610971)) (node (lf 1908963) (lf 130851414065166) (lf 1908963) (lf 1908963)) (node (lf 141304224751841) (lf 8560289163674697580624) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 10470162573) (lf 3375425) (lf 10470162573) (lf 10470162573)) (node (lf 10920940896786848227366) (lf 8855473075661373751336) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 106115557171377) (lf 16577593424) (lf 106115557171377) (lf 106115557171377)) (node (lf 140203773452463) (lf 90170288537626) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 810733705035423890) (lf 1134992876326379548) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 97318524477583) (lf 9150666023434607001652) (lf 97318524477583) (lf 97318524477583)) (node (lf 1810581) (lf 6051225687487578062860) (lf 1810581) (lf 1810581)) (node (lf 1728691) (lf 122056528871456) (lf 1728691) (lf 1728691))) (node (node (lf 121506572230805) (lf 1135009370343440442) (lf 121506572230805) (lf 121506572230805)) (node (lf 93696104730989123072213014) (lf 12013633548) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 140202699612319) (lf 81373390077966) (lf 140202699612319) (lf 140202699612319)) (node (lf 141304358985951) (lf 8707800048277673082928) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 106113677910173) (lf 9150359765465805717532) (lf 106113677910173) (lf 106113677910173)) (node (lf 68723839311925) (lf 10335182874) (lf 68723839311925) (lf 68723839311925)) (node (lf 1908841) (lf 9445804900524521013262) (lf 1908841) (lf 1908841)) (node (lf 3547567) (lf 8707908159957497610334) (lf 3547567) (lf 3547567)))) (node (node (node (lf 927828394321764486) (lf 3195229) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 15772016813) (lf 8265006130714777223212) (lf 15772016813) (lf 15772016813)) (node (lf 811075) (lf 1112510068198965328) (lf 811075) (lf 811075)) (node (lf 70926084202577) (lf 8560136011600552755226) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 10268893333) (lf 864776900026302492) (lf 10268893333) (lf 10268893333)) (node (lf 62126769446959) (lf 9150593972437638709312) (lf 62126769446959) (lf 62126769446959)) (node (lf 1794139) (lf 8191075021639542636556) (lf 1794139) (lf 1794139)) (node (lf 140754200477928) (lf 8707863089876363362336) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 8117414157133615939724) (lf 1117019161089736806) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1515577) (lf 1153019920293822476) (lf 1515577) (lf 1515577)) (node (lf 53332689952801) (lf 6051252710184853962766) (lf 53332689952801) (lf 53332689952801)) (node (lf 70927023841377) (lf 130854501072956) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 123708011454617) (lf 9150449837458353291292) (lf 123708011454617) (lf 123708011454617)) (node (lf 139100906021037) (lf 846775146974248992) (lf 139100906021037) (lf 139100906021037)) (node (lf 7449976939) (lf 9445453623052120358932) (lf 7449976939) (lf 7449976939)) (lf 3277077))))) (node (node (node (node (node (lf 286725) (lf 3195163) (lf 286725) (lf 286725)) (node (lf 8265006124671624773776) (lf 9298167905236374257692) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 139101174472861) (lf 1112503467907874848) (lf 139101174472861) (lf 139101174472861)) (node (lf 16846266603) (lf 8191093040436098662420) (lf 16846266603) (lf 16846266603))) (node (node (lf 88520417992845) (lf 3162463) (lf 88520417992845) (lf 88520417992845)) (node (lf 128654538801314) (lf 8265105209906579554348) (lf 128654538801314) (lf 128654538801314)) (node (lf 647179) (lf 1112518864292118608) (lf 647179) (lf 647179)) (node (lf 62129722695729) (lf 122056126218266) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 12416458905) (lf 756691608480841758) (lf 12416458905) (lf 12416458905)) (node (lf 11216124826914795126824) (lf 9150666030031676768320) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 6376087579) (lf 6493992581253686394892) (lf 6376087579) (lf 6376087579)) (node (lf 8523849851) (lf 6936768495413189017636) (lf 8523849851) (lf 8523849851))) (node (node (lf 34636831121435) (lf 1144050654458658936) (lf 34636831121435) (lf 34636831121435)) (node (lf 4362543145) (lf 806234502782550030) (lf 4362543145) (lf 4362543145)) (node (lf 70925010313297) (lf 8117288046444081840142) (lf 70925010313297) (lf 70925010313297)) (node (lf 70927023743073) (lf 8781695117560772362300) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 2483200005) (lf 3326245) (lf 2483200005) (lf 2483200005)) (node (lf 10773132750418740527108) (lf 9371720695450234617886) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8523341855) (lf 1153019921904435236) (lf 8523341855) (lf 8523341855)) (node (lf 16175177963) (lf 122055723565076) (lf 16175177963) (lf 16175177963))) (node (node (lf 14027202705) (lf 3391859) (lf 14027202705) (lf 14027202705)) (node (lf 11879686309) (lf 9150395804158429397038) (lf 11879686309) (lf 11879686309)) (node (lf 16040730831) (lf 1112519964743286878) (lf 16040730831) (lf 16040730831)) (node (lf 141303419363505) (lf 8707863086577828479002) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1286173) (lf 1134999474738790440) (lf 1286173) (lf 1286173)) (node (lf 7084346957107568115856) (lf 9150666047623862812768) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1567320846287716380) (lf 8781496932788888633356) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 70926889492541) (lf 130852890460196) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 122608365609119) (lf 8855401009271242670104) (lf 122608365609119) (lf 122608365609119)) (node (lf 11584834534455804051482) (lf 1153019920428040206) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 141302345375905) (lf 8560081961807954444302) (lf 141302345375905) (lf 141302345375905)) (node (lf 116061638501487749844697152) (lf 129757942218856) (lf 116061638501487749844697152) (lf 116061638501487749844697152)))) (node (node (node (lf 11275534480) (lf 3359031) (lf 11275534480) (lf 11275534480)) (node (lf 15503532199) (lf 7084360464600666636328) (lf 15503532199) (lf 15503532199)) (node (lf 70922862567457) (lf 1071955129416925232) (lf 70922862567457) (lf 70922862567457)) (node (lf 69826438291503) (lf 8707863083279293595668) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10182728842672787832836) (lf 3441023) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 130304812884133) (lf 9298276001523035996206) (lf 130304812884133) (lf 130304812884133)) (node (lf 1080987069898670224) (lf 5682263784414951669772) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 9445818463007429755056) (lf 8117360113933724549152) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 51131384602653) (lf 1080959577745129518) (lf 51131384602653) (lf 51131384602653)) (node (lf 93091568025198314593337380) (lf 806225706555179020) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 69825364353055) (lf 8707863078881247084556) (lf 69825364353055) (lf 69825364353055)) (node (lf 1153060609606910172) (lf 8707709976285125509168) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 35736342732825) (lf 8264898035527627112476) (lf 35736342732825) (lf 35736342732825)) (node (lf 35738222026797) (lf 1062947928283119636) (lf 35738222026797) (lf 35738222026797)) (node (lf 1908901) (lf 8707800029585975410702) (lf 1908901) (lf 1908901)) (node (lf 141303956250817) (lf 8781695128555888640080) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 43433863667727) (lf 3424585) (lf 43433863667727) (lf 43433863667727)) (node (lf 15637749927) (lf 7084333445201925619756) (lf 15637749927) (lf 15637749927)) (node (lf 106115288670369) (lf 16577708126) (lf 106115288670369) (lf 106115288670369)) (node (lf 9372026984762365821102) (lf 8781388854094412939290) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 10268893319) (lf 1080987063388209219) (lf 10268893319) (lf 10268893319)) (node (lf 11745419407) (lf 9298023806540972556346) (lf 11745419407) (lf 11745419407)) (node (lf 135254360342678) (lf 8117261023746805940236) (lf 135254360342678) (lf 135254360342678)) (node (lf 991351) (lf 8117504229121800667168) (lf 991351) (lf 991351))) (node (node (lf 103914654638229) (lf 1135012668878323776) (lf 103914654638229) (lf 103914654638229)) (node (lf 2023609) (lf 990890333708189708) (lf 2023609) (lf 2023609)) (node (lf 9371954918370892693662) (lf 8781316789903305113614) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 140204578824415) (lf 8781641067768174051376) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 106113677910161) (lf 6862999529118679597084) (lf 106113677910161) (lf 106113677910161)) (node (lf 68723570810925) (lf 990890334647713818) (lf 68723570810925) (lf 68723570810925)) (node (lf 7584161833) (lf 7674539170375017906196) (lf 7584161833) (lf 7584161833)) (node (lf 3260685) (lf 9445804944504986124382) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 286727) (lf 3440927) (lf 286727) (lf 286727)) (node (lf 11208532131) (lf 9298239962830412316700) (lf 11208532131) (lf 11208532131)) (node (lf 9298023808194401697948) (lf 1071955128343183392) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1958123) (lf 7674638249566820237332) (lf 1958123) (lf 1958123))) (node (node (lf 11879456911) (lf 3342687) (lf 11879456911) (lf 11879456911)) (node (lf 1417261) (lf 8855446056262632734764) (lf 1417261) (lf 1417261)) (node (lf 1794255) (lf 999920075568562268) (lf 1794255) (lf 1794255)) (node (lf 70926084153425) (lf 140747824168986) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 85232590831888008332066826) (lf 1080950781652107294) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 132503030849709) (lf 9372062987713613070400) (lf 132503030849709) (lf 132503030849709)) (node (lf 14832853147) (lf 8707601870102859120652) (lf 14832853147) (lf 14832853147)) (node (lf 17114833147) (lf 8191147092427720228900) (lf 17114833147) (lf 17114833147))) (node (node (lf 52229017165839) (lf 6346382606463792283672) (lf 52229017165839) (lf 52229017165839)) (node (lf 12953526453) (lf 12013649934) (lf 12953526453) (lf 12953526453)) (node (lf 6510223393) (lf 8781370833098833657870) (lf 6510223393) (lf 6510223393)) (node (lf 70926889590881) (lf 129756331606096) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 1171591) (lf 3522857) (lf 1171591) (lf 1171591)) (node (lf 12148056227) (lf 8855274911780210950174) (lf 12148056227) (lf 12148056227)) (node (lf 17114341567) (lf 11812134960) (lf 17114341567) (lf 17114341567)) (node (lf 16980484269) (lf 140747421515796) (lf 16980484269) (lf 16980484269))) (node (node (lf 1543675923) (lf 3408249) (lf 1543675923) (lf 1543675923)) (node (lf 12684992677) (lf 9297996778346138517550) (lf 12684992677) (lf 12684992677)) (node (lf 16040714383) (lf 1071984266676387944) (lf 16040714383) (lf 16040714383)) (node (lf 141303419347153) (lf 9445777885523826507802) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 51129505521691) (lf 963864887921655852) (lf 51129505521691) (lf 51129505521691)) (node (lf 8855301943827497287824) (lf 9372063005305799114848) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 14832853149) (lf 127552744914956) (lf 14832853149) (lf 14832853149)) (node (lf 68726792364093) (lf 8707800041680603316260) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 122606218076303) (lf 9150593950447406153752) (lf 122606218076303) (lf 122606218076303)) (node (lf 105016045559963) (lf 806234503185203220) (lf 105016045559963) (lf 105016045559963)) (node (lf 9445746397716005126304) (lf 8117414147233648443406) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 141304359002305) (lf 140753327095916) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 1155085) (lf 3440955) (lf 1155085) (lf 1155085)) (node (lf 15503581351) (lf 8265006128515753967656) (lf 15503581351) (lf 15503581351)) (node (lf 96718788228421268288241712) (lf 16577429564) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 140203907735787) (lf 9445804903823055896596) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10268876947) (lf 3277185) (lf 10268876947) (lf 10268876947)) (node (lf 1433647) (lf 9297996781644673400884) (lf 1433647) (lf 1433647)) (node (lf 1728659) (lf 81373255860236) (lf 1728659) (lf 1728659)) (node (lf 2023635) (lf 103364830920736) (lf 2023635) (lf 2023635))) (node (node (lf 51131384569869) (lf 864790094165835828) (lf 51131384569869) (lf 51131384569869)) (node (lf 101716973625493) (lf 1112477078286237708) (lf 101716973625493) (lf 101716973625493)) (node (lf 140202833862875) (lf 8781695091172493295628) (lf 140202833862875) (lf 140202833862875)) (node (lf 1153060608667254972) (lf 127555160834096) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 10625612834976808796184) (lf 6420241642551826022428) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 33539064504349) (lf 806232304564568090) (lf 33539064504349) (lf 33539064504349)) (node (lf 131407277777063) (lf 8781641049076476379150) (lf 131407277777063) (lf 131407277777063)) (node (lf 9482770506747171700928) (lf 9445804936808404729936) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 9961593105864873598986) (lf 3260747) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 12416589993) (lf 7084360466799689891884) (lf 12416589993) (lf 12416589993)) (node (lf 7121298999747529801888) (lf 16577822828) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 62129856946281) (lf 8117360110635189665818) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10671546503) (lf 864774701003046936) (lf 10671546503) (lf 10671546503)) (node (lf 16040452239) (lf 9298167921729048674362) (lf 16040452239) (lf 16040452239)) (node (lf 991319) (lf 8781343810401557757964) (lf 991319) (lf 991319)) (node (lf 2040055) (lf 8781587015776552484896) (lf 2040055) (lf 2040055))) (node (node (lf 121508719763613) (lf 1080981567977685078) (lf 121508719763613) (lf 121508719763613)) (node (lf 1564839) (lf 1044933529236733964) (lf 1564839) (lf 1564839)) (node (lf 53332690051153) (lf 84671925010446) (lf 53332690051153) (lf 53332690051153)) (node (lf 9445881521099734106302) (lf 8707908134668730171440) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 106113677893785) (lf 9297969746852769595420) (lf 106113677893785) (lf 106113677893785)) (node (lf 95509714830349899919622172) (lf 1062947928685772826) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 15638257833) (lf 6493974571253223391252) (lf 15638257833) (lf 15638257833)) (lf 3211535)))) (node (node (node (node (lf 548899) (lf 3244321) (lf 548899) (lf 548899)) (node (lf 1859747) (lf 9372080982320913285148) (lf 1859747) (lf 1859747)) (node (lf 4362592315) (lf 846775147242684452) (lf 4362592315) (lf 4362592315)) (node (lf 68727060930667) (lf 8707655917696434176020) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 10805715085) (lf 3244397) (lf 10805715085) (lf 10805715085)) (node (lf 33538393350157) (lf 9150666019036560490540) (lf 33538393350157) (lf 33538393350157)) (node (lf 1695823) (lf 1071977669606621276) (lf 1695823) (lf 1695823)) (node (lf 132507192107241) (lf 8707800036183045177370) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 120409073885339) (lf 774711504548495400) (lf 120409073885339) (lf 120409073885339)) (node (lf 132504104607919) (lf 9150593984532266614870) (lf 132504104607919) (lf 132504104607919)) (node (lf 14698569883) (lf 7674638245168773726220) (lf 14698569883) (lf 14698569883)) (node (lf 17114816747) (lf 8117414159328276348964) (lf 17114816747) (lf 17114816747))) (node (node (lf 88521357615255) (lf 8264843990133075312664) (lf 88521357615255) (lf 88521357615255)) (node (lf 12953526441) (lf 1112503466699915278) (lf 12953526441) (lf 12953526441)) (node (lf 141302345490653) (lf 7674584203072756809742) (lf 141302345490653) (lf 141302345490653)) (node (lf 70926889394241) (lf 127558113624156) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 11208351879) (lf 3260721) (lf 11208351879) (lf 11208351879)) (node (lf 12148121765) (lf 9150593953745941037086) (lf 12148121765) (lf 12148121765)) (node (lf 12819226783) (lf 936845487502917680) (lf 12819226783) (lf 12819226783)) (node (lf 69826572574827) (lf 8707800032884510294036) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 14161191059) (lf 3187075) (lf 14161191059) (lf 14161191059)) (node (lf 15906349229) (lf 8486511175887282241582) (lf 15906349229) (lf 15906349229)) (node (lf 7584096337) (lf 1153057310131617900) (lf 7584096337) (lf 7584096337)) (node (lf 141303419314353) (lf 6493992592248802672672) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 33537051025421) (lf 1116987275252531244) (lf 33537051025421) (lf 33537051025421)) (node (lf 483379) (lf 9298276032309361573990) (lf 483379) (lf 483379)) (node (lf 16980353181) (lf 8117504218126684389388) (lf 16980353181) (lf 16980353181)) (node (lf 141304224768221) (lf 8707854084876131860516) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 7010483411371519295630) (lf 6862900449926877265948) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 138001394393243) (lf 1112492471986126868) (lf 138001394393243) (lf 138001394393243)) (node (lf 1925347) (lf 122055320911886) (lf 1925347) (lf 1925347)) (node (lf 141304358904001) (lf 8707854109065387671632) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 9887652997285959254020) (lf 3309885) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 57727649128485) (lf 8855446054063609479208) (lf 57727649128485) (lf 57727649128485)) (node (lf 106115691323553) (lf 1062952878165819452) (lf 106115691323553) (lf 106115691323553)) (node (lf 140203907735727) (lf 8117288053041151606810) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10537345173) (lf 131951059927107) (lf 10537345173) (lf 10537345173)) (node (lf 12819243183) (lf 9371810779537410097204) (lf 12819243183) (lf 12819243183)) (node (lf 1810643) (lf 8707529812508821061644) (lf 1810643) (lf 1810643)) (node (lf 2056371) (lf 8781496943784004911136) (lf 2056371) (lf 2056371))) (node (node (lf 121506840682651) (lf 864793392700719162) (lf 121506840682651) (lf 121506840682651)) (node (lf 846777897163571348) (lf 846775145632071692) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 140202833862863) (lf 5903624714399380570126) (lf 140202833862863) (lf 140202833862863)) (node (lf 115457138711704186634747966) (lf 8117504237917893689392) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 10625756967207516225560) (lf 7895981168451274506268) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 68723570860061) (lf 1112485875318915098) (lf 68723570860061) (lf 68723570860061)) (node (lf 1108013067185963174) (lf 8781695092272004923406) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 9482761497348356702400) (lf 9445732885811436437596) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 113811198713999) (lf 3293521) (lf 113811198713999) (lf 113811198713999)) (node (lf 8560118009301034123428) (lf 9297969755648862617644) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 9445602264933327044768) (lf 17181335680) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 70926084202601) (lf 8781442897289941483546) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 1253401) (lf 1116976280136253464) (lf 1253401) (lf 1253401)) (node (lf 1450033) (lf 9298122889031309770816) (lf 1450033) (lf 1450033)) (node (lf 794649) (lf 87970325725196) (lf 794649) (lf 794649)) (node (lf 8658034793) (lf 8707854082677108604960) (lf 8658034793) (lf 8658034793))) (node (node (lf 6936696433977169445004) (lf 1117015862554853472) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 2023591) (lf 1071955127001006092) (lf 2023591) (lf 2023591)) (node (lf 8657838175) (lf 8707556835206096961550) (lf 8657838175) (lf 8657838175)) (node (lf 2105473) (lf 122058407919676) (lf 2105473) (lf 2105473))) (node (node (lf 123708011454621) (lf 7896071240443822080028) (lf 123708011454621) (lf 123708011454621)) (node (lf 139101174472891) (lf 1153057304628690970) (lf 139101174472891) (lf 139101174472891)) (node (lf 136905372803241) (lf 8117288049742616723476) (lf 136905372803241) (lf 136905372803241)) (lf 3178773)))) (node (node (node (node (lf 1335443) (lf 3195173) (lf 1335443) (lf 1335443)) (node (lf 29139809902597) (lf 6420241643651337650206) (lf 29139809902597) (lf 29139809902597)) (node (lf 4228341791) (lf 1112503468176310308) (lf 4228341791) (lf 4228341791)) (node (lf 1639371844329750572) (lf 8560136008302017871892) (lf 1639371844329750572) (lf 1639371844329750572))) (node (node (lf 114909770817677) (lf 3162479) (lf 114909770817677) (lf 114909770817677)) (node (lf 59927477723173) (lf 9372062976718496792620) (lf 59927477723173) (lf 59927477723173)) (node (lf 7449862223) (lf 1044957171353976926) (lf 7449862223) (lf 7449862223)) (node (lf 141303419363561) (lf 8707854079378573721626) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 981871590655615122) (lf 1008898685172187176) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 106114751766673) (lf 9372026971011221946454) (lf 106114751766673) (lf 106114751766673)) (node (lf 53332555816989) (lf 103363488743436) (lf 53332555816989) (lf 53332555816989)) (node (lf 9372081034554964132026) (lf 120957285662756) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 88521357582479) (lf 8264898033328603856920) (lf 88521357582479) (lf 88521357582479)) (node (lf 16711622825) (lf 1062947927880466446) (lf 16711622825) (lf 16711622825)) (node (lf 141302345490593) (lf 9445471634152094990350) (lf 141302345490593) (lf 141302345490593)) (node (lf 70926084087873) (lf 127558247841886) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 92369178460294) (lf 3391797) (lf 92369178460294) (lf 92369178460294)) (node (lf 6912598055) (lf 7084333443002902364200) (lf 6912598055) (lf 6912598055)) (node (lf 1581121) (lf 999897535378866224) (lf 1581121) (lf 1581121)) (node (lf 69826572574767) (lf 8560280123490093989908) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7748434236364146507923) (lf 3539325) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103915728511117) (lf 9371954891426951331886) (lf 103915728511117) (lf 103915728511117)) (node (lf 132506252353681) (lf 7674485122781442850828) (lf 132506252353681) (lf 132506252353681)) (node (lf 9445818464107210014896) (lf 8781388857392947822624) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 33537319477269) (lf 864786795630952494) (lf 33537319477269) (lf 33537319477269)) (node (lf 1466531) (lf 9372081032898448162936) (lf 1466531) (lf 1466531)) (node (lf 53332690001951) (lf 8781587004781436207116) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304224653533) (lf 9445795905419894161444) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 8191210140627843072142) (lf 9297870667660967264284) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 16845856923) (lf 1112503467102568468) (lf 16845856923) (lf 16845856923)) (node (lf 1941731) (lf 140747018862606) (lf 1941731) (lf 1941731)) (node (lf 141304224751809) (lf 8707863116264642429008) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 11543904397) (lf 3408193) (lf 11543904397) (lf 11543904397)) (node (lf 97318121824421) (lf 9150620980841263448104) (lf 97318121824421) (lf 97318121824421)) (node (lf 106115557171361) (lf 14764703795) (lf 106115557171361) (lf 106115557171361)) (node (lf 131407143362735) (lf 7674584209669826576410) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 2080579607) (lf 1008900880973979692) (lf 2080579607) (lf 2080579607)) (node (lf 131403519221927) (lf 9298239976024551850036) (lf 131403519221927) (lf 131403519221927)) (node (lf 14765670548) (lf 6493947545257412608012) (lf 14765670548) (lf 14765670548)) (node (lf 1126035161941164210) (lf 127554087092256) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 103914386186381) (lf 963875883037933632) (lf 103914386186381) (lf 103914386186381)) (node (lf 1515699) (lf 9396215820) (lf 1515699) (lf 1515699)) (node (lf 9371954918371161194702) (lf 7674512145478718750734) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 141304358985919) (lf 8781587024572645507120) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 123705863954589) (lf 9297933718055750565916) (lf 123705863954589) (lf 123705863954589)) (node (lf 35738221912093) (lf 12013748250) (lf 35738221912093) (lf 35738221912093)) (node (lf 7584161895) (lf 5903651739295679725588) (lf 7584161895) (lf 7584161895)) (node (lf 3383707) (lf 8781695136252470034526) (lf 3383707) (lf 3383707)))) (node (node (node (lf 927837190414786694) (lf 3244381) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 12550774947) (lf 8855301941074556616748) (lf 12550774947) (lf 12550774947)) (node (lf 860241) (lf 999913478498795600) (lf 860241) (lf 860241)) (node (lf 70926084202545) (lf 8707709964190497603610) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 10805780631) (lf 1008892088102420508) (lf 10805780631) (lf 10805780631)) (node (lf 62126769446957) (lf 9298167925027583557696) (lf 62126769446957) (lf 62126769446957)) (node (lf 6376104027) (lf 8560009903114404757516) (lf 6376104027) (lf 6376104027)) (node (lf 1153058410315186360) (lf 9445732852826087604256) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 8117414155484147122316) (lf 1117024658647875696) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362543157) (lf 806225706689396750) (lf 4362543157) (lf 4362543157)) (node (lf 70925010329633) (lf 6493974567954688507918) (lf 70925010329633) (lf 70925010329633)) (node (lf 70927023841345) (lf 140750105870396) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 123708011454609) (lf 9298023790048298139676) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115557138605) (lf 10737836064) (lf 106115557138605) (lf 106115557138605)) (node (lf 7315742819) (lf 6936714443421567451156) (lf 7315742819) (lf 7315742819)) (lf 3293461))))))
set_option maxRecDepth 524288 in
private def p41043 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3b74771910b0ec23b6c28491498b2e15928a3d1471b760a646d65147851e451c7bd8f7d052a450c78a5147851e0a4414c8f251f5a450e177913b8c1e41c288dcd83227e33da81dc4852076188444c88a111021ddc24c849b093a125c241913b223636f46db8dad088a451c6c191431b6a161c29051438b32450a8a3c49d1132228444088951172233440a84830b261e9c8a3913d1b69451e27d81d9027e451626e8d5ca28705b428485650a721d9c3a45141892e44fe017808500f944f60a38524a277121481d8621113622343f4849d090e446c65e8dad2232015487a81370046049c6da8d6f2272357288dc4852076188444a88b9106a125c893911aa27302d48365127805e023403e511b805e020c1678309088a112c767503b893a36ec7bd84452272446c8908f990b0e40ea88dcf7b088a125c89384991f421ddc25982f708ea3b842c9903b1f32142488d51399ef6125c8959137917220d418482cf226b00bc04151338c1e0a32895cd31092e121c3f18055005e050c03e808d1dc1449e7bd844509323e843bb82f7090e15ac81d8f990b3244ac23a8ee11136449c4468d310fd244c60a18054a0773dec24c8fa12076049c09d814d1d1638ac897c0b5225b145408f503b9ef640ec698849d1b76125c24185251106223441c8309059e0214040503b890e120c0a7903aa25715ac24286211ef611143bb8499223a0bdc2438599223e11d48938d31028601543f487e3111a22e446888150f4e13ec0ec5127888a449c29a9129950601644b35127893a36ec892c08500b9448e7bf87611ef944762428fa1223a3dda890c08720b5447e2428ee11d9e447614c8620a237159457d864f0d85446624290f8a22f1bd43788568a22b1bd4378855ea2270844010511186d61b6c2ea510f82de082a172c2e500fd44361d98120a2173b8487a8cf6a21306940d78e52a20f163c76d51058256435c05890ac90172284405510384220b32880c6a70ccd43fe108828ca1fb1d842b250fb84ae410a857c893113622dc44688050fd242ba87cd0e700a543de15d8326a1eb1cbc151814f21e71884878cffd00a943be31090ed8ace220a875c45b08d60dea874c341067e0082873cffd0c413bce2c0858f1de5439608380409b9716046e550e38fae195c3e850e185de01fa86fc88d1071437686e90df0aea16047eb50dfa1ba3eec2b68fc2a1bb15dc2c685831f65436e86c826706f5436613a81050089435e0248023027a014286ac04300820e7408450d3833e068c1bd50d18046015c867cffd0c3d159e446889a8ac7159c24785628cab124424985608c9f19543278494a19b03b427248478de210d442347718de21dc2865c7150e91432635284c6a18f05bc0b384dea18b33cc09c8ec6a1870d941b081c0a183166429c50bf8fd6216c43c50bd91722252380c6ef0e0142168428348a1770e8438043ab828a39ba085c33702160eaa85cc36506c206da461c85d1183230c46050b78a0e064408750b586e211da859c1f308e942c6058810ea15f0144002810ea15b043c855d0010fc142a607890a78996139a852c375036d428e44388b710e1210645888409097230c42550a1848e175a84fccd9025637aa37fc6ef0bea1bfa84ec6950d1619fc7e5509b8dde1bfa84cc62b0e8d425e2168476908b10e433247dd8fba21121a4c33506914256378870f0ed9378e19d84011bc520b6452882c86b70cec1ad4de3871e0d5a457c12b1bc520fe3158748837b20fc45741b983720dc40de5093826a336a848c1d1211f1f8c846c8b91029422e377908706c61bfa844c6ef072a1bfa843c5b50bad421642f883f917a20fa423c71b0ee11f7e3ef884706b920ae458882a9bbf05146ef50838dae0dea840c70f0dbd41fe2e7837aa0fb03d41bd507b827204ac6fb5079867a1bc438d86de86ab0cec1aa435986760d6283bc70907530cdc1d450758e1e1dba839c60920e30844143506f841e094a3fec8a10ff941b6287811e86a70cec1a9506b8dea03a426584e4a0d31d34833c6d30b9541263779048a08b1bbc82250658de6092c2dd85d488f31b5426f447588f20d8423a506396022cac3cd8b2ea0c32c1c59c877f1675417e0ce905d816a047a82dc16d00b91ee63dc842f0ee141660b2805ca0af035c02e505588d211641bd50538592017a828c36f08e1413e0b9805c8e0b0e6c382504d8dde0e7c38242bd857a017a825c7610b36199c249855ea0930e7c381504787421c12822c3a10e05410e012829300a64106183903f8fc622e441a503d85b6199281dc0550a4a40e63f390379142220281ac4cd0dbd40ce3048494a063180c24a502f842e1b7a816c10101b940ae35984c6904b223441250298a221b7a813c3af03360472812c2d100d9408e28a84949ff700947fd8052a043129c35084c480a70124029501f8142406a80ec2b900bd01b6025806ca0370aac02f5019803a405e1398042a02b010c0209013873a09da808c6750c3d403e1ae883d1186211a806c2690085402e27f854aa013129c26250078fc2401645b87eca00703fc1bd5001916e20127ffc80711721fba7fec89b111a1fa27fdc2251ff31f947fbc8ad10413fd6254807e9fe712442614ff1886a1c6c1e04fef895e020a58cc22d004109c61cc81ef02110996138826506f51bb637586ed1631113e1bf83c5089d) (ReplayFast.packedGroup 6 0x453c221919f030646940459177235e22e444a887d223a188424f8e8b1f5a46a42928f992363058402e51af811620d418482cf235b00bc7fa51ab9d1a1a947475177a30e12d4410914f233e060c8d2808b0886464424b8487090a120c8bb911d0c42127c7d691a903aa205445c880710fa043c29280b11f32413c71551a98ad615fc8d3c4c70d4a3eba8d2c443232212147c58f8f0c42225445c8815234715e40ea519fa282461a8a7c4b5230e208417b8ed9223e3b7404588931132127c45b88a11dc62014440914f0306467c72991a108ea3b9422288fd12ce05843a751a1892e120c35284c70ad616842928edaa33f125c243848305de04447fa83a5229600748c4c4930519453e0458497229d461e41084b5092e461c7bb8f73093e3df4017809121c1461e4108485229a461c093911b088645bc0a1813f028e34b46988ccf1a56188405a906d07db143c44a88990306048c45c88a1074a205442a83ed0686037407b857903ad446e243848519ee442c0a48edb09ba37ca879c487090a3e3c8798d28904312d48c48821024e446c8c78f72a23720840939189096a446c0d7918f23273b640968e82a23720840939189096a446c096813f028e44248c7c08b00b944267418e2322723e22410d189096a44247b9808b10420a3c02f4821a31212d48848f730116125c4108e79035e463a410c48522123dec3108897115a208444a88b9106a224c45b8805231212d47b9808b1d9e0bdc24b84870906464c7bf84750896259c184874f059e413c0408e1b030642c28c9c08b092e121c241859b098e1ad47bc913f0306043c009800523363c548bcc257044944268c484b52322464c0c181af2212110c8bc8443096a46442438485090645dc3108f8f011600bc7fa805f059e09e418488351172201c08780ad004146760ea856b0985466e158805ea2ef110c24b9176a3330c241679195810a465a89bcf1d042244da884d193030612d48c49191092e121c2418ed9223e44240458893112a225c45b88b9115a201441a88210222043c009800500be0ac475c919506120b3c8cbc02f00fd46561e28226a32745048c45191851e0a647c7808b00bd463e28a807d0102006c092827b00bd463628a8124a23746240278065092e446a8c4d189024e462c7678d1f025604f40a28e791c363dd40d79138a317462c0d7916f1ca604dc67b518b824e462c67b916f027e145482e8ccea317049c0a1814f026e052476d8e53227237ca8c4c487090a461c7bd8d1f053643ca8c3c4b5090a45348788443230e34a46988621112a22e441a9185a30a0c228c3d14d21e2110c25a8487090a01543f4888d113620e431083091f1e4616167917b805e02447fa5155914221528a6c299052e34c2878c487223e43c467b503b90b61faa25ac485093a126c8a3903b22aa36ec6d6862111322284440849d093236dc8a68d83033a35bc25a813b026645168a28db4896b127424c8db7093636f424b860f22f612d46da517b8a12125225ac48309694596243813700a9453644c88a11102215444a88b9102a12745c984991b6e126c6de8183092e110c8a68db50a124594093812d027e35bc6ae81ab016a45ec0918dbf074a164c1f681d7068603dc06e51658886225445c88152257060c8955131890e44c28aad03b0306126424d8487090645540d281991f463ddc88e8e87112622dc402918522ca34b28c2c497090e120c043917d022204ec0998f95209e389a8bec3a505de183c146801d00fd455681d8183093a126c8a38499090a45547bb8f7b1d9e06bc0d986211cf2224c44a8899116e22e44508805102a22048c08d1f010a45f48c1c12700b946062438483025642ba8becc4f09363df424c8f77092e121c241810f0162386c8be8f7522f63dfc2c9917f889607528bdc76122f545f624185890a4945ee284859722b2157a8aac49d0936451c24c8497090e455476e911d0886225444d88b9111a20d43f48309059e00bc03f8085226234b28b3c2b100c5455e34f875b0ccd20664508818a2ab127424d91472076060c0d7915722ce45cc8aa5179892e1214745862122ef00bc042889500fe22e41679175906a0c228b9c49722e300bc04290e0a2ab110c81d8183093a126c8a382f722aa45be0a1812d19c54556243848522aa338c8798e8aa2ab121c242916d0c4234c402a91550fc545b62438483112622dc402811105de45ae1d291698c1e440e14691030511459e24e849b228e40ec0c181af22ae125c2438483223e442401782ef00fe021467b9165826e42ba8b1c8b910f9458634f915f8c1e199a8aec50922b7125c8a5515989b2139a8abc49b090a3eb47718e8d0c42110c096889522ab22e440a912b8b1e075281dc49d0936451c24c8497090a120c81d912b1b7a36ec6db8dbf1b5a45243b086211b6a22644508881229a360c2cf85650a2a35bc8a9c13b0b0214928a6c483229944ae24e849b228e40ec24c8497090a44ac7bb8f7f1ef63df4310914911323dd4450888122a6449c767515389323ddc24185890a4a049c09781411cf244bc70d512b892e449c8955151806a139a8a7c2ef010144ae24e849b228e40ec24b913f225545362c4913ca297183c24a5137856208e225ac4b50a4944ae24b914b088644dc24288950c4244aa8a4c5090ec245228a5c4990936125c24384851dca)) (q (ReplayFast.packedGroup 6 0x15422187e90fc6223445c8839102a0c2416780830306468a440c02f092e121c24c8edd110234b28a7d04b1f22127c7c5504b893612647d148818886015425ac7e90fc6223445c8839102a0c2416781dda256020a033c497096a07740338dad1ef63dcc2508f772096347c4408ecf0b3a027c2614881896a019c7b981dd1b5a3dec8258d1f09463df42428483235e3dd404d805f00ba0a3c0938621113222844408525229e162c7bf51af80ce077488ecdad09423ddc251915d1ef9412e2508f7709463df46268c4f092e0a6c88c802500463c5470d84db0b861b7c410c5130c1a1252033c4b500ce20841478299229a3e3c04f805e9043019c0ee8483209646bc04f9059237212848db8821223a3e548dd8e269043019c8d7904b013e20828ddc14d22f946e604f9059090a120c6dd8d5d0c4222644508881236e46e46da51b7813e46da8d7d04b00ce12d424284831f1e188444c88a1110246bc82d8f8920b2388c8dcc14d0a4d46be825809700cd467628a8120a28b085c14650fd8b3e43f2825c06703ba12d42438485209646748a284a1236e45dc2ce91aea36f125c8d0476b8ed615928dac10704d6011a8d9c5a70d4a13228d7cd2d23533e8487a8f94a34f121c2428d351f5e43d47ce51a18b46130a8a2c487090a36ec65e911921ea008c8a2519d896a019c052904aa3270b3c30791038d4a43ce3b08666a097121c2428f8f1a5243cc87a81491f120fb626e8e2280cf412c033812707da0a4414c91671e490fb603381272096017403391032096077425a809b07d9447e287849487db110c09f8147228a128c24b919307da46a47c8510380ce049c82584b51db2215604d805c90a7183c8d24067a09612d4033828f05323e3c3f6c09b00bd019e82581dd096a125c24284832206447c22187ed059e469c251806710aa466c8ce88b9112a214c43e862107e23eb479283451c56413c8d0519da096440c88f84b503ba1fb41678443234e128c0338855092e20548ce4855888612147c78f910c42183c44a88991172228440a883510aa073c18583ef01ee09541d2828d003a00fa8d3c497090a120c6d98dbb233618846ca88991142215444083f1068a357482784c31b6a15ac29247ed8886121c2428483061220d441988b9116e225440388530fda18841f88dbb23363c941a2805d1c5605647458185021e003403451a19f3214942c5856b234d447e88181dd096a0bdc24b8ed91b06447c25184a111323b8c76e88a11102468423a8ee5088a259c3a7911b8a12452a881d04b03ba12d4881809b223546a63079022a34b0ac4838513784220a1288dc443090a3e3c6d986210946225444c8f91117222843078815106a2154184830b07de0fc4167806704aa0e941a18289051a073c89b8059003e03dc1a280dd1c45440e82584b501363b62878c2110471432e2cd84c0a097077425a8497209643c4093911b027e051c8b78143199e34ac6948cbd016a143c25184a1024634cc6968595098e14e435290caa09745340ee82f7092e121405590f1024e446c09f8147088645bc0a18ccf1a5632f45b08d31016a143c25184a10c4241b40918d331a5a22540d58595117214e441a84d90e2a0c243a484e7059e1a9482550f1a29a077417b8487090a43c422191a5117220d418482cf2206188444c889b1142223442a87e907de01541d28cbd094645a469951039b7634c425191311f5a1fa4307888d10ae0fbc1d29102a34b121c24288950fc6188402a8d30a30720148584a4d82a60172524ca4d078a2922466c39908dd151e2b8852483bb151c4668087230607742a388cd1ef6021c242848322423dd402f828f232318848bec8991142220429341dd8a8e2334043918303b94426716849f1c4d077625a88cd2322151c0438497090a44240c181a5033245f48d2911d0c42127c7d681dd1f5e169c86451a58a8e233404384b5232244240c181a5033245f482c91a503bb021c3bb8445224201743a781dd12cd469644988b7100a125c8d2849f235242c48d591af1d1d42c62438483216146a68d48e2f235f169c26351a99c5a1a9471751a5892e3e942d384c2a2fb125c243848509063e3c7c58e830c42127c4498f91116e20148be8110a2ef125c26148cd8a8e12d44668f7b1a3e3dcc14d9119012a008c01791ad1c3523362a384b5119a42bc8bb91090332463c24f91a9234946b60808040a353025417791aca34b34cc09b8e8ca31f34b409b8e86a2ef125c6948137224e066474150af892e3fd60d29126919b45342a384b505ee121c242848321e602544669109030606648bb849f215e463c3108d311d1601543f088b7100a0bbc0888ff5074a467e00e9132a31f121c44d916d111a338c3f48054a15f121c24284831f5a34cc74690af0c4144268848546a30f121c2428fad1a6643d47cd5177890e120c88e8d2d215e3a1a884c497224d23362a384b5229a43cc04a8821892e1e8e2ce84c28a8f019425a84851042461c8848f771ef63b3c7b9849f0116451c3108895113222e44508815119a22048c1849f1efa453c7bf844b0afe1e8c2a381d4a29f125c24186a5098e15ac2d085251ee944268c38821096a46448a7812722ee110c8c783ed828e04fc0968127090a3e2c7c791931c463e248848621016a0fb28bbd18f1db1453e25a91872322208424b84850906) (q (ReplayFast.packedGroup 6 0x460c24b91091fea3b6a884d14d090a433c89848ad83ba019c45691092356475439391df2391478e1b8846ea35744240ee808b23564786299805ca35744240ee9177811645da884c8ad03ba019c88491d50e4e46ac8efc5a11b7e12847d251d59b7612847d051ab8e4e46ac8ea84a1093e36f28eacdb709463e8a8d5c497235612848e68dbea357125c8e68fa4a2db01543f188b9102a45b48575109a21222b47d0849f1f5a34c46368c6f03ba125c8e5850f1d1646ac24384830312441426e8e2aa39f135c8db51aba3a23b82884d14d03ba019c24b84870e4e44242b585a30b423b9469a916f8886050c02a87e3117220540ea916d830645ca884c0670e4e453445681dd05ee125c24291d3239e4424319914b0a1e45bc8ea86a523563e940c4916d0c3d47568ea81dca3bb15e453e5181892e4732884c7210e4e474c8e78443090e1214884850f22de460424f8d2d23b7433c02a5181890a34cc7d18e8d0312460430f5109890e121429c812709ba44248ed849f21a234b28edc4871a663e8c02a857923b303e48ebc7e7103207628eac4970981474e24b91d1812a46828e7c4971dba3b9424f8ee3239b1a9426051cb89ae46ea456c1dd115a16548e4c497238b026c26150a98dea42a28dfc0f9018d219e4588866915b46fc03381dd0a12125c8a688ad1b76128c8a58fac915b1c842ca85090a72049c24b872709ba135c24a84c1115a36fc63b8c79094646dc7d848ad8d4a121c24291c521a222b28e3c6a1098122b665e84a31a651fee45687faa38b35742518e2ca37f125c0ee8595237e470e04584c2a37f125c0ee91bf0a1216540d28095222e158403e84cb22a146fe033872103ba16542848539237e06bc26e8176a383184424a51bf83ba125c8b951a98c2642c28b9c02f012201f2885c217004142c630886de90371ad426041dd80ce1c840ee881b1f1e442c14c872721623e2c8a784a122e636ca8ccc1cf22b3201445b8812a1633e4c85885970a12317424b8db3094645647c850b19f26165c284853902da3b6422181611d0605cc7118127092e44fc0c190b1100a22dc4199198a2e33e543978fa0a2bb3b843978eda9037019c24e881b2316126c0ee849722ba45c47d6515d8936125c3979141a2e23e6a860c2ef22bd206e24c849d03ba019c390881b02da22048908db691031424860481b83ba127424d91470932019c39088811dba36dc221915d0306450474381610a1e14e42b5881b215e04fc8d4481b9036223441c830b04aa46f6017808500854506221849d093236dc0969141235346e4713515d8932125c24e913f1b6d207642d881c9103126c24e8067092e14244408dbb172636f4393915c9103127424d914703ba019c3908881030606bc0d991a90e4e3b847458593025a42bc40a88b9100e42c471591b9810a413a8d4c509092e46a48dc8ee518ee31e47478443025a450471784d9237746dc24a51b98a12165c3b0855f214f1bd485351b78c1a182c36f51a98a123ec47718e8d0b2e110c096853902e638b48a0d0b1100a22dc41988130616073c12a80f7005e021401f4881a2820776033849703ba460c885849d093222048c58ff5090e12148d4518f834a43f28b5c727226b1ca47cc510b9f1e1cbc7c4488180ce07748c1914d05ee125c2438483093a126c8c3910b0886050c89887e90fc21f8c44688b7117220e4402881506120b3c8c58881226a060c0d790af0b123a148b58110a31736ec3978db4a30734c43978d2aa217121c242910b1db542be22181d483bb453403381dd215e462c7c78d290e4e3e4c2d284852306143c74190cf22c9226e446889b0c3d460e3908487090614e4093816902ae460a8c5d14d090e127424c8db71a5a3e843938fa50b4a462c249850f231e3a1c02a87e90fc2223445b8839100a46dc26e8e26a36f125c2438483016242c40898183074a0f2c18482cf232f0a3400e8082a3171c8424384830a72049c0b4815700aa389c8c58e86a15f45343908487090614242cc8539024e05a40ab90af1a52460e71191971d0542be284914d092e121c24e849b215e36ec65e8dbd1ade357439380551b7e1f8487e88b70306460a8cbc0552317008c05887e10fca22dc45688050ff6044c1e880caa2570e9414641dda29a125c0ee88811a523b647c59131088612843f48db3111a20e418482cf236e465a440d14d092e127424c8edd1b6e34b422191310fd2223441c8309059e465c24c8edd110234b20eed14d05ee125c28481dd1a523b64898814308861fa43f1888d117220e440a830906160b3c12a912b232e36cc251914b1f2144ae76c8497015600bc0418183039e12d607b804483bb12d47708443229a34c489887e9111a20e418482cf0fc622e440a849d1b76462c24b802f03b912d624e849b0a12019c24b8727096a44ac5c98dbd22bb36fc2cb9159a2921d84854855ea25712748c5849b229a019c390849722ba456422191310fd21f8c44688b91072205418482cf2256020225ac0670e4e126c8a6872105ee125c055802f22ba12d48acc50916c234d4699859722921d8429c81af0366157c8ac8176896b110c24e918b092e12d4898515d89364574771518ba316360c0a18cbca36f34a476c8881828622028d7c30903aa0b3c0c18082a34712647d0488185ee02ac0178497090e22046948ed91f16) (ReplayFast.packedGroup 6 0x2132446c88d11a1215e4468856910f228446747db916e1f6a3ecc8b70fb121be45b889e90db22dc44346c991561b22435c8a90d911236437848c909321b424647db90d612321aec84906b900663ed80188fb31f6400c50bb8dde42ea850c6f3214141d626990cc8dff1bc483a439f873e1bfa845c5ed2115421e37990868f731bc43dc50478dde411a382c6ef0e091db6378876c8eeb1bc43ba476f8de21dba381c6ef0e051bf637786fc8ee71bc43b940bf868202fa1abc33b06ad175e37985d68bb71bcc2ed45d38de6174a2eac6f30ba9176637985d889c71bd427144e58dea1392274c6f509d1479625791e4a2231b448885173895245ca839c2b320e5485e2fa90488ddb1b9c376488b9142222a856c049026202c48568056a42b007c13f8122a4270a9c838410386f6040c908c34f01b9475628691d4a41f1bdc4bf520d85ae0ee4846520b84de098c0cd9209832e0dea903c2a7047147fe049810122ea09bc13190d323fe0802902c2dd06f5228e44688a2a40716f436f52018eaa1932172c4af05c947fe869809308ae0c441bd803500f547f605191fb88da1adc139832f008e010c08382d723e5119e23391f2a3f31c5414551f3806247ca8fbc45705c60cba8fac09720b547ce019837aa3e317f432651ef813a416a8f6c15720d937fe01180251bfd47ae1398046a3d3183c16d8286a3cf1cbc29251e5806e0bc403f51df872203728edc4cd0a351fae3f5885b110a149a8ecc1a906f5475628586dea3a7143c8e551c98af242ba8e1d0ed0c4546ae0be88faa34f09d41bd51458e9a1f4a403c8b9100d39568a2813b028e39528a2cee7025a3a42846c611228921f6846887ca32f17e42da85da9cf7171c7924e519ca233d4670812f1a413946728812b028a39ea728ced1027239423f1c8b90fc5314e6288c5306f5464e2ca84c2a32302948d0518f813e01727f8c33d1fe1462e38c8770a30f1cbc31051858b4e13228c1c27d0929460681f8308a2ef0bac1bd5175805e00fa8aec42d22ba06fa1e0c33d08660f028b8c12710a9336e66d8143025a051c673516f85de3fba66dd16f029e04ec66d516f99f604dc72b50c98b3643228b6c6d30c1a175c335516b92d225843c18964a2cb162c2925161867a0f028aec36508dd3746393872f1ba1139e37a84e6a2b720640e74805900a031c45b87f6a243110c184511d8c261b7a884c44507dd440e15890db84220a2a24bc299092d3fd630782889077216c41d49ff89961b7a456c0ad01ee0312453c2cd05de183c87f4895914e1b2241cd12913fd20463b091608aff0bbc3079196892f1cbc8c84487912220420eec895117245d2045c1cf09ee0752033c06703ba3dec41c808b090e3dd43928f7f0b4e125c2bf8dad09463df435280a5098d15fe3928f7f0b4e125c04a84c70d4a3df424f8ff51eed121e045883903ba3dec0338721090e347c0b688811eee12848908dac890f121c242829b23a636b42508f771102049c0b490d11c35022e41c81dd1ef6019c39082f7092e15fc7ba87251efe22b468f808b1b5a128c2508f7d1eee1a943b0859b0fa61f341cd9102811745dc2cd8f77093e3df4352849701161312456cecf090e121414d88ac8aff077488e883903ba3b3c7bd80670e420bdc24b90db1eee4424045904f1c3615fc2d08f7f08ea03e4225808b11de00bc89f912381ca43522bfc08b093e3df476782f7092e131c3528f7f08ea112c2bf8960a213077441c8ecf1a3e44242b585a11efe112c26e8e1b21ae04f48ec510983ba3b3c03387211ef620e486d8f7705ee44247bf8475089615fc0488960a213127c8c08f7ca1b7125c2ca91c30b2a142429c8127090e121468f829b23b520e60ee8c4d189e3dec03384971ee6127424c8dad1eee20e47ba87251efe4424891859f08fe3de4017913f010a06d40d9804321b643528a8c5232263458c4395123a21207747b9849b09323ddc7bd806710723dd439291231efe12746d68f7d189e1c8424b9131010e06948c7807d0ac614448a85131893a36b424c8f7709363df417b849722621a7c8a3c47f1ef144be0d7912ea283225445c8872a2631f4c3e6839b08de06d417985650926199a884c1dd1ee6126c24c8f77107212746d69147092e3fd468f8f751ef6121c2428ecf115b05148ed483983ba3dcc24c8f770a12126c8ad8f7c83bb019c39082f7092e0774456916b2212462c25184a122e220e48a0872f1f5e44c47d651419f3a3e6c898c59b0ec21a943e987cd098e0e6c04f910388de10b421585650926440a41cd18b094245c4251916b0e42125c243914d2306469c8c3859b0ec21a943e9843f2262053c02a87e9111a20e48c98308a263125c2439193061220d445c87e3226201548b28edb024e05247428e25033a44ba884c067115a45ac0ee84972212457404591411f5e166c8b8849f1f5a1a94262514183ba019c456910922ba45ac24b872f1f3a166c7ca849f228145762b5916b092e121c8a6918322de053c3978faf0b4e45b48ae516fa30645342b5916b092e121c7ce85a722de4572884c1dd092e470c88447f991721fe2884c067115a077488491831f32053c24b84c323064534243809500aa45743f490df229a110c8c2510980ce22b48c1916b03ba125c3978f9d23563e5424f8f9b0d4a442426380951db546ae03388ad0e5e)))) (q (q (ReplayFast.packedGroup 6 0x47cc021527b8a0a49ea9bfc2b926fb1824145537ba17e12e29bcc105069a0372944c0a325114dde000806aa6eb048c00f828aa6e7008c0a58050a6e302d49b7c3b302454db689884b8a32b12bc8ca4249804243a4124837a8e271c443898494a6d7078403a81bea6d310943ab5367a0921f529a0c02526814d963079212898f168c2635363885245829b0c7070ead4d7e3bf8451883a11429aec6030c614d6e38787708a8f13fc2a353598a1212ac24a53578956452a9aac0250542014a98ec00100a1210e242861e8cab124432a855f08761dba416c82d1085417698e905ca6a7165c93e53518a2a056482e534f828a01429a6c50f024549f6255927ca0bf40dc290460782a2417a246d26109fe1232302c6070c0a4d2e26b86dea69311b419853478fea21e2413c82711394d1685f8050a68712b42b053418c3e3ff4029533f8046014a99ec30700de4cee8028832a673165c29c533780360112953d2a70dbd4cd628a81bea547183c9515333a0ae0102902d205266306cc03e532f8b6a1b7a996c51326114a8626d92a0a657006c091532985a201ba812c4a320494c9e392858b0a514c961c286e6a64714e438886dea64302c4976531f8e3610d43b7531d8866048a89fc4ad035e44fa98dc09905854c661df871ea62f063c2b992dca62b146428b93138b7e1b7a246d03709194c463f790bd20214c3e90d92d9261b1fd4442530ba3aa1b7c984c6130929448e8918040a307465428491828113022480d53078132406a981c02f011e48144679302835b060c82e41a9835206b4467930586f64c0e0829174a60303c427450118bfa404297fc5b709ae44728d3c267234d4bf628292ed0ae6495e8009256a5f71424819520580fa481403f52f987260d5a400c80111090bc617882f306f545de1739176a5ef06cc0da837aa40b10dc90252f5805e023c80644d389a6139a90dc57324354bce28c8494a5e3057405a8122845f08bc01052a1a5421b7a977c8510d914bb60c48507021d4bae01a803706f547660d691d8a5d34ab424a52e78a0a0614087915903a149d6282818524ea043a414c10523e509763ef882904b94b968db9266a5c71d842d952e1830601aa96fc18f0af24b7696c81d125b720643f852d98942063c03552d780d6401c02852d5815a0492969c60324cd4b463079266a59f0a1c145824308620bd2966c5710a414b2e15c8062a5930b2403152c78ffa1f9a962c7fb10114b0e1498052a583141409c8112a57f064445551eb814647aa95ec08d005e010295dc39704ed4ae616a8286a56f12840c8806e845702d406e822b0041449e26784de834b06942569126a3cb023425791e521a6449a95ac08d005e438625790e0a567169429c52b187220d52957c21300414ab630386050dbd4aae1aa80dca55302c40988890a54f02d495052a5a3aa1b7c3038494a5470bbc14652a18a320efc091529789424a5a94fc3950e014a7630482ad050d4a6e28b86dea53306649245297832201aa94ac09720394a4e24a92918b7e133428986dea51f0ab413986ad06554a368208056a5171f8c02b419f811a00bc0ed81a3033e4a26467803ea50f0274161c2c300bd4a163eb87d50e1e1dd2941c4350e361dd2940c09700bd49fe2828112a007041c801526189fe4982464c43122c1045e08b85170a3240bc1454487890e23243ac527d8ec2157a93dc0b1026a043a1e0c71d078149e61bd927781d603bc010527590161fc403552738162043a938c81f044949be392868b0c4949b600d8040a4d708348995269812e0172933c4ab204549968b0908ca4c70b3c03652618ada148a92fc02704514976336861ea4b71c943458620a4b3224c30f525790f6148a92ad1f3007d494e400889ca4a3027480d524f82720152926c0a308da0802925c5c7059949260a8905ca48f028c13992458202011a921c5170a32480a920c2d706f548fe051901690bf028c139832e909b1144426885ea47b00bc04691aca47714140885239842e48de26d86dea46b11b4353832e9197214446552338296008c02b52318c4248be2458524a45b122c293522b8a2a2282914c5ed0b6a172a913c7610fa5489607f88cea43b4004282921d021d488e27f8848a4430d74463521fa0021414089921d802a1f6a90dc4ff0a4548660808269007d119e22b846684cb0994197516d8a0e22aa8abc2d506f5452605880c6a20b17f430f50fd8dee2a5a868c50b0a1a43362e186dea193173c12950c18956446a85bc053000201b2856c191112241ee006806a8c9b17f4168864c91a3011c467c26304de0dea45ec0a3066122ee24288b091731b2c8b648b7809a4412458c04921a122ae01190ac915312ac86448a58c1a455a450c4ab21f91dae255876a9123013485b46f9826241ea1d3c337074d1b9e37386f88eb31ba43ac47578dd21d5a086c04d0219044e026811282230134088410f809a043a037c04b00dd0d1e19a834680d3012c0344071809601c2035c04b00d5113e20b844e80a3012402840558092015202bc04900ad21ae25790c090c712ac8a4485190c62142417c863105d216e458886a86bb22c41ae485990b62162413c85b104d203642d880c9003216c40047f590b61fd2424c8b91091006645c8018903f22e440f4869912221a2418c8a51061225645e8894913f22f445d484d917a) (q (ReplayFast.packedGroup 6 0x26bc0df4ca199863282272c4a509c9343e1a2829113a1342609b8d069987111c2228eca99433b542258f4698270d144c84bc5894a130a5d5c31f08e92d1614e805694f713bc4b54a798a621d1a536c43b0ee529ae0ba806294d3033c01044b7896e24c21e9c3df07ca0f4c56449d393a60f244e883c513a90f264e983c9079e29ba405c0a92365044e05880231016044a4fac33b13ea29a453b83d713a1274e4e98a6d07b629e2534c9f507a20f3c4ef4a1f97620d1460949f5867a0cec53d8a6d07d2274a4f5c33d067634924dfcd0f17551b465d98d1a8ca7287c534853f14d515fe0b784108a5b14b45418a77078a29ea296c52d14f20f44537452d87960f7453641c181ca0702073c0d906b1038e07380e3004108de287850b046e040407f80bf020e1b44689852f0a5a194c3e887cd08ca1a642bf46538de21d8c5e291f3004115fe6898ca1046e04048fa86d10a1a143c28484fd0926330c2bf82cf05de342487186cd0ca610fc336869f0b960844145828f168a26fa368c2370a1e14242498341067a0db419f83690afe0a2c16782db05de07048e684dd23ea008401c852f040e119436882cd0b8e1edc4f546d18da21edc4fa4f11856a3dca783c49d00d9385617482ed06f534960b784650e86103a689c23707421bbc28587030d3e344c0b784650e861f4c2de91d520f20cec2074d13846e47d41d087030d3e1bbc5e2850f0926123c2f686650cc20b6c7f8828b0b8a492a687c29b1765342617482ed2005341e8009005094242b266bc47f1e9d330e7f893630fa1328623686a70fad315e79692a91cbd30fe12b8345045130a634c935c846f14bc11b4beba56e3ffc3f7800525152f1e0768020978b0cfc10b91d48aff2f149d642378a1a143c247823705de2f145e3857f07824eb25e3c23708ca0234105480b90161f9c02b4bc58926123c5dcc6f30de219aa5accb591a252ede15182a11e0d2ece5d98f47053a3c425d9c29705263c625d5c8ab1a4a2d561488d0e8f8f24c449784ed126d08de11b850f0a121f1c5aa843304fe2e2693b81c096ab1f1c11b850f0a122d540e0837901de03ac9d6827900411f1e11b850f0a12124c3e383c105160a2419f821705da07041bc91d48f8f143c28484650e861054208833b086607041bc80ef01d61f1a4d7c437086644ca4d4c9af1712269427a89a8971313ec27b8b16935f13ac27784f1135d2d561b984372759297e24e806e94730d7c38148ab85360a5414c8d08846f0814287850d08ca4d8c11b86990ca64eb416791cd115522fe37193248fbb1f7445f4a2f8bbe17942f38a5e91571a6432988ab13eb142c286850f0a12171426e89eb262522ae285850d115526de24e8da091574c4c3dbc47f18b5194e249848f06af1bcc3788660846f14b4102846508da11ac249848f0ca608dc33686a50d3e1edc33582cf09ba0d5a3d9cc6b08fe31721abc2050a1e14349b1843f0f6628bc1ab8509092649a44fa89b711560a3c1458211042e47546118293188922ae51c88ab256e1fbc3f9880721be4aa41848e16915736a44558d6494733dac72388ab91560c224dbcd47198634944db8cd693eb142c286850909fa124c51c8b4523aa085c4fa828a968b2d54184883510661f8c8028b45267e2dfc5db4b45968a4adc5b54b7f826e01525aacc4117662e2c95f8b549473124c147828b0422085c8ea8a3905320a8c5acc29f1a0d28e6614829b16b128be285850d0a1e124c4df91d5042e0a2c8fa89f5a19a0b324dfcbd717562f6c5f8829924d20c245a588ab906a1f8c99f47b3840a143c2869363087e142427e8493067e1b6c4df828b0f66459c2e547b3851e43a40148bdf177202c43d98b6916864ec45ab47b3945e22ac5c48191187d08de10286530f6614b4287850d08ca4d8c22d846b0926123c3e686650de22f1c9d5828b1472440c11b49eb98aa2fac5ce8c9f27662f1211bc2050f661f343788a39051e143c286846526c611b421f850b0a1208dc11990cd0926123c33282cf068243a406e8029137e47342fc8c2d17be27d44f58bbc93eb1a345178b7f178627d45da4a2f816228bc0338309106a20cc3f19005267e01b45a14a39840a119423691f5059927ae7b98c81172a27ac5f149bf937e2fba517cc57275e1a145178a391ffe04cc7b94c57a76a1a346d38f691e8a4ec470a4bc78f661f34378850b0a1213941b680f301da1f1e88591d48f67124c24787b30f8e1982329c20508d614b4287850d08ca4d8c37993ad0ca617b438149bf86762e7c62b8ca1178e26de0c88133137e26d41e889b6a76b3dcc6e28e351f7a4ece05893b182663ffa4fac19113e928e634286871b4528be34286871c1d27d651c8a2d07a228ba4f5c0b102663ffc9d78a0f13d60f444fa53af8d0a1a1c7ac4fffa56e3ffc44853ada266423419f91d48ca7197432987cca757007c00e80f504914ea68f980448aff08149b1857ea74f02948d951cd894e47329d2d39500a94e8e2fe849b0fb54e8634684b8a73f185c3ed51018ec244029cec29b0cea18829cdc1830ac14e6683d810ea72f052c9b99395a072148a9c9c4ff093221229c8c12b053601529bbc7e3200a4ddc028538f81de0394020538d8082010c9c5c24320254e2643d8524a70f12a426153858eaa152a030c175057e0182873d0e700ad4e0e230832ca703) (ReplayFast.packedGroup 6 0x4cc60c094cb02f900d601a9330a9df141409c85249da3118420a4df79bee04dc0a78ea09bef3a0409c8f849be337dc0a7814b1be137de76881491bed3be676b814f1df153b604982e1034601ea8bac10122e953ae160943ca9d3051490d54e78932141c3ed54e589363e6aa71c50509fe3a4a902c4ad005e023c90254e186820cf409154df830653763a8854aa9b7143c9b8543fa87e032aa6cc26b007d06b60ad81aca9af146494d48c98516232414353d18afa4f42a6ac7e329a1534e00f811ca9a321cc9e954cfa6f60142a66c4ad0105532e05a8124a9931d140b78880a403127c90054c781fa45d29f3c0e50211428e24290a2a79b028c9f348d181462342869c08d21a54d9615193cc987f009c61f5275825e49d208bc493022d4b9e09792e6a43f013490f521d809a487285bd09526c942ae24e90b69a2704e485543d39a2606e21e4c3d307914afe28392be822704c408952fd85424d0287ac12f25f9193633a864c870b012487a41bd870a06f29f7c12f27dd50c62cf943096ff0a8c5bf4bb785362eda11bc5a5046d4dae21b936aa9130adca44545f814a517a96ec0a725b929360438a4ca89b1074a2650e3894a438a9dac2af2769531604d93baa45706749155455880251529e3c609278d039e1c980e681d303a485350758dea41d2a61c4910c6153063aa8989930e25a43c88988a97f028c2308330a97b03940df502b894a40aaa5dc4a50b3a40aaa5cc50f02ae14e2a5bc19b221952d60f291eca967029ca3f54b188560bd2837c2d520dd52be0c181248c7f18fc2a550a389fe15bc31c864527a6428c2a554ad816a409c230815126e20ecc154849328ba0a2c2058289032e00741a68248a957029c80b54a985b60cb2a53c0a523594f9e8d6810102a2234423393e686730b6c9e4433786720cdc93f4845908a1982a52c19b08ae081aa51c4a5265952863fe87e721ad527e3fd80caa93b161c25c549b8bf6187aa4cc6af0c61525e3fd8816857b026415e54958132017a89cc15d2271524e293848b0c4552463de90baa91f143498952258d0e187a813c155204d23464688041244a010a468c0330062400c468548b833a522aa46c2a9075a0b5c142548b8a2a055408f54898c120eb414454878596017aa42c4ff272d520e11a92b0a9030a8402b48bf917e074400688150ff2031a806c0a7201951fe35984c4a8fb17cc262547b853651e6a0290bf284d51de2c793fc9fff0b447ff547585721fb2a39c58f097151c6247807ca2570b3c895546f89fe14928e3c4a7238d4c860949320a29304a48a4546da2c642f4291848b0c3d46ee26b852b2375181e28a8606a8d71294819546982724e921e0c609050d046e08d83c0a8cf027c82d54658b2a1302a31c0a50991518626584e2a8bf00bc8b9938703ca0102a2bc5fd0cde187a96ec6a920110b96017808f05c9232e1498056917f063c96e47578be6010a334c4210e1a0ea446587568cc719a42488662837b515c0de88bea8bb02d408e53658ee6211c21784109ca30b6c9b24cdb99b63942373c38b0dcd212e4259076a8b7212c41e54598dca0d222fbc5f72099515e3718346a8ab0e3c1aa47bf8f7e514e1cd8700a8a305bca25544f88721dcaa26c77f0eb31c1c3ac52898342069c94453d9825e01a27fccff9044d42ae28293d921560152a25c7430a7151261c8823506b1510ea21810ea88f00ac016835ca88b0e5438144c78d52131aa21c48300d5510635887410c6150fe9638056a87b1d14318543b8ad612e2a1cc7a90e0150de21b804100864e3c891810504860deaa1ac6f712ed50ce185903f00a950c63b281a70ac950be823904d008d1fd63fa888ea85b100c23a542b8aea12e2a14c06f26760c22a13c14500a946561779194a84b0d2c1358238a8470c1c1c38308a8430a44890541f82ea5002a0ec16100c5506e14b814f00a950662c084b8a58700949615417851e450a9b7c50f26dd504e28484a5282544362878163221950561bd9177075a0a129b8c15b26e1504e2ca8564812b02549c3541182b20172a07c29127851e8e25287a2a81b4cec183540b82ea502615a8062a80f027c82c54058b1212e2a01c2c500bd5006162806286a70e4c1a953ff8c1e19aa9fec0f903a14fee1dc8284a7f300bc02e81db00f544c68988524a7ef00ac0c5806aa7eb16d42e953f3850a007c09153f1868a25529f7c505030a04429f6c125003e0a12869c02f04de098c869807aa7d70b449f4d04100a9443e230910ea7cf066c1004069830a075440a8813100e4014037806909064f96006810ea7c702e40cb811ea7c30e441a9405b856a05ac02d53df828e42ba9eec351047141c61579070a25f056c89753db82ce119420a420f84c2083c11c53d98272043a9ebd03900a922f613488bc8b83170436f53d5a6f64dca9e9c56f27a3126425c53cf88ca118436253cd8e5e17f487353cb893619cc25c53c987660a229e3c2b321b54f164638758a787110c18553c181420af29dfc505025e043a9dec1470ae613fc8f353bb856a017a9dcc9470bbe25129dbd1410c3d4ed610883b305154ec614d8052a75f16dc9d6d32d0dbd4eae24282a10c3d446614d9118a6c7027c8cd532581521322871c59b0d5e1302856d39500ad3d1e30492929e8b021402f4f19a1560142692c1452749344e00f80b91987))) (q (ReplayFast.packedGroup 6 0x592e013813f068a0312b24c7e310e651cab23c58f279558be2c7962eac8b0d141134ff982920d147fc8056ac874504acb48238ffa208ab20c353008d58fe0958ea0996b32cc65a837aa98f11b42d2820aa60b531c982563d827a05140a18e1cac770b04b1d41bb81ca06eab1dc6b12bcd58e607e8040ac6f1d14a825635827a22c2b19c2a10bfa19bc45856318e865412b17d37b21ad58b62fe88b0ac571cf436f562982c6545225bc4b712695896b12813d02563792b13c1451c61589672981311be5588e1548286a1071b2c841562187ba277ab02d37b00a53e0e1cc81089b5f430c1004d87ac0a361c0a18dae9cff39fc09b814f1d3d39fe73f81391f05587e99a8122a7f70b5c9fd53bf830a41ec9df4ed59daa050c0a78ef69dab3b540a28f82ac3b52b4745561b87ea0492b0ccf870cfa3dfab0bc16f08c20b043a28415289252fab0ac37506c60422b09c0bd02455846124824d06f54fce1d993f2ac1f0ecc09250b18a1e05bc1d9857f02461cf400f80bd21620a2ab06c1391a0d47e68fc88c8ac1742ec3df820aac130ab431846ad84e61ab416094beac0f168c9925605828a053c6c05603874a532ab00c16708c2082aaffc7290a8d57f60c48d70a057165481555fb971e2e4c36f55f9863a0c4c14355f7899257a42d090210e02465aafac7290a5157ce05a95f182a20372a5dc0a929754e1616b948894b7128c28381912709293e52b8a5b0f12293a414c0431052011aaf7c3a10211395e72b8f72abdb04f402b55eb806609ccaf482a923d20cc48cb84630e0157a637986ef0bf1579e2318330abcb0cec19f8238abc712b40d7807c88a70b5c2298326a07b183c81e55e18306577e167806eabbb09a4a9755db8b4254129b7c16326dd576615495ceabaf0b3c3335573867655caaeac2db226551962529464aba71d848afc2db22bd574635b95caab9f4dc424993c8ab9b423c02855cb88c60ca20dec77903795726393844707e145ae3a8916b0f0a1e2c4bb55c78a6e1d32049c093005e010aae2c32708da1af2ae1c46d0d6e217aaa4c6cb0de25522ae0c33d067e0a32adfc14f026e3a42942d049250956de33995b6a1ef118487b55bd86b2102aaa6c7252a9956ee16d82a9065156e615491e8aa87550c3f455b78cde19c47e455b5803a010212fc25f05aa0c9a263c0a9098d48660519218ab6717f4338861cab63168c29c55af8bfa19bc30e55ad8de2198a263c4a7098d4f761a893dcab570b5416b95a9a00647aaad3c48b0a41556e3938980a7bb556c9ee55a58ce217f4ad254a985521a8ca5455a58e4e0524873554d8ce25532ad1c14900ad564e2309592ab431bbc37887d4ab3f06740aa83b323395676ace820aab230b6cac8559d81ca081aacdc6bb01524612accc5fd0ce61882acbc5fd0ce6187aacad4d7024949568019254ab270aec1985365829e4d92ac8c2a90659563e14794a8ab1b16848e65165828a1ba639291648c931ba43758648aa0b143c0b18538a2f70d44a825173805e02448bd943722e54476146908d2239562ea309532ab1304ac0e8546f8ae651baa6cc02f011a53648f2558782ae5402ac2c46502aa0812ac1c14b0e4a439a8b6ce351f7a45b474a5581a022227481d93b0aaff19d43438fc69e3304ac78c9576aafb19b4312557b88960762abcc50f024955de09592eca73f4e7c29254178542505a820d0412761192e24d864aa82f505c784557585263c92ab9c38f06f51dae2cc85090ed555c60b280dcaadf4ed41d9815509260482325c5fd0c9555b68768624aad7139c2b455698dea1bc42b1556785321cbc3125565a34e400c02355638e5e04ec29255618f5e1bfaaafc41504f6103aa6cc10729b155762158470aa431cbca90519983124664990555b803e0372a86c0f92a19556640c8836aaaf10bc3b955558312141c2a5541581665052aa9c4af05de21aca6f8082a7871a3414c93c2aa8b0134aa253398a124ce2aa8c3a507dd553e17c81d6aa9b17f4310554b85321cbc918c147246155263a687cea7ff12bc37886f305de4ffaaa3c2cf224148460829210aa8b14149d155438ace1892aa0c3dd037954fe05c8020aa7b02148cd553b800a4efaa9cc02f22dd54de135826106f554d60ad8122a2430a64890552f842254baa99c0fd016603d2a98c07f092212b4010828d00f604660758118aa5f0abc9ee552d855e450aa95c6850ce63dc27f4c6810d263fa2a94c57d1de5549e00f8238aa4b04b485755238ec221aa8c3c299230d49ce0949272aa2f1414a8b552183b221f4294551f8d3e21aaa8ec8830ace49ba42cc859113949ae1d2926aaa0f541c312551b8026032aa8cc16122cd545e0978522aa2b039405c906c85e70bcc0da8feea193084c864551384ce173c2fc550b8422542aa88c04d0a0a50149d18870aa1f02e4092550d827e0762a85c3b3055e0a12402d321025202c44025507aa0e0c2a877d3bd0e5e43baa84c2b502be018aa83d0bd1069541605a815b01b9540e0b095018a1e0482a65c515299553fe1d98410a9fb4c8c24a54fb885a11ba08cc433023206eaa7cc44b06154ede9db93d0a9ef051c2b993bd10fa42baa7ac14303a94bc628792f0a9e7162c22381d49caf050c0a48df49bbf00bc87446f98df2377c09e814b1cad377e37c8ddf1bd122be0a1813d115d53c60a1814f1dcd) (q (ReplayFast.packedGroup 6 0x5a3604f87a2a39b166c8e6568b8d02126c25c5689814a1e8aaa0c15f2801533601794cc8b77092c2dd85d6a45f01543f487e70ace40dc917862293e30e6c3e4870093cf1e44aa0482d868e20b412d49d38be21bf21e4c9d3079227c44f383c713d127c61ec83cd13e11e7eb44879f15fa1e24597479f8f0e1e7c58756898f361e643c08b00ad0f1de44b35685a2d625eab0cc6891efd49f639290f8a1533dfc347961890c7142493e90a910c55a0e03f843700f91c3638683a8ad03155c2a78494acff1cfc614567d82ca49a2b3bc13900a155ee2c5957a9247248c48d82fd12314bc62e392f0ace31edc634566f88fe2e72af8c33b06820404af8518d8a2a0cf41a0918caccf12ac879557186760d04ab85059810e4162931c02924c5598e0ab965cac93180c9ac537da6fa31b2abcc505290b16049d25473a67e01545d7812720594df62e292f188fe31a28c6c19d024932d630495c097cf15bca4240739bbe01ca0e2c33f067a4a8a039ccb5231a0cfc19e81c5059e01cc5a182d122662dda039cb8f038a0b3c039918d067e0cf416890ab0d1a0a6c8998c0f25e2014c9c8800100122f9c5f952f1893a5922855c33f067a44cc65941c580e631b40e28c00839721cc43887e3200a42aa0e2d18d05ee440c147868d25e22e3c24e81cb215601bc3f487e321be21cc18481c50971072e3f787f3200a1f8c86f887100aa0c240e584b8a5e346343468cb5169a2d0c24e92f100de40144389472a5e32d0c0c2966e80e730240394fef80760082628c02f1fdd01ce65a918d067e0cf49e38609051a0b3c0398b57182e2f642e28c5497b31a4c87d4bcf867a051409e812b18a22ed49788bd880e746346008443067e182419e828d05ee0da41af846f196a12cc5e78957015601cc8744bcf8c5e2f3a99dd33b0605302615b8bcf867e0cf49be4bad867a59940a78137175a30249788bcea6ff0ac48814cb5a31a0bdc9bf8cb4a73f04a4a3b537fa1d20ad4017910386d60da419f833d050a0a2c30782f492af0cf419d894f929e255c1e88966996b4dfc8c68c0105ee0da4874802906d60cfc19e91030c1e313401782f5050a0ac465a8c7318321a3436d86d70dba4e7c16895fa996b0dac1b4835f06da308465a8b9f0d020b449cf5103a6fe46346008c4d067e0cf41469103059e3064874802f00524e7c3468c6ca73f1b6c36b86dd2842019c419900500da57ea9bfc33f067a4dfa566c3dd07962b328c6cc2d2cc63004b38918d0db61b7436b95faa31b59e48c6828f2cce31b41508c18a6ef21cc9bb8870a31b59e48c6812b00aa12740c296770fc12f9e24e804b067a0d0499a812700aa1f843f387e3200a40dc439806b25b2060cabc812517ce13f42c4939f28094636b3c918d0fc259f499a812700a20154012828f2cce3062b3ecbef26aa2f44b3382bb051e2f64b3dc14300a955e619e83412af14636802849d067a0d04b3a806b25b2060c5ef918d18c946268c48124ac8b009cb225679a60e2d72b3bd0052ced21268b1849d009616240978505280a212430b8524acef01acb3ac02921d159ce43893caabab0cfc19e95d4ace359b4616566f83060cf41a08b431692063c092851516d14cd61b4836d067a0d0408e933529c12f9e19e834117ce463464753f18e5e4fc2b36c33f067a0ab49be566b854e599ab34c2cf2265599e13495e4accb049c0a58131181259745e75663806a30b2842c3150819113e1bf83c5210a113ab30c1632cb9597e1658062acbb143ca70565b82563a12b2cc2a126aa595e7fe95968017002c00893a2acab204c0e85535816a0edca9a50d3828e434ab26c7d70fa61bec3b2837aac8f0024aa25639a1ae57b63f188732c8d56cead9906ca69716f49a555b382c63dcaac5c2a920c954c69568630a9db0afc02f53438a2a06bc9a154e78b124f52a47c34528ff0ab44e853f38a16523a42cc13f068a0a7c3938858a60b12b497d5303874a049296ac18325a94bd62c9867d09710d4e495835311d949ce0d794caa44302d4a9a46e98a0a04bc37452058e4a56ca8ffc2a927912166ae488590c4945ce0a690d38e5e14a2832c50f02c64fca01ad2f500691106403927285c31104910408f804657b201ac08f006a00bc80b82e10f650b9623f8c6a85c3023c0179017006a1b34254947f0b9500d601790e905c200d4172808f005e405c320c47f1f510b8601a82e51f2206a6a2f9172833f052c9198093a072498201ac02f21d20224049819f006a00bc04781a9202e45cc7cf847f1f1506a6049819f005e023c0d4901722e634bc23f8d288353024c0cf802f011e06a480b864105c23c6623f8ede956f04dc16e42e1811e00bc80b82e1145b11fc74442e18afa0b8401296528c83024c0cf9173011e00bc80b81a9006a0b9476c8e83025606242bc82d92a62419426e85ab1f12190443d94e88c83141c24f886d243a152c3208645156d0b8628381890256012424f8f1900a200543f087e310da539c439854b0c6e4f420cfc035005e023ca76917523fe233c0cf958a806b023c2568035240a0d8498142dd804a2d120d4c093011e00bc05a82dd00f64abc04781a885bb00bc04782dd05c24c14b1c88ce8127593416c90d30125223e1a28a2c901b2034447565388fe3c8ab28c593097123ce27988f2ac9f487443d564d85b200bc047912300f5) (ReplayFast.packedGroup 6 0xdbc13b52218a2a4882673ca610211331e76d965b1a551be637c8cc719ce334c0948cfaac4f1b3c26f5093825e5c0a663ccc721263322663c141025e331a20fc023083d5866216842b00f54abe9578213049a0a1294dd2212a6a4a6a963c50f0a1602fa779d6271be9352e2c1856d1a95337e12582510041107e0a59373258e0332085c41f021501ee017807a96671f1423a4a0b871608ec12d49c99392282a509c01f051925ce2ba8ef292d73d0c0a7813b19bd15064b58541122a14f448545418a7e15044b94a1194261e343bc8a1094c3233c414496b92f625ac2a2890c94bb3decb0c8f72942f1bbc37887cc9427283c5098781142d28be5308a2f0bc217a452e49c98bc217a44e44a61945e2ccc2f18a60ac3f04740db4a0b939a178c505411dac3e047292bc2a30e5e48ba01bc03700f5091624784c2845f08bc1aa4241848a09028efc505112215bc92b4231808e49b48ef8230aeab04a4b2ac1851a0e5952ba9d0ed0c3d5afeb5f88849113166c35f463f831e13fc24e85890fde21cc444806f0c7e50129d6c4a52759185e30b946e9037166c40d57518b061c94a7745478e4a151aba7c4a5275f4ebc24a539b82c24b2a93ac04b200a1f6c03584fd2735414e04f9052909312740c2927500d600543f7900510e22122ba6c18f26515d2e4238662a6030b6c7fa424184820082268d30120ea138c2688124ae931c5c3b65747893619e4a025745868a001aba1c24305e940c625790308c8b595c02a42298c8a19a2111c6090511001e114800704455d0638e88c895b72b6c1e28afeae7f1b64369851aae7b0e6c3815367a6ce0cbab9dc18f030a3a92b9cc417083224f2b9bc1712cbd5cd6ab68524ae6742f4312573182e25022b97c0a523254ba60d081a72a6d4a46252929109b64ba2b96c7e7206e53a2b39d3a32ce55cae2849664ae53060ca3b560f8306583ab21d64327955c9e8db9358ae4b063c9fe5061894a1302567c13d054222c2564c0b10266031a53bc0f922910fae14683e9803e04921f2c4cf099a048a1f1c72f16510f7e534804487b70f6c1ef83eb07ca2b521efc3db15060fa453743db87be0f8c1ed8a7695171e2459843e787ce0f545644a87877e4472513c48f09221c7a510ca21150e288c2a28a9294432a2c510853d144d2a2e29f854115150f661e383e107b22b3a59ed6c920c22cf45855723a5b24d1c9e8572185723d12b8fd32d262538760a2813d1c395b263a896c8ad8f1e14b6353f9810a4fe2229c2a908a5097e153825eaaff1a34abf4fe98d1a3fa2a95c68d2a55432617490c8aa53070ca94464d89461932b32c4a72295417605a905c979f050c5e7470d827a5992210c4210e192eb60a18bacaa67377c0d4476b834e1daa9b5c0312a6545d604691748673183c19c44d381ca4daa076c0ed09a530160398c04990b4df4642532389264c8ab8ec71709295c6e3f787e325855c660a9918eae2f16149d25715a5a23ddab89c4db240551c62c08522a54f136c9535299805e02340cc947125315c46250804b200a1f6c00892d88463011c93692ab04620372325c6730c955c3e2cd8f76ae1b04e42518185243a1f849a78001000a49d2880c4ab22015c2e0d883b929955c26a9b88289cd339a401a8d6cae0f0bbc0d794cca1cb00bc8f2808d21c95c162b39596a37f05048df56a990e65aa44385703830a26eab80c0b7219902062578080adff501c42a87ed0086010411981f12df2132426f85f32dfb1b642e556fb852a0892b7cc62d09915bde330884523155bd604d84c4ade7049c29456f185621fb2b77c44b1efd524e3f487e70ace40dca49539d8bfa4e72b76c67b2dd70b4487d54f98d2253e293ec2a10ce217f493e4081a1c2183c177801d092a020408d9132a653128c994515ba2b61fc2b74c5a109915b9e04d91b0adcb18ac2e5433985520ce2b71c0a50d6a4612b70cfa11c56067c7cc5575853655d286dc2af21b52be6b6496cf161e13bc57c42018202059c10056df829e0b72b6ec02500a55b6e32b84390edd5b6616687c6976f006c0214bb3976e2ecab6bc43703815b5600e8042ada7052cb1956d188620a2ab67cb3d20c22cfe59e8b3ead935b348308b3d2d915b363c087890ef62c32b65c43705e92cfe3ca8b3e967b1e6c3c28b3cad931e043bc8b08967b1e4459e56c78ef21e0c57f55bd86c2115421895bca81b503403653fd8af24ff298bc141262d5b160ac8854ad874dcc0a58092917f063c2bc80f9117d474625491d0ad8353a40a2930f110a0004b5fd03b269d54d628c9534a2b306249cf915926415af607c96bb827a424486b52b38e7e4acab5cc18f0ade13fc291887b110a40dc802881d10ea01bc0ea82fd27a55ade0a99268ad6b052445856b3a382172ab58c4ab0cd619943b086c6a6631a6c260519da6624672b57c4ad1e8d54c626b9530ad5b05d4b2f56ab8b722322b54c807200a4efab53d0052049578e01795e2ad4b172cb51c6d909bd5a86304969f8c22172ab4ec17100b95a6e2fe8675230d5a6696d939ea32712948c956978b1a12e2b4ac1af0ac94a4e30184ab2525574e25595d2ad2741143e852278b3e489a997c5110a26124c25587610d324cbc33051cfa39e4d62aa5c5890d1a50144399163217a552ab48c2cb2d1f1d0461451658536509c3f487e70ace40dc92d848b22c9))))) (q (q (q (ReplayFast.packedGroup 6 0x3a44a0447185a20cf41a0809b014a11c49948183180204940c28bde88e31fbc3f987e321be0c24238844b184e5b745be447197f25b745a6438b86d60da40e282f5196a2eba1c0c1530a3e0dac1b481c505ea0d7c63486b508ee029402381fd1fe657020dec1530a3e0dac1b481c505ea0d7c36e95e50c5a1c2c0de8caf173a1afc62a82d1070207743e187cb08de029402384c3020207bc247853909bd0e0619e833b0886302c052893b078a24f20eec6d7067a0cec5528aab07a20f3c55995c713c106f610c836b06d20bd436b835f067a0cec35a85f108e21d240de81dd147e2a945558ab115660e0437288b483bb0cf419d81dd070e0e2c5548aaf158e2b0c1e286e30c8d0e2e1c3833d06760e2c5608aad154e08f41e586e510590e2e19e833b0f22279c7bf83cb1545077651e8a4113ce290a0dec1bd05f2077462c82d1171906f61b486d70ede0cf419d81bd161e2b5c5888ae9160a29541c586e1116b0f44323c23d105906f60de88b512ce2c0c58684bf0c8e5b1c65c48b584760cf419d882f15a62b941c086e507a220b2417c6e114161de441788b50dcd06f619e833b148e292c5288a5307a206f2385c51f055e579228fc5f306be0dac13b8233220505a616884a3281905963bc877d1575054e0e2866d02d2054c62d81651bbe4df4060836b06d20cfc19e82f50a3e2ddc01180530fd2159ca4d828c8a3f2f3c03941659bbe01cc0b28893113a401481d851e8e0f126c2fe889310de192444e883b200a0b44326902500de0c24a11841d0016150ca23870b2789147e0608bcf267e2d0cb3a9024892f126c2fe8649200a0b44326902500de0c24a118707083a002c2a1944727890596acb937c82a7316c03981c526fa1854361866d02d21b040a989eb09ba4df45e48bb50bfa187c039966317524df444e903b16fe47d45a34153a6fa01cc0b28bc9178217f40a98497168e01241c28bb5124e1c84acc90f9112622742b38009207621dc9d180550a3e4f2a24bc073067a0cec24b8bb508ca0ad42054497a6fa17f45e0861500e61b5c1e1872f230e1d34449856710ee125c09d8ba9231a4f4c5e14497a6fa236c46e954527462ea427e94e082a74df42fe8bc100e6049c4708b4702a605ac5d48bb50a0a125a470c12726fa01543f1887311c50596039836b06d20d7c1b6816511c227d4093816718b2314c5ab858100aa42fcb4549f580e627be19d83412059249e19e833b08ca103a471c581279523864f7807282cb01cc0b289ef26fa325c3978b77029e550c02a4165a6fa1854039816513de2d9c47081270c89238636b83c30e9a29120b2d37d0bfa1b5c30a83c30e9a01cc397918711260e144fa937d0c2a01cc0b281511692551492588e082d307143368c47186a01cc9be86150bfa1b0c360892711c62ec430f8893143e05a40b2815118762d4c5ea964726c9287e61a84dd07864df430a80730dae1d344fac9f50b8e0b344f7c1012ae1238e33681c5186a4df430a86c30d82249c1e18c470dae0cec06088e3149230ec3a6872f029a27bc2e38a1e94934df42fe807323ea59745ea813307864df430a8b530046439c3908a45a49627d2471c66d038a30d49be86150d86249c62385fd00e6049c4718c3b02da22c45a948e381820f0c9be861500e61b5c19d851d0e5e1d34acc8893113a40ec9198b5302a62f54aa288e311c20ac450f4927986a01cc7a189eb08ca30ec522812702d605540b38b5317aa2ec42828927246529166238c3526fa0cf419d840f08161c84acc8893113a159c81d8877056a2d4c024805300aa4f2c004851f2745249e3f3903728e11a5e2c093d483bb0cf419d8a49067a0cec1e583dd1489071649381dd0d2e07145d68bfd0c2a31de9be8c5a989b59d4a064bfd80ca0bdc9bf8bae979f1b748fa84de975b1a5c0ee84a70d36273604d87ed0db61b745d641c583ba1a5c36d86dd038a2734253869b0fda026c5d6c95d0b9608cc023905709bd27366ef8b94838b0714b3741dd8d2e31a40ee87b69087159c4214927abaa30b20eec6a9185a1a9434d86a90d2e19b449381dd16ba0d7c1b5827704aa0cfc19e9133139a0abc16793e9175a2f3c5fe41dd8cda1a6c3528c6d067e0cec64d8239067e0cf489982af059e31dc0ee8c4c99371a5c34d8baf8db6172a493c4a7124e0954b4b4927814a129c636833f067a5d644939191175e326cbad8bcc975f1b5c25391910e8e0294b3487e9267e5b745d78bc12d2e1c941198938acd30cfc19e90df2cd20c1abadc14b2eb5249e05291a116fa0d7c36b836b0e8e2d9c3928927127208cc13b57598dae0da41af833b0682040406e812702d2059c3a384712eba2df4bac8b56aebb0cfc19e975bacd24fa2b4bc0a50dba4684023810109bd27360e2910292bb215429991c492af072cb4b46978b8e1a5a0eec727088a077431246978d3e1a8434b86a3139a377c6168c850dae0d7c19f833d2266440c15a955d0e92316c19e833b00e647d404b975b1efe326c4ab872f12ab25541e2895caeb73134bacc44512ad51ce8a093a0939b1a5c3508c85067e0cf489981c5059e316c5ae87df0fc2401419f8341171e3c1c01480208fbf01cc19d834126aa51ca211c42301be1f7a2f3c033008517962f289cd0bce28322f2c5e90bca272ababc5f32da95c0eb50828884c70dbc1318476acb7) (q (ReplayFast.packedGroup 6 0x16f44a58f4317ae58aa551cd6d17021cf49a544c78262131c5f08d6f17be06a2263c127026204f47298aa5098e18cc05285a3029213248d0894b091e56c45518a531e852a8e0938131027a394cb9784c7014a168c8d0848f2b6218ccacd942f212a3a1c5518e8e898f04f40988e53014a05240938aa7098e3a32553c5a30992468424784a72b62294c7404aa5827a04c47298149024e3a2c55287451cf12a962d180a5048a56c2551c5770eaa2cbc550c6f71d112a16341862495070abc89d4a818c120adca1e4a6389ae29568ea94fc94a71d143a186be94a34ec4525d00720492926285850d2405291e5978b310f222c02522c69d26b9290e8ea91ca94830d941b081be947f28fc5418779150128fe3c2877f153928f65508a850f222a7a50fc741056e30a2508c1712801218e2cb88629417122c30e4a0989fe1c9496642e784260b9c1e049f5885a06fa4f3c50928a127363518273014647dc191496d894a432a272c5fd09c9252e14d901111262274802903b204a00049d8494982ba143c89c905d037d25162a582cf0ea2199a4a0c2951e8524f62b596428c6347e4318493b82b24b2a493c3b905ae462248cd1ed099e480a48ac4a5092924168a893a090eb236c680828f10ea3dec1488ebd0fda3bb42e3847f1e0121d646d8d01051e3d146c695091ca6018cb98812702ea37ec77b80b10a0a1fb477691df1dfa3bdc26f858128e2133481b88752d164d5c78148f381e64daa46dc29b11b63b82470d52f016654da46ec613076a436a46dc2930b923ae2469c4a50a22125245ac3b30516085c94d484f909e28543c58a04909f1e143ce8a08905b133424a482ba81a0c1c007927110691f7e1068ffa8f8712bc28f47b7899a137a3d4c4ff24de1c942b8870da0be2262385d5970c8f0b443468893113a159c383886f107621dc32683090f164f2a2f5c09b204114d607181088a3f14bc8e544e58cde4bf223bd43700f911ce255869921e50cd619a841b201e0e2a238c7a926b5078e0f193e6884310bc8c54395886e49e21c5c6e507ba0d1a1c0c24100890da61ca835881e703cc5e3435dae924254318433f8e5e566219dc49b0cfa5272199c5dd0c661ddc33b8755212a2cd42f085e3167641345314323864600cc018956486470104021826720050c6624e849b19890c5e05892e6850b30b400c9679006a077411e80a7098a1374252828518c22e3c63296c118010a1605386db0202491c18c423d83ba316c03992472ce107761428c5b050a00641af833f00e6028c3db8c69247e57acb3c937d25e2013c19995d518e608f40ee4285acf2006436e836d014e4b74262849109ca12948748029062e0a1218cc04704d259b42e542d98a0a4e5a142c6d706d21dd400c80a7099200d436d835f0dba0db438184df0b46168429985310212011c13485cb29d611cc14282d915f22e9a142c01905090b663868019120a284460882d919510c5e00c80a706d60d7c36e82732bee137a16cc0f925bd0a1657c8bcc84b70a849d241c58ec245120dec1f31611054e4be88f312d90276b6496cf162101863928f548033018400c828f1bbe440a030c0610d721acc04e86db0432172a04ec1bd00c21acc00c828f067e0cf404e825b1841027603086bb0d661b5c04e81530e8d06f603086b90d66006414786db064657942e5415380320a3c03086b30d7602740de81530d720d7c84d83690dae1aa43b7833f06da0cf419d9661050a0c4c18b82d92bca102c5c381b7184e2fe45e88535030a45ac48a409d80320a3c19f833d04b6027400c828f067e0cf419d8333081a0c5c142409d80c2006414787ec80c359b40e286db0b9632140e28019051e1adc030833302a601cc60e82a116c5018635b8019051e018404e807280c332140e28019051e1b5c19f833d0676307414f8f73050a0c5c18c840d00c21d1a199c33305420a8c60b409d813a017a199cb51053e2d5a0a9c46102a5071600c828f067e0cf412d41bd8dae1acc35d874882a71b5c19e833b081a102c0b787468033006436d81bd0d721acc0a941bd837a00640e28b63055600640de81c5292a2d8a0e2c1bd00320714b358c1c838b0064b368c85038a17f433692fc84b757941898284837b071400c81bd03ba2d7411ec02526fa595c02941dda6fa077497896570fbd0776b358b50838b071463941bd80e659f45e74153867e0cec0a992070b95054e00c833f067a0c4c18e82848033377c6168019038a0dac1b482f5196a31b200cc66d038a054c28f81bd00322e3c12d836b06d20bd40ee84a3047a0ccc2f18c4c8667026c4a2423d8cda4414449889d2d4e40ec000805316b9077630a836b06d20bd419f833d06660774af2828d0bf608f20eec36906be21543f6809b058a316402380d7179e11bc607844303b90cce30a85dd175d096e2ee836b06d20bd419f833d05a2440c65a828d215612442fd89cd047b2ddc97e8c25055e316430f8385113a325c81d84dd267e2f2210fc94312921e0c4a541bd838a17ac88840198a3e0dac1b481c505ea054c336833f067a06f41c0838b0d6a0a3400c8b8e84375b74070c7e90ace404200cc49306d21b5c3b7836b05ea31cc168804b06660cf419d8471127e011c49d8945127a252c48c88d3070e5ce41e286eb047a1084427882b288e0d7412d9025043e086c3f7801901c2) (ReplayFast.packedGroup 6 0x2eb6009800f200240145d64821895a2082273c03109cd2db61b290b4902312ac40849d18a22137a48ccce519a204d469b41dd83ba233a3d5cf2305420a7c691434197fa0d0238dc9d12c4227521a0c341020203fc08381a5180212ac89380ed099e47d405f8157033a561c44095690ac61c6c83c8721287210d448c876f219a4c4c2da88d10f5655843bb89e7040e00f45178f23181e3d3c8fa81a52d120a446088b6d1a7633046a78bb11a993046b448fa72dba55fcaa14c0f9ef63d0c6918db112963e1a600c341020203fc89384cf0a12125405f91150b6e055c52a4bfd820216648934bf9aa6e4e025fbc14905b92fb62848be989ae4eba5efc505026a51c21f4c60907660adc1f4828a97b70ecc15b937497ab161cafa4bd3a5b642ba5d6c18528852e9e3478f54953f2a4c2e94a9b975a2e9c0a18147027e334a549c4a70c7f18fc843866095232a6c54f8a930f022a425e1cf7f052e3d5254fc7870f322a7a54dca9715361e0c54746298c525a7a204c4091785094612885d69427284c0914bd1aada149a5e7c675053605a4168800120812f36176860f051a0a1c1d682cc978f569c92d4bc38a6e1d2a138c0d704e12f06215831503f223325dac43f0cda0c044914bb18cea1c1cacc4baf84220abca124bad9be22e9c664814d19f52ea638a874c8f571eac37f439384d6011cb6a839304712e9e5d38e1d0c7234825d3cdf119e92e76018953e971b145425696948c5f18bc3a64b8783de23325bec397063611ba5b3c38f07fe11ba5abc5090a7120f624c942a8dd720f43754b53a5d6020a425c53908f11bae1c1945888470e5c022423f8dd608fc211483d909620f25a8d0b929f518fe330824f0ccd18e60a08147199918de012829d00a510662dd8020870f13fc24e804b0b1218fc9c986390c6e01bc3fa854a84bb1274b5484b88477106411d838704b92a8634687250b0e2a825a3c58b2be92d0e042969c966b110c0a19432947f063c99e4a3d947e28f2588c58728e649ba581c50502760a7cb9a4ae98e820d4416393da95cb146cb324aafadae081a556c6b326492a9624e9604954344645614a2d86a20abc9ed485f8e425cca3b5cb2716521e4457d465d8b4a512a098c2050e0602348614095812a19740988e8287630ec4207465d827a04c47298a2d01461dac0a48aa50cba39e4298910e8ed7049c0a48131004604f47298aa5145a0bdc14280c115ca197442f80a3012a42ec3b58bdb1efe2a84233858d03fa48fc4bb86f71cf91dae32e8149026204f47298aa5145a049c17b828510be42ec05184610ed61bc45fb858d0a625a123b5ca2d027a04c472982f7050a234409381490262008c09e8e53154a28b417b828501822b9432e885f006a02541b9845715422abc556849d09322c0c3b58d72955b04f40988e53012a28b409380c102922a9417b828515ca008c32e885f020e2ab2557c53115612ab60518aad00a61f8c4398aaf06b20aa422b95bd08160cb4219866d2876081a557c457014609a415d8aae955b115c051828f155a09a4557d593064e0b8c35e4aad86b20eb42054aa185ee3dec7348f7f0d1212742c684b910e61f8c0299355051e396c45e8e510b8e1af242fc0a30b4a1d0c2368207154210dcae18aae8cbb049c0a48131027a394c5528a2d05ee0a14556865d0146169410394c7006a2204b6b81c12b8610ecb49465d82623a3c0938149026204f47298aa5145a0bdc14280c115ca2ab404a802310be1972556c46108ae2a865ed88d090bf04c409e8e53145a028ca1790bb23d51976556865d006a2c0c051858d12c21664a27885f0d7a2c44550897e90bf028c139885f064e19b414796048cbb028c2c689610b322ba413986a3065e19742fc496192f225dc3c8896095d3163401a884716222ba443987e300a60a3c9804b118d1e3a22574c4b9093a11fc6ba4aad81462624b648ae90d462ab47444ae9814626248b5859915d23ddca608e8095d3028c4c4916b0b3215acb6496cd006a1af41398ae9160612e443987e300a60a3c2bf8431064d2c0e24e849b1af12ba60518ae929822fa44684ae997ea2342572c0a31cf21d14a64961708c21ab41608a45082a15fc3589283288a2b947528ead29823aba572c0a31d1e2ab637b8989130a1dfc4b24a2d95762ab4552813d0262394c0118149024e28b45748ae50ad616642e38b031d663a9c732869509322c169bd92c296071a3414d93b110862b0a57cd1f321912ba62d28ae59cf22f7c5f08ab0945b04c45164ad78aea2b0a563c4990af62b0a421c8430fd12b0e9d88ac1a17e4e8255dc1311cd52ace2329226956316f426b91d52c5614e2556c13102922ab42e28aaf88fe39f2556c127026204f47298095154a008c55682b70b8a18549be8aaf00a61f8c4398ab108fe2fb2558c5c529921d1430a937d27e614e4959856b0c0a50f433686c50972439424e84991ae52abe2e4874505262f4c9f9860920664acca1e84d70d8a4c4c555c64f15552ab609885c508fe39ca555c3b5144d2a9e051827308a62342552c14b154902560a58095154b04c47424aa38be61afa263d0050bfa1f6c0089024812b2a9409e81311ca6168c0a48127014a131cb719021012a1e8c26491a10d72123cad8960b212a2a8c75a8e811d5239dc2bb829b12621014b424aa389921ae400c8aa309ae))) (q (ReplayFast.packedGroup 6 0x4c960a09470a27b1cbc89e50f3827e43ca93cc4ab0e260fc2880c60913cd40a60c195389bdb0ecc94d4ad7868a2b5a5a3c34501912b5e07c80c8914b051c5a347c3804e29da2f6c4432ddd0fc62558357205212521dec291068a1ca41f8421b8e4251ba044c47f011233dc10d80351b06300c0398edf04e62b5c88086a326a63b843e185c709ba37cc6f685bd09ae1b7c16d91111dca218c39b88a50eb63b745138663257e173c2f68e530f9a1f3c1de853308d24154a8a93a8a2231a242c68aa4a2033b7c0448cf71dc617142e38ee12cb23ae256bcedf22224d4c7708edf1db6160410d808919ee4c943448ee515ae3b8c13993550fce40dc16d860f22023b7427f916b24f23b3a992c08919ee086c56b8ee30f8600d46c1932515492b5e0448cf7279621cc2e387e326aa3ae23e1c2a11ca23ae210dc47f0f86086c6c1849d011233dc7618edf26963b8c9a98ee10c1e171c26e93591bda2b5c76e53538b8a3b7a9a5cedf0436360c0448cf7268f3b0c2e2934592963b823e1c47f0f854cc6255932c8f873b6c10d8d83093a022467b8ec31dbe171477085c71d7200942c08ac2843711fc60180731dbe086c25793311db616f43e153319dbe17147618ee10d1a022467b88db0b024cc4241849900ce4e5c76e8df3225e51a47295331811233dc5619325804a444210dcedf0b8a3b840448cf71d86236c77185c704363ae297ac3b7144d4bc615d95e6a5c74b8c2b452eb8eb61f4a973c3b505154b361d78124a4f30aa4ae85277876a0a226f6c025004637b2938c1391ca545060c08902a06355348a0833a8abb0adc50f8603095e40c417794891fea0f041da82170b761b7c33585112081046e301802f095e40c4177916f023644cc2dd86650cd61a6421d855d2081497e28a961b225906b628a81aca3c74f84b2051ab99b646aa78cc6850c3d21d682b8046811321d480d808897ff1a9cae948758132022676191e32816478c0448ecf1b063c6477088750d1a2ffc771860f26b23b7441e887310ee21c485e881f21be401492f8edf22323ae442982b1059e507495b8e52a4bf1a340448d8317fe3b8c30793591dba20f4438900510e6207c85e849d180601cc26e85c7228a37cc75c848f09ae591431291e72406003c3908ee50eb61c7c94b83bf1ca52ffe3468bff0c8d479e34687270af651cc31251e39d86479c78c91e31db63b8415a950900c6394c0938505093a1604482525b91ba43328fcd16317bd479e7618f1923ce1a3477051e79db6478c24e8ee11d9e21d439786250ace21dca0c51e38112360a8ccc801019523ce1ca88f29e33171478c50a5886e429417a5123ae820a2a044c0892245446612b9118a24702148f1805f056a3b0c76791231db6413c13c51238d1a0174093805f051e46643978bd084f300bc02090d52246038c13c807aa3073d142569182a3c7021480e8ee0a3af207c92f51998a0a13fc72995e31db9298e25785c30f871f0c8dd8a628c63182431851978de656b215fc2bf14d546363b0863e96a74bdc5a9518b8a124d4a8c4c445061545ae0a791e6a28b16f452151198c4a001c1ee830aa223171c75c4a2b816a0082443c15128b920de44388369453023403d45ef87220d62123c2470bde421a50ec7fb2a35286e0c884a102724b5a50cca19143628a417d8a32943328ac50c82fd143928ae17c8301145522de28288b6a20b021c02d4b038e5e2c0a879c3452a365912865d3d509064e5a862c0b5023e41740df921524ed2bd67c4856d1f152bce5798afd09d62bd2579c4f509de2bca861c77f0f0a2612066c5330a621052064c0cd000a032285cd3472e9942d62c794ce98a74d1462950b1a63e4b4442350ab8cb21252828d55d21fd10e621c9610a083462cb8e8770a05b12b45f6500fa10e28ba803c023012a015a4e8c50913a13fe627e96649fd7129428a93ae9fd312942ca8495238244549914f87976e4dba1d5cf8702560eaa7c3d0c51ca53dbe01982529e070ecc0aa94d305193ab62528bec87f30a341fc828687170f741c54e7d88ca1f5a4a0c29f128139a60a182a300a9191e2fe86470c3d396e0a28c109b63110c8eb4387831e0e1a3eec7330fba51625d5cdb102e2358a1a4c36523c5042e1a4945b02151cc62028baa864b0c94859438b8dca0e2c3ee87309cab39547b94e1d82be597a6fdc39716fa08ccb2d4d6da1724f9a6a6c15b037121d614c887496ab17cc31586be909b21347ad957f1f8921367f4952b1edd0ea620b884d07511b467bd8bb316aa1b4267dc6ef0de21f3a23bc47700fd334e21893c68487090ca5847098dbe23747a143a98e12105c1e583a89993090cb654ca9804e32a232ac4930ca92eb60958bac97b718245ed465d82de197231cc1450c71279e16094408b2f165c4f3426386c6098a1f3c3e107cd2cfe3c48b3e989b008c626481b894a206a0f1c39903c533062539330885f10bcab04cb9ab42593265ac6732a2132be04f96fe99530a747fc4c9bacc642c2639c0232b053166af49196967f19b459f4c55adf2017a629c49b25e9313615195a4988f1bbcaa44c3f8252466261dc14729e530d6af893cc98530a4461f4c278322394a612c2b51fe1156e2ad88468dff10ec37f4c1786c641421c5c37f071530460c792d684bb162412e4c0fad525012600c6930d023faa5fec16b231d) (q (ReplayFast.packedGroup 6 0x15d4552446b8d32169439f846aa2a3291411e9760956715bc27f915127a5291652297671e923c746948f89004a0a4c02987e921be17147c682572ee63e2c9698e8302722acc711918d1f261bf48c486f71ee6059c15b89dca31b12ac301869923192ace9698e830a0a009414980530fd220949cb94fd0b063dcc5598f92aee7009402987e7206e1fa44128c5d18b65b0c711810124c2053c09c8f731d0657cc05a8343069a409c110820d2d955d9e2e297672ee311fc7cb5767aece1714172861526fa4a4abb3c5c5148a5dccbb3976a97cf3d345f38e0caecf1714bb896530c2a4df42e280252eee059cbb380530fc216fc26d86df2a6a11fc7cf8e892c1a36e2bb3c603051e0a4cb478f4f116a4374bb381391cd55dde66b92c30fce1f8c81b88732ede15bc27f93d30a461a4c0a78f78aeeb0a4c7a1577396c2306c6188b9318ce31ac01282930ade1a4c5525771a4f22f9cbb7c47f1f3d5db62d486fd28695dae2e29768948b08f405185c514895da623f8d2ea4f311fc71448c5893212746db4895912a23149b44a458d3a180c16d82ad23d2291419685bb042e49e43d78662a6cf0b8c3b1845926cd4cbe30184ab265e1252049c14f01260b7293dc19124f530a63038d7094031bdc5004a1d868a2fdc6548a1d0fc9208e01383451852208c0654ab38d321d0455957679eaa1bf42d486f714094b9e15b92e6aecb14146b85763848209da8cfc13b112142b6282813921593fc6177886b21c23fc48cf57618b8a59a2bafc0250046380abaec47512115d6e09d8ce4aeb315b46138a22ae97197c2fc4c27831e309aba2c095026e379aad1c0232b455d0624784210ccd5ce607984e8977b2efc5de86deae6b02d40a892aa8b17112c2c581d4ae6759dc9a78e52ae5f1cd491b571d8b0653ba3efc7df050d46be0a294270fd21f9c86f8819089646bab8bc1452e2d5c5613b900eae031d9c3ad85acadff129c301882d905a137a9adc7ad26b520de34884450e52160c37b9189106e1e9ab7cd315092946263489188addf0dbc8438844adbb0bdc14296d78b8637b2b67c2a305363d0a70fc13d0286387a87bc26921ed5b3617b828527f65b2e8f98a2aad2f39a43f390372d2d5a9e15390f125f2011ab4bc58921a55a561a8816701b944eea97917b11ba0abc12a85c3281a48dc167913b17e92e064f7810122f623742e19237247a2e02884c72722115a4e0a78f42a1ef028c87b5671828659c2b42d045201d59d68868f7aace304f4710566f828a050c7c243e18c3a0f84a8651cb8eee16c28c5c4ab0a12462c37a91ca91c30d44108860f055e436c5d79071041e0eb470a839523e6238407180f301e959b610888dd2e02008245cc76711715716a968f7a88931cac30e425984b2112418548a7806a00bc10895392a5a450c0108119114d558e3948f7a8abb1414ab1432bab8a0caa08dd3ff0aba046a9e4c609056e4f22a1ac58d2869331601a8cc4acd70a3c02a56698c061a7416d82ad07822914b3f85bb042e49e2b31c0351b3954c6939828329991f3639f85a5142e54c2235c4d726261d6c3e687d308d61c0a93cc2db260249e4ba5565b8ed2198ab2bc0b10266032ab28c53909ae1cdc901564d8b5225d283ed00320f9591e46896d50b7a135c36f83bb0c260b5c1465641a6f247ca704c5c51c1158862e28f3aa7070b049c153a983b203dc9d4561b8b0e1a2455256178c1212c49f98494ac17143c32e5605868a052406449cd8d460bdc14282732bd22732affc3bb223953469c994d0abeb13f49b84abb95760524acf8f42abe343cc7bb55eb8e6a1f3a1d4c3cb0751579ea238094abcb16240a294cea2ef45dc51455e3811a0c8c175c2eb034628a2aead0bd22c61cbc8c3814d2459574e9ff9145895e4512ae0c6892ca1527634a949cab7b1a542c98aa4ab5b053caff44738c0611caad3c293004a1a542c38aa4ab4b183cb335599829e148aac1c3bf246d55fe1668934822b084483993c7022a0ee4ab8c02100660bd2898c4ff0ade44c49e955698a0a2f428ebd1d7106955960009561801a46faaaed5092e29552637b8952aa8708dc32e553f82ea44920e2d331038954de255914b0c1e448aa95c3a50445546e5d788dd0422214c70a82e9072a00c407180f301ea02ec86655118b120222a7ec2912e894fe60b59408a37b00bc6ef8097237a010426f827501fe4fe43679176a20b025c8cd4081810e441404053498d6e4d22a07c257281d454e282872f22a553ee85e926ea9e712ac996914b29c3144490154d38c1e4ed2a60c58f286552561088baf2913542c5ce9176a8e7140c1c5545b89fa40ca505c72f141644f20dbc37906e606dc88b5459895e452aa28c4af2235512e1df95052d02289aa23c50f02c62f6aa21c3bf2a055106558962b287b0edc2d8875b144d50ee1478a6b128150e604282791e8930fe2218c3ea86f502c7bd543388865432a15c5ed1eaa111c7a153ed8b8a375a9f4c3632c214f863bf898296fb58645be53cd85520ecc9f653c5815a46fa9c0c6fb0a6948c63978589280a21cc8b190bd24614dfe0a0921aa6f721cc43c91630ff2207429480c907ba07629bac4db2a6a480a23bc02f08ed4d5e30783f189564cb41f850358956452c9969034a1e7009c14890f2a6a7163cb21534b802659128e1c72f2386434a19fc29f067d) (ReplayFast.packedGroup 6 0x218441882a48d23291434893e11eb51e765958a350a8a2c521e7ca0315da0f3c56c47838f3e0f643c1879d0f162cea3c1c3d90f3e2c2c3c18b06a7c319fc7e353dd812a38d25dac1552c25248e0aa812087af390409c8dea85f7248c1eb8bb505f50f5e4b182f9128d0f161e283d687a3256c4c083d112a11a4633b86911ebd291634a8a450cfa3dc2973ccd32e8544de3b98361213525ee0b3810127b91e663cc8ae1012a38923c3c97b0f0e25fc3c1898292f725ec4bb878112e9448e24796f6a2130a64884508189265d0245cc4ab1171418e28994e0a01f4b44a9b4fe98bba403a77cc5091fd10eae02783aa9bf704acb2a4a87863637ea36ac6d5150d2af6b378ef889ab0cf426a47958f2a2af276cc6f1210127fe37a89fe9be3124c8914cb59bbe5362657d63d1be12f9e30992e684870c4412144978cea125a263c04b098d0cce29d8332953f16d454f423b85f208ea59ac29716690cd61bf8334950f1b2c5434b3f82365ac259ec49b19691bae1e886ea870300cc1c04b0fa26e5c0a580d1f5195d2bf60cf8e2295e3066caca4aef83ea07c40234ae39f2a3a146838db485f70bec49f4ae18f3204e404a8de48277272c0a7813b19c52b7e176866295b71b4c3a54ad19eee3dcc5598f748237172408d4abf908e10c433149e58b0e15ec7ca49cb9a3e39e409c8f74938b022476c49879a0e3a0a4c2c137029237924b3cf491b42303c761479b9a2a5a4c7a543d7961227ec1eb8ae28f3334ac667813519c51c767a48d1517ce3d2a26ac71d09aa1b7a1a5cc272bfa3612135c26b0696117c08383a28f132c9c3c48b288f231e443cc87950f3626123ccc9650f1a259a3bcc97f13061de44c0477f96562ca43bf8afa8f0f1e643c3898681a30344a9343cb92c6256c1e58980929f258c9f089808f131de45954785929e1e143cd8789130d270e4f98f728f0b25fc3c289828f2326044bf879112c50d261a48f828f2715ac10242fd85fa27ec4e582f913c90bf63c982fd05f627123c9c9c3060227823b5c76b0f262cb43cd8afe8f271e543c9878d15f92af63bd8793160126264c490c32d0e25920b2cabd02ca2afa523ca472d8e2cb43bf8afc824702d4a6b812289e7268c54b84f315112b36af586de9597111457d495592aa2b6c577495592aa0f741e88ae092ab2b2c1e58ad0929f258c4b2878112d10f165668adf078a2bc24a6c94f12aa0f2c1ee894c8a5b14b47b94ae7887610dc33349f393e634dc0a68cd093e7053c0a48e308a5b56fcbad8d3687cf535c08f43d98f3e418c593878515f50f1e4f989d9078e27e21e6c3d90a5a0f9c56a83cd15cd0276b64809d167a2cfc3c68b0e87b310fc1ec852c871f104c208838f06b153d62c68f54a9bf056403154d589f624da9ccc7770b514d7626e8cd0a6071ca4b8e4c3b856e3dca223c7291876111c0c1930307dd251624e900510da251452f529d895e199ca6f8c5084370a4c0cf411ba53a086c62d811aa6b7008c700532f8b8a3d3a8d7c5890d2a46ba94ec21b0c2a4df408dc5c50235477634994d52585424e69d86f71a81288e0c2909300b2288a8e4c5052e2d29f61a280f9083d287e0128a1c93db20544098807200a4e622a4c49d031e15f42a44837801a4b5a239c293154911aeb1d92170f9d086e2e2821a864b063c857421b88d60c9478e8ed91f1a36cc10d931b057211cca0597371c3a3e247118e830d3b161407c831688e73d2412b8ed91ee60a4422184732c9259fc7c585b108ea4772239ced91e923dcc2218c5d18b636cc7c48585106e3e4c9978f8b0b56287a10dced91f1a36cc694802504363d240558257052611cc7b982b71f1a5a3c7c986fd0dee24da239c4430286015c3f487e721be20648c483031f260b3c2398f8b031e472210dcc5b0d3a59a416d82ad1f124a740a2934f0b761f9c81e90370956530c10d8f8a864b594c192847188fe36e2192c47108d6022424e847f1e9e27b469782b900be4b2c192940b2d2238747cb8fab1d125aa4a4e43258112163c7a78c6b0c2a4df47bc829108860c94336869526ba3eac39f932f0b563e7c50fca7d031e457451149ed8b1e31ac30a937d004a0a4c96195bd0fce3eac40c9293143e3e7c7bc818f0f5f110ca7a432581120c94b24967f08ea163ca1585b114f90c96044861526fa0c949698699265e11d42c7942b0b6629f234ccc6304ba2f82192c5ab2a522a3c34c8325285629f2238c69d05b60ab4980929d0b7640f433184ab298610d4423935b0f5e11c44f68329007a579ea3089a8981f12747a58c0f1cd5552612e8e78947f095c51f552ba71e4daaa7ecd2d22db063ca3b446ba52a11aa8a8cd071f292f0e1a29548974f37147de8e95032245b21a6c34d04ed2b4e167952a948b1a4c5d349ed8d3a0b6c156832c92a7463478482971e2911ae52285c522a22f0c7a48f1d1a523e3462d8c5d052613742358e231f261bf434886f712a605bca2382b7012a27724a9c35b1ee60d140a4844512a62b744f6832515a52f0e2e282e52ed618549be85c509ba11ac5e194c9118a53f47918e011e521a3c2c680232bce533aa7ec02529fa11fc7cf8db91e9e15d41498695154953f623f8faa9787171430a937d08d65dacb299649004a463402987e310e62f0c23f8f9f1e9e1a5441e518d853a5dd25e1cf551f4a36fc7d58bc30d26)))) (q (q (ReplayFast.packedGroup 6 0x227c413975f27621fa42b3861f0c4a1804370873307862cd416686e7152d1b8637286e115b917be07385ef0089200e7c4880302d9209e14a829b1a19200e27f8d29138a1e36aba97168eff34a4aba8afc87f712743468b0b21f64b0c1ec856b059e1f84007820d050e0a34802806b059a0fec0c183f304091b8e0c2952482db3e2c0b6976e87b30a6c12b8ffa82db3d3437183d90efe3f946428ca30b4a1e3452485c709ba200c0b6965090073cec72380271eee351c3cec14914391dfe37183d923ea3e2c371877f07b11e364f5865d08ca5684524477f8b8e13742de877f0f191e562d2865d059a22ac54784f709d6268c8358a888f1b1a346968c651f4a319c6db8f211c4e47549618b0b0cba1f9427b8f770ff658123bfcddf18ce578a371cfa10dc60f643bf8f8a8f03559c41380068eff1a3493480972cfa171c0b591e31eee254479083451c4d1dee82c91bc8dc71b8c7d0440190ee100443847538b022c2a398c58116091b8e7c583d90d1a31946968f9518ce578c6db85811616171c79043d987b23d322ead4212ab250ca203d34b2c950f662ea840707b23e2c0448fa1118a171c26e8f211c4e163c9d0887328161fe440f95f08c970b4432545d59f160f6420385d48d1f16ac4b989748bab02244628f951f4236dcaa5868d1eee0974a848e86880f0f6420385af89ba50e2203cf8b080e0f622bdc2952c85101e04280890b563e847ca868d0b1225d21eccf4d07b23e82200cbb121be228c24b43d99f160f64200868d0b8e3c840448db71a5a00942c7847288031a3420085c7209602247908d2d0b1e2c12200c07318ce45121ecc3d91f150fde2d589732a4d0f6634680891f2a34b4a88829b028a51e424193a487af032c4008526878b524c02a439f86fa01521c6d0d10cb908de11b914a8707008c53b437d8fd2159ca2b435d829e0a6402a87e90ace559a190c687284e0e143f3848b206e161489e4315829e0a641c28055054b122c3f5426382025a5211fc2af1269088e12b8687004a0a549d88ffb21f61f84009820d059e400489983a507664b04749410b8eaa042a0f3c11b0526079a10ec5c91e45079e2e48f30821715dc3bf40c38b8a030a07dcf271a662c147a940df9e4e3df41a28e2c8187030c3ca83148187046c3bb8315212a0a94111857b0efe25d43aa80c3012e03ecb2f840706f9030e08d857b054a1dfc3aa8777062a425411180c301be03eea94847515963b3206fc7770e8a1bf43c18407080210145018ad9151e172406f821d14ae0e5c131827681bf3afc79c81451a21030e08d857b054a1dfc3aa89750eee0c5484a80df011a172437e8b270f060f5c0f981e703f25154501879d146a26b456c90750322030c8f684dd1bd5037e08d857b04460a9418a8777212a25d43bf87530eaa042c0e18adb011a172463886fd164e1e0c0f981e703f2305ca589455140628d44d685d515722b6406180df071a2c8c11f880301f5042e3bb86fd07862c9c3c1840708020fdc0f381f914062b645768a35135a030c1c186e302150c562e2811b0af60a9418a87550efe088c19087770b621ddc08d86fd063e1dcc941955706de0d841cf85d9148a17240fa8277078a28bc7bc4315854a15ec3bb811b062a0d742d8439f8eee1e4489b894e86bb046c2bd82a506420c543bb8861063e1dcc941955706c21e4452281f5078a3df2190c2a50af61ddc08d832106ba1724152857b0eee046c18a816f10c20c7c3b992832aae0d8420784dd06b10c86152857b0eee046c2d48314863f02740ff8778854b088c3bb811b0b8a1a42111c5c504460a943bb811b073e42542d8857b12ea21845938783063e0c845478a570b92515456c821d0dee3c8a1cfc11b054a088c2bd877706bb16c418ac7770efe16bc3a887050f11088e15282230eee046c33e868f2152472c1ae909510c21e0c1cf8a912636353c3c3829d062a41cc791439f8f061ddc398878686bb15ec3bb835d2aae0f621aec57b0eee0d74382839f16621e34597439f8ef61e0459642a58b8a0a943aa857b073d29162e4835490c31ddc37e477f8eee2cacaab909507b10e7e33e811b073e1dfc3cac53127311dfe08d867d073e1ddc37e8a4f130607fc04e439f8eee0e7c430877e8b5f1ddc2d743d78dee4fb2152c3d70bba0a923bfc77712ea0c7c2d7c77f07b344dc3b543d787ae1ddc15286fd0146483a1ebc68f05490d763ca8a8b15fd0a962e2811b1f51088e15283d70eee046c160835d0af6088c2d893e084470a941eb877702360b041ae85af0b8a15ec4ba82c10eee0df418a87050f120fdc111437d8af61ddc37e83d8854b171408d8a4507ae1ddc160835d0af616a423081c305820f0c17b87770c2a0f64826908921360df415243d782361714347867d1f5104d609a83d719b104d604a8d45026a33ba9f0c7450eee1e24a29877e873f1ddc9f08b2b087e4254a27876b073e0ca276bd7490eda1c6424a4acb95963b5aa9bc1cb2d1554a623a942b15f5549e0558974a9d7538c2838e90834702343b9944f034601eaa70c58d160953662c68b0aa7c32cacaab8afa961700942394a4f855a0d72522c7770e8a53ac0b782c108c23b44ba4929f0139218684a8b2a906318dc81c95ac8feb128c0c88a5b0fea01c23cfc7f514b511362f08a96854b2bec5478b2b15b2293c20e844d043a) (q (ReplayFast.packedGroup 6 0x114426e84f301fe00ec01e90131fde4e341b792c7017e125401b84b10cc61e543b84037833200da279c451242e10ec36c84e3038e13cc3ca8f9289e714ac4d444518876071c22881012d4511460729217087616e436c90672d3e071cb518d2908a203541c8838104ed114695e84e3104e05b427995f3059a53ac7c9851b1d0611940b3849509622f345c4879328d23e2221dc0e50b950f9e7da819f1c690f46017808d271a01fa1d7c19b075e248a128c251214201121e5c61928dd071e0728865038d0d2eb0c8b86838f200c072816d28c2071c02e805f10ba25bc29b853302ea46c44ba8f730a7e14f44878983184a10ec1e88b670795071e4e2808507ce1144447805909ba3e3471181c7283e08cc7b98443027e1794b9e89fa838f0214228888f00b251842e585b5118228bc8228703266e29041cd906d069626f44ce81c71465230601e921710c203e4459c4ef13610f9e7c483e71b65227e0c794f690bb16ac42e8974911f50741a581b9144921762bc856d1dcd200e0b6880310ba34a2432c6871f19217614d84dd138a388c2bc933f004604f407c87e10fca1f9c80087fb10324c8406393fd28663a0c05681832b65200e0b68d291f120a6c31789c48bcf421c12385e68fab13fc2b6872f0a41048e1df81228dc304fc609462f89fe5c5a2a0c72129dd13a6a30835b14e10ea61d4895a87c706e41a5890c84eb525c06440e581ca05b413a92692cfa5adc8fa812702d653ac3bd8f731f121cbc293887b200236cc711927b1d0509d607285c702da09e41f184e904ea27141f3c18f29ee3dcc1f39509001a43d474143e387c613747c443e381ca05b41f186750b7a3e2426b8f9318b631744e28e231f22480c52180f90e6e1d6c513940b077e3dcc61f8e82887b04fc9fe42fb94824f9a13acd851b2e357c13a888310f621fc41290010ff64c8487982fa87c703942e3816d087a16ac7c482791e3a0a541f184e99b6627140c7973129ee3dca1f1c4790ada2a3c15a8f730c5e0f8a13cc085005e3d149998278887b03940b685bd0b8e13742d784d7087a36cc7c98c5b18ba3c744e28e23236e4754901818f0eb61cdc38f940b077e3dcc1ad81b9111d10f6258843c88a30a3c14c8a6b1ee510f62de8c5b18ba480c8ea930887cf4c3c09381471e22018a17dcf732a1235c213acd8526fe357a072c5c701ca34a2133c5bd04ce01140239337003a00c45e684e923e61bec4d48aef03d20f9a133c26704ea0bec70a90eb234e1d8c21e42fb8062065c05c946101e903962a080e505f604040b68451113e317462d88650b7a135c8ea86df01fe041c8a58e150dc22be480146e18ed20eec513962b22d115060b6845101ca227c62e8c5b05f603fc8d38101020e21942de824709ae1b7c70a965a85f70394228889f18ba316c17d8045006600c42a085bd09ae1b7c7c990eb0b4a1cdc975454182da1144072889f256a316c62e82fb008a00a499b88651e3a36cc7c4802514363a0c2de815125410bee07294610a820bec7c9454181ca5184228889f0a821b842fad1a70bea091c4d485a90ec62b7a370d52b26d607a4459454190ca05b221ec19b077210f217dc5a5129d03960b684511006227c2a095e901ca13742de865b01565b5429a835f07320e84521974b05f5196e6ef914481cb05b42288803113e1504af4906b0b56039405580432daa00a401887d506022f3432d8c1d004a1b8232dc8290cb51f5648e891f0a7e330c483465b8b5604241cc83a115e50396401816d08a2150444f802f01ca12bc6ef95e90b7a196c86c82f118a21f5430692368fab1994573907e8cb7227c01780e5095e16ac0848399074217e426f8f93099a1f5432d849481cb03948b74541913e09d412a88270a82137442e85348a8300ec01e906b0b56438487488c106f21502460c82704ea09542de8247118204248d38e152cb648da460c0e310bb08347fd8f1c900711440b688c10156010402395b5005200cc0188275113e200c26e975f0b7a135c9d887e1200a2f348418c5b0dbe301c96c8b96900702ac020803109d2011c13a95b50b56200c4d486ef10b9253e2fa89a89183377c44f95d3005e01142d594611167485c4d4489f8cea3e42434c0131ff521765e691f28a830dcc37881bf0a81200e5ca8c052d8231ea370cb95180a31ec2508e5a88a3171c3708d28883b13dc1c48b150f7a1ec458e8b1f075210742288aeb10ba09ec4608ab505a24d823ebccc904011dfe47a84f112dd1b8662d86e1100605b43eb86ef1f123c7457a84ff0efe4b0c3f3903722d616f47b9923724c254d444f47d79a521f5c434906b0dcd21a6020803109d21b9a3ebcc5b0dc21f5c401c5bd10051f5e41386e102da21a408081fb03f25d7c9d887e90ace189439087d71f765b0c71d486982da1b8441394611f1213fc43495e90bf24cdc2da89a90ada07d40f493a507ce227e09c8e8290d3209ca308f8909fe21944d4856d03d24e949b5814f02723dcc62e8e83234e02d481348658efe3e22430c9a709f62c6a401cf9318ba47543ca46e78dce25ba370c5c70dc11cce06c85348dc3200c26e86e1015651844b786e7242e5b5402383a10a691b9e277897e8dc3200c26e802f0bde14742ee86e70dc21202373c4dd104e377c37791451a525d7c9d887e90ace40447c846e19a52271443488b310ca) (ReplayFast.packedGroup 6 0x3dea239cc6f21ca36ecb068451a6ea3a2a20ecf991a623e9c8ee8f2487ef171c1e5c47f1f4d0e260b083b72a064d3420780eb13e90b1632e8267804a1e747bd4225804611ca0f6c4f5151d07a627f93a483af05b401b84990d1a07a40f691f5011215f49e8887310ee21c443c881f21be401440e82670b8e13742d7940b058a063cb91806f001e00a400082252786110c12a84b503ad089678a8e1b052a089407c954e84cf00dc0b681e903da47d4044940b04ce0e2426e868d27a221e440e887721be21cc40f90bd0afa0b140c7972307963c5414a83a8879742bc09f8e2905d638021d4c001001e3c548bc8f78871347d4044868d27a221e440e8871200a15f424c84dd058a063cba6806f22ce0b3c0938853215e3df2162cd5d286636b2133d1f501121a342be8085224a14cc4ba41f18dca1f720f6c1e9006e1a340b681ed28c207c403980890b5625cc13c93d1162a21e440e82c504ce36d47ba84f1031e110c0eb4267a7a221cc85e91631416099a162d3d110e6458c162887083db07a401b868d02da07b40f880890b5625cc9e8868f10e621dc04290bd103e437c1c496a50796022434693d110e642f443888e511ce126427f956729a24e8c6d68f150bf63df4b54818f052a39e44a28a8f02b2123c8624389ae625a920f8c1e902da00dca30868d24d25adc04b805f0aea077e0e1896f12ea077c0fb81f10b52243c4b188f50a8a0e244c187ad184a0ea44c043cb9eea3e5c78f82eb85324462162c2b52a12018c093921b15c507b63469105011216ac4b98975010a459c1588127151e0a6456893d110e6458c43888e511ce55040f68ae284cf16f49e8887322c615f41338ab32a2e313c09381411cf24a9c70d42679566049ca04400380060024a6841ed83da5342114c64d0a864ca20f6c2c528022a3c09383ca83d300dc346816d093207a40f680890afa4f44438900510da08a4685829504ce02ac65e8935031e5d34166890f01f60f0c0dc83d307664dbc4ad8d2b0cd2402a133c0890452342c14a857d04ce0bacb218d3285d70a54044868d27a221c44368873217a2d842be8073093245146978f1905de122c2fd929c84cf00bc044868d27a221c4436857d093234ac27f95531a6616ac47288e7274508a6044868d27a221c48028229015632f40c797232e9a243c0148d3304220f4c010422981121a349e88873100e01cc4538d330bfa4edc14c8d1f005e2d84108966d175e333c990948919c507b60f480370d1a05b424c829b03da02242be9479160a2b0c78f802309ba38020f6c03703d21a340b68499011215f49e88ac310e6000400280230fc6201cb9195771cd207b41fb8d5d1ade536c6d641ed81121a349e888730536201c24c857d15860014abb8023005e229c10880212c8638b405a8e8c83d300dc0b684510a7a07a42ba868d16c22d746958d0b0bca0a5454782cd02de2ac4bb441e982da00dc228853d05d613fc2b7868d093234d45b08b5d197a342c9e9804b052a21c426380fb2ed207a449a832311ae0b341768763075a53441e18947130608a44ad41e9806e05b49e98871200a21cc8b18b5d16c234d42b781ed16ba2d8428e81fb03d207fc1338ce317be4adc0c88ccf059e2864a30936b0be907b6307851d03862a3c16683c308ca2bec20e810701fe04040f681e11c2a280c7818ae0883b26b427984f128c21072175c4511bbe0234175976916c20c8a2f2cd350b4a34aa29fc2572df514f60b6803708a2171cbb444f3935a13ec59344518d1a126414d84510aea2c149d08ac310e6008c3f18e0100aa065c26e8f1e832f049c60d8c19283604e478a8e5d076654d405a888709b61b7c8139379032e584484644518b8e12642ba8ac30046114426e927888a315d4bb8829b09324e8443987e300aa049c561800900461a3422889ef0002012427f941b027259cc10884f30276313c7be80b5173a28ac26d92111c2a47cc1dc911c89e727bc080913b170111463f180491c4a1e649c9941b0bf64ed470d444d8aea2c14b29443b8b4a05bc2328103208a082a1f3d43300464a2c40a4037806e3e3a1cdc0bf04810e368d492ce81cb1694ad0838c806f0394432803684a352e426b87372199071e0a78250806f071c01b92692d6e025c8fa816b00be0ac47b98f1d1f122bd45818e8284a34f5c8b5424f9a522bf47c441038b4a1d0c73e403782da03940e380370876040c0809045049e137c267839b04a234ea1cdc29b0735093e82285c309ae114408086f327ea179c8438cb503da07e40fd81e106d6093c6d986df23aa286442581910e6e1c54ac38e9a8737137c1f384cf04a328bc66f8fe88207170c95e8045266e094400e8033006211446d986ef288a1bf4381839b04720d7c1b0844d020634a2226c4d723aa169436f873723521f4c24a875b0961040e147844d2d2a040caf98f73024e01543f487e10ace341cab38e90889b0a3c1578f73138601543f485672ace3e2221dd2170466091c7c68d290536113454a403781ca10ec2da803709e6411422844f381ca00dc694843b0b6a071c0b692bd008a4cdc2288db30052511437e870307360d8427984dd0b4a209cbaf93b10fd21f842b390050c4a4a5c39094b91d0513ce36c90672d4657cc06e90c72b8e3dcc1669161079911465178f8c806f10ec2da85b90db20394833969f038e))) (q (ReplayFast.packedGroup 6 0x14143f5484b8fd601523e9c67b109907963f488a30ace4e7439087d30ea219346d9410381024a54081419988fe3542081c08102065dac69481038102171408d861502064df40cc885d1eaa169439f8a1709ba135c2e485bf262647540f2884a90bb171408d914f2ede13742e2847f1c523eac7d480230b4a1cfc2ba8681299e52e404a41998102040c0cc88498b8a335a0ccc1990beb171408d914f1f3e3e543498581160a172479041998b8a12640cc85750bea1a4c582861b2d861d8e2e48f1e8c37172470045f59f2e5b0c71441998932171408d857503321a4c58284b910e621c43f19005040648f42e481979e3e3654168806d032e4c72101c5c901f506667d48681160a0872081c081040613740cc8e0f1eaa30b401185a50e7e040c3e694b91ee60a3c7368095016217247858345287d0666040820309ba17140cc8fc318fe3ef471985a50e7e040ca5c8f73012a3a4c05885c910463cb20ccc0810406137430d85f51bbe02347118c5d1f26169408181991ee6025474180b10b92208c78e45f5840602042fa84dd0c2a31dc7118db31f260b442d2873f0f9a52e4147809517d63a0a30dc0810b8a046c6408fc91906135c98985c90a1a4acc0f2d0330962023495e81ef03c917d626e85c502363f3c7e38c891c72169439f810329723dcc04a8e99016217244118f3084073d247c582031f125b0c71142039f1648f4101457d804a232a101c0810406171421dc43b0cf63e32250d6eb0b923c72228d2ad2df110ee2e484259f1a36cc1f1c2d121f63c72101c11b1f7213fc2b6923d02363ee40f38c8919160f8c1018e990fc2493a1f1c4db274a053c7b9953526250f467d58dbf1e525bac7d842e1816204cc7ff42039b923a647dc960d1f8106660ab81990ec6041c1014081810200dc7a8416d827e3d0a098d5091cd502060b68131010209e20b6c131010200dc7aa816d05c236847a482850112063c2ba8c3108fe3d3c2e384dd0b7a47547848e0d09ae45649018e6b0e6e0584a0e8389051e3d0c1ad9643068a04fc90a8f5308a226d2170c0371e9600dc04082e1026205b46d08089185630bc0168f432a1239ac424800d21e90b860408131006e05b461b8c331d8a3d5c6d1857309fe00b40c78f730b56542473681b907c604bc5118d07146a186c9c4402d894215cc27f93bd005a21ec2fe9710805b063c27f93bd028e21ec442900510da5c4440e92d927ee01bc2a5860103aa00b49b4842505c102060988037010247d47a5408182da00dc09883d124d259f4b5b81271c1a39ac0588ab323be19cc6d080811ea5021e73680b10e5e13fc293888310f6159c8008623233e17f46d180871ebd0f4604b91f51eae016c934967d2d6e017c7a181271c1e39b405882b11e16009c1a2919924c104c601b8d15026210ec0b685f5006e15f41e846198ce61dc22bec57509320a140448c310afa1374706813d004611fca678f4f0ce645147a9457d81123d2c00186731ea62174a968f0887a302ac2ba80891b42063c1e884dd2d7a38321e8cda1031e3d2c2d584ff272e05144868e0d1a9a23fa001c1450afa1264a3c94cf22621864001413182da00dc7aa85f50876345414288690207040c232874319f605bc2d2813083cb00bc95e83d100864e3480a84af14520dbc0f2928490d30a1438e8101257a21967a58c311b4215bc4328e6b027258343f0887110f601549e9861b29dd21960b38101016a51848139379070247cc904907c90bb0a843174803854221a468947dd82ce082a3d6c13911b110ee01b8f4882632ac4a5c843b208a04c23c9c48f0cb917d601b8f5502da1e4c7a485f51e860a1468a8ec3186215f473481430fce1f8c40c8873279611fc7a98f4f09ba4514706916d1b4117d67a487931a2a1694b6785f5011a30c42ba893112ea0b3433986850b8e32d47b845f58b4a5b3c7a185f509ba055c2ba8e0d0292276423f82cd0b8e3d3a3c9cd150f5a3d0c3c98f4a8f5b345cb678f431eae13fc2b681c68f2b19bc9b245f59b4217d47354793ad9e1dee27f856f038d1dc647396728ec7055c287819927c645da107c351005e08441578baf0042083ca0a46d985364cfa1e9c3d322191b461038205208a00e4801803d21911a3e2bc94328beb34243f08b7e8bcb1b44abf43d387a64dba114c57d0451150e2d895288a7b15e4283c4a10a0e04b44f6952488a32e74661441d8d0e0baa114d0b92d15077e0198c58810f021c526805b1fe1075e11484c6806f05b401b81d7190a077c20e91f5011231bc7d783f71e4a11fc7d384dd0b5e38ac2de84d701f245648ea92031d161cdc0b0941d07123dec1ad8443068a04fc4c8921513d20e6429a438982c247d41c483b7265617ba20ec499083a02242ba8d3118de0fdc79283cb25862c1426e87e70d0238ac40c8fad027a51dc8a2818f1b7510761fb83cb09ba16f4162cd3118de3ebc7928e2b23aa0b120efc1d7190a05b401b8499083a077c0448f9918de11fc7d382791b765ae40a38141025e3dec2288e2a83bf10740b6803703ae49a409396b72cfa3e647158e8b0162077c3bd91df1b75077eb5b8f990ade025c02f92691f4e1a4ca3081de88e7049ca38441d82da00dc0eb83f7083a321424c8f991a623c942b7957525862c143f087e70d0240dc7d684730c5e0222239cf9909fe15bcb7084732b32) (q (ReplayFast.packedGroup 6 0x2ac490190030ed20c7a1a0c16f02061a2c41383ed00464ec43f485670c4a1c84440861f0bf61f8480287770942172c2da91230a7201bc0fd8340881f25cc081868b104e0fb40f6816f00461ddc95e93b1081e1fa43f08c1f1b2e30742b390052002252c30f8f31090a17ec8e7806f18ad103e0b792c30fd2159c31287211102103c22fd4610f7d103e0b784d70dde1bf494f87010b7a0d7c22f86df076a103a3dfc86109e222ca0f6c8270d163dcc16681ed088a1c9c54c87bf14fd260e9ae8d3687db0fb44b941ed9ee60b343938a99152e14c40f649739f1212862508103104e34a44b5c68b0549128641381030942380c66886938b0625ba250c1030d16209c28e896b0eee1c940f28d290a3a160c4b78e5f09421a4a4b7c7250d16009496190f90fce122c82f496b8eee3dcc3938907859a241a4a8d55b1e85253e3bb874f1ef644d44c0494593021c9c7ba492383d6025248fce15150524760119110920f1d3c54c490583fe2c22152c14b0e4a48cc1528c728c231ddc7b9874f2ab507ae157816f0a1e55bc1d98bb5276a326c30881eb264501be287806f2219239609c8693a7ae5d420f2c6072a6a43742d48747165101be0c183b303ca01ba22dc3ad21b50d0636c80950fc2240c800816f1f664aa474841e5859e284a0deca0f03ea2ca20ccc1bd141d040e08181a503ca066404b91f524d25adc09383411eaa407421ccdbf07a312747ce8e8f11963eba1a0c199012e407422d819885ff1604bb842378d261a347d3419983ca040c0d2823702360bfc7aa85c50332171460085c50b920f4217fc1e5046e212408181e5046e046c17f42039b7a3e6c24e858104050bfe2e2859f0c2a4df42e49769034a0bfc320849b2ca64b0c58287e1200a11c499482d10c325bac0c1810701fe0d040748c6b0ac613ac21c8ab48c330b4434092c320861f8412a9005008a1596014902485ff1a043498fa8846f08dc7a8823705fe07940818d151eaa125e7068023092e3d4c33986971e962aec02885970fd25b3cb824497804648ac04a8e6b00a21f9c81b8bdf10c63d2a11bc2ff03ca040c11b8c851a6207860d28faf1c5631bc6dd859f0046127424b86810d263eb47d384ab0ec248ac83194310aca025419181830342078496b91a70052011224bc023034a36ec34b8f990b2e3dec14b95a3154a1f9427b847f0ff6581473d8fa6846f079417f8103092e1a340d28ccf16b632f469a849d046e34cc30c8d2b0b2e347c46cc2990c8d18662cf81a5197a012c34685812796186443985052baa338c4348d1e846f48ac67188c1046e34aa460c51d0b022b84460449783ca0bfc08181a5092e36fc08181e505fe125c41bc68d034a357401186d90fca1fec34b8db50b2e019c6d68ac308fe13dc6dc96050b8e365234bc5812195125e24b829b0d1a38bc0118aa50b023e744a590c11f61125e24e829b0d1a1a5c46c80230db22a943f487e10fca159c86f88a30ff6274427b847f106e221c2cb849712961e747d485c71e4d20de011922b114202540c18837018d23667128237129638b211bc4ab046d1a5e2cf849d05361a3418a86971c3616045858a8f055e38023b8c49710d2252c746449785363df4625849727390bfe17f84dd0ee23d2a447c47f1ec51dc60f2810305fe3d543b88f510202167c2328167040a060cad08607034a30b46d08e6b1a2a012c24e850511ce160415086191e1223847a9477185fe3d4417f810303ca181c4b58d151e865b3c02a87e7206e454c73542ff83ca040c44784dd05fe3e747d786071a6a3a3c14d88e485ff137417f8f990202167c0b38465040a568426e868d034204040d28d2b1b6a12743b88f1f160a13dc27590a7134d1dc60b389ef25d254ba17fc1010b3e059c23282050306181c0d287711a623a2c6dd8139093a16044738a0305fe27e23b8c1010b3e059c23282050306181c0d2868d11b2338c65e8581009a141424e84b90ee221c4699900509561d8430795d714bd2366346829b120a23646b74905893a239c2c08b05151e0abc72e48e78272344c002883691cb141409c948491b304e42c08a02911f137446c8f9911b21374695810303ca236414d868d09ba181c0808f751d0a019c5bf87e308fe21cc7cb84b92496223a46cc1e5020623646988f7b09ba181c73f82972af23a2a46cc1e50206236468f86070d1a338c033858126da157246cc1e50206137430383150d1a272c73c806711971604460c50512090c56397868d0629223e27b89a2910f252c7cd41e583ca025c80e8f9303ca116e081845b012e017c158888688b7025c02d967d0b3e47d4b13847909be1d3436e832306e20dbc22d8cb8910f47d4b3e96a483cb3d240f28d2889433cac09c8e5e88773e442e284a083cb040c0f281a50b8a10ec44344a19f1a19ec250488782363e420f2c1e51e9121a62cf948b033a0d04ac241e583ca34a2425c52d0c0e270a0f2cf931f1e212c08181e510d23dcc2cb8f8890d3069442e8887026e05244344887834a372414d80e100a907960f283c490d330a46af41e583ca04e4acf8e8283cb167c0d2829b00aa11940f28f9090bb252c7c843c59ee61cbc0a7829b0789212e4258103109b12ac88d8f889097040c7c7922b0536213423292270e423a0c282813910951f7608087dc909b0a6c28e922b1ee614b43978e8300aa) (ReplayFast.packedGroup 6 0x21c2e480870b8a07fc08187770dfa079c08d86911b66023401781a503461e1c3bc87850e8a305c0fe92bb007d07fe0f380870236040c3bb85c50d2217243bb831f03fe4a5465f41ff8eee0c7c2e2811b03fe08fc7b9431f811a069486e964c847f37146cb82570526410c30482b7059e1f7a0ffc777088a07fc04681a50346258c2d487050f0d07fe14b8dc51b2e095c8c4903f2585079e04385c9010e046c08187770b8a1a4494a8d290b8a079c1f18f8c83cf046c69f8fc71e62079c12b90fb25860b3c3f490df0c12462461d87de83f3254c4ab41f5893a1a542c393d52b4e38020f6cf272b4e3e6a043c0871ea2021c0f683f703ea47d408181ed0d2a021c0fc8d311e4a16344ba8b050b32468a0fcc695011a36ec69894d91e4907d60fa81ed010e0fda0fac10303da1a5404381f5012e016c4a741f5820607b434a80870eee07d40f981a50b1a59320fac08d03e734c46dd8f252b4e3e620f6c0871f1d06f61498f7b059a0d6c2228149068a343c0f98a6e833314149d24087810e44140de8199010e07ae2e38cd6837b3d240ccc1f5020607e43938721037a1a2c0cc8777010e171c37e914702de22040f581ed0ef21e4446e87b883eb06f408181f90e4e1c8434581990eee021c2e386fd03ea451a0fcc1030d161ddc04385c70dfa07e404681a503fe08fc1e7868b05360c7c4c043cf92fe1bdc69741f9837a040c0cc8087047e05bc34587770b8e1bf40fc859909ba16345938a030dee31ac6978c69124638a20fcc68b0b8e23142c693a110e65da485e81f8847f06f4081868b010e171c03397690b1a4e8443990bd0d1607e614d8624837b040c04381bd03f234a4393823f1ee50c7e49a84050f0907e66948103010e06f40fc823f85361a2c11f41ff8de232d40d141f98332040c34581bd130207e4345853112e907e60de81030eee021c2e386fd0ad607e43a4870f0f0d07e608184a1037b040c34581990eee021c2e386fd037a1c843938f7303eb05bc44081eb03da07fc18f8847055e15fa0f6c7770a721dac210878883d71c843bb856b0f1e1e5c3be8539160e108459d41bd8206021c0cc85c7037a07b40f585310d161ddc20741eb8d161ddc2e386fd164e07ac84941ed8d161ddc7b9844503da1d2438a853115f613746f190b3079d07b64828b28837b040c3458777010e171c37e81bd1f1a34a437b829b03d907ae345816f0b8e0a6c0fa86f71906320415781eb09ba4f744ed41f585361a2c3bb85c70dfa07b61578a96837b1a2c7b984450ad61ddc0de87490e221c54387878303f241441b290a7135106f659c8b0909f207e44d9419982061ddc04385c7037a1bf40cc81ed0d1225fc37b8f4e837b066408181ed010e171c0de8725111d06f60f6819902061ddca7a8689010e06f43bb94f50d1207d20dec1030eee1d3c3cd81bc83db040c3bb80870b8e06647ab8f5b0e4a1a0c37b86fd167207943a74199810e040c0cc81ed0e4a18462e3977083db040c04386e70c221a2c081877703d91b9e0cc861102061ddc043868b0b1a07d615781e5165206f42d481f503fe567c20a83510f311846081868b0eee1d3c4c0810303321ddc3a7868b0b1a019c59481bd097216a40ff887316121f8c2228d1f13961b643038e1a83db07944c0419982061a2c043819903da1c943bb85c7285e483c7da41ed83da066408180870eee0794250c68b1301103e5d782af21362a6459c829b212507b60f681998206021c3bb819903ca040c0cc80870d162ebc157840f0e4a34dc14d85c70eee426c87e8fb4881f0abc345877715320a6c69b8583165206f42d481f503fe567c20a83511231066634587770e9e3dcc3938445161206640ff884b21ba2ca21f8c29b126907b6081868b0c21079646e8746810f040c3bb81e5012e47d402d874f010e1a244a8810303ca025c8fa877700b61d3c043868900be0a3c0338b110d122512043c09700be0a3c934812700b659f4b5b91f502063dcc39381ed185a3d5c7368e0f0a0a2f4433886831ebe3d6c30785bd010e0fc47ac41ed8206025c02d8f730e4e49a43458445161207bc0fb89b309ee2ca20f2c1e51a2a0794784810303da07941d8c02505421a249aa87e3222221cc6d0883d034a3d320f6cf4903cb079468583b103ca07b408183ed8b1a2d845ae82950d16135cb218d33239e43948db88c51a5a32f425c91e710e621c468f90bd200a21b40b786250c3e11fc0378721091634bc67185bd240606448ea83b529ba1c7a1d8c1e51a160a540f281ed02060d066958b5d16c240c41a090e51a6507960f68103076207942c68c1b18320a6c26e8e010046590c5638f27239e3c820f2c10303da1a2c14d83b10eee3c7c34b87251c02241c0f288e51cb90ec696187e90ace1a2c9d594e086832c4424e8cbc83db07b469441fb82de135c2de8ab1240658ac0fd81fd07620c8a0f6c1ed183a307c207810707da008c081868b104e4ec43f485672022187c798848523ca0d020f6c97302061ddc20790bb0d16209c1f681ed02de008c9d887e90ace18949d58721110241ac373808d068325cc20781030d16209c1f681ed02de008c9d887e90ace1894390888120221ddc85d84a1068236ca250c7771f8212c476b8577063e1e221a0c1030d16209c1f6802327621fa42b386250e421ddc85d816f09ae317462d83412a26)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17140de86c30346019c16291f50b8e13744df8dad1b7635746de8cbd029258b2162c08703fe06f42e286c30346019c00c83d1012e49a4b3e85c723c617cc2f8962708f22bbc02383230e9a07bc3e88765086a09444aa8dac84a315d46e540678eee171400c866d00ce47d42e384dd047e16f41628315129609447be43159a662d6c383959684a3252c0f3ce2d0d8a3c9a033c7770cda1714033801903ce025c934967d0b8e478c09385f30be2589c23c804715de0c8c3a681ef0fa21d9421a894d15a1079e11f81fd03ce3df46258f75080250620fecfad1a623e6416885812a6d079e0f38d3316b634ac20088e283cf0c541e741a383fe3dcc0d181e71b8247d42e384dd197e365cbaf879d1abd079e7b981ff0b8a068c6e38299010e19b439781fd24d25adc09381e683fb07fc2e281a31b8e0f1465f41a39ee6021c0ff85c5037a1b0c12881fd23ea16942e389bf059a17c41ad81a319a234341a28a75044b13d453941fd84a23dcc04381ff0b8a06f436180190cda1c14112809724d25adc2e381fd23c617cc2f8962708f2011c57783230e9a07bc3e88765086a25547c484390ada3efa21cc72f29c62f42112c1ff0b8a0892128c1ff0b8a59f426e82259f1e3e241e28d28837b021c0ff85c50d3e06f411284e904a247d42e389bf1b5a021c34f85c50cda36ec65e86c71b7d09462e2874f1b5a1714128809724d25adc0938dbb0be610e46e8804715de163422281ef15fd13a611281bd03fe59f426e83d19b5a09462e28cbd1b760c546da4225837a021c0ff869f0cda1714033801904a20f448fa85c7047e08947bf8f7b1a3e37fc8884225a3ea08941f6cd311a6a0fb4685422589d21b1c7158f250b1a0892363c7270c4a227481d92c30db23802274ce2f0d8a3ca21e8c087003219b42e280670d3e09441e88f7f1ef6163470d8f7527aa2c4468f828f25010f46043869f0b8a1d3c00c866d00ce094427483d11f5e31bc6988f990b1a025c39489790b7a40d42d443d18b8a0a641a092692d6e049c1e885bd2c4e40d458891e71f2913a634884e91c561a5c7cc44e9862a3e7448e8e2484a31714b3e84dd047e1b1c26e85c52cfa08fc1a082511f5e3e64a4e90bf2835094626e85c52cfa08fc1a083151f3a318c2c685bd274221cc0e587e3059e2dfc8b495831d09079ebb28bd0837b3dcc0ff85c5010e006412886d10a3a47d42e389bf059a17c426b835b037a260c5b28d0d236e0d1453a84ef26b213a20dec35b059a26fc7b9869f0cda1c3c0f38e371e5e0d140de892a8e1f5d7c02987e90ace18943938e3b0f3a3cca368c2511ee6021c0ff869f0b8a19b438286d11a523e4c7c78f892d6e1ca414c95691d051b46128808703fe1a7c2e286911f263e3c711896b1f1109467b9808703fe1a7c2e2866d2cfa13746948f931f1e3e2411f8583038f0e1424581c683ff021c33681ff0d82094436891f503ea169439f94b909ba11c48a3870f1a5e34cc66782d10e2a0a4412b834523ae0c1a387c297130a01543f08641200a17249f590252ca6003c12b8ca91c511b4604381ff0d8209443688471228e19b494a870f2ed11c562e48d0a8e1f0a5c17f8f9b0d2e38b217fc2d103960bfcb4546d184a2021c0ff86c10cda0404b3e84712ed2080c30c843b8b92594a128cdb3010e07fc360843b252a34a20ffc25103fe1b44386d1f52ed11b46043866d0236019c12881ff2ed249a4b5b8127079611fc74488cb1f2d07fe12881ff23ea34a20ffc11b1f1e3dcc12880870cda1b446948f8d1c463e2404b81ff00be0ac478e4705824e49a44f946d184a259f46944251810e046c0fa869104a21b4426e91470cda1c140a492788e0b01543f1887310c611fc41e8f9e8da3451c1e583152ee1094604381f50da2137408d8f8f0b4a3dcc08d86910cda0064382870d02925d145df82508e1b36cc02a87e10b4a1474426870d0e4252e44c38f8a8e1b1fa42b3957c8e0b3dcc08d86912ebe014c3f4882521be159c2d2851d109a189439094b9174e107478e46e78e5e1fa43f38567206e48b48c346d19f12046c7b98691010e19b40a780550fd2159cab3811b1f1d0d0669a83411a611b1e7ba8f7f16223dea0f9c1f31f5d1b16011879c8b831f4494183cc8a1b1c9c3948f648a173d447a58f0927e23832176c21100322a0c5d7865705d90b1e39f85a500320b1ca6493cf0cba15fc941850d0a161f4437785c08d230a5c14d8f7a85db0ba4176816f0b4a1d0c23287d10dde0e5436844f9868a052406244a19b2a3c944a58f268843011c5db94b48207209c0818d3c881f1cbc3869186880b3e7478f89e516090f8e24e93d309fe131c43843cf910e3e6218fcdb51f36186478f423fa29a3dec14d8d1e83ff0a641a282570f0107f614882991e5d07e63cf92b683eb1b1c08d86c483cf046c34f8fcc834721747c74103904e0a4c79740c3852e460402a40878206021c061884882073d24061c0c30b92021a061c0870236068c0f381a52096040c06187770b8a1a440d2808d0eee0c7c2c68f2123ea1bf458283ce83cf079c0d1808703db171423841e7810e1724043811b02061ddc2e2869103464a540f38a812ed2171424e864105a207e20f3c5c503ce07b42c6976905a212740328bd909723c7c439887103ea1f8c802819683db3e5c69795a71e45079e0f68d328347) (q (ReplayFast.packedGroup 6 0x1fc2e280190b7a17c404b86c31e9203ce00c85bd09ae065c95a85f1012e171c26e816f0b8a4fe433680f3118a06f41f681a5960a069479241bd8ad6163463c8ab0834b2c149ad8ac2832f05bc28488810b3212ac88a962a81e7135c2de801918ba4754b1580f281f7039c0fd40f38dbe2aac8a5409788ca1d0c32e85a50fa21bc48ea407f80ce4fe404b8d1500d6171c04b806727f203cc03f8d2a81e703cc04b819700d501fe035806701e6025c03f80870cda1a7c0d293f906321ddc2e28581097203ec5ad8cbd1a62342c14a840081e7019c9fc8d29012f01ac2e380971e9603cc04b807f00d6171404381bd0d8607cc24b8f5083e701fc033808700d617140de86c310d2167c2328097034a03cc4db810102ce3d4410281831b423c2473582a111cd06f604b81bd01e507869ea8e0c837b021c035869f1eaa171403393f902070b147a840f39e92025e03585c7012e01ac2e2806700fe069404380190cda03cc3618103094206f41e78db4837b1ddc2e281e10ea620da081c8690b3e11942e2957527f206941e1810102ce0c7c102818304464b0c3f18873020636f42c0968a82074b0c3f488a321be159c3f08777093a07f4473877081e701ac04b85c52aea019c9fc807f034a021c336869f03e603cc78f8db529b23e72079c0f31b2a36fc0128aa081e712745888581160a3ca204bc07f034a01ac7c485c700d617147c7829b010e3c74081869f0d263e4a03fc06b0b8e019c9fc807f1a2a01fc03585c500ce4fe40de8097010e082c336820280ff03cc03585c500ce4fe4043866d0416025c8a781bd00fe1c72079c06b0b8a019c9fc80870cda082c04b914f037a01fc7a8801901e501fe124810100fe15d47ca86971c4d09261278249063d093e1288b051b290926aba81fd04923e8c30c8f20849315d41f180fa837b019c9fc8d29010e01ac10581bd1e91082e046802f0ead06f603585c5012e040e7c7885d1b65025e03393f9020634540818097010e01ac34f81978b8a019c9fc81bc820701ac95a8097118a171403393f9010e1a7c2d48103062a3d42081c66d0492065a04bc08700d61a7c2e2806727f2025c6a08d171a7a34dc69c81030f51025e043806b0d3e16a42e28067012e3d747858f571eb20a84a30819f1c1e04040b3820a812f4fe40818096849304040b39461041726a42fb929f266e0372101cd2d1a5632f469883e31a6506f66988d0b052a0d020cbc40500fe161c2b78fa4812f3c747c78f891f163e4c2b8896e80d701ac03393f92ed2082c04381f500ce025c360874108ca00640cb816f058e197426e82b727e610541b38358832f01ac04380970d82065c0de85c9034a19b4238849d00fe19042c082ff05263c7a0dec19700d6021c04b86c10cda453c2e483b100fe190423885751e425bac7cf407f80fe2c1478f419780d6021c04b86c103ea019c9fc866d02022ba40cb81a508e2080c30c9652832f021c04b86c100ce07d4574806b0e8219b48a785f50c8215d4b458b0510e621c43f19005032e0adc17381bc81e721947a64097810e019c0fa809705da03cc08d806b04923d4424b808700ce07d404b82ed01e64fe4124871c81e74ad4043806703ea01ac08d809704921ddc9fc80190cda183c83894d3059e195c127859f03c203ccbb8883717c21274460424f87965dc414d847103964f4cbb74249812e019c04381f50202098c0768baf145a1c0c3e089a8812f019c04381f52a86025c105ccd700d5025e95a806b0236019c04381f508ca19b404b859f24560f2cbb8820b106e12742c0807e841704040b3820503060f2caba820b0447365472e849d11cd082e398848525f9025e9fc88c52ede15d45828f1f00fe0404462860f089a3c847d08db707f63e7a03fcb0527aa3802035c06727f234a4033808703ea11949fc806b011a00bc7a48c5d012e0ba478e822302de1e4c32e85a509ba5674b41807f258e082c083824884470a4c0d28f8b049e3e2457a929909fe3a0c09c82230af9025e95a806b9e92021c03586c10b92021c035866d084a3e42035c08703ea019c03582ed00d6019c043811b0032183ca6990db074a31747c78f891d06238414d85050226388a035c067010e07d4aa18f1d00ce0d3404b8db31f1a183c04381f5245619b487d82cf167e0e6c7c48183010e19b408d806727f2040c035848525fa3e3a1cdc7610b3e22842b1851101da139c20c406ba5861f8480288e700d63a5c00783d8869b046c04381f500ce19b47c68db31e3a550c7c792fd0bf600947c490fb07b20b3c007820d14360a341d98e8285d3021c2e486c0844704e49ca41bda2ea0d349ed40f38c1e41c45d7821105d20e5448f80f30ac5025e08d8fbf1f7a3ecc1118f2c80cf021c033808d005e1d5c04380970d8217240de808703ea169404b86c10e7e52e403384dd005e023495e8043202a03fc26b839a837b019c017808d010e1d5c0338087012e1b040de83b1805e023495e80430b92404c8938240837b48f40334097a56a019e0338f43012e47d40de85c709ba345470686c51e11068e3af87d0812f019c7a181bd0b8a068c04b967d0b8e478c23c874d0a15068e03381bd1e92021c2e2866d1ea23d2c2c081a2862b3d54162cd1507623c220d1cf43034634520ffccd71e9106f60338cd700ce3d220d1d6cf038d019e043866d03fe) (ReplayFast.packedGroup 6 0xcfcaa08f431ef2312c19b433f8e561c8c2fe8589279621c4124849b2d5219cc43b88a30c9240146078bdd1d120cde32584c70c9a4ca42e68501031a216c46387588653162433993cb10e642f48b18a0b065254247a1833f052a3c52194c5892796126cb5488730ce6303c5ee81ad29f61002111c6730b8e590c1478063035a057c4a08f14835b303c14a8e5c819719cc24d800301963684a3d8cbc8197070c00184b301561624339849b0196171c36081ad28f20a6cb678967040607820d6c04b0b1219cc46b96730a02140c9e5849b2d5217f443b88a30c9221c48028873217a34545ad8ce31a5e552c32593290892347c2e6818d0d920ecc42883a712b5032e2c493cb10e61f8c339849b019651e49aa95751e11032e68a8b5b1a160a5481884008007000c6de8fad01964c1c69940cb81965b047d140cb893a5a5c7be8c75038601cc065866d0d0a1a247d48fb104e6418c2e38f2726aa00943f087e50552401480087fb2b964efc1678e8d1e0e4dc400691bf1c59032e0a2849d0b1212e412e93d526ee3a340d68e2c8007032c98380031f4236ec69883c5028a1f84438838700a1000e24d8589279619cc4388003078a34b419b93d52d2e0a9c13490f11c4e0d447bb40039b6e000c65e40cba60e032c33c86730cfa19b424d81c300e616246988dbb1f5e3e9c637814504e6418c2e38f25004a4d3c3f087e50fce401480087fb10324efc745834f08b2118c194822303064b5c234c1d1005212d2111cc6f20c6034413f83b908d228ac019822323e511a67bd8d31004a06047158657023e0d14456804488c709cc03982cf05aa0b5c7838a5f18b200a40c186fb008a03441bd828301c5116621f845908d24ea21a7c27305524dc4ae587531c55032e98380ca867f1624b2140cb8936162425c887310e21f8c4038741019636ec65e8b9117265a5c9aa93d5028a36b40268d951aba5b746b740cb8936162425c8871200a097406593d5028a51e49bb95e5051e060c000802500da0b3c19f826921e2084490984910926445c2318483040a38ac1a78e8a8907084413490f11cf2386c1a7c34f2d99118ea85952f1bc90cfe1478e5d1c023c94ae7850a8197097424d8589097221cc85e9163038601cc6988b6119c6032c1538211173a4fec5058d1f2a162ebc8ab40cb84ba338c28a8d310bfa34bc24d8589097221e440e8871200a21cc3fc90bd1a160cfc78c8d1f240a18741479371076634d43908ccf08c60504013840d0686120c1678f07001a032a241c51509051d0624d8589097221cc3f185c70e8236ec65e93551b291d062e3849b038601cc2c4825d0e82342c7928c1b1cba4f54a3c90631c024dc4285474184ba126c2c484b910f22074438900510e61fe485e8741004a57923a0c1c300e634c45b08ce3067e418c68f9371199e050401387410ea70b3cab08f068e834dc46678483ae524f3219bc2050ce60514001858929ce093c1e88f77054213f42828e0726e2398a127d4270fc621cc2c484b9090634920ebcb110e4a5274147887300c6458cb794187a00a075a026c49b0bfa013419b824f030e4872174c2e901011cfe14a8f188e631c1469a471da8663802387cf7d298238b2383c28f052a450c68547058d3e0202368c21729ad1b1e05888228d87214c78f43d587aa49fa349c2f7096619b434a80368caf006c01492e122590996351826488f705bc16087451da2039c887446b858211ec3a086b108d5186633c867d1f55185ea64961687c317f4339858f2796590c4398879217a20741f045f7830a4e7a2fac2a32b45043e0588191021e203452d458d8162009c1a281331122527c4044587a4a603222bac29f1e31039623086a701c915ce1a289a08ae3143ca2c456f8e7e1ac41e744a188c212822b1c49b0cfa533a292d11517d9144600d936e8a170a841518f1489d30a841518f1a81d744349b782d701d512861548c9a892f1cfc1e7447d89ba0edc26b835906ce4c4a23dd283216e1d0420840eb81d606fa232c6b10f99113604e8f54887314ecb918435896619b4344808085d34e644ba402d828e0ba401643c5a00a0f12212c7e3100e54ec9a74419835e4f1489644058c2e09221fdc00d00d90f160c783c504910fb60c288b6870f00241c393d287c71d7498c43d1809219cc24d96730012533a1e7c6092c110f168518a5e87630efc509439b8da649921a6ca9b22810d2e10b82868683535c924431f82aa53fa18ac2d706590bfe9288d0a838f0a8c0e342ed9ca23c8a174c7250d1244c2164cf231f560a84b0d42c78d1234d2162d51710024522128cdbd023636ea127c5fd0a0a126c9e5967310e621c423e847b22c6487c29290770e561c8c977424989fe5c42111c6fb18b1082e9aa87e310e61fa42b3868527565012102c5fd0ce60e12101d3b509264dc20fec3b3016a056ca2e937923b107ce60482b70c124f241d9828b003e084c10b82f506e610dcaca405994ce278402c893e807f00bc5be834b007d06f633a969b05a2227441d9120832f00bc0d79531145504561df9594820706bc068827b299901ae0a3857300d503ce14b82991a79034628a919c812f0b249649073042204549738cd302f60344ab8408784ae541a035c18f17a65d32033c0870032019c9fc806b0b8a01fc2e385bd0be2025c36180f31eaa040c043806700d6))) (q (ReplayFast.packedGroup 6 0x2149dd4097896600d403395111a2a15ec698400380063e6c0018db50276000c04b825f1eea07b4259807f0146539433982a301963c7c2e38269054e3e5c9fa89170bc624ca065c2a30bfa13949aa80251f2e1f8487c90050e4e032c7ce425f8006025c259819380fe4c1c69540978276000c0448f75012e34ac0f695ed1cd1025e001813b01123dd4a7293071e961a040c985c51f2e088404b8f1e8443110c16882912842095ca148835281a061440f800f00020ae4742822129be0d1471241939eea4c1c7a5868118be23647cc413b8276000c7cd819303db3e642e2977083274fe46958c63096601fc051823d08c22a9c7cb84e51e3e09a45d7825f08a6495209dc0031b6a3e6c001813b0b8a3e5c33c81931e9607b469596eb0ec507b604481931e965cdc70e8e251d0a0614b4c932883271d8c044931b1a560b046318073004a18244f38f9d18a6331c09e88b51c4904ee0018f9902763d2c0c986111e3d064e62f82950e1504ee0448f99005634acaf6935521ae3c7caee8e2480570264a764003800600ac2e28640805700ac259807f000607b409d833b08fe0ab4051861526fa17146358fab08da1ac40c9420585ae234209dc873100e458c3f184b300fe1724943820505fe0874194813b00a2015400280251e2a39742c083d529dd0ca608085c92e6a0d9c61a421d9c3618dc70042058fc64dcc259807f22c64a1c68f8581029a0ab4a388bd50a5213f469a872120661ac4a6141ed800607b4259802b00fe000c2e28205096600ac03f84610146126c0018329066e1a5c10e84b90ad617243ee8e00843b12cc03f84610146126c43988710fc6401410e861b00024b841004337896601fc9438714865312cc015807f000618549be82ff004a08743f18873067618249c289e718f2234210ec4b300fe118405185c526e659dc30489e7065208743ee4329896601fc0518e291bca38bcacf976c85ff12cc03f92872ed5087610085a90aa21564819402b8006171410e802b05fe54440448da11b5a36e4111968b10e621dc3f190df283632f404b940f1b290bfe01580890936088c17f8315a8f217244a942ff8112126c111940510ee437c12e802b05fe0ca438a8337062a0b4422183090c360a3c2e494df1cb90cde2e48f1486530ca415c833f066e3834a6f8c0e867f39e449d8e1a8653345419b8d1e85ff022424d8223280a00aca88814110e2401407c832926f6000417f433785a25082194c14110e2401443987f901f246fc9bd800d05ff40947a14229a866347a015d511093600ac6d0822304522c1417f42299b4232f4b4597371c3a21cc6ae91f91add00ae044849b044650144389005045200acaf28001004a409418ac5c91e1108a6044849b04465014438900510e61fe412e84b32e6e38744b38de52aca4092111c6810cf24cba10ec003044602242e28229043a10ec24d861526fa171401295e50cda19e430c8c6b1c520f3c2df972e843b02240a2931b0936171406094e7030219e410e85c91ef20a741a2835b28fd08a698d976a8447022424d80030b8a088c1148db90cf2579401282ff8b923652114c0030112088c98d8cbc84474c6c24d85c50056088c10e940504ba57944388001200a3c1c16790732792397210ec5c50cf20872111c49b004a5794102d1010c3100ae2e28d2f0cf25d1c12e887110f2338c1e2881d1a5a14545ed937107d2049cb948cce801756d4a46400380060224259807f0146002c6de8fad0056406c699402b840a3c9c2e382691f521a142c08697038e38b40158f7c840b127401293550542586c3f08fb1200a1904065d23f24c6570a005c003011212cc03f80a3001636ec065901b1a61032e2c08c6f0936028c259823d01963c942e382691f4e19e425c93d510e621c471587e3200a486400d802908ce098c0368f7b059e053cb3583268197126c0128c6f01963dec0a794cf0ac619e47d791fd1f4d032e63780a308c20aa406587e310e612e43368193862a2342065cc6f26e659dcb0e8e2a8017000c04484b300fe028c80d84b30006022403f800b197a16041028dad0ce6126c9e593d510e635743f193551b2a09a4015c2bb12f5002e2c0800a80230b5cae1400b8ce617f424d8003011212cc03f80a3279621cc43b8871217a228c0659643051e0ca4111800b0c3a1cbc68f8c4f27aa120a005c269200a012c33985fd093612cc87b94bf059e1af48f88f0714be1ddc008802b0016109ca6881930a06121a111d0bd0fc619cc2fe84b300fe088c114850b0f560c7c2ba82fe86534f2c438900510e61f8c33984b30a0a5514005800911ae235494b96770d7a167c6964229896601fc11487210c390c7e68f93551e2908a623082a9063d088e67193551cb9032e9e58871200a21cc85e8673093648fc014924700da0b3cae192051a6a4f5471740038006032c7a98dbd1f5a1a3424e825d2a963a347be950928f634ca065c0030b12126c0658f511b765a2c11496a910e621c47d08e8b0fc61fe48029329204a060c000800d269e34c49a891bf1c55032e24d80030b124f2c2fe867310e621dc4389163217a201c45186490196282c1118da11b5a0ca46dc873f1b2a5004aa08127009a35ba194c5c70af63652111c6730b124f2c43990bd22c6282c2fe849b10ee228c3248871200a5aa412482230652481430e87230e56) (q (ReplayFast.packedGroup 6 0x297c2a584e11129000e11d80970006171c320400381f6099c04b800309ba12cc03380891ea63eb4716825f2aea1a342c7813d11762b0a133c267012e000ca058d3284cf0d3c133431589ba079a133c00309ba099a13ac1832885099e25980fb00ce025c0448f531efa38b406f870f01f204fc13a40fb81f608ee2e2833a81f7025c1338315012e00d46de84b3047a08ec07d809704ce3ea418c800309ae137404b808918ea38b412f92030b1e03e402696bb1d1a0cfe0c18163076e540218cc003012e08ec15f8d3281f708ec259823d012e000c13380fb0b8e0cfa07dcfa923d631d407d423ba60e025c133823b062b171c7d4423b84ce0c5404b800309ba079c01a8c71198a340c6a98b791a220c646938cd90b1e0a7c07c813f068a009c06487ff0fee1fec4129005102e089c00393f72a1a003c11d8f06862b0c541a7c5c70677025c3204315800613748fa80971a66079e0f38f7c84cf025c2ee864084530b043a284610afe05bc20a847d006a137419d421d8966019c13341c9a4060c54ad440bb84e6405c80c80472bd200cc0738c5903f64e0485d40978006137405d85c9012d05b61148cce812f072405d8003043a12cc0338089012e17140b6972105724b2ca0e81270b1e0d3a1c3c18526790d3e10e84b300ce02242e28849069e3c546ca8e5d08860b44034434f8966019c044809708e211fc1688e290baa3de20b6c4b300ce022424d96532ed2097c2c784b300ce022458294cf02da383217fcd15199e347c65e82d10ba908762e496ad0966019c04480970b8a126ca2397692c4a097c85a41c98006137405d85c90176000c24d85c5070e0bfc044861526fa0ab423286fd069e0d6c051860927ea4c6c01a83a7043a15acb29802503920a743ce8933126e1784714421d8006171437e861526fa12cc25c88730fc6087401194cf029202546278f791efe5be4a1a859909610e9e6858d2f199e347c5e18d34869f18549be82ad00061194051803509661d14a64816f0c2e118485b898918f10bfe2e2858f05fe0d3a1c3c66d092e18621a7c34f097221cc3f190d704390d3e98d976885ff4c6ca238a810cda070cbb49625299e097e012935a83933de4a1a8f7e8177097c2e383cb0006097c0e4941f09ba171c25980bb00ce022417f93530532451a17fc4b300ce022470683e11e85072600184dd0176097c0f584b300ce02240e4823f26a5072612f80bb012e171c0f5821109661b040338089055e2ebc29a81c905365da20e4d64313465da40e4864484bf02ec00182ff04be0f2c05d800305fe502c1a7425f8966019c044809709ba09e412f8f511e4a38ac6dd82d10b1e1754a1b425f84be0d3e1a78351a8763c2414c8f14869f12cc03393530111097e259806704f2025c0398a6b04be0a3c5a08c310c8e2e4a17fc0bb000612cc0338089012e126c26e82ff1ea234c42c781a485ff12cc033808905fe342c68a829526a5099e04087770b26150a12fca6b02ea0a3c49e8ab08177097c1e5825f017602240018267067e09a426e80a32d4d0cfe13480a3006a000c259816f08c243dcac986bd0b4a531c2cb960b155d0cee230816f1da222040738daf06b1099e133870c8177097c1e5825f06760af4001976909ba02ec9a982a3228d02ee1088269096608f49fa8baf11ba5234b1c8bbb23e6433401080bb20de0dea19dc267066f4c1cbb44267acb2594a037c16300dd097e259823d0006171c26e825f011247d48f580e7066e31bc6988f251c5607ec13343378b8e47d426b923f003a12cc11e833b2cb2306c19b433ba47e0074259823d16c20cde90188d1062b0b5caff425f800613742e3803504be4c1c6dd8d311e4a38ac2c7802501f25aec026879d030659d4745425f800613742e384b3047a00d417f825f0132017c147935285ff19cc24d96592c5e380212fc4d70b7a13742e38cbd1a16333c5b0858f004e03e41f092032c86013468f828f19c658ac0b183b7071d01368a494970bed000e0268f9b009a5394001825f062a0bfcb908d2a862b12cc01a8067220d0bfe01a8f4b012e2c143b1425f800607840018035009a3d2c7cc8d2b0966019c044858f0536590a026c25f0b8a0134320425f809a12cc001803500ce02247a98fad044609e469942238d1a0a6c127404d809a126c2598003006a019c044809704460bfc18a825e85ff088cb90800284bf171404b84b300ce54440448d2f1a2a347cb45887721be1724a078d0a8447000c01a8097009a126c25980670112088c09d9479047e5b3c7a842238006078601a84b300ce09e209dc4b300ce022468a8d1f2a9634c2026c49b0966000c01a80672a2202246ef804d012e4f54af2947909720014012828f10e6201c09d85c905ce186c60d81fd2d5e3974abb8f208277126c259803500ce0224af28025001251e409d81e118de083c79241e18966019c04481452a220f4414d8b3d09fa4dc4735413b8966019c04494792a224f540f0829b1c55025e340867304463d42026c003012e01340f68714809b032c1e184b3006a019ca8880891bbe34545b08b5f1a62342cb45887310e2201c107949519c61be402640978006025c09d81ed810a521a09dc0970966000c01a80672a2202246ef8d1516c25a2c30482b710e6458cb578d2d09fe04ec9928cce82772d8445a951719c5025e00180970197) (ReplayFast.packedGroup 6 0x4c6037813b012e163c24e84b30056019c03980031a2a2d849d0887911c2534c40e8ccf0bee338a037c13b012e00ac2598003023601bc0988435034212cc033851d0b56097403282b52a1206e474381ad2eb1068604b858f093a12cc001811b005604c421a84b910e20194a0582b52a12018c0938ae28263025c2c7849d000612ac0d08131274221cc8b18003056a452c03184fd08e504c60d08097093a00ac78481a72d5204c20d3c097005630c4001933109561274259806700e611fcae08f4f1eaa480c83187612e26132c2b48e0d030605040139477102a204c3fc900520f646fa0d0c0970b1e12740d093a110f22074a0595092e623a142fb8e24834300ac0d08f4a80df04ec1e180970b1e127403284b30056019c001863301563454685868d27420a54439887110f21fe4436881d034e34b40c7806f1a5616ac13284ff0766152c4ac94fb0cd101be802849d0006183c0378ce322b2137466741a78006183c9ac8d2b04ca0ecc28a9221199e050401391bf25aa51da09dc0970b1e127401581d70276171c0d393a119ad069e04b858f093a00ac2598003023621cc4389163217a401411e8435034e282c7bb860f234a063caef41a78966000c08d802b047a10d443c881d10ee437c10c8097034e0afc7ba95470d850afe04b84b30006046c015823d086a0874307821105624694a0e8df12155069e7a584dd034d08f6001823b84220ac480741d7812e163c24e802b0966000c08d813b04760afc21a821d280a21cc4389163103e40148698f431e2a075c4a08f7f0d3e08f215fc09704761274259802b00ce01cc001853b057e16f4163868d2a960974aae8e78858f30c481a42bf812e127401584b30006046cb4f926719ae1a34aa595488477025c2c7849d096600ac03380730006046c11d8f4b1e3e3dd463182950d1a4e844398877217a207c86f862505d61c9c7cb8f9d29e61a7c10e423b812e163c24e84b30056019c001811b06a213740d0843528c212e410e823b0d3e17c423a942b0b622bca11dc879103a21c48028873103e069c11e9433047638a211ecf7707524b6211dc879103a21dc86f8873103e42f4175871c834f3d0c7a68e0d031e10f20d0d0c1000504ee04b858f093a12cc0158003023604ec6958d152742137443c881d02d9025e259802b00ce0222015c4b30006046c0158035012e36ea04cc0a308c208040b38101034e08ec944402b8006394415f82c7034212cc001811b012e3c947bd802b053a0b1c25980030236025c24e8099057e0224012934f0fc2401480093bf1d161f9c40c87e910ae0514637823d14fa38ac05a96c11f42418c5ff84471f5d0b1e25980030236025c1e540998132025c01a84b30006046c6dd802b057e025c259823d0006046c792808918de3e64012858f08fe3e9c26e8e2b0b7a135c07c879d009a1b7cb5d8f7b067e3a2a15fc003139a025c259811b079509ae0c29588812f000c04b95b9042e394413582bf0343022400195b9042600740d083391ca200ac259823d04e61a8caf480452b76163c07b843f08ba0dec07e962504be57340ec42bf8966000c08d85ca84d711fc0018097034212cc11e89cd18d6234204bc097005600d4001847f04d636b46dc89cd2d2e0222135c47f0056000c728850b012e013c1358f791e2a0c7c4e680250fc21f9c044961b206e05141278f7f080a2ffc7bb426b8056000c72896970ef602244e68f231f3e00945ff82c8812f00ac01a80031ca2025c6d68db51b2a1374012879d1ab9025e23f802b012e02240018e510a1609ac7cb8f1f1eea09cc01293550b1e44440a187e10fce3e74802881917fe3e540c7846925b109ae01580031ca2142c16d84b3047a046c2c782670cda1a248cb84dd04be135c02987e7103209ac13985bd2406475415f8a5d1e521e7471742bf85b6465c3078e510e6e1d6c38f8663077e48a445784590f9d09ae12f8f791e461e747144267954a137412f40978006025c4e6803508e1025e0518003139a00ac259823d08fe3de46358f9705461374714802322223eac35385a5005b4d9c468402b805a00ac2598003023634c4016802b006a32f404b8003066e2734016802b1a56022413982a905b60ce4ae882c704cb0974671423b8036590207ac2db0c1e12ac5dc80f483430aa41d6930081eb12ac23080a30c1e0aa416d95b926020c9c00f801d0b76084c1d688cf0cd6400c0d080f50aaa0822016c02d01333944001402d8132025c25980350006046c98380891a56347c6988b5b16be32f4685849d005a0a7c696923117fe0b1a07dd20b07720faa04cd3070131025e0018e51012d039613485c7014643dc07282e305be1bf41359254812f12cc11e80350006025c15f8b611a1632f407d8089047613742de8ccf09ae46dc07c8027240658ac0268ce325ca5414a1e92f28477025c15f976881f70afc04cc003139a5da204bc4b3047a00d40018097139a09cc26e86a3011257a426b80fb0132342c68f8cbd199e0d1407c8027027e01340648ce30ff64b9440b94fc81f709cc35195e90b7a13744e690172032011c018853514860d841d083990bf2197c1324097806a1c3404493070966000c08d863316b634c46858d1f16be34bc65e858f053e1a1424e84b910e621c485e900510da183c78c862526b2122c2ff86010e5a1c9c696818f0a92)))) (q (q (ReplayFast.packedGroup 6 0xad60018c1c84db000c60f42678006345a132c0031a7509760018b6484a3000c6c2424f8006370a0ebc0031b2d07260018db28327000c03380a304e647d45b18b652c8d05ae26b81c880df01bc76d806f03260294695940710aa5adcb46816b03ae093c6e68e3f1d3a3f441708f80849f36d433d87ed051e18cc0528b0127ea00a40b481e184aa17a42f18047208a25f20ebc06f032607840eb423d813e406a037c19300de33dc04d904f2dce394c42a817523264c1c7618d8305a237cc76e93b31d9d01be0c9946709ba01ba11bc57703f101be6978cbd032608f42d180a51fe6132412291931a5a135c03786af046d01be68a82d116c2333c00c86330d7e197468f806f276643346718737297108f669781930152168c8c9959b046f50bc69a86f71a5a15dc4bb4193800608dc0c98ee6846f27148fa822281eb05a4183800f01ea20d2111c0031a51087626c8ef884171bfc2af41eb90aa14cc62a406f9a3e0bdc0378d2f199e18cc68582cd06b6172c12b83450b724b3c51d41e19e960b0c69541d79e964f04b5241cb8006019c76241b38306580a0d6d5ab251d069e36688d0834b3d0c2868f54818b073ca4b80c4834300a4021413b85b648d2098c5471efd03d640f853e812f03e420340898a0a02c41eb407388c20bdc14294a901e901be11f8d14809b22ac5ac402b84d20a9c97c90f0800701cc2598003023601340448693012e00ac098804f00de019ca888fa109322c144538f2480e712cc001811b012e00ac037806700e60682044c02b00de12cc001811b1ea101360d687e7206e069c259800302360134015806f1b7600bc6378067034a5444044851d00e611fc7d3906304da0114a8b80e902763a2a0d6c1a70966000c08d804d005604c40378dbb1ea20694a0d95c4834f000c259811b00de00ac098804d1b7600bc0338089034a12ac7a89575235e3ebc3b0847f2a3e3e9a0d2c00300de0134259811b1b7651447cc41a198de3e648a283ca826301bc25980030236025c8ca8d30812f01bc02680030c6612cc128406f8342171c00184b30056019c039808900de025c346829b02620684ae9858f04463c7c961884316090686259802b00ce0224037809704465dc40d082e5026212cc015806700e6298c00141a180de12cc01580670112025c1119771096600ac03380890b1e025c346806f034a5dbc24c81a0834b12cc001811b2d3e4d62098c06f096600ac0338089012e088c14d868d009a000c08d8db50b1e069c2e384dd034a35742429634812f00ac03784b300ce022402680030236368404b9417049e19b421a86892a463d5204bc003009a00ac6d08c310966019c0398f4b228a335a037c4b300560134001811b00de04c40f08097035a171c6ca85bd052a06cc4628b111b7e1a7c01b41b3809a12cc0158067172601cc81a8002835b07840d3409783c201346da84b30056019c044868d009a01cc0018b93034e13748e785bd23aa357426b8db71486456490191b71ade05841e98096834f0134238413b895e06bc9719342826312cc01581311a5601bc0268cbd00061c1c08d9769027634b43988499162104eebb484b30056019c0988d2b000601340448cbd0b1e01cc01782f316c254e4b8381830366338c8d3812f0a0a432402292f701ee43640e88ccf08822052098c003009a12cc0158067197a2d8403991452ed101be015804d000601bc8ca8da080df00ac68a404d80de12cc001811b0056019c044804d1a6201940558c6f1ea2127403981310cda1a4c34a823720c63ebc2e38f252aea009496187e10fca1f9c80290010ff6206409d88631f324efc74593712b4a069c715413b8b1e00ac259800302363dec1668143088612dc49681d90f925352098c4b30056019c044858f00de000c08d804d1a623d4458581ac809b01bc259802b00ce000c08d8c6f1ea201cc09d813100de12cc01580670112000c08d804d1f320974a848e8a826301bc2598003023604c40d6c3f71e4904c62598003023601bc7bd802b00ce02240268f9918de3d44039813102771a4ca7982368263051c2c7849d280a097443988791d161fe440e8ad727be38ac0c1818f26a23e82026c4b30056019c044806f0006046c6378f5100ca01cc1fb8f2508fe3e9c26e91cf1c5616f426b8a430d2603e401391d5009a480c8db8e8b02c2025cb158388812f00ac25980030236087432c83b080df04c40378097093a12cc015806700e6000c2c7813b035a1a341118ac31616318c0118f1f11c238920d6c02b03d601bc04b802b02763d2c61881310966019c24e80730006046c784802505424d5410595e522221f843f28f4f0cda10d47aa900520021fec83193bf1cd64dc4ad28e0d034f0b3c1fd91be8277025c2c7813100de1274001813b0d1a0a6c9d081cb059e2a0c0d0c4b30006046c26e81a4827700ac09d81eb1e1104ee01580970b1e01bc259806700e6000c08d802505422a94888843523163d52098c49d012e01bc0d0802b0b1e04c409d41a18056088cb4b8f4282773dd47a58ac11cd104c604b858f00de127401584b30006046c09885c719ae2b0c9d0800110e610e43f18e6927223ddc9688e788263025c2c7806f00565b3c259806700e6000c08d8267086a1a3461891ce80df025c259802b00ce01cc001813b00de04c4aa0941f0b8e335c34686992a35) (q (ReplayFast.packedGroup 6 0x4b62218185025a194e8ad932885c315e4b2a41eb83d65bc419b41eb83d619ecb7882d10946507c2ac84430b9212d414c9429030a54641e541eb857a5bc418f41dba60e076c6dc8d951b42072442a96e709ba049c0ba8d5d1b5a1b1c6b741dba60e03160ed81eb03b65ab42ac82e10ca60edc22184dd0a1603e4013813f068a03149cd8406818b061405880c48ca74e6cb5685590c97128c18f82d10cf6095c148933d070f06141e541db85c2192c0ed809b23265b9cb9d91e1038606e4a30890b09d624320edc2e10c96026c8f084c90cda1fb414793bb23261374b7384a303b60b4407a8257070e3a2a0edcf431c1a3d3473580f903b5192e19b8649863e03d425a41eb813607aa323d2db27f90b8619d809b10aa5b9c26e919302ea3c2472e8f151e420b84700457381f215ca050c0a11a5519163de8431144d05b635c80a70989028602d822302da028225ec5790cf612f230cd445242e43c21e6c749013a0f347bf416d8b8e05b229cc5a12c6105b665e85c902d912f622586f70eaa1e920b6c539097a1374a3285c309ae34545ae8b611a6234b466782d10bfa19d4ba685790fde1fcc3f8880711462064990920102da338c69a962b2bb514e625e86190c661afc2d0801909ba135c2e18d1516c234b466791d5219a063cba687370fe214e440c812727f9186631986bf003203c62d084a50a12445426b90cd0eba03c42af44bd84d2029c0e184dd05ff011cb6a8535175e00aa050c22300b6028465e82ff0b8a345417f84d70b7a186468584bd16ea2dcc98544bd852a12f469685090b2a418488a8019275d186668584a51a620a5469684bda6225d3217fc2ff197903d612b867b052a03d4000816885ff137426b8d2f1a2a333c5ae8d0b16c219ec013861901ea34c42df92a5094a12f46968a810af20bfa07ac25705a219ec14a80f48c33345468584dd199e009c07c8d2f04ae0b4433d84a3232634b40c7974d0af24cf43f782ff051e1fe430c9149288e338a050c4dd014119062ca8b568143088c053805b038618cc05086b904e6011cb0a842d98b20e84afb40a18446029c02d80a11a5e40ac69686b30c6615bc1e78d3527ea0cca050c42d014118de053807f8d6601fc1e7442d885a0aa40538ccf01f21866685802723265a7c2e58d2d042e0a2c1d9880519c510b63598a808143029c6978d311a16333c68f866f10b234d435d96e880ff14c4264406f85520ecc0b1910d2b164dbc2098411085a0b5405c957280b7013476d806f009a028403f86191b6a027c8cd9407013e016cb46971906b618dca0384df09961b7404f805b00ba171423c95c72c4e5c64b4686332dc62c04191876d005219047088e3d1bd2390c16885770fe919061b087010062009c3208645007617cc4d481f7013a3a8c2c68f7e8c8b2bbc02380f704e210bc75180f31efd19067b08fd31eee3f5c1688345088a1c9c554842b15a918de7868e051e6a3c5c1708e608c330134050823d00fd0eee35c809f10aa09cc57784c880ff1004928807e814334ac026c06f009a33dc0508d83138a026c1dd40f1a14e03c4a0943bb938a464cb738e5310aa05d482786330b8e4784a30853709921ad44e997570be611d402380f70a6a0d843b983bb085f291c57984eb0f2e1e2c59043bb9d823dfc77f8dfd03b7009c07940a199ee271435c80a123c213220c9c273014e1ae480b8047006600c4af78c58809b47d403781930b4632f402686ab28c5013603781930b8e02942d184c90be6011c073804300525d5c8c9946109ae137435c80190cda3fcc12296e31a1601345b081fa809b0b34217804d16ea0c8c90183bb051501362518633009a345416886190306076c038853910be1fba30cc653289e2882217ccd51a32351c7bb8295068a29cc2758a708417082c2b041338b4656c437f842f040d03ce058813315924b144484003800603ca296c0030a59185e00189c28c23000cba245ff80065d7a2fbc00329c517a60018bbc8b9b000c57a4593800639522c7c0031de516260018e568b03000ca78457f80063f2a2bdc00317c915d60018c868ac7000c63e455980063dca2aac00316c515460018d3e8a97000c69e454980063bba2a3c0031911150e0018cf88a7f000c672450d80063502285c0031c6914060018c8c89c3000c64544d98006301a25cc0031f8912de0018f2e896b000c7c744b380063efa24ec0031f99126e0018eec8933000c71b449780063d72240c0030901121e0018f56890b000c61c4483800634da23fc0031f6d11f60018fb488e7000c7dd447180063eca234c0031a71119e0018ee888cb000c7194463800638e222ec0031c6111660018cd08893000c71d444180062efa21ec0031be910ee0018e0e8873000c7e0443580063ee2213c0031eb110560018ec4880f000c74a440580063bc2200c0031dcd0fee0018de687ef000c74b43eb80063a621f0c0031cbd0f5e0018be287ab000c74943d380063a421e8c0031d350f2e0018e82878b000c73643b780063d6a1d8c0031f790ea60018eea874f000c7e443898006320a1a8c0031f210d3e0018f8a867f000c711433b80063c7219bc0031f190c9e0018f88863f000c7a4431980063172183c0031f250bae0018f2c85cb000c78542e380063cca16fc0031d750b260018f2a858f000c70142c38006343215fc0031e61) (ReplayFast.packedGroup 6 0xa84337861f11260aa4a5687db0f5a0f2a0d6c101063200942ac87952dbe12d43f3903706520f2c98183070d6206b41e785cd0a81044603f832680e34014800807115a604420d6c2ad014611b42cf86b1041218c400e9288802327140338223045201fc17b828500220b1c0d686ad094106b6051845d0882156423d829d0fd2159c21681ad093110b605184412a9a47ec224401185ee0a14111822900fe00442e2842d094311840518273154e0aa436586ef0de215d49a48747054228f4280442d88f61f943fd842d0449004613680a3035a00421e0c609055a0f0495c92408023028c139826d0646114c25b8559189a0044171442d81ee47aa114c06700fe0bdc1428223067608a4193842d067d11ee30b82dd0ab110b61608319270a2342160c14b143e1562114c33b04520cdc19f96d3096908a623f84e508f9089630b8b470ab1072e35c94ab04e6029c019842d008d05ae780894b1d9101fe26e807e82670a745fb87e90fca20943fd80f3a69603ca03fc51d009a05ac03f81cb02664d1a10fd3451d8507ee75b894b1d7904ce11285a3014a13243558019048a1e8cb7186330be617c4a3080470086039c019822902de07ec099837305ea30c4168894b043e32da114d18d2db108962d180a509921aac00c87a30be617c4a30804701ce08940fd8c2312963052112cbb32db1072e0e580671296171424d416b80fe18cc17b82850452089421e80a3088205aa114c2730d72029c1144225844a0bdc142807f0a3a01344e280a304e60b04230847b008e039c15480cc88f70b0405182731f0e11840b780a30c66025405d8ab108f617c437a8af288f702ec55886b70be21bc4427850085831b142ac42258582089403f42c1814e028c16f422584e618cc11286b90453011c264842d0b465852112c2f7050a09b416f816ba02e0074019816a81e7009427c40bf8b462ab203fc51d009a01fc05f80f31dbe14740268149804a128c76182d10cf6095c46d882a81e718cc03385a3014a0914264814902de03ca0a4d18d00ce02948c994610b4613240a4862d0d5e1bf43e3414980ce168c05284c9003218cc7f98245059a172c83386cd0b7223241458287259e055c9f183b9008e2edc0839610817f02fc3198eb900ce05bc2d180a5048a1324079ca532b6102fe05f8eb900ce168c052919309925184357862d13a6254c3e340bf859a2ecc75c8067017e168c05291932972132483394610e921eec3e340bf80ce168c0528ff30b96419cb55407f80fe02fca2382f7050a03cc4e280a70b9616e45ce851121a903ce28783af034d02fe03f847b0a3a013405f80f3029218dc1d441498a3a0134079835b0c6e10f42ac829d068a15bc1568663080903ce1ad81570cae156419f829d02ae0524a4740bf804a02fc2cc80bf1be63b84b1981491d9d02fe0ab86570ab20cdc19f8149094101fe23d851d009a01fc17b8285017e1d1416080f3138a04dea5986b3298503ce0518228817f0bdc14280bf1ca603cc1d48df91e02029c8c982a1257e3bea079cdf3012a58cc77040bf817e38a40b78461014603cc04a816f0c66101c25c82a1257e0ec42cb82a90d7a56dc4ed40bf82de118405180bf067e03ce2d181a7040e172cb4f84370b72588a05fc16f08c2028c31980952c6612d42d1910f2b3a566c2e593f52dfa411c05f85b91fde272203fc47b05ee0a1428e804d01e60894053919300fe009409b85999bf21e7476941379ca637cc04a96331ef604dcb19858d1df908962ac8611087a0ea4b19849b06b6197a079c2250b46028c01286332326195cacd942f0992518429b812713521acc07b81ef20ce1db42178f7f0b323abc7f080f31c95166607b8e2f004a58cc75980f31fc908962ac829d0c660d6c32c86690712142c1a2856f055a1bf453a85bf23aa40cc2588599044919a619f865f853a0d142b782ad0dfa197c18346638dfa197e37b8a748cb318440128659080e142c25c834509021f943fd96568cb31844269c33f094358cc25a447b85ee0a1428e804d1d72028c269850f0cb20ebc25085a308f6069e0d385ca8943196413684a089a7028c269846102de0cec2d1847b221e56742d180a31e46566c26485cb0bce5bf44e985b9017e3fbc4e480951c0119660ab865889a7134c32cc33b0caf168c05182450992566cad8883f0da65b92269c33b0b46028c31991930992566ca1784d70a6e138c35989a920ce07bc3b6842f1e511206151805682c305840e1855906b6134c09f8345088612044f4465390aa05d404d919303864784a3084c90d6a17c4a15847515e5134e0b0855906b61b8213ac05b0142004c0ed412d88860b4413a812c890354547c1427589ee01a2009c1c30026026c42a87ed031b464c80f91e102ea518426486b50be250aca168af28027135c2de84dd0b8a1774983818d002507ae0c783d4831b502c2ac8443021a15d464284990dbe03e409f812d0ca609d41fb410d88860b44251867505320c24a1488351066063c0c690bd10de189432687270eb2231c43384808027135c2de84dd0b8a128c14284850876125c36f80f905ca50ec21d8485050a502c8d4835b0ab20d1409f80c90ffe1fdc4128857200a4004b2295c9001e004c1068f550e6e04341e291b102c21b541df89912672134ca80410d830a01c4895810c83b7076c0f596f10391))) (q (ReplayFast.packedGroup 6 0x80c7a1421f8b8e0844b9c80a5235a04048da801b008e1c0c1318235046626a406e92cf0b4e07dc30997490d7e1d242264205ad1217242e382112e7202948da8703040a589c23c84df0dba133c010821f005247cc114894b204a1fbc3f193731c5508a631982290b4e29e435f8f550eda131404e8491085610a487f42299fe61324336845b0401087e7a5894b1f31081605285a3038213d4275897084033d0c7a88e0d0bfa5b3cb5a41fb8a1214920f9c123002205ae17b828502d5070653d897683230ca4015416bad12041c015c2690152011c5db802b08c2114c46886cf2c4e431c2d1936f0382081a091c0670022171c00885c905ee0a14091801082ab142cb6183b082470c64319826901460a9c102832a80ff004411185c900fe028409196891a2a34c469686750bfa13fc2b680a5020249b420782631a3d0526131801b2359048e050851d0946048cb448b5d1a6234b45b085fd014a46d426f84cd029205541d793e317f1052628e879919c649840c8964e824701fc05096891a2a34c46968d1f0cea17f427f856d081d01fe2e480a100fe041e0548269248901fe28e807f0652171c23082bb2cf209a48068baf21ee22f4acd86fd2c4e11e4a3091f32db610c469a874708222bbc217407f815209a4b5340118292171403f8011020e048c0a481110c66087ca3085bd05ee1ae4053816d04e6064ca558285099254acaf48829246e00cc2d690550ebe3164322832e8293048c083801100fe04440b58eb91db6052476f41df8d66029ca5984c90922279c2d6414982921acc05394b3099212442d689e71dba024c767416b9d72077c0f9814902d507ce17b8285014e5a94a3085cb2a561b342dc8a611dbe0094770866f26ca523476741df9dea139477b412380fe0044083812303be206c25285c502da07ec0f99345004a0a145fd8ecb1eaa17f415086710e4a0a9487393651bde0eac0fcd3751e8507ce77b894b1d8d077e0088123020e01fc050881b1a0a160c40d8d05169a2d3c25285c520c616f46808725240a226481b85290a42049c282932d275e394c91b83e507662a6a091c1110022041c03f8122833722242614123894a3ae40918ec312965bb46068c0b1e8e3c02091ceb9094a18cc05394b30986131483393f50b36426437e8edb1dbe3b8477282a10dee1c9459b8a9d0bc60c74532411199ee041e0ef801100fe0804083812302220b4405285c52dc616f44a5819b05264b0c3f09005204a00a4a5396e083371714b108f371846308479f82372d860c8c7328e0903360d02088c011024601fc0ef8201020e0a142e296e31eaa3c240f981f902223d420fccf650bfa0a84338934083e700947b08c411ed617f415086710e4a0a949b290e71c263d0c09c93751ce1048e03f801103be080408381f30c66029410483330b7e5184a1783c102460a4c0fc96c325865bb43f09005204a00a4a538e2883f318cc9fa82d11f3a19fc7cb86f7045218b449b412387820b4478f96c30ada306460d8f290c3607e491b8e5d02a2048a1e0cf212dda3e7a0f9c07f0022077c1008285020e3d2c31980a5041216fc1998f550b063c247a688311e8630c40f98101246e56d45f341f389fe18cc70681f30296043c73543338d5e4612083c0a11a16041c2e296e31a2a34d46968d31052a1ea20b2ca4729620592083c0a10c664fd4a308d1505a20824083856b0b4e1bf469a867f16ba34b46978b610c1208a425d882d2df2529c67180290fe908a637b842d145e4e2c5624107814a13247f980190d5e274c31689a90202041cb1384df099e5d8cb6a804323e6352cb6889428413518405296a520ce0404a53926d008e00ccbb1921725760d841c889a90eea0374af985a702ce458435f82cd07990806b44801083bf077c17b8285002201fc1049247045202a40809689008256d4023959b28c21bf4019803104de0ccc359846b08f60f04418842d1ef231ac2309383072a08021e0cc79078111ee7cf842d1f4911ae7918f29085b19dc3df4333ad125184080959b0dfa26a426d84a30c66069cb4f906706e6115c3b68a79186a146c24a84bb013a3eac7d78f291f4a3a3c2fe82a10cde04e40c8921d24b108a69238228865302a43d1422981520404b4480412b6a011cacd86fd28c200c413782290d663e743df8677192a0f02114d59b0dfa0404b4494611352136c31981a72d3e419c1b984570eda1d1c61a851b092a12ec04e8f9c841318cc10485c50359082617b8285015218cc0d696890d66566ca1785e72c4e11e4468876d08ae0ca4104822886533c8c7908f2906660272114c0251c5e1e749c28f7e841302749c2874a83bf0bdc142801100fe077c10485c50d6602a4a5d8101008256d4023959b285e5184018826f0f7e08a45b883c0845319dc69a411182224812104c0a90c66491c08096892d3e069cacd85cb285e419c2f3946106e6115c3a3876d135230d4b9f84950976082404e8d5083bf00440ef807f05ee0a1435994bb0c661714acd93f50dfa589c23c88d10eda115c69782099a6a02741998d2c83bf01fc0088633035b5a94acd91eb29561ae413990bb03bd04468768a088023271400880668133121c4a5847e8023088c088833b002201fc17b82850132491c19b40998946012c31983190202028c0d6846102ce0264b00834f0b5213fc23584b50bfa) (q (ReplayFast.packedGroup 6 0x4dbc8328163071e007c05c80ed05ae1cf42988743051619540df409382220094126807f0ab20774038c29d0fd21f9441287fb012e0cfa006c2f7050a09b479184dd0bfe0b1c2de84d7027a03e48ea86df00a21f943fd9149018e0f84056800d077e52bc96b401b80fe044400d807102ca1acc17b82850bba18cca5980a709ba16fc9fa84a509b6518426481df2a5616b40498137023e485c18d87cf19f648dc3af8a6081273b643de87c5159a306c6278c630126319a0b2c63300fe044400d807102ca1acc2ee804f2966029c9fa84a503be32bc0c0834d0bbe24020b2c01b0c6e01c60b2801b09ba01c417b82850222093403286330676009418c8327028a16149a787e7206e182415688b50ab2136c98a96f90a52229498984b10e420f8c183407182220934251833b004a0f2c193812f030a1414b3b88e70fc20a3c03841658036044412684a303c20cec137833f064e0b042c29373272e1f8427e860902ca47fa137c111049a0cfc19383ed0795078608885ff05ee0a1412680650c660cec26b81e106320cfc3028451262603e409984b10e72512c2ac41e18222093419f83cb01f252848a441dd8ab216245a240cf91ee35b4488401b8036077417b82850bba044412684a3014e1374b7e85cb2d3e1b342dc80cd24da011c02081e104de00a48f98f251f3200940a292d7030606144938e8a819b033c7f780cc83c319bc088824d09ca17f4053807f008e010490b84e713521dfc25d8f1f0d761254b8685ad0a2a39720eec1110676139425a40cd8bba179c08f401b857a0c3400d85dd00fe029cb5291930bce172ca30969f0b720a1c08f826f28920c4490b8535019a26a208fc5dd03c2011c49090450bc2249200dc30d057a093403f863305ee0a142ee8065014e5a948c990670b965a7c36685b9054a0a2c46483b92506143c5ce81bf21aa07741bd801b0052011c1cc83a1023e03dc19881270a6e4b7c35d89891f490c3615e85dd049a01fc31980a72d4a464c83385e70b9651842dc830f04de0c7418692170a6a4ee40a9863d0f7d0c3e2dc80a70bba179c8c982a900ca010c5db8047005203dc29a904506c20e645208a2f0eea1aec187883f07362624836812725be3e9215ec24d02220af409e833e857b0444269833a849b0444027806500220fa412683e90222013c03282bd0021100e2e4801087d301fc4e24231ae1e3dfa038d00127ca01c20b2d0052bc20fa2088c11104620594126c269014e011cb6a80d9240d08e641494d720b908c6126811182ca044411c82310a3a01fc319967905ff16f435c80a702da09cca5584c9094a011caf48033006248dc2d6882918b21d7c82a949105fe289a118c165047208c4088432d825e0614b2795168463029cb3c901f0a3a01fc11882b30b9652cc35984a5079e13242d6873516c248da159c6cd0b722e749068a608463136c0539679203e147403f823129661acc25283cf099216b439a8b61262508c6b5085e72cf2419c2e586cd0b7208c415482b3291a588c152826f11e6233a118c51d00fe05f466d88c9046241140678fef139234ba17fc431065d0ace229882882cb059415982bd80fe029c13482fe85670594126c2bd044505960888239014e147403f80650c660594b1396a309be00440c985cb099e1334a5986b3094a13240ef8d0b0b5a06041ad86390b0a0ab41e787210f8a14a4196833110fe0b5c0ee87fb00624e3c010811f05060f2466687c319c108e69838222845f05040f7c5fd0ce21c9499388830ace1872088c0650221059698d81932d49044698380a080ff070c032816500fd043e15993c720e6084421892e705ea54bc11c8363049a0354117407f8222043c0e1806503de414c03f411183de043c0e180650222027c80e41ef80ce070c032840303de4f0403f41ef821e07bc201c10f250e088a0f7c0a90386019480e811082cb013c03f410b8c66042a087c41103de111c8fa840317fa5b8c3a783bb1ef6215409396b700ca070c027805b280e029420786331602171c1ad962708f200cc26f876d0dba0c8c1b0870102ca13fc2b68e2b1d16043c7d74165881e01943198e471ed63cec7f282d1068a160c222872902ca07dc56a44478822100c216d40723ea0294215d19b2d4907be20184110fda0a3c42a812717fa5adc03281c3009e016c20781ef2dc60eec2fe842b24c2220c2b3954d20223d52215cf770e5e188c44c90370a52149c2c185051d5507be03281c30822013c02d84030fda21545fe91f5280e407c2fe828f024e100c052840f0c665a941198479236a2bbc381874d008e13240f7866d0d7e187c3e8889311321d4443790370c9a49847a640378cda427401b4429ad361cbc8be430985a217f433a864d0c42508c184935f11865132208c1c300ca01fa207c1c300ca01fcb4684038386019403f83e5a4a2019a1edc5792a2d061e2518186807f100c01f41e58b920792043c295010d0f360ac90c4877b009493e4341829a2b5a195c3db0e350ca66ef9494841f377c1074205888a081215dc2f7137d00de17b8036854b084c95c42639982046a11bc69b0235087e0a38446840b05341de41f3895a2d4a091c4a3098d01fe008807f024607cc10296890b92087a11ad4610469087e1089739043e08d605291ad0202006c023826304661a4447684f1125d087e319821e8453) (ReplayFast.packedGroup 6 0x4362c2800d00fe04340c385bd09b6161403f8065023a34c4b6082ff030a545c986932885ff2fbc5f88ea72946480a08ec0b502b60ecc99a929b06f20dcc08e4187821a0b4403282cd1ef6110c03593d909b6440c1128e8a821b128c2fe81bd065a02644a584db021a33745a48b4b052a480c80894a3112633a44378186821b252c26d806502b654d499a8b61240502664a58d1e806f00dc067810d0132090e26e8326813328442ac858505fe0262086c037009e033c13a8243059211fc07a810d061d090e121830fae62156204cc2d1088606f49ec83f6806f033c0068065006e028426e8098806f0034032807f01560b44319851d006e171c360830d128e0bfc17490a51206243c0be8185055e0fdc1f8853e861b18cc3e942ff84061564121c1bd096900de01b81eb85d207ac12187ee85d304bc0a2853e8487458c3f185852a2e07e61f0857d0a7d07ae1c39328838301942d581b9121a06140f540db8786000c16691aa806f0194319800d00fe02ac2c2851d01b61b040e0855926e2145401b82e8838318cc36083c3037a179433d84b881b70034032807f0156161428e80db0ab2056c9b8953507664cd428b851509a2480c2d586ef0381036e168863300ca0f0c0358003088606f416684b30aea3214494892d2e16090c41440cf819e036ca3a80db019e00340fc85c905c907e600685c5076e5cdc7a1893b0c95036e0fc82ad01b6033a16ac5fd2385036e06d81538fda026c119887481b714740068855013605640b884db20ae036c06993331e86011c1c0802909ce091c90b815305aa419c834827725760d848b0894c85ab026c0238585001a128c2f996f50efe129431e863b00da1fbc3f891631116434c73a95551ed50ab6006831e819f033c0fcc00d03f1033e0068d15019e0b5415642d7894a408a16ac00d058330b415e8c3125210af6b608f4c855b033c00682298b8a07fa067c00d019e07e626e8f4a819f033c0068d14819f003406781f91ea2171c61685fd2e1a2f5c739866f0b86136c1c2870883f300342c280cf03f205142c2800d185a08a462285c309b61b7cb6094a31ed508a692b822883f3125c2fe970d078a080c2ac81c70cde171c1db40cf819e00340fc84db2d820ab4a518f51185a17f4b868bd71cb2480c2728e72855b3dac73885fd2e1907e60678585001a051461684db2d8207e42528515275e4dc46228249a4ae3d0a0fccc2d1e1e3dac62084e524ae07e47b440cf8b0a00346168485092e0b942fe84e526aa5c341db87e10fce0f141249037084e418c06742a79e862504397814d068a161c311427580ca147413a419b894a066c26242a58d6a17c42d69461038215e42c885851fad0a2609e90d704df063c3f3881927f904ce0998f768327056c99a819281d7058c9b780eb017a3be2075c0eb2b1509362de962709be133caca42259f4231bc7f541e183c212da0c9c2a9016a4dc4aec953502b60ecc249851705ae04741458379205d04462c8858508e502ee17580f308c9006e1549276801b003400d807f00df029c13496d5008e0a9c87883930e65006e2e385c9096a0cdc2fe82110036147417b828504d2044433783850ab254bc5d7948d04de2e74a8582d506320dea00dc5c7064e0cdc2e484b50c660a9c9fa85c90c32006c35e8269145d006e134824d0222006c05d812b027a050c2ac952f0e86110403783fa8177044412680bb0fd21f842b394572b5e0a8c390834f063215640378d07079502ee86b805505461564a97833e8037170c13482f7050a044412680bb0036049c0a193390e86156205dc7e90ace515c15183190ab2237426b90cc8037435c02a82a30ab254bc46e84d70bd1003605d800d00360894088824d00fe18cc0c98585028a03b479196c12d4200949a787e7206e14a4291872109fa12542528fdd0d660f3a0c9c07f0c66064a112c00d003602ec03f863301da044412685fd0c6601fc0c9970d1e464d5415083bd0fd21f842b38249014e0bdc14286152d4a172c159861f1d5e3a94336896c83273e5c076c2f7050a0bfc0c940bb81da02ec2e284b483c3009423f934f0fce20643f287fb0b0a0514027849901f246fc9cb81d1044a02b427e960e8177003419d80bb022209349aa87e7206e1f842fe81e10512093428a93710ab20c9c2c290d281770cec05d8111049a4d543f085fd05130c9c124834e81770cec03f8111049a09cc05d81e084e704f42c740bb93a20cfc9aa87e7206e20643f287fb004a02ec19341e1822209342fe83cb2e1a0c9a0efd34f272e05963f287e709fa04de3fd8819206e02ea076c01b066d033e9b890d30ab102ee2c280f922e646fc0e88559015a583a006c00d017618cc0e540bb801a18dc31984a300fe0444126801b001a02ec03280cf0a1e03b4a6d9139016a057482e965d043a52f452092aa81db033c053802500ca464c2e580ed0b72387c5ce90d5005230447228f7701f204ca067c4dd014e01948c994612e7606e448584eb09de13c448680cf0b421bf205dc633001a006c0e58f22801b006c00685c5066d024e0998558801b0444126800d027a014626e833e801b0444251824d0036003426e811101260cdc26b82730552009417b82850c66014425a87e90bfa0a842b3861f0c4619b439080bb2bd246a490182a5076a31641448369210903b615483b3221a))))) (q (q (q (ReplayFast.packedGroup 6 0x3b84061801110aa01fca6287ed051e049c00990111132455481b92611d7237cc76e8ecf10360814772401180ca004c00885c900fe012c0098e53018a01b2025c01300ca004403f80c300da084428e85c32c4e137c36e84cf004200a4019805300960ecc5d7950b072a5652025c04b19e9014e009807f0786014a061c0c301e251d4009807f018603c442a81591ca6141409394c500da03d42148ece81eb004c03f8ee081e3004c1f440cf8052442a061c01300ca00440068633021e01fc009806d0186394c062ccf70a0a236c09c80550fc2048c77040c380fe004c0368065002208441018a2b0052014e67b804b8a3a128c02588db204a1fbc3f987e3217a437c451805500a6053c76a8009061217f4911406d80fe00340098ec280d304ac09e8de080b301644a1859b285501664a1893f0b3611d201bc0b52e160bd41ba93e8802700dc034801328ea0162000c14101f24c5c00088be80b3004c01b806900ca030c0348855024e01fc03682d1001a18cc03285c70ca6031471280590cda19d4b7a8f37094a009c45f8fd280b3137c2658855024e1fb4147809b019e03c435a88d3285a09f4a62942b00b1031600680690ca6171c42a81270fda0a3c04d806d0b0a031407a80f9062e04b20b4d4c51ef504b62c28e8b1e4a057c7bd9433292e0d0207ac06900da026c3f6828f10aa049c00686531c5603162c284df099e132c168800d00fe18cc0328675019e51b4bab87ef0aca0082036c06900ca01b4061c1db0143026c215406d80d200343298f4b00d221543f6828f001a194c03680f90b8e16142518f511e1217f4153832d02be39aa036c069001a128c70b8e110bfa161416a832d1e86057c6f04013806e01a4006806500260ab42e2833f0b92031419380f90b0a0c5c168833706760f2c33d85d51c3a1562009c03700d20194156801300da076c193406d8b0a01b425184b50bfa06f419685592a820f2a036c00d066e192419d4013806e0ab403485c70026128c19384b50b0a06f42fe832d0ab254241e5406980d201b405084a513a240ca050c06d00ca030c05085c91a16333c6968141004e22fa061c06d0b8a172406182d104be03d409e88bf1f3e3c8433d825705264a3207ac2d1094638047148e27052619ec51f40c3801a3834011813d117e3d32036c06900ca01b406180f501421474b51962709be1b742678169025a34c403280a10b0a128c2fe81bd065a347c67183b32a1608441578baf2b2a4abc1ca416980d203d4061881b1a6201940508ccf045e34d2096c9d1094a5aca07ac06900da030c07a894b13a212947cc8c6d18de2fa207ac94b0a3a137c267812d2d4a38ac108937301ea0082096c5c710360514aba8e2b1f5e509c086c0f9211e55ea061c06d00ca030c050894b1f4238ac0c7974d027a191a061c06d018634b4ba687f11032333c0a0972481e30a94067c94701321dfa061d6c112963e82036c0cf001a30b4034863300da030c25289d1092a5a7c086946501e21afa086c00d1e95030e032806d0142033c0068f4b09ae04342e18c2d1e9e3d44618866f0dbe2374100406d819e003461680690c66147406184a52d4a170c23c89d109be174c4ff8495099e08442fd80210052345410c84a50b0a128c0a2812d004603e49b99397083e4b5c3f087e70912062c8029275103240dc036859b0dfa076429482d30dda0cd2096c00d1c19033e03485c7001a30b403280cf014204b4252881b13a212547aa85fb02d216540fd41699eca38447868671159d04b62e3810d801a383409e8f091ea23d341379354819f01a400680c310363d540678ccb045e346a067c81b1eaa171c78483bd1ea1030e0068d15001a0af2034c06901860ab204cd61505ea01ae1b88361021101a6032806901420ab44a584b480d30034156863300ca01fc055851d00d21b04186834d013208445d7853511ea03e419f4069855a171c0f5851d001a019403f80ab044607842ff8bcf14a209540d04037806e01a4a3a80cf006e01a4035810d0b92019405084dd09b604b42528c6118c65c7a096c3c12e9a5c6c78f410d8b8a00da035c0cf006e01ac03440f58052292a035c00d0c66019408785c505a2128c2df84db01ea19ec0868d0b16ba2d8412b92ad246e528c696818f2e9a01ac99e87f31a3e0a3c446873b293212f469a410dad820f04b7684a51832306c7a340f58b8a34bc79196c105260f04b8b84a528b501a601b80cf01ea5cdc2ac804f094617142e4827500d211f4164867b044101a6b9b8559028e110c168858500d224ec1e540f5806e033c061c5c50b92026619b833b2dda088a01bc0370132054c04c804f006e033c13a80c301ea2154093815902e23a7c0968f7a81eb00dc04c80cf0cea1fb442a809b051e035c9998047005209540b440c385a2161406187ed10aa026c147817101ae4ccc7bd80470052110c12a933b2049030e33a87ed10aa026c1478127266651b401487ef2049026601b80cf00ca0264050894b09ba3e6204cc0f50b8e170c26d80990b0a003403f863300ca084408e82af2a5e237488192cf219a17ec63784a312960cb45a540998b0a0b4404c8f7b088601ac0a393d9021a19ec0618b73044a33b2086ccad1fba32ac9d64099837a026207ac10d09b603d469885cb0db61b34b6083c1094a4ebc27e878c81eb252c68580f51a5d) (q (ReplayFast.packedGroup 6 0xec434381c6840b24b44988b33127108060de832683f7006c02c81bd05ee0194055815b064e16149b885150b5623fc0a2822283d7157443e86e283c30bdc2ac859316a2110c47e41cb8c9e157a0dec4dd00b105864c4855b12c1016600d81bd02c2072cb958058839706f40b08165894e25740304161837a05940de812d037a058426b958d09c6043cb32852b238e1bf44d480f7199e389c6f285791bf506f60b0833e80ff05042c280f9272e107c9b9807f0a061f9c10c8819206e55ec0ec838b0a5106964cc899509de266c4f8921713260c044c64059a66212ac17b885501361fb42f591c5115250bc147942d08125a942b585e70466274480482192806125432786510bda016408f896912ca44a4417891a82cb2744b32416182c212ac4e8914a826f050401181370db105860b08165025a11fc00084b2832716b43529008830f15e42c2847082cb058400d816500c2061c0008326830f03e42388585028201bcaae831707a905960b0801b025a059400082890905059617b8065015611c42348585028a4e5c011937302ca070209bc7e5026e1f9a0b0c161094e25740b084a72236058407581612b1a1bf4a3084a72cca064c29585cb048a26a42dc803901c64b1c8854161a182006c0d280f9069e15e40c3941d2a120ac40b041a5a182088c144834e834314ac8a5419389ae170c0c986cb0dae290a0c9c18b004604f445f8c6518ce43320c5cb5d16c243320c3d755079505860b0833a80df110ca90401b80de006c0a7c00d1ea5006e0a7801b030e129c4ae418780de0c7a0b8c00d1a65053e0378f4b00de0c7c037801b0fda215404d800d029e05c426d80d72666011c27392171352061ca51859b2b8e50b4a1581a5161a13bc57b414f801a053c0c3cf5300c3026c253900900c247120a7c4df01361fb41478855024e129446991c5098a17ec2cd866d1eaa3d4430f8133a1da4c9a00dc06f00363452096c4df01e71334b32406fa60e006c111901f001a4b74699406d8e5e1c94118401d827a22fa00dc01d00363d42034c0a72042072a00dc01d00364b7401dc00d1f59007600d801d094e00ec14292dd00d201bc03685c301e630c452140f3830a3d2c45b8e0c80db006c01d801d00d2061409592dd094e0194036958d1eaa1644075969f26b212540dc852b0a5e26ea075d1c7019b14acb32406fa5ba137403685c31e960a14b608f4d18624cc491b406da5ba3d2c2c2812b0a0a096c7844069a5ba0a145eb806d00d2378486b82890fce39c481b91cd239e3d549938e6e80db4b745eb8285094e137426d8e6f075646dc2c296c1092a39c427e8513274a43341508e5880c31a942d6401d8076006c006806f003a006c0068061025a048c07c802321ae0a243f287fb229239dc75480a72325007600d8285001a137426d806d003a31247b390cd29460af200ec5c7014e4034134801d008e03347d4406d80361374006806d1cee0eac7b38f130b0a141412d406d89ba003403280a701da5a7c2e585b901d6061403681b928c23e8c485857909e237ea036c0a7094a130c262856b00da03dcafc804680db0614095806d019e0a8479c40eb801a399c75082a12d825c5c75484fd122900ee00d803b01d64b74079810f1e9503ce142851d2c4e5a8ca6b966481d700ec00d800d01d601be0378f5281d7006c142800d00ca018409180f921ae0a243f487e5104a1fec09680f32d3e0b5c7b680eb018903ce26b8285039616f46248f131eda1b7c15080f3094a165438995051e8504b6b5280ed1ecd048e0068e2c80c3006c006851d0b0a0514b6096a501da3c4c7b682a110360184917410f8a1e5992067d09100a9031672481331e7900ee00d80c50076033a07ac4fd2e2d00ee96e84dd0b8e3d2c2e18285016a16140a292571e8645ec0ad8ded208a1bcc62189c900762c62067c0c50036129c14280b525ba137426d80f51e1a30f49aa92e5236e1f847b08495200a535c06792d881eb006c96e80b500ca16140a292572d823d0c0ad937901e2172cb4f97630e0616d416b89c91ed103c62de811c818b006c00680c5050a13742e180f118923d9c6f68585028a0922078c5c70b86029c13480472daa033406b8cb104710316142801b001a13740628f131ece0a842c2814524ae5c5cafa8f42818b137405380ed0566172a05dc14509825b0499390d30461006e00d84b480ff14740f0401b80fe0c7c00d80bb067e435c3f287fb06761f0c1e540bb803602ea061c3390ab102ee06180530bfe183c19c85590b120a8c24087e90fca1f9c41287fb10320cfc19380f92e4a4d6405d40c38026156419c8052803712d400d807f863e3944029406d830a109440a826a80370c7c121806d050a051400d935500aa09b414782a323d24c042ac8217076a48da00dc06d050a1f8480080650c1e0b6c00985592b72064c154801b042e4c041d293ef0af648da036c00d057e01b426e843480db4d543f388190fd220943f082a1018200340328585028a48bc92b87250e561564036819307d501b60a29001004a06149f78bad03aa113c1134053801a0d42009c1430023161492b400d80260044032800d00b6013c201401180fe004c032800d00b64d14036400d802601fc008800d05721fb44e2404b8b8e0282006c00d00220ac43f680f0801b030c078851d00fe00340098ec32d4a) (ReplayFast.packedGroup 6 0x347168029001a04d40bc80590036019407c81e300d623a426f84cb132a13ac4cb84bf034901ae2528d6d08f2274426f84cb0ad215842cd806b0edd078e01482008173542405c41ab9fb20a6c6a240b98052007c05c820300b2006c006851505ee019416b847909be0ecc26784cb070204940d882f52a165a9440d86551f36078c69991651f5902e610180b900ca00a400d82f70132585428a801f00b2003416b96272d4611e426f83b32a161b7426784cb2dfa049440d81b10356176c85d87470caa469c3b785f9097e26240f1c59b1f6102e60f18f830172497a101d5090052007c00d81bd040300347d180011f35071e0239461242e23c427788f6837f15e42c28fd4837b00347208e4d19b2392414d862e803f016400f817510a9007e26e801e811735242bc8a310b4212fc6aa868b1465007e014801b001a007c21f81bd037e022c72641bf805200347d6800d005206f404380f9003e10fc02c801b00ca06fa0dec01f00b200a400d82f70a7206f429c81630a1e5984252859505ae190488a820b099616dc52a41bd96da01944fa910c803f00a40068fad00b200a400d800d003e06f45e48bcb1bd6336409593910fc2341c7568e48837b0164014806501f2071c2528509036e080486b80230fca1fec8a4800d037908060328059094a14240db80290315071e0068029038a0a247d141c5801a021c07c8cef05c23522045cdeb19b2061409593910fce206404541bf81b6129428481b70316435c3f38819039e06140decbf31d59062e006811796ee3ab206dc087017a073c40a88130fc61b646778d071a9102f60c2818f1d51021e09e812919dd007e02c802900360034b30850f02c6007c07c8087089614e46aa8cbb0512435c0118fe70fca12942ca82d70c821fec105871109961b7c09e80c709ce02b4885401f82c659840328bcb221a0ecc9b7801f017202f477c81bf086e4472043c0590052006c03280f9010e04f4055c02902e1021e0b182f711fa264cb14803d0132042417e83a1097e02aa031c1470b0a03e4037405980a600a6014808700c6016400d82f70316045c26e80db0bda215404d85eb01ae1bf447784fb12c9064e0369562831700a4043806300b2006c17b84dd239a17b423a818b25a205f466d96650c1e064c8e389f90dfa13d44fe4193894e12fc2a6854f13ee1984277908b13f9062e17b91cd08ea17b42539021098650bcb3289650a9a13bc4af4117a39a11d206dc6a50b360712055c9fd09ea27e2014c06302ca006c17b808700520b3415d806300b2137426d80ab01b6351c0c98fd281b73ddc2538f950b0a051c92b81c701b62da45b591b7022e1252055c01b00b2021c26e80ab03163e62055c18f0af2006c02c808709ba06f444f85071d0a006c043805900c613740de889f09b6318c63091b7094e02ac8e3971324860efc38997010e3d02ae00d80870052016403184dd037a227c0c7857928c20bdc16682bb00ca172cb3291030d9a16e46958117173a050c66180aa837b3dd4b608d1e8053018c0b28029010e016400d84dd1f323e840c5c23f0c5e34c2014c059010e018c25381fb010e018c02c801b09ba136cb32821109fa00a40c586912e2d062e0e38519031500a62e182f7037a00a4b6782991a4106f66488c8f1a86535c0de40298af2063c0148e85037a141c69040298a3228ac01492d90fde1f8c0c5967b1ee907ee158821122ce452c0ac8df083c3061429e4161a84e5cb47bb40db85ee110c397814713aa277c59989d8810f0164b9880db0b0a147403180590036019404381452d8205840f08fa1239a07ec0c284251f5e20542c541fb97de2fc4b3288e109fa399414993a483c30a6c0c9cff92e2d021e02c806301b6147400d81931a62021c0e386a10b7a206c0f08b4926ad021e0e391cd010e07860c280f11a69021e5a48b4b19d633c434388e108961c940438cdc838f1614671812f2a2e21ec6838d2c832701940b0d2d102c2064a0e0c60f21b60cf447040f1825e1ba443e858a81b7016426e8f9900c6006c02c84dd01b603c40de91cd1d0a07042c88f9c8383061409593910fce3e7440c917e837b3a14095939122a21f820c9c4a70326130a078c4dd1a55036e26d84dd05ee019405a815b266a03c49bc870301b64b440b0c15b266a03c405a93790e06136c25384e304065a7c2e586cd221616d48f98039135212fc42240dbaa6a056c05a84a7098640242b586a5213216b4910912d25ca425c0b08c9c815726e427880ce80c706f402c801b00c6071c05583270b0a12d42ac84430532227c39781e10382036c99881eb07ae15ec1f09713080e1a1c04341c1838212ac998914b09fa44f444188850ace437c412881d0dc60f5c2bd83e12e26107420341e18ab2227c14c919b0476036e03281b90b56288c1ea40ab8b26156400d82f700ca02ac0be800301b607842e388f9030a0f4c1fb853f0642101a0e3c0592e62006c03181bd00b20c9c0e38223079655d48e441c785ee0194157910306322382031c059037a006c17b8065038e056403181fb0ab24b4422185ab030e0f3428c874d064e051c4fc8a0722ba1cbc4dd818f096507ee02c9731038f016400d81fb0402161425a85590006110c17b806501561cbc10282cd0ab2227c2e38211173a0884b858225038e1a1c19b422584ba1554b84422188d2))) (q (ReplayFast.packedGroup 6 0x180c08d84a7092a145c287801b1276137a00dc001003e180c08d84a7092a143c28b92d3046e137c2e494b30036171405a85bf06be0dac51c85d72ec628bc5b796c1193d007e00085c50c06046c25384950a1e08dc2e494b300360d7c1b58a392e2a324a00dc6030236129c11b83572df1000600d802900b2007c01b809900720034000804b1f5a129442a812701360bdc03780f7238a1314023859b154501be2c2806e809700347cd400180b200dc014809b0036007c04c80010072110c0068065037202f404581bf121a24242d687c512261cbc7cd4001803602e404c8059006e007c17b885502b2000416b809b0fda215402580a106b611e4ae3881b050211d44a64001813200a400680bb1fb239340008fe281770264014801b001a02ec720889f1c9102ee04c81e28173007c00680291ef9026601b80590136464c00d802900b2007c01b96e7013621540b9803908860bdc0068065037202f448480b9069215e447580f91c9100e60068f7c806f007c014801b001a00dc01c80990d2202ec0688fd91d6216140c28425102a1b8a068c01b001a00a400f80370072026434880bb19b601543f388190442003437192571d4102ee7c291c91d0102660068d531a8a33bc693858503d500e626e8039006e007c02c802900360bdc006806502ee0264b3880bb0886034406b8e4d1d6203e40c2898b16a2264a06bc01b0052016400f803700720264348800d2ce205dc320872100aa1fa42b3957d28c903462ca8509094a35b40748560817738847408f7b015703e436c80230fca1fec8a440998b2a14242529115031500e601b801f0052006c04584dd0071022e0068f7b1d6207847f14039806e007c014801b001a00e42bc8f771c92110c07c80da807b00340e28cd8806f007c02c80290036003401b803d094a14540458099016a02ac3488abd01763f646598f7b0b0a509c3f487e710ae206410f90af1fda060c2cd94cb0ac20efc26584e71456085c4ff40bb801a02ac34880550fd21f9c2b38857103240dc05d844301a2060c11081d481a31454252800d2996445c19e83a522120fbc3978fdb077e166c2b084cb09ce48e451540bb894a00347c2858501760b5c336949a8157354c6a28d270b0a1cbc14c81470a52051c2218883110a215c40e83ef03664f7a04cc0990d2202ac7ec8e4d1ef61614a13908f286502ae54d81810a7601543f487e710ae2064055844301a216442c28fdb1c8203e44c78993039e206c5438183266e44b2068c443153650cc8578e4103061cbcaa880d081573e14710858522ca03e411889968133354c6a28d2700c63362045c059007a019404c815d0115026600d801f001a00a402c803d01321a4416b85950a2a1294b3880ab1c9a32cc7bd80f90046110c02b87e71032073c0c194130ac21c5c2db89fe8157003400f80290036016401e80992ce21a4416b85fb00aa1fa42b3925d28c9026625285150b2a445408b403d803e00a400d800d013200f43488abd0156035c7ec862f1fc5035e00681bf00aa1f9c40c9037215e063c8698fd4815700340b08f84807b354c01e8d44813300dc00f8065013202d40ae91391292037452080ef06aa08ac02240998052003404c8d531c9a3f8c07c8579044d026600f80290036003401c85791c923ddc6a48ca7194a03e409f86d90046110c3f287e70ff620640e7818309ae031406390cd0b8602b408a4039803e00a400d800d01561a44b38822500aa03e43f38e211c9220641924037803e00a400d800d01ee00dc28e85850072026406b8d531ef63b543488db1284d035e05a85850a3a03dc07e8691157a033c0c180d7225903f62c28d27028e01ba04cc01f0052006c0068099007a354a04cc5850a3a007c014801b001a1a44a13862f0fce3ddc40c8443157a076201ecd27113e352201cc5850a3a007c02c802900360bdc0328099069218e40c0803901fa00f410140fd91fe23f42cd85ec8073147400681bd00023ddc0318fe2806f03dc00f80590052006c17b800d00ca00e405a80fd020a047464b8d45193206ac7c28abd088601543f3881903b2073c0df8183006e532c1dc837b0426090466f8f6e823b05744a4808ba66a087201cc01f00b200a400d82f7001a019404c83490072325c0d58f8503022a6c22181a511fa0b3401e82030b8e170c23c89ff208a15ac579403980b2143c08e803921d2022c2528595222a3ab2045c05900360bdc00f834901ee00a4006806505f6022c113856b0af23ddc22180c50b8e41ac8228af2844f007c014801b0d2208960069671019e01540c787e71c923ddc40c9432811700346a98d271a92110c0c7808a823b016400f80290036003408e91930af20bdc1a48f771fc6110c14c892d059a0844835853512be0e842768964823b01648c9801f00b200a400d800d00ca0bec05c818f1c923ddc6a48fe30886543484785f481730bdc48685a10bda5d7200fc0b92e62003400d8029003e04747cd81711d1a00342828fad05365c5a110c5851f35082e105812f028a33ba105d63f1a8908160a280ce84070bf425f89f913c60be44e3411d8172056c05a802900360bdc03283b328ba080c846811c840710dcb0f837505e9080605a815b26f24cd41d9811d28ba1b3410b908d086e5b2a0d2c8fb13aa273c01e82f9138102e600f80b9034a531402c41a58052) (q (ReplayFast.packedGroup 6 0x234201cc037005a00041328483014600e429f8bff0a1a1a0c2c18e5100e60b0c58185588073028c303922b08b2143434187250b06394403982c30ab20a7cab69172806f4304016c02d1f4200e40008061005a00e401b84a71a6200047a8806f232208d47cc96c31c5500de2538037000100e625a802d805a00e4000806100cd00e6016800100ce129c01e802d00723d34000806b00dd00e60168039094e0004028806fa3220294b52969f0b9604048d68047006609dc24a83912be65cfa028c02d007a014401c806b8002129c8c882350259014601e802d00720004052800123663d542539191098a19b47a587251412220c2b386252d9e0a8461880871e1100f6000803d00c234b4028856d0a3a00f40168001014a4e9c68a806b0e4a28243d4888305320a544468d0b094e1314336942f00de2dc46918087acca07043db406f8dee1e843d3823f03ca430a035c001274e34d2030c0a52041014601e8001094e02948d08d2a807b00b401cc067000100b6000802d0a3a00f4054880b20421aa4253860f05b600e481e915f0b7642c4146403d800227341a7802d0ada00f428e8001014601842d4805100d60cfc08096010ab20a8c728808680d7052c930887b20024aa41e540518a3a16a4000805102021bf4af34051867e01440cf40618d4e0004236856d0a3a028c030806b00de5644043c4ff0a3a1564296916b10f62214800903b00ae0b74002919f07c101be05186a708da0bdc142826925e247dc62388d080d70004030819f067e1ecc0808151249a028c17b8285241604ea030c0a30d4e11b4ac74039a0421aa4253966505b640f4b9f908121420cba016c00100720c9c01e8001139a00b2028c2a3018500b6016805100c20d3c3d9800105ee0a14035855901ca0cec1e582a1257d01ae15192bf07950186030800102ae028ca52831900020bdc14288d080c301843d9850f0002028c17b82851ca21084b4f88d1062603ea030c3190002055c28780a305ee0a1421088d10bce482c55f8120805b00042d286a708da568417b8285014600b201ec001044600e625380378d5202a42624029804602c4089926b0fb10076b6f903922d5006e3928583178d000600680011dc6007400092dd0c1e599400d82370b8a1724014835f06d628e413b8fe9181500a6253823706ae171426693130e3218fa00dc01b003a599426684df09fa183c96e84a7000200dc03085eb10aa026c3f694c5238a415c29d91cd2d02049c26285e7051e011c3358255059e3b6c336856b00523b0c2948bd111063c1486f8ca1060900de00d801d2cca13f430784a70002019401e803700723b6c03588db1dbe1a848e383570ad64e9409381391ca64cd4921406b800233da01cc4fd25ba0a145fd8cf31d963b1c75b8ec90542471c921856b07564e9201bc03d0036007430780010bba172c2da8edb0072129c75c8cf71dc255d40128687276243ec3f482cf0ace19943528036807b00042e38edf00360074b3284cd09be171c2e180011db600e401e866d00321a9467b8ee118063b9446d835d038240d43d48f76807b084430784a706ae1304b77863f2e025a0482090790dbe1ec4145836b04663fa201cc01d25ba000476140379dc249bc7724029832601b4782401f942207ea00dc01b00020034771401ba182006c0b2801c803700340008ee30002006c2e284dd0b8e007c0758e53180a150c26c849b087a0b7c15092bf239e119a00fc4d70b7a171c26e80eb180a150c26c843d05be5c9c36f8a430d8a15640b194408037006c00f801d094e446c96e84dd0002394c7618edd1be6236c95f401f821e007600089c4803700042a18b4f169a33fc253958d09ae1bf468291b70dee447c9ac80010a86129c5a68b4f00ca06e467e8c270aee46ec51b40018002006ca3a803d00a5006e00f8001003a00f400d800d0416014c2e484db005200dc25290e300d6061403780390582109428288152e2e162c1498f4080df00345bd8b77252101ae5f98bf52e3d00a6000803d003e014c00694b3094a00a201ec001007a01662e2808a807b007c000811b094e08dc301801d003601bc2e284db0c7e1d6c28d914a803f137400ec01d007a007c00d8001001a01640bd82cb0fda028202cc01d00024c6c01e8127003e006c0ba814f28ea003423183eb0ab203e40c280b10886073c40a87f92c96016200ec001003600f40bc801f00ca025c2e484d70a5e00742529465036e0064b8f403d80024b2c00d801f001a026405c800100ca137c2e285c9099600f487186fd1c5a021c07c806b0177266c277899481730034050c463086a1a741f54087810e427a04cc0970002172401e86410c56519201ec01f00360076006803d003a3e8a04bc053003f007c00096ff0235022e08d82370c06098c2539681153e1982037c5ad04c5007e000811b094e0684131401b8002007c00d947500a5007e000801b003e1454a3580528073325c64c9290803f007c00d8037801a00a60b88fa32d823e6a00fc001003e137401482d70c4e5192014c01b001a000400f802908c64bec01b803900b3172415f40398ab2008c0ee829d0fd21f9441287fb012d00de2a384e12c6e1d142ab84d725ea4c4a014c55116f62ddc30282d6803f000400d800d003e172426e801d1c9203e4a2380c4803b0034716825f0039007e0b8801b8002) (ReplayFast.packedGroup 6 0x604032841500d710ec011858521ae5b0c9cb87e5084e14143fd8419078901962ac829700a6160402a87e7103227142c29433067d014e029822880c308345154053805e43a42ac8581052e01543f38819138a16143d781830b8a014c51582170f6602d4ac1959480a7014c25680f52065014e2fb971680a302b4889404b8c1e0a1c89982cd076a0ecc8ed403d852a5474993403b82be215201bc12f07f500b60a29270803b0a6c4b5400d88861cbc1f7400ba85620e2000c00b007a00342e280012d120294080833328c2071c37e84fb09e225c2006c00b0b8a00dc00e803d001600b4000800d0b925a24025803b1f35012e01e8001014a002c199942f2d1251842d18245099226a4316862b01ee56c40b78001007a0294016800b0b920074006895301be0d4a01dcf531c5a3c9c10d8fa2806f00dc01e800b0d66000417b8285003a00b400696072c4e23449c281e6806f1724005401d807a00b4000800d003a501c699401d803a14740068001005a00f4052800b2d12171419986fd08f21db469993f924d2017c62a874b03ee18b404e8fb0803b000401e80a5001a0004016804b20b634ca005c02d0076002c000801d2d1a00f200ec00b005a000400691f5007a501c5fe971900a2171c00e8e491bd639047108e0b2dc60eec2b68e4f1c321a2c581401d801a0004016800b007a01445fe85c7013e017c147918f024e5c648fa801d006e014c0308f3d1eee3aa401383450e5e0222030c02d000200343d496e31f61014e016800d1faa3a847c2858d1e7101460058001085a00f2025c02d009500de016814e803b000411e800b805a00347d6801d00160144000802d007a5a24a3080a5001a0194029806b006e39247b68ca7194a040426d80472b6a08d4166838c806f002c029800d000200b401e968928c2014400e806b2d9e029403096e300de04040239217290617cc4d495f3006e15ac6fb81e880c3002c029800d000200b401e968928c2014400e806b2d9e02941048061236a0404381804724da26a4a41856b0b4e037435f812703d200da035c0a51a9233646938d1d1a8a040414c87a9008e355490b85a71351014e00e800b000200b401e968928c20294006806b2dc6014c7248f6d1fce040434580470be61dfa029c001007a0034016805100160074029806b2dc60294032806f0202059c023926d2b6a03742f984c509224b3c1fc83ff0fad00de016800d006e1dfa037ce411c32393c14d87a880d700740058051000200b401e9689014a08240a48061805a048a029c0a52d12352466c8d1d1a8a0404936969504123444b7182950f52355200ec051007a0004b44802d001a00746a98fd92d863f8a00ec03d00a2030426f84cf0dba5a8cb13800b000200b4b449461014a003400e80610b8e5b8c19182cd06c234cc38096cf00a604d40bf89d709de2772030c01d007a014406084df099e1b74b519627001600040169689014a003410491b51a665b3c108802123e6014c09a900700c23f547bb8f6d1fbe1a1c373405387722bc200ec03d00a2030426f84cd0dba11e4b13800b00020294b44802d001a007410496e306461d1c1b08455075e0d6402983ad081a0a3c80387e90ace01847ea8f6d24de3f9a030c02d001a067c95f8ea080a700b40b8401d807a014406084df099e1b74b13800b000202948da80530b4e007426140538b8e000405291b50182137c26786dd2c4e00b435f84c5003b12441089071055e0084b6891f2801700b40068fad00ca0034000802d007a014417b82852b365a24a3080a500161d3c0b581ad248e0404b4f942f034e419c4d4837308ae1db42b58c3523b6125425d809d1aaa3f6c7f38f411efe13fc00e400b80ca0004016803d00a20bdc14280a502d606b492381010016069a028c02d001a1374716802d001a3eb401e802d001a014402980611a660034016831480c300042d1802d2d125184052800d0b8e34ccb678001236a1c0c01693f5001a3ea43e38233023d014e000803d014a168c2648019232200b4006816f0f261afc63a8ab080a300f400085a3005a5a24a3080a5001a0194034959b285e26a407f80511a66014c32b906709d2055c29b82710eda10bc7f392bf1d69014e00096890b460294264801909ba01940154051ad1251842d1959b014a01a4a1789a9099200643369191091e11840b782072b621c8402881a701ce52dc219840b051e189444e903b200e34ca028c0a50b46132400c84dd032100f60168052806f3d9c3458fda805b00b4131802d023600042d3859d046e180c2e284a70c7e5bbc820402d805a000401b968d005a000401b809f2042416c01e97192dfa419c572403d806e00b49b1800080731ddc3824037805a0f94000402d800200b4b4484b50002019c01b89cd000100de0008067006e00e40168bff007a01842ac805108fa0e9c20385830a0a00741764051805a2ffc01e80610ab214b4028872f1ca201ac341858300de009419d406f8e5e0a8c24090e70fce122c81b916a80d70f4417185050fd62ada028c2a307a6394416480511ffa2ada030c001014601ca01ec001005a2ffc303803d0ab2185c1518e510bfe12043f487e70ace40dc030847d074e142c2c1917280c3000430380510e5e0184542844880c345cc2c1830680a311cc34187270c4900f628a84ab033a445c17b8285075e)))) (q (q (ReplayFast.packedGroup 6 0x46541e181c30b2608640f282cd02fa0cac4ea89d900bf03640e6898e807f039401a821907860d6c01f818103ca0b34195403f81ca44fc0f340278386039401a802723724494042853700be00fc8c183c304320d6c07281c3129a00bc038827b00f501c608c827f0041009e26e80e5006a07940138267087607b43fe87e7011d009e10c80e5006a0f0c03882cd260a079419f813f068a009c07c80c90ffa1fec3f3881700ae1a3c2344071878608641ad80e5006a079403881ea83db039401a81ed087501c6012814300e2015a0f6c0f92c0907ae0f283c30386116413383450ae6110c1a48a6e83d30b3c0da41e781ca05ec89241478286051c24141e5878646341488266836b06d404140018002598a0f1c001175507860008d8683bf0004afd41dd80022e7a0ebc001174107560008d7a832b00040ca41cf800236a20e4c0011b19071e0008b8a838b00046b441c1800235920dfc0011ac106f60008d56837300046ad41b7800236f20d9c0011af106b60008d6a835700046b741a7800235d20d2c0011ae506860008da6833f000465e419d800235720ccc001171d064e0008b92832300046c9418f800235620c5c0011b2106160008d7e82ff00046bb41778002358a0bac0011acd05ce0008dd482e300046d5416b800237720b4c0011b1d059e0008dce82c300046d6415f800236020aec00104a105660008db682af00046d24155800236220a8c001049d053e0008dd2829b00046dc41498002360a0a0c0011b7d04ee0008dd6827300046ec41378002362a09ac00103ad04c60008d9c825f00046cd412b800235f2094c0011b3d04960008d94824700046ed41218002366208fc001173504760008ba4822f00045c2411580022e62089c0011745043e0008b82820b0a5c2bc83e681fb00e405e40fbaa7a039201cd19501c900a6a968558802710ec00983c4802f1d8401c400f823611fc9aa87e9104a437c2b387e10526012434383d925fa107412b82590c4a003c00b820d091618042ac800729f207c4899802907660f4a07ad217208a0112077c0e5006a469c1238b3e812b03bc2a18095087903be077853f02521162077c09502560fea075c0e5006a07fa074c58501f2009c16240e7815a4dba072c0010391038605c8434800b0c9c0c385f705d2148c43d8885200240ec1119733000a00941f092ed05d500de000811b006d037e0008085005e438401b40dd8f7e429ca3080df09e6154c2a6836d01b9037e27a84f71361037626586f5275d025e14d809681b7031433d867501af033c068c0010b8a36e2067c0011b75031606280cb80023682062cc312a65030ea3e8042817b000401b40b9800202c4319803718c654ca058c0011b69028e147847f05363d1424140a183b6016a04fd47502d102760528332813346a41a586de812f01547fe939c811712ec76b40898d820202043c1311eed01fe012805280cb009415090ac80a70a841be8056806f0724006c0350019004e07c80230b0a0b12006c327001a0c7a008c58501f2008c16283c50282077a006c067001a00dc008815f224900460338037001a0044009806500a6021c2a8807f08c5021e033801100260034032803700a619d42fe85850766021c0a0807f04ba0ca41618295004e0224930852308d213f40d78125015a46fc44d87fe81130a5433a85fd2ea501fe2c2807f272d021e02986750bfa11640a2829b219e0152029c053093101fe27e8136806f0034065800d0022004c0328585006e154423182d907d500de0088013001a019403f86750bfa05e401b8585010e03e4044853f00460a6c8039397083e033c87387e70bee0d0c0c18721103253340ec843f2abd02262c28505272e088a043c6750bfa11641fd829b219e4e4203fc58509320fdc16c854a80cb152424d843d0bfa19d4065854311b6052c4584037828200da029c07f0a95004e008800d1bbe004c032857f16861544270802f00de014c1f5406f828a0a6c02a87e7206e1614a8b4065801a004c0088ddf005e01945158213063207f2032cb4305d20194037820f0b8e09741c4807385360e7a037c2e90b0a01bc1f081f9052a0382037c50500de0b0c14d93a480df088c14a819880cb2d0c2c285750a960fdc10784b7004a0a4c85640138022377c00685490936136401780131ca6014e0fe82131455004e5a1854309b2083c16f802511b604e40708056802308a4006801103da088a008cddf0026004427084632d5e5b0c21c4011801a0adc2e480130b8a4fd46ef805306325abc0aa80110cf64f2416790fb058e5b0c1754053801a014c0f6854280a7004c21e8c0509b2236c0cf96af08cd004e00680132e6e088a009c351001a27142e282b705ce17642e48609005e43a418c88b52d5e00461e585ab229e0cec28280490b0a0a4c9618a8d11be1f843f387db206e190c31a83db21f60ec2006c011001a09e4133400d802600442ac800d00a6161413c854b0aa21164b4d90ed22e5014e2a185490936019421e8899029a40dc21487d50a0a119c89f8e52801b004c0088559138a161413c81470a961544001969b0bfa19d444c90ef22aa40dc234800d0aba0e94939853e80270044b908222802315642c080530ab2004c20a8011092d004e348855900aa1fa42b3806500de004c2bf406fad3612d2032c5492d36126a029c04f00a6) (q (ReplayFast.packedGroup 6 0x39480f8013051e026c0c8858523863d0c01d969d035a03a40dc403f81ca21540938013051e404444b88990ff63fdc81b921b024206fc87994c51eed00e602d872f0a5249842b58bc502a900a60728855024e004c1478615009e4fe4a03968d28ce5adcb52805b2dc6021c3978bd10a0a13fc0d2402783b602e2009c7ed01c900460c2921b02ad003e24a91c10c2648da003d6bf29d10016099954c800703940028007000600442b880e50022003c08d801308ba126414d862f2e0e1192009c1c304e60044007811b01ca009c3f3881901f2004c0c181af030e0742009d53901c90046007811b0026004408d802908ba0fec03784988053070c027809501ca046c07c8023004e1f943fd914907ee0f4c14d858520520812013c0e500ae4dcc05140138aea1104055857a8023039408d865b0386013c04a802700aa1f943fd833f01f2008c8a483ca801f039401a8485001e004c243865b01d5003e07280350876046c24b84851bbe12bc8e98011090d000e01480bd001e001c00280e50006156426b8039027a00fa01cc039000e012c05e84d7001e00a4072800500061564028803f888200fa028c4d70006156407c802300a21f943fd80e7018d014607280030ab21b642ba803e809702f426b8029001e039401a80030ab2121401fd65d0a1e0ecc88691a9142601e488f400f8386001c0278005012a003c01cc0bd01ca001401484d71bbe00bc00185590e8a17242f7831926260adc1da84128053001400381270006156405e81630a66003c29b80e5006a00bc0e185c90b8a03d401484ad28c226a4b0a901500ee2a0415b8b0f03ea4a0c1fa87d0805314bc819400f81ca00d425a831f053601543f487e50ace1fec808846307060faa003c0e50006156400380bd2a7e088a003c0390445001607280030ab200a4a9680e500061564007802902362d0c16184dd090616142a5803504ce00fca9c8183000a44bc003853f01e21432002c1c300061564007802901ca00bc5a1825d09ba43a4002804b26e1001e0729539030600bc177811b09ba000c2ac8b430a9643a426d825d236e120c01a8267018244bcb3388110a7e0ba433682652a2e095c441887b110a159c86f882520022074312830b000e48ec0e884170dd5012e07282ef023600d40e180050da2012a01fc02901ca00d408d8b4304ce152c14a952d0585003e072802f21d2000c2ac800f051e137426d80bd05de3fd41da93ff0131009e25a829b01d5003e01384dd017a136c26e80e5005e43a42c281870222158c3b091b7001e2084866400f81ca00d425782ef0cce1a7c0074027804e00a626e80bc804f0394001855909ba009c897803f2a5a00a201fc5630af614146924029804e070c07284db095e00bc8748029246e144c3b38477007e0d8c86c805100ea22e2028c3652ad500fe07282ef01ca00bc87492370ece136c8db82f3095e19ac0f985cf2142092c1ef402981ca00bc87484db236e009c1798217004202cca9c802925ee0bc42e880ef04a500a6001855901ca00bc874811b03861374013912f0da6085c01080d52a72060c0568a6909b646dc01a90d905de4a8c04c83fd07e600a4b33866d001e344c69283e107ee122c97e400f890e0b24007847c8053039401a85b303ea1bf43b583a305c611cc24e83d104aa200a013c1c301ca1374257804f005e43a40018559004e00140ad80b5145654d49bc802927fe476410a9236805300bc515808305065172013c00300520392001c02701ca00d401f805f1bbe03ec02880630006171c26e8223028601ac18c807b07ce126423180970e4e01c203dc59100e340b4044406b838603949ff8ddf239e229a031c5c900bd01462e480fb01ca00d41338143005e125c26e843b004603e42fa87e50ff60144063405f81ca00d4172805f0586050c15a826d09ba40b4163810505d5017e07281c30b5d00fe0728027007e017c164806301be0b0a031c0e5006a0b9414b862f05d6065c8e483e080bf00fc1e181c3006f03940178211004202dc0698a2b21d200dc89280bd095e229c9ff953905de4a8c4d7839b09aa4eba01fc0e5005e00fc87080bc807f009c01f80e5006a021402f85c90006125c151826680bf0394042805f08b2039401a8267090600dc031854a80bf0f0c0e180e5010a060401a805f00d6121a02fc0e5010a051c013803f00ae1f9c81b805f01ca02142e3803701ca00d40e188a701c22294044405f81ca02140a380570fd2437c22183c303860604013803f00e2039402f89d480af015ca13802308b901c6072802f017a11e4179821102064584951405f895a00bc01a805f008a2f040da88cc80bf12b412a8397060607a4237403f85920b1c072803505ca02f408d8063096d009e013805f038600fc2d580bd0236039401a8219078646540a381e5059a06040c389d880bf00fc0e180e5017a046c6ef803504320f0c26d9195059a4ffc1778ff501320efc002403f81ca02f48ca80bd0386017c2d9876101ca01c401f87c110d500fe08d821901ca00d41e182cd03ca00bc0e1803f032e05f419580d925620112038c7610f9621aa02fc0bd01ca00bc17981c3006a0f0c02f846f119a108a02fc1c301ca02f408d803504320f0c038874f0e9a1d6c5d48479171a46542c981e5059a05f41e389d500be0f22038c1c301ca046c01a803f032e) (ReplayFast.packedGroup 6 0x73c149812e80170a6c1508190801300240148049010500260048063029203940078009094a002c262400f833a039401480090016137c26586dd094a13042cd800f13a2589c04d819f014e00542b593730fce40dc294872110321f943fd93970a0a008c29d80f9237e125420f81d903a202bc1a186e5087e0dfc1ee942b0306106c2b48195101e21041a382192d3e18a4949931f0819002e005823700ce0022005c00f0012018c072800b0d761a9400c8177037a07040dc8175002a0014039819e8033039400586a50012166c35d8777001e12940318029005647140cf93730fd2159c010801926e61f9c81b88190fca1fec2c280f92d4a4e5c29480c903b20864a39401981ca00242cd84a5238a067c011802b0d4a1aec00c866d001e018c0128077038e05c41cf80532d9e064492d8211175e132c38185351351009614d88b109165c5a010c1c9030a01340b4401581ca049c0a28014801706740728019001e002401484792d4627fc00589d1094a029c25f81cb0d7d002e0048063001e00a40a496a5001608b4b6a400b81f2039400489d1094a018c015800f0dfa006401496a308f227fc26184950bf6137c26790992d4a589c067866d0a7600840188033004a00ec0cf8013203e500c147942d00da002a01dc0190cda018c02788b1030205e4147942506f606c496640258012018c0728855033e22c414783930a6a02ea00ec50502fd003e072800910360074007819f004a0024072802b094a018c2e385c502da04bc0e48123039e04342be401d804a003c0cf80e50056177400484a50a7600742e3881b02da00ec260856b26e64e5c3f487e70a0a159c81b932700e23d540ea829320220b5c307816a80771774072866d0d4200ec8b281ef02e100ee0388f5500ae05aa00ec00f033e009400485dd01ca1294031816d00ea00740c2400f8012018c07280390bd6003c0b480050391003e009828f01ca002425296f50d72006433691c50b3615ac04d85eb0072009401580630052274401f84952c4e003c0238281007603dc126942b0306074c40a916328da14a40918729013d00960048063037a039425285c7103617140b6818f038a07040dc802500b600f2004c0290012020c0148009023e045407284792d4603cc36f4009801201260728029025900260ac819d00125b0c0cf8039019d002600481b680570394093814b002b21540cf4009800a067c004814b033900260728005033e01242fe849f0052137c36e9261091a220c43f8009002a06742b387fb00be46fc02681490056032a026c29b202100968b2801d037900362b5800d0985001e0128006805300a402680e5238e0334072404d829a01340728029094e135c29584950c1a01a2026c02901ca129c261804d01ca00a435289d30282021c0ac86f701ca006401484a70aee06740c980a512ba147c0a4819f027a2812034c60b03bd01360728029094e1302014c1b7009a03940a4819d005203440a680cf0b8e01a400285fd024a036c567819e80530674026814901f2021c0ac857928c206dc2ee802927ea067c09e806f00f214cc0459045209226ac2f1899e811701340a481b7010e05642bc819d01f21774014819f027a51849fa806f00f214cc29789a909de0bec0a481590af22c9451b85e30312151452c81ab165e0e74941950f021101e62ee8079132e13bc8228a0480f317740ac80e50b421bf40a086f70eaa19dc50a808b141901be2ee80e500de168429986fd14020502037c5dd134a2c4c82285e1162d015e149962c809b06dc026812500f2177403781930332023c04a904901ca168c04385c904c2135ca309449045a08cc26490cd1352038c35f80570e6e43ac2e08160812b03942d185c9236a011c02184d7208a132486680ff006647cc35f873721d6068a047c0a501c9013603c85dd0a3a070c026806f01ca168c04380cb02b219ec14984e5019e023c085809d0281023e07286af028215dc052862d126101e603c81250b8e053203cc06f0a3a070c026802501960a4cac080d680df0394acd8069011e47bc0cf80a90b46021c0678159036e05340a0806f0aee1bdc3aa8078811f02fc072408781ca12942ca8509222a519400c8eac80ab01549d287e909fe159c0a781732022055a041c0b902cd01ee1b7836306d60ddc1ba80a719ce011a03cd10f02de1184823820714da2cba03bc6bb0d6a068203ac06302ba062c40d813680e304d4090812910363c8a037c161033a31340a0406b89521252033c51d017a12940cc81931e8d018eb44804a80bf2214092903b2901016e8b8819e801f017435a80190b5a016c24993bb001e05ea02dc49511a6144c901400d8ada0034254805b02b1003628e805f095e003202fc05b0ada054202dc51d094a12ac05e404b8096019a02bc5a30d7e091432e404b806a039201cc2b9002500a628e804f0141001600282ab0025001607280c501ca5bc4002867500a2039442a812700260a3c04d804f2022226481b80290072057a013c66f0ce204e2002c1c301ca2154009809b000a02e40c68026800b039442a812700260a3c319809b0bfa185480f804b2022226481b921b000a415c0238159007f026c252819b0be65bd2002c05100260a3c07285fd0096404444b8ff70ff6215409380050a3a1854b52803f103604a47bf90f303890146a6280e48097))) (q (ReplayFast.packedGroup 5 0x1fa43f38567206e006c20280070d3e009200bc4dd01f900060358000800f001c00b402f800e0222016c007010100aea9c800080535a0c0004027a1c20002012c86b0001008e25780008043001c20a401f8122000200ec02f000100660468000802b01f40004013810a0002008c4a90001003600084a9005e517c048804301860032007d02d0001003600080071bbe00bc0d4809106ce0ddc0209015045a29a429a400ba3a20002004d3870001001e01a8000800b4c14000c00501a20002002c005000e1774000805901ca000411b84a7098a02942df800909b6098c30185ad15261d6c0ef4007836e000401c819f0c66001400580b900ce17240928149000e0562005c00b00c618cc2ee80010072067c0728009019619ec04e80a50202172437e8141235a011ca30812501ba26a401992bb052612ec5aa862d1dae28f2005c5dd01ca000400486b3013a040437e81410cee0372000c00909ba0004058400589ba0022000c0050bba0024000819f01ca501c80f80cf00a2026c42a801302a64ccc2e59411024e0a3c82b926d09b6139c02392172ec626a41b0839b2e86129c0b29009229614ec33684fd00da2f42002c0cf0002067c002800b036e17ac072400b80160394000819f000a0024a0380c1026e04ec2c284a7001a069c007805d03c60394262866d1605003e07280010136067a006c0e50002067cb62800880170394000819f000a0024005813b1e46129c00f400b81ca00142e385eb02610006072800f001204040059247019e02a4031851d020e4b74006959b28c2172cb4f86fd0d9a26a461a973f0002125401384bb08bd003e067814901ca002c96e851d01da003a000c00100ca06ca007c14501ca029c0db814d03de01fc0a081250d7609a403d9685008d002e067800b0a3a002400787250b0600540c288db24de226481b80110a51005603180cb05361ea40ac400f82820394004800b0a3a003c0878185022e236c00a8075239a05a41cf84e503c200b4b6b812a802b003c0aa856d02aa13fc46d80090a3a4e94008c1e1040200b2007c00901ca018c08080a52dc6169c0239461209226a2005c015028a070c00480e5001e30b40e781c70322002c9aa87e7206e136cb8b80190021003e00a81c300120084011800f1ef65c5c100801c8047002426d8585028a039414d94272e2e1fa427e85672cca013402a8113023a5d3a00ac5850012039400a85c709b60084011829b284e5c5c3f4848b09fa159cb32804d244a04ea011c1dd03ae496c7bd40218012136c2c2814501ca0a5c92b862f2e2e07740eb814f003313f4ba74015828a073c0e38c2d0012136c92d8248801f) (q (ReplayFast.packedGroup 3 0x2f2000c00d00960004015801f0011000600680010006001c26c8c05001e14ac298802309ae4bfc2d88777005e00b42e392030be61ed416f871f0042006c1da8013002e03dc04940018002002c02580018002001600f802a8003007400280010056004400a80290049000628780010057000c4e2402583760092011c0232375009600e8040804300740214007800e10f200dc01d008900063048000802f000c2a140078096000c00b8543000e0ea426e80bd180a1364200801b05be137400e966d006d006e08d849b003a008412b802b0306200c1ec80611ca5001e26e80bd0236126c2a184010042236c2e382df2586) (ReplayFast.packedGroup 0 0x400c800500030034000801d004e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41043 : (runProg 6 (evenMask 217) (s41043,get4 s41043 0) p41043).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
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
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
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
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h35 h36 h38 h44 h68 h85 h98 h99 h102 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u68 (R u65 Z65 65) 68) 98)
  have u4 := (R u68 Z141 68)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have u106 := (R (R (R u98 (R (R Z1760 u66 66) u97 97) 98) u100 100) u102 102)
  have u114 := (R (R (R u98 (R (R Z1761 u66 66) u97 97) 98) u100 100) u102 102)
  have u42 := (R u106 Z2117 106)
  have u50 := (R u114 Z2541 114)
  have u122 := (R u121 (R u114 (R u106 Z2980 106) 114) 121)
  have good : Claims4 f s41043 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3420,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z824,Z5169,Z824,Z824⟩,⟨Z1539,(R (R Z6314 u35 35) u99 99),Z1539,Z1539⟩,⟨(R u37 Z2708 37),(R (R Z7206 u35 35) u99 99),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R Z350 u69 69),Z3746,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u85 Z1077 85),Z5461,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u36 (R (R (R Z1841 u4 4) u34 34) u35 35) 36),Z6614,(R u36 (R (R (R Z1841 u4 4) u34 34) u35 35) 36),(R u36 (R (R (R Z1841 u4 4) u34 34) u35 35) 36)⟩,⟨Z2869,Z7351,Z2869,Z2869⟩⟩,⟨⟨(R u68 Z602 68),(R Z4763 u8 8),(R u68 Z602 68),(R u68 Z602 68)⟩,⟨Z1219,Z5737,Z1219,Z1219⟩,⟨(R u37 Z2281 37),Z6943,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R (R Z3101 u108 108) u122 122),Z7483,(R (R Z3101 u108 108) u122 122),(R (R Z3101 u108 108) u122 122)⟩⟩,⟨⟨Z723,(R Z4899 u8 8),Z723,Z723⟩,⟨(R u27 Z1396 27),Z6108,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u44 Z2446 44),Z7071,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3269,Z7719,Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),Z3491,(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97)⟩,⟨Z904,Z5214,Z904,Z904⟩,⟨(R u27 Z1566 27),Z6390,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2777 u38 38),Z7246,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z395,Z3823,Z395,Z395⟩,⟨Z1114,Z5508,Z1114,Z1114⟩,⟨(R u37 Z1973 37),Z6678,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2891,Z7386,Z2891,Z2891⟩⟩,⟨⟨(R Z668 u69 69),(R Z4794 u8 8),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1244,Z5837,Z1244,Z1244⟩,⟨(R (R Z2350 u38 38) u42 42),Z6986,(R (R Z2350 u38 38) u42 42),(R (R Z2350 u38 38) u42 42)⟩,⟨Z3158,(R (R Z7534 u35 35) u99 99),Z3158,Z3158⟩⟩,⟨⟨Z757,Z4953,Z757,Z757⟩,⟨(R u91 Z1430 91),Z6160,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2475,(R (R Z7109 u35 35) u99 99),Z2475,Z2475⟩,⟨Z3285,(R (R Z7788 u35 35) u99 99),Z3285,Z3285⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u66 66) 68) u100 100),Z3566,(R (R u68 (R Z189 u66 66) 68) u100 100),(R (R u68 (R Z189 u66 66) 68) u100 100)⟩,⟨(R u91 Z964 91),Z5337,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1618,Z6476,Z1618,Z1618⟩,⟨Z2817,Z7281,Z2817,Z2817⟩⟩,⟨⟨Z459,Z3880,Z459,Z459⟩,⟨Z1136,Z5578,Z1136,Z1136⟩,⟨(R (R Z2058 u100 100) u102 102),Z6897,(R (R Z2058 u100 100) u102 102),(R (R Z2058 u100 100) u102 102)⟩,⟨Z2908,Z7410,Z2908,Z2908⟩⟩,⟨⟨Z684,(R Z4818 u8 8),Z684,Z684⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z5918 u35 35) u99 99),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2392,Z7015,Z2392,Z2392⟩,⟨Z3199,Z7566,Z3199,Z3199⟩⟩,⟨⟨Z776,Z5073,Z776,Z776⟩,⟨Z1496,Z6210,Z1496,Z1496⟩,⟨(R u114 Z2574 114),Z7146,(R u114 Z2574 114),(R u114 Z2574 114)⟩,⟨Z3304,Z7810,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u102 102),Z3617,(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,⟨(R u68 Z1018 68),Z5412,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨Z1646,(R (R Z6578 u35 35) u99 99),Z1646,Z1646⟩,⟨Z2853,Z7314,Z2853,Z2853⟩⟩,⟨⟨(R u27 Z528 27),Z4363,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨Z1182,Z5656,Z1182,Z1182⟩,⟨(R u44 Z2171 44),Z6921,(R u44 Z2171 44),(R u44 Z2171 44)⟩,⟨(R u57 Z2947 57),(R (R Z7458 u35 35) u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z706,(R Z4852 u8 8),Z706,Z706⟩,⟨(R u91 Z1379 91),(R (R Z6068 u35 35) u99 99),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2430,Z7048,Z2430,Z2430⟩,⟨Z3245,Z7673,Z3245,Z3245⟩⟩,⟨⟨Z808,Z5104,Z808,Z808⟩,⟨Z1515,(R (R Z6260 u35 35) u99 99),Z1515,Z1515⟩,⟨(R u36 Z2655 36),Z7176,(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3372,Z7845,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3445,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z828,Z5177,Z828,Z828⟩,⟨Z1546,Z6326,Z1546,Z1546⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7212,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨Z382,Z3752,Z382,Z382⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5484,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u37 Z1882 37),Z6622,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2873,(R (R Z7366 u35 35) u99 99),Z2873,Z2873⟩⟩,⟨⟨(R Z614 u108 108),(R Z4773 u8 8),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R Z1225 u8 8),Z5748,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u101 Z2304 101),Z6948,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z3112 57),(R (R Z7503 u35 35) u99 99),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z728,(R Z4903 u8 8),Z728,Z728⟩,⟨(R u27 Z1400 27),Z6122,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2450,Z7077,Z2450,Z2450⟩,⟨Z3273,(R (R Z7770 u35 35) u99 99),Z3273,Z3273⟩⟩⟩,⟨⟨⟨Z88,Z3508,Z88,Z88⟩,⟨(R Z909 u50 50),Z5224,(R Z909 u50 50),(R Z909 u50 50)⟩,⟨(R u91 Z1580 91),Z6452,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u114 Z2786 114),(R (R Z7261 u35 35) u99 99),(R u114 Z2786 114),(R u114 Z2786 114)⟩⟩,⟨⟨Z399,Z3837,Z399,Z399⟩,⟨(R u85 Z1123 85),Z5519,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u101 Z1988 101),Z6686,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨Z2895,Z7390,Z2895,Z2895⟩⟩,⟨⟨Z672,(R Z4799 u8 8),Z672,Z672⟩,⟨Z1249,Z5848,Z1249,Z1249⟩,⟨(R (R Z2355 u38 38) u42 42),(R (R Z7001 u35 35) u99 99),(R (R Z2355 u38 38) u42 42),(R (R Z2355 u38 38) u42 42)⟩,⟨Z3174,(R (R Z7538 u35 35) u99 99),Z3174,Z3174⟩⟩,⟨⟨Z761,Z5033,Z761,Z761⟩,⟨(R Z1469 u21 21),Z6170,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R Z2482 u108 108),Z7115,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3291,(R (R Z7792 u35 35) u99 99),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3575,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u91 Z973 91),Z5350,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1623,Z6488,Z1623,Z1623⟩,⟨Z2827,Z7285,Z2827,Z2827⟩⟩,⟨⟨(R Z482 u42 42),Z3885,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1140,Z5587,Z1140,Z1140⟩,⟨(R (R Z2063 u100 100) u102 102),Z6902,(R (R Z2063 u100 100) u102 102),(R (R Z2063 u100 100) u102 102)⟩,⟨(R u57 Z2929 57),Z7430,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z688,(R Z4823 u8 8),Z688,Z688⟩,⟨Z1330,Z6038,Z1330,Z1330⟩,⟨Z2404,Z7029,Z2404,Z2404⟩,⟨(R Z3206 u122 122),(R (R Z7652 u35 35) u99 99),(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨Z790,Z5083,Z790,Z790⟩,⟨Z1503,Z6226,Z1503,Z1503⟩,⟨(R u114 (R u98 Z2586 98) 114),Z7150,(R u114 (R u98 Z2586 98) 114),(R u114 (R u98 Z2586 98) 114)⟩,⟨Z3309,Z7814,Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R Z321 u8 8),Z3658,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u68 Z1027 68),Z5423,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨Z1650,(R (R Z6586 u35 35) u99 99),Z1650,Z1650⟩,⟨Z2857,Z7332,Z2857,Z2857⟩⟩,⟨⟨(R u91 Z548 91),(R Z4733 u8 8),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u85 Z1187 85),Z5662,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R (R Z2221 u99 99) u108 108),Z6927,(R (R Z2221 u99 99) u108 108),(R (R Z2221 u99 99) u108 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7463,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z710,(R Z4858 u8 8),Z710,Z710⟩,⟨(R u91 Z1383 91),Z6082,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2434,Z7052,Z2434,Z2434⟩,⟨Z3252,Z7678,Z3252,Z3252⟩⟩,⟨⟨Z812,Z5116,Z812,Z812⟩,⟨Z1519,Z6276,Z1519,Z1519⟩,⟨(R u36 Z2667 36),Z7182,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3378,Z7849,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3465,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u85 (R u65 Z862 65) 85),Z5189,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1550,Z6346,Z1550,Z1550⟩,⟨(R u101 (R u85 Z2745 85) 101),Z7232,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R u68 Z386 68),Z3763,(R u68 Z386 68),(R u68 Z386 68)⟩,⟨Z1106,Z5491,Z1106,Z1106⟩,⟨(R u101 Z1896 101),Z6656,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2877,Z7371,Z2877,Z2877⟩⟩,⟨⟨Z642,(R Z4781 u8 8),Z642,Z642⟩,⟨Z1232,Z5752,Z1232,Z1232⟩,⟨(R u101 Z2313 101),Z6957,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z3136 121),Z7509,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z739,Z4908,Z739,Z739⟩,⟨(R u91 Z1422 91),(R (R Z6135 u35 35) u99 99),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u44 Z2454 44),Z7081,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3277,(R (R Z7774 u35 35) u99 99),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3531,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z920,Z5261,Z920,Z920⟩,⟨(R u91 Z1590 91),(R (R Z6460 u35 35) u99 99),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2803 u102 102),Z7266,(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨(R u1 Z411 1),Z3861,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u85 Z1127 85),Z5537,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R Z2009 u99 99),Z6696,(R Z2009 u99 99),(R Z2009 u99 99)⟩,⟨Z2900,Z7395,Z2900,Z2900⟩⟩,⟨⟨Z676,(R Z4806 u8 8),Z676,Z676⟩,⟨Z1253,Z5852,Z1253,Z1253⟩,⟨(R u106 Z2367 106),(R (R Z7006 u35 35) u99 99),(R u106 Z2367 106),(R u106 Z2367 106)⟩,⟨Z3180,Z7544,Z3180,Z3180⟩⟩,⟨⟨Z766,Z5051,Z766,Z766⟩,⟨Z1477,Z6186,Z1477,Z1477⟩,⟨(R Z2486 u108 108),Z7124,(R Z2486 u108 108),(R Z2486 u108 108)⟩,⟨Z3296,(R (R Z7796 u35 35) u99 99),Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z3596,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u91 Z982 91),Z5370,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1629,Z6510,Z1629,Z1629⟩,⟨Z2836,Z7296,Z2836,Z2836⟩⟩,⟨⟨Z491,Z3891,Z491,Z491⟩,⟨Z1158,Z5601,Z1158,Z1158⟩,⟨(R u121 Z2102 121),Z6909,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2938 121),Z7438,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z698,(R Z4834 u8 8),Z698,Z698⟩,⟨Z1350,Z6046,Z1350,Z1350⟩,⟨Z2412,Z7033,Z2412,Z2412⟩,⟨Z3211,(R (R Z7657 u35 35) u99 99),Z3211,Z3211⟩⟩,⟨⟨(R Z799 u8 8),Z5089,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1507,Z6238,Z1507,Z1507⟩,⟨Z2633,Z7162,Z2633,Z2633⟩,⟨Z3313,Z7833,Z3313,Z3313⟩⟩⟩,⟨⟨⟨Z326,Z3689,Z326,Z326⟩,⟨Z1033,Z5435,Z1033,Z1033⟩,⟨Z1654,(R (R Z6593 u35 35) u99 99),Z1654,Z1654⟩,⟨Z2861,Z7338,Z2861,Z2861⟩⟩,⟨⟨(R u91 Z557 91),(R Z4743 u8 8),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1193,Z5703,Z1193,Z1193⟩,⟨(R u44 (R u36 Z2232 36) 44),Z6931,(R u44 (R u36 Z2232 36) 44),(R u44 (R u36 Z2232 36) 44)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7467,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z714,(R Z4880 u8 8),Z714,Z714⟩,⟨(R u91 Z1388 91),Z6088,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2438,Z7060,Z2438,Z2438⟩,⟨Z3260,Z7683,Z3260,Z3260⟩⟩,⟨⟨Z816,Z5127,Z816,Z816⟩,⟨Z1526,Z6284,Z1526,Z1526⟩,⟨(R u114 Z2684 114),Z7191,(R u114 Z2684 114),(R u114 Z2684 114)⟩,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3472,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z883,Z5194,Z883,Z883⟩,⟨(R u27 Z1558 27),(R (R Z6366 u35 35) u99 99),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2762,Z7236,Z2762,Z2762⟩⟩,⟨⟨(R u68 Z391 68),Z3814,(R u68 Z391 68),(R u68 Z391 68)⟩,⟨Z1110,Z5504,Z1110,Z1110⟩,⟨(R u37 Z1960 37),Z6668,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2887,Z7375,Z2887,Z2887⟩⟩,⟨⟨Z656,(R Z4785 u8 8),Z656,Z656⟩,⟨Z1237,Z5829,Z1237,Z1237⟩,⟨(R u101 Z2322 101),Z6977,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z3143 121),Z7519,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z752,Z4917,Z752,Z752⟩,⟨(R u91 Z1426 91),Z6146,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2465,Z7090,Z2465,Z2465⟩,⟨Z3281,(R (R Z7784 u35 35) u99 99),Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3550,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z930 u66 66),Z5308,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨(R u91 Z1597 91),Z6464,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2810,Z7270,Z2810,Z2810⟩⟩,⟨⟨(R u65 Z443 65),Z3868,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u85 Z1131 85),Z5568,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R (R Z2035 u8 8) u38 38),Z6710,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨Z2904,(R (R Z7402 u35 35) u99 99),Z2904,Z2904⟩⟩,⟨⟨Z680,(R Z4811 u8 8),Z680,Z680⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5869,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2379 u102 102),Z7011,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3192,Z7555,Z3192,Z3192⟩⟩,⟨⟨Z772,Z5065,Z772,Z772⟩,⟨(R u85 Z1487 85),(R (R Z6198 u35 35) u99 99),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u121 (R u114 Z2523 114) 121),(R (R Z7141 u35 35) u99 99),(R u121 (R u114 Z2523 114) 121),(R u121 (R u114 Z2523 114) 121)⟩,⟨Z3300,Z7806,Z3300,Z3300⟩⟩⟩,⟨⟨⟨Z287,Z3604,Z287,Z287⟩,⟨Z1007,Z5400,Z1007,Z1007⟩,⟨Z1641,Z6526,Z1641,Z1641⟩,⟨Z2842,Z7308,Z2842,Z2842⟩⟩,⟨⟨(R u106 Z501 106),Z4131,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R u85 Z1177 85),Z5634,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u106 Z2150 106),Z6915,(R u106 Z2150 106),(R u106 Z2150 106)⟩,⟨(R u121 Z2942 121),(R (R Z7453 u35 35) u99 99),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z702,(R Z4842 u8 8),Z702,Z702⟩,⟨(R Z1357 u122 122),Z6060,(R Z1357 u122 122),(R Z1357 u122 122)⟩,⟨Z2417,Z7039,Z2417,Z2417⟩,⟨Z3234,Z7662,Z3234,Z3234⟩⟩,⟨⟨(R Z803 u8 8),Z5095,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1511,Z6250,Z1511,Z1511⟩,⟨(R Z2645 u99 99),Z7169,(R Z2645 u99 99),(R Z2645 u99 99)⟩,⟨Z3317,Z7840,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z346,Z3696,Z346,Z346⟩,⟨(R u85 Z1069 85),Z5443,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨Z1658,(R (R Z6600 u35 35) u99 99),Z1658,Z1658⟩,⟨Z2865,(R (R Z7344 u35 35) u99 99),Z2865,Z2865⟩⟩,⟨⟨(R u44 Z578 44),(R Z4751 u8 8),(R u44 Z578 44),(R u44 Z578 44)⟩,⟨Z1206,Z5731,Z1206,Z1206⟩,⟨(R u44 Z2242 44),Z6938,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨Z3074,Z7477,Z3074,Z3074⟩⟩,⟨⟨Z719,(R Z4887 u8 8),Z719,Z719⟩,⟨(R u91 Z1392 91),Z6095,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u44 Z2442 44),Z7066,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3265,(R (R Z7701 u35 35) u99 99),Z3265,Z3265⟩⟩,⟨⟨Z820,Z5141,Z820,Z820⟩,⟨Z1531,Z6294,Z1531,Z1531⟩,⟨(R Z2698 u100 100),Z7198,(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3432,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z825,Z5174,Z825,Z825⟩,⟨Z1540,(R (R Z6316 u35 35) u99 99),Z1540,Z1540⟩,⟨(R u101 Z2729 101),Z7207,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R Z352 u69 69),Z3747,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u85 Z1079 85),Z5462,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R u37 Z1879 37),Z6616,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2870,(R (R Z7362 u35 35) u99 99),Z2870,Z2870⟩⟩,⟨⟨Z603,(R Z4764 u8 8),Z603,Z603⟩,⟨(R Z1222 u8 8),Z5745,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u37 Z2284 37),Z6944,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R (R Z3102 u108 108) u122 122),Z7486,(R (R Z3102 u108 108) u122 122),(R (R Z3102 u108 108) u122 122)⟩⟩,⟨⟨Z724,(R Z4900 u8 8),Z724,Z724⟩,⟨(R u27 Z1397 27),Z6110,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u44 Z2447 44),(R (R Z7073 u35 35) u99 99),(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3270,Z7720,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3493,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z905 u50 50),Z5215,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R u27 Z1570 27),Z6392,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R (R Z2778 u38 38) u50 50),(R (R Z7257 u35 35) u99 99),(R (R Z2778 u38 38) u50 50),(R (R Z2778 u38 38) u50 50)⟩⟩,⟨⟨(R u68 Z396 68),Z3824,(R u68 Z396 68),(R u68 Z396 68)⟩,⟨Z1115,Z5509,Z1115,Z1115⟩,⟨(R u37 Z1974 37),Z6680,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2892,Z7387,Z2892,Z2892⟩⟩,⟨⟨(R Z669 u69 69),(R Z4795 u8 8),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1246,Z5843,Z1246,Z1246⟩,⟨(R (R Z2351 u38 38) u42 42),Z6988,(R (R Z2351 u38 38) u42 42),(R (R Z2351 u38 38) u42 42)⟩,⟨Z3166,(R (R Z7535 u35 35) u99 99),Z3166,Z3166⟩⟩,⟨⟨Z758,Z4962,Z758,Z758⟩,⟨Z1446,Z6162,Z1446,Z1446⟩,⟨Z2476,Z7110,Z2476,Z2476⟩,⟨Z3288,(R (R Z7789 u35 35) u99 99),Z3288,Z3288⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u66 66) 68) u100 100),Z3568,(R (R u68 (R Z190 u66 66) 68) u100 100),(R (R u68 (R Z190 u66 66) 68) u100 100)⟩,⟨(R u91 Z967 91),Z5338,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1620,Z6480,Z1620,Z1620⟩,⟨Z2819,Z7282,Z2819,Z2819⟩⟩,⟨⟨Z471,Z3881,Z471,Z471⟩,⟨Z1137,Z5579,Z1137,Z1137⟩,⟨(R (R Z2059 u100 100) u102 102),Z6898,(R (R Z2059 u100 100) u102 102),(R (R Z2059 u100 100) u102 102)⟩,⟨Z2909,(R (R Z7425 u35 35) u99 99),Z2909,Z2909⟩⟩,⟨⟨Z685,(R Z4819 u8 8),Z685,Z685⟩,⟨Z1307,Z6030,Z1307,Z1307⟩,⟨Z2398,Z7022,Z2398,Z2398⟩,⟨Z3200,(R (R Z7634 u35 35) u99 99),Z3200,Z3200⟩⟩,⟨⟨Z777,Z5074,Z777,Z777⟩,⟨Z1500,Z6214,Z1500,Z1500⟩,⟨(R u114 (R u98 Z2577 98) 114),Z7147,(R u114 (R u98 Z2577 98) 114),(R u114 (R u98 Z2577 98) 114)⟩,⟨Z3305,Z7811,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u102 102),Z3620,(R (R (R Z298 u66 66) u69 69) u102 102),(R (R (R Z298 u66 66) u69 69) u102 102)⟩,⟨(R u68 Z1021 68),Z5414,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨Z1647,(R (R Z6580 u35 35) u99 99),Z1647,Z1647⟩,⟨Z2854,Z7315,Z2854,Z2854⟩⟩,⟨⟨(R u91 Z541 91),Z4463,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1183,Z5659,Z1183,Z1183⟩,⟨(R (R Z2217 u99 99) u108 108),(R (R Z6923 u35 35) u99 99),(R (R Z2217 u99 99) u108 108),(R (R Z2217 u99 99) u108 108)⟩,⟨(R u57 Z2950 57),(R (R Z7459 u35 35) u99 99),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z707,(R Z4855 u8 8),Z707,Z707⟩,⟨(R u91 Z1380 91),Z6070,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2431,Z7049,Z2431,Z2431⟩,⟨Z3246,Z7674,Z3246,Z3246⟩⟩,⟨⟨Z809,Z5108,Z809,Z809⟩,⟨Z1516,Z6262,Z1516,Z1516⟩,⟨(R u36 Z2657 36),Z7177,(R u36 Z2657 36),(R u36 Z2657 36)⟩,⟨Z3373,Z7846,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3446,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z829,Z5184,Z829,Z829⟩,⟨Z1547,Z6334,Z1547,Z1547⟩,⟨(R u101 Z2738 101),Z7213,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z383,Z3754,Z383,Z383⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5487,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u37 Z1885 37),Z6624,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2874,(R (R Z7367 u35 35) u99 99),Z2874,Z2874⟩⟩,⟨⟨Z621,(R Z4776 u8 8),Z621,Z621⟩,⟨(R Z1227 u8 8),Z5749,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u101 Z2307 101),(R (R Z6950 u35 35) u99 99),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z3117 57),Z7504,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z729,Z4904,Z729,Z729⟩,⟨(R u27 Z1403 27),Z6124,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2451,Z7078,Z2451,Z2451⟩,⟨Z3274,(R (R Z7771 u35 35) u99 99),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3510,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z911,Z5231,Z911,Z911⟩,⟨(R u91 Z1584 91),(R (R Z6457 u35 35) u99 99),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u114 Z2790 114),(R (R Z7262 u35 35) u99 99),(R u114 Z2790 114),(R u114 Z2790 114)⟩⟩,⟨⟨Z403,Z3841,Z403,Z403⟩,⟨(R u85 Z1124 85),Z5521,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u101 Z1998 101),Z6690,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2897,Z7391,Z2897,Z2897⟩⟩,⟨⟨Z673,(R Z4800 u8 8),Z673,Z673⟩,⟨Z1250,Z5849,Z1250,Z1250⟩,⟨(R u106 Z2356 106),(R (R Z7003 u35 35) u99 99),(R u106 Z2356 106),(R u106 Z2356 106)⟩,⟨Z3175,Z7540,Z3175,Z3175⟩⟩,⟨⟨Z763,Z5037,Z763,Z763⟩,⟨Z1470,Z6172,Z1470,Z1470⟩,⟨(R Z2483 u108 108),Z7116,(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨Z3292,(R (R Z7793 u35 35) u99 99),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3589,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u91 Z977 91),Z5352,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1626,(R (R Z6497 u35 35) u99 99),Z1626,Z1626⟩,⟨Z2829,Z7289,Z2829,Z2829⟩⟩,⟨⟨(R Z484 u42 42),Z3886,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1141,Z5591,Z1141,Z1141⟩,⟨(R u121 (R u106 Z2093 106) 121),Z6905,(R u121 (R u106 Z2093 106) 121),(R u121 (R u106 Z2093 106) 121)⟩,⟨(R u121 Z2935 121),Z7431,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z689,(R Z4825 u8 8),Z689,Z689⟩,⟨Z1344,Z6040,Z1344,Z1344⟩,⟨Z2406,Z7030,Z2406,Z2406⟩,⟨(R Z3207 u122 122),(R (R Z7654 u35 35) u99 99),(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨Z793,Z5084,Z793,Z793⟩,⟨Z1504,Z6228,Z1504,Z1504⟩,⟨(R (R u114 Z2589 114) u122 122),Z7158,(R (R u114 Z2589 114) u122 122),(R (R u114 Z2589 114) u122 122)⟩,⟨Z3310,Z7815,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R Z322 u8 8),Z3661,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u68 Z1029 68),Z5424,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨Z1651,(R (R Z6588 u35 35) u99 99),Z1651,Z1651⟩,⟨Z2858,(R (R Z7334 u35 35) u99 99),Z2858,Z2858⟩⟩,⟨⟨(R u91 Z550 91),(R Z4734 u8 8),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u85 Z1188 85),Z5683,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u44 (R u36 Z2228 36) 44),Z6928,(R u44 (R u36 Z2228 36) 44),(R u44 (R u36 Z2228 36) 44)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7464,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z711,(R Z4876 u8 8),Z711,Z711⟩,⟨(R u91 Z1384 91),Z6084,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2435,Z7056,Z2435,Z2435⟩,⟨Z3257,Z7679,Z3257,Z3257⟩⟩,⟨⟨Z813,Z5123,Z813,Z813⟩,⟨Z1520,Z6278,Z1520,Z1520⟩,⟨(R u114 Z2674 114),Z7186,(R u114 Z2674 114),(R u114 Z2674 114)⟩,⟨Z3380,Z7851,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3469,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u85 (R u65 Z868 65) 85),Z5190,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1551,Z6354,Z1551,Z1551⟩,⟨(R u101 (R u85 Z2746 85) 101),Z7233,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z387,Z3810,Z387,Z387⟩,⟨Z1107,Z5493,Z1107,Z1107⟩,⟨(R u101 Z1901 101),Z6658,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2878,Z7372,Z2878,Z2878⟩⟩,⟨⟨Z643,(R Z4782 u8 8),Z643,Z643⟩,⟨Z1234,Z5818,Z1234,Z1234⟩,⟨(R u101 Z2316 101),Z6971,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z3137 121),Z7510,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z747,Z4910,Z747,Z747⟩,⟨(R u91 Z1423 91),(R (R Z6136 u35 35) u99 99),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2455,Z7083,Z2455,Z2455⟩,⟨Z3278,(R (R Z7775 u35 35) u99 99),Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3545,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u114 Z922 114),Z5264,(R u114 Z922 114),(R u114 Z922 114)⟩,⟨(R u91 Z1591 91),Z6461,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2806,Z7267,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z434 65),Z3863,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u85 Z1128 85),Z5540,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z2011,Z6702,Z2011,Z2011⟩,⟨Z2901,Z7396,Z2901,Z2901⟩⟩,⟨⟨Z677,(R Z4808 u8 8),Z677,Z677⟩,⟨Z1254,Z5863,Z1254,Z1254⟩,⟨(R u106 Z2368 106),(R (R Z7007 u35 35) u99 99),(R u106 Z2368 106),(R u106 Z2368 106)⟩,⟨Z3181,Z7545,Z3181,Z3181⟩⟩,⟨⟨Z768,Z5052,Z768,Z768⟩,⟨(R u85 Z1481 85),Z6188,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R Z2487 u108 108),(R (R Z7137 u35 35) u99 99),(R Z2487 u108 108),(R Z2487 u108 108)⟩,⟨Z3297,Z7803,Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z3599,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z985,Z5371,Z985,Z985⟩,⟨Z1634,Z6512,Z1634,Z1634⟩,⟨Z2839,(R (R Z7298 u35 35) u99 99),Z2839,Z2839⟩⟩,⟨⟨(R u106 Z492 106),(R Z3995 u8 8),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1167,Z5605,Z1167,Z1167⟩,⟨(R u121 Z2106 121),Z6911,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2939 121),Z7440,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z699,(R Z4835 u8 8),Z699,Z699⟩,⟨Z1354,Z6054,Z1354,Z1354⟩,⟨Z2413,Z7034,Z2413,Z2413⟩,⟨Z3214,(R (R Z7658 u35 35) u99 99),Z3214,Z3214⟩⟩,⟨⟨Z800,Z5090,Z800,Z800⟩,⟨Z1508,Z6240,Z1508,Z1508⟩,⟨(R Z2641 u99 99),Z7164,(R Z2641 u99 99),(R Z2641 u99 99)⟩,⟨Z3314,Z7834,Z3314,Z3314⟩⟩⟩,⟨⟨⟨Z332,Z3690,Z332,Z332⟩,⟨(R u68 Z1034 68),Z5436,(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨Z1655,(R (R Z6594 u35 35) u99 99),Z1655,Z1655⟩,⟨Z2862,Z7339,Z2862,Z2862⟩⟩,⟨⟨(R u91 Z558 91),(R Z4746 u8 8),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1194,Z5725,Z1194,Z1194⟩,⟨(R u44 Z2233 44),Z6934,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7474,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z715,(R Z4882 u8 8),Z715,Z715⟩,⟨(R u91 Z1389 91),Z6090,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2439,Z7063,Z2439,Z2439⟩,⟨Z3262,(R (R Z7697 u35 35) u99 99),Z3262,Z3262⟩⟩,⟨⟨Z817,Z5131,Z817,Z817⟩,⟨Z1528,Z6286,Z1528,Z1528⟩,⟨(R u114 Z2686 114),(R (R Z7193 u35 35) u99 99),(R u114 Z2686 114),(R u114 Z2686 114)⟩,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3473,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z885,Z5197,Z885,Z885⟩,⟨(R u27 Z1559 27),(R (R Z6368 u35 35) u99 99),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2768,(R (R Z7239 u35 35) u99 99),Z2768,Z2768⟩⟩,⟨⟨(R u68 Z392 68),Z3816,(R u68 Z392 68),(R u68 Z392 68)⟩,⟨Z1111,Z5505,Z1111,Z1111⟩,⟨(R u37 Z1961 37),Z6670,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2888,Z7376,Z2888,Z2888⟩⟩,⟨⟨Z660,(R Z4788 u8 8),Z660,Z660⟩,⟨Z1238,Z5832,Z1238,Z1238⟩,⟨Z2325,Z6979,Z2325,Z2325⟩,⟨(R u121 Z3144 121),Z7520,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z753,Z4918,Z753,Z753⟩,⟨(R u91 Z1427 91),Z6148,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2469,Z7092,Z2469,Z2469⟩,⟨Z3282,(R (R Z7785 u35 35) u99 99),Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R u68 Z175 68),Z3551,(R u68 Z175 68),(R u68 Z175 68)⟩,⟨(R u27 Z941 27),Z5314,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u91 Z1598 91),Z6470,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2811,Z7271,Z2811,Z2811⟩⟩,⟨⟨(R u65 Z447 65),Z3874,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1132,Z5569,Z1132,Z1132⟩,⟨Z2045,Z6712,Z2045,Z2045⟩,⟨Z2905,Z7403,Z2905,Z2905⟩⟩,⟨⟨Z681,(R Z4813 u8 8),Z681,Z681⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5870,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2382,Z7012,Z2382,Z2382⟩,⟨Z3193,Z7558,Z3193,Z3193⟩⟩,⟨⟨Z773,Z5066,Z773,Z773⟩,⟨(R u85 Z1488 85),(R (R Z6200 u35 35) u99 99),(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨(R u121 Z2529 121),(R (R Z7142 u35 35) u99 99),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3301,Z7807,Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3613,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R Z1013 u4 4),Z5402,(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨Z1642,(R (R Z6570 u35 35) u99 99),Z1642,Z1642⟩,⟨Z2843,Z7309,Z2843,Z2843⟩⟩,⟨⟨(R u106 Z504 106),Z4181,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u85 Z1178 85),Z5636,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u106 (R u98 Z2152 98) 106),Z6917,(R u106 (R u98 Z2152 98) 106),(R u106 (R u98 Z2152 98) 106)⟩,⟨(R u121 Z2943 121),(R (R Z7455 u35 35) u99 99),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z703,(R Z4845 u8 8),Z703,Z703⟩,⟨(R Z1358 u122 122),(R (R Z6065 u35 35) u99 99),(R Z1358 u122 122),(R Z1358 u122 122)⟩,⟨Z2418,Z7041,Z2418,Z2418⟩,⟨Z3239,Z7663,Z3239,Z3239⟩⟩,⟨⟨Z804,Z5098,Z804,Z804⟩,⟨Z1512,Z6252,Z1512,Z1512⟩,⟨(R Z2646 u99 99),Z7171,(R Z2646 u99 99),(R Z2646 u99 99)⟩,⟨Z3319,Z7842,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R Z347 u69 69),Z3742,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u85 Z1070 85),Z5452,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6606,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2866,Z7347,Z2866,Z2866⟩⟩,⟨⟨(R Z586 u4 4),(R Z4753 u8 8),(R Z586 u4 4),(R Z586 u4 4)⟩,⟨Z1208,Z5734,Z1208,Z1208⟩,⟨(R u44 (R u36 Z2243 36) 44),Z6940,(R u44 (R u36 Z2243 36) 44),(R u44 (R u36 Z2243 36) 44)⟩,⟨Z3096,Z7479,Z3096,Z3096⟩⟩,⟨⟨Z720,(R Z4888 u8 8),Z720,Z720⟩,⟨(R u91 Z1393 91),Z6096,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2443,Z7067,Z2443,Z2443⟩,⟨Z3266,(R (R Z7702 u35 35) u99 99),Z3266,Z3266⟩⟩,⟨⟨Z821,Z5144,Z821,Z821⟩,⟨Z1534,Z6304,Z1534,Z1534⟩,⟨Z2700,Z7199,Z2700,Z2700⟩,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3441,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z826,Z5175,Z826,Z826⟩,⟨Z1541,Z6318,Z1541,Z1541⟩,⟨(R u101 Z2732 101),Z7209,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u68 Z380 68),Z3749,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5463,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u37 Z1880 37),Z6618,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2871,(R (R Z7364 u35 35) u99 99),Z2871,Z2871⟩⟩,⟨⟨(R u68 Z605 68),(R Z4765 u8 8),(R u68 Z605 68),(R u68 Z605 68)⟩,⟨Z1223,Z5746,Z1223,Z1223⟩,⟨(R u37 Z2285 37),Z6945,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R Z3103 u108 108),Z7487,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z726,(R Z4901 u8 8),Z726,Z726⟩,⟨(R u27 Z1398 27),Z6112,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u44 Z2448 44),Z7074,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3271,Z7721,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3495,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z906 u50 50),Z5218,(R Z906 u50 50),(R Z906 u50 50)⟩,⟨(R u27 Z1571 27),Z6394,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R (R Z2779 u38 38) u50 50),(R (R Z7259 u35 35) u99 99),(R (R Z2779 u38 38) u50 50),(R (R Z2779 u38 38) u50 50)⟩⟩,⟨⟨(R u68 Z397 68),Z3830,(R u68 Z397 68),(R u68 Z397 68)⟩,⟨(R Z1117 u21 21),Z5510,(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨(R u101 Z1986 101),Z6682,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2893,Z7388,Z2893,Z2893⟩⟩,⟨⟨(R Z670 u69 69),(R Z4796 u8 8),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1247,Z5844,Z1247,Z1247⟩,⟨(R Z2353 u38 38),Z6989,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3172,(R (R Z7536 u35 35) u99 99),Z3172,Z3172⟩⟩,⟨⟨Z759,Z5029,Z759,Z759⟩,⟨Z1447,Z6164,Z1447,Z1447⟩,⟨Z2477,Z7113,Z2477,Z2477⟩,⟨Z3289,(R (R Z7790 u35 35) u99 99),Z3289,Z3289⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z191 u66 66) 68) u100 100),Z3570,(R (R u68 (R Z191 u66 66) 68) u100 100),(R (R u68 (R Z191 u66 66) 68) u100 100)⟩,⟨(R u91 Z970 91),Z5340,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1621,Z6484,Z1621,Z1621⟩,⟨Z2821,Z7283,Z2821,Z2821⟩⟩,⟨⟨Z480,Z3882,Z480,Z480⟩,⟨Z1138,Z5581,Z1138,Z1138⟩,⟨(R (R Z2060 u100 100) u102 102),Z6899,(R (R Z2060 u100 100) u102 102),(R (R Z2060 u100 100) u102 102)⟩,⟨Z2910,Z7426,Z2910,Z2910⟩⟩,⟨⟨Z686,(R Z4821 u8 8),Z686,Z686⟩,⟨Z1324,Z6032,Z1324,Z1324⟩,⟨Z2401,Z7025,Z2401,Z2401⟩,⟨Z3204,Z7639,Z3204,Z3204⟩⟩,⟨⟨Z787,Z5077,Z787,Z787⟩,⟨Z1501,Z6218,Z1501,Z1501⟩,⟨(R u114 (R u98 Z2579 98) 114),Z7148,(R u114 (R u98 Z2579 98) 114),(R u114 (R u98 Z2579 98) 114)⟩,⟨Z3306,Z7812,Z3306,Z3306⟩⟩⟩,⟨⟨⟨Z300,Z3653,Z300,Z300⟩,⟨Z1022,Z5415,Z1022,Z1022⟩,⟨Z1648,(R (R Z6582 u35 35) u99 99),Z1648,Z1648⟩,⟨Z2855,Z7317,Z2855,Z2855⟩⟩,⟨⟨(R u91 Z544 91),Z4657,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1184,Z5660,Z1184,Z1184⟩,⟨(R Z2219 u108 108),Z6924,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z2953 57),(R (R Z7460 u35 35) u99 99),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z708,(R Z4856 u8 8),Z708,Z708⟩,⟨(R u91 Z1381 91),Z6072,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2432,Z7050,Z2432,Z2432⟩,⟨Z3247,Z7675,Z3247,Z3247⟩⟩,⟨⟨Z810,Z5111,Z810,Z810⟩,⟨Z1517,Z6264,Z1517,Z1517⟩,⟨(R u36 Z2664 36),(R (R Z7179 u35 35) u99 99),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3375,Z7847,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3449,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z830,Z5187,Z830,Z830⟩,⟨Z1548,Z6336,Z1548,Z1548⟩,⟨(R u101 Z2740 101),(R (R Z7229 u35 35) u99 99),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u68 Z384 68),Z3756,(R u68 Z384 68),(R u68 Z384 68)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5489,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R (R u37 Z1888 37) u38 38),Z6628,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2875,(R (R Z7368 u35 35) u99 99),Z2875,Z2875⟩⟩,⟨⟨Z639,(R Z4777 u8 8),Z639,Z639⟩,⟨Z1228,Z5750,Z1228,Z1228⟩,⟨(R u101 Z2310 101),Z6951,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z3118 57),Z7506,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z732,Z4905,Z732,Z732⟩,⟨(R u27 Z1404 27),Z6126,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u44 Z2452 44),Z7079,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3275,(R (R Z7772 u35 35) u99 99),Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3512,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u114 Z913 114),Z5243,(R u114 Z913 114),(R u114 Z913 114)⟩,⟨(R u91 Z1585 91),(R (R Z6458 u35 35) u99 99),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u114 Z2792 114),(R (R Z7263 u35 35) u99 99),(R u114 Z2792 114),(R u114 Z2792 114)⟩⟩,⟨⟨Z406,Z3854,Z406,Z406⟩,⟨(R u85 Z1125 85),Z5529,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u101 Z1999 101),Z6692,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2898,Z7393,Z2898,Z2898⟩⟩,⟨⟨Z674,(R Z4802 u8 8),Z674,Z674⟩,⟨Z1251,Z5850,Z1251,Z1251⟩,⟨(R u106 Z2361 106),(R (R Z7004 u35 35) u99 99),(R u106 Z2361 106),(R u106 Z2361 106)⟩,⟨Z3176,Z7541,Z3176,Z3176⟩⟩,⟨⟨Z764,Z5038,Z764,Z764⟩,⟨(R u85 Z1475 85),Z6174,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R Z2484 u108 108),(R (R Z7119 u35 35) u99 99),(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3293,(R (R Z7794 u35 35) u99 99),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3591,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u91 Z979 91),Z5361,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1627,(R (R Z6498 u35 35) u99 99),Z1627,Z1627⟩,⟨Z2830,Z7290,Z2830,Z2830⟩⟩,⟨⟨(R Z485 u42 42),Z3888,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1147,Z5594,Z1147,Z1147⟩,⟨(R u121 (R u106 Z2096 106) 121),Z6906,(R u121 (R u106 Z2096 106) 121),(R u121 (R u106 Z2096 106) 121)⟩,⟨(R u121 Z2936 121),Z7432,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z690,(R Z4826 u8 8),Z690,Z690⟩,⟨Z1345,Z6042,Z1345,Z1345⟩,⟨Z2409,Z7031,Z2409,Z2409⟩,⟨(R Z3209 u122 122),(R (R Z7655 u35 35) u99 99),(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩,⟨⟨Z796,Z5085,Z796,Z796⟩,⟨Z1505,Z6230,Z1505,Z1505⟩,⟨Z2595,Z7159,Z2595,Z2595⟩,⟨Z3311,Z7816,Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R Z323 u8 8),Z3663,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u68 Z1031 68),Z5431,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨Z1652,(R (R Z6590 u35 35) u99 99),Z1652,Z1652⟩,⟨Z2859,Z7335,Z2859,Z2859⟩⟩,⟨⟨(R u91 Z554 91),(R Z4736 u8 8),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u85 Z1189 85),Z5689,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u44 Z2229 44),Z6929,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7465,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z712,(R Z4878 u8 8),Z712,Z712⟩,⟨(R u91 Z1385 91),Z6085,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u44 Z2436 44),Z7057,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3258,Z7680,Z3258,Z3258⟩⟩,⟨⟨Z814,Z5124,Z814,Z814⟩,⟨Z1522,Z6280,Z1522,Z1522⟩,⟨(R u114 Z2675 114),Z7188,(R u114 Z2675 114),(R u114 Z2675 114)⟩,⟨Z3382,Z7852,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3470,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z872 65),Z5191,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1552,Z6356,Z1552,Z1552⟩,⟨Z2753,Z7234,Z2753,Z2753⟩⟩,⟨⟨Z388,Z3811,Z388,Z388⟩,⟨Z1108,Z5499,Z1108,Z1108⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102),Z6660,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102)⟩,⟨Z2879,Z7373,Z2879,Z2879⟩⟩,⟨⟨Z650,(R Z4783 u8 8),Z650,Z650⟩,⟨Z1235,Z5819,Z1235,Z1235⟩,⟨(R u101 Z2317 101),(R (R Z6973 u35 35) u99 99),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z3138 121),(R (R Z7513 u35 35) u99 99),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z750,Z4913,Z750,Z750⟩,⟨(R u91 Z1424 91),Z6138,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2463,(R (R Z7086 u35 35) u99 99),Z2463,Z2463⟩,⟨Z3279,(R (R Z7782 u35 35) u99 99),Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3546,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u114 Z924 114),Z5294,(R u114 Z924 114),(R u114 Z924 114)⟩,⟨(R u91 Z1592 91),Z6462,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2807,Z7268,Z2807,Z2807⟩⟩,⟨⟨(R u65 Z437 65),Z3864,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u85 Z1129 85),Z5562,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u36 Z2016 36),Z6704,(R u36 Z2016 36),(R u36 Z2016 36)⟩,⟨Z2902,Z7397,Z2902,Z2902⟩⟩,⟨⟨Z678,(R Z4809 u8 8),Z678,Z678⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5865,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2371,(R (R Z7008 u35 35) u99 99),Z2371,Z2371⟩,⟨Z3186,Z7552,Z3186,Z3186⟩⟩,⟨⟨Z770,Z5060,Z770,Z770⟩,⟨(R u85 Z1482 85),Z6190,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R u121 (R u114 Z2516 114) 121),(R (R Z7139 u35 35) u99 99),(R u121 (R u114 Z2516 114) 121),(R u121 (R u114 Z2516 114) 121)⟩,⟨Z3298,Z7804,Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z3602,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z989,Z5372,Z989,Z989⟩,⟨Z1635,Z6518,Z1635,Z1635⟩,⟨Z2840,Z7299,Z2840,Z2840⟩⟩,⟨⟨(R u106 Z495 106),(R Z4023 u8 8),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u85 Z1175 85),Z5606,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u121 Z2109 121),Z6912,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2940 121),Z7441,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z700,(R Z4836 u8 8),Z700,Z700⟩,⟨(R Z1355 u122 122),Z6056,(R Z1355 u122 122),(R Z1355 u122 122)⟩,⟨Z2414,Z7036,Z2414,Z2414⟩,⟨Z3219,(R (R Z7659 u35 35) u99 99),Z3219,Z3219⟩⟩,⟨⟨(R Z801 u8 8),Z5091,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1509,Z6246,Z1509,Z1509⟩,⟨Z2642,Z7165,Z2642,Z2642⟩,⟨Z3315,Z7835,Z3315,Z3315⟩⟩⟩,⟨⟨⟨Z334,Z3692,Z334,Z334⟩,⟨(R u68 Z1035 68),Z5440,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨Z1656,(R (R Z6596 u35 35) u99 99),Z1656,Z1656⟩,⟨Z2863,Z7340,Z2863,Z2863⟩⟩,⟨⟨Z560,(R Z4747 u8 8),Z560,Z560⟩,⟨Z1199,Z5729,Z1199,Z1199⟩,⟨(R u44 (R u36 Z2240 36) 44),Z6935,(R u44 (R u36 Z2240 36) 44),(R u44 (R u36 Z2240 36) 44)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7475,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z717,(R Z4885 u8 8),Z717,Z717⟩,⟨(R u91 Z1390 91),Z6092,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u44 Z2440 44),Z7064,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3263,(R (R Z7699 u35 35) u99 99),Z3263,Z3263⟩⟩,⟨⟨Z818,Z5134,Z818,Z818⟩,⟨Z1529,Z6288,Z1529,Z1529⟩,⟨(R u114 Z2688 114),Z7194,(R u114 Z2688 114),(R u114 Z2688 114)⟩,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3475,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z894,Z5204,Z894,Z894⟩,⟨(R u27 Z1560 27),Z6370,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R (R Z2774 u38 38) u50 50),Z7242,(R (R Z2774 u38 38) u50 50),(R (R Z2774 u38 38) u50 50)⟩⟩,⟨⟨Z393,Z3817,Z393,Z393⟩,⟨Z1112,Z5506,Z1112,Z1112⟩,⟨(R u37 Z1962 37),Z6672,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2889,Z7384,Z2889,Z2889⟩⟩,⟨⟨(R Z665 u69 69),(R Z4791 u8 8),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1240,Z5833,Z1240,Z1240⟩,⟨Z2329,Z6980,Z2329,Z2329⟩,⟨(R u121 Z3150 121),(R (R Z7531 u35 35) u99 99),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z754,Z4933,Z754,Z754⟩,⟨(R u91 Z1428 91),Z6154,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2470,Z7093,Z2470,Z2470⟩,⟨Z3283,(R (R Z7786 u35 35) u99 99),Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u68 Z184 68),Z3563,(R u68 Z184 68),(R u68 Z184 68)⟩,⟨(R u27 Z945 27),Z5327,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1603,Z6472,Z1603,Z1603⟩,⟨Z2813,Z7278,Z2813,Z2813⟩⟩,⟨⟨(R u65 Z450 65),Z3875,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1133,Z5570,Z1133,Z1133⟩,⟨Z2047,(R (R Z6892 u35 35) u99 99),Z2047,Z2047⟩,⟨Z2906,Z7408,Z2906,Z2906⟩⟩,⟨⟨Z682,(R Z4814 u8 8),Z682,Z682⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5871,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2388,Z7013,Z2388,Z2388⟩,⟨Z3194,Z7559,Z3194,Z3194⟩⟩,⟨⟨Z774,Z5069,Z774,Z774⟩,⟨Z1489,Z6202,Z1489,Z1489⟩,⟨(R u114 (R u98 Z2570 98) 114),(R (R Z7143 u35 35) u99 99),(R u114 (R u98 Z2570 98) 114),(R u114 (R u98 Z2570 98) 114)⟩,⟨Z3302,Z7808,Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u102 102),Z3614,(R (R (R Z295 u66 66) u69 69) u102 102),(R (R (R Z295 u66 66) u69 69) u102 102)⟩,⟨(R Z1014 u4 4),Z5408,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨Z1643,(R (R Z6572 u35 35) u99 99),Z1643,Z1643⟩,⟨Z2850,(R (R Z7311 u35 35) u99 99),Z2850,Z2850⟩⟩,⟨⟨(R Z506 u66 66),Z4183,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨Z1180,Z5647,Z1180,Z1180⟩,⟨(R u106 (R u98 Z2161 98) 106),Z6918,(R u106 (R u98 Z2161 98) 106),(R u106 (R u98 Z2161 98) 106)⟩,⟨(R u121 Z2944 121),(R (R Z7456 u35 35) u99 99),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z704,(R Z4847 u8 8),Z704,Z704⟩,⟨(R u27 Z1377 27),(R (R Z6066 u35 35) u99 99),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2424,(R (R Z7044 u35 35) u99 99),Z2424,Z2424⟩,⟨Z3240,Z7664,Z3240,Z3240⟩⟩,⟨⟨Z806,Z5099,Z806,Z806⟩,⟨Z1513,(R (R Z6257 u35 35) u99 99),Z1513,Z1513⟩,⟨Z2647,Z7172,Z2647,Z2647⟩,⟨Z3339,Z7843,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R Z348 u69 69),Z3743,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u85 Z1072 85),Z5457,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6608,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2867,Z7349,Z2867,Z2867⟩⟩,⟨⟨(R u68 Z593 68),(R Z4757 u8 8),(R u68 Z593 68),(R u68 Z593 68)⟩,⟨Z1210,Z5735,Z1210,Z1210⟩,⟨Z2276,Z6941,Z2276,Z2276⟩,⟨(R (R Z3099 u108 108) u122 122),Z7480,(R (R Z3099 u108 108) u122 122),(R (R Z3099 u108 108) u122 122)⟩⟩,⟨⟨Z721,(R Z4895 u8 8),Z721,Z721⟩,⟨Z1394,Z6098,Z1394,Z1394⟩,⟨Z2444,Z7068,Z2444,Z2444⟩,⟨Z3267,(R (R Z7703 u35 35) u99 99),Z3267,Z3267⟩⟩,⟨⟨Z822,Z5145,Z822,Z822⟩,⟨Z1535,Z6306,Z1535,Z1535⟩,⟨(R u37 Z2703 37),Z7201,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3443,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z827,Z5176,Z827,Z827⟩,⟨Z1542,Z6320,Z1542,Z1542⟩,⟨(R u101 Z2734 101),Z7210,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z381,Z3750,Z381,Z381⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5481,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u37 Z1881 37),Z6620,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2872,(R (R Z7365 u35 35) u99 99),Z2872,Z2872⟩⟩,⟨⟨(R u68 Z608 68),(R Z4768 u8 8),(R u68 Z608 68),(R u68 Z608 68)⟩,⟨(R Z1224 u8 8),Z5747,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u37 Z2291 37),Z6947,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z3106 57),Z7501,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z727,(R Z4902 u8 8),Z727,Z727⟩,⟨(R u27 Z1399 27),Z6114,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2449,Z7076,Z2449,Z2449⟩,⟨Z3272,Z7728,Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3496,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z908 u50 50),Z5221,(R Z908 u50 50),(R Z908 u50 50)⟩,⟨(R u27 Z1572 27),Z6398,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u114 Z2780 114),(R (R Z7260 u35 35) u99 99),(R u114 Z2780 114),(R u114 Z2780 114)⟩⟩,⟨⟨(R u68 Z398 68),Z3835,(R u68 Z398 68),(R u68 Z398 68)⟩,⟨(R u85 Z1122 85),Z5518,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u101 Z1987 101),Z6684,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2894,Z7389,Z2894,Z2894⟩⟩,⟨⟨Z671,(R Z4797 u8 8),Z671,Z671⟩,⟨Z1248,Z5847,Z1248,Z1248⟩,⟨(R (R Z2354 u38 38) u42 42),Z6990,(R (R Z2354 u38 38) u42 42),(R (R Z2354 u38 38) u42 42)⟩,⟨Z3173,(R (R Z7537 u35 35) u99 99),Z3173,Z3173⟩⟩,⟨⟨Z760,Z5032,Z760,Z760⟩,⟨(R Z1468 u21 21),Z6166,(R Z1468 u21 21),(R Z1468 u21 21)⟩,⟨Z2481,Z7114,Z2481,Z2481⟩,⟨Z3290,(R (R Z7791 u35 35) u99 99),Z3290,Z3290⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z193 u66 66) 68) u100 100),Z3572,(R (R u68 (R Z193 u66 66) 68) u100 100),(R (R u68 (R Z193 u66 66) 68) u100 100)⟩,⟨(R u91 Z971 91),Z5341,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1622,Z6486,Z1622,Z1622⟩,⟨Z2824,Z7284,Z2824,Z2824⟩⟩,⟨⟨(R Z481 u42 42),Z3883,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1139,Z5584,Z1139,Z1139⟩,⟨(R Z2061 u102 102),Z6901,(R Z2061 u102 102),(R Z2061 u102 102)⟩,⟨Z2911,Z7428,Z2911,Z2911⟩⟩,⟨⟨Z687,(R Z4822 u8 8),Z687,Z687⟩,⟨Z1329,Z6034,Z1329,Z1329⟩,⟨Z2402,Z7028,Z2402,Z2402⟩,⟨(R Z3205 u122 122),Z7640,(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩,⟨⟨Z789,Z5081,Z789,Z789⟩,⟨Z1502,Z6222,Z1502,Z1502⟩,⟨(R u114 (R u98 Z2583 98) 114),Z7149,(R u114 (R u98 Z2583 98) 114),(R u114 (R u98 Z2583 98) 114)⟩,⟨Z3308,Z7813,Z3308,Z3308⟩⟩⟩,⟨⟨⟨Z320,Z3654,Z320,Z320⟩,⟨(R u68 Z1025 68),Z5420,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨Z1649,(R (R Z6584 u35 35) u99 99),Z1649,Z1649⟩,⟨Z2856,Z7318,Z2856,Z2856⟩⟩,⟨⟨(R u91 Z546 91),Z4659,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u85 Z1186 85),Z5661,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R (R Z2220 u99 99) u108 108),Z6926,(R (R Z2220 u99 99) u108 108),(R (R Z2220 u99 99) u108 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7462,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z709,(R Z4857 u8 8),Z709,Z709⟩,⟨(R u91 Z1382 91),Z6078,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2433,Z7051,Z2433,Z2433⟩,⟨Z3251,Z7676,Z3251,Z3251⟩⟩,⟨⟨Z811,Z5115,Z811,Z811⟩,⟨Z1518,Z6270,Z1518,Z1518⟩,⟨(R u36 Z2666 36),Z7180,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3376,Z7848,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3463,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z859 65),Z5188,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1549,Z6342,Z1549,Z1549⟩,⟨(R u101 (R u85 Z2742 85) 101),Z7230,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R u68 Z385 68),Z3757,(R u68 Z385 68),(R u68 Z385 68)⟩,⟨Z1095,Z5490,Z1095,Z1095⟩,⟨(R u101 Z1895 101),Z6654,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2876,(R (R Z7369 u35 35) u99 99),Z2876,Z2876⟩⟩,⟨⟨Z640,(R Z4780 u8 8),Z640,Z640⟩,⟨Z1231,Z5751,Z1231,Z1231⟩,⟨(R u101 Z2311 101),Z6956,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z3132 121),Z7507,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z733,Z4906,Z733,Z733⟩,⟨(R u91 Z1421 91),(R (R Z6134 u35 35) u99 99),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u44 Z2453 44),Z7080,(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3276,(R (R Z7773 u35 35) u99 99),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3515,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u114 Z918 114),Z5254,(R u114 Z918 114),(R u114 Z918 114)⟩,⟨(R u91 Z1586 91),(R (R Z6459 u35 35) u99 99),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u114 Z2797 114),(R (R Z7264 u35 35) u99 99),(R u114 Z2797 114),(R u114 Z2797 114)⟩⟩,⟨⟨(R u1 Z408 1),Z3859,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u85 Z1126 85),Z5530,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u101 Z2000 101),Z6694,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2899,Z7394,Z2899,Z2899⟩⟩,⟨⟨Z675,(R Z4805 u8 8),Z675,Z675⟩,⟨Z1252,Z5851,Z1252,Z1252⟩,⟨(R u106 Z2362 106),(R (R Z7005 u35 35) u99 99),(R u106 Z2362 106),(R u106 Z2362 106)⟩,⟨Z3178,Z7543,Z3178,Z3178⟩⟩,⟨⟨Z765,Z5039,Z765,Z765⟩,⟨Z1476,Z6178,Z1476,Z1476⟩,⟨Z2485,Z7122,Z2485,Z2485⟩,⟨Z3294,(R (R Z7795 u35 35) u99 99),Z3294,Z3294⟩⟩⟩,⟨⟨⟨Z247,Z3593,Z247,Z247⟩,⟨(R u91 Z980 91),Z5366,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1628,(R (R Z6500 u35 35) u99 99),Z1628,Z1628⟩,⟨Z2834,Z7292,Z2834,Z2834⟩⟩,⟨⟨(R u106 Z489 106),Z3890,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1148,Z5596,Z1148,Z1148⟩,⟨(R u121 (R u106 Z2100 106) 121),(R (R Z6908 u35 35) u99 99),(R u121 (R u106 Z2100 106) 121),(R u121 (R u106 Z2100 106) 121)⟩,⟨(R u121 Z2937 121),(R (R Z7435 u35 35) u99 99),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z691,(R Z4827 u8 8),Z691,Z691⟩,⟨Z1347,Z6044,Z1347,Z1347⟩,⟨Z2411,Z7032,Z2411,Z2411⟩,⟨(R Z3210 u122 122),(R (R Z7656 u35 35) u99 99),(R Z3210 u122 122),(R Z3210 u122 122)⟩⟩,⟨⟨(R Z798 u8 8),Z5088,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1506,Z6234,Z1506,Z1506⟩,⟨Z2627,Z7161,Z2627,Z2627⟩,⟨Z3312,Z7817,Z3312,Z3312⟩⟩⟩,⟨⟨⟨(R Z324 u8 8),Z3666,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u68 Z1032 68),Z5432,(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨Z1653,(R (R Z6592 u35 35) u99 99),Z1653,Z1653⟩,⟨Z2860,Z7337,Z2860,Z2860⟩⟩,⟨⟨(R u91 Z555 91),(R Z4740 u8 8),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u85 Z1190 85),Z5691,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u44 (R u36 Z2231 36) 44),Z6930,(R u44 (R u36 Z2231 36) 44),(R u44 (R u36 Z2231 36) 44)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7466,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z713,(R Z4879 u8 8),Z713,Z713⟩,⟨(R u91 Z1387 91),Z6086,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2437,(R (R Z7059 u35 35) u99 99),Z2437,Z2437⟩,⟨Z3259,Z7682,Z3259,Z3259⟩⟩,⟨⟨Z815,Z5125,Z815,Z815⟩,⟨Z1524,Z6282,Z1524,Z1524⟩,⟨(R u114 Z2677 114),Z7190,(R u114 Z2677 114),(R u114 Z2677 114)⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3471,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u85 (R u65 Z875 65) 85),Z5192,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u27 Z1554 27),Z6358,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2755,Z7235,Z2755,Z2755⟩⟩,⟨⟨(R u68 Z390 68),Z3813,(R u68 Z390 68),(R u68 Z390 68)⟩,⟨Z1109,Z5503,Z1109,Z1109⟩,⟨Z1958,Z6666,Z1958,Z1958⟩,⟨Z2886,Z7374,Z2886,Z2886⟩⟩,⟨⟨Z654,(R Z4784 u8 8),Z654,Z654⟩,⟨Z1236,Z5820,Z1236,Z1236⟩,⟨(R u101 Z2320 101),Z6974,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z3142 121),Z7516,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z751,Z4914,Z751,Z751⟩,⟨(R u91 Z1425 91),Z6140,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2464,Z7087,Z2464,Z2464⟩,⟨Z3280,(R (R Z7783 u35 35) u99 99),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3548,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u114 Z927 114),Z5295,(R u114 Z927 114),(R u114 Z927 114)⟩,⟨(R u91 Z1596 91),Z6463,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2808,Z7269,Z2808,Z2808⟩⟩,⟨⟨(R u65 Z441 65),Z3866,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u85 Z1130 85),Z5567,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u36 Z2028 36),Z6708,(R u36 Z2028 36),(R u36 Z2028 36)⟩,⟨Z2903,Z7399,Z2903,Z2903⟩⟩,⟨⟨Z679,(R Z4810 u8 8),Z679,Z679⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5866,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u106 Z2374 106),Z7010,(R u106 Z2374 106),(R u106 Z2374 106)⟩,⟨Z3187,Z7554,Z3187,Z3187⟩⟩,⟨⟨Z771,Z5061,Z771,Z771⟩,⟨Z1483,Z6192,Z1483,Z1483⟩,⟨(R u121 (R u114 Z2519 114) 121),(R (R Z7140 u35 35) u99 99),(R u121 (R u114 Z2519 114) 121),(R u121 (R u114 Z2519 114) 121)⟩,⟨Z3299,Z7805,Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R Z272 u38 38),Z3603,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1002,Z5399,Z1002,Z1002⟩,⟨Z1640,Z6522,Z1640,Z1640⟩,⟨Z2841,Z7301,Z2841,Z2841⟩⟩,⟨⟨(R u106 Z498 106),(R Z4035 u8 8),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R u85 Z1176 85),Z5607,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u106 (R u98 Z2148 98) 106),Z6914,(R u106 (R u98 Z2148 98) 106),(R u106 (R u98 Z2148 98) 106)⟩,⟨(R u121 Z2941 121),Z7442,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z701,(R Z4838 u8 8),Z701,Z701⟩,⟨(R Z1356 u122 122),Z6058,(R Z1356 u122 122),(R Z1356 u122 122)⟩,⟨Z2416,Z7038,Z2416,Z2416⟩,⟨Z3233,Z7661,Z3233,Z3233⟩⟩,⟨⟨(R Z802 u8 8),Z5094,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1510,Z6248,Z1510,Z1510⟩,⟨(R Z2644 u99 99),Z7168,(R Z2644 u99 99),(R Z2644 u99 99)⟩,⟨Z3316,Z7836,Z3316,Z3316⟩⟩⟩,⟨⟨⟨Z336,Z3694,Z336,Z336⟩,⟨Z1037,Z5441,Z1037,Z1037⟩,⟨Z1657,(R (R Z6598 u35 35) u99 99),Z1657,Z1657⟩,⟨Z2864,Z7341,Z2864,Z2864⟩⟩,⟨⟨Z565,(R Z4748 u8 8),Z565,Z565⟩,⟨Z1201,Z5730,Z1201,Z1201⟩,⟨(R u44 (R u36 Z2241 36) 44),(R (R Z6937 u35 35) u99 99),(R u44 (R u36 Z2241 36) 44),(R u44 (R u36 Z2241 36) 44)⟩,⟨(R u44 Z3069 44),Z7476,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z718,(R Z4886 u8 8),Z718,Z718⟩,⟨(R u91 Z1391 91),Z6094,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u44 Z2441 44),Z7065,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3264,(R (R Z7700 u35 35) u99 99),Z3264,Z3264⟩⟩,⟨⟨Z819,Z5140,Z819,Z819⟩,⟨Z1530,Z6292,Z1530,Z1530⟩,⟨Z2691,Z7196,Z2691,Z2691⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3489,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z897,Z5208,Z897,Z897⟩,⟨(R u27 Z1565 27),Z6372,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R (R Z2776 u38 38) u50 50),Z7244,(R (R Z2776 u38 38) u50 50),(R (R Z2776 u38 38) u50 50)⟩⟩,⟨⟨Z394,Z3818,Z394,Z394⟩,⟨Z1113,Z5507,Z1113,Z1113⟩,⟨(R u37 Z1972 37),Z6674,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2890,Z7385,Z2890,Z2890⟩⟩,⟨⟨(R Z666 u69 69),(R Z4792 u8 8),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1241,Z5834,Z1241,Z1241⟩,⟨Z2333,(R (R Z6983 u35 35) u99 99),Z2333,Z2333⟩,⟨Z3155,(R (R Z7533 u35 35) u99 99),Z3155,Z3155⟩⟩,⟨⟨Z755,Z4945,Z755,Z755⟩,⟨(R u91 Z1429 91),Z6158,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2471,Z7094,Z2471,Z2471⟩,⟨Z3284,(R (R Z7787 u35 35) u99 99),Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u68 (R Z188 u66 66) 68),Z3564,(R u68 (R Z188 u66 66) 68),(R u68 (R Z188 u66 66) 68)⟩,⟨(R u27 Z954 27),Z5329,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1606,Z6474,Z1606,Z1606⟩,⟨Z2815,Z7279,Z2815,Z2815⟩⟩,⟨⟨Z455,Z3879,Z455,Z455⟩,⟨Z1135,Z5571,Z1135,Z1135⟩,⟨Z2057,Z6893,Z2057,Z2057⟩,⟨Z2907,Z7409,Z2907,Z2907⟩⟩,⟨⟨Z683,(R Z4815 u8 8),Z683,Z683⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5872,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2389,Z7014,Z2389,Z2389⟩,⟨Z3198,Z7565,Z3198,Z3198⟩⟩,⟨⟨Z775,Z5071,Z775,Z775⟩,⟨(R u85 Z1493 85),Z6204,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u114 (R u98 Z2573 98) 114),(R (R Z7144 u35 35) u99 99),(R u114 (R u98 Z2573 98) 114),(R u114 (R u98 Z2573 98) 114)⟩,⟨Z3303,Z7809,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u102 102),Z3615,(R (R (R Z296 u66 66) u69 69) u102 102),(R (R (R Z296 u66 66) u69 69) u102 102)⟩,⟨Z1016,Z5409,Z1016,Z1016⟩,⟨Z1644,(R (R Z6577 u35 35) u99 99),Z1644,Z1644⟩,⟨Z2851,Z7312,Z2851,Z2851⟩⟩,⟨⟨(R u27 Z518 27),Z4343,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1181,Z5648,Z1181,Z1181⟩,⟨(R (R (R u106 Z2166 106) u108 108) u122 122),Z6920,(R (R (R u106 Z2166 106) u108 108) u122 122),(R (R (R u106 Z2166 106) u108 108) u122 122)⟩,⟨(R (R u121 Z2945 121) u122 122),(R (R Z7457 u35 35) u99 99),(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨Z705,(R Z4851 u8 8),Z705,Z705⟩,⟨(R u91 Z1378 91),(R (R Z6067 u35 35) u99 99),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2429,Z7045,Z2429,Z2429⟩,⟨Z3241,Z7665,Z3241,Z3241⟩⟩,⟨⟨Z807,Z5100,Z807,Z807⟩,⟨Z1514,(R (R Z6258 u35 35) u99 99),Z1514,Z1514⟩,⟨(R u36 Z2653 36),Z7173,(R u36 Z2653 36),(R u36 Z2653 36)⟩,⟨Z3341,Z7844,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R Z349 u69 69),Z3745,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u85 Z1073 85),Z5460,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u44 (R u36 Z1835 36) 44),Z6610,(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨Z2868,Z7350,Z2868,Z2868⟩⟩,⟨⟨(R u68 Z596 68),(R Z4761 u8 8),(R u68 Z596 68),(R u68 Z596 68)⟩,⟨Z1216,Z5736,Z1216,Z1216⟩,⟨(R u37 Z2278 37),Z6942,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R Z3100 u122 122),Z7482,(R Z3100 u122 122),(R Z3100 u122 122)⟩⟩,⟨⟨Z722,(R Z4898 u8 8),Z722,Z722⟩,⟨(R u27 Z1395 27),Z6102,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2445,Z7070,Z2445,Z2445⟩,⟨Z3268,(R (R Z7704 u35 35) u99 99),Z3268,Z3268⟩⟩,⟨⟨Z823,Z5146,Z823,Z823⟩,⟨Z1537,(R (R Z6313 u35 35) u99 99),Z1537,Z1537⟩,⟨(R u37 Z2706 37),Z7204,(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3418⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41043 ok41043)
