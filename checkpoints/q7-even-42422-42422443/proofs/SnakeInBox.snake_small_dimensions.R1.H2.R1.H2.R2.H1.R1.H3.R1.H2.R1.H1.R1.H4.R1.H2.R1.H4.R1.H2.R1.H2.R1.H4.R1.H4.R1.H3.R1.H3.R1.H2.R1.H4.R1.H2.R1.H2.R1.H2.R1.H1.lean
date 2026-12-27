import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit112466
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
def fstPort (b : Bool) : Nat := if b then 0 else 52
def sndPort (b : Bool) : Nat := if b then 3 else 56
def common (b : Bool) : List Nat := if b then [1,2] else [48,60]
def exclL (b : Bool) : List Nat := if b then [4,8,16,32] else [20,36,53,54]
def exclR (b : Bool) : List Nat := if b then [7,11,19,35] else [24,40,57,58]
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
    (degree : ∀ p ∈ [0,3,52,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit112466
namespace Q7.Orbit112466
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

end Q7.Orbit112466
namespace Cert112466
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
end Cert112466
namespace Cert112466
open Q7.Orbit112466
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,52,56]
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
  if b then [13,14,21,22,25,26,28,31,37,38,41,42,44,47,49,50,55,59,61,62]
  else [5,6,9,10,12,15,17,18,23,27,29,30,33,34,39,43,45,46,51,63]
def which (s t x : Nat) := if x = 1 ∨ x = 48 then s else t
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
end Cert112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 3 52 56 = [1,1,2,4,6,6] := by decide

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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,3,52,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit112466
open Q7.Orbit112466 Cert112466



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
private def s38308 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178773) (lf 8117540252421261557782) (lf 90117)) (node (lf 810742502000967812) (lf 16912449543) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 112713432342723) (lf 9371954907919625748556) (lf 112713432342723) (lf 112713432342723)) (node (lf 12986944728738332016672) (lf 1022425980218163268) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 1384601) (lf 3244369) (lf 882793492458733600) (lf 1384601)) (node (lf 97318390243469) (lf 7527109346167288709164) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510062301381) (lf 9150621008329054142554) (lf 121510062301381) (lf 121510062301381)) (node (lf 1958115) (lf 999876089398919180) (lf 1958115) (lf 1958115))) (node (node (lf 14161191059) (lf 3359103) (lf 828759092486406192) (lf 14161191059)) (node (lf 12550840499) (lf 123156980039726) (lf 12550840499) (lf 12550840499)) (node (lf 132506252353737) (lf 124804502355988) (lf 132506252353737) (lf 132506252353737)) (node (lf 958515) (lf 1044931880103051278) (lf 958515) (lf 958515))) (node (node (lf 14832377997) (lf 1080962875541815348) (lf 8191291225207982391364) (lf 14832377997)) (node (lf 136901614280873) (lf 1008905279289163828) (lf 136901614280873) (lf 136901614280873)) (node (lf 104576584825608357357895706) (lf 1130525562998865952) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1024123) (lf 8191210134026410508308) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1204363) (lf 3195173) (lf 1044923084815204378) (lf 1204363)) (node (lf 2751782949) (lf 1008926172358901850) (lf 2751782949) (lf 2751782949)) (node (lf 1646665) (lf 126458467762266) (lf 1646665) (lf 1646665)) (node (lf 123709622460577) (lf 127558584238160) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 7453250302387237781643) (lf 3539291) (lf 8191237162221244547104) (lf 7453250302387237781643)) (node (lf 91277957943850287122169894) (lf 119858310889516) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14966989003) (lf 9298240003512342544486) (lf 14966989003) (lf 14966989003)) (node (lf 7315693645) (lf 5903633721598635327502) (lf 7315693645) (lf 7315693645))) (node (node (lf 5838659603) (lf 11543085061) (lf 1044949474571059248) (lf 5838659603)) (node (lf 93091568025196665124454420) (lf 8855419035764380090414) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 52232775720983) (lf 1022424877619511318) (lf 52232775720983) (lf 52232775720983)) (node (lf 2056419) (lf 1044942875219492878) (lf 2056419) (lf 2056419))) (node (node (lf 6375612431) (lf 1135009369000722439) (lf 1044957174105358428) (lf 6375612431)) (node (lf 9224227823600260169882) (lf 8265060181606887161914) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332555817037) (lf 1022424878693253158) (lf 53332555817037) (lf 53332555817037)) (node (lf 1139548161054703836) (lf 8117261029244364079126) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 122887) (lf 3260721) (lf 1044957169676173338) (lf 122887)) (node (lf 8560118009301034123428) (lf 139646433263621) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15638143177) (lf 131956831289446) (lf 15638143177) (lf 15638143177)) (node (lf 13208400242012121219110) (lf 7674485122781442850828) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 9961448974183116652550) (lf 3424615) (lf 6789194542823244169252) (lf 9961448974183116652550)) (node (lf 8781442908838841073806) (lf 9371927868729675431980) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 999913480043151502) (lf 1022425976460066828) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 7449927727) (lf 7010456380421731205134) (lf 7449927727) (lf 7449927727))) (node (node (lf 10268893333) (lf 1135001672419213319) (lf 1044953873154506808) (lf 10268893333)) (node (lf 12819308695) (lf 7527109350565335220276) (lf 12819308695) (lf 12819308695)) (node (lf 9076798002144061571270) (lf 1130507970409906202) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16980549813) (lf 8191029990041315360788) (lf 16980549813) (lf 16980549813))) (node (node (lf 1318945) (lf 1035940073541779532) (lf 1318945) (lf 1318945)) (node (lf 1564847) (lf 9150548933142830039098) (lf 1564847) (lf 1564847)) (node (lf 69825498701915) (lf 124806918275128) (lf 69825498701915) (lf 69825498701915)) (node (lf 2089185) (lf 7010501420816051503126) (lf 2089185) (lf 2089185)))) (node (node (node (lf 598033) (lf 3309885) (lf 8191102054232423186464) (lf 598033)) (node (lf 12550758563) (lf 6862972516317008347180) (lf 12550758563) (lf 12550758563)) (node (lf 1679437) (lf 1008923970986836054) (lf 1679437) (lf 1679437)) (node (lf 1117024664621220008) (lf 1044923083875680268) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 10805715087) (lf 3252619) (lf 7969849213937586257956) (lf 10805715087)) (node (lf 11879702697) (lf 9371756733043346669614) (lf 11879702697) (lf 11879702697)) (node (lf 12396716473473078755344) (lf 1022408384407977998) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 1657386792527724592) (lf 7969714093854136991758) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 6107389979) (lf 1135002772535476270) (lf 990910671452045372) (lf 6107389979)) (node (lf 66524279119897) (lf 119858847760436) (lf 66524279119897) (lf 66524279119897)) (node (lf 123709622509769) (lf 1022413883174158368) (lf 123709622509769) (lf 123709622509769)) (node (lf 2023655) (lf 8117306064141126238228) (lf 2023655) (lf 2023655))) (node (node (lf 12013854883) (lf 819205) (lf 12013854883) (lf 12013854883)) (node (lf 1450145) (lf 9372026955618059157562) (lf 1450145) (lf 1450145)) (node (lf 17114587351) (lf 138003205521468) (lf 17114587351) (lf 17114587351)) (node (lf 3383707) (lf 999881586957058070) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 548871) (lf 3293461) (lf 1044956069896093718) (lf 548871)) (node (lf 10846892702916925472774) (lf 17046683655) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 112163609419908) (lf 9372026965513663807564) (lf 112163609419908) (lf 112163609419908)) (node (lf 123710025179345) (lf 1022439174357893188) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 1138699) (lf 3408215) (lf 990879885126238240) (lf 1138699)) (node (lf 792728653582860428) (lf 8264979109117012951084) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 121510062301325) (lf 9298239996915272777818) (lf 121510062301325) (lf 121510062301325)) (node (lf 1859787) (lf 1044942875085275148) (lf 1859787) (lf 1859787))) (node (node (lf 12013756563) (lf 3473791) (lf 1044936280431329328) (lf 12013756563)) (node (lf 1466531) (lf 136351119769646) (lf 1466531) (lf 1466531)) (node (lf 6107619411) (lf 1130517865612050452) (lf 6107619411) (lf 6107619411)) (node (lf 811059) (lf 8191183109130111352846) (lf 811059) (lf 811059))) (node (node (lf 120957017735316) (lf 1135006070465789959) (lf 8191327255104513048646) (lf 120957017735316)) (node (lf 34638710399003) (lf 1035926877187637300) (lf 34638710399003) (lf 34638710399003)) (node (lf 122610379350219) (lf 1022418281489170468) (lf 122610379350219) (lf 122610379350219)) (node (lf 2072827) (lf 1044953870738587668) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1597587) (lf 3162407) (lf 855768595756974106) (lf 1597587)) (node (lf 3825541157) (lf 1080983766396960858) (lf 3825541157) (lf 3825541157)) (node (lf 5436416069) (lf 139652607492186) (lf 5436416069) (lf 5436416069)) (node (lf 827491) (lf 1022439175700070488) (lf 827491) (lf 827491))) (node (node (lf 9887797105876965343236) (lf 3408225) (lf 8191246169420499304480) (lf 9887797105876965343236)) (node (lf 97318524510351) (lf 131952938975276) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027382927) (lf 1022395190134030348) (lf 14027382927) (lf 14027382927)) (node (lf 7315497005) (lf 675618013457858574) (lf 7315497005) (lf 7315497005))) (node (node (lf 963853893275631750) (lf 963864887183458348) (lf 855785088431390776) (lf 963853893275631750)) (node (lf 101716973625493) (lf 8855446057362144362542) (lf 101716973625493) (lf 101716973625493)) (node (lf 103366625961301253300994070) (lf 1022435872735952918) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1859763) (lf 1044949472289357838) (lf 1859763) (lf 1859763))) (node (node (lf 6375563287) (lf 13691297868) (lf 6375563287) (lf 6375563287)) (node (lf 68723570810925) (lf 117660227125306) (lf 68723570810925) (lf 68723570810925)) (node (lf 1567320846489067596) (lf 1022439172344627238) (lf 1567320846489067596) (lf 1567320846489067596)) (node (lf 14093884496544902529086) (lf 6125039690877872898070) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1171591) (lf 3211577) (lf 738678303845810208) (lf 1171591)) (node (lf 3154468899) (lf 1135039055815114757) (lf 3154468899) (lf 3154468899)) (node (lf 6107521091) (lf 136355548954736) (lf 6107521091) (lf 6107521091)) (node (lf 9076870068535266394278) (lf 8117243009348296425484) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1187857) (lf 3457387) (lf 8191147092427720228900) (lf 1187857)) (node (lf 1450033) (lf 1080958476085919788) (lf 1450033) (lf 1450033)) (node (lf 1071978770662473870) (lf 1022439170599796748) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16175194287) (lf 7969687072256372719630) (lf 16175194287) (lf 16175194287))) (node (node (lf 10805780629) (lf 837765197262700590) (lf 891817184522125372) (lf 10805780629)) (node (lf 12013854871) (lf 8264979113515059462196) (lf 12013854871) (lf 12013854871)) (node (lf 9076798002144061472918) (lf 972862188551864346) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8121147495) (lf 6493974571253223391252) (lf 8121147495) (lf 8121147495))) (node (node (lf 1319065) (lf 1135019265209892940) (lf 1319065) (lf 1319065)) (node (lf 17114325179) (lf 9150566947541339553850) (lf 17114325179) (lf 17114325179)) (node (lf 8523620447) (lf 1130517868027969592) (lf 8523620447) (lf 8523620447)) (node (lf 2072817) (lf 7010555464011580047382) (lf 2072817) (lf 2072817)))) (node (node (node (lf 79791760605869320014184452) (lf 3227973) (lf 7674638256163890004000) (lf 79791760605869320014184452)) (node (lf 26941055131685) (lf 9371729710346070769708) (lf 26941055131685) (lf 26941055131685)) (node (lf 42336231399437) (lf 1144031961552814166) (lf 42336231399437) (lf 42336231399437)) (node (lf 909411) (lf 8191093036038052151308) (lf 909411) (lf 909411))) (node (node (lf 14026940557) (lf 3449251) (lf 8191327236412815376420) (lf 14026940557)) (node (lf 11879686289) (lf 9150422825756193669166) (lf 11879686289) (lf 11879686289)) (node (lf 16174948557) (lf 1022425976594284558) (lf 16174948557) (lf 16174948557)) (node (lf 16175177961) (lf 6493992582353198022670) (lf 16175177961) (lf 16175177961))) (node (node (lf 14698111115) (lf 918833289090400308) (lf 8191246185913173721150) (lf 14698111115)) (node (lf 11511308765289616048152) (lf 131953475846196) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 136903762043033) (lf 137999447195680) (lf 136903762043033) (lf 136903762043033)) (node (lf 1693419988264583224) (lf 8191147083631627206676) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 55528357404707) (lf 15435874309) (lf 55528357404707) (lf 55528357404707)) (node (lf 5033730115) (lf 117661435084876) (lf 5033730115) (lf 5033730115)) (node (lf 53332690051153) (lf 15571116092) (lf 53332690051153) (lf 53332690051153)) (node (lf 3260681) (lf 8117423158830949711894) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 286739) (lf 3326231) (lf 720660606801412122) (lf 286739)) (node (lf 11745435815) (lf 117656804687958) (lf 11745435815) (lf 11745435815)) (node (lf 14430052551) (lf 123159664394326) (lf 14430052551) (lf 14430052551)) (node (lf 15101321377) (lf 1022438074980466758) (lf 15101321377) (lf 15101321377))) (node (node (lf 10403029131) (lf 3211609) (lf 7305766425083811184672) (lf 10403029131)) (node (lf 1062944631225090188) (lf 9371783753541599313964) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130306960629901) (lf 1144037459110953056) (lf 130306960629901) (lf 130306960629901)) (node (lf 1663147) (lf 8191327223218675843084) (lf 1663147) (lf 1663147))) (node (node (lf 10182836929063844724740) (lf 117656804573189) (lf 999895880608219184) (lf 10182836929063844724740)) (node (lf 1482805) (lf 8265105211006091182126) (lf 1482805) (lf 1482805)) (node (lf 14430134467) (lf 1130525562193559572) (lf 14430134467) (lf 14430134467)) (node (lf 2056437) (lf 990869989521588238) (lf 2056437) (lf 2056437))) (node (node (lf 2214813719) (lf 12483338298) (lf 8117540284307098763344) (lf 2214813719)) (node (lf 94905178115550791936065562) (lf 9298194940028278063156) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 122610245066907) (lf 1022425978070679588) (lf 122610245066907) (lf 122610245066907)) (node (lf 2072701) (lf 6493947550754970746902) (lf 2072701) (lf 2072701)))) (node (node (node (lf 172037) (lf 3309863) (lf 999883785980313626) (lf 172037)) (node (lf 12416524455) (lf 123154228609120) (lf 12416524455) (lf 12416524455)) (node (lf 14027399367) (lf 136354475212896) (lf 14027399367) (lf 14027399367)) (node (lf 1859779) (lf 1130525567025397852) (lf 1859779) (lf 1859779))) (node (node (lf 13758472331) (lf 3375461) (lf 8191291205416773091360) (lf 13758472331)) (node (lf 131403519221903) (lf 8043744281021662281772) (lf 131403519221903) (lf 131403519221903)) (node (lf 14966939847) (lf 1022405085738827788) (lf 14966939847) (lf 14966939847)) (node (lf 16980484269) (lf 7674521152677973508110) (lf 16980484269) (lf 16980484269))) (node (node (lf 3825410071) (lf 1008900880973791239) (lf 7969849224932702535736) (lf 3825410071)) (node (lf 828761849185206420) (lf 1135002771931299886) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 122610110881991) (lf 127558583762966) (lf 122610110881991) (lf 122610110881991)) (node (lf 8389599349) (lf 8191345238716696985614) (lf 8389599349) (lf 8389599349))) (node (node (lf 4228046863) (lf 963882479503720524) (lf 4228046863) (lf 4228046863)) (node (lf 1564735) (lf 126456320278586) (lf 1564735) (lf 1564735)) (node (lf 14832853197) (lf 1022424879364341808) (lf 14832853197) (lf 14832853197)) (node (lf 17114783967) (lf 7010483406417541988374) (lf 17114783967) (lf 17114783967)))) (node (node (node (lf 57349) (lf 3359035) (lf 7969732118148251156512) (lf 57349)) (node (lf 3959775243) (lf 1144046255673950320) (lf 3959775243) (lf 3959775243)) (node (lf 13758980291) (lf 139654620758136) (lf 13758980291) (lf 13758980291)) (node (lf 132506789404873) (lf 6493974566855176880140) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 5435957263) (lf 3408241) (lf 8117396144929766834212) (lf 5435957263)) (node (lf 62125695672361) (lf 9372080991117006307372) (lf 62125695672361) (lf 62125695672361)) (node (lf 62128917192781) (lf 1022399588314824718) (lf 62128917192781) (lf 62128917192781)) (node (lf 2089199) (lf 6125039686479826386958) (lf 2089199) (lf 2089199))) (node (node (lf 14563942553) (lf 963865986695086126) (lf 999903577189630012) (lf 14563942553)) (node (lf 855785096216887446) (lf 9371783757939645825076) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 53332287348761) (lf 1130524463084568602) (lf 53332287348761) (lf 53332287348761)) (node (lf 7986798679) (lf 7969714097152671875092) (lf 7986798679) (lf 7986798679))) (node (node (lf 1335331) (lf 14362402902) (lf 1335331) (lf 1335331)) (node (lf 12819308705) (lf 8855446063959214129210) (lf 12819308705) (lf 12819308705)) (node (lf 8523604055) (lf 1130525564609478712) (lf 8523604055) (lf 8523604055)) (node (lf 1974497) (lf 7969822184643240591382) (lf 1974497) (lf 1974497)))) (node (node (node (lf 1646727) (lf 3211591) (lf 1044931881311010848) (lf 1646727)) (node (lf 33538124849165) (lf 7896017206044386557996) (lf 33538124849165) (lf 33538124849165)) (node (lf 51132458639373) (lf 9298276023513268551766) (lf 51132458639373) (lf 51132458639373)) (node (lf 811051) (lf 8191147079233580695564) (lf 811051) (lf 811051))) (node (node (lf 1204243) (lf 3219847) (lf 8117396146029278461990) (lf 1204243)) (node (lf 16174686353) (lf 8265060175009817395246) (lf 16174686353) (lf 16174686353)) (node (lf 16175079633) (lf 1022439170734014478) (lf 16175079633) (lf 16175079633)) (node (lf 16175177905) (lf 7305658328797149446158) (lf 16175177905) (lf 16175177905))) (node (node (lf 10805797013) (lf 12080701492) (lf 1044949475510583358) (lf 10805797013)) (node (lf 16711622837) (lf 8043744285419708792884) (lf 16711622837) (lf 16711622837)) (node (lf 1117012018962432152) (lf 1022425977802244128) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 16712114409) (lf 8117396136133673811988) (lf 16712114409) (lf 16712114409))) (node (node (lf 88253503491431971867082756) (lf 16107044869) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13624713411) (lf 126457528238156) (lf 13624713411) (lf 13624713411)) (node (lf 53332689952801) (lf 1130517868430622782) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195149) (lf 8117450180428713984022) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1138823) (lf 3244321) (lf 7674566195271317061658) (lf 1138823)) (node (lf 15503515811) (lf 1117010364392734806) (lf 15503515811) (lf 15503515811)) (node (lf 15503777987) (lf 138552827412566) (lf 15503777987) (lf 15503777987)) (node (lf 15101305041) (lf 1022438075651555408) (lf 15101305041) (lf 15101305041))) (node (node (lf 11476787339) (lf 3391835) (lf 8191210140623480274976) (lf 11476787339)) (node (lf 34637904994343) (lf 8265060173910305767468) (lf 34637904994343) (lf 34637904994343)) (node (lf 8707854109071898132620) (lf 9372081019704308629600) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8389533805) (lf 5903624714399380570126) (lf 8389533805) (lf 8389533805))) (node (node (lf 12147925139) (lf 837764097616855084) (lf 1044943977012838448) (lf 12147925139)) (node (lf 33538930286613) (lf 9371909855430677545006) (lf 33538930286613) (lf 33538930286613)) (node (lf 981902380672499858) (lf 1022405086409916438) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2056439) (lf 7969849201842958352398) (lf 2056439) (lf 2056439))) (node (node (lf 2214780943) (lf 1080966174076698682) (lf 1044956073788407888) (lf 2214780943)) (node (lf 1126004372998078634) (lf 9372062981116543303732) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 9224371956933029609626) (lf 1022439172210409508) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 14020088513050675216444) (lf 7231817313704694988822) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 1220741) (lf 3359023) (lf 8191210137324945391642) (lf 1220741)) (node (lf 15637749925) (lf 1135030260326170720) (lf 15637749925) (lf 15637749925)) (node (lf 14564270277) (lf 16107044964) (lf 14564270277) (lf 14564270277)) (node (lf 13134568224772871192612) (lf 5903597691702104670220) (lf 13134568224772871192612) (lf 13134568224772871192612))) (node (node (lf 13758734477) (lf 3506533) (lf 1044953871543894048) (lf 13758734477)) (node (lf 105015105872015) (lf 8265123224305089069100) (lf 105015105872015) (lf 105015105872015)) (node (lf 14966907023) (lf 1022418279878557708) (lf 14966907023) (lf 14966907023)) (node (lf 7584211047) (lf 1044917586451677198) (lf 7584211047) (lf 7584211047))) (node (node (lf 5972893717) (lf 1080958476085460999) (lf 8117504242315940200504) (lf 5972893717)) (node (lf 1098977826827436180) (lf 9372026949020989390894) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 122609976631495) (lf 1022413882771505178) (lf 122609976631495) (lf 122609976631495)) (node (lf 8389566517) (lf 5903633724897170210836) (lf 8389566517) (lf 8389566517))) (node (node (lf 10551960982613844508694) (lf 1008918473160097799) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 8523341871) (lf 139650460008506) (lf 8523341871) (lf 8523341871)) (node (lf 16980353229) (lf 1022438073504071728) (lf 16980353229) (lf 16980353229)) (node (lf 2089213) (lf 7969714098252183502870) (lf 2089213) (lf 2089213)))) (node (node (node (lf 598023) (lf 3522875) (lf 6494001599448057430048) (lf 598023)) (node (lf 11611234443) (lf 1144052852273938437) (lf 11611234443) (lf 11611234443)) (node (lf 1794251) (lf 8855419057754612645974) (lf 1794251) (lf 1794251)) (node (lf 1117024664621465768) (lf 7674566187574735667212) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 3288604689) (lf 3539313) (lf 936838887815741476) (lf 3288604689)) (node (lf 11216124826914795094032) (lf 8264952088618760306734) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 62128917192721) (lf 720654012348891150) (lf 62128917192721) (lf 62128917192721)) (node (lf 1657386792662171728) (lf 7010483402019495477262) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 3959644179) (lf 1035923580867362862) (lf 972891874627551292) (lf 3959644179)) (node (lf 1107989974287171734) (lf 918833286741590068) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 12691792317210438467608) (lf 738678306463055904) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 17114783975) (lf 6493992585651732906004) (lf 17114783975) (lf 17114783975))) (node (node (lf 11208532131) (lf 15033171973) (lf 11208532131) (lf 11208532131)) (node (lf 1564833) (lf 1116994970223149114) (lf 1564833) (lf 1564833)) (node (lf 17114603743) (lf 124807857881148) (lf 17114603743) (lf 17114603743)) (node (lf 3227907) (lf 855766396733718550) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1646725) (lf 3195211) (lf 8117396142730743578656) (lf 1646725)) (node (lf 90673421238057828838834188) (lf 8486313016404165951532) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 100344827939109294114897932) (lf 9298167939321234718810) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1941731) (lf 7969822179145682452492) (lf 1941731) (lf 1941731))) (node (node (lf 5570207763) (lf 3441021) (lf 8117540261217354580006) (lf 5570207763)) (node (lf 3557187619) (lf 9298077843139431333934) (lf 3557187619) (lf 3557187619)) (node (lf 132505178579145) (lf 1022405086275698708) (lf 132505178579145) (lf 132505178579145)) (node (lf 16174948529) (lf 7674638246268285353998) (lf 16174948529) (lf 16174948529))) (node (node (lf 14832328853) (lf 1008905281503756340) (lf 8191345265104976052286) (lf 14832328853)) (node (lf 16711622825) (lf 8265123228703135580212) (lf 16711622825) (lf 16711622825)) (node (lf 52233044189259) (lf 1130522264463933472) (lf 52233044189259) (lf 52233044189259)) (node (lf 16712016057) (lf 990873288056471572) (lf 16712016057) (lf 16712016057))) (node (node (lf 99517413531813) (lf 16644087928) (lf 99517413531813) (lf 99517413531813)) (node (lf 55530236715075) (lf 139651667968076) (lf 55530236715075) (lf 55530236715075)) (node (lf 53332287299617) (lf 1022438074443595838) (lf 53332287299617) (lf 53332287299617)) (node (lf 3326221) (lf 7969930271034297679894) (lf 3326221) (lf 3326221)))))) (node (node (node (node (node (lf 90119) (lf 3195157) (lf 8191327228716233981974) (lf 90119)) (node (lf 810742502202318980) (lf 16912539772) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 918844288368394372) (lf 1135019264605716556) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 123710025212113) (lf 1022431477776384068) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 1646745) (lf 3260753) (lf 891800691847692320) (lf 1646745)) (node (lf 130304007577765) (lf 102266124582956) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306155323589) (lf 9298194960918998990938) (lf 130306155323589) (lf 130306155323589)) (node (lf 2056431) (lf 7969849200743446724620) (lf 2056431) (lf 2056431))) (node (node (lf 10403111059) (lf 3383707) (lf 7969822198936891752496) (lf 10403111059)) (node (lf 12148170915) (lf 11677761582) (lf 12148170915) (lf 12148170915)) (node (lf 132506252353681) (lf 1022421578950361108) (lf 132506252353681) (lf 132506252353681)) (node (lf 974931) (lf 7010591488410552565774) (lf 974931) (lf 974931))) (node (node (lf 14832279693) (lf 1080962875676033076) (lf 8191327254005001420868) (lf 14832279693)) (node (lf 16711622825) (lf 8855446060660679245876) (lf 16711622825) (lf 16711622825)) (node (lf 104576584816600607743361050) (lf 127554087051296) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1040507) (lf 8117504222524730900500) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1335435) (lf 3227941) (lf 7010555466210603302938) (lf 1335435)) (node (lf 3288670247) (lf 119855827943514) (lf 3288670247) (lf 3288670247)) (node (lf 4899528773) (lf 131956025983066) (lf 4899528773) (lf 4899528773)) (node (lf 15101272225) (lf 1022438076188426328) (lf 15101272225) (lf 15101272225))) (node (node (lf 1155085) (lf 3195229) (lf 1044942876427452448) (lf 1155085)) (node (lf 91277957943850287122169870) (lf 123156845821996) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14027415695) (lf 9298276032309361573990) (lf 14027415695) (lf 14027415695)) (node (lf 7315693613) (lf 6124994650483552600078) (lf 7315693613) (lf 7315693613))) (node (node (lf 10256777027746147745798) (lf 11543814188) (lf 8117540266714912718896) (lf 10256777027746147745798)) (node (lf 101716973740197) (lf 9150566940944269787182) (lf 101716973740197) (lf 101716973740197)) (node (lf 48934106488855) (lf 1022425977131155478) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056403) (lf 1044943974731137038) (lf 2056403) (lf 2056403))) (node (node (lf 6375858209) (lf 1135009369739460666) (lf 6375858209) (lf 6375858209)) (node (lf 33539064504365) (lf 918836585276473402) (lf 33539064504365) (lf 33539064504365)) (node (lf 68725987057755) (lf 1022425978204897318) (lf 68725987057755) (lf 68725987057755)) (node (lf 2089087) (lf 8191048005539336503318) (lf 2089087) (lf 2089087)))) (node (node (node (lf 188423) (lf 3309873) (lf 6125057710773940551712) (lf 188423)) (node (lf 1400875) (lf 1117019160485757030) (lf 1400875) (lf 1400875)) (node (lf 8560262142083443769540) (lf 136354877866086) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 108203214782563297027211302) (lf 5903633720499123699724) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 11745239183) (lf 3457383) (lf 792723698397610020) (lf 11745239183)) (node (lf 8781505959783715651726) (lf 8855446056262632734764) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1071971074081079438) (lf 1022431474018287628) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 8523735087) (lf 7231817309306648477710) (lf 8523735087) (lf 8523735087))) (node (node (lf 10805780631) (lf 1135001673158066220) (lf 8191345261806441168952) (lf 10805780631)) (node (lf 12416508055) (lf 102266661453876) (lf 12416508055) (lf 12416508055)) (node (lf 8191327264458147414166) (lf 1022424877887946778) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 138555110105268) (lf 1044917586854330388) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 6509830169) (lf 1080976069815566412) (lf 6509830169) (lf 6509830169)) (node (lf 2089151) (lf 9298122885732774887482) (lf 2089151) (lf 2089151)) (node (lf 6510338139) (lf 1022421581366280248) (lf 6510338139) (lf 6510338139)) (node (lf 16980582641) (lf 8191093041535610290198) (lf 16980582641) (lf 16980582641)))) (node (node (node (lf 335897) (lf 3350935) (lf 1044926383752790048) (lf 335897)) (node (lf 12550758539) (lf 7527055302971760164908) (lf 12550758539) (lf 12550758539)) (node (lf 44535388921925) (lf 8855446079352376918102) (lf 44535388921925) (lf 44535388921925)) (node (lf 909421) (lf 7010501415318493364236) (lf 909421) (lf 909421))) (node (node (lf 11879456911) (lf 3375481) (lf 1044939578160955428) (lf 11879456911)) (node (lf 11879702673) (lf 102266258800686) (lf 11879702673) (lf 11879702673)) (node (lf 12396716473473078722576) (lf 1022413881966198798) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 132507192074449) (lf 8117288046444081840142) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12550627475) (lf 1135002772669693998) (lf 999917870841004092) (lf 12550627475)) (node (lf 1405154423310975000) (lf 123157382692916) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 136904298930391) (lf 1022418281220735008) (lf 136904298930391) (lf 136904298930391)) (node (lf 2023639) (lf 1044925283435839508) (lf 2023639) (lf 2023639))) (node (node (lf 12013887651) (lf 1089636) (lf 12013887651) (lf 12013887651)) (node (lf 104465954111648) (lf 9298276008120105762874) (lf 104465954111648) (lf 104465954111648)) (node (lf 1144037465621479638) (lf 124809334456380) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3178761) (lf 127553415643158) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 155659) (lf 3326229) (lf 1044957169407737878) (lf 155659)) (node (lf 88859811084653856798556166) (lf 17046757502) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1630279) (lf 9372062994310682837068) (lf 1630279) (lf 1630279)) (node (lf 15101321433) (lf 127558584139844) (lf 15101321433) (lf 15101321433))) (node (node (lf 1006739467) (lf 3424599) (lf 999887084515196960) (lf 1006739467)) (node (lf 1062946280693907620) (lf 8855274919476792344620) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 130306155323533) (lf 9372026973210245202010) (lf 130306155323533) (lf 130306155323533)) (node (lf 1859755) (lf 7969930265536739541004) (lf 1859755) (lf 1859755))) (node (node (lf 14161240211) (lf 3506559) (lf 855780690384879664) (lf 14161240211)) (node (lf 1466515) (lf 138550143057966) (lf 1466515) (lf 1466515)) (node (lf 5839151171) (lf 1022435872601735188) (lf 5839151171) (lf 5839151171)) (node (lf 679987) (lf 1044936278149627918) (lf 679987) (lf 679987))) (node (node (lf 120957017735308) (lf 1144013270325116980) (lf 1044953874094030918) (lf 120957017735308)) (node (lf 94905178124558541550665770) (lf 1080962874132430900) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 122610379350171) (lf 124805576097828) (lf 122610379350171) (lf 122610379350171)) (node (lf 2089211) (lf 8191345242015231868948) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1597603) (lf 3211559) (lf 936833390257602586) (lf 1597603)) (node (lf 3825606697) (lf 1117012563415990362) (lf 3825606697) (lf 3825606697)) (node (lf 5973286981) (lf 15033204832) (lf 5973286981) (lf 5973286981)) (node (lf 843875) (lf 1130525566756962392) (lf 843875) (lf 843875))) (node (node (lf 81000834017446539126980612) (lf 3473761) (lf 1044943975939096608) (lf 81000834017446539126980612)) (node (lf 105015240155303) (lf 136350985551916) (lf 105015240155303) (lf 105015240155303)) (node (lf 16040845521) (lf 1022398488668962828) (lf 16040845521) (lf 16040845521)) (node (lf 16175177933) (lf 7010438366023221690382) (lf 16175177933) (lf 16175177933))) (node (node (lf 1253401) (lf 981879285692973100) (lf 936849882932019256) (lf 1253401)) (node (lf 134702591025317) (lf 9298167915131978907694) (lf 134702591025317) (lf 134702591025317)) (node (lf 103367511432038939215151126) (lf 1022438071759241238) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1728691) (lf 8117540248023215046670) (lf 1728691) (lf 1728691))) (node (node (lf 4228079631) (lf 13690830855) (lf 4228079631) (lf 4228079631)) (node (lf 1423171021246464044) (lf 119859250413626) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 123709890977997) (lf 127558583894054) (lf 123709890977997) (lf 123709890977997)) (node (lf 14093884496544902398014) (lf 6493974572352735019030) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1237127) (lf 3227961) (lf 7010501426313609642016) (lf 1237127)) (node (lf 3959808043) (lf 1135039056419192944) (lf 3959808043) (lf 3959808043)) (node (lf 6107521035) (lf 138554572243056) (lf 6107521035) (lf 6107521035)) (node (lf 8781695141208057757862) (lf 8191029985643268849676) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1140973581) (lf 3539307) (lf 1044931881579446308) (lf 1140973581)) (node (lf 62125695688749) (lf 1144008871808630828) (lf 62125695688749) (lf 62125695688749)) (node (lf 1712209) (lf 1130525561656688652) (lf 1712209) (lf 1712209)) (node (lf 17114718439) (lf 8117261024846317568014) (lf 17114718439) (lf 17114718439))) (node (node (lf 12416393365) (lf 918829990421299246) (lf 936853181466918972) (lf 12416393365)) (node (lf 12819161239) (lf 8855274923874838855732) (lf 12819161239) (lf 12819161239)) (node (lf 9076798001593970114710) (lf 1022435873004388378) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147479) (lf 6789122476433113088020) (lf 8121147479) (lf 8121147479))) (node (node (lf 15100813465) (lf 1135019265344110668) (lf 15100813465) (lf 15100813465)) (node (lf 140200551866543) (lf 9298140900131284402234) (lf 140200551866543) (lf 140200551866543)) (node (lf 69825364451415) (lf 1022435875017654328) (lf 69825364451415) (lf 69825364451415)) (node (lf 2072801) (lf 8191147084731138834454) (lf 2072801) (lf 2072801)))) (node (node (node (lf 1187975) (lf 3260741) (lf 7969786161343779700768) (lf 1187975)) (node (lf 33538393350181) (lf 6862999537914772619308) (lf 33538393350181) (lf 33538393350181)) (node (lf 51132727140421) (lf 9150621006130030886998) (lf 51132727140421) (lf 51132727140421)) (node (lf 909387) (lf 7010555458514021908492) (lf 909387) (lf 909387))) (node (node (lf 14027071633) (lf 3473785) (lf 1044956070835617828) (lf 14027071633)) (node (lf 16174686381) (lf 9297996778346138517550) (lf 16174686381) (lf 16174686381)) (node (lf 14027432081) (lf 1022431474152505358) (lf 14027432081) (lf 14027432081)) (node (lf 132507057856721) (lf 738668408241160206) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14698373275) (lf 12080021509) (lf 7969930293024530235454) (lf 14698373275)) (node (lf 1515701) (lf 136351522422836) (lf 1515701) (lf 1515701)) (node (lf 1117015867454570696) (lf 1022421579755667488) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 13872496543863466033208) (lf 1044931880505704468) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 55528357437477) (lf 15436128358) (lf 55528357437477) (lf 55528357437477)) (node (lf 5570601027) (lf 119860458373196) (lf 5570601027) (lf 5570601027)) (node (lf 53332690051105) (lf 1022424880303865918) (lf 53332690051105) (lf 53332690051105)) (node (lf 3293449) (lf 8191210135125922136086) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490079) (lf 7010483408616565243930) (lf 77978150488493595035746308)) (node (lf 15503532199) (lf 1035945571099918422) (lf 15503532199) (lf 15503532199)) (node (lf 15503794375) (lf 14362116182) (lf 15503794375) (lf 15503794375)) (node (lf 123709890961617) (lf 127558584156230) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 11476770955) (lf 3227993) (lf 7674701306558673305632) (lf 11476770955)) (node (lf 1062946280693858444) (lf 112161729380396) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8707854109071898132676) (lf 9298194964217533874272) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9224444023323630321834) (lf 8191345237617185357836) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1243006692703223812) (lf 783720902088310828) (lf 127555160473648) (lf 1243006692703223812)) (node (lf 33538930286643) (lf 8855401021365870575662) (lf 33538930286643) (lf 33538930286643)) (node (lf 14430134419) (lf 127558583746580) (lf 14430134419) (lf 14430134419)) (node (lf 2007267) (lf 999877188910546958) (lf 2007267) (lf 2007267))) (node (node (lf 2214813711) (lf 12483354682) (lf 8191327260602071187536) (lf 2214813711)) (node (lf 94905178124557991190806554) (lf 9371981916323250487348) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 122610245001371) (lf 1022431475628900388) (lf 122610245001371) (lf 122610245001371)) (node (lf 68727329235005) (lf 6789095455934860443670) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 303109) (lf 3440941) (lf 7674701303260138422298) (lf 303109)) (node (lf 15637749927) (lf 123154362826848) (lf 15637749927) (lf 15637749927)) (node (lf 14564270279) (lf 138553498501216) (lf 14564270279) (lf 14564270279)) (node (lf 1859747) (lf 127558584336476) (lf 1859747) (lf 1859747))) (node (node (lf 112711552835723) (lf 3391845) (lf 1044949473497317408) (lf 112711552835723)) (node (lf 105015105904807) (lf 8265105209906579554348) (lf 105015105904807) (lf 105015105904807)) (node (lf 13624729743) (lf 1022407284762116108) (lf 13624729743) (lf 13624729743)) (node (lf 15906480301) (lf 7969669057857863204878) (lf 15906480301) (lf 15906480301))) (node (node (lf 5972893719) (lf 94566926286892) (lf 8191210153817619808312) (lf 5972893719)) (node (lf 1098979476296319140) (lf 1144009971320258606) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 135804653084887) (lf 1022405086678351898) (lf 135804653084887) (lf 135804653084887)) (node (lf 8121131109) (lf 1044956069359222798) (lf 8121131109) (lf 8121131109))) (node (node (lf 6375530511) (lf 981896877879017548) (lf 6375530511) (lf 6375530511)) (node (lf 4228341807) (lf 131953878499386) (lf 4228341807) (lf 4228341807)) (node (lf 16980353243) (lf 1022425978875985968) (lf 16980353243) (lf 16980353243)) (node (lf 17114718431) (lf 7231844335302459260950) (lf 17114718431) (lf 17114718431)))) (node (node (node (lf 139271) (lf 3391803) (lf 8117306070738196004896) (lf 139271)) (node (lf 11745468587) (lf 1144046255808168048) (lf 11745468587) (lf 11745468587)) (node (lf 14698520779) (lf 139654889193596) (lf 14698520779) (lf 14698520779)) (node (lf 136904835915977) (lf 720652910220017676) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 2214731789) (lf 3441009) (lf 1044936279626022948) (lf 2214731789)) (node (lf 62125695672337) (lf 6862999539014284247086) (lf 62125695672337) (lf 62125695672337)) (node (lf 53331750395921) (lf 1130485979371716622) (lf 53331750395921) (lf 53331750395921)) (node (lf 17114718383) (lf 6493974567954688507918) (lf 17114718383) (lf 17114718383))) (node (node (lf 14564139161) (lf 963865986829303854) (lf 127556100014140) (lf 14564139161)) (node (lf 1107989974287270054) (lf 112162266251316) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 66526426882073) (lf 1022439171539320858) (lf 66526426882073) (lf 66526426882073)) (node (lf 16712130791) (lf 8117288049742616723476) (lf 16712130791) (lf 16712130791))) (node (node (lf 2617548835) (lf 14630821978) (lf 2617548835) (lf 2617548835)) (node (lf 1564857) (lf 9298167921729048674362) (lf 1564857) (lf 1564857)) (node (lf 123710025195735) (lf 127558584041528) (lf 123710025195735) (lf 123710025195735)) (node (lf 1144052860462170336) (lf 8117396137233185439766) (lf 1144052860462170336) (lf 1144052860462170336)))) (node (node (node (lf 1187973) (lf 3260743) (lf 828750296393383968) (lf 1187973)) (node (lf 90673421238059478307651620) (lf 8043591158634331406380) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 100344827939109294114947140) (lf 9372081014206750490710) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 614443) (lf 1044931879968833548) (lf 614443) (lf 614443))) (node (node (lf 1543675923) (lf 3375485) (lf 1044936279760240678) (lf 1543675923)) (node (lf 8855234388183685070992) (lf 918829988206706734) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 15101206673) (lf 1130525561790906382) (lf 15101206673) (lf 15101206673)) (node (lf 16175145169) (lf 7969741115451901263886) (lf 16175145169) (lf 16175145169))) (node (node (lf 10805797005) (lf 963869285229969460) (lf 8117540274411494113342) (lf 10805797005)) (node (lf 1515689) (lf 8265105214304626065460) (lf 1515689) (lf 1515689)) (node (lf 9150593986187843141784) (lf 1022431475360464928) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 16712114393) (lf 855765297222090772) (lf 16712114393) (lf 16712114393))) (node (node (lf 88255274378863047984037892) (lf 16107217008) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14161584323) (lf 131955086458956) (lf 14161584323) (lf 14161584323)) (node (lf 53332555800657) (lf 972881979761164350) (lf 53332555800657) (lf 53332555800657)) (node (lf 3244301) (lf 8191237156723686408214) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1204359) (lf 3277089) (lf 7969714100451206758426) (lf 1204359)) (node (lf 15503581351) (lf 1135024762768031830) (lf 15503581351) (lf 15503581351)) (node (lf 127008023044291) (lf 139652339056726) (lf 127008023044291) (lf 127008023044291)) (node (lf 123709890896033) (lf 1130524466708447312) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 13624270987) (lf 3440987) (lf 1044939577892519968) (lf 13624270987)) (node (lf 26941189316623) (lf 9298077842039919706156) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707854107422429315212) (lf 1144046255204073572) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584194637) (lf 8191020979543525720078) (lf 7584194637) (lf 7584194637))) (node (node (lf 12147957909) (lf 918828890909671468) (lf 7969930285327948841008) (lf 12147957909)) (node (lf 31339638464533) (lf 8265123225404600696878) (lf 31339638464533) (lf 31339638464533)) (node (lf 1761367) (lf 1130491477466808342) (lf 1761367) (lf 1761367)) (node (lf 2023651) (lf 8117423154432903200782) (lf 2023651) (lf 2023651))) (node (node (lf 4228128791) (lf 1080966174210916410) (lf 8191345279398627213400) (lf 4228128791)) (node (lf 1126004372998078618) (lf 9372080995515052818484) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9224362949183415074970) (lf 127558583877668) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 14020088513050138345532) (lf 7305604289999667413014) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 1351813) (lf 3457327) (lf 1044939577489866778) (lf 1351813)) (node (lf 12416589993) (lf 1135030260460388448) (lf 12416589993) (lf 12416589993)) (node (lf 15638012101) (lf 16643981412) (lf 15638012101) (lf 15638012101)) (node (lf 107598678076771388835266596) (lf 6051171644292049518604) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 7527046280383705464964) (lf 3539301) (lf 8191345248612301635616) (lf 7527046280383705464964)) (node (lf 131404458745999) (lf 8855419034664868462636) (lf 131404458745999) (lf 131404458745999)) (node (lf 16040648847) (lf 124803965485068) (lf 16040648847) (lf 16040648847)) (node (lf 8523751535) (lf 5903651735997144842254) (lf 8523751535) (lf 8523751535))) (node (node (lf 3825475609) (lf 1080958477629521964) (lf 1044949475107930168) (lf 3825475609)) (node (lf 1098979476296204436) (lf 9298276001523035996206) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 122609976631447) (lf 1022418280818081818) (lf 122609976631447) (lf 122609976631447)) (node (lf 7852564533) (lf 6789077440436839301140) (lf 7852564533) (lf 7852564533))) (node (node (lf 10551960982613844508686) (lf 1008918475777507404) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 1564859) (lf 8043744288718243676218) (lf 1564859) (lf 1564859)) (node (lf 1135030266232520908) (lf 1022439173015715888) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 2089209) (lf 8117288050842128351254) (lf 2089209) (lf 2089209)))) (node (node (node (lf 598021) (lf 3195197) (lf 7010510433512864399392) (lf 598021)) (node (lf 11745452195) (lf 1144052852743716988) (lf 11745452195) (lf 11745452195)) (node (lf 1663115) (lf 9150566962934502342742) (lf 1663115) (lf 1663115)) (node (lf 1080992019110232232) (lf 7969714092754625363980) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 5436088337) (lf 3359091) (lf 972867685371576356) (lf 5436088337)) (node (lf 11216124826914660876304) (lf 810743597149618222) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 12396716473473078755400) (lf 1022405085873045518) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 1657386792662171696) (lf 7231844330904412749838) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 6107127827) (lf 1080959577006932014) (lf 990906273405468732) (lf 6107127827)) (node (lf 1107989973884518550) (lf 9298077846437966217268) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 12691900403601495359512) (lf 1022407286104293408) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 17114783959) (lf 7010501419716539875348) (lf 17114783959) (lf 17114783959))) (node (node (lf 11476967587) (lf 15033475168) (lf 11476967587) (lf 11476967587)) (node (lf 12416589985) (lf 1135009369001066554) (lf 12416589985) (lf 12416589985)) (node (lf 14967070935) (lf 124808529051708) (lf 14967070935) (lf 14967070935)) (node (lf 3293443) (lf 936831191234347030) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1253521) (lf 3457357) (lf 8191183119025716002848) (lf 1253521)) (node (lf 97318390292645) (lf 8855247897879028072492) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724082829) (lf 9371954915616207143002) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056429) (lf 8117396131735627300876) (lf 2056429) (lf 2056429))) (node (node (lf 10134659219) (lf 3473789) (lf 8191327237512327004198) (lf 10134659219)) (node (lf 3959840803) (lf 9371864819434403758126) (lf 3959840803) (lf 3959840803)) (node (lf 132506252353741) (lf 1022407285298987028) (lf 132506252353741) (lf 132506252353741)) (node (lf 8892402629997261095088) (lf 7969786151448175050766) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14832328845) (lf 1008905279020367879) (lf 1044956072580448318) (lf 14832328845)) (node (lf 12416622761) (lf 8855419039062914973748) (lf 12416622761) (lf 12416622761)) (node (lf 52233044189211) (lf 1022438072430329888) (lf 52233044189211) (lf 52233044189211)) (node (lf 16711884985) (lf 999880487445430292) (lf 16711884985) (lf 16711884985))) (node (node (lf 6641602578041397330052) (lf 16644104312) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 55530505150531) (lf 9371927886321861476428) (lf 55530505150531) (lf 55530505150531)) (node (lf 12986944728738600517712) (lf 1022439173955239998) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3162383) (lf 8117504223624242528278) (lf 3162383) (lf 3162383)))))) (node (node (node (node (node (lf 155655) (lf 3227925) (lf 1044953870872805398) (lf 155655)) (node (lf 1368103) (lf 17046683653) (lf 1368103) (lf 1368103)) (node (lf 109964384813188) (lf 1144026463994675276) (lf 109964384813188) (lf 109964384813188)) (node (lf 15101321437) (lf 1022435875822960708) (lf 15101321437) (lf 15101321437))) (node (node (lf 1646761) (lf 3342673) (lf 936836688792485920) (lf 1646761)) (node (lf 130304007577741) (lf 7896044227642150830124) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724033677) (lf 9371981937213971415130) (lf 114912724033677) (lf 114912724033677)) (node (lf 1958091) (lf 8191210129628363997196) (lf 1958091) (lf 1958091))) (node (node (lf 12013723795) (lf 3408255) (lf 8117396151526836600880) (lf 12013723795)) (node (lf 12148170899) (lf 126455514972206) (lf 12148170899) (lf 12148170899)) (node (lf 8855446076609772716176) (lf 1022424877485293588) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 974899) (lf 7969822180245194080270) (lf 974899) (lf 974899))) (node (node (lf 87971266199692) (lf 1116991672560844852) (lf 1044953873959813188) (lf 87971266199692)) (node (lf 16711622809) (lf 9298167918430513791028) (lf 16711622809) (lf 16711622809)) (node (lf 104576584825607806998102042) (lf 127558583844896) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1007707) (lf 8117540251321749930004) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1597579) (lf 3260709) (lf 7969786158045244817434) (lf 1597579)) (node (lf 3825541159) (lf 1035947770123173978) (lf 3825541159) (lf 3825541159)) (node (lf 5436416071) (lf 136354072559706) (lf 5436416071) (lf 5436416071)) (node (lf 15101206689) (lf 1130524467245318232) (lf 15101206689) (lf 15101206689))) (node (node (lf 42334217707533) (lf 3318163) (lf 7674737335355692335136) (lf 42334217707533)) (node (lf 91277957943849737030778894) (lf 11543543852) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14966988999) (lf 9298276037806919712880) (lf 14966988999) (lf 14966988999)) (node (lf 8389501005) (lf 6493929531958414721038) (lf 8389501005) (lf 8389501005))) (node (node (lf 14429659287) (lf 11543085063) (lf 8191327243009885143088) (lf 14429659287)) (node (lf 101716973740181) (lf 9298140893534214635566) (lf 101716973740181) (lf 101716973740181)) (node (lf 52232641372183) (lf 1022431474689376278) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056371) (lf 7969930266636251168782) (lf 2056371) (lf 2056371))) (node (node (lf 1812127759) (lf 1144016568389681157) (lf 1812127759) (lf 1812127759)) (node (lf 68723570860085) (lf 9150503897146556252218) (lf 68723570860085) (lf 68723570860085)) (node (lf 68725718605901) (lf 1022431475763118118) (lf 68725718605901) (lf 68725718605901)) (node (lf 69826438225983) (lf 1044919786011836438) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 319495) (lf 3473717) (lf 6493992592248802672672) (lf 319495)) (node (lf 3154485291) (lf 1135033558995271782) (lf 3154485291) (lf 3154485291)) (node (lf 1663051) (lf 138553901154406) (lf 1663051) (lf 1663051)) (node (lf 128108608413863) (lf 7231799293808627335180) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 11745222795) (lf 3359083) (lf 7010555471708161441828) (lf 11745222795)) (node (lf 8781505959783715618958) (lf 9298167914032467279916) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1071978771065159822) (lf 1022435872064864268) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 16175194343) (lf 7305604285601620901902) (lf 16175194343) (lf 16175194343))) (node (node (lf 12416393367) (lf 1144008872278605868) (lf 1044956072177795128) (lf 12416393367)) (node (lf 16577405079) (lf 7896044232040197341236) (lf 16577405079) (lf 16577405079)) (node (lf 9076798002144061571222) (lf 1022431474957811738) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023543) (lf 5903651739295679725588) (lf 2023543) (lf 2023543))) (node (node (lf 6509830161) (lf 1117004866700378188) (lf 6509830161) (lf 6509830161)) (node (lf 17114325167) (lf 9371909862027747311674) (lf 17114325167) (lf 17114325167)) (node (lf 69825498701911) (lf 1022424879901212728) (lf 69825498701911) (lf 69825498701911)) (node (lf 2072825) (lf 7969741119849947774998) (lf 2072825) (lf 2072825)))) (node (node (node (lf 598041) (lf 3547567) (lf 6789194540624220913696) (lf 598041)) (node (lf 6862972516324592599178) (lf 95669054717996) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 51132727140427) (lf 9298167937122211463254) (lf 51132727140427) (lf 51132727140427)) (node (lf 893003) (lf 7674584201973245181964) (lf 893003) (lf 893003))) (node (node (lf 14026940559) (lf 3408249) (lf 8117504231320823922724) (lf 14026940559)) (node (lf 16174686383) (lf 8264979110216524578862) (lf 16174686383) (lf 16174686383)) (node (lf 14027432137) (lf 124804099702798) (lf 14027432137) (lf 14027432137)) (node (lf 16175194321) (lf 8191075022739054264334) (lf 16175194321) (lf 16175194321))) (node (node (lf 14698111123) (lf 837768495663366196) (lf 999920069864292412) (lf 14698111123)) (node (lf 1405189058262892584) (lf 12080414772) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 123709622509721) (lf 1130504672277626912) (lf 123709622509721) (lf 123709622509721)) (node (lf 2039929) (lf 6789194534027151147028) (lf 2039929) (lf 2039929))) (node (node (lf 8338730055520019054755) (lf 819207) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1597507) (lf 9372062984415078187066) (lf 1597507) (lf 1597507)) (node (lf 1843297) (lf 124809468690492) (lf 1843297) (lf 1843297)) (node (lf 3211529) (lf 7674701301061115166742) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 286731) (lf 3162391) (lf 6493974574551758274586) (lf 286731)) (node (lf 10847144904496058220550) (lf 981902375571374166) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 56630687883331) (lf 9372081008709192351820) (lf 56630687883331) (lf 56630687883331)) (node (lf 15101321425) (lf 1022431477910601798) (lf 15101321425) (lf 15101321425))) (node (node (lf 1812045835) (lf 3490135) (lf 127554086731808) (lf 1812045835)) (node (lf 8707655931444491223180) (lf 9150422824656682041388) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 121509793800333) (lf 9298276025712291807322) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056395) (lf 8191291194421656813580) (lf 2056395) (lf 2056395))) (node (node (lf 7748434236364146507923) (lf 3539327) (lf 936845484885508144) (lf 7748434236364146507923)) (node (lf 12550824099) (lf 139649654702126) (lf 12550824099) (lf 12550824099)) (node (lf 5839151123) (lf 1022438071625023508) (lf 5839151123) (lf 5839151123)) (node (lf 111830139851395718072385586) (lf 855761998687207438) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 120956615032972) (lf 918836587491065914) (lf 8191345269503022563398) (lf 120956615032972)) (node (lf 94905178124558541550665754) (lf 1144013269855141940) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 121510733373595) (lf 1022421580024102948) (lf 121510733373595) (lf 121510733373595)) (node (lf 2056411) (lf 1044957169273520148) (lf 2056411) (lf 2056411)))) (node (node (node (lf 7158066364012550996100) (lf 3227943) (lf 972862187813437466) (lf 7158066364012550996100)) (node (lf 11342766245) (lf 1135026961791287386) (lf 11342766245) (lf 11342766245)) (node (lf 5973352521) (lf 126458870415456) (lf 5973352521) (lf 5973352521)) (node (lf 811075) (lf 127558584303704) (lf 811075) (lf 811075))) (node (node (lf 9887797121270329483268) (lf 3490145) (lf 7969930276531855818784) (lf 9887797121270329483268)) (node (lf 97318524477583) (lf 138550008840236) (lf 97318524477583) (lf 97318524477583)) (node (lf 14966988943) (lf 1022399588180606988) (lf 14966988943) (lf 14966988943)) (node (lf 16175177901) (lf 7231799294908138962958) (lf 16175177901) (lf 16175177901))) (node (node (lf 1677910037) (lf 981879285827190828) (lf 990893079265771576) (lf 1677910037)) (node (lf 134702591025301) (lf 9371954891426951331886) (lf 134702591025301) (lf 134702591025301)) (node (lf 122610110882003) (lf 1022439171270885398) (lf 122610110882003) (lf 122610110882003)) (node (lf 9224480056518695862450) (lf 8191327224318187470862) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 6375563279) (lf 13691314252) (lf 6375563279) (lf 6375563279)) (node (lf 1423205656064114732) (lf 123157785346106) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 15101305051) (lf 1022418282294476848) (lf 15101305051) (lf 15101305051)) (node (lf 14093884496544365527102) (lf 6789122477532624715798) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1368199) (lf 3277113) (lf 7231862355198526914592) (lf 1368199)) (node (lf 3154468875) (lf 1135039055815114759) (lf 3154468875) (lf 3154468875)) (node (lf 12175256454401242972170) (lf 139654083887216) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 9076843046387410583718) (lf 7969687071156861091852) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 2214731791) (lf 3285391) (lf 7010591500505180471332) (lf 2214731791)) (node (lf 62125695688745) (lf 9298194935630231552044) (lf 62125695688745) (lf 62125695688745)) (node (lf 53331750395977) (lf 127558583681036) (lf 53331750395977) (lf 53331750395977)) (node (lf 1958119) (lf 8191048001141289992206) (lf 1958119) (lf 1958119))) (node (node (lf 14563877013) (lf 11678031918) (lf 972881979022753852) (lf 14563877013)) (node (lf 16577454247) (lf 9150422829054728552500) (lf 16577454247) (lf 16577454247)) (node (lf 1777753) (lf 1130522264061280282) (lf 1777753) (lf 1777753)) (node (lf 8523800679) (lf 720657308266528788) (lf 8523800679) (lf 8523800679))) (node (node (lf 1319057) (lf 1144026463994478597) (lf 1319057) (lf 1319057)) (node (lf 17114325167) (lf 9371927876426256826426) (lf 17114325167) (lf 17114325167)) (node (lf 6376087639) (lf 1022438074040942648) (lf 6376087639) (lf 6376087639)) (node (lf 2040049) (lf 1044931880639922198) (lf 2040049) (lf 2040049)))) (node (node (node (lf 1253511) (lf 3342661) (lf 8117360113933724549152) (lf 1253511)) (node (lf 26941055082509) (lf 7527082324569524437036) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388872717) (lf 9298194958719975735382) (lf 44535388872717) (lf 44535388872717)) (node (lf 909355) (lf 7969786150348663422988) (lf 909355) (lf 909355))) (node (node (lf 14027202705) (lf 3506553) (lf 8191147093527231856678) (lf 14027202705)) (node (lf 132503030833297) (lf 112161863598126) (lf 132503030833297) (lf 132503030833297)) (node (lf 15101206729) (lf 1022435872199081998) (lf 15101206729) (lf 15101206729)) (node (lf 132507057856689) (lf 7010501416418004992014) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 120409073868939) (lf 12080685108) (lf 8117504245614475083838) (lf 120409073868939)) (node (lf 12416622761) (lf 138550545711156) (lf 12416622761) (lf 12416622761)) (node (lf 1008925627905540248) (lf 1130507970812559392) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 16712130793) (lf 7010591491709087449108) (lf 16712130793) (lf 16712130793))) (node (node (lf 55528894308389) (lf 15435874311) (lf 55528894308389) (lf 55528894308389)) (node (lf 5033746499) (lf 123158993305676) (lf 5033746499) (lf 5033746499)) (node (lf 53332690018385) (lf 1022425979815510078) (lf 53332690018385) (lf 53332690018385)) (node (lf 3326217) (lf 1044939577221431318) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1138821) (lf 3522847) (lf 7231844337501482516506) (lf 1138821)) (node (lf 11745419427) (lf 1080981567239487574) (lf 11745419427) (lf 11745419427)) (node (lf 127008023060679) (lf 131955757547606) (lf 127008023060679) (lf 127008023060679)) (node (lf 15101305049) (lf 1022435876628267088) (lf 15101305049) (lf 15101305049))) (node (node (lf 13624254603) (lf 3277145) (lf 7969849211738563002400) (lf 13624254603)) (node (lf 1433647) (lf 7896125292435443646508) (lf 1433647) (lf 1433647)) (node (lf 8117504253868195217548) (lf 9298240000213807661152) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1941613) (lf 5534689832924518449166) (lf 1941613) (lf 1941613))) (node (node (lf 10182836929063844724740) (lf 810742499852582956) (lf 8191210149419573297200) (lf 10182836929063844724740)) (node (lf 31339638579237) (lf 9150548926545760272430) (lf 31339638579237) (lf 31339638579237)) (node (lf 14698569923) (lf 1022401787874983958) (lf 14698569923) (lf 14698569923)) (node (lf 2007251) (lf 127552878772238) (lf 2007251) (lf 2007251))) (node (node (lf 4228128795) (lf 981886979388424197) (lf 1044953874765119568) (lf 4228128795)) (node (lf 105015911276699) (lf 9298239976024551850036) (lf 105015911276699) (lf 105015911276699)) (node (lf 9224371956933029675210) (lf 1022435873675477028) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 14020088513050675347548) (lf 693636810013884438) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 565253) (lf 3457325) (lf 7969849208440028119066) (lf 565253)) (node (lf 11879653541) (lf 1080987064797626464) (lf 11879653541) (lf 11879653541)) (node (lf 15638012103) (lf 139653010145376) (lf 15638012103) (lf 15638012103)) (node (lf 13134604257418382426180) (lf 127558584352862) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 11611021453) (lf 3424613) (lf 8117540257918819696672) (lf 11611021453)) (node (lf 96218744414351) (lf 9298122878036193493036) (lf 96218744414351) (lf 96218744414351)) (node (lf 14966939791) (lf 1022408384273760268) (lf 14966939791) (lf 14966939791)) (node (lf 1135039063399170220) (lf 8117243010447808053262) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 2214797333) (lf 1035922479140667399) (lf 7674728341350577111096) (lf 2214797333)) (node (lf 1098979476296319124) (lf 8855473078959908634670) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 122610110881943) (lf 1130491477735243802) (lf 122610110881943) (lf 122610110881943)) (node (lf 8121131061) (lf 1044957168870866958) (lf 8121131061) (lf 8121131061))) (node (node (lf 6375858199) (lf 981896878013235276) (lf 6375858199) (lf 6375858199)) (node (lf 69823216705583) (lf 136351925076026) (lf 69823216705583) (lf 69823216705583)) (node (lf 15101305037) (lf 1022431476434206768) (lf 15101305037) (lf 15101305037)) (node (lf 17114587327) (lf 7305631311597431685142) (lf 17114587327) (lf 17114587327)))) (node (node (node (lf 204807) (lf 3440955) (lf 8191093047033168429088) (lf 204807)) (node (lf 11611234467) (lf 1135043454465704056) (lf 11611234467) (lf 11611234467)) (node (lf 13758980235) (lf 8265123247394833252438) (lf 13758980235) (lf 13758980235)) (node (lf 136904835915945) (lf 7010483400919983849484) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 3288473613) (lf 3457393) (lf 855774093315112996) (lf 3288473613)) (node (lf 11215841098488869093392) (lf 98967723868206) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 62127843418129) (lf 1022401787338113038) (lf 62127843418129) (lf 62127843418129)) (node (lf 1958063) (lf 6789122473134578204686) (lf 1958063) (lf 1958063))) (node (node (lf 7969822190145161576596) (lf 981880385338818606) (lf 127556502716476) (lf 7969822190145161576596)) (node (lf 1107989974287270038) (lf 8043699249423435006004) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 66526963769417) (lf 1130525562596212762) (lf 66526963769417) (lf 66526963769417)) (node (lf 16712130775) (lf 8191075026037589147668) (lf 16712130775) (lf 16712130775))) (node (node (lf 2885984291) (lf 14630469639) (lf 2885984291) (lf 2885984291)) (node (lf 12819243169) (lf 9371954898024021098554) (lf 12819243169) (lf 12819243169)) (node (lf 15101321435) (lf 124807320944700) (lf 15101321435) (lf 15101321435)) (node (lf 3162371) (lf 8191183113528157863958) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1253509) (lf 3293511) (lf 7010591498306157215776) (lf 1253509)) (node (lf 90673421184014633310388236) (lf 8264952087519248678956) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 100344237589254090412032012) (lf 1008926170010091610) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 109412288176133264657432618) (lf 7231952416195958210572) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1812111379) (lf 3391869) (lf 8191210143922015158310) (lf 1812111379)) (node (lf 1466419) (lf 8486421103894734667822) (lf 1466419) (lf 1466419)) (node (lf 16174948497) (lf 127558583697422) (lf 16174948497) (lf 16174948497)) (node (lf 16175145137) (lf 792711603769704462) (lf 16175145137) (lf 16175145137))) (node (node (lf 14832378011) (lf 981883683739484212) (lf 8191327250706466537534) (lf 14832378011)) (node (lf 1515673) (lf 9298122882434240004148) (lf 1515673) (lf 1515673)) (node (lf 1117015867454455960) (lf 1130517866417356832) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 136905641238745) (lf 936830091722719252) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 99517145063587) (lf 16107044871) (lf 99517145063587) (lf 99517145063587)) (node (lf 8338874188302428700867) (lf 136353133035596) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332555800609) (lf 1022435875420307518) (lf 53332555800609) (lf 53332555800609)) (node (lf 3260685) (lf 8117459187627968741398) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1335431) (lf 3293473) (lf 8117288053041151606810) (lf 1335431)) (node (lf 8486285992611741450374) (lf 1135024762902249558) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15503909063) (lf 123159932829786) (lf 15503909063) (lf 15503909063)) (node (lf 15101304993) (lf 1022439175163199568) (lf 15101304993) (lf 15101304993))) (node (node (lf 11476885643) (lf 3473755) (lf 7674728328156437577760) (lf 11476885643)) (node (lf 34637904994319) (lf 9371864818334892130348) (lf 34637904994319) (lf 34637904994319)) (node (lf 8707854109071898083468) (lf 1135043453861691492) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584194605) (lf 1044916486940033038) (lf 7584194605) (lf 7584194605))) (node (node (lf 810731505810817156) (lf 918828887084204039) (lf 8117504237917893689392) (lf 810731505810817156)) (node (lf 33538661720085) (lf 981880382990008366) (lf 33538661720085) (lf 33538661720085)) (node (lf 48934106587207) (lf 1022408384944848918) (lf 48934106587207) (lf 48934106587207)) (node (lf 2023635) (lf 8191210130727875624974) (lf 2023635) (lf 2023635))) (node (node (lf 6375612439) (lf 1135009369000722437) (lf 1044956074325278808) (lf 6375612439)) (node (lf 1126004372998013082) (lf 112162668904506) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 9224371956382669815962) (lf 1022413883576811558) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852565098911132447113276) (lf 7674539171474529533974) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1613957) (lf 3211569) (lf 8191327230915257237530) (lf 1613957)) (node (lf 15637815465) (lf 126450683117575) (lf 15637815465) (lf 15637815465)) (node (lf 14564335817) (lf 16912449636) (lf 14564335817) (lf 14564335817)) (node (lf 1892455) (lf 6493893502061884063756) (lf 1892455) (lf 1892455))) (node (node (lf 1171471) (lf 3359079) (lf 1044956070567182368) (lf 1171471)) (node (lf 7010555477762724118670) (lf 9150566939844758159404) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16040845455) (lf 1022421578413490188) (lf 16040845455) (lf 16040845455)) (node (lf 7584210991) (lf 6493947546356924235790) (lf 7584210991) (lf 7584210991))) (node (node (lf 5972959257) (lf 1116987273641295879) (lf 8117540271112959230008) (lf 5972959257)) (node (lf 12416606359) (lf 9372062977818008420398) (lf 12416606359) (lf 12416606359)) (node (lf 135804653068487) (lf 124804905009178) (lf 135804653068487) (lf 135804653068487)) (node (lf 16980582645) (lf 675621311992741908) (lf 16980582645) (lf 16980582645))) (node (node (lf 10551960982613844475918) (lf 1035940073407561804) (lf 10551960982613844475918) (lf 10551960982613844475918)) (node (lf 12819325103) (lf 8265105217603160948794) (lf 12819325103) (lf 12819325103)) (node (lf 1826911) (lf 1130525564072607792) (lf 1826911) (lf 1826911)) (node (lf 17114734817) (lf 8191075027137100775446) (lf 17114734817) (lf 17114734817)))) (node (node (node (lf 204817) (lf 3244349) (lf 7969741125347505913888) (lf 204817)) (node (lf 12550791339) (lf 1144052852273938439) (lf 12550791339) (lf 12550791339)) (node (lf 14698504387) (lf 9298140915524447191126) (lf 14698504387) (lf 14698504387)) (node (lf 1117020816129196200) (lf 8117288045344570212364) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 5436219409) (lf 3391859) (lf 990882084149493796) (lf 5436219409)) (node (lf 11879702701) (lf 8855247898978539700270) (lf 11879702701) (lf 11879702701)) (node (lf 12396644407632368042000) (lf 1130491476929937422) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 13577312605488510795824) (lf 7305631307199385174030) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 3959644171) (lf 1080959577141149742) (lf 999913472794427452) (lf 3959644171)) (node (lf 1515577) (lf 9371864822732938641460) (lf 1515577) (lf 1515577)) (node (lf 103972048137830297584074776) (lf 747685505717813280) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2089207) (lf 7231862348601457147924) (lf 2089207) (lf 2089207))) (node (node (lf 12013838499) (lf 15033171975) (lf 12013838499) (lf 12013838499)) (node (lf 1515697) (lf 1144016568390025274) (lf 1515697) (lf 1515697)) (node (lf 140202699612375) (lf 138002668585020) (lf 140202699612375) (lf 140202699612375)) (node (lf 3416479) (lf 972859988790181910) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1384593) (lf 3490125) (lf 1044936279357587488) (lf 1384593)) (node (lf 97318390292621) (lf 9297969755648862617644) (lf 97318390292621) (lf 97318390292621)) (node (lf 112713566560397) (lf 1135026961187111002) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941707) (lf 855760899175579660) (lf 1941707) (lf 1941707))) (node (node (lf 10403094675) (lf 3506557) (lf 1044953871946547238) (lf 10403094675)) (node (lf 3959840787) (lf 117659421818926) (lf 3959840787) (lf 3959840787)) (node (lf 123709085556881) (lf 1022413882368851988) (lf 123709085556881) (lf 123709085556881)) (node (lf 974965) (lf 8117360104038119899150) (lf 974965) (lf 974965))) (node (node (lf 10805747853) (lf 98962757812231) (lf 1044957172092092478) (lf 10805747853)) (node (lf 12416622745) (lf 9298140896832749518900) (lf 12416622745) (lf 12416622745)) (node (lf 104576584825608357357961290) (lf 1130524463487221792) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 136904835801273) (lf 127553281425428) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 774711505958748292) (lf 16912449541) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 55530505183301) (lf 1008918473428697164) (lf 55530505183301) (lf 55530505183301)) (node (lf 12986944728738600517664) (lf 1130525565012131902) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3211535) (lf 8191291199919214952470) (lf 3211535) (lf 3211535)))))) (node (node (node (node (node (lf 286727) (lf 3277077) (lf 8191345243114743496726) (lf 286727)) (node (lf 56628003282983) (lf 17046741118) (lf 56628003282983) (lf 56628003282983)) (node (lf 112163408068740) (lf 9371981929517390020684) (lf 112163408068740) (lf 112163408068740)) (node (lf 123710025212065) (lf 1022438074846249028) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 7379454317793767374980) (lf 3359063) (lf 972865486348320800) (lf 7379454317793767374980)) (node (lf 130303739076749) (lf 8043618180232095678508) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306960662733) (lf 9150666044325327929434) (lf 130306960662733) (lf 130306960662733)) (node (lf 1958059) (lf 8191237151226128269324) (lf 1958059) (lf 1958059))) (node (node (lf 14161207443) (lf 3441023) (lf 8191183127821809025072) (lf 14161207443)) (node (lf 1532083) (lf 131953073193006) (lf 1532083) (lf 1532083)) (node (lf 1728595) (lf 1022431474555158548) (lf 1728595) (lf 1728595)) (node (lf 811091) (lf 8117396132835138928654) (lf 811091) (lf 811091))) (node (node (lf 990879889287708812) (lf 1135006071070359604) (lf 8191345268403510935620) (lf 990879889287708812)) (node (lf 1531963) (lf 9371954894725486215220) (lf 1531963) (lf 1531963)) (node (lf 122610379350227) (lf 1022413883442593828) (lf 122610379350227) (lf 122610379350227)) (node (lf 1007675) (lf 8191327227616722354196) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1335443) (lf 3309861) (lf 7969822186842263846938) (lf 1335443)) (node (lf 3288670245) (lf 1080983766262743130) (lf 3288670245) (lf 3288670245)) (node (lf 5973286983) (lf 138553095848026) (lf 5973286983) (lf 5973286983)) (node (lf 8302034753247350751392) (lf 999917871176597592) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 9887652990688889487364) (lf 3375457) (lf 7969885240535582031904) (lf 9887652990688889487364)) (node (lf 97318524510375) (lf 126455380754476) (lf 97318524510375) (lf 97318524510375)) (node (lf 16040730823) (lf 9372081032898448162936) (lf 16040730823) (lf 16040730823)) (node (lf 8389500973) (lf 6789077437138304417806) (lf 8389500973) (lf 8389500973))) (node (node (lf 14429642899) (lf 11543830572) (lf 8191345257408394657840) (lf 14429642899)) (node (lf 99517816152213) (lf 9371927869829187059758) (lf 99517816152213) (lf 99517816152213)) (node (lf 103367511432038939215151174) (lf 1130517865746268182) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1859795) (lf 8117504219226196017166) (lf 1859795) (lf 1859795))) (node (node (lf 4228079639) (lf 1144016568389681159) (lf 4228079639) (lf 4228079639)) (node (lf 68723570860077) (lf 9298077849736501100602) (lf 68723570860077) (lf 68723570860077)) (node (lf 68725987057741) (lf 1022438072832983078) (lf 68725987057741) (lf 68725987057741)) (node (lf 14093884496544902529118) (lf 6051252714582900473878) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 581639) (lf 3178809) (lf 6789140497428692369440) (lf 581639)) (node (lf 3959791659) (lf 1117024657909678192) (lf 3959791659) (lf 3959791659)) (node (lf 6107537483) (lf 139653412798566) (lf 6107537483) (lf 6107537483)) (node (lf 9076870068535266394310) (lf 7674521151578461880332) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 783705509597364358) (lf 3391851) (lf 7969786163542802956324) (lf 783705509597364358)) (node (lf 8781505959233624260750) (lf 9371954890327439704108) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1071978771065127054) (lf 1022438071088152588) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 1974511) (lf 7674539167076483022862) (lf 1974511) (lf 1974511))) (node (node (lf 14563877015) (lf 1144008871808172039) (lf 1044957171689439288) (lf 14563877015)) (node (lf 12819259543) (lf 8043618184630142189620) (lf 12819259543) (lf 12819259543)) (node (lf 9076770979996205891734) (lf 1130517866014703642) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8523817079) (lf 6051252713483388846100) (lf 8523817079) (lf 8523817079))) (node (node (lf 1297089471455625232) (lf 1117004866834595916) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 12819325103) (lf 8265123232001670463546) (lf 12819325103) (lf 12819325103)) (node (lf 6510338135) (lf 1022431476971077688) (lf 6510338135) (lf 6510338135)) (node (lf 16980517089) (lf 8191102048734865047574) (lf 16980517089) (lf 16980517089)))) (node (node (node (lf 598057) (lf 3195205) (lf 7010555469509138186272) (lf 598057)) (node (lf 1417261) (lf 9297942734051098345516) (lf 1417261) (lf 1417261)) (node (lf 51132458688581) (lf 9371954913417183887446) (lf 51132458688581) (lf 51132458688581)) (node (lf 892971) (lf 7969732107153134878732) (lf 892971) (lf 892971))) (node (node (lf 11879456909) (lf 3424633) (lf 8117540260117842952228) (lf 11879456909)) (node (lf 11879686313) (lf 8855274920576303972398) (lf 11879686313) (lf 11879686313)) (node (lf 15101206733) (lf 1022424877082640398) (lf 15101206733) (lf 15101206733)) (node (lf 16175194289) (lf 1044923084009897998) (lf 16175194289) (lf 16175194289))) (node (node (lf 12550627467) (lf 918833288956182580) (lf 127558247759932) (lf 12550627467)) (node (lf 1405189058262794264) (lf 126455917625396) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 136903762043081) (lf 124805307662368) (lf 136903762043081) (lf 136903762043081)) (node (lf 1693419988264583256) (lf 792714902304587796) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1351717) (lf 1106020) (lf 1351717) (lf 1351717)) (node (lf 4765294659) (lf 9372080998813587701818) (lf 4765294659) (lf 4765294659)) (node (lf 53332690051161) (lf 138003608223804) (lf 53332690051161) (lf 53332690051161)) (node (lf 3227913) (lf 7969849206241004863510) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 548875) (lf 3211543) (lf 6789122479731647971354) (lf 548875)) (node (lf 11342766243) (lf 1008923973335646294) (lf 11342766243) (lf 11342766243)) (node (lf 12027664485213765386246) (lf 119861129461846) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 123710025113761) (lf 1022435875957178438) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 9597722763) (lf 3178841) (lf 7231979448788838760480) (lf 9597722763)) (node (lf 1062946280693907596) (lf 9297996777246626889772) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 130305886822541) (lf 9372081016405773746266) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056363) (lf 8117540246923703418892) (lf 2056363) (lf 2056363))) (node (node (lf 1220629) (lf 112159246352389) (lf 972874282441343024) (lf 1220629)) (node (lf 12550824083) (lf 8043744282121173909550) (lf 12550824083) (lf 12550824083)) (node (lf 14698602707) (lf 1022439171136667668) (lf 14698602707) (lf 14698602707)) (node (lf 2023669) (lf 972855590743670798) (lf 2023669) (lf 2023669))) (node (node (lf 120957017686156) (lf 918836587625283642) (lf 1044956073117319238) (lf 120957017686156)) (node (lf 94905178124558541550600218) (lf 9150620987438333214772) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 122610245066955) (lf 1022424878559035428) (lf 122610245066955) (lf 122610245066955)) (node (lf 2056379) (lf 5903651740395191353366) (lf 2056379) (lf 2056379)))) (node (node (node (lf 106501) (lf 3260711) (lf 990876586591354906) (lf 106501)) (node (lf 11879653543) (lf 1135026961925505114) (lf 11879653543) (lf 11879653543)) (node (lf 13490512069) (lf 131956428636256) (lf 13490512069) (lf 13490512069)) (node (lf 1892579) (lf 1022439175968505948) (lf 1892579) (lf 1892579))) (node (node (lf 11610988683) (lf 3514795) (lf 8117504229121800667168) (lf 11610988683)) (node (lf 105015240155279) (lf 139649520484396) (lf 105015240155279) (lf 105015240155279)) (node (lf 16040730767) (lf 1022401787203895308) (lf 16040730767) (lf 16040730767)) (node (lf 16980484301) (lf 7305586271203111387150) (lf 16980484301) (lf 16980484301))) (node (node (lf 2214797335) (lf 1008900883457245228) (lf 999900278654730296) (lf 2214797335)) (node (lf 134702322458773) (lf 1116988373153382446) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311441748119) (lf 1130525562327777302) (lf 119311441748119) (lf 119311441748119)) (node (lf 2007157) (lf 1044953870335934478) (lf 2007157) (lf 2007157))) (node (node (lf 6375858203) (lf 963882479369502796) (lf 6375858203) (lf 6375858203)) (node (lf 1423205656064065580) (lf 12483067962) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 139103053766861) (lf 124806381404208) (lf 139103053766861) (lf 139103053766861)) (node (lf 115457101795695841518534718) (lf 720658407778156566) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1630343) (lf 3309881) (lf 7305649331493499338784) (lf 1630343)) (node (lf 3959775267) (lf 1135039056553410672) (lf 3959775267) (lf 3959775267)) (node (lf 1679563) (lf 138555109113976) (lf 1679563) (lf 1679563)) (node (lf 9076870067985174806694) (lf 6051252709085342334988) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 3288473615) (lf 3375473) (lf 7674674287159932289060) (lf 3288473615)) (node (lf 62125695688721) (lf 9298276000423524368428) (lf 62125695688721) (lf 62125695688721)) (node (lf 62127843418185) (lf 1022398488803180558) (lf 62127843418185) (lf 62127843418185)) (node (lf 16040911023) (lf 1044919785474965518) (lf 16040911023) (lf 16040911023))) (node (node (lf 12416458905) (lf 11678048302) (lf 990896377800671292) (lf 12416458905)) (node (lf 16577454231) (lf 9297996781644673400884) (lf 16577454231) (lf 16577454231)) (node (lf 66526963769431) (lf 1022438072027676698) (lf 66526963769431) (lf 66526963769431)) (node (lf 8523800663) (lf 7010483405318030360596) (lf 8523800663) (lf 8523800663))) (node (node (lf 1843361) (lf 14362386518) (lf 1843361) (lf 1843361)) (node (lf 12819308721) (lf 1008908577824047162) (lf 12819308721) (lf 12819308721)) (node (lf 8523604059) (lf 1022439173552586808) (lf 8523604059) (lf 8523604059)) (node (lf 2040033) (lf 7010591492808599076886) (lf 2040033) (lf 2040033)))) (node (node (node (lf 1384583) (lf 3162439) (lf 8191147090228696973344) (lf 1384583)) (node (lf 33538393350157) (lf 98967589650476) (lf 33538393350157) (lf 33538393350157)) (node (lf 51132727140365) (lf 9298239994716249522262) (lf 51132727140365) (lf 51132727140365)) (node (lf 811083) (lf 8117360102938608271372) (lf 811083) (lf 811083))) (node (node (lf 7674638256168252850316) (lf 3187075) (lf 1044931881713664038) (lf 7674638256168252850316)) (node (lf 16174686377) (lf 8043699246124900122670) (lf 16174686377) (lf 16174686377)) (node (lf 16174948553) (lf 1022438071222370318) (lf 16174948553) (lf 16174948553)) (node (lf 16175177937) (lf 8191093037137563779086) (lf 16175177937) (lf 16175177937))) (node (node (lf 981886983751221386) (lf 12080021511) (lf 8191291221909447508030) (lf 981886983751221386)) (node (lf 12416622745) (lf 139650057355316) (lf 12416622745) (lf 12416622745)) (node (lf 1117015867454570648) (lf 1022424878290599968) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 16712130777) (lf 7674674278363839266836) (lf 16712130777) (lf 16712130777))) (node (node (lf 55528894341157) (lf 15436144742) (lf 55528894341157) (lf 55528894341157)) (node (lf 13356277955) (lf 13691027532) (lf 13356277955) (lf 13356277955)) (node (lf 53332690018337) (lf 1022431477373730878) (lf 53332690018337) (lf 53332690018337)) (node (lf 3178765) (lf 7674728322658879438870) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1204357) (lf 3211553) (lf 7305631313796454940698) (lf 1204357)) (node (lf 127005338427555) (lf 1080981567373705302) (lf 127005338427555) (lf 127005338427555)) (node (lf 14430036163) (lf 136353804124246) (lf 14430036163) (lf 14430036163)) (node (lf 123709890961569) (lf 1130522267685158992) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 10403045515) (lf 3359067) (lf 8117423164328507850784) (lf 10403045515)) (node (lf 26941189349391) (lf 8043699245025388494892) (lf 26941189349391) (lf 26941189349391)) (node (lf 8707800064226900869260) (lf 9372026976508780085344) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584194661) (lf 5682263785514463297550) (lf 7584194661) (lf 7584194661))) (node (node (lf 1243022086067363844) (lf 810742494416699399) (lf 1044942877501194288) (lf 1243022086067363844)) (node (lf 33538930286629) (lf 9298122879135705120814) (lf 33538930286629) (lf 33538930286629)) (node (lf 14698569875) (lf 1130488178931875862) (lf 14698569875) (lf 14698569875)) (node (lf 2007219) (lf 7674701296663068655630) (lf 2007219) (lf 2007219))) (node (node (lf 6375612443) (lf 981886979388424199) (lf 8191345275000580702288) (lf 6375612443)) (node (lf 105015911211163) (lf 9298276004821570879540) (lf 105015911211163) (lf 105015911211163)) (node (lf 9224371956933029675162) (lf 1022438072698765348) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 14020088513050675347516) (lf 7010456384819777716246) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1155205) (lf 3522861) (lf 8117423161029972967450) (lf 1155205)) (node (lf 12416524453) (lf 1080987064931844192) (lf 12416524453) (lf 12416524453)) (node (lf 14027399365) (lf 15435874404) (lf 14027399365) (lf 14027399365)) (node (lf 13134604257418382426148) (lf 138004280361054) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 13758505101) (lf 3457381) (lf 8191327234213792120864) (lf 13758505101)) (node (lf 105015105904783) (lf 9371909854331165917228) (lf 105015105904783) (lf 105015105904783)) (node (lf 16040845511) (lf 1022413881831981068) (lf 16040845511) (lf 16040845511)) (node (lf 1957999) (lf 8191029986742780477454) (lf 1957999) (lf 1957999))) (node (node (lf 3825410069) (lf 1080958477495304236) (lf 8117450199120411656248) (lf 3825410069)) (node (lf 9002839869819446395028) (lf 9298239972726016966702) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441649815) (lf 1022408385213284378) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389566565) (lf 5682272796012252938260) (lf 8389566565) (lf 8389566565))) (node (node (lf 6375858191) (lf 1008918475643289676) (lf 6375858191) (lf 6375858191)) (node (lf 8523341883) (lf 138550948364346) (lf 8523341883) (lf 8523341883)) (node (lf 16980386013) (lf 1022435874480783408) (lf 16980386013) (lf 16980386013)) (node (lf 9408965512754617893054) (lf 7674566193072293806102) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 335879) (lf 3506491) (lf 1044925284241145888) (lf 335879)) (node (lf 12550774955) (lf 1135043454599921784) (lf 12550774955) (lf 12550774955)) (node (lf 1663171) (lf 981902373222563926) (lf 1663171) (lf 1663171)) (node (lf 1117024664621465800) (lf 7231844329804901122060) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 5435957261) (lf 3482023) (lf 882795691481989156) (lf 5435957261)) (node (lf 91882494582086001678942224) (lf 8043591159733843034158) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 62128917192777) (lf 1130488178395004942) (lf 62128917192777) (lf 62128917192777)) (node (lf 1974385) (lf 720654009731645454) (lf 1974385) (lf 1974385))) (node (node (lf 1269787) (lf 1008901982968873006) (lf 999907975236206652) (lf 1269787)) (node (lf 1107986675349635222) (lf 8265060178308352278580) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 66526963769369) (lf 127558583795738) (lf 66526963769369) (lf 66526963769369)) (node (lf 2040055) (lf 1044923084412551188) (lf 2040055) (lf 2040055))) (node (node (lf 3422871587) (lf 14630838362) (lf 3422871587) (lf 3422871587)) (node (lf 1564849) (lf 1080966172667314234) (lf 1564849) (lf 1564849)) (node (lf 15101321431) (lf 124807723647036) (lf 15101321431) (lf 15101321431)) (node (lf 3195139) (lf 1044936278686498838) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1384581) (lf 3342663) (lf 7969822190140798730272) (lf 1384581)) (node (lf 90673421238059478307651596) (lf 810742497637990444) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100344827939109294114947084) (lf 8855446081551400173658) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1958125) (lf 7674674273965792755724) (lf 1958125) (lf 1958125))) (node (node (lf 3422724115) (lf 3416479) (lf 1044949473899970598) (lf 3422724115)) (node (lf 3959857203) (lf 9150503890549486485550) (lf 3959857203) (lf 3959857203)) (node (lf 123709085556937) (lf 1022399588717477908) (lf 123709085556937) (lf 123709085556937)) (node (lf 132506789224625) (lf 7010555459613533536270) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10403094669) (lf 981883680853491719) (lf 1044953873557159998) (lf 10403094669)) (node (lf 2039993) (lf 9371909858729212428340) (lf 2039993) (lf 2039993)) (node (lf 1794139) (lf 1022435873407041568) (lf 1794139) (lf 1794139)) (node (lf 16712016089) (lf 972858889278554132) (lf 16712016089) (lf 16712016089))) (node (node (lf 99517413499043) (lf 16107233392) (lf 99517413499043) (lf 99517413499043)) (node (lf 1613893) (lf 138552156323916) (lf 1613893) (lf 1613893)) (node (lf 53332555735073) (lf 1130522266477199422) (lf 53332555735073) (lf 53332555735073)) (node (lf 3293453) (lf 8191246163922941165590) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1597575) (lf 3178789) (lf 8191075029336124031002) (lf 1597575)) (node (lf 1384489) (lf 1008926172224684122) (lf 1384489) (lf 1384489)) (node (lf 8486466154191170060422) (lf 14630551642) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15101272273) (lf 1130525566220091472) (lf 15101272273) (lf 15101272273))) (node (node (lf 13624369291) (lf 3490139) (lf 8117450185926272122912) (lf 13624369291)) (node (lf 34637770711055) (lf 117659287601196) (lf 34637770711055) (lf 34637770711055)) (node (lf 14027415751) (lf 1144052852273938532) (lf 14027415751) (lf 14027415751)) (node (lf 8389501029) (lf 5682272792713718054926) (lf 8389501029) (lf 8389501029))) (node (node (lf 1237015) (lf 918828891043889196) (lf 8191291214212866113584) (lf 1237015)) (node (lf 93091568025198314593337380) (lf 8486484154289517969454) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 52232775721031) (lf 1022413882503069718) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023603) (lf 1044939576684560398) (lf 2023603) (lf 2023603))) (node (node (lf 4228128783) (lf 1135009369605242938) (lf 1044957173836922968) (lf 4228128783)) (node (lf 1126002723126591642) (lf 8043699252721969889338) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1810525) (lf 124805710315558) (lf 1810525) (lf 1810525)) (node (lf 16980549853) (lf 7969687076654419230742) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 1105927) (lf 3244337) (lf 8191345245313766752282) (lf 1105927)) (node (lf 15637881001) (lf 131950321729636) (lf 15637881001) (lf 15637881001)) (node (lf 15638077641) (lf 17046683748) (lf 15638077641) (lf 15638077641)) (node (lf 13208400242012121219142) (lf 639588116927201292) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 3154255887) (lf 3408231) (lf 1044957170078826528) (lf 3154255887)) (node (lf 8781505959783715651750) (lf 9298140892434703007788) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1071978771065159878) (lf 1022424876948422668) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 8523735143) (lf 6789095451536813932558) (lf 8523735143) (lf 8523735143))) (node (node (lf 5973155865) (lf 1135001673023848492) (lf 8191327247407931654200) (lf 5973155865)) (node (lf 12819308711) (lf 9372080992216517935150) (lf 12819308711) (lf 12819308711)) (node (lf 122609976533143) (lf 1022421579353014298) (lf 122609976533143) (lf 122609976533143)) (node (lf 16712114357) (lf 7969669061156398088212) (lf 16712114357) (lf 16712114357))) (node (node (lf 10551960982613441822734) (lf 1035940071326973959) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 17114325179) (lf 963872581550260282) (lf 17114325179) (lf 17114325179)) (node (lf 53332690034775) (lf 127558583975984) (lf 53332690034775) (lf 53332690034775)) (node (lf 2089201) (lf 1044923084546768918) (lf 2089201) (lf 2089201)))) (node (node (node (lf 335889) (lf 3277117) (lf 8117315077937450762272) (lf 335889)) (node (lf 11745452171) (lf 1144052852877934716) (lf 11745452171) (lf 11745452171)) (node (lf 14698504331) (lf 9371927891819419615318) (lf 14698504331) (lf 14698504331)) (node (lf 9150666052579047833768) (lf 8191075021639542636556) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 9731956877) (lf 3424627) (lf 999889283538452516) (lf 9731956877)) (node (lf 132503030849709) (lf 9297969756748374245422) (lf 132503030849709) (lf 132503030849709)) (node (lf 12396716465226405969936) (lf 1022407284896333838) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1657386792661942320) (lf 7674566188674247294990) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 6107127819) (lf 1116988374025961518) (lf 127557308121148) (lf 6107127819)) (node (lf 66524279119913) (lf 117659824472116) (lf 66524279119913) (lf 66524279119913)) (node (lf 12691900407449987383320) (lf 1022408385615937568) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 16577781975) (lf 7674584206371291693076) (lf 16577781975) (lf 16577781975))) (node (node (lf 11476983971) (lf 15033491552) (lf 11476983971) (lf 11476983971)) (node (lf 1515681) (lf 9298239979323086733370) (lf 1515681) (lf 1515681)) (node (lf 17114587355) (lf 124809065988156) (lf 17114587355) (lf 17114587355)) (node (lf 3514795) (lf 990874387568099350) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1646737) (lf 3211601) (lf 855771894291857440) (lf 1646737)) (node (lf 95119232770189) (lf 9371756731943835041836) (lf 95119232770189) (lf 95119232770189)) (node (lf 121509793849485) (lf 1144034160576069722) (lf 121509793849485) (lf 121509793849485)) (node (lf 1941675) (lf 972854491232043020) (lf 1941675) (lf 1941675))) (node (node (lf 12013707411) (lf 3539325) (lf 1044957170481479718) (lf 12013707411)) (node (lf 1482931) (lf 119858445107246) (lf 1482931) (lf 1482931)) (node (lf 132505178579089) (lf 1022418280415428628) (lf 132505178579089) (lf 132505178579089)) (node (lf 958547) (lf 8191147080333092323342) (lf 958547) (lf 958547))) (node (node (lf 14832378005) (lf 1035926877187244039) (lf 1044943978355015748) (lf 14832378005)) (node (lf 16711622837) (lf 9371927873127721943092) (lf 16711622837) (lf 16711622837)) (node (lf 104576584825608357357961242) (lf 1022439171941974048) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9187586568371679461560) (lf 7969849205141493235732) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 810740302977712260) (lf 16912523388) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 11953832472922519257092) (lf 9298167931624653324364) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 12986944728738600452128) (lf 127558584090686) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3244303) (lf 1044949472826228758) (lf 3244303) (lf 3244303)))))))
set_option maxRecDepth 524288 in
private def p38308 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a496181f09a2f22d447488f899af051404342ab85560872669cd1719e6335c29f819119a5345e0cc81931a2e14fc6aa4cdd9b0234d466e853f034a346a406c8ef1019237647b88dd0e191fa63f48068a5c74b6408992e19122200e47888028fe31694600453d8fe214f416d52df874a2a2296eca7f25b70e9454852d98856157a96bd2c70fc94b5640c81c6a5a3168c96852d38b4a168c4dd52d18b4a2fb2967c31b14fd4b366138c330b422fda90ed21d0fe1140e2818086a5971cec46fc8e911be1c32449c8e111251fee47787faa5931d3435f84c5098616f420587af24a218fa963c8f10fe14b16024804f0985315e07580869467170462b4a31946228cc04352c390421f923f4c7e902262334403522180d2488444a52c18fce238444042ed85da021a411c8e110454afe0728086a57b0bc41778086a577091c1d3838ea5731b2416151e1871e47842c252b786b60d4c081814502514ad63c686d108b21edc38e8594a5674a642cd86930a2e145412c82550059490e187830d24a5478642c88651141225e2ff91e1112d222e474888a918b19d436c924311894ac60768086a55f219442c52ad85ba0afa480c2dd0585230e46b88c28f53240442887830f521c141c552ab8e9e17443d352a9a3ca23ca953c6db05920afa952c3b123594a8e223929ea54314242df857ca53f1e1c0b085c30b014a7647b88a8a5371d3435f87a6a5331a24393859aa52f116434951dd915a477294ac6d50d250e663c7825d060e0e62949c4e909854a462278492a4af10ec04351a98f1e469c1cf91a9061a0c3c92b528fa44201a28d3c78f0d22098413191a6a51b2064425c8e11095213e452884ea517142429552898c8a197293cc6bb24f14a1e35d87a69193232433a52858d5a4a0e22c926ea4ab1e3c395830d061e49542ce47dd8fba23d2920c785088e1a9492047e18fc223cc3cb52818f1e09741de839ca4ff097434952798f0a22b493c91dca4f71acc93d527d84ae49ee05c828ea4f3225c3d387e10dfa23cc3ca524f9206225a8eec7850b0215fc335924e82db1e3c0b6845f23ba49da3d6c7830f5949de3c7826302da0e7a93ac41d214d49c61dd9270a4e71b1c90152718f1e0c1c1cd48ad8f02240448287e10fba23cc44c92708fbf1f7c456522380d2488c1b452718b0215fc33286ff0f2949961ae856f85920f8a2b5c6a724ca1e9a2a4c56b010615ba2a1c5490e3a150a937c6c70d2549b622d8457005949ae3c18795247649a63c1874d0d7e1ea2321c62b0c85499e31786cd083a1d7c3275265a4761e6a931c62f0c660872930d1af0f4d497e3f088c50ce9497633a88f31206231244fc7df113d496e3c787a0a4b323dc44c525788be495622e802ca4a71154228802c87330ef41cc51dfa3be2262928c8c1120d493e38187a6a49b18c4319802ca49723ec43dc8d710f5492636d924791ea23dc4685245a356233a41cc69d24721b6c41c92439206233a920c9050fba226448087e111e616943ca86ff0af948fe35d923d8f061ea291dd22f120148de1839236918323a44605239848a0b2c15048c7918e19d2915c7af24560a8291bc6870d060eec1cc523585d60a2a919c0b905211e9e3c187a6a463225c917c90311e520ee46b883aa45b1e0c12583b5054a1ebc915c83b11ae2422914c0fb0239489e3ab83770efd48961b3806924472134910c8cd0fd1487e185872d020e0d5219dc03b045a07640ff433186621c5c19d521d91e2205a90dc50f0b2d03fe08080ff0e5948661808398a42f1d8c09451a385fe0d52853c7612345429685290a7084a42b290ad071045641f2909d0b9085a42ca852c427085a4292908c0390296021a907c1d903f94836026825304aa0872905c22f045a0a2a904d0a3085242ca903c6ab0cb542ae855842321450ace1598397240b077c13244b18962481420f84a507de124a902c42f0862124a901c78f04ae1a4a900c44f0d25410e1118227208547fe831822120ad47f60268231010d47ee1158362a3f305dc7a651f78b261a4a8fac4530d2514f6478883c8a7314f429c872ca3e71bcc28251f1809e10d404351ef82fa0ce28f6c43f0ef21bcc32f482191e22082000c00f00060004034840f0fc621be477886e89ef13dc04343858f02214442b87e10fbe23cc44f857f0b021bfc332879c87070e0c1c28086a3d710fc04351c98f1a17548e451e980f615b28f3c6d5099147964818850a3c747342fd51e19206229a8efc7dd12094776395859ca34b46942ce51db8d620a3a8dec6290e761a8c8de51d986020ce28ebc7630e5947563c684530b35474e3c486af08a61e8438a859aa3a30dfc19a51cf82c20e4a8e6d1ab114d472e3c6850f0bb6472622c8594a38f1e3428785db08b216728e0c7390d4e0ea43cb51bb8f06471a429c78323821f8447991bb10a61f7448291c78f561eb437e86630f2d46ee1c687012375471648291c391ee214a8e0c78310a224041c687050f5546fe17b838aa37b07bc31d51bb871e199c3cb51b9860e46de3c78398a36b1e0c44b88990fc21f7447989050f2a198c3d351b382c2092c2bf870b072546c63c186c3048a1ea48d7c675120a231e47b88c6a35b1e140b0838ea357240c48051a98b361cac1cf51a78b36469628a85170059468e31786cf0436193a32cc75d0f6d195e32b80850cb1) (ReplayFast.packedGroup 6 0xf143db538990061f8a0b6c16d24aa0e6a9c3c07b0ae94e161df9370a707114c9b4538182d64dea9bfc6b10f414df612b91b6a6f7114c2d8859a91eb23d42fe5379913e242c3d553778e8e1cc49b353758d3e1cdc3ca53738d5e16e43d0537184ae48629b7c1f705154aee22992baa6db107425f47758d9a1c54387841d0c8e1dd42a0536b877a4caa9b4c6b3017212629b3d1b50afa1994335879524761e9a9b2c7950cc61e9a9b1d1ab0afa19ac3d35361a5ce18d29afc54d0ecd4d7691d8796a6b71b3c323535983ba07ea9abc16b23514d560b5859aa6a70bdc1d29350a5d74bac47e53518f2e4aa41c6534f8d961d649a6c64f0c8e08cc330534b91fa1e5290bc103242d4d2692c857ca68f0ffc4318068a68b026c26153438ece4d0644388e2a67f2374482533d86ba0cca99dc097018d4ce60a98574a66f08fc32d53358e661da2999c257073d4cc642187e4a65b4cb42c042d98fca210c16c532f90520ffa996d2310f394cae12e91b6a653089447053278e7e0cd2992c4e7089e12fa171c2e305c2021a45ec5a1088e22f2964c5a125914c8e17b8392a643169c98fc6a50f294ade22c92b6a6231cc497ac6a50b4a4b94976d2310f294bae3ef85faa5cb14242d292c9888e15f295dc5ab0b294ade2d68594a56708d410152a1847a196a174c2e905ce021a91cc4470b0148ce3f2884305b548be35285a724d548b62e9850f0b2948ae2a78766a3f3092c1c944c18d0a13028f0c3ef083d473e09d9224a37f1e0c96451b3805e4bb28d2c78d256533763c391e099a71e0c915456b8f0215aa481c3b32365026e024809a91ef334c66e48f19f664ada41cc2cb107123be3c691a491d31b0c91644b1809e12c2473c787239d2386315931091b71e1c8df48d78c564b9246ac6ad25e90aae02682aa919b0c1c97548cb8f0648ba464c787257522f63c292a0916b1af491c48b38d6648ca457c17323f10e3e3c3838e8c6b18a431a463f8c5618fa0f9c03303e507c601981f087ff00d41ff40ab805e02aa053c02f014d02a601780a8815b00bc05641238086048a08ac0310229030602080c084170114105420d808a0832104c0450411045e0188116822700c4089440f808e103a3d5c7830f55229647b88b28e1b240c3864887920622f2441c903110d21ae466886a905f23344174825919a20923fac8cd0fe92106466884090e723344414869919a21ca3ecc8e10fb121964708868905b2384416480591c2201241bc865106d20564328814911b22bc446487d915e21f2409c8af1025228e46b88c8910b235c46a487991d2239a436c8e91169218e431886c90ef218c442486790c621da430c8a510c1210e4528842906322944184827914a209a226c8f108991f5e47887d690b723c4451482991e2219a3f6c8f110b51f5647787d48fd723bc414470d91b61c3233ac8cb0ce9113643c844c80d31fb403447e58fd601a23f1c7e500d11f6e3f1806880271f6c00947d98fb2004a3ebc7d700254c760f3863aa6371ae4320c62b0c8122662e783b702c20e343858783071e19cc382866d0f5e241447b88990b090e2e3c3838a87271e1c1c9438d8f0e0e321c8c78707211e563c087948f3b1e043ce479b8f021e6a3d7c7830f5d16063c285808b0b1e142c2457d8f0a15f22bfc7850afd160e3c285828c6f18a431b46398c5218e231dc6290c754c0e3189302a60313a4980527d8d6649f295ac5df2569485e0259216a45300e4914521b8f1a486a90cc78f2431483e116920e8567027415951ed847e47b210ec04d0439107e027841e8f6f1e2c3db46598f1619620fec03b03f916663c685988b2f1e342cb43a18f1e0e822cec78d0b3916563c685948b371e342cd51d38b5e474a0f2c63303c90fd631883f48c9f18bc3274129809604a2063c049018d02ee01b80ba823b00e408e464d8c5e1932325c62f0c95192631786488c8f18bc32341fb807607ea101c03b040507fe01d81fe840300ec1004403807a100a203c03d080d101601e8404881300f4204439b8f1e0e6a1cec78f07390e7e3c7839ea3831e048e047a18f121e82986c7812619405601d9014a5331e3494c5263809a498a3eac7d50025026e063809901361a4a088c0690222200c3f253198d16098c130872d262f1444289802ca62b1a2c98a52e3827200d497153158d1202849265313831e062404880baa6231afc320530f80920134160530d8f0a1e1c5e5530b8d4607bc1395309809e150a983c6330d1607fc14653058e9a1d3c63652ff824a4bfa981c43308720fd2980c6c7089e131297fc5690a854056037801d03fd3ece025804d06b53b6e76d8fb3034a4052979d01d1f760694771485990b2219497947e18f021f8297ed1ab11614a7639b824b076a4bf247ad29d11e94bf636187a98f021ea297dc13724494be639b869f0f2f1e043cb483591ae20d23ccc7810f3146fe12591bea45f14242e5857e8f531e5c91787a8a5ef172c3d34851807200dc00b8015031e06142c5816e8fc31f8442852f585d60a4a979c90d24d1476601c803b25e522de01c803b23b10c7e18f8845916e235c4224833916a23a441952f386fe0cc2978c5070e594bbe1108daaa5af4b5c03452ed80d24b5c05652eb86ee0eec1a952e9860e0d4a973c8d7116d4b9635f863e8fcf23843f38068a583138c9608068a587)) (q (ReplayFast.packedGroup 6 0xa6c136942f0ffa02aaa1ec427212210ac847842107de100a105c06100ce0a6c045820b01564b1c41545658842159484a842708564244a1a908ea867200c089456588421594a199093084a10a4848908f23c21064202420d841a1fac40f5439904e2022a19c61f213615943bb85488ffb4b1c3fe54319e9e01940308461090a3954045811327e202a22b2c07b0aca50c42b480812866424ca1c909aa87706cc76c543989d210843305433a866423c2109437884a4244a1ac3ef080950ce2b480810842108c214909b2122424c20e84e90cbd50c6210909b286247cc8495431884210942149091082e100c847542f81160302a16d0990c2612048478423212212a476c942d028e50aaa16ced9213210842b68537285706cc7d854298e521c6c1ab5427a47a50968e2838aa84708d40ff5249a4921e52a10c23703f9507e3ab8352a83b168c2e093bca4af00f492b52c1885a17e406d92c0a837023c05d5419889e505e2da9368a82b30b42d18c20a82721e43b45411911a23b2a07c5cb26ed503639d873316d5502e2848c268a4f1d2c2a785bf0a4d50268b191590be2421a63ac5c50b9631d2a03c70d11c55016382838a9bbb379c2f68ddca0d3033c06690689ebb036c0688ed289c300c401a80331eb9136e26d806109c1500e361824b0f5150062168e20a7ff142461453fda62e15129fdc74d24d2494446b53f9821a00b28f0c42f23c14fb643c8906a783074c0f84c69850207f2630cd13063a366a3cfc79f080a124a519cc6914663182644c73724d52aee3d691cd0bfd004e009858b24e1289e3c7830723ad004e55d80130c0a178c5138c8899171b3410c864e944f28a451393ec991318140098abb19161f4c9e0839911e62c848d582a0990f1b0c3d74c77834a3b6255dc7b90bb2177c55d4c59860e0d5255dc01318ee32242cf83bf060e4df455d86a70bc231643dd8c870e62153c3a593f78f2a23e49fac8790ecd4fb63c783070ec60eec3cf93eca783167c5138a291912178c9e0830707762dec9be93c315754fce3988798a7e31fd440353ef8e8e1eaa9f6d319236d4fae3a787aaa7d3086c1ad53e78d4a1e6a9f2c10302514f8e381866b0af909461b88250a547242c47e91ad8f5a1eac33186fd0f29291e12591ac82431d1c9e940138026291c0904b379142227c957890b166d291e2db8a470b3e4f8c2dc8bb317e64a8c61753e3948e228444f92af121631346508bb2a7930bdc12393d8948f16dc5234cd38d86334a978c307077646da523c5770bc6291c2cf87890f3e0c1c1dd8763073646dc0ab868b25e215fa523c5770bc61e2444f890b0f3e1f1452353a183ce18da528c6cd0ebe10743234a47860e0eec3b18fb3236e4cac98c8a4714a2256c3a38a4c994b07bc39d86368243004c2cf8121194a312c62693c923b94c9e48291c311cd329662583070776167c1cd815723ba3132526c3b90f5504862bb80131142227c957890b0242181452685e29943058459b4a4d949a05846268b37876e1eb43d5866d0e0a0e4a526cbe12536310420e90a715ce0a861dc82a094930e9446d42a18d861eb2128c2ff264d04862bb8307077618143e985e30eae0ddc1aa853f0a7604841bb8757119a0eec183878f246e46dc99583e30d160984117872d043a093e3b88646824305d41cd40138f6a181415093a10eba167c3dc87bb149a29245ef8c95194a05849f28b370bc231bc284854f0e9615fc44d88a1249e222c43c92af114e149c94585fd0816047c090819b214e3284315840d27c605843c2838d11ce237c1288247049e1cd41d7886100254f960b0875d0bc231bc284854f0e9615fc44d88a1111621e4957928b275e047c9f1c70105ea1dac1ae8354a7c30ecc81a53df8e92237a9eec30904394ebe1d9824b11cd4e761d9824b11424abc4734add85fe0dc419942a18f2215dc30285bb0f6a1ecc9d0875d0f16167c3dd85e1273a2b7415093dca753064494542a1a752227444f883b11fa1e543cc86670d2a198c33286a717660e949ef82a1275e2aa29efc36b16d10a861aa8353023e08141508b0695bb4e7456e93dda79215fa9d7c0b9275d2056129828e854305841d982a1102a0b240e083e295bb4ea444f88fd0f2a1a9c34a86670f32228495782f50e520c2418582ff17660e944738981130629ec1d9925315ba4f6e1298692a7b305841c853a1a7421ee462553a1860e0f242cf87bb073646dc0ab825727b24e842bf53d9a752227c47e879515931a7c3538ac8902b20542c053d7a3be160240ac81503714f569368692a7a71e5491d87aaa6db1b349b653c38e721a9c9e153d1811e00b29c5c6d327154f3e3538794a79b153c3b553cb8ea6193a59ac6c316694ed61de93b4a79305845d953c7a36a47729e2c301073d4f0e1d4879ca7831e3c3aa873f06fe0c0498c833502f20e7a9dfc30107354ef645687aaa77719cc2c053b984c60e729dbc161072619cc94f53b584ba48629d9c8790ed54ec605c86b3275f094c16e828ea75b06440ca8fe6a75721744028114a7531cc462453a78e0e228a9d2c085010215d29d1c73126414e862f0939ca3a31cfc8e8539f8d220a3a9cec50918294e6e1c2838c902b205445046698cd21e9a9ccd2310b014e5e36887b6a72b01ec282539386020cd29c8c4590b294e3e1eb87b6a71b400c0cc8f2ca717) (q (ReplayFast.packedGroup 6 0x3b498355038c5e18c4298841eaa03120421b8402a9ff17cc6b954ed807253b2a7ecd9b1a260c6c6e954fb886e1012a7cc43701d2121428254f78c5e01c4037865a90b30ed442c88daa86f03a4a1b54f586760afaa79c23703fd53c66b18d5b063633e2a77c22f043953b607e8091249953ae31794e98106020432d54e782d2059401654e58d761d1c91e4bbd8b9617045de54e3977617145e35289886a4a22910d2210ab153863f2884f23f5537e33b94dd8cfe0b0aa6dc869112953660a3853729af10cc2b8528984664a22a6ac86b1129534e22c84c4a9a3050491454cf83b207ea293c5090a4d5336183876106a92b6e39c873715b5532e1868261236d53263598290a1bf1ccc31a424f8ea6093c3964e819d02437c136911088031aac27c8401092d531e37c83e2a98b05ac2d891a8a987038499d52558e564952a60c69104c2098c47754bf8a1216129d9d3b3120d5196a3288e2a97b114c2ca54bb846e080aa5cc02703fd52de34f933ca9671d3c28494b2a96b4d743d354b38b464d9aa58c1b11dad469e0a1812887431cac2c38591234e0e82918d2310b0552be3a585a30a9e4fdaa56c63f0ece102c2a68540a95717743db48b991721b62a54c88711e5529e47d94a5910a1b6292ac59d08be4952a51c41d0ebe150297bc74f25ed528610c8356a5ab1f9c96a549f862e18daa4ec3f70c694fd69fa8906a437174c90d549b843a0d4aa3ad4750c6d4aee2e992baa933035416a80a7258e20f2a4bc769117321e446944738c6a11cc43ec87d1171525611c8202a92710ec2045491a46215faa47c78b0eba523617f872ca9171aeca44c69b09a21b62a43c2470715521616486daa9071d84396545d8d761d1ca2e923ca903139c948547f87ee126a99ec909120e4b9c43c86370ed2079c99e547d8e3e0ccaa3dd46b121151e631b9477914a2342a09d413120d51d645288e4a6c34d8447554738db217cc3b35471a5ce4e8246cc83711b151be1828119066951b6149828f03ee0964016546b910a1b6aa34c71d0efd519e3ab8371234551968d587a6a8c71ce41d28796a8c349143d3531d87ee4c72a2fc50f26f5517692286d8a8b72a8c55085a31559516614f8208a8af041c082872ca85b113c36a942ca8ab1b3c15f545381e60452a28c6770d0a125aa27c65b2796198224ec49d0cfa1252a26c49108fe1a4aa25c30d04c20e7aa24c11506c6511642788089017108c1f3811310160ffaa20c0db11021372a1ec7eb04120a5406352078cfe1a4424c46e3887e141437586e30d254806194811c898f10d432292072401130626084c69fef011c0218ff6a8771b2c3db42d78fca210c16b486387fe218c3fc543981da1412a1bc4890a094e0e2d89382a86319dc3428498a85f2aac2a78a9ea85b1acc9ed480b90c6202a924c699249150ae17f941ea7e31d84367821b0c91423e33e869105153d3e35885658e821e821acc47b09161a4a1a8c3590e3e0d42055c13901e6148c091405b8842016c83380ab01da424c2149437211d127e22784988157016c83380ab212a15942108f4f211e108c214909b2122424c11e86f723e200dc9f884a5094e12a424f942d093619fc90386b30c8a0b1c17953f19e9e423c84d805b20ce10a484986f701564254210905b8c3e14127a7c05b20ce159401e8f4f21261094848909b047a47c27a7c03d00b6419c2b28421213608f4043804d084202ac84a801f0096159420184e70ada15d43aa877d06b1016e7a79091084a424c02d8e550846423c242842108113d3e02d8e55015642547a785310a6e42647d8905b01be50ea82dc56500b6395484d8037059247c411f83e29e9f426c05590950aca10843bb85708417037ca0d405ba136016c825803b015642542b284210472082c8478409080a007c1f7943d010d082e02d904b047200ec05590950aca108c2149091212647c40728ed90eee108c84880ab212a1594210820b0ae1209e084872c8fef03cc089420b815642542988537285642620f9c72d03bb07740ff405ba136016c0f98f4f041608fc2b7420b8072159421091f1010e4244211820b211d07ce13683f903e50196032806100ce07c441388090fee1fbe08a800b014d082e210801f080907ce087909b00b609b42b28421041607cc84884250846424c84792570096012400f8fb11db2100c079943087f30194030800d00224fc20f9c05b21361594027826d0416495c8478421010e005c055909500ca07cc403811301e63ec429b812883e7018403387f5104a02b41fe81f2841701940338233047e416c83a81d30636045ca1c81f080b7426ca22908f0852424c0728ed9011609b4030944100fa511484784292126039476c805b0022108c848826d00ce10840f983fd07f218f4322820b20b50fe603e84f50cb5016e0458423212209b40308067014e1fcc3fb87ef1046210c3fd805b03e607440e9905b0c8a087414a942e80b7108c848806100b60164033842107f21f540e881d320b6191410e865b052a1b5c16b5447868a0cf43965445815642542b28421080a10241f7943da122109484984fd2879510e41387f6a883208ca1fc7f3014d50f63bb8574a7e3029c9f881128ffb03d408940ab884e4244027842b211e10b4849909b0aca01842548ed9287a118424284eb1caa495c0458233047208f482d904b20ce) (ReplayFast.packedGroup 6 0x59163e48c2eac871efc61a56418d3e30aab1fc6630cce509ab1ec7610c9d58ee2208574ac731b3c32556378806009405d5635846a07eab19c43f0dee58c611e8660ac5f10f42b8562d8daa4ceaa6dc51f0bda58b4a6d8558ac5b147c207562b809a086401656298ac6150ab13c6d50985589607a81390225588e09f87e6ac431ab437d4865806a21943f3800907fd587e071933aac3b1a1c34884c887f30fe4032521da43a071ab0dc1fd00565632b0cc6770d0e0a2ab0bc841103558562418408ac271d542a551eb847a47aab08c09f013a1a4ab07c0ed047a1bdc179560d9fc20684754560b860600b2b04c6c7089e1aac3494c578286315aa6ad4d507fd581e2dc8564ac0b4ccc901960382ce058c926560181c6026aaffc2ff06650b1611b8288857b0b1434382bcabfb1af415155fba6fa1ac438b87a0abf348643a0867f0f4157763ab95dcabef24343d655f587b24e5aaf9c30707764df2af5c1432bd604a428b8594892b50d424a55f1860e0eecaee55ef8d2e18d2af6d287239a1802af5c1432bd355e49f2859aabcf0b9495c55e58e3a0d52af1c36b234557861db8bb6abbf1c5c1aa55dd86ee0d52aedc69928c5576639894b4abaf096405047f7825a1fdaaeac53f0251574e96395a8aba3564420f48278216209aae7c08b019602a2ae6c27f0d25572e1f395a4ab93074c10455c78036005c0a6843d010d57162198086ab87011c96a55c18ff256fe43b84dca8af1dcc3b79456ab7b0234ad555bb8dd61982a41c809109e0da2149c61702a215d2144c2890cfe0a4aa19c7610cb92246013821d0616520a2adc55b28662242a6ad4d50ab156e624992ccab6f0f9c20755b5886a107aad9c183051d56c60a9877d088215c2ad7c3ef085e100aad6c4390ad956ae06b846d015156a604680a8ab4f1d6c2f09396ab4b109420755a3a8ae04a21a3c347069e1cb2ad0c817038d567e1f38525081d567607d8128ab37003c0545599802e006c043432b802a0064043432386560c8c3965597884a13723f7d2c70fdd565609b831923f65116a22811687e30fc42015593808e0f9c9a351f3887e18648f9432d847e1972192c11d064a0cb439655918d9a192204ac1350ff9024e04980950d25563e01881c7102e206440187e7000a044aac6c43b0809533e11694ce8fd300c43f4558b828e4f92a0dc48b2835562625184af0d25416e21e905aab0f108c1f3840f07fe20a443855478982113c25f943125a31b54aa352cda5a24b3460e85a717d54b4696892cc896712cc25d869285630aa41588692ab0b03a423d80950175560e07a831b022956060158419043955fe0a38535025155f63f2884f06c555ee0408085080a00a408e52e18272044c9708558aaf314ec0838128a3d301fc8f4557788b2166aabac21d0046031aab9c77b0a9147ae07691eaaae300d4215928eaadf1d040ff556d8a4634c2ab5d20b05560d52ab4ccc30bf233126facdf50bf237baab3ce2d0bde38d2ab2c0972499558e6a585f91a89555e3459556aac30dc4a8b555f80960134a144dc79b8e17e46e54cfb99f636246e0831d19fd55760668ceaaab71084a9c9550aaaf0a44a11828eaa5733e409c8d76a7571f1435887130f421a2c31793ab2aae54ac0c1955aaa574eacaab8d670d621c4c3d08cf92aba54ac188831d0632356ca8b8d62aabb1a2c317817b2ab70a3caa68d84aab311b406b80acaa574eacaab8cf90d621c4c3d085b90c62101c6b7868b0c5e34cc0c280f5015e361432b86f32a9a35cc1458d610852552c11c80dd1abe19740228223088235dc09c952aaaaf1ac438987a10d1606041f0828eaaab0c6409b8114a7574eac394862f0e3618cc1ee82dd05ce554e1eb949aaaa3382c2148e20a5df4bbc6cd554f863a4f02aa6c6f50cad4eae35887130f4216e431884070b6e1a2caa2862f04ce1e44147828b02f602bc0c193ab2a5b1f2432b4d0b827a04d468553abaa5a37a4aa68dd31a2608dc9d5554d825604f409781351a1633dc2ba854929b210f429a9528a75718cc0ff83112a9a4eac07a80f31a295536025924d01e24eaaaa5c68b2a8a1c9c3948713009a0cec926833506860432a96c7290c661c4c1ae833503fe405419d80850102087c926857501e237a409d952d1b7e382c6898dab1c5a036418c8115008a10ac9c4554981be551e04780c6aa8b00ec01b8290a7574eac1d7553b8d161ca43198713051e0a2ca76953aaa87034caa0c08d014d508e3199422aa7f05342ba553d81ba033c675553b866a07fa67dd53b1a020c5c67d553b86320c6c6c555398c3250daa9bcddb0bf2377a961c1d3258554c6a9887e2aa6b034c06d8cc2aa671f9c3f187f30fdf200c3f755319006045aa97c48d080d54b601880351a0954ae0188110aa531a0434484beaa4f0ca4a8b55259c4217e47164ce1808a010467055239b7e088c6d55521808a36aaa81c4332a05547ea8f8d771afe17b46b9551faa3e38542f78e1caa3f17e42f88e28aa3b342c2fc8d06aa37054c2198574a5c703d49715519853633d2a2ec69728b9545e31994f2aa2b371c6e2846d1971348e02380431a45544e06c9232aa231c6c3938547094a1512a7fd50f1af653fc6bb550faa1e17e42fb8e22aa1f38642fa8e14aa1b18cca85c23903fd54262df95078a1215faa82c63108094c1e039807d01d2)))) (q (q (ReplayFast.packedGroup 6 0x5ac8e9576782d64efabb2c5df2db95d8eb6d9300aec3114c2d8937b25325c2e28a85172e161a4abafc6ab09d2127abaec17906610f2e18083caaeb73c6c7f48199212d5d662749757889e125abaac2df04a649eaba9c4e9089e4da2b02c30104ae581445981f72ca55d4621b840897fb1a945fe574f840a5c6288dc5f722355d36b73849aae970b24ba4c1e705110f2e1e5932aae8f0bfc08d836f06694f6e35893ab27b55d1620e864eae870a240c18330ae83114c24c573f82960472a0bc453282d5cf6093851302195cee3b08352a7bf18ac9ef57398ec64c62b9bc6890e595c362d6970cae6b1b343235733ac161cb2b98c4590b315cbe2658626a54f085c953572d8eae1cfc1b8877e830f00dc01c8186ae5704a41aa5729a86a12faa34c71528d15c9e36a84c48ea71d4c32357258e2e1c7c3bf5723809a013c32757218d721b6ab8fc6a5088e11dab8ec1d906ad5c6e0ec821cae331ae43a48640ae2f16b40b5921aae2b135406986dd2e2719ac23b571181ea0452b87c7490ed11d463158750ad270c24b49570d88b217542cc570b84be096c016570988be1174b05802d03ee0cca56ec73f15b95c1e1fb948084ef1a8c97388352e0a09dc1fb80a309395c163518634ae071d2431f52078172481c93d5701a41e0cc2b7fc50f0e595bf6185802cadf70ec4b4b464d8ec219321c7c5830ce60e3a94bc6d5252d51fe222947ead3b086c1a953f1a7e25a7485356078d5e581a73bc6d5097d39d673b846b1ce95be604180810cc15bde86f9477a8ee1b62b7ac66f11bd1d463a888dea9b3536426056f3840a0d741a956ed8b6a02e40e596eca6670c0c99956f1840a0d749a056ef81fa0472338c7871136228446f92af0ce20e4a0e5c1cb02365b0ab76c6b30d0e50c4a64954503f213dab75c5d9272d5ba685f8ee703663efa999c25526655b9e33e86910521530622794c0adcb096c10b81e4adc712742178494ad435a840b756e1807600dc14456df82de03f40c756dd8da60f3432c56db816e02c40634c038d361a5c60156d989ce127ab6bc02902dd5b56413816eada70a240bb83309cf744e42368e7aa3eb1aac8fa56d181ce02eab67c1f705215b367dc81b31dc15b2e76b8faf0366422ab64cee31f7606cc85d560dac1a06740cc8f12ad8b5954b6256c783f20cc2b62d07b1f5a06cc76a5655acaa3f540d08ea6ad8716d405c818ead833ce47aa81b31d315afe0d08ea4a983139c262525584ba0e72247d4c124aa0e7a23ec47d091e1a4ab5ec8850db95aee34b90df28ee1b6ab5cc6770d0a124ab5bc6bd0db55ad60c780e726255ace788908903323f7aadfd5bf00d15ac60a6811cad5f013c20d802cad5b08c410e56ab883615029a2c6870d161a449a256a9828e04a2a2ac21b28a94fa63b093e8ad4f1b3c10b81e5292a19229a0c7490d7219049a08768ad4b1a7413b56a3893a126401e9252ad43009428c569f8e8e1d3c60b5349a5ee14242e59349120951c639986972cde5394164890928e20a2ab4ec23f086a1982a3ec70f28f94dbe12a936ead374b9c442863704d61b6ab4cc14502515a5e10d876106a60d743b452a78d9e4a9ab4ac1e72d215a4e12d821503c95a4634f87370c6d5a3e2d6968dad0e539c2cb85990a2e5a2e22f802cad1308640f256878a2a11742ca568588a65a0e05c96818d66126a9ccc4470b4a4e649ba533383ee079227ec301266513de27e84f6acff1a5c973888521be11ac36c567d88ba117ca73802d02320622b3cd6790e5616529dec5cf02c216949de567b8662423c14481770b3559e62cc85950e2a145419981f729cd59de3568257051559d6a0994e4ace71ccc39b8c4eace308fc330566f8d761a5ca3d94e4acdb1b3c10d92a6acd71b2412982df0d5a0afc19d828aacd3095c8dc566784a61ab43494cdd8b9e05843d687ab0cda19ac3818cdca833139ca0c5665a38248ec15052738d5a116493952bb8a1e4aea996c4470b4a4cb2b31c6bd0d863132b30c6a10d2e2fcab2fc3930e16160aa4bd4970db559761d4824505964704985935d906e23fa281d35d247914062808502acb71a6439c874729ca2424483890525ce21e43ee86370ed20c5c3cb55d9a8c64aa4524548785ee0e8ca43558f826a563a263c233098d46fe31591bea35f1e0c8d7409f8d1a027aa6ac42b29a9156e09c855aab27108cac9432582960c92127c62f049d54ee33c953aaa9719e4aa55449826e51223cfc6af0f3d4b0609e92c0a6331e3c98c49038f0e240a448d2631121538e3a395d8977b2ef4a7148398d7a20e262bc04b18ad57fe1b595fe858b08ec1625583826e560aaa7c2212a9d596609a8112802716f400953358e924cd2b0ac43f2c29506e06f941aab3b0504ace53c184424f02200c45108014c1e33c9306a1bf1a5c86f55578cf2555a900c14b240150ae1b8942a99171d846454c69846a31a2834c0d120d13d7606e8f5ca6531d349944ac98d322b22470c74d11c1235e3a688d6855708bc15548cd8eae2332968c0df25a150d62179434acaf10e4a82543b8eb250ea907c03b241d46be31591af24d1027e413809f02dd59560cc819d1e11582e182960aaca7494c9218163073d594616f8814ac9f4abc47f8798ac9b046419c564b88a616c42cc56498f9a30c2b23c7c91865477e8ef87aeac8359046198c2b0d2e) (q (ReplayFast.packedGroup 6 0x47d2bf1c6c32fc55ed639787152f695dae35998b2adf75bec3d556ed86d60f04c5a56c3886a08e43305417839e1c5438987112dda072cb61976b065e505cb3d82e709ed62d638b870f2d39100605c86b305d60f8ca3681c9039a100404358b3adda5812c58c047008a190ac57c70f06d60eec93896f52f5a6274117817107c5061e0e79381030d5d9e1df9766b15b5d9c3da87170e2a05ac1cf86910b394ade2ea92b6b15708141a958a991e646acc53c3b70f55629634c879511e646ac2e49286b14714d42a458a18e921a649fb54a98d325c64a548794b13f1d0461e589dabe65c02c4dc3c32f0562660e1957ca3bf21341b148cb8b96477c4655897a86a130ac4ac1cf0e1e5bd41b595e3312256740c7833105025c02a09c74728265cd2c49c36b3123073c1f1588f87ee5a12955c6bb2555623625f988b8866107ac44c7550efd5d2e34c96912e961b82b6ac2eb24f54d2e17597b2a5db1a942d087030dfa4bb496452a38b42490495187ab113e1c0cc0a51ddac225b52456c8ad23ba50743d6889f0dfa198c9a558878206621604b816eb1071714c40c74f250d61fe2659290b0fb1f749ba587b8b464dd2c3cc25b252d61de20884c0b0eb178c25f52c384424b0a9b0d3612669044609c80f5022161ce22784e90925536e21394dab0e3173497a529584ba4a52b89d7130db10bf644f82fcb0df5a4468bcd1726e95276351844f09d25272c36d2d72a8561ae07987e8b0d3111c4514899876e2262bcbc7292f2d5e163c49784a3eb1e348fa54b38b8252cabd1c3c12f45190e3a68642aeb31aacbac53db8f124f6a601c69918055a261849688994b1a8c6525867a3e2021c02484c0a96f1cdca5b533d8e664cf2c2ec37b30b9606e16e981ab0cb111c2d08476b0c711dc43e981c863f1a8c65281ef063d618609a87e88c970ab4325576b839e16d405c86b32d86062c07e976ab0bf0ec41c9585d84720cc2c2dc3a315a161662ef9390b0af0f14bc1571581b25c52c2ac5bd2715614e3578564b0a3174c28784592396528c309936ca70f01fc9c3584f88120fd2c26c8a90bf5612e35c86d8b09302e41445847878a569aa03c629280e608ac09c75f3025611668b8794b08730742a78c0eb0831b1c261583f89a21a6c36e583d8d761b62c1dc4ab0d2560e6227849a952f168c2d38a96a93b5274249583782ae062a9eac6c727a960d622c859cb06717042d193d2a52f1e3494b5831a9ca241c43c945d0be6608a3eacbef27622c0a286c50d0fa960be3c68459252e166c0b2924caa170764a85582d8fa230e2c15d3b1275e2c0ac14c4470b424a7a342c6850935609e3c386c30496228ac12c54f1825608e3998766afeb1e24bfa58218e665a6ac0fc24714cd607639986a10c6d606e129828a99bb153c2fd48999132471466e58198ba23172c0bc66b0b090b0634882c0b02b17049645813883a152ac08c07502365ad2c07c2530581603613d82830d255b1e0b896c7010d602e908818eb01303f4b5844158ca21d7c36284150c8d601e41f82d4ae5f1d9c36c854d2e5d601605884550931600e0b5970caf4b1ae4bd2574991f6492497382c92e925a42b1fd63f0a05600612597feafeb1b549ed51a980365fd20c3c16b030e062c8d4806b01755ffe1c592a90f395d0e08e808103fd59eeba1967aaffb0954a854a89951247045a4576f8b625dbabfdd6af0c9d5fe62d9935692031b4c48057f78d321e52bfac06d02395fce03d82f2afe30bac93e57ef882e0fd2bf6c03d006e126abf5c5750a8d59de1759676af9b5f34a7257e988a616bcbbe87150b2958ee0a3963aa54f096c95357e7819e48cabf2c30f07355cd63a39286a617483c1ab483390664c2a422c7612e690c860f78ca5108a0c82bf1c3b924795f86a1a8492aefb1abcbbe57df876e521aa13c3b50d86092ca1357dd8a1e289abedc2cb0db50c5618a8636afb30e4c0ab9576afaf0edca7257d5a41e0d42be9d1e511615bd617f836b06a519c60b08787275e19c442a96f50b095f46b79970eaf9f068478657cd920a470ca4357cb8d921e343559760af930b9415e57c7a39605d48e357c58b62472abe1c687051d5f062d894bcaf7f08541a957bd8e565bf422e859c96231744588568bad0e5a2c2ca57bb86a65ee610288e0af6f05a422f859caf6b4d7ca5157b38d5a0a3a321c6bf0c855ec60b8856eaf5f0b741f157ad8732532c10e57ab82d649c2bd4c37306a95cae04083732e55546e2a2951b0a955e9ea688184af4b5c3c93286daad0b16c4b4248db874a236abd1c25305ba5152bd0c161070a291abcfc69711455e760c4818f012205babcdc3b32bb15e6611782f295932b243ca57978e26483c19957958786569a523c3b3148d5bf618496fcaf27039499d5791a926102421b86faaf1f16cc7a7475b8eb61cb2bc6c1e500595e2e28785dd0b395e26348859aaf0f00ec01c8338af0b1d04a4657838bbe4e5aa55c75b29555e060ab91c6a35f1afc8d74ef7a0ce3f240cc8ef685fb23f498f42fb85fa0bec3ea881f03e15dfe0b085cf166e15fa62ac5d118a95df62d787a0aef71b1c27486faaef321e4b4b57778d8648f2b85d2992e16166abbac22d04395dce0f786a30c75593e19d828891b7593c46d56678d92599abb8c4390ae95dbe05c818aaedb1aac01e80372eb15daeb08816eaed3) (ReplayFast.packedGroup 6 0x2bb2650c7472e6a4fb4c1148e9a2f2067c79842078faa100438b870f1942242448288c30fba081c9d1937525f223a49728ae306d60f04b7683532f722ec2972c5a30faa17943a384010e820edc1d3983125ca4cbc9a68aed2f462a4a9a6d34d2dda253c1918a64a65f2bfc611940517d54b961d3874125ca4cbc57f8c23280b5d54a2d52e58e2e1c3c57692e517e14cbe1d3934d265e27dc4939755129d4d36bb689f2a65f1c5c387832314ca2a9c972c36b07825eea474cca1120a1f7420087d5040e4dd42d1859f2746241c43c89090e8e0ee4c1884010d3e4b9c3ea87470c520c4439787150ed21d9cb48863506ba04fc2aa81e704520fdc19883e9173a2eac5d986ab08a647540bb849a87d3609c1b183e9265e2122103cca1120e21e44848741176e4b941038c450d9a092c1db874113fa28043ea874706221cbc3b48767027e15549a6820519a623a411580bf29c14d363a087d50a9e30643879744840f3284484890710f2242c4098741176e4b941db89fd1402230c3ea874708020c4439787170e1e238499a93fb0ece0814103835d027e109c1ab811f06c6213494781c5017e06f2972c74111861f5420087170e1e2c2c9728c4511c24cd4102835d07820d4a972c7412dda2c2a650c7d50e8e4a6c3d582a1076e2ba65d896ed15c51f569a6839919421f5420092e515d24be23ead4050faa172497284010faa328497c88f323ca46acc5d534da80a1f5465085c925ca1f5420092f911e646ac39f934cb1770edc33658958b920a82574c8f3235650143ea85c915d13286c4a92e5280a1f542008ca10e7e1c4c3888bb5074e2aac17598bb11f623cc97391ab317a2c24b339695211d62f636183b50b921eb2c5dc73f13f227ec972940508021cbc990937517ea168c1918c24b12b4b94a0287d508021cfc38a83872cbe2c24c5d82a1120a1f749ba85a3312a3092c5dc7d50b925012c5cd23b0f5962ce0bd8492b13f1c3c39f86ab0e261c44b0484e9089e627c1b586c72dea62cca1a97590926060cb8058b386d61c4c38884c3268a58040e683e2b13f1b1c17283c10df65bd494482b5098562761da87aca80b1cfca028c30ae0b5c1424954058fa23282645d813083a4db4645812724d919b63d687ab0cda5012c4ac5a727022fd2c48c5a517e95c16200872f07ee0a8497e9704a7f313a422786c70d561c5c38a97590926060c0bd96db0b6a130c2f1853f082e4fe2c16c4e9089e1b1c98084bf2db650d4bac576ba38e05e4baec36b0661328639f8ca1184a1d043ea8715256e1e8c3e956c7876e0ee4b2f8b08a6cf0b3c26a86dc95d34a6c39f8bb105425bb45744ca18faa173c3ea873f19424b94200872f186252cc2d18c1726ea23cc8d5929b188649d49a6c2a11611328639f8741189e32843ea873f269a1584c578bb4a69b1cfc39796c70e9e14242e59367176a167c1dd98948ac31b3439f87150e1e175ca51841d0ac24d32b63c36b0e7e1c3c5e083bb2bc65bd4ace989c99431f5439f8ca117ea5b1ca0c8aaaad8f0e9c44c4ca18e5e169498f88f3235647942e78ca0acfb1aec3d647d5acfa1cfc61887c10fa959f697287d508021cfc38b870f07865e0c9cb95a7184a16f460b85a30a124dd4479924f0afe055c0b0839b1769597e9da8bb4a83b16c4c2c540387864e5a972c7410e7e313a90dc5cd25c9291e38a870f2f0661642ef83d32eba16723eac73f18a10cbe0ab9270864702e438a87130e221c3cb42937b27060cbc21b832306fa5b1a200c4010e7e30ea384c5e1271510063848baf080230fc1e493850e1e0dacaf196f52e02569cace44018faa2c0c1dc87d516061b0c3a38a47183e1c245d7840113ce278cc4f872f0e2e1c3cc19923d185624143ee87950b4a2fbc2e7976b154a09141b583bb06a6624410282c919a5291e38497ab175d1c2620087d51606279c4f1989f0e5e1c543848157148e30fc3a386c3076a48f4a018905074e1f7455287950b3e058460f937b0b362fbc33e93a31856486c0e798952cfa0f5c9b74a478e1262cc38481570e2a177cc1a4709a83a307c5238bef313e1f5458184010f021cbc38a870f07661c2498f93a30b3e4724615470991e647948d5824b07261c24382965f0cd648f4c4d8c3eacbf23cc47d824b24be609c35e8c3f0f7e30e2a0eca4717de627c3ea8b030802092c39785a5088e1e54479982d249e4794b2f4a47b13e1f54581840106d60e1c4f389e30e5e507460f8a47074e2a94a0b8c2b0b46170c3ca98b791e662d692791e5120560b63ea83b31605291e3cb88f323ca291aa0ec71526f610041b587d51606279c4f1989f0e5e0ecc1978aa5074e1f84464432f8b6202e49c19685086e50740c7832f02365b1e1748288a83b07240e696c688031f5458189e713c6627c38a86990d4a1a9c61c8bef154a0dac3df95f3187e2ebc3a383b5305a30ac05c88d5065e07e4c5a941d183e4dec2d88165031e0f6420058b582ae4decc59c161183d51ce47c887911f6230c3a4872f0e2e1c3c32096f30ed11f563ea8c3f079a1c3cc4f872f2dda5bd43e087bf186e08146158c390e921ae434c94a92e32230446188d311d651ca3ead89f0e5e1c4c38896ed186e1f5435286a717de50b455247d5a76a2ebc1b583c10e8e0edc35f93b5175e0a54281926b074e2a9416e87d53122169c61551f58d92))) (q (ReplayFast.packedGroup 6 0x28c3ea84010e5e061c3a08c53186a4c8447d92e7303a079c164855283ab10040c3874118a61a7c3ea872f189a075461a93210b4e134447d92e710f62214c0e86e12e26079c16480a30aa709b41f4c289155d07560c3874118a63134200869f2392167c9ba88fb10f622140ea84d50dc20354b8941d58802061c3a08c530d3e1cbc3ea8c4d2392167c9ba88fb25ce18d41fe8a0911f221e40ea86b9188e0fa460d874b0ed24d3450285530fca213c20087d5030e1d04629859f26ea23ec97388f910f21cbc3a58769269a154c188836283ab061c20087d50e82314c34f88850e5e4b9c31a83fd303a230c3c08a09140a18a418886db0db2037411384631146075440f882110de1f8c2a98c1b2b960fa4b818c468aa71d2c2a98766a393073c0c3874118a61f5462684010e2a472461485a526ea23cc92788f910f223ec442869f0e5e486c60d85d707d2311c3a486b92e5d486e90d8c2887d3061c5058a070bae0fa29dfc7490d8218fa134c6ad2ca10756113826903aa07c2975c1db04c94a363a494aca45b30d460d854f25d64dd2582c5ad24591e963d287c117d91e969df928d08021cfc3a087150bca2e74a1d87a5259a2fac9ba816111e6493c8f2857f253e2c14385867330bd1e962ef87d529c22fa42a7873f0bca152438a943b13524a345ce93bf0e1e1b2cb9184590f4a1674a739163074e291c0fb8a92a9c31c5439f85dd0ac150ee2de85c30b8e2fac2b08be8a77f1d045fb528d8e822fdc0c38741251a2fe49df87c125994efe38a8cd2a6bf1af41659248a51b061c5fc928d2ece2faa946c401077e50ec2de937511e6493c5828157277d2c162bf850915d3569c5f447a58d9a1c54387841907ea524c323456194a2528cc28963b30250fa638a856109e2322a0c3c1870b92061c2de87d50e8e1004314872f0e2a1e94574869f07d24d7c58286c3076a48f44848905304e1f74222928d26e92c1658085d1076e2bf48e598510b3e49ac582535f87d21e949af97ab15c54d7e1f487d515d2061c3a384012f561744bf196db17510fa63d2818726be061c2e7818729c2146c3ea8ae908021a7c3a386290e5e30741dc97e31212241c48292e710f21f741f49375315e30845d593fb304e18d42339586a6bf173c57f4ae98f4a1d046198741030e2ba42e78c2695d31d0458586c3030e16f43ea87470e5e1c5438797ab176e0ed42e88c1930a2311491e935f27f51e960c385bd0e821c5c38787a513fe280c619836b07820d4c10a85cf2d1e309a3d2c1870f4a4ed41e096ed2d2a173c57483b7175551ce2e78c1c8f4b1e940c385bd0e2e1c3c1b583c12dda0d4c7d9821515d227acb478c2c95d32ba493447a5a76a0edc0c387a507621f542008bad0ba22ea4c2891cb1762167ca399374adb7472c482859f30f94d7e20589070a8221e49af56958b9e3082a70c5cf0ba2303aa0bcbab0b462eb29b1d7e12c4d4d5613c80d504e54d361149690a65f493c9b1528d8b3e165293bd67f269113ee2da84fb0d561c4c38896092db2113ca40825d2db650d4c2051b1882e12fa574cae9120d334e2cf816b2f124f12574c87911821f5420087170e1e2384b79933487d3175cbda42078276071c9468362830f1f5420083110e5e334c57491b124ee061c55483b70d760fa20c3c72f08021f543a38cd315d246c493b8187040e0c4438a83b70f564cbca02836b07d230bc4fb89f3282e2fcc92092b718450fa63a387ab12124b9c34f93d30c523284b37967528ba59fc86f813f04560374216886507d2601a997c2dd0f461cfc3a092e586d60f041f181cf0fa549de66991b10e5e10043ea820724ee4b94574869f0e8e0edc9e9859f0fa22a8cba9836b25ce10043a08715259a5a54b3d52e58e8e2424c53527795d2081c17587d1154546c657487d519a610040c38a8324ee46c45d952778d3e5cd435d8909120a4b9c44287dd21be5a4436c86db26ea0fdc23581e709960b242cf8b9d211e1acc24951b1830e081c3e88bac95d3061c10391b1175a46c43ea8cd308021a7c0c387470e5e49dc57487a712125a6c3e88bb295d31afc3618ae8a4ef1f54200869f0e8e1cbc38b92f9296a23e447986bf0d8621e48d58bb12df62b8a8d8c7d519a610043a383a731524be2669c741030e2edc1db87d513fa28043a3840106221cbc6698c4b194259bcb3a945d027e10b411580dd29c1334e3a082070fa230ca0c3c1870e824ed49a64187a5ca57cc9da8187265e29920c3d3b50faa100434f82070c521c5c38a8cd324ee167c8d88187160146c63a387830d8609143d38909114611149aa4cd3a76a334c8d885a5265e2bb28d8d3b5265e2bfa669d3b50b3e1f54200869f040e1d1c3148cd30d565c041dc91b1088a13a4b8257018fa22c02669d3b50faa100434f8747280a1e9ca718cd31211501635d86c3160d334e9da84010d3e1cbcb4d932f160d081e10394052e02168c38b93b519a60ec41dc839b02d62bfa669c5a70b4617943a08cd30b3e4b344d489ad26ad334e9da87152702334c57f57018e825c0458583b919a6081ab80d3b5040d501610393b5040e4b943a0934d96164cbe1dc8cd38faa1d1c38795f3077649c41b596f525e20814b8082432f62334a972c7d50e8e100439787170d3e4dd49e988f307620ee48d593712e6a4ed4583839b2f56627c0ab8aff2732) (q (ReplayFast.packedGroup 6 0x2a8c12383a7245a457c60e522da71616f468bc16127b21c2c2bf47a585f609dc3898711285907a617d83cb0fae2eb413b8553080207a497c83a727622a8a0f4c7d70b3e1e9460e82fb07962eb413b85530802061c38987110e1e23ec973969103ce50b455181611a2e0ec4ad3836b03d2578a3d2c1870e2a616217dc7d70e820bec52392cc85f71f5c5f683cb175a09dc2a98401030e1c3c9ba88f3249e291c60e844702c261542c042778aa61f543eb84010d3e1e041e586290e821cbc5238277183a2eb4580824b0d7a0bec9668bed26ea111c92e42fb8d3e113c17d859f0f4a234c468886d0fba437c97c83f7074e5a0c55147a58d7a1b6c36c82c90596132c9038aa285f71af49ba935f249223ec55182c925ce5a440f3984884ef1cbc20083cb0aa61f5c523869f04ee505c571937526be1af447d8a8324924b9c44282c92d221b640f384d1051202e45ce42778e5e1d0420087d50aa61f5c523869f030e09dc966937511f623e447992e71186221443c924f21be158497286d909a22bb43d28bf12b0e4efa13bc27708021f542a98a47245909de52385530fae10043a0827726ea4be41d3945a84ef1cbc3a084010faa154c3eb8a47030e0c4438788fb11f223cc43c91e50ac20bec57f8a6504ee1b4412383a7254a1eda17dc8850d3e1af436d82fb0596516a17dd2e72d22492411390df006a1a7c3c0862904964d7c4518aa1124a112422582fb275d4b9633586bd253e2bfa916c6b3017248b49ba88fb25ce221486f96912e960fdc0f384cb2dce125a916c69f0b3e168c57f844f0d7a126424d84cb07ee5bda915c0b924371accba64a478aa610040c3871530b211642cf8a4723934dd40f388fb25ce5a428afc1870e2a5072886c50902c2161268bc3a711924aa497c45538aa61f5e3e081868aa7154c0c3870f2805154e3a081870aa6177c61345538e8230cc1e58bb7030e1f5439f87170e1e05842a98b0b076617842a48c190a9e0f0c3df95e3206a040c9f291772e56020c33045538e8216f461981870fae061c38783c50faa1cbc3a5854f0ac2238c44195e3023e4a2a1e5c3cb315a061a1e5c1870f82061c1e587d508021d04397870f08ee154c6258b0b18661a5c35e83bf24324dc43438aad0f6e0b2c36d88d310f215843ebc5e11831154e200869f0fae11dc0c383cb0faa1cbc38b870f077e48641cd9371299619fc343869104c6058c3db8553160252bc13b45538802061c3ea872f0aa630bc19185e11829154e0c387d508021cbc2a98aa30646178454f45538d7a1f5420087410e5e1c549af82cb0b3e4b342d196bb13be276c1fb855300591f5e23b818707961f5420087410e5e1c5c38a870f184e308c4eb89d315fe1af41df921907364dc4a65867f0d0e1a441318163154200b43db935f0596167c96696bb07ee154e24984fb894a0fd223bc7bf030d0c8e34f94ae84ef178457e41d58bc250ba0c3c1870e82314c0ea8bf904ee02e45058a0708021cbc9d88323161a30a423b8c4d2cc613ec61a85a32e924dd227dc18704ee0754a0c8bf888ef02e446a87d103ce30d4b4885a31a2d09de0c38aaf0802061c3a08c5309f62ee41d392f911f64b9cb4881e72eba10040c3874118a61a7c39784fb17720e9c97c88fb25ce18d41fb8477189a09dc0ea8bf9293a060cbac44fb830e1d046298477189a07545fc84010e2a4e0461493b50aa623ec9ba85a309f630d22a9c18703aa2fe438a938108021d04629869f1416281c39787130e224b9c31a83f72c1260b4131826127f111de0c38477048e09145dc93b5161911de39787410e7e10043ea818708ee1b5c13b81d517f2314c38a8553074e2ee49c093b518522c349af96630b3e168cb5d97071869154e34f92f911f64b9c41a88850c6a5a9437083f70146132cbab44778dae0b2416592e5161909de0c381d517f210043a08c530d3e1cfc3558c4d08ee2ee41d392f911f622142a98b0d04ee0b249724277830e1d0462981d517f21aac626840108ee2ee41d392f911e6493c47d8885048e1a7c39786db0dc219ac26582770b3e16c42da8c29253e30d22a9d6632fb511de0c3874118a61f540ea8bf90d56313433f84010d3e1cbc38a9381278a4864614816302ce0ec49da8b0d26be598c16588390b3e168cb5d86db040a30d41fb88d309ce21b443c849d2d22154c0bb81e708ed154e0c381d517f21aac33f86771416281c39f87170e1e192432784130832198411c978c88c72ee41d38aae83d3567419841d583d21f440ea43e991e64be20f4c4610802061c3a08c530d3e1f5439f872f0e2a30d499088fb11f24b9c43c981d0c6a079c1f484d308c6158460d855303d230a22b0c74b2455154e2a991ca83d31a7c99088fb25ce18d41fd83fd303a23cc92788f910f2169c5048a050b864bb494f93990ece1da45dc815702b6057c09f934d09fa1f8c55781e90fad154e2dd85db238e15840bc8477988e0cc41ae933487d31f54200872f030e1d046298c35264223ec973981d03ce21ec2d3869f0e2a0fa4c328477185211142a9976b186a306c2e3922c8aa7472c2ca85bd24590fa620081870e82314c3978c35264223ec97387d5303a07542a9915f07d24434379911287d3028c0f3827107d1457e3a081d5030e314c61a87d508021cbc99088fb25ce607437a86f905d6457c1388aae8aa7) (ReplayFast.packedGroup 6 0x53f46e991df0622557c38d87290c6618c46f48319062e0e8c6898d9b15a20cecaab8357015e5d72a7ed4fd23bd5db65f28ad12aff0e8c6c554fd862254345cc976d29a233ea8efcb990e361ca48ef94fd2fc208f41eb83532afe5e5abf0cb992aa7557c39486490d1619e43198713066651bc8af924d2a7702bc14754fd8c5e195c44387c51735477e5cc88870e361ca431786330e26477c5cd8335066653f40fc953b05ba554abd8c3d706a554ee443868b25e22f9c52d8de91732557c38d87290cf218bc3198dbf051e54ec6ab83891bfe0f0410e8b3f06ae5464ab8c0fb011e4932a7ec71317321ca41998887189a1c6c3198ad12f2e07f41a98235078236fc1658b3ea3bf2e646e9871b0e5218cc318871327561f143e58b6f066a0cccbcb81fd06a636ac042821f046a0f6402284052a7e36fc6c28e0b1c5a036409d957123bd2e66443862f06ee0daca8b86571b362e645cd93ab14fe37a413583dd1b7d2e6631783770cae0daca8b8d9b110e1a2c33c871325e237a46308b9917ca1e841e983dd02f237fc6df8d5704d60e245484be5993e07bc5684b999bd21a2c33c93ab05160a4452f8be7079e53b46ff83891aad221e626868b0cf218bc34c888706ba0ddc1b595170cae2e6439c92f11bd20e941d48bb117ca2a4435c874905160b24a4b4b998c5e195ca8b835d0d321a2c33c8b8d17262e6439b86b92e1e0f744758de905165a6c53f4887910e53acbd88dd31a2604dcbf094fd1b3608a4bf6d44506c55f86a118dbf2b2a37a2beec2f7290e091c0ca8390af770c6ca2457b1910e53aca868cfb16dd53ae39487130669221e4438c3e97f700cc11492d48fe32fec2d187f097f731ec2d38bfaa55b1a2433c92ac910f221c38d87290c5e18cca68835528525db41e0821d00fa020408e802101fa031c6988d57034a33d2443cc4d0d321e44394862f0e260c4419981e729d6195c3e996911ba617940e788b110da361444388d318a2311c35c97190db60894bcf54eb8e261ca419981e728de557ca758039249a1cdc3e78c352f625a4443688f926422fe2bdad2cd1c655d5631986312ea95ec634486790162126c2cf986ea9d7595ca75576bb08a18d2a75d55f0e26489ca75976b24ae08e456e579f81b2081a905c36b0e361a2c39486790c5e18cc1aa942907825e5c905821caedb1c6c394835528520f04bb6578d8cf21c4c0c087a0af130604249576d8466498abb5c62f2ecf01fc03e865aaebb03ec0165755a9ce4a6263fc5bf18fd5d4e38d8729055e0ab41a9574d81f64c52ba5c23503f95d266b78cbf1a86034c09a986cacb3002cb2c5745a8de02bc9265737a9de0d4aabfc2dd24c555960819564a68755fc71a46418e921ccc9a18640aa3354646d550dd86320c6c86e5733887e4a9295fc40b0c85140621e85010ae9494621e92be8c874a6c9288642ae4f170c2c051d7adfa475aa07c509281d529e3528731294e4c7ab83c731314152f628794bca70311649c057058da2113c26457038b465bfcc265701a5362ec2b7fd2590fba4b2437f93f8adf701c4036856ca5271b1c0278049089e4a4ab79c06d00e215d2b76c6cb0eb25c8ab6dc433087a12fab61c04b009e152a3bac7752fb95aeeace8250ad4b16ac273849cad2b17b484956838562026ab28c3b7149a47148fc55c5809e5712a70c6910cfe5fb2a56c44f090a0fbc261549d8bbe50ee368942d87861962a12c14527c9154e3b08552a83b0e9c12383b5282f1b0c3d4540389da189a9fcc5a5263d4f0623288a2a77f061c0fb95fea773031c99d93b8a717064c78e53818da213229bcc44f2e4d4dc6934925111c14d7e218841ea69b1c043cb445f830e1e34344845f2e654cd63c697370b394bb63a687aea5cb0864b1e52c38c525e7a956c0b109354976314869f24ba4be23f0c7e1072147ce9f2818888f303a48f9447588f2199423a52a58c5e1972134c2eb04d20f040be83e28f531ea4952870128494a9691e86fd0f51492634c8796a45b061cad3836b05fe1d74af1959d06691f5e12987d6a2bf08e40fe4f0d9e1a41fc0cc8fd89913493c8d585810afe19ac38187ae948f46ac92785090b96605c97b48238d7652d23ebc6d325591f56048802c8f4b4de42c047418d3e322239fc78d2dfd1c26853821b09720af2324c187007600e419b4553a41e193cb61864888ef17c48b54401888e231a1e5c3c32bc50c8e77081b11f710bee40287d900aa045213bc22705aa20fc41187e7041b001c0f841e983a608349e041d5808a4b0a0c3c1e903aa1f5c2a983cb030e1f54200872f0e1e11dc6178bb30b464dd4479924f23ca170c1918903182a1c2458341e983aa061c38784773136308a0eac3cb030e1c3c13b81d503d2615c5d541e983aa07a413b85530faa100434f83cb030e1cbc38794af0e122ea20eac1e904ee154c3ea84010d3e061c39f872f0e261c4438782fb0b4652bc9ba88f911e621e492791e50e12170c0b0929f273215fc3398be90e06345cb6e942d30460e9c0ea42fb85f607a413b85530faa10043eb81870e821cbc38a87a50ac223943ee93750b3e616496693b115411e96387818704ee1c245238c0e85f707a413b85530faa10040c3872f0e1e0e9c97c88f910f215843849857181d07a613b855308021f5c1e581870e1e2eb417d81e926ea23cc92791e50f4a))))) (q (q (q (ReplayFast.packedGroup 6 0x32fc0b98d432f1a0604703849325325894be992cca8b3028c99b9541015a350c56881751c0d4cde319826704da50846c7477d815620841768da1101e4b1c3be8ce728b232fc04580a704ce4b7499b8d8ea8b318cc6348d8f05da368405588211006375c18e954f04ce51640488d4301ea045409a8778a8b31a2433c96d1092605ec0c08d431ade03d4bae477d815620841768da1101e200c02495611b1e1df46b7813528b200dc047924d01e2375cbc4c31d022951661768da101562084407956128b2363aab0c049047602ac96386330076545c0fe8c690622099c65f87ef2a8204b46a195651a411df6055882105da36846c7877d28b332fc99bcdd704e2553a3bed7890efa375a407ce030c66037406880d701b636c46738cbf1ade31a4bc48dd71b1e1df6133954e8a43108429042ed8686348419f8deb03360f7c6b740ab8d021a2c40782ed04620d0c19f984924c634846f582c3025a03cc0da81231c12146c25c8e0101563814ad88e0a8ef30f6c6b745218c5e380c21695511c0a1df419643cf8c5e1b5c70587790cad0bb66d082ed079d0f4621a84be85db18bc17681391c0a382c3be844106590bb601883d11c160bb41a08deb028a012c022882b047e14846c781d328b2082467382950532031c6d88015011e0cac65f8421305a1f8a290c23f0c6600ecab080872e66108470187e301ae037465f8c691b610f461118db13062382a176c145009618bc03f83d10442088c6c78db11c160bb499b43d1819201fc1a08deb008a20ac31787e31c160cb4ab0877d1b1e38140e9842d28b2380c0728ce6879f3684022880f00621c6c3948d2106b604b40798123079e36c411185211c1260741e88ce7033235bac0ec3d11ade03643f184ad1c0612e4c0e45218a3618bc31885210a4a3814c458e00b09308ec19f926306860ab46f58d210362339ac18c62f0ef25532c16c0d70196380c673804923d560762128e00b02f601c70057e78e521c4c19a9422afa7188c70257b1884254dcaa857898d1219e4bc4820aaedb08f437a865aaebb04d408a574d844a0822ba5c0cd01b2338ab01d6030322064c66852478db6491c92457458c5e1f3c3e886569beb37d46b556039a32069466d557f807218cc318809701fa00b29cdc1610b86168c9cd46498e5218cc389864906660cd4634974ca5b74b6c5f3985b1735540639486490e265d12a00d4011c594b1631895009b0f09bc1388d86a3bf1a2c39491de910f1a0434492c48167221c3e480b2aaa73294be99486aa7708fcb995537847a4a9296ec6332e952f966c98cb308da363a568ccbf08de380a565cd6104d6359a059c0b315a208fc443868b0c5e0ddc1b5865d2e66545c220923525e22b2c96d95171b1648d43e883df1ace54dc6488b8703de2b1a565c0b306d62e6ca8b88870d1648d49788aca95a302cc5688be506d654ec6f44be581661a2c5f2836b1bd24bc496d4be58166221c345867906d60baca8b828a95a302cc443868b0e5237a4aa995171b362b440bb839f246a4b6c5f28b9aa5b74b6c96e52358d1619e491a52db87520e9c5a84ad18166545c6cd8de90d1619e4666829104e22b4453f92f125b5554e1b580b2aa77545c6308b9aaa3332ec6eb846d1bb553f63f88c98a6870a6c6af4d159a2a33540cc8d32a41708cc10e4a919ab6358c18b8d6694bb11049524a59845e498a059c88714b2297454880b30d161ca433c871306664bc41458b9b15975db45f34a5d8e361ca452e83d506a52a4652c80b32abe1c6c34587290e264d0c1aa833325e22a449058b6e952319e4345828b0e261ca41998a7f15222b2c4a28cfb074a1a7c07d817d1b1637046d7979b249a32ec114808929314d0e1ec8a58a41733ec1d4817d1b1636bc1368cba97bb36b46c4826d197129a6114822b1b0d2976317863314b921a6434884c94bb0bbc172821c94b31ca438d888714b20b9417792632f61296634592f10e2602cc39483330cf20a2c1f183b1078229645b78a5d17ce2f94abf4a5da3820ea44798d8b23ca07bca438bdc94b32b2c5688a7f14d22a4434f95d88167557c44386d70e361ca43198631007602cca1181ff04020ceca86821f04ce0d4c1ab8dd31b7e0f64aab8de91b0a607409d883f10960d8c18c80af2eba344a059c8870c66580c3948713066a60c401d955f110e1b5c340868b0cf2554c6e986fb1b7e37a43e8920b0456050407d924d2a7602cc52c8a5d1932329c9a18267051e605cc16808f084238b467a85572fcd4d0e38d8729241e2b441a9826f0782333459f808f2a3102ce01d955f0e521c4c19a8887241603ec9268dd31b7e08ac3e8831103ce1c6cc3780b3241e0d4c1ec8d8501b2081c2fa85eb268638b2059c03b0d1619e414780b329f954ee34592f10cf2327c5ee83a72a762b2ac22c71b0e261bcc3bf58318f9a221ac16c43d0e521c4c19a814d302d607611580d905b5605e01d868b0cf20a3c0fc80e9010d0bb6319803b046a0bb40fe58078c5e18c429b841eafc3169c5fc5603846a0bac0fe520ba852482c19d54fd8b3e5d543f851dfac060e7a155c71b0e5218bc3198355055650a25ccd5371acd296e2d08c8e910f2e6431991df062253f46e988872756080452d4887973253f46e991df06221c6c394888706a60cec52dcd9b062e37a2443c88707762f9c4438a5b1732) (q (ReplayFast.packedGroup 6 0x381c04585e5007203ec9268089011e32fc56880d701521fe443b95971c02213621998068af7053c30f808a88e7350c2bd81911add053e2bd8d6f109a350c0a78472909b11cc2bd8d6f0116004468282d919ce06843068e0888e738142bd8d6f021e381c04585e500223414701842d01b611cc6a182d902ee339c65f8ad12b82573a239c57b1ade21340088d05007211ca426c1570af6043c0c5457b839e022a239c57b03263484673804b2ae1043e0088d0502fe35bc0bc8d430116065c3028e0881170044682862f0116368428d884d1c0a2f1c29f8e01008e109c6c7817902fe060c6a18dd71ade32fc09e802f01a6043caa187f311261f9c2ac85f91c0611cc6e29527068647b49774d8f802234145e380fb0282368442693370072381cbaa8e0a978f368442693370d1219e43898d21178e363c70387a1259a544424953378e361c9c025804f0a8d21366d0808b0a6a34844268da1011614d46908bc71c0e004468286890e4e05c42cd882ea5832a6c54b8a98905f1a2433c8713105d382e01c8679249a04749568565259937aea0a8c449b6319e438987a09b430044682959d1a422f1c6d0929902e221326d0c0111a0a56746908bc71c0e1a2433c87131b4235bc417c17d105d36860088d052b3a15ec6904bc780222f1c6824d8f8022341401c9755178f05fc426c57b1add20be24d87a12599208602493d0901f1be4a1c477d887a54fa3bcc43d0ae515ee0088d05032206646a182d919cd1486098974d06ce20bc42642ed8de6195a045c08b0cf21c4c3d086890cf2022c176849b1c0e1c9c2ca92cc85db38240458e0705da350c2bd86890e4e16540088d050d161ca433c871302fa35bc6eb839f0f4217ac5108bc718f20e941c483a716f237ac55c83d32a010bb60088d0505b2339c7048171034235ba16cc0492afd07c6317863126bd022e0088d05011605fc6b7408b9c12022c0cb8d42821f099c138826f1b1e4b746d8408b802205e468240118022022c6e2810f045608a46d897e71b1d00461768e030116371409b80111a4203cc3bc811503e203741558db083e303cc0218e030116371409b80310c5e18c44008807101a4a3c21084251c02107c28d812280230bb4701808b1b8a04dc018804b25820b64403880f0efa339c02087e3104236846c7831b2b0604546a180f1002207c43ea8521197d1f563198631006e1f526d0c08b021e1ca438983352a1a382a3bec2d9100e012c0458dc5026e36846c7803b2aca350c07a877d0229368616c88071b4236c41768e03101e4b04025808b1b8a04dc018831b2b0604546a18005002255943f18037104232fc13681f09b43022c6e2810f2fce363cac18d432ea6587a407c0dd01b636c41f08d6e85b30bb4701882505b20374068880f1b62339c6d09307845e0ab493142d985da380c960808b1b8a04dc018928f008e380416c84351c150b6601882ed1c064b040458dc5026e4a3c0208ce7008e3804c0384b91c0a38242f680451b4200140458dc5026e4c1c19d8d8f06360b644bd81c7039e35ba983c31128914b06210842d084a605c70242ed85da350c9608d6f029f065c0c9814ea5830f846d882ed1a8603d40458dc5026e1de408a8809109e022c6e2813723f5029e04680d5014d1de6045877d1b890bb60458dc50efa022c08787290e260bb465f87791b1e0cdc6eb955704e229ba3bcc2ed0116043c34586790c665f9c3bc828f04010bb617681731add0bb617680d3019a32fc6738037009212b4ab28e09033a3482176c08b1b8a11cc176877d8632375a239c62f043e08ac7058db10dee10fc32d42ed85da37ac239883f0efa0f5c045810f0e521c4c19b8d8f1b624b046eb826b14dd4b06345867905151df6045810f0c665f9c6d8877904020cec13393071b420b5414a829b2676339a3bcc08b021e53aa239c08b1b8a212c09b8362879f23943b342d99032212c09b822906360d8a045c2d9011635bc1e98deb05db068c0cf814f9c1212b467340ab8d4211ca045c2ed1b62053c16c80ab258e1a2439386790e2605cc0ba8dd7197e126c70387a104de0354053808b19ce12b42ca862525990bb60a780ab100618cc1768cbf006e02446348d8f1bae0c740b98d6f026a045407880f3249a012c69042ed81564b1c1e782ed19ce022c053826725ba14846c742ed879e0bb405595611b1e0f6c6b781350fde14861388dd6879f034c3bc42ed8622545c1e7423b855e4cea0a7c23b1ade02ac9638d43029e32fc17683db1b610bb606a93372a8108ee6a181350a41053e6a182ed047636c40a785219bae03d40558803022a0c4418e95171b1d053e0a782d901d200dc0558821027204b47028d21087a47f462b8da1046e363c6eb826b2a9d08ee16c803701ea02ac401823b0a42045409c812d1c0a348421e8c568a4318cc63483cf9b1e0c746eb42ed9ade350c176819319cd0bb66b78d4305b212b40cb8e0885b302ac410803105da3684022880f0efa36c411194591ade04d416c82950536339caa483cf28b20bb46d0877d1b62088c0228521006232fc99b9748879f1df46d882ed1b4200c402280ab1042203c11194591ade04d4701852105b20a6c6738295079e1f9c440933b00fe01ec96084e31c0a17943bd857485b30f3c29082d8a8b31df46d880ab10420bb46d0880f10064b1c344867928b2) (ReplayFast.packedGroup 6 0x330c0688ca890230abc658800107ee1a2433c8713102232bc0ba849b198e1e848e592cc9023069425c8ca88fdf0f5466082af19621c6c2de87ef2bea5f1c05985c928e51fbe31786310a4b56d466643d5995a0f5465580f30fde149400083e700ba018420788671022048a3f7c3d5195a1fbc66180dd196e32ac07982af1962017c1ed97e7197233eca2447ef99921fbc2568ca88fdf03440678cc3103e32da1eac3d51986037465b82af07c232c21eac2af19621fbc65480cf196e05c41ea8cae8fdf32b416c8caf035212b466442af81a60abc3f79535103f1bdc6664649995e065465e42af8fde036c06486491c16012404793071bb6369440f89ed1a8a0abc0ca8dee93db18cc6348d9300020fdc344867929da341caa78267316602ea40fc0db0c9218cc3f78c691b26382c9838da503a6023c02f80c9287a207a324c7ef0dee033467a87ef13da022c37b80cd1a62067432449ed811e1fbc37b84ad13da2b460cb8d56855f0abc06349ed8fde03244f68d528def10fc37b49ed832a031c1578dfa8fdf03644f6974b01b636d43f7819d095a36ea3f7cd1f011612b469c81971b75192667a84ad1c690bb631782ec8af718cc10f822703fe365a19fcce92a0633c2146c425251d045e08b801190065682000c0112cae00445e3800080c718cca918c6925dd0006568800100c6017c10f8649002215ec962828d0c665494689833f2a2e07f41888267197e33343f795a08477038c11d433f851a4bbc19f83431bfe066c6984ad1800219242bd828d2a4e4bbc0bc83431c0500060008e2c80d30daca6840018c9200442bd92c5051a00042fc806901b20f746da4069851a000432480110af64b14a008c9d1a4604f4318806900621f8c9638803080e00442bd92c5051a17e4230848d198659640544069851a00042fc8649002215ec9629401193a348c09e835d0c6254bc2038d4315a2330c23095d30fc5000600886311b8a15ec00892c52802192464e8d23051a04f41ae8011258a00f43189505080e01c4246953515a21f8c03492c710ee13747068cc32b52351405495cf000233ac29195651a492b460188033005e2b446554d238f8e0d0c6914cbf802215ec318952e8c9300442bd86310c9232fca978ccc9adf03d43f44649843e18cc6e9822b044a08a46df8dab1b36013498381ff2fce0aac0bc8648997f32fc1469263002215ec9629401051a034c0178011286a570c7094d439a0e05e46a24cbf851a00442bd92c52a493276a1a8010986f18bc61b92a49887089c1158d9b2a4e374a61bd8450cb52b466599527197115ee00886312b1a15ea553c1c72c2e0b522bdc011197e15ea4f6c0d901a632da4f4c13d025e34a22bdc681002215ec6a147c7808e01146d1457b8f8e0a34a87857b18620ddc6b749e595a238422bdc28d03821c6c313857b13ca02ca2bdc57b0f8e1f3c3178c428af70a340e086270b7a1f1c94d890925ce15ec4f487cf187527a634f87370c6915ee14681c10c4e16f4008929b121227b49738e09009236c43e3803d253a1ca433c86330c621c4c4f4857b300a00b4b2687cf159e59ccbb98b968af715ec00849ed9c0200424f4cdb10f9e32723e3c28d1ade0044a1a8e09253a543c3448631080e4da43e349e58f6a5baa4f0c5d901651f1e1ae8e070c6200442038461051a18bc3e389ed13d22a9c61b94011c5a38846cd813d01b651040f587e68f8f18c4008840708c20d74a00828d0f8e27944f08e2d1c4204f406d944111261f9c2ac92ef068629da3e3c73326c21a8c34f8697155a1f1c5544e078c5e59046168c2b0e664d826b7cd6f1c0d4a7634486330c6207f49b48406a4c704f46e5c13b1b9547b610f926325dd382e06d955c9c0f1a240088681312d35be1468011007a01246b78e072aca07040c44e078092004401e86790af6601492680f1286a5004146950f1c5a344c53b92e09adf0044a8280850d1218c420393691c1653446b794289c07355c0c88d309adf1c6c394862f0c66087415c835494ef38b4ab68e12851b004453b8e031ade0a341ef943507b2381a705c7290c661c4c19981fd1c130214a824e0787c2073c38d96570e261dfc33c8e070f4205f434086311c1210dc25684030f6e5d7c3e94e09a80238b47198dd31bd2384c7108dbf199a04fc115804701ba09bc23791b29c0f012401e86890cf218cc2bd9505010a10dc9b4980503fa493407883e107be33ec6e98dbf1a2638161159448851b29dc008859f1c0618cc0c0817f2a0a02141f083df29d607fc7028dbf199a374c6f48d9b04de0a346894e058c621c4c9b984069adf380c6b78cf49c072f1c0084a77802218c4ac68d8488e718bcbb6428d8d161ca433c871303ce0c6c19b828d14fa11cc53b4d5f9ab64c1c6af81d301e2023c06f8cf9287a359c40097889c031a249b4857a9baf14d425f4dc588c2101a6d0c6972ded363e35183a7253935be0088cbf002202f43408d438d12625a690c12d30d50f560d583d519793416340868909851bde31786f699cf109cb114cbf886e541237bc6f725412f1e318958c95a3388c2918d2a8fab0e9c3ce457b8c62101a239c7370d3e5daa0a7c14327c9022e02581030fa900460a7808b0c16053c045861f0022043e3448681098900460878d2100920044682957f08e5043e2bd8e0300920044682814f021e))) (q (ReplayFast.packedGroup 6 0x7bcc3749eda5020c1c93a821b0ec223c24a3c703250d25162e09734923b18a4965489784de4322433c54f0e961daa421c897117920ce34f8699147d208634c879a903f4a7c3398d16903b1a949964811835a06947de47ef9dca06a475046eda08e0c7483946eba02631dc7d846258c4a1eec5034625940e0e643128017002a5d940b7465b84e22452312c9f90f821ee43df89db13fe27cc398862511f221e4b6e85610bc2273a312c039006e5fdc2cf818c8c4725142e2892e8c1f32941d188328c0f1d8c0c382ff0e7d152e01b803d2d4912ce16e96e080a3014404385bd2dba281c0288087096617244ed44b38b7a5b7402880870966116450385d1160a273a25dc69924d512ce028808713a616f42e796dd140d0f6e1db82f7074a58fa17dc18705fe5e1a02cc2530d625512028c5bd2dba01445054055809a012c395871d06b50146027804d009216f436a91e708b2587498782c705920ec402885bd009e0124260804b0b9e172451084f12c5228a4515966f144501462e885cf1419001e0228ff71f8e001c02886ab00a9015e071979880a33fdc17d83db1ffa01147e38057000e01649078fc300a2392c236891d04da3f2c376900a87b7001c02c86eb201501660228fc700aa3fda02bc007008a3f1c7fb86ad00ab402c029c233086a191432d405180823adcaa480451f8e010475b82ad1f960a5400180571fc212cc02894991c9501461ed8fbd008a3f1c0208eb7055a3f2c2598295000e0144029805500b212ec105828702fa3f0c7a0831d04ed12ee0228fc704365b7400380470d66251c321893487b701147e380411d6e0ab47e583db096701147e3826704d6483c7e143db80823adc0228fc705723fac1568fcb052a3fdc001805300aa015c16a8843103a52640e38e4b032a3e8c254817b1ffa17dc80342fbab5e3fca003c0411d6e001c06182fb00823adc7fb8d2f1a5a12ca17dc00700fa01147e38ff703be0874322900a800f010475b8ff71a5e34b41ed84bb013500160288009000e00140018053063a0beca1f43db80823adc0228fc71fee34bc69682b509650f5614d82d4867f08acbcf40a586363df2030c6bb0d3e1d1c943890929c6504c973949e80bb0abc3938729014a017468c817d02e604342928cd11a62017406880cf1a4a1bdc68f405d814a0abc00083f70d1219e4319805d02fa060c6bd806118d20cfc6b9849301a211ac66d852502322d4c1ee8a90867f0abc052805d00c205f43034061814a01740bb82af02fa1ca4345839f030619e438987a11ac2033c66d85250232359c345867900c20a2c6ad8acb14de2ab41d28a8280c31c6c394952700bf0cec1ab405d814a0abc02e806100020cfc0b98cf901e6044c400886f00be358406780dd19b635cc25484ad1ae2567c6bf405f855e017c2a5433f814a0abc3938729021a149431187270e5204341ea80a5006e017434486330e260604bc6859b067e034406787ef0c420f6c63486f723de183c0d28d4e8c1f00041fb92cd08c24ab49268d13009e0004079880b12e2376418e8d9087b7069469c433f8e521a2c1cf87270d1206042cd80012f1a149402e8633199e33bc66a80f307b631a4671953d0c424b34230880b03520cfa1edc525030233bc672978d006e1ca431986310e2647bc40843d5814a00dc34487270d161ca431986310e260f54634805f0c1e043431281812f1a47bc2cd839f07b6333c6778ce51023337c18e897116862d845b6802d074e169405780b115250f6e05283d500be183c31287270d1206042cd978d01a21fbc37b83db1c591fbe0d28d4487b70294051951103e21bdc6898e1301e6148c1ed4625855e188eb018d328c1f0abc0b9854b99b603443038d7280bf18cc0528c69055e017402f87270e52149408681731abd0f563938713014a028c15787290cf20f546b08d7719f2033c06e80f319b635cc25485252a2235c408681650a4605ec3d083da87ab029434487270e5206040b9978d0b36043429283d50a9633b4291860e8a97146c06880cf1b6a36dc0f885231b650f56030854b0c1e03440678db52a220f52307cce319d22044a9e454b8e4e029405180610e36102c2a383d5019e333c0798ced01ba0f6a292c0370c6618c441043db80ba0184000880b18264b842ad8c19181e168435087330f2a492cb8f43d59b6e33f46dc80f325c230642d18c0e814b0abc02e80010d1619e41ea80d50a4a152ca8881f107b636cc6b08d1f1b6e148c307817f19fa0a3c079880b014a2a7a307c00107ee1a2433c849b0c1e36e21edc2ab0a961bdc15783db1b09152e2a583d48a4b0f54292854b81ae0abc6b980d507c236d2292c62507aa03540658ce30952188c0a8843d0a4a152a312c62307b60aaa2a5c71b0e4e12b42a5856c8c470f5406a82af1ac20abc303452587aa035415785250c4618843f7462381ae0abc3118d728a4b1c6c39385250bae1512292c3d50a4a035415786250fdf3584303c6f71b09149629283d501ae0abc00083f70d021a2433c84971ae634947068e150a461fbc30384be8fdf000470c860f88e22fa2292c3d501ae18bc31881f12b6a38821eac3d519821fbc30782af1962188c38d87270c5e18c42a285248c1f0abc658860f103d2046a8881f08fdf0f5466087ef199220440f8881e90230f5466087ef19922044656481f8972) (q (ReplayFast.packedGroup 6 0xff420490d7292a45522d5c0150e4a490c93f4333830e0cca2c1c133026244f2293c1750206053ca6180970732472c0b7446984be031405042fb90ae4abc44f88ff0b0619943cd40a58d6201e6144828f03b607fa03bc0150096335a03ac02508aa6014a7d849a80e700d42368429268d005617d801480a319dc3438290807b3b4c14f905880773b9c14d906280731ce41d29800806f1a4424b40178e725fda00ac0a500a2005401c87bb12bd005601d8077002a0b242348051006d005600a803d0e6a01dc164805100ea005c01c83bf2dc2569c489812912a247043a588f910f21d7418387c106aa255c1ae93cc807300ec03b82c905965b844914015807601dc164846900a2005401bc62312c1005601c8037002e00543ae83c32b4e5e0c293816f07be061201dc0730b561eec624803d00ea00e401d80790eba0f0cb7595a7146a15cc50a854f1efe438418e914c80e716ac2348a4b00a2256c03b86d1007a01cc00a83b1053a031c1d989990eba19643e095f300265e0c51a89370eb20ea47884077878601da3acc5a313a501dead380770da200f43ae86592dd6149c3dd83df07ba1d64b70807500f215cc028895f12ae2544489854f0752443a3acc03d0e7216ac4288039006e063c2cf80132fee1af447d869928d517660cf81b11f55149e3ae801700ea04a401e85ab06aa0c1c41989912f3626a203bc46900a201d400b801500f2258403b835d0786569c50d81290f7629543ae83550f825e0c1838a390ae628b40b7899f0a9e05849f0407788d216ac525803d08d200540288073018e258435e86d1287616f42ec85df0bc228e45168a1b0a121eec52a87350a9e1d2c3b588eb11ca238c476883b110a496444187df2592149c29589c90816113c26184cb0dba18043338199033657f201ec077007a0f0c4c54077807a262c3e0897908d2261c3dd894b130a16ac4c0869900ea005c03c95a712e615cc094854f00ee1d64bc194af12e901de00a805100e6031c01e898b0f7616ac03b80790cbe45dc79781b120091dd63ae83c925d1196e1d997fe8b571efc05244698f720296503803d807a1f144fc803d014a11a43588cc088d302944d486c305f61d1c03b85ab00f21d94330877500e60144179846913c600dc01d87330d2e432ca4b8e7322260c5c32d446980e616ac028807705e60bec4d4803b147e260449b83bb03de11a23bac0a500ee16ac03c87650cc20bec4d4803700760b24b708775147e260449b83bb03de0ee48a9826f1cc51dd616496e1014a01dc2d580790eca198417d89a9059624cc48a83bb07721ccc3a3803b2cea454c18b90e2814b01dc2d580790eca19843a382fb135200e401d8775014a0b2416596e11266246448a8733076a152cb3a831706323d8a3bac5ab13e5029617d89e300ee16ac03c87650cc21d1c4d486c300721ccc34b966f0db6525c1da88d312ca21b405286368c470b2cb70893e8b571f2401ec03d13fd152e17b942688d30ee486240a5862e029201ec051129a0bec2d58775007a00dc23486990d76152c165891b131a188c2cf97f711f6221436e84cb28a222dc0288073002a0a84c4a80c70b7a173ca608a1e8b57152c23489292cba1aec16587751236263431188b700ea01cc03b80790b566254518492988d21aec2a582cb0eea246c4c68623116e24a44ba85ab312a25e2494c4690d761dd448d854b059626bc45bc699006e00f44848905110a1f7436e97f70996167c24e454b88d21dd44c6891b0a9624143ee97f70b3e188ea7092f08a9711a43ba898d116e1e8c4d7892b125e24a4c40854b0c4524be3ba898d116e26bc49592bb312a24ba4d7c5cf054125b61d2896692371cdc4f148b7806e00ec12b94c88eeb26a41dc88b708d21dd44b6891b13b627e4a7289050fba4fe465489d292371dd423489c529ca246c482496d8e6227e23bac8b708d21dd44db891b120a59f491f92690e9e26f44d785cf30a226ca48dd1c30fba246a3bad1d9131a1dd448287dd12da1ce49fc97ab13a51dd6234967d247e49a43a789cf131a16f42e789eb13a618bc3ba498d931a26a6028894c931b11a434c82fb13220ed4aec896c92cf0ed44c648b7916e24143ee89a90c4a278a45bc051312a2532234c9f300a225346618923198622dc66889e308d20ea44b64469848a1b0c4b3878325f2497447d92e719be11a48de896c99bf4be447d883512ce0914361878324ba111c352827903de5eac4ba48b7998622dc668c051129a248c4f18d8f1321333e3a3876a998700dc01d88d492cf259c4f94cc184ae55124c6c24b282d1ea61d387a892cf00dc01e97591351252e39887391309246e17d80511296259c52491c1131a57cc48d4cbf8e8e5f8a524c3b5149122de0c388b699734a1c65bd23b2fed32b633f84969957173cb804ca9807200dc0e785ad031d32768f291ab0b9262ea259c909110a60f202cc6bb0db5014602c805123b225b44ff84b31246470447d92e7194a278a63bc0431a41189639b932080a3278c312807500e601dc03c805118ee23ec47992e723564a6c64e89ea98ef32a465586a713f21cc41cc82fb18ed32ae2598922995301644ff4c9d8782086c3b097a32dea248c652896c80b30bec4b6805912460e644c883a313c607bc312803b07820edc86a4c77a3821e5c1d38964978f111c2d293489447) (ReplayFast.packedGroup 6 0x1e9a8f7c39f28961ca41878e0a92cb0e944b251eb8b664dfa00ac50f0bb600528ecc4470d76476497b51dfacfe24228ecd2771211475ead3812890c756ac236886282db05ac0b651ad809a076469c51a58b822f643d587ad113e4f8a8bfc2ff066545560a695ac990f05ec8e54c6f876a321a5ecc5c112161eac2e0890b0f5a1d3c2e0890b27de59f48bf8bd91892455462091a524ea1f1463751a597b250128bfc90b11fa17042d191ac97b31f343e485c112164fbc5ec9155194645fc3d686c322ed2f662e0890b27de23f42d18bd8871b1c2c1c64bd98f561d3c8aa87ab0f5a1bf433186c30f2a2f628bfc5c112164faa5ecd17719452d365ec8b4d194a2a328bbcc7124ea2cea8aac6bf25d9454e0c397850cf21e82871c13f2af9438698095492ebd435e22393f90b4a48c2864c3570666427e116971aa0e7024c05d5063887e1412645c7610d9a5c8c933841d14a2086411980150e46334422d936d099210fc072808701364bfcadd401594a2499c1198219083a1d84366972319161504c098127028e28fc00a84c8a08f1b4432c5005a3c2130a7fec2cb2d6d3fde3c298689d1302e4b73936888a311441fa487d805e00d474446398ede03fa23ac63910fa00bc01a84749fe70c3c51f46398d2e18e27f7c0e705e50b06160962681ff03fcb584639806600d431c447589a211d27e3c0d50446029e96b80a69efb553c18e8825100e27127b1c2231e230c64a244015802a4942739c0152ac9399600a91de9c970054baa4501802a140222fc01508bd392600a95c49c8b00548eb416d802a05b2645c015191538ee00a98669c1b0054c174e0b802a4f52704c0152ff5123e00a848e9c0f0054bfc4e01802a5bf26fdc0152d1537be00a97bc9bb30054b854dc5802a5ce26d9c0152f95369600a97609b470054b474d91802a58126c7c0152e11357e00a96ae9a870054b5a44f7802a13da69cc0152d19348600a967898af005462b4d1f802a594a68bc0152c55341e00a960a99e300549ab4cef802a5312673c01529cd338e00a91ea874300541d04cdf802a51b266bc01527f9334600a931685c700541714cc3802a4c62660c015262532a600a931485d300541744c37802a490a52ac0152349292e00a92bc947f00549364a39802a494a51ac015249923be00a88ee946300548fe4a2d802a47c2016c0150059021e00a8086943f0054356946c91971b0c46541e984d607a250dc46d1c9128561379232940f09bc1358e3a93ff09bc1358e648eb71e2c3ad46d3b1724922365c6d30d9608724fcc015087a4ac24f9c6a3304127b634d9714851b011c146403985ee00e24f5c04719cd1486112852083ab00cc0ea48cb8e9e232a4f1c5c1254525d634789748643168419049db8f1e4a524e9c43f186d1f5635387d483d308840f449cf8e6252a24e4c73310c927160969452937b03d4aaa49b7884656da234c45b08d1015e1568056878f0f1c4f6400584e200121e5c75d079526ce28897ee935f177c9c047d7878a1f5a007c3c5001d26a6185973c933f061cba34999830e4e4a4c9c1872bfd26460c3957a931b061ca37498b830e523a19cc18706710cd60c383348e87061c3a140078086001a4c3c187296d26160c3933c8ce30ecc33849818d2e5a6a4bcc25b2d4d25d633f934492e70edc9de4901830e47ba46dc73911b521963a39674813f1a2404f4073806a564a007c2531201000e23688650fe602a4001800f00e50a3606d828c8eb311b43ac49658fba470c17b94630cce0e2a4a8c35b06a6041cb4c44998092013c26084990bc6116426186c713ee277c0278049098212642f18459129a2544249801f00e210124a8c049009e282c26084990bc6116426186b712a216f494d8909110a52244d64951809e012426084990bc6116426186cd13dd126624c88bda396275a24cc9df093222f42d089ac917b12644ef8a0b0092013c26085bd12a222f4223895f1325254602688cd0092013c4a6896512a2496a4b2c049009e2594261869125e1259636387d292c3064c75a495f82c22cdc94f48bd931e0584bbf8b37277622f2493d73525fa437a24cc04f0092113c26186cd0d6e2534b139293141613042de89f70932242494d87ad0772256224cc4990172253c44289270d3a5f6a4adc9d70b46280a4abc73d12a301b4027804b00e21c3c38a97ea929b19dc33e84c29297067c0d88fb6927f03cc096880a87ab088c99883d4926f1c3c38a854692673974857846d213d24be1d288528ed704f409d876a925739142378fee9253013c025850f2c25248e0cf819b1d6d246e026804900960f041a883dd057924662f990b0922b139c99284c125a250c219bc187066d244e0a29579288d23fe0008cbd08da37ba45ec3b70e061c2c99387aa917709bc0534383802a0e0a45bc0e32676113c1584403844e0a64ae44329846e0ca4a5c920087cb00bc3f387db0fe621bcae7840f08c20f94201437986f2507a42bc7570efd21461a893dd06a920de3a3874d190120ce3988c24901f1cc439c8b6a8ffb10f4407475981a656a2311c42922fd183e3a5854f30450c8626888bd0b7e493c4538cdc863f1a7412282cb04e509e661f81ef0e761a8c188826714120bdc12383a3194a183c190831f116222ec09b822b23ca20dc1c8935504f203d43fe87e9100e10843fa95a908c2)))) (q (q (ReplayFast.packedGroup 6 0x4ec0978f3a9c3f012406f80869c2f41a47ae8ef89bef37dc88d91229bef17e42fa911c9be33b4c7d581b320dd1b8606980cd1c791b7e22085728cc71b8433186de9bcf1a64398924692871a6434e89429abf357c1fa4de1b07214126eec22b1b912f3609a8bcc9b9304dca2283689b7b3a5c7a281991e6d35e60678ede9aeb197cb768086885f013c21780869adf06647ce4d69a012066c8bd4d4d9a9a17dc2fc919c9a9b46642fa91949a8f148c9704cf3809a33ca697c26d0159349e0208eae9a37033c06a8e389a2317842b94d09834206648054cf39a0e00b40ec8338999706840cc8f4098ef0dfc3e94bcd827204b47dc4b73825e04f479f49a783363ae2435c199033e3fb208bc135022d2036a2b8128901303a42824537826e5fb2293cf5718ee3efa091c6ab30e5002609a80951ade201c004886b07fd02a605481230a6e17c42938d0902f2065c6a34537824602a49ea85e51c3e34442fc8e2b08662024a9f412381524f542f28123101a387c2fc85371c5520362f285ef0be2385c29bc4330ef64ce2091c0a9024637442f88dc88247048c4d380a927aa179470f85f91c5614dc6978bcd10131ddc71b45379bce0c6409a9231033606640c888091bfa33cc6aa884f047647ec6de4123815204d49ea851b16e6387c2fc8e2b0a6e34bc0798de72aaa2004406812296e717bc2f88e170a6e067469349a596e639c2054c0a91b0235d42f48d7d1af24f543c6878b0d1e1a34341867b0f1217242e18c5f134a323c26285371a3606d40d48d6d1a6a08ec0bd8d69051e0e9c5604bcd886614dc402c1470ae5149e2f885eb1c35038601a9346815303843c6878b0bca31540708df10bca35345e685271c5611842f98e3102ea05fc0c08d551a22332c6ee80f501ae023405487f3100a55541ef8dd09a9b35343c6868d0cf61e24adc8e309a9b1e34346867b0f1216ec0c08496979b0544ad649a78f1a17943c58c548a4f1e343c485e5259a16ec71885ed1c4903861ec868d0d06131407084bf08221c8c38c96c31be21c946f085270bda26946a6854502a25ea404349a58f1a1e2c3c78bcc8a4f37843468683098a038425f84111be21e2c39287190cf61e242f2852707be37441f089a50fa61bec1aa835302864bda4d2c3e11b7a08ac06e878b0f1e269c4d287650f9a2f8426b8e370eee38ac09f92248a4f0f7c6fe87250e32379c1c48d550a4e0d526f0c68d0d0612fc205936d0b9237f41db878f17621c9438c864307be62aa6a6c5371bee149c6a683891bc12f362e18bcc9be34fac1ec8df0a7d7387c3468683098a06d40d78d270a4e351a9f1c68d0d0613129f0c78b0f1a178a9eec3e710c54f5e33c8689092d35e66c085ed1af14f56341868d097d43ce0c383270e5943be87793d5044643ca9ead10921df089411590eea7a341ec1129060a19b0c6418e90cca77b0d6405d4bfb82762fea301c603090e496a430d7110712202443083aa9b8b0c1c6e253bba12a4e5678c81991fcd3fce3af85469deb17049eb91f093b70ef49b589db29963fca774cf97202606647604eb79d6e06ac0ca81a71d413ade375819303223aaa408c7ef102206440cb8eb68fdf3ba440887ee9dd33aec7c781b3203d281e5038ef51c7a09c4774539387ea341a001c42900054d361d382470d4e4d341c5495f8b861684223895ea703061c317876129194d8639c922ea6bf14242e6857e8b571ca42d547a9848e1ea29abc7c518614d56353941ca68b1d3c2e287aaa67b10dca1c533183b607ea996c6830d1a130a993c0312a65156e29180f30ab54c660a8856c9023064c408531781025fca75ecebd201a06647c853158daa61d2765c11f25e606440cc8ecaa13b42742388e5889e71e8c98984f315714c4e98985c10b8a2ac2989cac10b7e2ada5e2cbc50b7e2f322afc42d0abd31ee071808698cf1eec2f14c5598be315463385cd18f54c3e22786cd09854bfe025804d06a14bf693a8bb0a5ef013411980869d03478cb3e4ab38d4609e22e5c247072513ce2e58ab289db13cc276808696e72dcc2e085c516e12dce5bc85cb16e539c65c38b7f0b7e2dda62ac5cf18a939a67408897912e09ac1388e70912f225c7344eeb80fe02141794e3f84da39fa503ca071dd609b471f427996de2abc13c8bb898bf17242e385c318bd4bbea67820305c20afa976cfa303323b3296bc085010215b2965c2b709461a4a530c3b914c12b4e1dc8ad2a5930ecc57052c58e9e17443d552bd8d8e534a958c5c92cf944a686a912906363dca429c3b710a522b61db85c902c222b2460c30303f9117e11592d488bb117422f451d8e96230443c93df0c7e14743b348b991721582351c6a3077649c41b592b12bf11a8e35187b916dd4aee20c83f4a56305e44cc52a38b8e337294ec73310da21e431b876903ce0d7419946a3abe61a8c3dc8aae8d471a8c94ac7b9187d1a8e35187c924ff1ee462645318a621522351c6a30f72329443688d307323ff45865277888e1684b93526da8ee57ba931d6bd1211368e2ea8da2a4bb025c163525b81064e52929c69b09a2612a5a3ca73074e2d1a65bccb73105290eb918a42a4a317142e08c5ca49b503461d4b358d7e1aec59a524b84da550a921c43b07e70fcc20241018b36040408e523b81ea5eea918c0f32aa947f609984270a4615628f8c7470b82) (q (ReplayFast.packedGroup 6 0x38263af8e089b231acc6c84d1f8d22347a769cfe9206e06a48bc4d55ad9251dc8604521a0be14840e990529a8335540cb81a31a8135566fe81951aa93a9647496c9034606747f445d99dee1764752819b1da551de0ce81a11d6951d6a2d82cb28dd23a647490baa1a712b468a420f841e0d5a4d3d0d310d6269aa37cb011616168c57f4ff5808e3fd2a36c23903c951ae4ad89dea8c31abc6f04e439c8609b47d3524583323c1a8c0c0f3101544d605c92cca19f113cb5c84bea0af494464750418daa433a77ec0cd01b23bf2746d4770c6d13ce2799313158d3a1e74391971d2611b48c34c91a0ae3b9c82080412af931fe15a920498eb4d6cb1c920f28f928ce5198c7518fe324223ec3f700020aec15b847c9caf48fc92280589267395c4994e759cea11bc23891349d0f4604743846b1d19460623784712301427633b867f057d395e72b909ca23f3804b9d50b1a162036c06c911ea16341bc06e90b0a8b304ec0978fd2a1833cc485d8199200d40160b585e29c9f09ac1378e4e9ef34c3c8024f71846a43027b0cf791ee20c5c7b05457826a3dc2a29c7730fa5512e22d95d6a5f700c497d540181d6416a9a1d4610db94bce34b869d154943064608202a00b113ca18900509393e0e8608f82a5974b2ca258197033a3e82965d01d1f7606a485d50a3a17a428c2388e60a3ff0ea4865513980521012820d07d06363d5a7e6c1cf0a91342668496e89c7b4b2c04d4df1a082500268dce3d1be11b8668d86e09c7b38f4b5f8fca9ecf10f424e4f01a0e23f340cc8f009caf11bc2358e569eb33d647b351099a0e0ce27ebcf0b03323f5a7ffc1991ffd42ae8ff86ed21552c6e2d385a116492bc65958b1b0b4a2bc2872c5912d41430689c8f3721c941a6a1e818e9ecb113cb134f59a1823d9418b8f589a2b580c68a4ecba686336a68dc0d91a353b1e359828e8d0b19dc3424e179c2e41a2758c37f066535be7658eb1032635ba758cec703223ac2810cee7204206947df50199d6e272c2d08a2e9db7168455f4eb7937628ec2d28a208ce3142433844b5896a5a0a290d06d1f763b8c82f907905361482756cedb1d6e064c0c88eac9f6f10f42824ebd9d7a3edc0c981911d493ede76981a51f553b2e7db8edf034a40624b0d1091d96258497954518caa021aa25d03f2893064480354458d2212fa754c19b033e3aa2327c4b9055a193a8eec5b123b942ae85587e5109e0da483e4f6381e63d8aa20cfbb03623b8a833d0931f6e069c80c500da0ce069c8064f3588b2113c2dd4d099a123cd475c543f812202ea01bc67f006d149e8348526a727392c2c99392a87b162c2dd4455a83a060c9eb40a188aa02827fac0431fe9507633c86890925505e33c8689093523064608334995b32b41cd434986920b1a656cc37195a0e72460c8c106613e6639487271f3150566838334a81b1eec3e08548a8033efc85f81a9204143067b3831d063243029fed197033a3fea9c9c1690b224e4c3965121a24245f2693c0431a4d0fc621c83f09e6b067479a53d5810a4f529f5c07f00f615c29eac0810ae144267658fa09e8b5a1c88c46cb83b21b2a79dcf3b1e8a44229cfcfbb212e069c80e5347aa063412768c299053a3b42911c13b2445491e33c868b0521077612881dd00bd485613e82850d25482633c868b051d38de33e939e91bb19dcbe143cf8e6a23741e7412d9c6e04b2895c1db0401440634b90d98e6651d4c11432bab320cac0b750c3947e130a7b3d0c322020c6c7b34b57874e29e25aacb5b16aa168c5ab4c5987923162143c2872b99433e16186910985432e56783a515193dbe18c85369e97366c6898d572476374a376c6ed1e8e3d2c18b8f4c9ebf3d7c7b78f75063643627afcf6f06320c5c7af50238e7249227b7d0cf1ede0c748954ef1808e01140208ef09f93008c8654d11887a344278bc19b03323c5a693c0471a4d04b60968f3902623d2a7c8cf91032a06447e44f91a046066c7c851fb834606747f64f3b9e8a3cea8cac6d70c5e195c6c251218336402a88ec19b1f01446e833906f036a3eaa88cc0252dad445e0cd9006a08341040c88197201541067d2819d2081434e77390d31f7d43ae22784c2a1a706c484d4623884a188a728d145045243aa375ce510dd5432e013816e9f33043451a48af82ee22ba77fc1a720213b0e0218efe9d6f3b0c0cc8f989d3f068474f4527a4124854293494b9d62252c7f24e1781b2385a375c6eb1d6e3aec0d88f8ea0d335e470b48af8dda22ba824c1910336067481c4aa781b22a9a71bc1351c6d35e606e8d789e8b089c1158f4521a53cfe79f91209f3f445c21191189e773d1479d4f5dac2200b27a2c33b21dd3cfe21491169e7708a48654dc99e6e372418c90c29e6f08a418d8dc89e070c646e443cd879a0d4277fc04500823a8a77cc04d045e021a376c6ed06320c6c82448af915e3d2c18b8f469dd33c0c0cd8ea69cb310ecad7944e9b7b39646de4e99806254c274bcf9f033640d2431c42910c504b609b8135025a3eb263dc04918f5396672c819303223a5272ccf39034a3a62728ceb71dd2067c0cd8e9e9c8307e41bd83308703061c1c0877e8dc31b8476980cb1ca138e67208e391cb139c67388ede9c73035c0688e389cb339640658ede9c83034c06d80cd1c8139c64a590929c7b06640ce8efe9c6f) (ReplayFast.packedGroup 6 0x2e3c5a0880f193e0b941f183b123fe43e494b82b704b6130c67384191745327e85787c90bd216f464f880f16824b6c1f183b123fe1a4c132830921f22e8c3b087430e5943e65a0922f24d653b43538a80971f03bc0fa8b8f1efb0b941e083e2971f42bc3e492db0bd216f45c74c9f9a861bc41eb959d0d2648141a841f581de05940fa84ef09ea33045cbc14b24220dec08e492f97de2fd44c38bf083eb03bc0fa84f5198213bc36384590de605943c6811b1496021c3778f5d193e076c69c8ce72f2253ea0fac1f508b21bcca6383b101de055c3e4878d172e3df47ae82b304b634e42de84a52c7224ba7bec4f509de11641d881570f1a4cec7be85bd094a21144974b97a96e5f8496d916083eb531c1e080ef09ea13bc22c86f302d21e3499d81f5172e3df6b438d39293216547ae81df0e3a57425cbc5bd172d07d64cf917f010e07d41328f5c972f1f246298b8f82ae1f245cb40ef82ca1e3435682eb171e43e42f490e50b2649bc36382550df6339c7be84b9086a405c05a80eea1f32e3c27784f5202f0dd41b98086971f0bac0b2878d07c60ec4a5c85e9215e43942c9926f2cce090c12a8b8f19cd3df617586ad0d8e1beca4983f4971f0bac35686c70df6099c0ab87c92f220fd420584b9083210d4944865d010208e49f288d52da605dc5c78ba3237e52dcbf08f85200243e47be90e697472ec41d28b66971f2e8c9fd8c44925f2e3c4979016971f203ca8093ef25362e3aa80c9050fba4c845a954fba1ca13eaa5cc16508b242b427782551a72339c87284a5309d4f365a094b8972f49445cb8c7095a74944530c3b715a60ea4530516da2e645b42fc9096a4a30edc92851ff8d2a04848ff8b6a82431cc4090525187722baa382cc71120e1c1443c8bdb17862f8c399874f279931c63d593ef0e9e31c2382c907120a21e48e1925128ca1c043828b75279a2daa5cbc907120a21e48e18b969683169ca768b4107522a02a76c3a5074e29b25cbcb970e0249445a7873517c52e5e5cb9465178615845f1546585ee49425cbcb750ac22e5a928d1f9303e0e4a653cbb1159a2e44a4f8ca2993f0f8c159824097cf1d1ca32876897472cfc5cd8ca718e62f9c64f83b305ee1cec1c9885510f215825accb59074a2e8a1d6c3ad26460eba48cd4a7259917a62f48918a15f52e4857515ba4a2456aa75d09922ea17d48bc54e7aece418aa70d6bb06e12b76ace946686e30bfc1b88add0eae4c2aa64c07f0106047466054c1a06e12b48b654b79836153c62851f3ab3a47ca8fac25b23e93c8eb208f22a8b324148cbd1c30fba4d3223ec6c708b21e3427486ab09265d0423e94ac9f7751642c18fbaa3235c94199515ba2c242242f79164a15f458484485f922b5246648c91970bde17c48c84919a16a42ec2f690ae8bd317a448c5251a98252da27fc4ff09f2021a372c6e524a152e6a5c85f50bee45629cac5f51fba0664787528584aa00b28cbd1970bf2466a8c9c5f52729215ea68818710ad017eb9287572e5a017a42bd44710ad24668c98919216d42b63c692848bd3179c2f585e92159464e2fa85f7232553163789072a4a31bbc0749072a0af494482b8c72a983179c2f59086a973421c2f99084a96f422c2fa9162a0af16fc82b54af9dca06c47de4f5d8dca3d72937c6ad24dd2d6e5ad949f174d52a662585a717e52b9e1db8ae686370c6c1368a6ca94f00041fb80b9282d527e2e483b7201f521c8e293ee9f2730cc5d69641186a3c8e4b38b009e433c842118f229ebb1bbc3494b1b81d24ef257ccfc92232040c7ae4aef96362bbc2d18af89d7f3e4c75f8199201d4e7e0b08c7895131eac48291c30fba2a249cf8965269a29d29cfcb85290e2b12544ca8917a54476220843d0df53e867d0939e96f72e542d18b7aa06f40dc0cd81991e3540de7f4819f1d693e867d0819b032240da7d0cfa1032a3fa27a0d11d1e81526636384c89cdf39bc83680d51cb939be06c80d31cdd46660a697708c47188c8cc4f6788723d9aa4bc0010846384a46dc3b311b52b0e64a8ac317a24d54594549583f2021aa47c58b125152262d88e4aa8ef4b346958d4f032235eaa03d2af2bed4de6024804f09814d8610c802c860b0c0c18282651c154d1e61083c715fd4cfe39c8b62a65f1e0c3a6933f25354bb6355977aa4f34cbc45350c18bfa1f7c5ec4039876600e242cc85916552b9e1dc8ae6a02f2e745a1936117612f861db8bde96732f841d98b389c07380c6c24fb5889e0ac49bc4f9b8d32259a76ec69924f13b1625686ea835b06b476c48f591ea1e6a757c41d261d3a7e8e385ba9bdf35b476e8fb5034a405a6b6cd6d1d8a06647cd4d6d8326064475747ef90221fbc976819d1d3d3506bdb8dee9a6b35046c08d35035e35b242ccc9917a62e1442c8c929ffb38041aa4e739c964b32001c0d700051b4e35d86d280eb02c403a49518e5625426bcd60d2d9534be06a8d2e9023055c40848ad8b4622b2643cc87238d31fe34e8ffc8133026463f4c59a68e043a5b9c75d18b126ce06c8d788ffb04d45b946cb8c3e1ff222bc22d0d950f960248e7287ab115c4d940cb81960f9213bc04507a900ce0198276a0bf1a6cb89411180620442829c733280d261e3a48986903f170c40f43db8e720f6a030c73500c13bde35c94a69bb31e346ec4da58f1a36926c7c1871b1d))) (q (ReplayFast.packedGroup 6 0x82477e957d1eb20b543b282cb18821b04530864105363cba530ca6119350b563f3883f154a0b5491986bd25e651747469141259e3e22066cf7d01b2033477d4f7da0d6033c7704e79a1de3bc473c90fd1e0a08243f5884706ce450273cd225228121f605b81650252021c80b85988c87066c0cf8eb28b3309041ab870f0eda5df43e941e582ca49ecb4280b904aa10dc0c7828909d65d0c08d949483bb03bc22c925b03ba06240c585990202202407484ab095a02140c5818901de079405d80232b3a190c0fe86e483cb062c3c68f4f050e31dc37241dd83ba03bc92d8165025211640f284ad095e03942548d390b2a418c282933b0e561c74210887d07ba0d5270fd0b70336400a43ec25b22b6496c09483e3057e076443e8e1f075e0dfc73c85c91ca252dc0d181b51f7139e644b942f233d21f614a915b04ce0d349ed81770fa61d947be887d0bde179c85e487d9cf242d489190e71f0a1ff443e4f7d9efa42fc2fa9007231a156c7c54f7d9f0e449485b90e9026a21f606c831d006507960ee80ef24b60594094816910fa4cf41ee84fb03ca387c5eb83030daa096c19981d9058d079601584590f1a09540f281d922fe04740c782850d2612ac2ca871d1ff9079612a84590f1a4ccc08e818f05020a140f286930e5612ac2ca487d83ba03bc0b283e310fa0dac70f4ef385962c3227dc4591a72339c2c884fa90fb07741f180ef02ca11641a6880910fa10c469c859509921c7433b961926de0cec4a84e798b921b82728ce510bde179c84b4e51a2e617ac84a487d81de05940ee83e3069a53e422c878d0b2212ac25283f519ce095434986b110570ddc3e9434d831e480414441dd81de07741e0834c8dc35f8462943af81d250fa1a6c1651c3e496c094845905fe0dac8bf833502ee0ebc256834c875f16548d6871d06ad0d365eb86e122fe0bfc0c3831107621e342de8591094a4e043968757069a1f4c3c894e721de0ebca5b882b2ea22c3443e8d271dfa3c14abe813b171f04c47dc482b9de63f140cc905c875f2f5ca7384cb1056021421b83ae90572f5ca7384cb0a0a102403e83af83fa0744728887d1e66242c3ef90ef1a4e1b845c78afd041218042fd882b0fd6070c9ca87ed108e1f6c1d783631f3e09bc73c4b8f9e66242c3ef90ef1a4e1b847828f7d171e00ec8384b8f8bea2e3a7bec60131323bf2782cf9f05363c8277ecf050536440a728cf3312161f7c48488c3107622d43008ef303323f1245ac8b515fb2c242a78afc916b50bc45a88e11881387e92d94c9023a20240c741dd81de11640ee84ad095e03942ca906326760f4ca3493db0fa507761e081dc98e31cdc39c8b6483bb0ec4077925b02ca04a422c84cb19e21e3464f811d03ba063ca7c8809010a1084218843f18e2349c422876506ee1d5c913946900be04b4b9283570e5e165427083d7241a16f425586930d2a387c79997e10f2a394447e87df0bfe3bf49128ca71fa53cce59a87ac9c3f2414a8087dd28c64c845ce4c9f88b20dac8bf8d2103ee16442528ce708fa613a0eec0ef24b605940948459099604740c794f9101202142108431087e349c4228c710eca1f141bb875728d20774b9283570b2a138410285bd18a62cd498287a71212242c46187df193e17fc7289009194f07148e79244993f52a498d8c4498e3116463885950fa61c549bf4c7188b21e342c884ab08fa339c12a86930d621f4a5ebceeb28712e8e213918e97172e2c85e4b8f966a2aec5c5cf3316b706648044b41a0ee0c5c8284a6197ae31248078b8a81df33c40774a5584ba0ef4af3492fa5d609940f183328e0b0bdcb2846c98d92376223ec43708620fd21bec3c1202e531a182c6ab2e8202dc9c1845309261e340bb86c70e0a0b948fa92ed19ce10ecc2e94ad11820df470f40ef860a03bc3559741016e11f46d984530f1a1c1223ec0ef060a1aacba080b708a6124c3c6870505ca47d49768ce7087611f480b83e28e0b582435584930dd350d44ba430589d203ba118c3a707522d0a077c7cd01de062c0c4823106091b96199947d0e5611742cd40938d26024c975430583ea567410583050c870f4c3754625a2da45ac2fb9094860b1e3436381f50c86116410584c32b5e166c28b872b2b3a17a42de90af0f920f8c31283b10666047496d830500f64f348ff90728c870bc4a6246258b361c74395930a860b082cace90af0f924b6c4b08aad189e35bc756846b16b508c6077818b0f1a1b940fac6c708b21ab452a40ef8f9a08c41b580ef03ea17a411886430b26059487281690f1a3df43638305030e17a436385bd07c60ec48bf938105fe4bac39686930e8a1ba431287ab296e5f848ce4625920a1f7449793a30c4a30ea321c36b0d8e17a42c981690f1a190c17283058de21a4c18292eb0665190e36385e90b2616f40b487c90f1a0f8c1e083b122fe079c97586930c8631c4629464392124b9c34a8c3d2ce618da118c1f50bd21b1c2de90af01de05943e494c925b62e3c1ee83d30e0a2d048b68a6104624a5c37d825b047e339c64f9041057a102c20c82050c862e8a382c35d0d8e055c3828231252e1bec12d823f19ce327c82082bd081610641028643194d327e10580c3301508c6a6f909d0416030c118980a8e0b49443824b8f81de07d485787c925b617a4363859302ca43942de81690f1a) (q (ReplayFast.packedGroup 6 0x55c2f485bd1e6624244858885102606fc05e8d4d037506fe33b894d2b5e35348518c7f237e2bd2065d42f019506e634a86570bd216f48578c49188231349f78b07166a2424483883b037202f40df8245054609bc6a68e60837f4a7455241b98cee46fa095c65702ca05dc3e983e30762567406c85e90b2616f408e807b267604ac065942f15fa0b2c6fb90708257195c62481e1188231349f7867712121e84461870f0e2e5ee41ab40d9a3b60a247a782552e8502fe6a690b3217a17cc85c409380b617a42c9816919e203bc3c6818f017e03641058cc10f8a01ec9f286b507c6024c366869305660712049c07f08125d9c04940d9817e094402d85e90b2202fc3e28765031e0f8c1d8859302ae16f48578cf101de1e3406c8287067612f436686d5096e3bc470b8757060607cc02f90ef23e6020c040812b081207fc0e881b90dc2188c0df8a4108ea27320dcc5e90b7a0f8c1d881b91e6507ce3b8823903e506e6485881307c60ec42f485bd00be047c6a681b8860752a46268c411e6624143ee8c4b26ea31c49178b5881b30f8c1e09619031e02d405f87c507c6016c2f485910b2633c4077878d2676130c06c823d8832339c12a968881b34cec26195af07620364095815529d20d2c87784e11c2e353483e9213192103662f484c32b5e13843ab876502ae16f49f28093086a1dc497b8a2d0e5a3b0c10f82f501b208f437085211f06135c2fc8ca7200108f679991bf121224145d88885238647e4a458af4817f016c07780bf198201ec9f28cc100fe102403e8661031e082c04941e1898603643b081dd8832564410c8ce681b331348df8c40817f016c077818f0bd2164c857878d017e0a1c36686571a9a41f47ab959520e102fe1f185e90b261f4cbfa818f016a4cec70b86b104ce1e441d881570b7a42bcb0c828b0986090c12a95af19ce106432b80bf23e60d2c09590ef01b2195c2708f331212241446191c3075a217442f87ed108207740f084d109ae1f8c8df89be83c3212c7af83632275077662082db31623cfc3f340d9a96e032e6a690b8817f195c049cd4d0a4d016e07781dd00b647540c4818b0a2e02dc049814b023a0dec27280868127592c0c584a523aa145c0588515005a122c38e872b0e2a0624bb791d308a633c43c687d30efe10fc255959d1b4a0d64b07809303be1664a27405b83ba03bc02d84ad01ca12a4bf48d392f824cec27284af0fa61c54395871d2762096c1c1877f017e015c15c83e2817f51b4a27405b817e0f7405f81dd03c2063cace805b2f820f5c39595e480b707840c780bf01da077407784e500b6032c181811b066608d404340cb89ca00ac0c78165080a0474b42931725665a4a02dc0ef19e2077405f81e1094a13ec1fb86ed0f8a13940c7959d0592132c1eb87ff19c608f4950812b023607fc853805b01962ce433188d10fba314c5dc8c710d321e5c1d28b6e81972b9c92886990cc631c446988cf10da46ac1db863531062efa02dc0d91a4e016c7d88e552122412c84a90751db2148c11480ca8fff02fc1eb80ef19e207740f08169094a164427d84830dda114c255878d0d26063cace9725049e1ffc132887d854e0d423ffc3d7031e5674173920d06a11fae81b85f50c851bb60c7959d07ae1f4c320d77d0a071c3caef41e1817e05940ee80ef0f1a53e405c848b09f60784bf497c10fa651a4c3c960e83c302e4255835904b6077c98b812903c1131e8e18aa904621bb20f0c3d706a103668c994c0817f02fc0c7959d03ba114c077878d09ca13ac06c96872fd234e4be087d30e2a1c741c1877f2b1a126c342867f0992131c32040d983ba13ac27280bf031e07940b2815708a6132c67880ef0b7a164425584a501b2126c27d86950d5e07841c187d283c356743c687d30c8207640f0824f06660474a7487d307c60ec41e092270e5e140c25982788a0731046268aa90e9a4a6c35f890523861bb411885028ddb2e54a328bde896712ccb3e46418eae0c241ab40d98956077427584e5017e079422980ef0f1a120c349818f02ca2e5c0c7959d02d233c41f182b301b207161e0875704ca078c1ab40d9831e56743e9977d0e1e1c5c1ab40cd819a39b413890c6819b09bc1358e66817f07740f280ef016e05dc05f97e91a721f4c06681d92fd2456c67897c10e56474496d876509ca0e0c2e480d905aa071489342d58bea4f4483d8f031ea903360f284e5019907a67c39003230624fc8c440cdafd2456c67897c10e561f4c8e892db02ca0e0c1f19469019a0554a74834b0c7a17248ad80d903d23d645b6823114dd07a60e285f520aa418437681e8838b450caca8f8a81b344fc7c3959522490336094808725ee166205fc1dd01de05dc05b94f903ca05a40ab845308c2132c678878d0b7a164425584a507ea139427d835904b64bac0ef81e3221221f480b812b010207441f18155023e0d3c972872d0e5e02fc3b8865e817f0f8c1d88ef121de033405f876505aa03640e28f491b92419206cc0d9019e3b9a16ad0ef1de2138485585f5174606fe3ed92250fd63c1c87891050536082205fc4e1296e2bf459a87ad1212242c41d88c3102622d40df81b91e0a02fc14d85f51eb255f488240cda1de13840668e7905aa3e7c79090fd0536082441687ff0182002c7c491851016462a16ad0ef1de213843ed87eb21fa) (ReplayFast.packedGroup 6 0x122c05b915b09d2139408087d307061d9404986d505aa415c2d183a713b62eaa16ac2e306b20a9c16a913f1f0e43ec18c82250a6d11d662f827a825705dc02b81e902550b8e71585f51b0107a608183bb2f3904ae10b83030bd213a43e9876509ca0f4c02d805702ee1214a2d848b016e456c2308155010e0e040f4812b08ea4b442548e3d092636020f4c3d302ee17a424284610f1e0e5c62f835905c6129c135849303d24154a6782d488eb0f5c1e9945b08ea456a1c0d1d130ba1c7c1c044938bd617d40f4447598be5e747e4898d1a3608041358eef1f86066482a434d8236338c04382352321040627483e302021f4a181c05b042e17a41d7818f01fa0c0c1a681670652039425180c7077a4cac4ed94cb0e561bbc016847d0a090d3610b805b0bd20ebc0c780fd00ae62141a643ada24e448c2f7906c869b085c02d85e9075e0c0c194818e86973a4c74785ef1cb90ca6ace8d548607015c96642e387ae0ef4bc98d1a8547397c2fa8e90850b2a5c76d92c080b7015c02d82a2850708f41f141f3a27a3e14918900080b7015c02d80b92762063c0f9821707ae317cb0f959d04f703bc3f594ae83e702e40c780fd0d6649f493d8e3704b2095424d802d0bc662141f7961c80b707cc02b92cd24b6016c67182170fa60f741eb972528d20b8c142818f01fa047442b833304f60a0cac48ea4850b0f5c1ee972526fa0b8c8ad817704fa0a148e89589025623a2171c7110e321dfa02dc1f300ae178c3e9805b06ee0b8a02dd25b087e418c40480e5031e38dc46e8289099203f408e832729ce106428c8cdf0cf6016a171c7d3259a456c92d82c7031e03f4b96811c858f1d940bb8c5f224e450c7c582b3863237720f9c05703e60a8e2f185e883e713a40f9423d831e03f41a6421780ae178a095d057025626941d28bc483e7015c2f186f3259a074662f91a083730ed48fc412b977a415c1d289a4820313ac272838281df3944a7540a5886e126a04cc6bb24c659f2049c0ed2c1e0bccb92822f06f1016e3b8876d0e59015e02b81890316024c8e9805b07ba0f4c04c820b014902fe1b5811c814b5674375409982963d3c194908f0201016e02b80930316062402d91d30f8a55dcace87150e561c749bf87a10416253405f928906ad024e02d80ef0fa6015c0c4957708b2024c0a58c770201024e28a85170e3a1cac22c81892b3a062ca348093270602c40168099014a0f04a3340a5820225e4a7440998e3a1cac0294093a8d2145428b871d0e5606240c5805308b21b546ec878d0d6a02bc143802d0dca5b94a74810080a75674aa4835708b2014c26186cd241653a40ec86e50201015e02d85e919e203bc0b485930b22015ca1283d3014a4e0c41587c52efa1abc38787172e82124ca1a80931c1a589c04c835a8127552404940a581de016c02b882b014a1f149f8812a814b50943e283d307ba17a42c9837506d60dcc05281652992198405f40a5a6fe1ac4052870f0e2e552405a835b010e0cecb0c828b0986104c90640578372015c02d85e90b2633c4077878d03a207cc35788b726c507ce0dc80ef19e2016c02b83d701964e0c85787d329c24b6caf083b704622a0a0f0c3b7151d07765f083b715160ea45a541d187ae032c9c190af262e4f9432081d10fa506e61f183c107c60ec402d8057270617a40ab85bd215e33c407781b90f8a538496d81dd2cfa242448288852386085c0f081f3074631fc5754217846229bc4b28a8283e731fc56f41e194fa519454741dd898e24143d587ad0e9e1b0c58941b98bd2164c3e986af2e82124caa4943501274c3c095405780b6024c1eb85e90b2205a407780570f8a06e416e8d430d6a567443e8e0c8373015c3e2805b01260f5c06590af19e206e46a1959d03a30744a3392da83a3519c56941b981de016c04983d700ae0b9cb0f85e90b261e340dc86cd301a08f426141b98eae21448f994e9017d015e02d809307ae032c2f4859302d216f407787d303721b5416e82e11a865b44ace805725e60774c0882e303c252dc09581d10826193c1568c750e8a51f472c81e703e6301486c8c0a83e71344499819b1ff1078697986d5059217a42c985bd0d7604ac0e8864f0e8a51ec94341dd87ae17a409582dd0daa164c0b294c92c62074425c864a83a31b54b13841919ce096c10b82c6837f086c1a84057989a0d4410280570436589c95f8c40837317a42c981650f1a06e47a78eeb2c6202fa0dcc1b92b3a047498b850326fd06e60c78d43050a09f434986cd0257195c05f40cb8c4a45b42f985f52125024e1f183c101961f14049959d02ee0f8c1d8805b0bd216442de90af19e21e343ab81c5037e300c02f828925b659f4484888503a206e4095805883a317a42de83b12cfa2424442948b15362a549e68c71196d017e3ab81c503e6017a0dfc78d00b617a42c883e319e2032c3ab81c50f8a024c2c985bd215e03bc0df41c5830e52320dfd59d076205a40b2811d060601ec366933b098610646738e012941032e04983e300b603bc1e080ca837306e413781c483733a2c72d85f71d1d04ae4ff85f91c9d032e3e981770bd216440b2878d01b2032c3b0938129920474040866103ba2112065c16502ee1f4c1f183b101b217a42c885930cae04ac2b282ff22a61d140dc80cb037e52dc58682cb038b37dc83541bf8cae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x46c9f285bd000e017c17583d728ce1f4a02fc187031e0a24141823d064e0ec4396938100be1d146188c3518661eac6158987185903be1dc83b715c9026604c80ee875b31945e98b8519322cac3a7870486fb2f541d28b86869b2f3c1d28b8086971d5caf8405780ae178a198c2e51f250c1613e8b8516922e1c53a8ad90d4e259a181c3a51f350b565c28b790b4a2d5202bd00502ae16f40038057058f30cc5d68aa3074e085a13ec2c704fa0ea496f42c7970a2d241d38a7484fb2b141d18bd280af015c04885930f1a40140ab85bd000e02e40e8827d0d6e1b5436682c7042d0a0614083e2858f30cc5d68c352c822fb46178b01185a1e4c1db824b235e119c232926d185509f6143899283a3001c80281570b7a074410bcc33175a214c61a41d1800e0742080cc351866203cb4f8c2f2c82016c41140918b261e348028157000e0404b04830504860242080c6c7020205dc0ab8cc100fa085c1b588c084f730cc5d683a71545085e5d68aa3048e0242080d667050e3e4c4c9805a81df2f445c195d91651015e02b85e2812359045d68c3316c6016c39c82f70fc1015e0748177200a02440ab85bd000e1e342c985910956129402b94f909f60fd408093bd03b603ba0e8d00500b5040625285930b22001c2de900500ae53e41fa84ab0f1a05dc0488157050e03be88480d998662eb461a885300b730cc5d683a516c5015e07481570f9a13bc2748c35075e327c1be969f175a2d8c3828b00800f016c10b800700ae062c0c485e90f920364080985329a24b2a06cc1890d6214649654057800e085c02d80570316317c0c485e90f9203641eb80ef03a20404c2994d1069907460c487890d6209f428c95890dd503660c485e90f92456c3e284b701b20404c2994d104f60474013820103a20a8e81e90b70322400a13dc4b7010602043308203233e07462fa942f04d64152080d58501d2496c404820b017610c426480210cee159408e40d9831217a43e480b926fe3d3c92d8809023a021421880272ade423cb0c97f52a921322003c21700b6015c00385e922b61f243e2818f01fa04041a581d104f60eb406c826f09e650bc8cd41d1831e17a43e487c5086e10249b989910cc20742080c18f01fa17a48ad87c9020209ec06c82c7054509ee07e83d701da0b5408e98531e9e1594afc943917ae19f413d42d58106518492d42a38546456c3e487c501b212dc1378aa5285e2abc5558ca115510b1e2f585e72626396c137906a84f710c4c4291e68203063c07e85e922b610dc204840530a64dcc015811d1322052cba181010bd6179c5a089a48203614c0c794d101fa1abc3c4810107ae22dc13d4101854604740a5915b0f8a12dc13780d9285e07f4874913f01cf0c5c5374007842e17a402d87c922b61f1402b8177000e0f74b1984f90662039c85e9145234217bc4d2831721cd039e1ee83d70bd253e407480910f8a1e2407383d7020604a40b780812bf64bc412e82f281cf17a4b19817708ea12a425784a301ce118416a8493115e2692003c21700b6015c00382c70606509410b85e9094612bc25483d301de016c3e487c500ae04042729671217a317c88b430387a6509475242c782ee17a4074878907c607a46aa84af09464cec71e97f52835001e10b85e900b6015c00384c7095212bc251942507a605dc2f487c929f2040423098530172124ca5d8303058e28cc4d281ef2625131e1e9942508e9001e0bb85e90f9253e407480910f120f8c0f480072676128c25782b72fea2c6a003cc5f025a12dc2638007019e148485b8fbd20f642847aa822b085661aa290c5f50332400a28cc56529a1039e0739215287d13e61408f70894f04cc25344e1b086309205fc0bf07c5129e09f8fac85c704ec0978fd0819b033486d8e3f221d0b1e7a3904d209e3e9c5e69180820303a43c4943f1012418c9bf86b1010a1c3c38b86930c8e48341ad405b8202016cace81888127024c79541f39afa07cc70d410180b6015c10b810107ae03bc62f834d1f41040602d818b042e17a40748189058e023c25782e307c60404063814b0416094c15f8a3109de20aa1a6c34d06cf407c0d38fbc869b06542fa903c85c7085c02d818b058e015c1714303a16e3ef485490a10a46561a171c5e9095e023c0748c5f018e0adc171903f289242ea171c5e905c60d6496642c780b6085c3f741f38bf23892095c7190e4a0d52049cf270bf23b8a02dc05700b60c0c10b85e9025607cc62f959d031e07a405b958509160e0c3e9837707c6024c71882b111d107ce8ad846103e605dc16380ef18be445c85d42c7869600bc2f483d307ae39bc1d6826f262602b48cd91430fe608ac4f58d55095246320f9c18f016e0b1c2f4915b09d2139408087d307ba1d947dd8155010e338c10f9145217a0d9c424880303e617bc7c59231200d0b1e2f4818f22b60f5c1e984e9058e1f4a095c12b031e567409582170606016c02b84a718be063c2f484eb09ca04041ee84e90fa60d3415184e122b6532cb1a945b04e241542fa90e889c303f4c42827a894f04ac0c7821722b60c0c02d8057094d12de89285f520dd129e62f85e909d60f5c15184b7077a4cec25344b781fa621425b44c79dca17d479644b78546129ea2d826f1a350e0ea6384f9202d0b5624990be8257085c095805b00ae05dc2f4830328b6) (ReplayFast.packedGroup 6 0x77c1538264858f190c191423b8632381200ec019003a02e4132835883eb07d40ca938a83eb40e40cf8ecc815b02b40fa421785ca587a0fad0491f46068c7cb41d191ba58820d4c67f0d0e1bea080c1a9035e3ec206cc54f17e9034e069819503223f92069d03303363e72056c19503223faa04cc4bd01c61bc425a40919c9a40b4137902480bf4eb474b405780ae40d40c98f1880af06540cf8ec880a7332c74d400780a6001c73280570e2619e43d08c550bc637947178919175a516c1d38c3280af001c0298c550bc638bc6bf85f51c51014e7258007800e04040299271000e015c3e28c3100a61a8c3a3878319e21f240ab8c1d185e3044b208c2b0a125cd4314873301de291c48383952826261445888df062a2d8a029c053000e015c02f87c518621f2460e8c35185e3044615809123b2614c5f6405380a634e40119687000e015c02f87c518621f2404885651a0e1a545d68c352d3e30bc61583b70d7626143d7405780ae02646788c548133015c938805719e2014c003809922ca42ec8cd813d03a2118406c81772b3a3a4c80380d3038e205c96395cf015a3cc41379127033608ec8bc41d1a33642ec09e80d902ee5674749900701a6071c40b8819258e224c8fe81d1231907a61a587d283a356748038e9321764594194819b22f20ef4b0f84a9224e56bc9fe826f2ab2461a06cc399031e55246aa81e911d1026602b8cf1013203640bb92cd00a64ed4180959d02ce113c0e8849d28625ca20e8c11b09ca13ac063808706f60ccc11c8d0881b3015c04c959d02ee059c0b18cf10f1e014c00381d103ea085c06c83bd26d6532c38f872b186e00b4192811d01061f4cb9294e90d9e16ac163849526290b1eb0a92ba81b3085c003805300ae33c404c959d03a2059c0b1811d28b601ec98b80c71a3635e4a3a80d91929085e003805300ae33c404c81772b3a0744baf81f582ae53f416a81f5042e0ea48458fe1033645441de966515e1085e6328bff18f21d3c28484470b0a227c4858a4d07322bc20facac51572169454c41e59e3a3fac0cc909883a357cc02b409980ae058c6788053000e063c0e8809922c6422c7bd81e503ea457407483af1822085ca1281e9070604a41cc8408842f3f846bc85230952455a0fac13d01b610b408b81c72b1e205c40c880311261fdc2af8fe106be509489741e5a26a063a0e8c05706d6266204cc05719e20264003945b186603661d48b628133063c02b8cf12269015e029809900ae5cc462a405780a6015c845809920620624ace81911fc1015e04c818900a6036402980990316015c00397310312516c5d683a7193256749cf87ef076e55241e0903880af0264029805703120366ace92ca80af014c04c973100ad026604c8c5503a20264029800722323f2406c81e501721acc0c7807501fa00b20f2cc55259a466c0fa837f131a0794bce41f5986230d461984e1281e30420f2c0fd310a0ca204cc157000e0794029800702ae040404c41e582020b1a06cc157000e0364080cc350ba2304204cc0d9277e34e2029c493000e026402940ef8e661aecb9a941312120d74442948507c502662de805f01321f1461887c901dd02663e2809881df159417f8695186a30bc615969f130a5cd204cc7c901232eb461a83b718622eb461a8c2f15465f345b1405f8f8a30c43e4937f1e9e1cbc5d68c35185e3044b208c2b2d3e2d8c3c386bb2e6a0bdc48489070a3a2f9c9738c2d0c6e5e8c18b94271601016e81b94412eb5014e2f1805b00a6017c6788007031255dcace872b0e3a02441b5930b22fd02460c4959d04fa40bc84481911fbd017e02d8cf10f1a16f4abb858f0201016e02d815719e216f400382c680b7164c0ab805f19e21e3402985bd000e07d402d80b926d2063c26584ad03ca12acace82c9301a264c1d696b306fa0d34077869f0131016e2c8805f19e21e3402985bd000e07d402d81c51866128c3ab8c31186a03bc090405b800e16f402d809083eb0b741e08282812333c40ab821680b7001c678805a80bf001c0fa805f0122062a13dc36b07c5024667895770b1e09ea02fc05f2ebe13a4048405f83ea33c402985bd000e017c13e8305078230d48a783b717590c160ab964904fa0eb41828731096e2f546008ac7165a0bdc35282470cb512de3a380ef151107d60fa878d00a616f400385932cce1f346188b01186a30ccb2083b90241128e34f8bfc80a7014c249ccf10bc5015e89a818a80a7015c2de85e32aee4f842c7805288eb41fc7ec81912051014eabb85170e3a1cac0c4959d0316001c080827b00a6578cb9f835480a755dc28a85170e3a1cac0c4959d03160ec41e08053016200b43e9837706ae08140ec82190dca09f442c8475192e2b1c41c8b2c88eb09f45618a890dfa1b4a029c18b078255dc38e872b0e2a06243e98377244e014c21f880884f71b1c61a8c3304f62eb47918db30d920b941e0820b29b90406abb85150a2e1c7439581892b3a062c00381f52ede02d4057802d04aa4efc08e8101029611d41aa448383ee45fa23ac3c12aee1c74395871506ee489c371805288cf0dacbea917e88134c5c1f143318de20f8a141c82b07c5017e141836b04f6017a141c3c104f63e4a02bd00500ae16f40e8c00703a108f6241983a83a3055c163405f86620f8a02bc5e30b221e3402b818f03a2)) (q (ReplayFast.packedGroup 6 0x34cc5488d710a4614821b3c7cf0e264dcc13e420d86ee0eb41068473086a0d9c44a8793000227344bd8d731a6635c404693dc92f7558c0ca83d71be924c64ec93070f8d0d9e106868b0e520e7c1bb83ad0f9e18cc1b3915f06661f141eb827d1ace34f40ca8dd486cf0ddc004820d03060eb437a94f72aae046465493070e520f5ca0f420d939a1a2c394800906ee25e41d686790c6608345cc8895051e1e4c8af8333022a35cc6b18a911ab62b2c6b0891706cd0456ab1819129a2045244ac1830011209611282231b5908361bb89f1139a00244bc83ad0f9e00041fb868b0e5219e4319845503060a3c8af833312ce27ac49889b912f62f745f283172a31045669285f91a5100261bb83ad001211e40c2400986ee0eb439483352a1a04540048a94822b0ddc1d68729066a543467d868b073e1f3c3b281150f8a0f5c4ed8df517322a5c6998389168504561bb83ad0e520cd4a868cfb12f21f3c3b2826716c6045467c8d631e6e356a08ac9cd000200d4157951d2ac6298407a8115100e200c412820d0452371a106c20d0fc500264e68377075a1ca419a950d19f61f3c345867913e20a2c4b38111001225ec44a41119aee33e40888d32801327c41bb80092ac61184105819313fd276e3458729073e09f44ed411192de044254bc1952ac52a561bb8979000227c44b38a950f262a5c0018d72952f00041fb80092a3a558c530951508da560c6da88070fea492a54ac9f1139a1f3c4ee88948013259c4e680012a3a0024ab14a8ba9a22a263dd9511000d149e68a85c9095a149a53ac26b1b3529a600080351bbe34f44f48cbb1b1636bc6cf842b04da01147e34a619b2a17e46c94a4d9c6617d471646418d1218cc31885bb287a19046734a478c6618c42dd88b519cd290638d87270e521c4c2dd85df266928ce1578d6101aa32c2518d43d02f613e250ac0012a8255646a24793aad232c2390c7210e261e4c2f149ff99b633ac2fc8cec93eb18cca1049f1855e35cc06e8d608847108c00049eb800200d43f192d5258e35cc69995bd196127a66b3813d1bbd276e0008ddf1a024b8c69e4895937e1d940008035251e4b5444a92d91aed259e4b38a69044e3622099c9e9026525e64bc8dcb1aed2766023804119d127360008429085638524dfcd0b2a55266600080350fca213c1b48dad17ba48ca23cc48908f126464e983ac92f304fc09e8d6292cf29a46d641339aee04cc68c48b7808a010c68e42c18daa0b0245ac07100d6141243ec549000d21ae8d1917f06a21d84bba485f986230d46199641024121762ed959c900b1a0433c880490b301c403792a490af1d8c0e2853b2345210e9f08842826304ec09848058a6a2012429c78d23ed151e25c85469097208c1178350826304c409f8fb890874a0c2f1483f9f2240347d54805a23a2012416d02703223f42415cebf10563b540d28fac9057064c0c88ea68b1f163c1aa482386a2533410e48099fae41f223ac47510123bfc7d7481d9e3e21ac84d4809833606547ca4105828604123ffd1731e5606c480044a78f6a0f8a211c4230856383a171c4a705c62e3c83b47fd8cba01fc21a89748fe71d8c1ab47eb85125ff414747e785ba5522082c129004e0414a4d47938a7e3414489477f8ec63ff23b8cecb1ac11a56416883e8c8b19149054137826e04eca2b4137a0f204dc7a94277a81209dc34a44fb8ffa13ea110d04320b20884822476d861e04323a9c543009e335a392c9d913ba1b0227dcbcd09f604cc79c471189ba10b438844a7827a129a388c42923091c163178c8a8ddf15a42b380868ca7194ca2846ed8dda3d3409c90868ddb04f409a8f768dcb40442fc902c8dc743347ad83171ed91b2612a8cd08d8310b4910455d885a157213bc5ef0bda4212067c0cf04ed01e635980788d6b16fc268884285af27d44f882d68d2b45742fc908a8cf7478c94d46618a9e5c1a32dc7830d860914930464f8e8e1cc465c464b9de62aba323c51d11a6494a321c6971d191906024804f293118d631586c11fed18b63b088452b2210649b0425d84ba59b2312c62b265d104e36684130ca61d4a311c7470e9e2f022f3c7472eed0f3e17b83ce8b570b24b90438f8e6e2eba1c6c38d071d142e316850b11bd166639c881c8b1f5ab41ad4585ae9e30b22afd2f90f2e1a9c552453d8d321cc435d9249296a23ec47c88c310f2235c28f876686b30344adf41b9a38a06e2056c359015a426229bc101202606d47c745279aa606446964521968a05845b84519a5fe3ff227dc7fd179a3d42018c031271226f21b3c02f045609bc1b344f980020fdc9eb4237846e0d42279cc71159107ee11b81fa89cb1ca496e833889c303642d384c79832153c62740d981b22fa225bcbb50a9e2ea2069c0d320cd12d669984a38356336a24acb5f0a9e2daa249d2552771017e02f901b212a069c7dc440993324464a0a43bd84a653d21b3c0dd06ce134491943ad8e261c6c3bf4395845628521c1c0d504560df202bc057212a015c80d81ab1dc10df6137853d117508ee07a823a86f7067c0d5901c842b023caa4821500590d9e06e822b2365028612f80a086b302b41b3434da07e401c0d38ed2865345d480181a720790b5616a8a02864b12fcb1684c0841f1c74395820e86471d5c0e2431588764bda182c2ff06690b562d389ac854f) (q (ReplayFast.packedGroup 6 0x2415983e1001206040bf86170b3e1534340868b0e5219e4319828f0ef60cd41008cfb03fe1ddc37d87c50a4f00240e0862f04fa1eec05985c90bfa22a445387dd23564a6c6208b8917221cdcbfb42b380120ddc11a8e651c960f8400083f7283a19e43e280090eca1a2c3e783d9259a37e46f18e191b9a36e41598d0d02fa05c4663828f1a9e09bc1b3c46d07122a0211ac72906ee00240bf8335030213e41d6950d19f6555c0ba87c5001218742cf86890e4e16ec2ce85bd0f9a1eec0598b6d09e623cc8d5929b0c5e2d9a0ffc729066a555c27c800107ee36bc6808d8b1976546418d8dc0826f073c004c3772abe00243bb837703fe00041fb86890e5219e431987cf026e1f141b3833318d2126c44a4137801204dc1bb81ff0e5205e40c183670666263411a8ca901c61bbcace82aa873f374c1128daa86cf04dca6881ff06ee0aaa0eac0011bb632ec3ac8d3c826f00241bb81ff00020fdc09b86cb03aa505c0c4808b055507561bb81ff001204dc076843d0e520f5c0ea85691df2507a0eac1ff06ee00243bb87cf026e1b2cbf38729066e33ec3dd85b1134a178c71a413786ee07fcbf38cfb0e521f3c004877700020fdc38d868b0cf218bc319955106ce1f14a0e8e4b0312350c0c789190116099cab58d97026e369c02e81d486cf00041fb86890cf20d9c24b837703fe5f9c3e780090d021a2c3e687bb0b6222cc120884d1bae1a2496b93151fdd0d9e3e2800903fe1f3c2398c590fce082a120c0b102f63e620ffc72903fe0d9c4988241066a0ccc00083f70c66529c956811903fa01bc51a424183fe0d9c319852712620e7c1b381ff00020fdca0e941701d200243bb8e3302ee4a6430f87c50c5e5ac46f595c7048208141f187bb07624dc4059439f86ce07fc319839f0a4f529c100439f926200243bb8f3b0eca0e7c67c8d631e06359a1cfc1ff06ce1f14498800107ee00243bb87bb01660f8c1d88cfb1c66507430f941701d218bc0c4808b073e0814026948926e237aa1cfcf3b048222dc5b185eb12e20abc3b28001006a18bc31894890dde178cc458dcf292e488a1b3c1ff00121d94000868b0e5219e43198367087a184c2448a33051e24c43bb839f06220cd4bcb8333029a05e4a9181fd0ada01bc28d8119195212a425685271ac635c41b28869136d149e3e394972a46000401a92231a76065c6e7439f80121ddc345867903fe0d9c244828f0c261ca43898d851bd225f40bc94d1073e4dcc13e87bb0a4e02ca4bec7cd03fe0d9c2448931001218cc3458679051e080467d86130996167c2a683e30f760ec40598b6312f63a045b4497b8b9202ca498c77b00111d066668d131b3636ac697826f2886553a1b3c1ff00020fdc39483670e82115419a474186ce07fc27c8741017227d23a0c00107ee1ca422a833886cf07fc27c863306ce02e4100436786ee1c4c0ff874119f64dcc1b3474180020fdc22a436786ee00243bb8f3b0b3e1d941f187bb076202cc16c800107ee55444f880351b0a488c6e942d98c5e26244be874112fd07fe0ff87cf05b21f1400487770f9a416c8f491cb2f690b660ff87c500121dec3e787770eca000401a83f70e5218cc4f8955106ce24c4188833312f65e5c0fe952300de2664725818b259a0b646bd8dcd19c2488a4ccc001006a082c7258ce1259a35ec9118dcc92f748240bb92992f6924c61b3800903fe1f143e794d12d6246a472580fd28ed0d9e004877703fe1f143bd87cf0e520cd41b39015112b392cbda4367801219e40ff83669127000401a82af011261849198cfc83ff1f3c0ff87c500121f342dd905b148e471c8f441ff8f8a00243bb877b0f9e1a2c33c863303fe05e40c185bb051e20640fe91c725ad206639483330abb534470141ff8e5200243bd83350f9e1c6c39386330c621c4c2dd855d040207fc80a9209015e4b5c6738f990a6a4cd22aec0090f9e16ec33c868b0516157464385bb08e6523c0c2455dadf6074c239447984d609bc65944738c6618c42dd8ce703090d9e0c7868b0516074e1058c58827704d40978cf6811304d409d8cfe80cb11b4666400980020fdc31986310f9e0ddc1d689790012019407e82d906ce274c0e987c5283a53fc4ef817719ce28d471c92cd011235ec70c8cc7243a56aa1b3c729010208e419996ee83a701940bc800880cb00241bb83ad0f9e00041fb867906ce0194a7f89d3308a10fc037807d1bc2022c544406586ee0eb439483352a1a33ec1b389790f9e1a2c33c862f08e6274cc2286f708f2087c11994e7051628cc23083e30f760ec4059855d0b9236a46648d0f1b3239a402281d300ca46ca2aec3ad13a608cc10f86f709961d942de84ad094a338421189990a434bcc259447386ce00243e7800107ee1a2433c951f02f6125c3e2943c86cf0ddc1d687cf0e520cd4a86820d99f62d8a004c377075a1f3c3948009041a274c037823906662a2c0048188841b002494c8377075a1f3c00083f70c662734a0e94ff041a11cc21a89310f8a062c9668c691af637346cb82af17f508363e78001001253fc1fb941d13be4a641bb89790eca27c43e292cd1c4635ec70c87bb038e001c40c851b11261572004c377075a1f3c34587290cf218bc004839f041a274cc2286f708f208cc11c94e7051e29a419983670b6253443dd9511016607c42938d191aee) (ReplayFast.packedGroup 6 0x298413e4095939a28cc00080350fc627ac9638b990f26361c50a403380c6002438d8729012a00ccc51805d87be0f641aa403383aa1f240318009012a0754c51805d275618cc9d281fd270e16e4a81862f0cae416ca4b81d3030a36146df8de9027611e462c933b1b36318414a803283ab025403180090d0219e40ea8e6506f2447414943798d1619e40c0828f02a207042a685bd0b3e0024394862f0cae0b0c19c8dbf1bd209f423c85fd0fa60f7c4558d1119f6221427c8a7b14da494c53c42c38e5218cc1d6820083ab025403180090586201433c868103aa1bec00083f706f25d64239437982f6434a161c09500c6002419b83790012018c04a87d3066e054c68882c3070728c40c242c3812a018c161868b0cf20a2c04a800900c6628c12081d286f327d490480af02f6628c7cc42c3887a50da07ac00901e907560318009012a03d622093a5254902562de806300121a2c39486790c66399404a817503020a3c07a83df066a080467d8b63022236fc6f483d91c5a344c6cd8d5716d637fc2ab826b10c103d63458679051e07042cf87290c5e18cc1ef8335040233ec5b180f51bd20f640ea84cb0bfe22a445387dd23560b0c3df80b325362ec45ab8b90858713cc5b641d580122d8c00083f70d021a2433c86fb092e1f4c2dd94ab092a38b207ac6330d1619e41478729066a08044b38cfb001218bc32b83d90f7e02cc07a83b7168503d66818d8d1a7e48ec6e1409580120004394862f0c6626fc07a93ab012a0cd41008cfb12ce1f2432b8d85055e38b4689842b12de3a6204ac0f50b724eac4df8001006a1c6c340868b0e5218bc319811113ea075425284231a460f4c2568d850586025415796ad23da23c43ed851b10de26dc6f6819f19d1075607a93ab022216cc2dc80630e361c9c4e687b907a6361404a85e303aa0f942a341d58d021c6c34587290c5e18cc16187210b1d02564fa86810d1618bc319818504160b0cb5691ed19c20252088c0090c5e54b207ac063001200041fb81d5066e03d40bd97590c8103d607a81d50e520cd479d8633022208047a541118b7a018c00481d5066e061433c868101ea1bec24485bb0f7e167c1f183b110be129421186d70e520cd479d8267246a02bc19d8a350f8e03c4256980f0bb6224c0884337894e1f4a0eac0f500c61a0434586790c5e18cc0ea817b287a28c41478461095a27d46df8de907a60b0cb56874083ab03d44df8063030a0f4c0ea84a50912108c6918383066e27d4a8b8267015e0c44aa584ad2a4602546b38cf90a4e34ca19bc68b0cf20a2c10592b923da025469984a31ad502564df8001006a0abc3f183371006340c04a8d3e83ab0dac03180090cf21a0407a86fb0fa639940c283d30d16545c14581d504820d0c15f954906f1075638d97830b7504466bb877115f903d64df806300121ca417689cd13e228c41cf83352a1a33ec4b3811116c60754ab180f512de1fa21cfc36b030a0024317865700c639943df83d305da1a2c33c950d05160e7c10585250b6226a42f1439f8d1619e4145837986f209f419b8df48707002452087d2866f12d40ca819f19a908ce4ee89ea83ab547467c40638c3218540e78063046605e40ea823507ba36144bc8235139a179439482af038e205c30283d7258e1fb419b838325ba0ccca688d15260e0e7c1c4d52113d50e0e1339557142a0c446578cbd07120eaa19bcd3d032e37920eac23302f2018c2f280092e8a0cdc0ea8cb11ace34cc8ca8d610706358a0eac9790d1619e414789f1139a071c40b92c703aa1574bcb90ef13d6011465a8d9d117634da19bd7452a4e380c4c994d08467018c2da85ad046608d46c2860507ae38d40d18dfe846b0024317954c80cb01947104233937e27342f28001006a1a2c39486790c6627c4147974504660cd41008f3b0c0a1f0467d8d8525aa38d405985cf12ed08ceba28d850c0a1f041e98e350166068c2e788ff17d50446394833729e20442031c5e5001218bc319818300c6553463483dd19f6361468982af022d018e2da86050bca5d143e88063021f082c087406393e2060c4df817b139a000401a868b0cf2099c057828b2a96018c11a9549052a08cc96a8aa7008a3672293c8611ad508d64f889bf139a000401a823519c24b521d6c9f506690de66b38d3d0326339216bc001006a0abc96a42b3800200d47168cf50082488211ac771046726fc4e68009232a0b5c6b040eb9d6e406496985a71369002600480eb0ef6557a004c0eb009e012c004876508461f3c119823502fa05ccbc6929928d6388c7088d2b0ab6343211ac235046600041fb87cf01d601ac03886890cf2126c6f087c3026d08d6119871300020fdc3e780eb0cf250743d08136846703ac03782350566264209bd337009e012c4e889df05aa2792075c00907c208cc1bc8009026e03ac21e86210cf200041fb83ad02fa1f346f043ad84661ddc1bc8e4b1cca0acc09b80090c4215343e284cb03821a2c394862f0c660cd43e687bb280202cc93d82011c6633ec6f5874d1bd209f42e495ed16f50de6159800902fe18cc39483350302555c1008cfb1cca08cc2a681370c36167c3bb8de906f21f3429343798f9216e4a0042338566002409b8729075a274c11983d906f10ace1ef8008826f04dc2b48e4b00020fdca0e82b30eee1f14bda45699cca)))) (q (q (ReplayFast.packedGroup 6 0xffc414887f0e210186004862f0cae179400089bf008e361471680610c1a38d40328e1300c60f9c28f846129a9019625481a119e9018e71a86890e4e00142ca8e2d0e361504709851f17d2303c2d28c1880c300243178657000a011c6898d85055e179400083f7283a189c71085bd08d62fdc5f78bf517e627840308116808f00243178657006738cc002c00500da01c400480630aea0014018c00910b2013c025933714ee2742002c0090e361c9c394862f0e26018c0198005008e060c0bc817f266a00c49d585b925ba553471a8d8500ca0f743be83330f7253442a28c5480cb38d403285f11c410196000806517d900c6019871b008e018c0048681006200140c1806880631be40184047800a05fc02393ab000a00cc0318009011216e40c181791cca02543be87c9016600046178bed154627746158dbf1b0a38b416883fd027a0b5a04aca33001200041fb86332aa2025440c81fd241e087c9d2951f12f20e22059d5671b0902260888047800a05fc02380050066018c004871b0e4e1a2c33c863302f20a3c034877d011202cca938201241e046465484a90a825674a1440b38d1619e41478d851b7e37a423c956715450226023806900120bb2034c7290e261c9c019871b000a05e499a806309f216ea023c183000b011c1f08004808f001439480472756060403482c31b7e0ce46f4847907be33ec53740698222011e002803300c61c6c393868b0e5219e43898047051e01a41618dbf067237a423c8e351cca05d413e933507be33ec2e18a7280d31a2c33c8047051e0014019806300121ca431786330cae457c19c82ed07be13e40ff8e6504fa1efc05985c91a1e36ec6cc8dcf1992043c18d4047830200160198063000a043402393ab25ba13941ee8cfb16c61ee408a4047808e018c0198005021a1c6c340818500d25f9c6c28089271e3614004800107ee1f4c10b82e50df229648f697b119c20b5c08ac97b1c69043e0008e1d08da3322086c0090d021a2437b83d12a6d011e019800502f6011a034c3dd0009011e11a8e3515a23612018d38f0fa500163458679008e00c41478a33058636146df8de908f2366c6898ccd18c2089c002813507f24c9a018c03300c61c6c393868b0e521c4c01882c3275605ec93d93350b7500c6023871300d21ca401980630e361a04393867902f64cd40878cfb0d1619e41458729066a00041fb955b1b7e37a46cd803104d6245a034c03300c61c6c393868b0e521c4c0bd933500d2043416140698e521c4c39380330e3605ec99a804700c61a0433c8069021f1bec24487c90b7501a63458679051600cc340868900d254e4244843104161322034c68b0cf20a2c019871b00c6002434083d30f6e1f4c2dc810e808f00cc031859f001218bc32b82ed1cca01a43e487290c661a2c33c828f22be0ce4004862f0cae1b5c0008035008e07fc67d896704fa1efc1f1897b01660ec46bf8dbb1c3a225c16c80890852544a034c03300c61c6c393868b0e5218cc389817b266a01a48af810da75649ec2dd4069801218bc32b87c90e520ce4019800905da011c67d87290e261c9c019871b02f64cd403180090b762d8c120963b2a3d011e004862f065a10d4a94403380660f8401980470dee0f5c6c28dff095a067c67a404780660f84019806300121ca4317810d27564b74aa68047066601a4a6882aa80d3002400083f72f6201a46c28de91c42374c6cd8d13199a0abc044822908da09c400291b2821b00cc031800107ee011c11a810d030605e422a811528464b7408d898d05d216ec654800900020fdc2ed84b90a92110a08ac00107ee018c0198e65008e043422a8179030608d400481151d3e152208ad2471b0a1ca41998de9022a09f2086c235070601a61eb800902f601a4c5187270e5204342928d14806337a46c28dd31b36344c6ab82af011208a4018406980d237d454b8d8480d31ca4bf383350419011e1ee803380c600cc023818302f216e40bf8069026612b465480fb1a2904ce7328a332756002400083f70c66554404a881903fa087c9d289791b0a549411940958002549c6df8de908f20f4c6ff8e21199a0d9c6ab40698222011e019817f0066018c004800107ee1a04344867902f2011c3be85492a7e115488e85bb2f161f4a023c033030628cc3458679051e05e473280630b3e0024319813b012a1294211806912f20cdc36b8047040204642568ca8808f000401a8dbf12ce37a423c9233008e384a034c59f00c600cc0c18e6502f204ec04a84a5084628cc00080352a4e348c6c28dbf188637a423c80690dae0b6c919883d027a4b1c6a588bb198901a62528d23084605e40c1806300121f4c3da81c308c2074c034813283a746cc32441c382f2018c520409580121a0433c86fb066e19e434086fb0d160a3c0049527029636fc6f48c4308f21f4c3da81c3012a04cc07d91d68387002431780451272250449a89cf127904ee004862f0cae1bcc345867903060a3c319915f001218bc32b81790b3e1ca409d89790666259c04a804507c61efc1d880b326e20b645d889352aa628f209dc681001218bc32b86790d16060c147863322be05e419684351a460f4c3df80b30276025409989e906860afc1b58ad304fa070c6b5413b8c66457c1b5813b1ac2089c6ad413b8276089c6d78db71b6a17e413e413b9b16) (q (ReplayFast.packedGroup 6 0x23cc8d592ab11f221e41cc92f124e209841318163005a10ac1dc8b0f0ec607c466896aa88575fdc47991ab2556539425d8c5b083a32020eac1390b5a30a209cc5b70b6a167c09c81d508562edc5fb8435876e173cbbf8161088e1c0c3d24431815e0314a25442b88561f3c2e7806324822ecc62483b727dd075609c85b50b6e167c0ea8bf7088e173c62587cf189e5cd44829259065e16020eac1390b6a1f3c2cf81d517e62fd42e7864e83ab173c031924107320a8458341398b6e314c09c86050b5a16d42f2859f0f9e075220ec6cd26da528c20e92e50a2628fa0eac1d517f22ee46268a0518a2058486b850727fe306c09a94a3188d04e62db8c530c3218142da859f0f9e075409c8c0918161a64bfb88fb11f2221443c92f1077649c40e9826104c65e940b1802d0832301a09cc1d50b3e31341cc92f124e22c3412181572cc604e2215cbf3173a058409944298e6e30ea000c00110a5108e000885687ff0004421401d800200721a3c001068d0266000809887f70004879432380020c8a11ec00104790fe6000921487cf00047ae43e5800242b20e2c00103890f460008af8875b00047da439f80022c6a1c4c0012b450e0e0008e3c86fb00048ee428780020a1a1bcc00110190d9e000907281ff000407f4339800218e219bc00112250c6e000944685fb00043ad42ed8002181a16cc0011c890b5e000873e8587000470542b380025802158c001252d0abe000966685570004939429380025822147c00105610a160008826848300044c5423580025132119c001144d026e000809a8453000490f4227800214e210fc001240508560008692841b000439642018d3260f20ffc24b264507f6353865a83eb1dac96a41f1906e5f8c59a8b2116462c7c91e970f139e0ec41ae82050ec64ba20f5d7d1139d07563988c5083a70c1c8db92372889070e37e97f6827706d47d64115822a04ea0d7c001242e568a0d6c4591ced065e0cf8fce80671ab412b8032827731cc2e68c8e826b1cc4bfb88f910f223ec44286992e0e273c77b97212e1e011411184d5026904e622386990f025fdc86b93a711f504de2e78062826b04fc36041338b9e3b7208bccf32665014e02996c0822b173cc0c411182225b340d0819d1d6504469c690b6821f106c68b4069815a01a429b90491f2d04367a08f5482031d1c3b440f5834614da06bc0d701ea06bc0d181b71d7503d606b81f5203e06ac77240d781ae03d40d6901281eb065c0d08ec081af07d484c40b386d60c1204ad2ff0efd02362d086b48117012410a40898bca0a12039c72b1a8101a60cb810080cb1c744a840638b4a490494386fd088e1c0c17e857c80c31e349c94047a2564bba019c78f23dd00c697f911e80132bbc578400582e622ba001c6a70f510006004800300e201b40308575000a19e438987a1000601940028061006200041fb813728d6505c0b99298800700146d880050006011c0198e4b00c200c448c945b07c236fc6f482c314e9011e0028e4b00060184018800107ee20ba019c0051b62000c0028e4b00c200c4004800107ee1ca431992cd12325074a0b915f2a76240467d8b6316da168c5b0400380c2000c07a80328007011c0028e33000a388c0188009000218bc32b86d7000605c40be8d4f198e02340348e1908da035cad587f910ee018a034c0051bc6002431786570dae1bdcb998db9043e03541be4003800a388c00480010cf218bc686813900d2331c176954d1c3236e4236800317de15ec113856530de2fda034c0051a1a0024317803102e6353c6f1954d1b720f7c11d8dcc80c7000421584de808f001400083f70246011a030c1cf0063002401888591b0a00c40048859009634c4024819919e900c60188005001200041fb806100d2507421e953f00e64e940318d8480e70014034800107ee0184a0e843d08c200c40048001274a15d403181471a2634c40ce893f1c6a540c709406980d201840188005001215249c393a500c636140398e211f6e472c3e492cc80e7000423585f717d901a60028061006200249d28e3300c7002452e406180c200140188001006a19e43178e331b0a38b41578a4d085604f461589dd1c9630740318c33259a24642d2945b00d2488403985cd0a36384c2588e3480d318cc10f81eb03fa366a031c0051b610186002800900020fdc3178657024600241768005006201840888e7280c300c4004800529fe2fb44e6862f0c6235ec7118e19055e04f408880612b6a10d4944851b2a6e0cb46d388250e49018600280011af6388c09e8e1100c21564447886f2b950186018800918620014619800118560fec6bd8e23027a3844a6d846d198e1ccc4f2808b25324bd460e403180c601840188681009e1a2402486090991019600488590065018e44380618f96018c30f806080c70184ba280632a0621346c28e35033a34c2031d5290c1601863e885e50012000438d87270c5e195c03080650c1a018c0f884a90a3615140a084ed1b0a38b410f82af085604f4159406380ca1834023800500020fdc33c9481001218bc32b806280cb011c004862f0cae00142f2800107ee5074aa880650816361471082af08d62fdc5f78bf117e626ac5fa87310e921ae431f88bf11862294475969117f65c3a032c047001218bc32b85e500020fdcaa88d851c42384c157846b07ce) (ReplayFast.packedGroup 6 0x181c48d8a4512c64a6c48292592386056c24c85893081056e517895b120503463e487b9007603449bc89f70b7a282cb9a890913be2214a4589ac81a3007c03880d08263280c3e289fa81a34dcc227879e807f013c02484d121d6272a01dc03b007e1f2c3e88a4e807f1f3c01d861b26f2175c037862d0c7a18bc3e780710dae197c01d85bd2536242444288c30c22182c30285e511ae5c6401f97210cc61a6c34b8a11084a012c09880d109ba21fc42d85a916b642f201fc04f009a012416482c1007e04c414d87cb12c504c6024804b1d72148c797403f8f96287201dd3790c5a18bc3e785bd2536241c43c8909110a230c3a6863d0c22182c2f2804f009a00fc024804b00de01c40ad86d70d32197c2eb89fb0e62235cb87972102621d9c16489b30582057c21389531222117c01d415f8e6221e43a687672e1e1afc3c1853d0a3a0c4c291833f1f7d056e9bc862d0c5e16f494d815b0b7a17542eb8a17141a4a4c92089b082b74de4316862f0d7e056c5e385d50fa228a20add3790baa056c222804f009261044fb415ba6f218b431787cf0b7a4a6c4829259120e1d343c1862b0c221794027804903fa270c4e398410e621a444da890f007e01240258509297e055c2f8815f02c2056c6b7840d09b622044c793df0fb20be49e2896883fb013c024929328323d9449d81fd12b918be3e08a0a8c5b27bc027804d0d9a58f230dc7cb14ad185e48d89628c2724a42ba460993f6153c4e840ef8d2e03ba303c04f009a1b14b1e45f1809e01240258dee8b2b11642ca8175306917ae0c59809031d179e3a393f529c91676a43960716d5161623688fc8b03061c683820c8afb012402793792e0a22d22bdc6b3042a096436445698b8662d22b1c253056115762e0889d1212251c2be455b8272189a2acce711e2e252a2a2c22b0db506967f681a51e3d034e2f980d2818b49d438240b1acda086c85386cf254e097c20d8e091c02049c9f440a1818a02c40504541a4860fea29cc42725c114de216813f0fc9149e18c948324610ef614488dd07790e5e60f85a5187908fe11f8a2c8657258402d8397065514962dd92cd12c1147e2e6867089e713cc5a383a9074a2a1a279cbcb157e0e8c5be42738d4e10ac9ae827289cb061c6e292f089bf012c984432f802a158c6284015844e30d43dc8015175a139426f8c3309e60cbc5b144df844e30d426f8b010d7a1efc61744f3802a2eb41138c35077f0efc90c868709e61962197c227186a0ea428f8c2f0f760cba28fc2272c850cbe61884df16020b2c6f3422789be2c041dc86c3002a2eb44ef82271c0e1f1461894730e8e1ebc484832f154630ac26f8b01048a4b9c00a8bad13be381c60e96410c523fdc5f685b930a632945b1432f844e1f146188015175a137c58083b904ae1ac461594712c89089e00a8bad09ca089c61784df16020ee436189df002a2eb4197859f19e230742e787ad0a27242427cc88518fd0cbe1138c2f186600545d692712f56055c0998c1c844f30cc00a8bad044e167c19797ab0b750cbe00a8bad09be2c041dc964113be33bc60e85cf02425922113c015175a0cbc4ef8015175a33c460e85cf0f4613e45b181870602144c4829259044e2fb49669238844f277c00a8bad19e2137c3c790e10bc6089c22784e92ebe5524c20451389be2c041dc85e72c9113e64ef8015175a33c460e85cf1866137c58084f9259a5fc4b328aa289f3173c26f8b01077200545d68c8911e64f0c272d5f31545137e00a839917590e2e7a786b12b6500562728c35076e00545b1838b09be30bcb3e890925ce59044c98c2b03ce5a4431b8c330e664d5a1c5c5d10b9e0e2a272c4e5002a2d8c279c78b07860dac1e5842309db567405944e58eba00545b183c30cb25bd422b899289bf590c3e69647002a2d8c61887471326079c26f8b01076a5ddc48492e72d2230aa26fc01516c6591c059836b05fe30c43a38731078209a455183b700060e9c21586bf11f25de4616438b98220bb460e401585ee590400a8c330f721f143e48c35186230bc1db87352f9a53945518909120a1ac497391c318562724a38863704860c5c1c5401589be5904a3188f32356139461a83b700291396b20979b16025d9426fc2f70622590460e816109be30cc99f83a528c65e6c3f0889911f62c041238c3511861eec55187bf18621f5cbd18585185d137e60e816105ee1ee43e287c9186a30c46179473076e1d1cbe6965115462c04358825328e230aa00ad269185a00549628c1089ab12d425dc7b917f112d625a87cb17d912d65f487c5096a1f245f944b597ea153c2e28ca117dd12a6422804f0c59129e3a3898529c912962e483b7074a32744b288f3120a46ea251c5a3103d11e61b58269016511ce31488c488db227c3ef888d2a124ea42fe44559be61ed4713444386d621aa215c6a70f2d02de273867f0b6a5b64a4080b70dd10d2612c9284807b3b4401e4347868e0d2220ec73127ed03d639b8c38815b1c5c1a94069815a03d4034421f8d5a087a0f8c1570f4907ae51f91b1005907561188a83074a29ba01ccbab15fe00e45b041398f8216dc2d68139184e04e42d68c2303aa04e430c86050b5a1f3c2cf88332fee23cc8d588f910f223ec46186bb255607c421583b1076e2f245dd8763083a2ec40f5872b251907c62cf88332fee))) (q (ReplayFast.packedGroup 6 0xde60a3837889cb1b0cc4e44dfa14e5a5c20c82c089bb181430c861d0c2a126226dc2c9307d006600c8580894300642bd44998032156a058c0190161123e00c84e4869300641a441eb803207aa09cc019027100ce00c803288ef0064861445f803221f222ec0190ca5109e00c86ee8813006420440078032001a206c01909fd101600c901687a300641e84073803201ca1f3c0192d45018600c806087430064656416d803205b21b2c0191b450cfe00c89f88657006450f43238032140217cc01908b90b6600c82d885d3006470342c380320b0a16ac019091d0b0600c8e00853f00646fd429b80323712113c0191b21087e00c8d8e83fb006427b41e9803234e20afc0191a41056e00c8d1e826300646834111803233c2075c01919dd023600c8ce6810f00641d040718032337a037c01924ad01b600c8cd080d70064661404f80320ba2026c0191495012e00c8a3e8093006451c403f803223ba016c019005900ee00c8086803f17d42f98ede803b00748ba85f922dd00762f784768037067476c401980760074027806d003600642788a4e803301b400c801d039e00fc0268049009601ac09882bd0dd6266c16e8157076e24ec46492af121a007a035c3c10031007e01f806b0e9e007c3d5406d80320124026803b099600fc00f806b0e9e01bc34c8055059201b2037c03f00d61d3c00f803b099601c402a82c900dd01c600c804f0d36250c9d889ca80df0064026804900db0f0415e40558d764d0a00dc399003300fc00f801d0076139c03680190036018c4d6401b80360064036801d0076139c278806b007e25744e183b90b4a232a00dc01d039e00ec024804b0c1a204200cc06d00de1a6401d84cb007e1aec00f806b0e9e4a1c48488850dba007400c980312aa0b2caf9892c803300ec00e81cf00360064024804b00aa05bc30687ee80ab0074026804b256e1cac38e805507a60d5a037c01d007613c44fb406d9406013e3e5801c803f00fc2e7803f0ba216f400e81cf009e01240258a0d0b5a35543e5815a803b005400e803b003e1f3445a401f807613a401f801f00d6171400e81fd099627bc4fb929b0d322424442984a803f0be400ec04f007e00ec26580150c120074035874f0b8a275c4fd8509003e51ac3e489f71942279a035c04f13a1007e93c85fa803b013c4e8803f0e9e01b42de804f002a182401d84cb003a007c16a88b50bf60a6c45386c323561eac1d88131129d007e01f87a3003a00ec27487d2803b00ec03684ab0f1a01ac00f80710f9216cc28284050d5e5da46f0891b003901b602780150c1201b401d8779007e012402585c90222400c79683d9036245d2027c06d009e012c038806f0a86057c309815f01d6023451d804f009601bc2a1854d007e00ec2658a2f0b8207a40fe8a4528d619ea0f4c15f009e012c03796f30a85057e14f803a81d700ec14f804f009601bc2a1806d00e2184c0758227007d03ae3c8804f009601bc2a1854d007e00ec265806b009a012403885c901d6141422792670992479c35b815f0e9a51ac14d415f807e172401d84cb188228944ac85a307723a02075c03f0b921e44027804b00de150c2a6803b09960134933929301d617ec8e6803f0076132c94d8a252e062702037c06f07b2057a046c03b00d601c4160406f8bae01bc046895726e502362eb821f00de023400c97c5003605bc01f87a3009607a210fc03b09d201be2eb803b094222d404680190036176c0b7878f0f9203aca1e806d00d60124025806f00e20cac1f3408d80760a7c024804b0dd617c42de851b0076176c25084ab067e1e440468765064651ac4b0848109123ab41eb83d3136e3af4415818510ea08ac8d4884f06220d92046c7910092012c37583b1007e1e8c01d87d309d2023407587470e6204848da86650d4e1a944dd89b5123e4a7c10f898e867f176c17c803f0f4601b4027804b00e215d449b832325264dcc3e943238076012402588b50f92149217cc7c514050b064ab87c926e6141214fc61f0c1a137a14dd1e30f4d07f6366804f009a4f2a0adc59f0076139c501815b117a274201fca0b009e006c00c8049009600fc3e087bf0afa26bc3da816f0dd6057e1ef92fe82b716944d6403f8eba0f2401f40d1848a18d2046ca2b138e490494d87ab0e8a290a01fc3071f6500ee01f803b26f2013c024804b02b603440af81fd0f6a1ecc3dd8c31053628ac2f084c31432113c4e384d1011a07042ac429b809e01244d741fd941600ec01f879101a21f4c9bc815b02be16f40fe829b2cfa0a841db891b12910a6e14d859f09310a6e48287dd26ea279a0fec04b069507c61d28b6a82bf31243dd804f00924cb45298a370932004c4cd88ad094a28a44c185870645056e01f803b26f203443c887650fa61ecc39885bd009e01242ef85e10986113c075815b2fee23f43ef815f137628849888a0e82bf5bb40af89c10cc22fa20afc4d11dee3374509415b938628a49888a168263013402497c881a300fc01d87bf0f22013c02484991e6a610201fc03b26f204c4068803f02b6057c52f87470776012452a8a5f0b7a12642cf8963077201ac0278049308225d42228459073a07c4517415f8f7e00fe51d876500da01ac026804900de01c452787d30f6a1ecc6ba803f1e5243dc8b8829f0c2d056e4d187bf147616f4027804914be) (q (ReplayFast.packedGroup 6 0xbdc3a385c90f5624148e197d90486092c1588b06843f087caf98bb2843f087c2dc80d912be49fa10fc7c51892170c358856516d21ee462687472be62ecc0b0895f05ee0364b2893b1160d0486072838281b3087c5fc83c3043e2fe4574821f17f201ac28d829517ee1a6409080150f762fd406c874b04ae2e7413d841c84af0a545fb821f17f2146c035869904ae2bb4bcd852516a5048610f8120852b087c25d4257852a095c5f44295843e611c5fc4257843e2fe43dc821f17f21eec5fa8bf700d61a643a5851b078a1f0400a80d9083a167c95a92cc843f095c576821f17ea0a549da8b9d078201ac1db94e51212230c05982fd040a086cb8c8bf085fb0dacb7a83510ec6567214ac25715da0a541cc8b9c852b2d4c10f8bf50e8e095c576806b0d760f6c1db8bf72f9a2a4c12986b128e22fba10fc7c517ee0a543e7801504f62e7410f84a516a5087e3e28bf7052a1f3c1bf898d04f62e7496680150b3e01ac34c825715da1aec2e483b700061eb4549890905ba087c9738bef02be1cdc17e872b0a2a164475881f7086200b217ed3a12cf50a563e787c517ee0a545f8874d05fa1cdc5f742fd802a2fdcc52806a85570edc0014295802a1f145fb825715da01ac5f78737196e49d45f44287882615b212bc28705fe0dac14a8b9d04960ed403586d722fe079c1558bf70f8a2fd43a3825729c90aae1b5806b0d761e0c34c800315262fbc314969130de22c42cf91ab24be1eb422285bd0af2057c01c4295850e0a540d7428787722d4c0358287173a0aac5fa87c506062fda155c06b16a60ee41438b9d0dae1d1ca72873510ca152c484831725ce2fbcb308636850f01acaf98a930d3a0b2c41c8e57040a1d1c4668bf484e70ee472b425797de59844c2406b97e61f2403541218f822fe2035cbf30fa200ce5f987cd002a2fdc090827317f200cc5ce84a5115a095a019c01500d62fc45fb8bf5024209cc5fc85c9253624143ee87310e922fcc1438039259a4f1c9e7815700662a4a143c73117e6143c14382ab15250a1e8e093cf19a62d4a139c7bf17e5048600a8bf517e62fa4143873100d614f45f8406b97e601ac13987bf17f22d4c17e8aed02422fba17ec7c917ee12941e38b9c82431efc5fc87cd17ea2d4c3e485c907721b0c2f2874717ee0f6c34f8121173a09ee2cf8111259901ae5f9806b0f922fda035c27b00d62e7417e8bf905da00e4456827285fb01ac5ce818704f61d7c5f787bd05fe00543c882fd05ae141c01c92cd02c261ec2e1949080d709ec5f787cd17ea01ac143c7bf17f101ae3af818706020b5c01c806b0d3e1d1c2e79219076226143d5427b97d21efc5fc85d10f9a2fd413d878d0e961b149c0836b077e145c28a8b9d076e1eac48291c30fba4d34549899305d60d24bd9821f050d09ee5f480390f9a2fd439887bf17f252cc139c7d10029095e5a9824185da00e2118d77f0e160edc9db40e1874e091c1394039827230a43dd80e1184e04e461482570786089c5d58c25106600e455083a7085623e443c95a7046100e60708c27027230a43df8c2304ae140434c875d0786089c13d80390166264c1e5824109fe046cabc84570f6d09ee3df827b1845095e09c87c1185104e6070822717560fa409c825681c31ee461480e107d71f2c00a40e18f92308c3e28c25183e1a5c399822717561e1c4ea87470a862d8417b85591212241c973888510f2247486f8637291660f4c1183eb03da136426b855701c1156e34b85428ab3089cbeb8baa8a871ccc35d874705fe264c4c281e72e6a44042f686428a0b1f4426e4227844e307c3e28c250d460e6457f85050a86308c1dc966e8a871f241134505844e14143e48c228a0b0e6457f82cb0a85089eaf98c2707322bfc55082271846110c5b0965d183d110e1cc81af830e1e3c97892710776123c4cf8261035e110a113cc271542089c61288330f1e14141d48b61030e49c41dd848f133e06bc2334505885623cc8d5839915fe1efc65f8c28844f1f346138c230f9e14146118227184d150eaf98aa08a7b17142b093ed25350efe1dd848f06d602ccace94cc844f089c1df8c288a4b13b41e544ff8eba5bd2113c791044e2a849da8aff0a2613fa282c79116c21ce43dd8c2909fe24143ee91c12fee2a84280c59f0d321e043c892cd0d6602e4af993b117562bfc1f4824b0d7a30a428087bb184a0e1c60f45018996127a1c3cda128fe11ca13dd8470d3220cc612879511f221e4118c0150ac2303a09cc1cf0fa2308c3e78c250e8e1f2c6138731078209ec3b3854d02720f043e88c230f96309c3e78c250e6209ec3a386990d760e1c2808c212f461d8410d8aa12dea08c421594e311f616f4442972e84f71a6447588e5110a1f7402c95db059209ec5b045018e621a64bd288cf23565f5a12bcc2715fe0ed43e887cf18463094419869929ca25b44848b6125ce264c0f38637183d089e9c28c29184e307c34f873704ae13fc484890525ce1f749ba859f259a02e411388b3263a1a1227fc01507d217241508bab25364d1a1f4cc27002a13fc1f48c1e89ff309c00a84a516c20e9c55084ff1212241497387dd184e0dac4c993bf131a079c60f87370d3e4dd431d859f259a0fdc05c80492d0113fe1d38aa10b92139494d8aff2f4630821f4cc9d07d113de2eb80c489e31a1c33f80e50135) (ReplayFast.packedGroup 6 0x4a44996984107aa14cc296836708b600642f544f18f9213c40a68183009a10e4bac44f18f9a1f442a481791d3d13ae3559756803b007484a96952131137e184820c8127024c2e785d11561024e56085cd156d007e00f8092870b091c1d385c302c20e142518391113e1c0447e87d489ab05842e193f309770e14479924f094508c68d2890523862f6444f82308943132c8df41bd817a06f2242d59d27ca061201fc587007d115e3a386bb23be48fa04dc6c70135112e28a83f4889303cc788442b817210aa197c32f0609111639184a0887f1a3c2784395878a493206ac0d507290f3e3c383ce80c3061c03043398ee60ce221dd06903090ffe1ff87ee882b0b9420a42e985d2089a218d4cb0732208a20ac415213d10ae3598049014a4da2211c41d25922d4220ec3b707722b8a1fec3b717690fde3719128815b1c3c05643eb81720a24744921b086e013a140c99306d60a02090c4af024108e622082391c75077e0ef8644850b0a140b743e9ab3a095ca6843db887e13ac01d43cb8072169462243c78472586a19ac43d0c424c62074c485086e03a4b1b432f887645fc2a082390eae50ca18fd57718cd0a2e156961e847b114c3c693832d0a0d2411e42618ec20c2c10641ef863e236463f41c391f624240e1928683db515412f84de827b1e3c149826304c201b427486ab286a105c29f92912eb200b40c1817b0ed904d60ba9270814f15dc09a813d17722dbc13c80a703da4ec458641ed874a0bdc1d9939b283230d209ecb6f2be615dc1138c53155e0ea40f7873b2d2221b447c855e826b0e2c62940a7814e2fe2055c5cd2219029e145869716de1cec2bb838b18a616940538c470156306c35c8a050dae5fdc47d888524a61b6461a81350996175c0e7832f093102ae0558c52814f15dc1c58c53014e306c055c73b30e1029e2bb838b18a628145048335014e13dc61a40a78b4a288c223873b09a202acbfb986f2e064e64b7f83fd11f607b445488d110f617fc331905f13da04f4053433589ee0cd2145cb6f189a03641e38c530b4a288c557828b074a2ee48e49676851716945118aaf05d61ab4350873b0f3a23ec47992e723ca5a440f3967705162ee412182f727b10f1e2bb838b844e01c413c401f803e3c942fb8ee084e70d44122d21706a5089e3e580710d460f1c00a8273044e091406c838b088e157413ac8852915091635187c5002a170434b86bb2c0e1abc9b985b90e2e4dac12291f1124e24241fb888530fe1b62122c0150d2e1aec3c18aab16d62c240f79895048a0b2c48492c325ce20d44428449089646f413a88630db909ce11383c70f9601c41e580d926e61c5c9b58b0300e22a9416586a30f8a30ec3a392f304e50f2e3e286a3002a1aec1c584470aba221461d8aa5307e3bd4165815725022c0a1e3c3eb0d46089c03887c5078e03643e48c4915521d1c1cc86a9088e1704a028b070f4e196c482870724b260521e3c6a3044e170403887c52c0e4dcc3e48717187231245548b6926d61d1ca0287a712124b9c65243c58e6a1ccc5b2439d84c6059c1ce43bfafbe0edca03438b8b4200521c3c99f0075087e5d885e1018906e60dc84e4814716bc05191cb0f8a16bcbbe91d308be1c3c38b83df029e0d52051c7c50b5e472c1ec845e80e30e1cb0380710d6215941df80a3030602bc3c4836b09aa1d8c12b806d004a0b741eb96f5084603141484071843e0e1c35885650f72028c0bc84fd0b3e5e3c1c587c507d64a5426880708717087c35d87830d361ac41c385650146060c05785b70b3e5e3c3c48039002a111c26893490aba221436e82c90716009412192c30606304a057c2552d9d028e059838680e300e45dc8c510f0a111c0514025804a00840578070877f0e1c72083870d6215940fc818305ce0a221dac25908b608521c3d5f300b90cd62e1801480bb01743dc8335043e1ac401c8bb90b661f141f58c51187e0e1c2b18b0c870f1a5c3c386bd04960e1c06c84d10db2234c8e588790c1e306a1c3c69701724e0c2658386866b1ee402e857717720cd406c85b907690cd63e28c51043e1ac41f58785088e13442d08c3f01471a6c19a8b0d05ba606c40a81e70146618a1dac6b100ea02e49bf87170e1e0e0c1ef83d907c2593c1a94383adbe062a19ac6bd049611ca02ec7c5066a2ed419a8b6b00ba1f2c01c821f002a170417b83b702c24ac459b89053052470c06c93af27622c2202ec5b323d61cf438b87150e1e1e8c3e5805d043e0cd42d991eb0e7a0fac61d83b5176a17242688697076e12ca19ac21f0eca1d1c19a83830f960fac1a28909110a522c06c83bf2f8a60921dfc5b30f46087cbf493832f8a16f4265845f038257b21dad1cb09690e0e10f833507d60d1448492e7110a437ca4583f72d0a03621a2c5c92e690cd601c833507d61ccc10f86970d7647c42e08909124e4b9c44283f70c6e522c0f380d90b7248aa19ac039043e1aec1f591f11212241444291c329162ebc5b280d905ee60aa10fc21f07d50c0e0368256846f08b411b42c5858a0a241168350860316f462a87630ea50a46906909f05210ac617f81872b3a0e241a28334852b178c29f9840843f1f2410f427b86da07e48bf42578ec6071202ed37b02ca472c22f91a700b9087e10f86b10f8a312401c82e923d616ccbc787b917661c545b48c4d076e))))) (q (q (q (ReplayFast.packedGroup 6 0xd4a2d4605806a502a2ffc035261917d601a8a008be300d459245ef806a2b7a2f6c035162d171601a8ace8b7700d45f145b9806a31e22dbc035178516ce01a8b4e8b5f00d44d045a9806a26722cec0351919161601a8bca8b0300d462e457d806a320a2bdc03518a515e601a8b0a8aeb00d45c24569806a324a2b2c03517a5158e01a8c648abf00d4651455d806a2cea2adc0351655156601a8b3e8aaf00d46364555806a2e6a2a9c03516e9152e01a8b7c8a8700d453e4541806a16ea29ec035174d147e01a8a6689eb00d455f44e3806a2ad2248c035158911e601a8a8e88df00d456643ff806a31f21d6c03516610e1e01a8bda86df00d4627432f806a30f2170c03518950a3e01a8c4484ff00d460c4277806a2db211fc035155907de01a8bb6835300d44fe4145806a1d0a07dcf4d1eee17e47ba40e7a2b245842378e7e81bb41fc2fc914a81af42bc2c58276817f035c03480bf030a03ec0a0959d018a03741f180e301ce5e9c17e822f2ae9039e15682fd023902fe8238d3501ae01a4aa492d101be06a41058145031203ec0a0959d017e039c1708c7b051e1044aa34145806a113c282848909220eb425f828307c61bec0a2823e8353094c16e82bd02ef0d0c1f140dd828a0dac914818480cf0374439884109c6019c16d414982fa0f84bd9403f83ee13b41b5847910d60f6423c82eb06d602cc3df87cd02ee5ecc71b868f04fe06a41978497007e052436f8006807f00d412c868f03ee07e40bc85bb007e4e043fe427f83f213d4277838682ef11e405984ed0f7e1ab413f81772a920ffa1a0c3412b3a0c120a4c14906dd13c6184971c863b0c747b0425d8f2e23cc8d592ab11f6221436982a125360ec458a825d18d513960a5818e89bf168c2e387310e96153c2c297f684e31d2c2a7846c84db09b41388e6b04d6398a138c27104de4312136d0d5221609b473e44b582fe05c42cd44a18dca40aa24cc6bb09421b62053c0a71719034635480d0872b051c1ca448b8b4605842e1856911e65fdc37f8701273a15fa23dc783235619a4386447382d2164426f8264832f065c7d68ed5036241d201ac7cb00690ff62848b5e872b1d5c1c443919cea39ec89b438b8b9e00e21a2c39925e249c491b94cb0d22098c0b184f1005a105c26442fb87aa00b214fc74b053d0ba61b582ff0ec20f04b4e429f8e6a0bdc28f41098e560c24084829e85bf00b40368d5e85af3f3c83a819d22650aee3cc879b0dfe1c0433382fb07210ade3b182d684f7493c28480ab0cde1c320fec6bd26cd072e13d81cb0d6602e40fe80af07cd065e7748199032d039eaa482a905be039a147c48b08f602e414782f285274cec0c54227806a1f4a09cc08f05760adc1cf40e78526082a051c52f04ad01c63e8849880bb05d47a240558dae126201ac2e900e200d45a180350f9204e201ac227002a00d403887c91132017411385c100aa1f141c5894512124b9c35d839507fa4bcc4f9941301ce18da01ac7c9007201c402e8055044e005401a81390146527c55440a3802a089c3d18055068a2424442948b0146036209cc07100ba089c00a85c9176601541138747250e24249738baf194a2a0a01ac07100ba2d0c0388055044e00542e483b702724bcc5b286bb27de24244428ca11392517449385550a8a136401a896f21c504e65b48071802a089c02a87892c0e01c4239813904ae141c01c8945120a4964c0a80d88273089c02a855b00e2581c25a81390642304a239c0712c0e1f241138015176600e44af80d880e301c44c9836b060a089c3d187c505da16cc907845f07b20bf2113c071044e1ee45594401954a029c56042278f921ee462687cb0f921ee411386a30f8a01c400a853d0aee10042688c47088e1e1434d8bb9155e30fc12384730d6e139229ec2270f8a1f2c00a805500e21f240c387b9187e00e439985b30f4219dc2728c4724a6234c43c85612396306a272c36b0aa645fa200c69b0c561ae49298bb9155e00e44688787048e10021fecaa507462d921c5cbb316d20e8c5544227844e1ee406c96070715089e3dc87cb0b66089c05191cb17d1089e2d980710f8a146c11385650cfa117c1ec95eb08cd089e0388ab280ab1ee43e28c510f8a01c455582270b66472c174853d0f8a1f2462487cb18620ff425a85c90d3a01541658b0880ab134435d983f00aa233c3a786232356139458a453d87fa0e641e082670f8a1f2462486bb044e1f2c61887890a7a17241df8b6b133e119c158c2ed056114f634e8267174a13442e4948b0966234c43696c716990ff611387cb0f72028a113c5410a7a089c3e283fc8a831f143dc8c508a7b1ee43e28c51044e14f409c80710f8a1f2462487cb18621704b3e8541120a470c3e28bb50b3a03622a0c7c5155514f63e287c918921f2c618869b09a204e42e084b28a67046c01d42c38f1e0b0c131802c86db0db43f9436f829a001a1b6c36d06de00ea296c8f9120e4d9228bc3092f7d14060db81b51d690afe8bc81b31e350af615e92d1057d0c7686e90d1063a44b227fc16b05a9035601780d489fb05e400342258456089487644f1812e5e4c8d8802c80a75b046658e95033a014a0a5c14b2ddd125e355849688b753f43f88a5b18190cfe2d28038803313c43e8814d009a10e4177833f05e2392417587cd07c2152437386f10982) (q (ReplayFast.packedGroup 6 0x14a009c11102d6004c16a4121829a3922086c6d71fdd039612e8b6a81c7185c5b5405180a21b5417940c582f65d5c2a0407d9c863eaa033c3491d8d00de2438120805f1b5c113401d803a37f43c6878f1a6a621c086401d803a02fc82380972a924ee407195f301ca01f403f94cb07c646e40e98443246e0ddc33f93311cd2058c016841907de00dc32e86fb22fa08a47438a6307722a7200ec0bf267601ec03f95492c3e5e4c8588151040604347f591151d0a42648b7802f025e09bc1f1837700ce6214b77818f0b5a4e1c00e801480cf411c07e80c5031e141411485730dae00740e380671035031618580270ec603142c7410d8406411cb0f954907c60dac1bb841d03ba0a24086802729e50436bc9961f2a922374144933b00f6025cc4296ef031e16b41149387002a5ecc0ed81eb296e387a017d467267601f403f961f2f26025caa491151d0a45bc017810d310a0bb49f5801d002a16b4313410da1323fac0978187062200a407e810b04c20b640868891083e271487a91690446201a101cfe122a2066c8454151aa920544b0f933b310e01ec242850f07c60c6c1bb814482a30544aa4818505fa53420a8d54906860544b0f83e282a30d0c0c2959d055a0f8a08bc6d70451041604b8103299607ac9f2807b07324cea044d67d27de3122004c0090112116c1dc826c802f073c0a8856d08d60f640e681cf07be10f421c84330a92005c0b98175029e3d9c3b7810518ce164c0b4844b0a3104160828e8701b1041662a84590649005e0a881cf039a10f42a48433088211ac1ec83df0ede1dcc00b8181020a4d6c08b85490ede080c18f872b06a9080e219843d2e62551c62a8609069906b634693e12db5045e1ca868327c20d62082c1cf0a920f7c1ec876f010a104c0828850802f0f6421e81cf08d606b408b818d038215341ef83e1088210e42a487cd002e161c2c493030ede1e342098379010a21442348518835b0f7c1ec81cf0a9207042a683e1022e11ac220843d08721f3400b878d06f21dbc2198085082606b44284017831a02146338c550a820e8401b927b1182080c73491670802005c13e446b839e1eec2a4417f88d605fa238c4e3150a0e945384225a20e3da47e59111044a1122187c5bd09fe3152186c5c916210786186830e83bb107430840178b92181c27985fd0b8222a41db81dd03c21f7400b8a6a85370a6c8dc4089811213e4248446b925611c42358e468b8317048604635898e0052319c095037e107a30dd3bf06c90a4eaa4829289fb05c427e45d78392073401d42bf857e3fa227cc4f90c350236046937a8b2f1a942d388f489f302242d28ab8895313bcc3b449d8d6602e41c1c0750705123e9fc803885631e344cf82b089130614244818886fb05ac2a0428d831e0df40c2422384460a32156c0e3055a08bc0629574807f00fc4c9445192ca24141d2866d255246ea1edc6d7043908a6282822683df412c7e081991dd906be0f78229035d09761d483a30b7508a66288229182e17441b793552cca2dac2218bb484530dbc9aa825d04522daa12ec48f176908a622891c0835f07bc34e86d7167a157435d822915c60eec0d797ab16d62c8c1d487390b9e089c12e83c98bae0d12114c1ef167a0f242ae41ef8dae0f0c3e08c310eba07bc2ae922d16d60ea481188f3249e479410e8ae309465e0c59141ef8eba0f0c3c586d703de0f6c0c3836b2bc602cc114814123ad0f6e5b583a307520f6a0f7c1ef16d60dbc811845189f223ea0f7c1ef03ce264a1edc21d0b750f2635d82aa875f0edc9a843858f7e087219bc5c915750c3e395830f08a200b210ec39907920c1c9be87bb24e248dca1694cb02c60e1419b83dd262e3bac5b987752baa08bc9a7821c870b1eec93881630792532c91b942d060e1d7425c933b070a01fc9a7858e866f1eec978927102c60f243e09237285a5eac3c583af02ea0f8c1b9837507b6051419b43db8792532c91b83070eba0d6c2c783db0a810ebe24e830725e248dc1e494cb24e2058c3ae835b0b1e2dcc1b9837507b60f7c131802d0d22110c9be958109860ebcb77818e87b7098c01686912b02130c1ed84a88a7b051414d449da4e2058c1e4849d06ea475a24ed27102c60f2424e429d9eb20a741fb449d87c6050c8eb4493a86a01fc03e83f3049e08721c2c3c9267601ec8eb43358b4600e205ac0b52695049e2e085a3197100860148021024e146208bc1cd022d05fe7fd8a1b1fe1045e0e785490f7605f40bf9155066a15243bb87cd2b3a05f40b8817f07b245547db81170e56577208bc31f0b2e315474391a108b645f408b83b709262e845cf85a30a790cd619a849c8367168c1c2401b8366006a318d8910071106e20d8ff286b35aa41c480290d1a62320d5d15509f906960208358822f045c0d28ecf034e3ae20d2c1b103563e9208bc1a52075008e0118027022d04562ea9402806b00d408a43cb806a0f2a21dc035087500ce01a80328c5f00d4a29462d806a3cd21cbc035072d13ce01a84f2898f00d426344e1806a1382044c0350111077601a81dc8c5300d492841e1806a0782311c03515a5188601a86e0850700d4141427d806a09f230ec03528dd186e01a92c0801300d4004445b806a116a30cc0352879185e01a90ca8c2700d48bb4611806a4b6a307c0352ce5182601a92cc8c0f) (ReplayFast.packedGroup 6 0x41f181350eca043c00083e3039205b41c28ad50c3a0e7418e927102ae0c1c9be920f048a05520b6d6ef2fca04720aac61d299610c41aa8237274a1d1418e830102a903be0b681ab01de0eb458e806315e506ae2ae8b23165e4e6457b416d8ab22c9c57d9399166505562f78ae115ae2b6c9e3414186ee5eac0aa87cf0f9a04ac00187bb0c3a49c40ab817502e2050418e9669241e23320aac3e30f9a0e74a65878f060e4df41cd91b7262e3bac0b186870d2223341a594ef1df204a424982de828317bc5708edd15ad04ae095814102aa056e2e4801482ab173cb8b803882830874586412b843a050458c85c7165a04acc018b268257173c09541418716600c186413d889e139c48a96e32a92131436691e12d7104ae2e68b18821f087411340d381a63e82085c3fd0afd034e069805e8213269c40e403d807a066c0cf82991d4503d60b881aa81af168c26a40cb85fe0db2062c3b70461006e0da801a81531a6c0fe409f8a22106a04cc10900e501ae38b834680c3043c09440338b160182001c033189a08740198c4d1766000c170806b0b461f0400a406b8006058403582e1057623cc92791e526be0e3425183b10f82569c631406b81321f04170809f074e000c0b080151552170c054806b273230e2054c0030b860b842d193b118722c1cc5b987a813f026410e8bb281333134019c00305c202645d988ad0066005204cc0030b9e0b8422195f307322da45549665160d00ce3e78c490e8e000c2e782e111320edc4b98451074e01ac5b48aa90b6a004e1b580988007000c01c82e10a1e0bb45b497ab176600ccbe0806b0d4a004c1e183c1189a25b4583403385c2174c2ee8015094a3132009d7ab17660bb45b4850f2f8201acbc082e10d4a0e9417b873900261d8c9cb4013875e3132001c03905c2004c3e78c490f82000cbd58c15189a2c1c5d983b70ba24fbc2288b6905fe0ba462089871871000e3e082e10f9e312460a8c4d07721d2c2e89777120a470c0018bb3088657cc5b496651551000e3e08c4d0772598c1708a4900062da430d8aa880270054170803316d2527462684a500262eca019cc15088614945d985c705c231341db874f0f56264c484890503ce4b9c3ee9197155203d461c93210d3e18ecc478032813753643134099931a072a04ac3bb07910136284874b079d012e2df85090e960d6c1a9811f06ba14aca08886680430af41de401f803e074c789819f22a1007e83f8ed7036e422a000c001004205e400f85b10fa21efc1eb83e10096178c05f404b8096000401081830f9a1f4400a86e70df2007c35582e5009a0acc27587190e4602a48cc8546809b012c000802102f20f5c1f086ea809700841eb959d29a205044c982fd082a0132010c01f000216c43e886e70f7e1aac17282f107ae0f84010878f2996056c9dc821504c6012c0c2839b091a0784980813d0bc5012e010878f0dce007c35583d72996056c10a826300020b9417893b90df205ec0b18497005a0fbcc204021803e00042d887d1002a1b9c37c87bf0d560b941eb83e10042587c02583d10d1a0a54054404b85ca007c00085b107c20f5c17787cd0f7e0f7437c86e70fa20084b0f86ab05e24c0431684c3018a14c40aa842e804316c40c2954908fe5d8c14a86ea8033040c085812b06a2140c44840018f9a1f4400a86f907ba1efc00f86ab05ca0bc41eb83e108be60140638001297a17a400c81890ec600840b7853d25e1000617282f1003e1aac37c9805018e1efc3e683e10fa2117c37383dd07ae0004227849f02460a54a5680948003007c35586f9300a1efc3e683e10fa2117c37383dd05d60b941eb945f02220004153826503c602b415b401f803e0f5c02594cb0f1e1be417582e505e20f849dc80990dce1bc41b3818b02c60b0c20b84768133012c1eb801f0fa215042ed816c803f012c3e687d1003e1e8c1f097ab00b5012e37c87cd0fa2005400f87a305d60b9417883d707c2012ca1f961f0132186421d845f0032032c85786230ec6061c23382ed013e0a5204cc2e50096587c37c87d1002a0bac1f080991a8600642f44099a57a1502025c3d707c202fc37c87d1002a0bac17883e10096150430486c71a86071c0c580190de2076a025c7d105d60b9417883d707c21e3437386f105660d9c21d818b0b0e0fa4375401f803e012c3c685bd05ca0bc436386f90de2026ca69404b803e16f4025405b8a82117a025c7d105d60b9417883e1002a15046a186f90de202a42f4809b0031007e04c87d10df2035c1f082eb0a82350c1eb87bf002a188417282ef05e2071c00c80cb003e0dec025805a83b707cc1b340d7a38e1bc417882e50f1a026c37383d70f7e005431083e101ae0854000858d11d1035e0b4816b0de20bac37382f10f1a0d9c37a86f907ba00543df82e507c224bc30880d7003205448b341c785d60f8410581c681331f4417287cd07ae0f8400a85490f7e117ca5b85410f1a1be40ed86190132015a0edc01d257901de00a942f0c6a0e9c25b404b8096104425485db03b9012e08186c7009601dc2ed853f298e0cc423b932d03b5077636384ef129a4cb44ba92f107a1012e363810300ee531c19884c5257a4f8c02581dba9960f420e9c1a32f9d071e10b818a81cb3d7c2fb831c814f029c5bf40e381ca038a0a8c5eb0b6210ea097d6c50632))) (q (ReplayFast.packedGroup 6 0x1841f0817304da29ba004c78f07620e6400495f3060e532c93892f1246e098c00c834b119a01863ab8377020601f4077812500da01841274019a5e2098c348923724e20ec4a658307001200641cc838500f601c400d811506ea0dccbd581630bc600b420b809f098600bc113407180fe0ec4a6592f104c649c4081802d07de01c203fc3b107320024af9927100fa532c08192f104c60bea03ec08b284a01f2038d2f100f601c4b0e407d80020f8a038c3b129964bc41319271020600b403d8691246e57cc0048019070a1e3c03897ab0bc6105c26183d501d20fa40c7848106f901ee978867f246e49c41d8800900320e641c2878f05664cecbc983e304d201fc03d815500fa040c08283432baa58f4196407da5e219fc91b83990f1e0acc004801907620e1413492712f26055499d80c9299657cc221803d04c60c1c03e97ab02c6178c0169387013d01f6aa483b1003a06dc0d181b503be446c03e8fa71f52088416d8695080501c6043853b0bc500f60fd963507c5002622195f324e205cc1cc94c3060e0f7c1f0801907620e14bd581c902c605d401e8071005e09cca6782a7068a00248d382be80e300f40e4927107620bac1a5403d8762532c978826324e2058c01681cd2f56110c0b895f302e60e64a6183df07c200641c285e3082e0f5414d89750a0602b421b8c57045a00f40a083b90802281c14e80a6807b0724bd5838500320ec4a6592f104c649c40b1802d0bc60f540e68399082e25d421b83df053602b497b850318ae04d4116872f02ea110c0b895f302e60f840958009063a2dac08783b9172629fc5bf855516ba4fe406888fa8033073c0b6803d07320ec405f801900e25e4c00d95f3012a022a00cc3b1007a02fc1cc80ed053e0f8c1d8803d00360e6405f829f02da0064a65801d2d5a068c0da80891f520a6488d40ed8f9e0ec401e80bf2b1614bc0a28232803305b41d894cb003200f41cc838507be0f74af980bf02ce03b400d942502060d0c91b8e0881db0ec405f801f003a5e4c0d181b501121b3427b81051f560b2c0494019839e0ec400c83072e7500661d8816d2be60e641f18231048a0abc01e82131df249c4086801901da110c16f862681df5cdc1f1403d812a00f204fc763013e163a01ec3b129960e749388163005a4bc4348923702da0abc22195f30c1a073c1cc808b022a00f420c84c3016f5524272403d839e0ec41cc816d0f9e57cc938808b022a0dcc1ee8385055e04449788157088616f4bd6814b0762063caa480b70bb200f407741158762532c1cc884b07c5022ea1293e5048a0f8a032c37707c5014e22796e31ef101464998e87033a05fa00fc5d508b21f3cb86816d300616b41b292b7160a0594b43872b0e3a1f0402981cf01165674a12958b02520194b9585170166045403d91ad043204f499d841f03ba13241f18051003e067c0028b6b08462dbc5b280d908ae45ea0cfc19f0342068c78f419fa2fa067c16a84228117073c02992b70baa16b4b43970d02ca1164582801b0e3a1cac03283552bc6022c2724053a56e1c7439585d50b5a5c340b28459160a0d943e7816d039e0f5c1e983c1064a014cace8129031e552414a8f3b0656083c7b58f6f22250cae785907d0342451a107c20f211a459c0d08f14841f56547c68f5703423a72029c5d5256e16b438e872b06ca083c1ab82190656063caa48d1b00a65b14aca8d7886574adc38e87150b5a05b4b8687cf0baa1e3407f8055022a5e4c0ee8d08864b0d042788332853f587c00d4099986216e42b1855b053e15d2039c09902ea01ca191d79506de1f0461880390b46305c34c83db0a4a0bcc479924f26be05845da431f874e2aaa186c6b902c21a6c2689277294a22720f2c80f0f31006e00d81e486173ca47ff90b286031cc421442f3901e1e52178c015066a131a051c147030e028c1a78388822716f49c88c548023004408942eb868a4f920dbc6870d2210fc25f401b836e006a163c2c72775006e00d8eab03423ec2156c76f055a08320f2c2eb03c904ee2de82d7034604ea177c63106dd0bae49194ae856f519c1e082b685cb5e54a0642e18e621cd42d942dfad62063a161cf0d1d520b0a16acf0906323a6a0edd2f703b6482a15fc2bf0a023cc40d89006858752c47d741b78036068c0db8ea0857b170c25d882081e703cc29185f30a71097e0d785c480d70f0cad390470da21d743c590a70e12086c25c841907ba0f34032835300d6097c018428d89925e4c25f41ed878207b2144c0b90519094e1298288813b23c4160809d24b90ade17f90c88357094c84e82bd102900861298020825706ac273802e81131b5c09540518dae0142001c6d7011100060008002807f00fc00140b5816a000a0a4c14900050abe36b84dc855b1b5c31742a7a1c2000a14ac6d72df107460e8800285130f940014283881a000a134c6d70505099688e800284c34bb4001425d8dae180a091c1230005091636b931684631b5c77542298656000a113c3230005088e1348002843b5b540014217acd6000a10ad7910005080e3df800283fb5d7c00141f3855e000a0f1c6d720b5078646a800283bb1b5c32f41db8ca2000a0e9c7cd0005072e3638002838f1ab400141ab89d2000a0b6c7d10005055637d8002826b084c326413380722abc06c823f0b4a04ca087c765021e) (q (ReplayFast.packedGroup 6 0xaa415a83e3067a012c01ac03504fd00de03b805680370f6c0438037006a006c01e403787b652742798037007b1f0413e403781b20f6c043873127f223cc92788fb110a494cc14821e8037006c47e87df01b20f6c04385a709a24a8a01ac47107520e9c5a2401b87b603649d18086802f45347ee81b11e1d003e2f183db0f6a001416387bb0646003c00a8635096e610c2458afc801f0b0c16387bb07b6003c03b400b955e22645414005806a1dcc3e78005028e0e542b686830359001601a87cf23d2074c3dd80170eee022c00281e3087a15b40a6803d006e002c2568108801742fc005801b2f264ec404b84af18aa1e342d881e904b60e7c0c74037806e1eec3e780170eee014201bc7bb0f9e005c3b9876f1aca01fc04d84892d8a41ec2579793006e0c3c053806880ff065c09d84ad20f500f601a87cf000a10f42b6814d23d2074c0f18017011600f40518197027612b403f40a38f761f3c00b809b09125954bc993b1006e063c09c87230226374201bc5b1006e31546e8403d806a1f3c002843d0ada05348f481d303c61eec00b8777011600f4028c0510137005c24487bb0f9e1dcc3b785e327c212ac2c580eb02d2029c0c7839f078211ca028c48907ae3424bc982b92762014462a878d0b6201a609c818e80a308948058f8d22ce3d8c87f403d800a00d400b8777021247ec256912080173b1403440058016005c045856f0016005c045803d07c60014005808b013500f60058051006a1f3c9f087bb0bc6005c41f80b728ce0ce2005c051000a00d43e787bb0bc64f8400b800b007a028c19c403d830a0f04aa4400b800a00d43e791e90191001601a80170eee0c2c00b80c107ae385c01a80510016349c3bb8005204235b4212808b002e20ac1eb8ebd045600d43e793e10f76178c3b9876f0eca028c97d80ff1b79001600b80350f9e1eec02885e30eee162c5c580c1006a1f3c00b87bb00a2178c3b793e10ee605ac05180ff02a2074c2c882ad0b160f5c96b8777007a481c9ac8005002a07542fb908c800b022c00a800504ed00f601a81d30f9e00f2060c035002e1ddc084400b806a1f3c02891e925ae005c3bb808b0242042400b877710120f5c00b8777001608ac780400b802e0f5c20587bb0b7a074c3bb87650a9a3c041eb8e17025a002c06085271eae066474e40c1a11a066478a400b9d723d0c7f183b106320da442388490ff6200c3f69555137a002c07b80f901820b2c14b8305075606e41c98b7710aa222c2944051806a005c3bb8d09006a1f3c8f480170eee01446f880c987824cea028c01700d2022c028809b85160d42028c01701160f8a01ac54902da00642a4861f0c2a182c7e6801f27d600d4028813d01b20cfc149809b1aa901461e08050806b01441e085490c3e182c02883d71f9a1f0400f8035216218541d885e527d64f54045813d01b2022434d86bb0006242444280c90622264c4cf8239217e451c2a28206819317acaa484c1013635e4090812f04ed01462a493eb0116005c06480510c16006a028c01f0032034488c809726760144219863280a31b5430586150c3e12fc99283f101b20144bd780ba81a3182c03440c98a92005cac5860b017d02de22c878d017e1bac0c48185097a16c41fc820a8147007c2a487570f1a022c051899f050e0ada045c08b02da55ca045d40d01160ddc08b408b86ee022a056c01f1791022e0a994d72c5e022c2b884390a92182c867408b86ee56c41ef940d0a92182c1b58019003e0f4c06c80bf2b1602dc056833f011502de6b490bc815b03641ae854d067e022417787472e6a0f149d940ab95ba0942053c6b30511014e05e8052813f1c7c39582f90b3502560b085a309760aea049c8ad2e01022e00f8034811315ec043d49d07860364bca87c1010e134434d80890cd6111c2c087bb0a4a0dbc2a587351171022606c97950f82021c26885ff281a1a6c82380890b0a16043dd852506de152c2a782f70e6a022c035857d0d72191a045c5bd0be21af41d9824b22d6115425688c70cea3c6445492af0c02064c0ff40898f7616841b783210a4a16dc2a9830d253e0bdc2ab88a100d64abc9d785ec810f17fc2b285630b72142422380ab0f76149444d836f013215d439a806b05ee1d442b4407f85ae066c7ea407ba05a3f740d3914c80e30b94017402b8aa2160c80040238056008a030c68f04b20954181400581ca001201ec01509a2036200cd271003200f41ee8070807b00641dd806102da532c22195f3039e00f40b1839d005a4bc433f9237060e4dacbd5815700120e141f182af00f61834305809f00fe0b0c2ec81ef08ee09ac20c84b1026501fe15780b680f7006c00e81b72a92105c136809280c3058cbd5801906960eec0048385005e000403d8171039201841ef830f0bc645447c091152b2a44ca03dc38500320d2c017800102c60eec1ce94cb005a4bc433f9237060e4dacbd583e300f6006c00e843f03d60c3a03dc5e3013e099499c407187760d4411784308033040c00c8143029e01860b983e10776073cbd5839d039a4bc40ba94cb005a01b434883bb29960c1c9b584432be60024030847d080a00ec1398213299e482c136860722f5018620b8974803300641dd95f307324bc429e807c803357cc22188cd299e0ddc1dd830700121e3c9b594cb25e248dc13194d107ee) (ReplayFast.packedGroup 6 0x483c17e4033803e00ba011c02f003e00e402a83c5005e013c1db8023003e539448291c30e8e09dc0b085cf076e00bc99181ff0ce6012401987a4804701540278023005e073c2a1873505ee01ac00f84f480d70edca7289052386241c43c8909110a1aec9d788e70a3e090c33383c12cda5e942374055804608fc017801f001e013c00c808f005e073c24e80d9086a00e2027c01903ed008e00c802f0d3a013c1d883b700465cd44848907110a0164c1e82c910f2624c02a40238b9e008a02ac2d3059200bc2f2804f077200641db82e10e8e1d9c2a685b302020d841af85af0b5218a41d881cf099610b429b8055106216f4b9a8909120e230c910806b00eb1c245d8406b8d761e0cb8c851d03ae0822027d4e51212221434e8267003200bc0e7806b009e15e41b582e907820f8c2d5828e80df152c1df858480d7144ca724067803e00e202ec0c50be207fc2a5404f86de017c0fb82772f9a08fa024c0190af2506406c803b901e123c47991ab007604dc013403b964601ac20e94e48067073c16e801301b21f3c1e097a305de05b40d583e32de20f2a011c01f0b09004e007859f0172004c042808105ce008c08e818f07b202e42cf80130102021400795f305ce0fac011811d031e019c0c6805d24f609640b782370bb64f92011c6b3017238dc89c849a802702e42cf801307c2506400795f30d6617ac00391cb0705004e05c8079001f167c011801300461f3caf9800f01b20cfc4c981e7072e183c0b680890d7600cc26586428067008c0e780d90f9e57cc007859f06d605b419f80890d760e5c350899303ce02cc08c82ff0bca0c4401982810762129c1b7403381b21a84307818b310a446471c840712660e4410394790a89008e007859f0046182405c86b3015e00cc08d811907d60f9c0fc802f050500ce35980b91c82063c0e481cd07c200ec9038e370149008e007859f06fe182405c86b300ea008c204818c80470dfc241898d08561acc05c804909360fcc0c3811b07d6013c19381f924f600ec34781cd041a062c3aa808a801f007c059800f002a167c08c91cb08b215240418087038205f425a97310a2a0f842de823d0452036403e84e109a25a7caf6400f88b2167c8e5800f06fe057c42e801707b2519a007c59f004607a400785db000e0dfc8e8838103920734b92871f013e28b40378032801f008c0f485db0009002e007800a8133003c3254097801e04aa047c00f022d00be007802e811b003c231405b801e016a045c00f01e9021e00784fc8107003c22f407f801e52da003c00f000d01f6007862080f7003c13c4077801e1842038c00f0bc501ae0078b2680d3003c642405f801e15ea02bc00f172501460078c50809b003c5b7404b801e30fa01ec00f155d00de0078bb88053003c60d4027801e2c3200ec78d0e2a1c7428783888037003c1e08268802f003c002800680230ac41b8400f84061f043dd801d00360f6ca1d85e10f6a177c191800f004e4532007d43b0bc20f6c00d8017003a1f043da85df001e5674368878b002200a49f2810322320f44041979d04ba253420f806b00fa1acc30c4029802250ec2f083db0036005c00e87c10f6a177c3dd832300ae009e00a86353086035c25b40118036007400b943b0bc20f6c3e087b50bbe1eec007959d0dda12b425c9887030a062406f808f2a92004405d801508c2123425080fb032a420c8439081096e05644054011802e0b740bb87d6801f003c23a84ad0972621407880fd09f6009c0148faf1e7a3f6c7ee80db0bf20042014c19b1e9a42148419087214a03cc29190890fee4b840bd8801100e134426c8e5310de1fd4acd840e804f3f648a5914d22923dcc06e842d1a8d00763dd87c100e1005e00e87b5003a006c3dd87b10bc250342ef832303920f6c3c58027002e05141c44017802e01ec04b81450509009e0e780150c6a0bc4c2184b702c20af200ec3d9208d006e1e195a70a4a527400d9795003a009c3d183db01121f042b293b10f760262013c3db003a5e5400d81f7007209fc3d183db01121acca06878b0f760c8c36883b507861d7413b874b0a9e05842ff873505ee09ec471804d10ce35241ae911907a2146200ec01d0f760c8a00ec7c12f2a005400e83a5004e171c2e18b70804f1d9434c80390b46058417988f3249e042a00ec7650d320f6c00e80390b460bcc47e827107b62ea200ec5c70b862eea00dd79507b600d401e87bb01c6006c2a7801d009600dc8d38029004e041c26f808d09e5012e028803787b600d401e87bb01c6153c00e811f0e9656742e3949d09e64a2c01b888902ae040c92c979d0b3e541a01ec3db007900761ed803d07b600743dd80e2803b0f0c00e83db03a90076a06805100be0b1c04b83db006a171c3a585e50f161d7400e85df09e6446414285190e5e0d7443388ed009611b200ed6dd003901461ed8035039e09f43dd80e30a9e1d2c028847905c20f641ef85c707c21e8c044940d0eba01a42ff84f30a1201dc08f928b1106238c2b0407786aa0bd4829838680a3014413b406988a616c4af5835506a21caca6791d502e60332028c3a3047d012e1ed827d09e6168c30381f7074609da01bc3db0f8209f4a06801b0eca1e2c1e180bf006e1ec43d9804b031212b4ace80d280971d9401b827d0b6213cc03b83c500be56740c29549046a)))) (q (q (ReplayFast.packedGroup 6 0x1f3c1e0801b00420ef419d817d03020c74026400b800a012a004c5a70015001600686bb005e003c01980050062000c2f285b1001200ec25282ab002e29ba01dc0090d7600bc0078033000a000c2f2803b255624143ee80310b6203ac54191c11686005e00b83d9015500c69d88023006100ee0758ba900760edc018403b97520aac54f403381b2002401785a70b9209d40e1400f801e00e401983b1005e4ac448287dd00120bb4be280d918e24c82019c00d001200bcbe280d90b4e1aec00185c903865f1c44284db00c9008e1dc8022801b003c01c4009801e00e401d8005005e002435d800d006200ca003c5e50c0217ec0e0859f000d00c62f285b100264e0c00384cb03820cda006c003007600bc00280092562242c4098909110a00c42e4948b01b216c4006946926f6010426585208083055c02281c102e6014c0dd400d805e00249588909110a522c06c85b101d6000c01d80051186172400786bb25e612cc36d823f18fe0b4402281c9039a11740208557001a16da020c003005e002401d800525622424442948b01b216c42e492f3096601140e481cd08ba1164af581c10d761b6c11f8c7f09ae13644858813006201042bc828f0daa4fec24c85230379010602083d91fcd01060218040808b1794003404185a2000c3b283d9229a44c413792fb1d0605f47bf403b8032003c01997c500761a5c1ff403b80665f14017800925622424442800f0d761b6c1648045007613d405c86b324f601843f5403b808a1aec01780092562242444286db0082132c01997c508c200ec28d88c300621724007800304ce01bc63f82d10be200342be8eaf0826195446080c30a65003612393fb11c246bc1f695a510e221d42268831001a0822022c6bb005e00249588909110a1b6c1648041099600ccbe2844f007624148e188c300621724007800314a215f49fd88e10816081402284f500de31fc0c385f131121b547b28567097e030c29a80ca808b4fec31584610a364ec405c801324f617c446e868f304e11141f682572b4a0174438815d0899010601780090b9212ca019c02f00124ac44848885006500ee017800925622424442800f0b0a5f14019d48b01b1002600483b703ed00c61bb8002801f006400781f70062005406280330b420362019c3b702c24ac448291c31132031400989090bca003c2bb86bb0c0e172c3808981065d003e007802f80620052007c00f0032173c01782a1120a1f742d1838f2fed00be017874d0032003c0188015071e049a018c7cf000500be2e7806301b2000c00c83770eae003c5d88ae30782086c85386cf24ea1064018809d0141003e00188ad0f9e0052005c01301b1000e01780030016003c00c80412762036409b8045015a011402080330016000c1db803b120a1f744b280812fed01160058003001e0104019802f2762011434c88fb11f2221443c8054808300cc001802f0016003c0248041120e21e448488850d3201560e783c100b24994080404180825cd2024c033001e006400586bb00061a640178aab05560124071924911f623cc44291ab255600ec60b83b1003e02c46558bc88093002c00186bb15560aacb2f800e80670c04001400f80060c04019800e808b015406c400f8016000c011803b120a1f74bfb8019001d008e00483b715c5003e00586bb00062b8c1558a65001e004c01180d88067002c00183b90076242444280330401010600f838a8067000c34c800b077200ec4848885120a1f7492497f70066011435d806b0092004c06c81372be620ec01780690082015a022c6bb0a8a2192020c04500820a94125801f132d01a600580030026036409b800f2be600bc03483a512d501a600f899480af000c00583b9007624143ee97f700d6012400980d9099e119448488850152003c92480330e8e167c4858813120e21e435d86990f0200bc0e785e503ea01e43ed807d10ca179cb9792210b7a015c8718313062e02140438cd91ab2542c03440878a16228c46f824d04921432042cd831dce0a5c451407d80161d1c1dc80030d32395a03cc3b910ca04fc2f3406b80160ee4289803a8093000c00583b9007624143ee92492fee00cc024965b154901a60678297034a35749e04057817a5524c1b81ba8093000c00583b9007624143ee92492fee00cc48488850091015600f848e80930ee434c8059307a21942f382cf059a04fc1b1884f1242249429b4033835e002c00180190066012409b80d900260c7c5464049957a2f2400781f08077002c35d802f2cfa48f4a7292ab0b9e305c00f84f7106d002e028800b000600ec4c981e70092003cc37804a8093264c0f38731009200f404c80e08093006401b403b800600640058699009a009cbcd80368047000c017801f0075002e00c80030d3200bc0e783c100a21cc400597a327620b740d580d907c60abc102835d06d60d0c9a0805717620e9423a815726a6007c03485a50b3206d47ef400b800600bc1e08023101e0f04011801f0072006403b924911e64794005803727920132011c0b30092264a001c05f005e006401185bb076e015403e800300f224142ae9259238601ac0b0890303fe02060078b6a80fb173c035407980aa4ec406c802300f200cc17740798032008c2dd802f086a01ae00f859c80ab006401185bb04be00cc2ce889901c602cc4c983c10093) (q (ReplayFast.packedGroup 5 0xd440e681c90002094c0f082c52b02076c422909e8067000c1ef83d906a202cc01081d30016152400083550ec200cc01881c7002e0b14148403384ce483c06640218006006400581d3002a008424a403180060f640e9800b0a920054a1787ff005f03642d3823e805b07241ec83df0b2a01cc00ec01d2bc900a60ad80150016171c01440138006074c00940218006002c0e980210029009600181cb008d008631a807f094a12da00bc003042d004e407931e8023000c0e381d30041002e001800b238e05a428785db08b2072c3c681d300220f041468417028a0b62008c0030ec6002c28785db2f8e1e340e9800107c6546c0a2831a801700e40058031002a031402780030022002c0188015018a00bc3a385c900320004398852d10f22a0c35393cf306623cc01191ab03da024a008c003002a00c42e4802f00160314009804f002e055c9bb8507038e1d8c00c80011686264c1b580b3131a004403093bf004a0fec1118149005a087406386830d1a23dc10a83f4802700640058031002a03140fb80030026071c1888031002a172400c81d3006e024c9208032806f000c00a80310026071c18881d32f46008c4f1803380420362009c00b00620054062801900262a0c005802f00621d1c00a85c900320ea4b32856b15c61afc97e4013801600c400a80c5009d002e0178031002a006401c85a30b420364009800b00660054303949f03ed002e00180150b420364009859f0002264c00581228067005401c85a304ed00c601c8019006e017c00a85c3012a0e94026801500be170c04a81610b4600641b5898d011a000c05989930ec6006400081c700c24efc012821d02de01b42a08d5107f500be00181d300a2009e01c80030032074c00a8027115a2ed2013c00303a60dba010c0970006000405c87eb03a1007e00a85a727ce23cc8d58c9d17524d1400a40178e8e1cc42d193c68023000c03080b4801f017c94d87ab05424fbc2af874f0c25002e1e38260800b000c2d897c5003e07f40b980828007000c002805e8007004400187cf002a168c007800b000a170c00c808d004e5e8401b40118016006401c80170022000a00bc005002d006e03b803d006e5f74026400f800a003c00c8017801601ea007c00f07ae005c00187cf002a00640058005007a00dc0d98240801f0f04001942b0166000c1bf83e30392073400b818702fa05c4007831531120844213400f88d20f5400740178156000a007c00306fe2634098802d03b23ac2006c019001d002e00580130012036400a85a500cd002e006899303ce61bc005400d801a0064002800f809a00dc46d8026801b001400182dd06ee) (ReplayFast.packedGroup 4 0x4c004800c8027000c00281d30016004c2cf80828027000c0e98019002607540f240138006074c407800f0052006400588fb11f223cc97388792356004cb4f87ab076e1d9c5a64013801e005401488fd0fbe17f447991e50032006a007c0030016074c00a807f2d3e006425b8635005200841db803f0f565164a1740058006006400581d3002a0014007863500fe12dc4569843004d003e001800f0016001403883df07b200a40e985490002458c89f912520060ca4115844902e23e1a007c0030016001403883df039200a40e98549000213b49f294d1004240f48b1913f224a08ec7c3400587be0f640e480050e560072002c003001600b422c83d903920704014801903a6000400a84b50166008400293e52bd24dec2cf80d90bfa22a445387dd2356004c02f800f2536008c1db8074800b000c22c84b5016600841ef83d9038200a400c81d3002a00142cf85b10bfa036445488a70fba46ac009805f001e4a6c01183b7037e2ec2002c00307be0f641a8800b005a116425a80b3004207340e985490032000400a957702e600140b480d9006212b425c933b01ce005c0128211006a03342eb802f084244f474791231fea00ac06a403180060f7c1ec83510166008400581d30a92000401982c1061200dca6780cd006100de00183df07b2))) (q (ReplayFast.packedGroup 3 0x1c42d880d9030600fc00c8001002a017c01e808d0122165c0c88fdc8013000c00681d300120044005805f2d3e003c0148019002607dc2bc93f518dd003600482770006074c0048011001a004e00181d300120dba008c3c506dd0036001801903ee0bdc005827f00be005400686050f1a11640f9949f047d0036001800b03a6017cb4f80290002189423d828f11c607b2004c003001e0014014800b03a6000400a880f0026002404180110f1a16c400680d92d3e14b4352931f10f24f4c47983b123560f8c3d3835d0d86333c00b845903e5005e00181d316110046001800503a6002c008805a801b000c0098253002a) (q (ReplayFast.packedGroup 2 0x7a003c0030012002c01480b32b3a003c00281d30a92020c0bc82a327c201c42c381c50e8a4e042d880d906d60b8c00083e30762167c1888015001a1eac48489051216230c3ee87df2746001c2fe81a90bea0a3c26984cd105a4ca4abe400d800600140e9800b0012020c01480b32b3a003c2a481790546) (ReplayFast.packedGroup 1 0x302da000c003800503a6002c0048083005202ccace800f0a9205e415180710b620364000836b07c60ec401f801906de2aac0288bb5074e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38308 : (runProg 6 (evenMask 217) (s38308,get4 s38308 0) p38308).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4495 := (m.poolC true [37, 50] [2] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [6, 15] [48] 0 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [48] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6297 := (m.poolC false [15, 18] [48] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 51] [48] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h42 h52 h64 h78 h91 h94 h96 h103 h106 h114 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s38308 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3412,Z7283,(R u1 Z4 1)⟩,⟨(R Z915 u114 114),(R (R Z4583 u42 42) u106 106),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1739,Z5692,Z1739,Z1739⟩,⟨(R Z2479 u64 64),Z6602,(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨(R u68 Z171 68),Z3691,(R Z7445 u94 94),(R u68 Z171 68)⟩,⟨Z1114,Z5103,Z1114,Z1114⟩,⟨Z1961,Z5829,Z1961,Z1961⟩,⟨(R u117 Z2742 117),(R Z6845 u94 94),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z422 65),Z3880,(R Z7633 u94 94),(R u65 Z422 65)⟩,⟨(R u121 Z1268 121),(R (R Z5270 u42 42) u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2073,(R Z6130 u94 94),Z2073,Z2073⟩,⟨(R u57 Z2918 57),(R Z6980 u52 52),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u78 Z693 78),Z4298,Z7805,(R u78 Z693 78)⟩,⟨Z1435,(R Z5397 u114 114),Z1435,Z1435⟩,⟨Z2319,Z6340,Z2319,Z2319⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7142,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3489,(R Z7305 u52 52),(R u65 Z28 65)⟩,⟨(R u4 Z973 4),Z4624,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1818,(R (R Z5763 u42 42) u106 106),Z1818,Z1818⟩,⟨Z2498,(R Z6666 u52 52),Z2498,Z2498⟩⟩,⟨⟨Z225,Z3741,Z7465,Z225⟩,⟨Z1151,(R (R Z5149 u42 42) u106 106),Z1151,Z1151⟩,⟨(R u103 Z2005 103),Z5864,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u53 Z2759 53),Z6902,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u15 Z506 15),(R (R Z4149 u42 42) u106 106),(R Z7676 u52 52),(R u15 Z506 15)⟩,⟨Z1313,Z5288,Z1313,Z1313⟩,⟨Z2196,Z6202,Z2196,Z2196⟩,⟨(R u121 Z2939 121),(R Z7014 u52 52),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u15 Z714 15),Z4415,(R Z7849 u52 52),(R u15 Z714 15)⟩,⟨Z1499,Z5525,Z1499,Z1499⟩,⟨Z2350,Z6418,Z2350,Z2350⟩,⟨(R Z3209 u94 94),Z7184,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3548,(R Z7395 u52 52),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1018,(R Z4689 u114 114),Z1018,Z1018⟩,⟨(R u68 Z1864 68),(R (R Z5779 u42 42) u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R Z2635 u52 52),Z6725,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R Z304 u39 39),Z3787,Z7501,(R Z304 u39 39)⟩,⟨Z1178,Z5171,Z1178,Z1178⟩,⟨(R u103 Z2025 103),Z6002,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u53 Z2819 53),Z6923,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z574 68),Z4183,(R Z7725 u52 52),(R u68 Z574 68)⟩,⟨(R u91 Z1373 91),Z5328,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2236,Z6260,Z2236,Z2236⟩,⟨(R u121 Z2979 121),Z7050,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z758,Z4496,Z758,Z758⟩,⟨(R u96 (R u91 Z1584 91) 96),Z5556,(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨Z2404,(R Z6494 u94 94),Z2404,Z2404⟩,⟨(R u128 (R u96 Z3300 96) 128),Z7206,(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3603,Z7420,(R u4 Z154 4)⟩,⟨(R u117 Z1067 117),Z5059,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1924,(R Z5796 u114 114),Z1924,Z1924⟩,⟨(R Z2718 u114 114),(R Z6791 u52 52),(R Z2718 u114 114),(R Z2718 u114 114)⟩⟩,⟨⟨(R u68 Z365 68),Z3854,Z7534,(R u68 Z365 68)⟩,⟨(R u96 Z1213 96),Z5207,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R Z2054 u39 39),Z6050,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R (R Z2885 u52 52) u64 64),Z6941,(R (R Z2885 u52 52) u64 64),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨(R u15 Z615 15),Z4246,(R Z7759 u94 94),(R u15 Z615 15)⟩,⟨Z1410,(R (R Z5374 u42 42) u106 106),Z1410,Z1410⟩,⟨Z2273,Z6302,Z2273,Z2273⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7091,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4565 u42 42) u106 106) u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u128 (R u96 Z1652 96) 128),Z5583,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R u103 Z2444 103),(R Z6552 u94 94),(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3341,(R Z7254 u94 94),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3418,(R Z7288 u52 52),(R u1 Z11 1)⟩,⟨(R Z938 u27 27),(R (R Z4587 u42 42) u106 106),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R (R Z1764 u106 106) u114 114),Z5704,(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨Z2485,Z6618,Z2485,Z2485⟩⟩,⟨⟨Z175,Z3718,(R Z7449 u94 94),Z175⟩,⟨(R Z1123 u94 94),Z5108,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1965,Z5833,Z1965,Z1965⟩,⟨(R u117 Z2747 117),(R Z6861 u52 52),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z430 65),Z3884,(R Z7641 u52 52),(R u65 Z430 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5274 u42 42) u106 106),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u57 Z2095 57),Z6148,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2927 57),Z6989,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z4307,Z7824,(R (R u78 Z701 78) u94 94)⟩,⟨Z1450,(R Z5403 u114 114),Z1450,Z1450⟩,⟨Z2323,Z6358,Z2323,Z2323⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7165 u52 52),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3498,(R Z7353 u94 94),(R u65 Z32 65)⟩,⟨(R u4 Z984 4),Z4636,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1831 4),(R (R Z5767 u42 42) u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6678,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R Z250 u14 14),Z3759,Z7471,(R Z250 u14 14)⟩,⟨Z1158,(R (R Z5153 u42 42) u106 106),Z1158,Z1158⟩,⟨(R u103 Z2010 103),Z5954,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u53 Z2763 53),(R Z6907 u94 94),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z541 u79 79),Z4154,(R Z7688 u94 94),(R Z541 u79 79)⟩,⟨Z1328,Z5294,Z1328,Z1328⟩,⟨Z2211,Z6214,Z2211,Z2211⟩,⟨(R u121 Z2943 121),(R Z7025 u52 52),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u15 Z718 15),(R (R Z4474 u42 42) u106 106),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z1518,(R (R Z5542 u42 42) u106 106),Z1518,Z1518⟩,⟨(R (R Z2374 u14 14) u42 42),Z6438,(R (R Z2374 u14 14) u42 42),(R (R Z2374 u14 14) u42 42)⟩,⟨(R Z3233 u64 64),Z7189,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3582,(R Z7401 u94 94),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1036 53),Z4713,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u53 Z1888 53),(R (R Z5783 u42 42) u106 106),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2661,Z6760,Z2661,Z2661⟩⟩,⟨⟨Z334,Z3806,Z7509,Z334⟩,⟨Z1182,(R Z5179 u114 114),Z1182,Z1182⟩,⟨(R u103 Z2029 103),Z6018,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u117 Z2836 117),Z6927,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u68 Z583 68),Z4200,(R Z7734 u94 94),(R u68 Z583 68)⟩,⟨(R u91 Z1381 91),Z5333,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2240,Z6273,Z2240,Z2240⟩,⟨(R u57 Z3001 57),Z7070,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),Z4506,(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u91 Z1592 91),Z5563,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u15 Z2411 15),Z6512,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨(R u128 (R u96 Z3305 96) 128),Z7229,(R u128 (R u96 Z3305 96) 128),(R u128 (R u96 Z3305 96) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3635,Z7428,(R u4 Z158 4)⟩,⟨Z1077,Z5072,Z1077,Z1077⟩,⟨Z1931,(R Z5806 u114 114),Z1931,Z1931⟩,⟨(R u53 Z2726 53),Z6803,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3861,Z7558,(R u68 Z373 68)⟩,⟨(R u96 Z1222 96),Z5232,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u103 Z2059 103),Z6074,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u128 Z2896 128),Z6947,(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R u78 Z634 78),Z4268,Z7779,(R u78 Z634 78)⟩,⟨(R Z1420 u32 32),(R (R Z5378 u42 42) u106 106),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2278,(R Z6312 u94 94),Z2278,Z2278⟩,⟨(R (R Z3074 u52 52) u64 64),Z7115,(R (R Z3074 u52 52) u64 64),(R (R Z3074 u52 52) u64 64)⟩⟩,⟨⟨Z871,(R (R Z4569 u42 42) u106 106),Z871,Z871⟩,⟨(R u1 Z1666 1),(R (R Z5663 u42 42) u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2456,(R (R Z6562 u52 52) u94 94),Z2456,Z2456⟩,⟨Z3355,Z7261,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3430,(R Z7297 u94 94),(R u1 Z15 1)⟩,⟨(R u91 Z948 91),(R Z4600 u114 114),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u103 Z1796 103),(R (R Z5754 u42 42) u106 106),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u128 Z2490 128),Z6638,(R u128 Z2490 128),(R u128 Z2490 128)⟩⟩,⟨⟨(R u65 Z206 65),Z3726,Z7454,(R u65 Z206 65)⟩,⟨(R Z1127 u94 94),Z5114,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1970,(R Z5842 u114 114),Z1970,Z1970⟩,⟨(R u117 Z2751 117),Z6875,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z461 u14 14),Z3938,(R Z7649 u94 94),(R Z461 u14 14)⟩,⟨Z1288,Z5278,Z1288,Z1288⟩,⟨(R u121 Z2123 121),Z6160,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2931 121),(R Z6997 u94 94),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u15 Z706 15),(R (R Z4382 u42 42) u106 106),Z7833,(R u15 Z706 15)⟩,⟨Z1472,Z5410,Z1472,Z1472⟩,⟨Z2334,Z6374,Z2334,Z2334⟩,⟨Z3158,Z7176,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3505,(R Z7359 u94 94),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1004 68),(R Z4650 u114 114),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1851 68),(R (R Z5771 u42 42) u106 106),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6692,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u78 Z263 78),Z3775,Z7476,(R u78 Z263 78)⟩,⟨Z1165,Z5157,Z1165,Z1165⟩,⟨(R u103 Z2014 103),Z5970,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u117 Z2788 117),Z6911,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z554 4),Z4163,Z7700,(R u4 Z554 4)⟩,⟨(R Z1335 u94 94),(R Z5301 u114 114),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2220,(R Z6226 u52 52),Z2220,Z2220⟩,⟨(R u57 Z2947 57),Z7031,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u15 Z722 15),Z4480,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1553,(R (R Z5546 u42 42) u106 106),Z1553,Z1553⟩,⟨(R u78 Z2383 78),Z6462,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R u128 Z3243 128),Z7193,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3589,Z7406,(R u4 Z143 4)⟩,⟨(R u53 Z1043 53),Z4718,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u117 Z1903 117),(R (R Z5787 u42 42) u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2698,Z6781,Z2698,Z2698⟩⟩,⟨⟨(R u4 Z341 4),Z3827,Z7518,(R u4 Z341 4)⟩,⟨Z1195,Z5192,Z1195,Z1195⟩,⟨Z2044,Z6034,Z2044,Z2044⟩,⟨(R u117 (R u103 Z2846 103) 117),Z6933,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u68 Z590 68),Z4218,(R Z7738 u94 94),(R u68 Z590 68)⟩,⟨(R u91 Z1388 91),Z5339,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2249,Z6280,Z2249,Z2249⟩,⟨(R u57 Z3013 57),Z7077,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z811,(R (R Z4556 u42 42) u106 106),Z811,Z811⟩,⟨(R u96 Z1638 96),Z5568,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u15 Z2420 15),Z6524,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨(R u128 (R u96 Z3310 96) 128),Z7243,(R u128 (R u96 Z3310 96) 128),(R u128 (R u96 Z3310 96) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3644,(R Z7432 u52 52),(R u68 Z163 68)⟩,⟨Z1093,Z5079,Z1093,Z1093⟩,⟨Z1942,Z5814,Z1942,Z1942⟩,⟨(R u53 Z2732 53),Z6826,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z387,Z3868,Z7584,Z387⟩,⟨(R u96 Z1228 96),Z5251,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u103 Z2064 103),Z6090,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u128 Z2900 128),Z6964,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u78 Z679 78),(R (R Z4276 u42 42) u106 106),(R Z7785 u52 52),(R u78 Z679 78)⟩,⟨(R u91 Z1424 91),Z5382,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2292 u106 106),Z6322,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u128 Z3089 128),Z7124,(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨Z885,(R (R Z4573 u42 42) u106 106),Z885,Z885⟩,⟨(R u65 Z1692 65),(R (R Z5667 u42 42) u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2463,Z6580,Z2463,Z2463⟩,⟨Z3373,Z7268,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3471,Z7301,(R u65 Z24 65)⟩,⟨(R u91 Z958 91),Z4612,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u103 Z1803 103),(R (R Z5759 u42 42) u106 106),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u128 Z2494 128),Z6658,(R u128 Z2494 128),(R u128 Z2494 128)⟩⟩,⟨⟨(R u65 Z213 65),Z3735,Z7458,(R u65 Z213 65)⟩,⟨Z1134,Z5131,Z1134,Z1134⟩,⟨Z1974,Z5852,Z1974,Z1974⟩,⟨(R u53 Z2755 53),Z6886,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u78 Z472 78),Z4134,(R Z7671 u52 52),(R u78 Z472 78)⟩,⟨Z1300,Z5284,Z1300,Z1300⟩,⟨(R Z2131 u106 106),Z6174,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2935 121),Z7004,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u15 Z710 15),Z4406,(R Z7838 u52 52),(R u15 Z710 15)⟩,⟨(R Z1495 u94 94),Z5416,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2345,Z6390,Z2345,Z2345⟩,⟨(R Z3181 u64 64),Z7180,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3536,Z7367,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1012 68),Z4666,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1859 68),(R (R (R Z5775 u42 42) u106 106) u114 114),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2583 u52 52),Z6716,(R Z2583 u52 52),(R Z2583 u52 52)⟩⟩,⟨⟨(R u78 Z274 78),Z3782,(R Z7481 u52 52),(R u78 Z274 78)⟩,⟨Z1172,Z5165,Z1172,Z1172⟩,⟨(R u103 Z2021 103),Z5986,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u53 Z2807 53),(R Z6915 u52 52),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z561 4),Z4175,Z7719,(R u4 Z561 4)⟩,⟨(R Z1339 u94 94),Z5309,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2226,Z6246,Z2226,Z2226⟩,⟨(R u57 Z2953 57),Z7038,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u15 Z728 15),Z4487,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u15 Z1573 15),(R (R Z5550 u42 42) u106 106),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u78 Z2394 78),Z6478,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨(R u128 (R u96 Z3294 96) 128),Z7197,(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3596,Z7411,(R u4 Z147 4)⟩,⟨(R u117 Z1059 117),Z4729,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z5792,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R Z2714 u114 114),Z6787,(R Z2714 u114 114),(R Z2714 u114 114)⟩⟩,⟨⟨(R u4 Z351 4),Z3832,(R Z7525 u94 94),(R u4 Z351 4)⟩,⟨(R Z1207 u32 32),Z5201,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2050,Z6041,Z2050,Z2050⟩,⟨(R (R Z2880 u52 52) u64 64),Z6937,(R (R Z2880 u52 52) u64 64),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨(R u15 Z611 15),Z4236,(R Z7754 u94 94),(R u15 Z611 15)⟩,⟨(R u91 Z1392 91),(R Z5357 u114 114),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2264 u42 42),Z6293,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u121 Z3036 121),Z7083,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4561 u42 42) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u128 (R u96 Z1642 96) 128),(R Z5574 u114 114),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R u103 Z2435 103),(R Z6542 u94 94),(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨Z3321,(R Z7248 u94 94),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3663,Z7440,(R u68 Z167 68)⟩,⟨Z1101,Z5083,Z1101,Z1101⟩,⟨Z1950,Z5821,Z1950,Z1950⟩,⟨(R u117 Z2738 117),Z6834,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u1 Z396 1),Z3876,Z7623,(R u1 Z396 1)⟩,⟨(R u57 Z1244 57),Z5256,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2068,Z6110,Z2068,Z2068⟩,⟨(R u128 Z2905 128),Z6976,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u78 Z685 78),Z4286,Z7791,(R u78 Z685 78)⟩,⟨(R u91 Z1429 91),Z5390,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2297,Z6332,Z2297,Z2297⟩,⟨(R u128 Z3096 128),(R Z7133 u94 94),(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨Z901,(R (R Z4578 u42 42) u106 106),Z901,Z901⟩,⟨Z1715,(R (R Z5671 u42 42) u106 106),Z1715,Z1715⟩,⟨Z2472,Z6586,Z2472,Z2472⟩,⟨Z3380,Z7278,Z3380,Z3380⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3413,Z7284,(R u1 Z8 1)⟩,⟨(R Z916 u114 114),(R (R Z4584 u42 42) u106 106),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R Z1760 u106 106),(R Z5696 u114 114),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2482,Z6606,Z2482,Z2482⟩⟩,⟨⟨(R u68 Z172 68),Z3692,(R Z7446 u94 94),(R u68 Z172 68)⟩,⟨Z1115,(R (R Z5105 u42 42) u106 106),Z1115,Z1115⟩,⟨Z1962,Z5830,Z1962,Z1962⟩,⟨(R u117 Z2743 117),Z6851,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z424 65),Z3881,Z7638,(R u65 Z424 65)⟩,⟨(R u121 Z1270 121),(R (R (R Z5271 u42 42) u106 106) u114 114),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2076,Z6134,Z2076,Z2076⟩,⟨(R u57 Z2921 57),Z6983,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u78 Z696 78),Z4300,Z7809,(R u78 Z696 78)⟩,⟨(R u96 Z1438 96),Z5399,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2320,(R Z6341 u52 52),Z2320,Z2320⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7159,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3491,Z7334,(R u65 Z29 65)⟩,⟨(R u4 Z976 4),(R Z4628 u114 114),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1822 4),(R (R Z5764 u42 42) u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u128 Z2499 128),Z6674,(R u128 Z2499 128),(R u128 Z2499 128)⟩⟩,⟨⟨Z228,Z3743,(R Z7466 u52 52),Z228⟩,⟨Z1153,(R (R Z5150 u42 42) u106 106),Z1153,Z1153⟩,⟨(R u103 Z2007 103),Z5866,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u53 Z2760 53),Z6904,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z517 u27 27),(R (R Z4150 u42 42) u106 106),Z7678,(R Z517 u27 27)⟩,⟨Z1316,Z5289,Z1316,Z1316⟩,⟨Z2198,Z6206,Z2198,Z2198⟩,⟨(R u121 Z2940 121),(R Z7020 u52 52),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u15 Z715 15),Z4416,(R u15 Z715 15),(R u15 Z715 15)⟩,⟨Z1505,(R Z5526 u114 114),Z1505,Z1505⟩,⟨Z2351,Z6422,Z2351,Z2351⟩,⟨Z3211,Z7185,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3550,Z7398,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1023,Z4700,Z1023,Z1023⟩,⟨Z1865,(R (R Z5780 u42 42) u106 106),Z1865,Z1865⟩,⟨Z2639,Z6749,Z2639,Z2639⟩⟩,⟨⟨(R u103 Z317 103),Z3789,(R Z7502 u94 94),(R u103 Z317 103)⟩,⟨Z1179,Z5174,Z1179,Z1179⟩,⟨(R u103 Z2026 103),Z6006,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u53 Z2821 53),Z6924,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z577 68),Z4184,Z7727,(R u68 Z577 68)⟩,⟨(R u91 Z1375 91),(R (R Z5330 u42 42) u106 106),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2237,Z6262,Z2237,Z2237⟩,⟨(R (R Z2998 u106 106) u114 114),(R Z7051 u52 52),(R (R Z2998 u106 106) u114 114),(R (R Z2998 u106 106) u114 114)⟩⟩,⟨⟨(R u15 Z765 15),Z4500,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u96 (R u91 Z1586 91) 96),Z5557,(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨(R u15 Z2405 15),Z6498,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨(R u128 Z3301 128),Z7212,(R u128 Z3301 128),(R u128 Z3301 128)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3613,(R Z7421 u52 52),(R u4 Z155 4)⟩,⟨(R u117 Z1069 117),Z5061,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1925,Z5798,Z1925,Z1925⟩,⟨(R u53 Z2721 53),Z6797,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3858,(R Z7537 u52 52),(R u68 Z366 68)⟩,⟨(R u96 Z1216 96),(R (R Z5225 u42 42) u106 106),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R Z2055 u39 39),Z6054,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2891,Z6942,Z2891,Z2891⟩⟩,⟨⟨(R u78 Z631 78),Z4248,(R Z7760 u94 94),(R u78 Z631 78)⟩,⟨(R (R Z1415 u27 27) u32 32),(R (R Z5375 u42 42) u106 106),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2274,Z6306,Z2274,Z2274⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7093 u52 52),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4566 u42 42) u106 106) u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u96 (R Z1653 u94 94) 96),Z5584,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R Z2450 u79 79),(R Z6554 u94 94),(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3351,(R (R Z7255 u52 52) u94 94),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3420,(R Z7290 u52 52),(R u1 Z12 1)⟩,⟨Z940,(R (R Z4588 u42 42) u106 106),Z940,Z940⟩,⟨Z1765,Z5706,Z1765,Z1765⟩,⟨(R u128 Z2486 128),(R Z6622 u52 52),(R u128 Z2486 128),(R u128 Z2486 128)⟩⟩,⟨⟨(R u1 Z176 1),Z3719,(R Z7450 u94 94),(R u1 Z176 1)⟩,⟨(R Z1124 u94 94),Z5111,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1966,Z5834,Z1966,Z1966⟩,⟨(R u117 Z2748 117),Z6869,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z431 65),Z3885,(R Z7643 u94 94),(R u65 Z431 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5275 u42 42) u106 106),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u57 Z2097 57),Z6150,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z2928 57),(R Z6990 u52 52),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z4310,(R Z7825 u52 52),(R (R u78 Z702 78) u94 94)⟩,⟨Z1469,(R Z5404 u114 114),Z1469,Z1469⟩,⟨Z2325,(R Z6362 u94 94),Z2325,Z2325⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7167,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3500,(R Z7356 u94 94),(R u65 Z33 65)⟩,⟨(R u4 Z987 4),Z4640,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1833 4),(R (R (R Z5768 u42 42) u106 106) u114 114),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6680,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z251,Z3761,(R Z7472 u52 52),Z251⟩,⟨Z1160,(R (R Z5154 u42 42) u106 106),Z1160,Z1160⟩,⟨(R u103 Z2011 103),Z5958,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u117 Z2782 117),Z6908,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z546,Z4158,(R Z7691 u94 94),Z546⟩,⟨Z1329,Z5296,Z1329,Z1329⟩,⟨Z2212,Z6218,Z2212,Z2212⟩,⟨(R u121 Z2944 121),Z7027,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u15 Z719 15),(R (R Z4475 u42 42) u106 106),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R (R Z1521 u14 14) u32 32),(R (R Z5543 u42 42) u106 106),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2376,(R Z6442 u52 52),Z2376,Z2376⟩,⟨(R Z3234 u64 64),Z7190,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3583,Z7402,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1038 53),Z4714,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u53 Z1891 53),(R (R Z5784 u42 42) u106 106),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2662,Z6761,Z2662,Z2662⟩⟩,⟨⟨(R u4 Z335 4),Z3809,(R Z7510 u52 52),(R u4 Z335 4)⟩,⟨Z1186,(R Z5182 u114 114),Z1186,Z1186⟩,⟨Z2030,Z6020,Z2030,Z2030⟩,⟨(R u117 Z2843 117),Z6928,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z586 68),Z4206,(R Z7735 u94 94),(R u68 Z586 68)⟩,⟨(R u91 Z1384 91),Z5336,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2241,Z6274,Z2241,Z2241⟩,⟨(R u57 Z3002 57),Z7071,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u78 Z797 78),Z4508,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1594,Z5564,Z1594,Z1594⟩,⟨Z2413,Z6514,Z2413,Z2413⟩,⟨(R u128 (R u96 Z3306 96) 128),Z7235,(R u128 (R u96 Z3306 96) 128),(R u128 (R u96 Z3306 96) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3637,Z7429,(R u68 Z160 68)⟩,⟨Z1087,Z5074,Z1087,Z1087⟩,⟨Z1935,Z5808,Z1935,Z1935⟩,⟨(R u53 Z2728 53),Z6820,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3862,(R Z7562 u52 52),(R u68 Z378 68)⟩,⟨(R u96 Z1223 96),Z5233,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u103 Z2060 103),Z6078,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z2897,(R Z6949 u94 94),Z2897,Z2897⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z4273 u42 42) u106 106),Z7782,(R u78 Z635 78)⟩,⟨(R u96 (R u91 Z1421 91) 96),(R (R Z5379 u42 42) u106 106),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨(R Z2289 u106 106),Z6314,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R Z3075 u64 64),(R Z7116 u52 52),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z877,(R (R Z4570 u42 42) u106 106),Z877,Z877⟩,⟨(R u1 Z1668 1),(R (R Z5664 u42 42) u106 106),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2458,Z6570,Z2458,Z2458⟩,⟨Z3357,Z7262,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3465,Z7298,(R u1 Z18 1)⟩,⟨(R u91 Z952 91),Z4604,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u103 Z1797 103),(R (R (R Z5755 u42 42) u106 106) u114 114),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2491,(R Z6646 u52 52),Z2491,Z2491⟩⟩,⟨⟨(R u65 Z207 65),Z3727,Z7455,(R u65 Z207 65)⟩,⟨(R Z1128 u94 94),(R (R Z5128 u42 42) u106 106),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1971,Z5845,Z1971,Z1971⟩,⟨(R u117 Z2752 117),Z6878,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4122,(R (R Z7650 u52 52) u94 94),(R (R Z462 u14 14) u42 42)⟩,⟨Z1289,Z5281,Z1289,Z1289⟩,⟨(R u121 Z2125 121),(R Z6162 u52 52),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2932 121),(R Z6998 u94 94),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u15 Z707 15),(R (R Z4384 u42 42) u106 106),Z7834,(R u15 Z707 15)⟩,⟨Z1473,Z5411,Z1473,Z1473⟩,⟨Z2336,Z6378,Z2336,Z2336⟩,⟨Z3177,Z7177,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3530,Z7364,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1006 68),(R Z4652 u114 114),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1853 68),(R (R Z5772 u42 42) u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6694 u52 52),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z264,Z3776,(R Z7477 u52 52),Z264⟩,⟨Z1166,Z5158,Z1166,Z1166⟩,⟨(R u103 Z2016 103),Z5974,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u117 Z2789 117),Z6912,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4166 u114 114),Z7702,(R u4 Z555 4)⟩,⟨(R Z1336 u94 94),(R Z5302 u114 114),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2221,Z6234,Z2221,Z2221⟩,⟨(R u57 Z2948 57),(R Z7032 u52 52),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u15 Z723 15),Z4482,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u15 Z1567 15),(R (R Z5547 u42 42) u106 106),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u78 Z2384 78),Z6466,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R u128 Z3245 128),Z7194,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3591,Z7407,(R u4 Z144 4)⟩,⟨(R u117 Z1053 117),Z4720,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1905 117),(R (R Z5788 u42 42) u106 106),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2700,(R Z6783 u94 94),Z2700,Z2700⟩⟩,⟨⟨(R u4 Z345 4),Z3828,(R Z7520 u52 52),(R u4 Z345 4)⟩,⟨Z1198,Z5194,Z1198,Z1198⟩,⟨Z2045,Z6036,Z2045,Z2045⟩,⟨(R u117 Z2847 117),Z6934,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z592 68),Z4220,(R (R Z7739 u52 52) u94 94),(R u68 Z592 68)⟩,⟨(R u91 Z1389 91),(R (R Z5353 u42 42) u106 106),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2252,Z6282,Z2252,Z2252⟩,⟨(R u121 Z3027 121),Z7078,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4558 u42 42) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u128 (R u96 Z1639 96) 128),Z5570,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2428,(R Z6526 u52 52),Z2428,Z2428⟩,⟨(R u128 Z3311 128),Z7244,(R u128 Z3311 128),(R u128 Z3311 128)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3647,(R Z7434 u94 94),(R u68 Z164 68)⟩,⟨Z1098,Z5080,Z1098,Z1098⟩,⟨Z1945,Z5816,Z1945,Z1945⟩,⟨(R u53 Z2735 53),(R Z6827 u52 52),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3873,(R Z7586 u52 52),(R u1 Z389 1)⟩,⟨Z1231,(R Z5252 u114 114),Z1231,Z1231⟩,⟨(R u103 Z2065 103),Z6092,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u128 Z2902 128),Z6966,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R u78 Z680 78),Z4278,Z7787,(R u78 Z680 78)⟩,⟨(R u96 (R u91 Z1425 91) 96),Z5383,(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2293,Z6326,Z2293,Z2293⟩,⟨(R u128 Z3090 128),(R Z7128 u94 94),(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩,⟨⟨Z887,(R (R Z4574 u42 42) u106 106),Z887,Z887⟩,⟨(R u65 Z1694 65),(R (R Z5668 u42 42) u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2465,Z6581,Z2465,Z2465⟩,⟨Z3375,Z7269,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3472,Z7302,(R u65 Z25 65)⟩,⟨(R u91 Z961 91),Z4614,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1805,(R (R Z5760 u42 42) u106 106),Z1805,Z1805⟩,⟨Z2495,Z6660,Z2495,Z2495⟩⟩,⟨⟨(R u65 Z214 65),Z3737,(R Z7459 u52 52),(R u65 Z214 65)⟩,⟨Z1135,Z5136,Z1135,Z1135⟩,⟨Z1975,(R Z5859 u114 114),Z1975,Z1975⟩,⟨(R u53 Z2756 53),Z6898,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u78 Z478 78),Z4142,Z7673,(R u78 Z478 78)⟩,⟨Z1302,Z5285,Z1302,Z1302⟩,⟨Z2189,Z6176,Z2189,Z2189⟩,⟨(R u121 Z2936 121),Z7005,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u15 Z711 15),Z4408,Z7843,(R u15 Z711 15)⟩,⟨(R Z1496 u94 94),Z5417,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2346,(R Z6394 u52 52),Z2346,Z2346⟩,⟨(R Z3182 u64 64),Z7181,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3540,(R Z7368 u52 52),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1013 68),Z4668,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1860 68),(R (R (R Z5776 u42 42) u106 106) u114 114),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2585,Z6717,Z2585,Z2585⟩⟩,⟨⟨Z277,Z3783,Z7483,Z277⟩,⟨Z1175,Z5168,Z1175,Z1175⟩,⟨(R u103 Z2022 103),(R Z5990 u94 94),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u53 Z2808 53),Z6917,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z563 4),Z4176,(R Z7721 u52 52),(R u4 Z563 4)⟩,⟨(R Z1340 u94 94),Z5310,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2228,Z6250,Z2228,Z2228⟩,⟨(R u57 Z2955 57),Z7042,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u15 Z729 15),Z4488,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u96 (R u91 Z1580 91) 96),Z5551,(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨(R Z2395 u106 106),Z6482,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u128 (R u96 Z3297 96) 128),Z7198,(R u128 (R u96 Z3297 96) 128),(R u128 (R u96 Z3297 96) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3599,Z7414,(R u4 Z151 4)⟩,⟨(R u117 Z1062 117),Z4730,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z5793,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R Z2715 u114 114),Z6788,(R Z2715 u114 114),(R Z2715 u114 114)⟩⟩,⟨⟨(R u4 Z352 4),Z3833,(R Z7526 u94 94),(R u4 Z352 4)⟩,⟨(R Z1208 u32 32),(R Z5202 u114 114),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R Z2051 u39 39),Z6042,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R (R Z2881 u52 52) u64 64),Z6938,(R (R Z2881 u52 52) u64 64),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨(R u15 Z612 15),Z4238,(R Z7755 u94 94),(R u15 Z612 15)⟩,⟨(R u91 Z1393 91),Z5361,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2266 u42 42),Z6294,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u121 Z3037 121),Z7086,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4562 u42 42) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u96 Z1649 96),(R Z5575 u114 114),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u103 Z2438 103),(R Z6546 u94 94),(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3325,(R Z7251 u94 94),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3675,Z7441,(R u68 Z168 68)⟩,⟨Z1103,Z5084,Z1103,Z1103⟩,⟨Z1954,Z5822,Z1954,Z1954⟩,⟨(R u117 Z2739 117),Z6835,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z415 65),Z3877,Z7624,(R u65 Z415 65)⟩,⟨(R u57 Z1253 57),Z5257,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2070,Z6114,Z2070,Z2070⟩,⟨Z2908,Z6977,Z2908,Z2908⟩⟩,⟨⟨(R u78 Z687 78),Z4287,(R Z7792 u52 52),(R u78 Z687 78)⟩,⟨(R u96 Z1431 96),Z5393,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2299,Z6334,Z2299,Z2299⟩,⟨(R u128 Z3097 128),(R Z7134 u94 94),(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩,⟨⟨Z911,(R (R Z4580 u42 42) u106 106),Z911,Z911⟩,⟨Z1718,Z5686,Z1718,Z1718⟩,⟨(R Z2475 u64 64),Z6590,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3382,Z7279,Z3382,Z3382⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3415,(R Z7285 u52 52),(R u1 Z9 1)⟩,⟨Z917,(R (R Z4585 u42 42) u106 106),Z917,Z917⟩,⟨(R (R Z1762 u106 106) u114 114),(R Z5697 u114 114),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨(R u128 Z2483 128),Z6610,(R u128 Z2483 128),(R u128 Z2483 128)⟩⟩,⟨⟨(R u68 Z173 68),Z3696,(R Z7447 u94 94),(R u68 Z173 68)⟩,⟨Z1118,Z5106,Z1118,Z1118⟩,⟨Z1963,Z5831,Z1963,Z1963⟩,⟨(R u117 Z2744 117),Z6853,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z427 65),Z3882,Z7639,(R u65 Z427 65)⟩,⟨(R u121 Z1271 121),(R (R Z5272 u42 42) u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2082,Z6138,Z2082,Z2082⟩,⟨(R u57 Z2922 57),Z6987,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4302,(R Z7810 u52 52),(R (R u78 Z699 78) u94 94)⟩,⟨(R u96 Z1439 96),Z5401,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2321,(R Z6342 u52 52),Z2321,Z2321⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7163,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3493,Z7338,(R u65 Z30 65)⟩,⟨(R u4 Z978 4),Z4632,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1825 4),(R (R Z5765 u42 42) u106 106),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u128 Z2500 128),Z6676,(R u128 Z2500 128),(R u128 Z2500 128)⟩⟩,⟨⟨Z244,Z3756,Z7468,Z244⟩,⟨Z1155,(R (R (R Z5151 u42 42) u106 106) u114 114),Z1155,Z1155⟩,⟨(R u103 Z2008 103),Z5869,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u53 Z2761 53),Z6905,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u91 Z529 91),(R (R Z4151 u42 42) u106 106),Z7679,(R u91 Z529 91)⟩,⟨Z1317,Z5290,Z1317,Z1317⟩,⟨Z2207,Z6210,Z2207,Z2207⟩,⟨(R u121 Z2941 121),Z7022,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u15 Z716 15),Z4417,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1507,Z5529,Z1507,Z1507⟩,⟨Z2356,Z6426,Z2356,Z2356⟩,⟨Z3231,(R Z7186 u52 52),Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3568,Z7399,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1027 53),Z4704,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1871,(R (R Z5781 u42 42) u106 106),Z1871,Z1871⟩,⟨Z2649,Z6756,Z2649,Z2649⟩⟩,⟨⟨(R u103 Z323 103),Z3801,Z7503,(R u103 Z323 103)⟩,⟨Z1180,Z5176,Z1180,Z1180⟩,⟨(R u103 Z2027 103),Z6010,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u117 Z2833 117),Z6925,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z580 68),Z4186,(R Z7728 u52 52),(R u68 Z580 68)⟩,⟨(R u91 Z1377 91),Z5331,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2238,Z6270,Z2238,Z2238⟩,⟨Z2999,Z7053,Z2999,Z2999⟩⟩,⟨⟨(R u15 Z767 15),Z4502,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u96 Z1588 96),Z5558,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2407,Z6502,Z2407,Z2407⟩,⟨(R u128 (R u96 Z3303 96) 128),Z7222,(R u128 (R u96 Z3303 96) 128),(R u128 (R u96 Z3303 96) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3620,Z7423,(R u4 Z156 4)⟩,⟨Z1070,(R (R Z5063 u42 42) u106 106),Z1070,Z1070⟩,⟨Z1926,Z5800,Z1926,Z1926⟩,⟨(R u53 Z2724 53),Z6800,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3859,Z7553,(R u68 Z367 68)⟩,⟨(R u96 Z1217 96),Z5228,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u103 Z2057 103),(R Z6062 u94 94),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u128 Z2893 128),Z6943,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u78 Z632 78),Z4258,(R Z7763 u94 94),(R u78 Z632 78)⟩,⟨(R (R Z1416 u27 27) u32 32),(R (R (R Z5376 u42 42) u106 106) u114 114),(R (R Z1416 u27 27) u32 32),(R (R Z1416 u27 27) u32 32)⟩,⟨Z2275,Z6308,Z2275,Z2275⟩,⟨Z3052,Z7107,Z3052,Z3052⟩⟩,⟨⟨Z859,(R (R (R Z4567 u42 42) u106 106) u114 114),Z859,Z859⟩,⟨Z1659,Z5585,Z1659,Z1659⟩,⟨Z2454,(R Z6558 u94 94),Z2454,Z2454⟩,⟨Z3352,Z7259,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3422,Z7295,(R u1 Z13 1)⟩,⟨(R Z941 u27 27),Z4592,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1779,Z5707,Z1779,Z1779⟩,⟨(R u128 Z2488 128),Z6630,(R u128 Z2488 128),(R u128 Z2488 128)⟩⟩,⟨⟨(R u1 Z180 1),Z3722,(R (R Z7451 u52 52) u94 94),(R u1 Z180 1)⟩,⟨Z1125,Z5112,Z1125,Z1125⟩,⟨Z1968,Z5835,Z1968,Z1968⟩,⟨(R u117 Z2749 117),Z6871,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z436,Z3886,(R Z7646 u94 94),Z436⟩,⟨(R u121 Z1279 121),(R (R Z5276 u42 42) u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2099 57),Z6154,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z2929 57),(R Z6992 u94 94),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z4374,Z7827,(R (R u78 Z703 78) u94 94)⟩,⟨Z1470,(R Z5407 u114 114),Z1470,Z1470⟩,⟨Z2330,Z6366,Z2330,Z2330⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7170 u52 52),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3501,(R Z7357 u94 94),(R u65 Z34 65)⟩,⟨(R u68 Z999 68),Z4642,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1836 4),(R (R Z5769 u42 42) u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6682 u52 52),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R Z254 u14 14),Z3762,Z7474,(R Z254 u14 14)⟩,⟨Z1161,(R (R Z5155 u42 42) u106 106),Z1161,Z1161⟩,⟨(R u103 Z2012 103),Z5962,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u117 Z2783 117),Z6909,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u4 Z548 4),Z4160,(R Z7693 u94 94),(R u4 Z548 4)⟩,⟨Z1330,Z5297,Z1330,Z1330⟩,⟨Z2216,Z6222,Z2216,Z2216⟩,⟨(R u121 Z2945 121),Z7028,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u15 Z720 15),(R (R Z4476 u42 42) u106 106),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R (R Z1524 u14 14) u32 32),(R (R Z5544 u42 42) u106 106),(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨(R u78 Z2378 78),Z6450,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R Z3235 u64 64),Z7191,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3585,Z7403,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1039 53),Z4715,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R Z1893 u39 39),(R (R Z5785 u42 42) u106 106),(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨Z2663,Z6774,Z2663,Z2663⟩⟩,⟨⟨(R u4 Z339 4),Z3823,Z7513,(R u4 Z339 4)⟩,⟨Z1189,Z5185,Z1189,Z1189⟩,⟨Z2041,(R Z6022 u52 52),Z2041,Z2041⟩,⟨(R u117 (R u103 Z2844 103) 117),Z6929,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4214 u42 42) u106 106),(R Z7736 u94 94),(R u68 Z587 68)⟩,⟨(R u91 Z1385 91),Z5337,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2242,Z6276,Z2242,Z2242⟩,⟨(R u57 Z3010 57),(R Z7072 u94 94),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z4509,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u91 Z1597 91),Z5565,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u15 Z2414 15),Z6518,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨(R u128 (R u96 Z3308 96) 128),(R Z7236 u52 52),(R u128 (R u96 Z3308 96) 128),(R u128 (R u96 Z3308 96) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3641,Z7430,(R u68 Z161 68)⟩,⟨Z1088,Z5076,Z1088,Z1088⟩,⟨Z1937,Z5809,Z1937,Z1937⟩,⟨(R u53 Z2729 53),Z6824,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3863,Z7575,(R u68 Z379 68)⟩,⟨Z1224,(R (R Z5248 u42 42) u106 106),Z1224,Z1224⟩,⟨(R u103 Z2061 103),Z6082,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2898,Z6950,Z2898,Z2898⟩⟩,⟨⟨Z645,(R (R Z4274 u42 42) u106 106),Z7783,Z645⟩,⟨(R u91 Z1422 91),(R (R Z5380 u42 42) u106 106),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2290 u106 106),Z6316,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u128 Z3083 128),Z7119,(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨Z879,(R (R Z4571 u42 42) u106 106),Z879,Z879⟩,⟨(R u1 Z1672 1),(R (R Z5665 u42 42) u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2459,Z6574,Z2459,Z2459⟩,⟨Z3359,(R Z7263 u52 52),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3467,Z7299,(R u65 Z20 65)⟩,⟨(R u91 Z954 91),Z4606,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1799,(R (R Z5757 u42 42) u106 106),Z1799,Z1799⟩,⟨(R u128 Z2492 128),Z6654,(R u128 Z2492 128),(R u128 Z2492 128)⟩⟩,⟨⟨(R u65 Z208 65),Z3729,Z7456,(R u65 Z208 65)⟩,⟨Z1129,Z5129,Z1129,Z1129⟩,⟨Z1972,Z5848,Z1972,Z1972⟩,⟨Z2753,Z6884,Z2753,Z2753⟩⟩,⟨⟨(R Z464 u42 42),Z4126,Z7657,(R Z464 u42 42)⟩,⟨Z1290,Z5282,Z1290,Z1290⟩,⟨(R u121 Z2126 121),Z6170,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2933 121),(R (R Z6999 u52 52) u94 94),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u15 Z708 15),Z4389,(R Z7835 u52 52),(R u15 Z708 15)⟩,⟨Z1485,Z5413,Z1485,Z1485⟩,⟨Z2342,Z6382,Z2342,Z2342⟩,⟨(R Z3179 u64 64),(R Z7178 u94 94),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3531,Z7365,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1008 68),Z4658,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1854 68),(R (R Z5773 u42 42) u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2581 u52 52),(R Z6702 u52 52),(R Z2581 u52 52),(R Z2581 u52 52)⟩⟩,⟨⟨(R u78 Z268 78),Z3778,Z7479,(R u78 Z268 78)⟩,⟨Z1167,Z5163,Z1167,Z1167⟩,⟨(R u103 Z2018 103),Z5978,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R Z2805 u114 114),Z6913,(R Z2805 u114 114),(R Z2805 u114 114)⟩⟩,⟨⟨(R u4 Z557 4),Z4171,Z7706,(R u4 Z557 4)⟩,⟨(R Z1337 u94 94),Z5303,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2222,Z6236,Z2222,Z2222⟩,⟨(R u57 Z2950 57),(R Z7034 u52 52),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u15 Z724 15),Z4484,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨Z1568,(R (R Z5548 u42 42) u106 106),Z1568,Z1568⟩,⟨(R u78 Z2389 78),Z6470,(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨(R u128 Z3247 128),Z7195,(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3593,Z7408,(R u4 Z145 4)⟩,⟨(R u117 Z1056 117),Z4722,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1907 117),Z5789,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2701,Z6784,Z2701,Z2701⟩⟩,⟨⟨(R u4 Z346 4),Z3829,(R Z7522 u94 94),(R u4 Z346 4)⟩,⟨(R Z1203 u32 32),(R (R Z5198 u42 42) u106 106),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2046,Z6038,Z2046,Z2046⟩,⟨(R u117 (R u103 Z2848 103) 117),Z6935,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨Z595,Z4224,(R (R Z7746 u52 52) u94 94),Z595⟩,⟨(R u91 Z1390 91),Z5355,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2259,Z6284,Z2259,Z2259⟩,⟨(R u121 Z3028 121),Z7079,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4559 u42 42) u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u96 Z1640 96),Z5571,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u103 Z2429 103),(R Z6534 u94 94),(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨Z3317,Z7245,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3649,Z7435,(R u68 Z165 68)⟩,⟨Z1099,Z5081,Z1099,Z1099⟩,⟨Z1946,(R Z5817 u114 114),Z1946,Z1946⟩,⟨(R u53 Z2736 53),Z6831,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u1 Z392 1),Z3874,Z7602,(R u1 Z392 1)⟩,⟨Z1235,Z5253,Z1235,Z1235⟩,⟨(R u103 Z2066 103),(R Z6094 u52 52),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u128 Z2903 128),(R Z6972 u94 94),(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R u78 Z682 78),Z4282,Z7788,(R u78 Z682 78)⟩,⟨(R u96 (R u91 Z1426 91) 96),Z5388,(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨(R Z2294 u106 106),Z6328,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3092,(R Z7131 u94 94),Z3092,Z3092⟩⟩,⟨⟨Z892,(R (R Z4575 u42 42) u106 106),Z892,Z892⟩,⟨Z1706,(R (R Z5669 u42 42) u106 106),Z1706,Z1706⟩,⟨Z2467,Z6582,Z2467,Z2467⟩,⟨Z3376,Z7274,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3473,Z7303,(R u65 Z26 65)⟩,⟨Z966,Z4616,Z966,Z966⟩,⟨(R u103 Z1808 103),(R (R Z5761 u42 42) u106 106),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u128 Z2496 128),Z6662,(R u128 Z2496 128),(R u128 Z2496 128)⟩⟩,⟨⟨(R u65 Z218 65),Z3738,Z7462,(R u65 Z218 65)⟩,⟨Z1137,Z5137,Z1137,Z1137⟩,⟨Z1976,(R Z5860 u114 114),Z1976,Z1976⟩,⟨(R u53 Z2757 53),(R Z6899 u52 52),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z490 u106 106),Z4143,Z7674,(R Z490 u106 106)⟩,⟨Z1305,(R Z5286 u114 114),Z1305,Z1305⟩,⟨Z2191,Z6182,Z2191,Z2191⟩,⟨(R u121 Z2937 121),Z7006,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u15 Z712 15),Z4413,(R Z7844 u52 52),(R u15 Z712 15)⟩,⟨(R Z1497 u94 94),(R (R Z5522 u42 42) u106 106),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2347,Z6402,Z2347,Z2347⟩,⟨Z3183,Z7182,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3546,Z7389,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1015 68),(R Z4675 u114 114),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1862 68),(R (R (R Z5777 u42 42) u106 106) u114 114),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2613,Z6719,Z2613,Z2613⟩⟩,⟨⟨Z281,Z3784,(R Z7484 u52 52),Z281⟩,⟨Z1176,Z5169,Z1176,Z1176⟩,⟨(R u103 Z2023 103),Z5994,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u53 Z2810 53),Z6920,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z564 4),Z4179,Z7723,(R u4 Z564 4)⟩,⟨(R u91 Z1370 91),Z5311,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2232,(R Z6254 u94 94),Z2232,Z2232⟩,⟨(R u121 Z2973 121),(R Z7043 u94 94),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u15 Z730 15),Z4494,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u96 Z1581 96),Z5552,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2401,Z6484,Z2401,Z2401⟩,⟨(R u128 Z3298 128),Z7199,(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3601,Z7418,(R u4 Z152 4)⟩,⟨(R u117 Z1064 117),Z4731,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1914 117),Z5794,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R Z2716 u114 114),Z6789,(R Z2716 u114 114),(R Z2716 u114 114)⟩⟩,⟨⟨(R u4 Z353 4),Z3835,(R Z7527 u94 94),(R u4 Z353 4)⟩,⟨(R u96 Z1210 96),Z5204,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R Z2052 u39 39),Z6044,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R Z2883 u64 64),Z6939,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u15 Z613 15),Z4240,(R Z7756 u94 94),(R u15 Z613 15)⟩,⟨Z1394,Z5362,Z1394,Z1394⟩,⟨Z2267,Z6297,Z2267,Z2267⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7087,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4563 u42 42) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z5576 u114 114),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2439,(R Z6548 u94 94),Z2439,Z2439⟩,⟨Z3331,(R Z7252 u94 94),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3677,(R Z7442 u52 52),(R u68 Z169 68)⟩,⟨Z1105,Z5086,Z1105,Z1105⟩,⟨Z1957,(R Z5826 u114 114),Z1957,Z1957⟩,⟨(R u117 Z2740 117),(R Z6839 u94 94),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z418 65),Z3878,(R Z7625 u52 52),(R u65 Z418 65)⟩,⟨(R u57 Z1254 57),(R (R Z5268 u42 42) u106 106),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2071,Z6122,Z2071,Z2071⟩,⟨(R u57 Z2914 57),Z6978,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4291 u114 114),(R Z7794 u52 52),(R u78 Z689 78)⟩,⟨(R u96 Z1432 96),Z5395,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2316,Z6336,Z2316,Z2316⟩,⟨Z3098,(R (R Z7135 u52 52) u94 94),Z3098,Z3098⟩⟩,⟨⟨(R Z913 u114 114),(R (R Z4581 u42 42) u106 106),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1724,(R Z5687 u114 114),Z1724,Z1724⟩,⟨(R Z2477 u64 64),Z6592,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3384,Z7280,Z3384,Z3384⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3417,Z7287,(R u1 Z10 1)⟩,⟨Z924,(R (R Z4586 u42 42) u106 106),Z924,Z924⟩,⟨(R (R Z1763 u106 106) u114 114),Z5701,(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨Z2484,Z6614,Z2484,Z2484⟩⟩,⟨⟨(R u68 Z174 68),Z3716,(R Z7448 u94 94),(R u68 Z174 68)⟩,⟨Z1121,Z5107,Z1121,Z1121⟩,⟨Z1964,Z5832,Z1964,Z1964⟩,⟨(R u117 Z2745 117),Z6860,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z428 65),Z3883,Z7640,(R u65 Z428 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5273 u42 42) u106 106),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2083,Z6146,Z2083,Z2083⟩,⟨(R u57 Z2926 57),Z6988,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u78 Z700 78),Z4306,Z7812,(R u78 Z700 78)⟩,⟨Z1447,Z5402,Z1447,Z1447⟩,⟨Z2322,Z6354,Z2322,Z2322⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7164,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3495,Z7348,(R u65 Z31 65)⟩,⟨(R u4 Z982 4),Z4634,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1827 4),(R (R Z5766 u42 42) u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2502,Z6677,Z2502,Z2502⟩⟩,⟨⟨(R Z249 u14 14),Z3758,Z7469,(R Z249 u14 14)⟩,⟨Z1156,(R (R Z5152 u42 42) u106 106),Z1156,Z1156⟩,⟨(R u103 Z2009 103),Z5872,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u53 Z2762 53),Z6906,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u91 Z535 91),(R (R Z4152 u42 42) u106 106),Z7682,(R u91 Z535 91)⟩,⟨Z1322,Z5291,Z1322,Z1322⟩,⟨Z2210,Z6212,Z2210,Z2210⟩,⟨(R u121 Z2942 121),Z7023,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u15 Z717 15),Z4419,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1509,Z5530,Z1509,Z1509⟩,⟨Z2362,Z6434,Z2362,Z2362⟩,⟨(R Z3232 u64 64),Z7188,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3581,Z7400,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1032 53),Z4710,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u53 Z1879 53),(R (R Z5782 u42 42) u106 106),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2660,Z6758,Z2660,Z2660⟩⟩,⟨⟨(R Z328 u79 79),Z3803,Z7507,(R Z328 u79 79)⟩,⟨Z1181,Z5177,Z1181,Z1181⟩,⟨(R u103 Z2028 103),Z6014,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u117 (R u103 Z2835 103) 117),Z6926,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u68 Z581 68),Z4187,(R Z7730 u52 52),(R u68 Z581 68)⟩,⟨(R u91 Z1379 91),Z5332,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2239,Z6272,Z2239,Z2239⟩,⟨(R u57 Z3000 57),Z7068,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4504,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u91 Z1590 91),Z5559,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u15 Z2408 15),Z6510,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨(R u128 Z3304 128),Z7224,(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3633,Z7425,(R u4 Z157 4)⟩,⟨Z1076,Z5071,Z1076,Z1076⟩,⟨Z1929,Z5801,Z1929,Z1929⟩,⟨(R u53 Z2725 53),Z6801,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3860,Z7557,(R u68 Z372 68)⟩,⟨(R u96 Z1219 96),Z5231,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u103 Z2058 103),Z6070,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u128 Z2894 128),(R Z6944 u52 52),(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u78 Z633 78),Z4266,(R (R Z7766 u52 52) u94 94),(R u78 Z633 78)⟩,⟨(R (R Z1419 u27 27) u32 32),(R (R Z5377 u42 42) u106 106),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2276,(R Z6310 u94 94),Z2276,Z2276⟩,⟨(R (R Z3073 u52 52) u64 64),(R Z7108 u94 94),(R (R Z3073 u52 52) u64 64),(R (R Z3073 u52 52) u64 64)⟩⟩,⟨⟨Z864,(R (R (R Z4568 u42 42) u106 106) u114 114),Z864,Z864⟩,⟨(R u1 Z1663 1),Z5586,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2455,(R Z6560 u94 94),Z2455,Z2455⟩,⟨Z3353,Z7260,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3424,Z7296,(R u1 Z14 1)⟩,⟨(R u91 Z945 91),Z4596,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R Z1787 u39 39),(R (R Z5753 u42 42) u106 106),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2489,Z6634,Z2489,Z2489⟩⟩,⟨⟨(R u65 Z202 65),Z3725,Z7453,(R u65 Z202 65)⟩,⟨(R Z1126 u94 94),Z5113,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1969,Z5837,Z1969,Z1969⟩,⟨(R u117 Z2750 117),Z6874,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z440,Z3926,(R Z7647 u94 94),Z440⟩,⟨(R u121 Z1280 121),Z5277,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2121 121),Z6158,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2930 121),(R Z6996 u94 94),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z4376,(R Z7828 u52 52),(R (R u78 Z704 78) u94 94)⟩,⟨Z1471,Z5409,Z1471,Z1471⟩,⟨Z2332,Z6370,Z2332,Z2332⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7173,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3503,(R Z7358 u94 94),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1002 68),Z4644,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1848 68),(R (R Z5770 u42 42) u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6690,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u78 Z262 78),Z3763,Z7475,(R u78 Z262 78)⟩,⟨Z1163,(R (R Z5156 u42 42) u106 106),Z1163,Z1163⟩,⟨(R u103 Z2013 103),Z5966,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u117 Z2787 117),Z6910,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z551 4),Z4162,(R Z7694 u94 94),(R u4 Z551 4)⟩,⟨Z1334,(R Z5300 u114 114),Z1334,Z1334⟩,⟨Z2219,Z6224,Z2219,Z2219⟩,⟨Z2946,(R Z7029 u52 52),Z2946,Z2946⟩⟩,⟨⟨(R u15 Z721 15),Z4478,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R (R Z1526 u14 14) u32 32),(R (R (R Z5545 u42 42) u106 106) u114 114),(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨Z2382,(R Z6454 u94 94),Z2382,Z2382⟩,⟨Z3237,(R Z7192 u94 94),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3586,Z7404,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1041 53),Z4716,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u117 (R u103 Z1900 103) 117),(R (R Z5786 u42 42) u106 106),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨Z2665,Z6779,Z2665,Z2665⟩⟩,⟨⟨(R u4 Z340 4),Z3826,Z7516,(R u4 Z340 4)⟩,⟨Z1192,Z5190,Z1192,Z1192⟩,⟨Z2042,Z6030,Z2042,Z2042⟩,⟨(R u117 Z2845 117),(R Z6930 u52 52),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4216 u42 42) u106 106),(R Z7737 u94 94),(R u68 Z589 68)⟩,⟨(R u91 Z1386 91),Z5338,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2248,Z6278,Z2248,Z2248⟩,⟨(R u57 Z3011 57),Z7073,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),(R (R Z4554 u42 42) u106 106),(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u96 Z1637 96),(R Z5566 u114 114),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u15 Z2417 15),Z6522,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨(R u128 (R u96 Z3309 96) 128),Z7239,(R u128 (R u96 Z3309 96) 128),(R u128 (R u96 Z3309 96) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3642,Z7431,(R u68 Z162 68)⟩,⟨Z1090,(R (R Z5078 u42 42) u106 106),Z1090,Z1090⟩,⟨Z1939,Z5812,Z1939,Z1939⟩,⟨(R u53 Z2731 53),Z6825,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z384,Z3866,(R Z7576 u52 52),Z384⟩,⟨(R u96 Z1226 96),Z5250,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u103 Z2062 103),Z6086,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u128 Z2899 128),Z6956,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R Z651 u79 79),(R (R Z4275 u42 42) u106 106),Z7784,(R Z651 u79 79)⟩,⟨(R u91 Z1423 91),(R (R Z5381 u42 42) u106 106),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2291 u106 106),Z6318,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u128 Z3084 128),Z7122,(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩,⟨⟨Z882,(R (R Z4572 u42 42) u106 106),Z882,Z882⟩,⟨(R u65 Z1689 65),(R (R (R Z5666 u42 42) u106 106) u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2461,Z6578,Z2461,Z2461⟩,⟨Z3372,Z7266,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3470,Z7300,(R u65 Z21 65)⟩,⟨Z956,Z4608,Z956,Z956⟩,⟨(R u103 Z1802 103),(R (R Z5758 u42 42) u106 106),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2493,Z6656,Z2493,Z2493⟩⟩,⟨⟨(R u65 Z212 65),Z3733,Z7457,(R u65 Z212 65)⟩,⟨Z1132,Z5130,Z1132,Z1132⟩,⟨Z1973,Z5849,Z1973,Z1973⟩,⟨(R u53 Z2754 53),Z6885,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z4127,(R Z7665 u52 52),(R (R Z466 u14 14) u42 42)⟩,⟨Z1299,Z5283,Z1299,Z1299⟩,⟨(R u121 Z2128 121),Z6172,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2934 121),Z7003,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u15 Z709 15),Z4391,Z7837,(R u15 Z709 15)⟩,⟨Z1487,Z5415,Z1487,Z1487⟩,⟨Z2344,Z6386,Z2344,Z2344⟩,⟨(R Z3180 u64 64),Z7179,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3534,Z7366,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1010 68),Z4660,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1857 68),(R (R (R Z5774 u42 42) u106 106) u114 114),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R Z2582 u52 52),(R Z6704 u52 52),(R Z2582 u52 52),(R Z2582 u52 52)⟩⟩,⟨⟨(R u78 Z269 78),Z3780,Z7480,(R u78 Z269 78)⟩,⟨Z1169,Z5164,Z1169,Z1169⟩,⟨(R u103 Z2020 103),Z5982,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2806,Z6914,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z560 4),Z4174,Z7708,(R u4 Z560 4)⟩,⟨Z1338,Z5308,Z1338,Z1338⟩,⟨Z2224,Z6242,Z2224,Z2224⟩,⟨(R u57 Z2951 57),Z7037,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u15 Z725 15),Z4486,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u15 Z1569 15),(R (R Z5549 u42 42) u106 106),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u78 Z2390 78),Z6474,(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨Z3263,Z7196,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3595,(R Z7409 u52 52),(R u4 Z146 4)⟩,⟨(R u117 Z1058 117),Z4724,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z5790 u114 114),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R Z2713 u114 114),Z6785,(R Z2713 u114 114),(R Z2713 u114 114)⟩⟩,⟨⟨(R u4 Z347 4),Z3830,(R Z7523 u94 94),(R u4 Z347 4)⟩,⟨Z1205,Z5200,Z1205,Z1205⟩,⟨Z2047,Z6040,Z2047,Z2047⟩,⟨Z2859,(R Z6936 u94 94),Z2859,Z2859⟩⟩,⟨⟨Z599,Z4226,(R Z7751 u94 94),Z599⟩,⟨(R u91 Z1391 91),Z5356,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2261,(R Z6286 u52 52),Z2261,Z2261⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7080 u52 52),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4560 u42 42) u106 106),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u128 (R u96 Z1641 96) 128),(R Z5573 u114 114),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R u103 Z2432 103),(R Z6538 u94 94),(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨Z3319,(R Z7246 u52 52),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3651,Z7439,(R u68 Z166 68)⟩,⟨Z1100,(R Z5082 u114 114),Z1100,Z1100⟩,⟨Z1948,Z5819,Z1948,Z1948⟩,⟨(R u117 Z2737 117),Z6833,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u1 Z395 1),Z3875,(R Z7621 u52 52),(R u1 Z395 1)⟩,⟨(R u57 Z1242 57),Z5255,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2067,Z6102,Z2067,Z2067⟩,⟨Z2904,Z6973,Z2904,Z2904⟩⟩,⟨⟨(R u78 Z683 78),Z4283,(R Z7789 u52 52),(R u78 Z683 78)⟩,⟨(R u96 (R u91 Z1427 91) 96),Z5389,(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨Z2295,Z6330,Z2295,Z2295⟩,⟨(R u128 Z3095 128),(R Z7132 u94 94),(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩,⟨⟨Z895,(R (R Z4576 u42 42) u106 106),Z895,Z895⟩,⟨Z1712,(R (R Z5670 u42 42) u106 106),Z1712,Z1712⟩,⟨Z2469,Z6584,Z2469,Z2469⟩,⟨Z3378,Z7275,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3488,Z7304,(R u65 Z27 65)⟩,⟨Z970,Z4622,Z970,Z970⟩,⟨Z1815,(R (R (R Z5762 u42 42) u106 106) u114 114),Z1815,Z1815⟩,⟨(R u128 Z2497 128),Z6664,(R u128 Z2497 128),(R u128 Z2497 128)⟩⟩,⟨⟨(R u65 Z219 65),Z3739,Z7464,(R u65 Z219 65)⟩,⟨Z1146,(R (R Z5148 u42 42) u106 106),Z1146,Z1146⟩,⟨(R u103 Z2004 103),(R Z5862 u114 114),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u53 Z2758 53),Z6901,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z493,Z4144,Z7675,Z493⟩,⟨Z1310,Z5287,Z1310,Z1310⟩,⟨Z2194,Z6186,Z2194,Z2194⟩,⟨(R u121 Z2938 121),(R Z7007 u52 52),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u15 Z713 15),Z4414,(R Z7846 u52 52),(R u15 Z713 15)⟩,⟨(R Z1498 u94 94),Z5524,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2348,(R Z6410 u94 94),Z2348,Z2348⟩,⟨(R u128 Z3196 128),Z7183,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩⟩,⟨⟨⟨Z88,Z3547,Z7392,Z88⟩,⟨(R u68 Z1016 68),(R Z4678 u114 114),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1863 68),(R (R (R Z5778 u42 42) u106 106) u114 114),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R Z2634 u52 52),(R Z6721 u94 94),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u15 Z289 15),Z3786,(R Z7486 u52 52),(R u15 Z289 15)⟩,⟨Z1177,Z5170,Z1177,Z1177⟩,⟨(R u103 Z2024 103),Z5998,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u53 Z2817 53),Z6921,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z566 4),Z4182,Z7724,(R u4 Z566 4)⟩,⟨(R u91 Z1372 91),Z5312,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2233,Z6258,Z2233,Z2233⟩,⟨(R u121 Z2976 121),Z7048,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u15 Z731 15),Z4495,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u96 Z1583 96),(R Z5553 u114 114),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2402,(R Z6486 u52 52),Z2402,Z2402⟩,⟨(R u128 (R u96 Z3299 96) 128),(R Z7200 u52 52),(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3602,Z7419,(R u4 Z153 4)⟩,⟨(R u117 Z1065 117),Z4732,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1917 117),Z5795,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2717,Z6790,Z2717,Z2717⟩⟩,⟨⟨(R u68 Z361 68),Z3837,(R Z7528 u94 94),(R u68 Z361 68)⟩,⟨Z1212,Z5206,Z1212,Z1212⟩,⟨(R Z2053 u39 39),Z6046,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R (R Z2884 u52 52) u64 64),Z6940,(R (R Z2884 u52 52) u64 64),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨(R u15 Z614 15),Z4242,(R (R Z7757 u52 52) u94 94),(R u15 Z614 15)⟩,⟨Z1409,(R (R Z5373 u42 42) u106 106),Z1409,Z1409⟩,⟨(R Z2268 u42 42),Z6298,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u121 Z3039 121),Z7089,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4564 u42 42) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u128 (R u96 Z1651 96) 128),Z5582,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R u103 Z2441 103),(R Z6550 u94 94),(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨Z3337,(R Z7253 u94 94),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3690,(R Z7444 u94 94),(R u68 Z170 68)⟩,⟨Z1108,Z5087,Z1108,Z1108⟩,⟨Z1959,(R Z5827 u114 114),Z1959,Z1959⟩,⟨(R u117 Z2741 117),(R Z6843 u94 94),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z421 65),Z3879,(R Z7630 u52 52),(R u65 Z421 65)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z5269 u42 42) u106 106),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2072,Z6126,Z2072,Z2072⟩,⟨(R u57 Z2917 57),Z6979,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u78 Z691 78),Z4295,(R Z7801 u52 52),(R u78 Z691 78)⟩,⟨(R u96 Z1433 96),Z5396,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2318,Z6338,Z2318,Z2318⟩,⟨Z3102,Z7140,Z3102,Z3102⟩⟩,⟨⟨(R Z914 u114 114),(R (R Z4582 u42 42) u106 106),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R Z1734 u42 42),Z5691,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2478 u64 64),(R Z6594 u52 52),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3385,(R Z7281 u52 52),Z3385,Z3385⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38308 ok38308)
