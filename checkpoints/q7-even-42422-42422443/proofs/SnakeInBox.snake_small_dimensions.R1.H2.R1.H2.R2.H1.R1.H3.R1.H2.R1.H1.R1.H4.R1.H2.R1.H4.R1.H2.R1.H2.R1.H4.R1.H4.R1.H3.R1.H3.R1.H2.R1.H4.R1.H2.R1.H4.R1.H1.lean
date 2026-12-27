import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1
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
private def s35741 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1148555360443547838) (lf 101164599672846) (lf 90117)) (node (lf 88253503491431971867082756) (lf 112159112134714) (lf 7969876242132420296752) (lf 88253503491431971867082756)) (node (lf 7047028805) (lf 131948912001076) (lf 7047028805) (lf 7047028805)) (node (lf 123710025179345) (lf 1130504671069667342) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 1384601) (lf 3178809) (lf 8191345242015231868948) (lf 1384601)) (node (lf 95668988559498) (lf 1035947769988956250) (lf 8191345275000580702288) (lf 95668988559498)) (node (lf 14027382927) (lf 8412679167994082541622) (lf 14027382927) (lf 14027382927)) (node (lf 62129454227529) (lf 990879885596262432) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 14161191059) (lf 3424615) (lf 8191327228716233981974) (lf 14161191059)) (node (lf 31339638579221) (lf 1080963973643681836) (lf 31339638579221) (lf 31339638579221)) (node (lf 102762974726248130400632900) (lf 1117019159478976570) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 131957302001868) (lf 1044959921408114758) (lf 131957302001868) (lf 131957302001868))) (node (node (lf 14832328853) (lf 918829990421299246) (lf 8560172043696106668064) (lf 14832328853)) (node (lf 1564735) (lf 8412535048407959912494) (lf 1564735) (lf 1564735)) (node (lf 12765570287955625001034) (lf 1144034166481567830) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 2007157) (lf 7969876222341210996748) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1138823) (lf 3244301) (lf 8560289127390813863950) (lf 1138823)) (node (lf 88859811084653856798556166) (lf 112159246417996) (lf 7231979461982978293816) (lf 88859811084653856798556166)) (node (lf 6107521091) (lf 136347495596084) (lf 6107521091) (lf 6107521091)) (node (lf 811075) (lf 1022435872601735188) (lf 811075) (lf 811075))) (node (node (lf 11476885643) (lf 3260741) (lf 6125039690877872898070) (lf 11476885643)) (node (lf 91277957943850287122169894) (lf 139653009899527) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 62127843418185) (lf 8486529194683838267446) (lf 62127843418185) (lf 62127843418185)) (node (lf 132506789388457) (lf 1044959919126413348) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 5838659603) (lf 3391859) (lf 87971265249306) (lf 5838659603)) (node (lf 34638307581975) (lf 1026932871938015276) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311441748167) (lf 8855401037858544992332) (lf 119311441748167) (lf 119311441748167)) (node (lf 62129856913489) (lf 16846094424) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 2214813711) (lf 139649654775854) (lf 8560289137286418513952) (lf 2214813711)) (node (lf 1515697) (lf 8265060175009817395246) (lf 1515697) (lf 1515697)) (node (lf 53332555817037) (lf 1144037465284935770) (lf 53332555817037) (lf 53332555817037)) (node (lf 8121147447) (lf 81373390077966) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1155205) (lf 3522847) (lf 7231844334202947633172) (lf 1155205)) (node (lf 1384489) (lf 123151745449991) (lf 7969876249829001691198) (lf 1384489)) (node (lf 42336231399437) (lf 1117018059967332404) (lf 42336231399437) (lf 42336231399437)) (node (lf 130307497435301) (lf 1022438071759241238) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 11745222795) (lf 3424597) (lf 6789149499130388987926) (lf 11745222795)) (node (lf 8781442908838841073806) (lf 139653412872294) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16175079633) (lf 1080976068271767610) (lf 16175079633) (lf 16175079633)) (node (lf 811083) (lf 1022435874480783408) (lf 811083) (lf 811083))) (node (node (lf 5972893719) (lf 3416479) (lf 8191327230915257237530) (lf 5972893719)) (node (lf 135802505322647) (lf 1026940568519524396) (lf 135802505322647) (lf 135802505322647)) (node (lf 9076770979996205891734) (lf 1144046260438564940) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 132506789224625) (lf 7674485122781442850828) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 6375530511) (lf 131950321729588) (lf 108862657576996) (lf 6375530511)) (node (lf 55531042021443) (lf 8265123225404600696878) (lf 55531042021443) (lf 55531042021443)) (node (lf 6510338139) (lf 1144046262049177700) (lf 6510338139) (lf 6510338139)) (node (lf 66528440295481) (lf 6493947546356924235790) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 335889) (lf 3457325) (lf 7969822183543728963604) (lf 335889)) (node (lf 12416524453) (lf 981902375571374166) (lf 8117504248913009967172) (lf 12416524453)) (node (lf 114912724033677) (lf 918834385179476022) (lf 114912724033677) (lf 114912724033677)) (node (lf 131407143297191) (lf 1022435873004388378) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14026940559) (lf 3473755) (lf 7969849206241004863510) (lf 14026940559)) (node (lf 11879702673) (lf 5637570604) (lf 11879702673) (lf 11879702673)) (node (lf 6107586579) (lf 139652338729018) (lf 6107586579) (lf 6107586579)) (node (lf 2056363) (lf 12348842040) (lf 2056363) (lf 2056363))) (node (node (lf 7969822190145161576596) (lf 100059182366727) (lf 7969786161343779700768) (lf 7969822190145161576596)) (node (lf 94300641405253634983526424) (lf 139654620708908) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 136904298930391) (lf 1117015860944044116) (lf 136904298930391) (lf 136904298930391)) (node (lf 2023669) (lf 8117288045344570212364) (lf 2023669) (lf 2023669))) (node (node (lf 2617548835) (lf 1026920777309929477) (lf 107763280150566) (lf 2617548835)) (node (lf 56630687899719) (lf 918834384642424884) (lf 56630687899719) (lf 56630687899719)) (node (lf 53332690051153) (lf 1022435872064864268) (lf 53332690051153) (lf 53332690051153)) (node (lf 1121531563521933496) (lf 8117288046444081840142) (lf 1121531563521933496) (lf 1121531563521933496))))) (node (node (node (node (lf 548871) (lf 3227907) (lf 8191210130727875624974) (lf 548871)) (node (lf 88255274414894044227608580) (lf 123154228576314) (lf 8560181059691454447664) (lf 88255274414894044227608580)) (node (lf 13490512069) (lf 963882476215304244) (lf 13490512069) (lf 13490512069)) (node (lf 123709890961569) (lf 1044959917650018318) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 1138699) (lf 3309881) (lf 5903651740395191353366) (lf 1138699)) (node (lf 11068262641749675245580) (lf 1117012563281772634) (lf 8191345279398627213400) (lf 11068262641749675245580)) (node (lf 14966939847) (lf 1144031965310795830) (lf 14966939847) (lf 14966939847)) (node (lf 66528037642281) (lf 1044959918857977888) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 12013756563) (lf 3359083) (lf 8560289131788860375062) (lf 12013756563)) (node (lf 11363716797751741530132) (lf 5637619756) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1761367) (lf 139654620708922) (lf 1761367) (lf 1761367)) (node (lf 7449927727) (lf 1022438075651555408) (lf 7449927727) (lf 7449927727))) (node (node (lf 10805747853) (lf 963865986695086126) (lf 8560181050895361425440) (lf 10805747853)) (node (lf 4228309039) (lf 1144014372587618350) (lf 4228309039) (lf 4228309039)) (node (lf 12765570287405265141786) (lf 8486529212276024311894) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 8121131061) (lf 108861046964236) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 1204363) (lf 3162383) (lf 5903633724897170210836) (lf 1204363)) (node (lf 100616656707747) (lf 1035940073541779532) (lf 7674728341350577111096) (lf 100616656707747)) (node (lf 13758980291) (lf 1035945568885194804) (lf 13758980291) (lf 13758980291)) (node (lf 1859779) (lf 16845537300) (lf 1859779) (lf 1859779))) (node (node (lf 9887652990688889487364) (lf 3227975) (lf 7231844335302459260950) (lf 9887652990688889487364)) (node (lf 97318524510351) (lf 1080989263820882020) (lf 97318524510351) (lf 97318524510351)) (node (lf 62128917192721) (lf 8855473083357955145782) (lf 62128917192721) (lf 62128917192721)) (node (lf 136905372803241) (lf 1022418281623388198) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 118207768879251) (lf 3539315) (lf 6789194537325686030362) (lf 118207768879251)) (node (lf 93696104730988573316399126) (lf 119852807913516) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 122610110881943) (lf 8412697194487219961932) (lf 122610110881943) (lf 122610110881943)) (node (lf 62129454063665) (lf 16846127196) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 4228128791) (lf 8925954100) (lf 6789194542823244169252) (lf 4228128791)) (node (lf 104465954111648) (lf 981880382318870574) (lf 104465954111648) (lf 104465954111648)) (node (lf 6241869901) (lf 1144046261378089050) (lf 6241869901) (lf 6241869901)) (node (lf 13798705064517816729654) (lf 6124994650483552600078) (lf 13798705064517816729654) (lf 13798705064517816729654)))) (node (node (node (lf 1105927) (lf 3359011) (lf 8191075026037589147668) (lf 1105927)) (node (lf 7046766631) (lf 125353386082388) (lf 114361960628286) (lf 7046766631)) (node (lf 51132727140365) (lf 139653412601908) (lf 51132727140365) (lf 51132727140365)) (node (lf 8707908163813707907236) (lf 15234940950) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 2214731791) (lf 3408215) (lf 8560036930209727168534) (lf 2214731791)) (node (lf 1450033) (lf 139654620815480) (lf 1450033) (lf 1450033)) (node (lf 132505178579145) (lf 119852807913530) (lf 132505178579145) (lf 132505178579145)) (node (lf 1958125) (lf 11811971120) (lf 1958125) (lf 1958125))) (node (node (lf 3825475609) (lf 3539325) (lf 122056126218266) (lf 3825475609)) (node (lf 9076653869361651925142) (lf 1035951066443415596) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287348821) (lf 1035945568885194836) (lf 53332287348821) (lf 53332287348821)) (node (lf 1085498367919390896) (lf 7231790286609372577804) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10551960982613844508694) (lf 17046741044) (lf 8191345250811324891172) (lf 10551960982613844508694)) (node (lf 97926090784102505085681668) (lf 1144034163797213230) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15101321435) (lf 1144050660229972070) (lf 15101321435) (lf 15101321435)) (node (lf 13872496543863466164280) (lf 7305604285601620901902) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1106053) (lf 3440943) (lf 7231979442191768993812) (lf 1106053)) (node (lf 15637881001) (lf 1026938371845161046) (lf 122058944790596) (lf 15637881001)) (node (lf 130306960629957) (lf 8412634131997808754742) (lf 130306960629957) (lf 130306960629957)) (node (lf 8781695141208057757862) (lf 1044959918455324698) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 14027071633) (lf 3408225) (lf 7305793441184017317910) (lf 14027071633)) (node (lf 16174686353) (lf 126450682724396) (lf 16174686353) (lf 16174686353)) (node (lf 14698569923) (lf 1080983764853276730) (lf 14698569923) (lf 14698569923)) (node (lf 7584194661) (lf 1022435875420307518) (lf 7584194661) (lf 7584194661))) (node (node (lf 6107389979) (lf 123151745122309) (lf 7674674284960909033504) (lf 6107389979)) (node (lf 12416639129) (lf 95663149187118) (lf 12416639129) (lf 12416639129)) (node (lf 136904298930377) (lf 1117018059967332436) (lf 136904298930377) (lf 136904298930377)) (node (lf 2007219) (lf 7231871351402665394188) (lf 2007219) (lf 2007219))) (node (node (lf 11208532131) (lf 1035927978913873974) (lf 118758396592166) (lf 11208532131)) (node (lf 98531217821732469624815622) (lf 1008906378532012084) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 53332689952801) (lf 1044959917515800588) (lf 53332689952801) (lf 53332689952801)) (node (lf 1121530463204868280) (lf 6493992582353198022670) (lf 1121530463204868280) (lf 1121530463204868280))))) (node (node (node (node (lf 286739) (lf 3178761) (lf 107761669537806) (lf 286739)) (node (lf 1026913085091496068) (lf 131950455947322) (lf 114361021104176) (lf 1026913085091496068)) (node (lf 14027399365) (lf 1117004865827602484) (lf 14027399365) (lf 14027399365)) (node (lf 8302034753247350751392) (lf 1022405086275698708) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 5033385995) (lf 3473723) (lf 7010456384819777716246) (lf 5033385995)) (node (lf 11068532859376786243596) (lf 139652607197191) (lf 122060555403356) (lf 11068532859376786243596)) (node (lf 1071978771065159878) (lf 8855419040162426601526) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 136904835916005) (lf 1022413883442593828) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 46732801155093) (lf 3539307) (lf 6789122479731647971354) (lf 46732801155093)) (node (lf 31339772796967) (lf 126450682773548) (lf 31339772796967) (lf 31339772796967)) (node (lf 48934106488855) (lf 1026932871938080844) (lf 48934106488855) (lf 48934106488855)) (node (lf 16175194287) (lf 15235416144) (lf 16175194287) (lf 16175194287))) (node (node (lf 14832377997) (lf 1008901983103090734) (lf 8191291205416773091360) (lf 14832377997)) (node (lf 140200551833775) (lf 981880382318657582) (lf 140200551833775) (lf 140200551833775)) (node (lf 122610245001371) (lf 1144040763551432790) (lf 122610245001371) (lf 122610245001371)) (node (lf 7852564565) (lf 122055186694156) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 1597587) (lf 3277077) (lf 82473304375316) (lf 1597587)) (node (lf 127005338427555) (lf 139651668025420) (lf 8117504242315940200504) (lf 127005338427555)) (node (lf 1794251) (lf 1008926169741606964) (lf 1794251) (lf 1794251)) (node (lf 107598678076773038304280644) (lf 1022408384944848918) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 13758505101) (lf 3342667) (lf 8117288050842128351254) (lf 13758505101)) (node (lf 131403519221903) (lf 139653278638180) (lf 131403519221903) (lf 131403519221903)) (node (lf 12396716473473078722576) (lf 1144046258962169910) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 9150634525732254580904) (lf 1022435873809694758) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 963853893275631750) (lf 3408249) (lf 96767358402586) (lf 963853893275631750)) (node (lf 105015777091735) (lf 136347495596076) (lf 105015777091735) (lf 105015777091735)) (node (lf 122609976631447) (lf 1144037464345411660) (lf 122609976631447) (lf 122609976631447)) (node (lf 13577312605488510795824) (lf 15570108515) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 6375858209) (lf 8926167092) (lf 8117396144929766834212) (lf 6375858209)) (node (lf 97322144410151951708749891) (lf 1080959575597416494) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 6241820749) (lf 1144039664710877280) (lf 6241820749) (lf 6241820749)) (node (lf 16712130743) (lf 7231799294908138962958) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 581639) (lf 3309861) (lf 8117306064141126238228) (lf 581639)) (node (lf 3825606697) (lf 136348368306260) (lf 8191345265104976052286) (lf 3825606697)) (node (lf 100344827939107644646129676) (lf 918834384642457654) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 65427989127207) (lf 1022407285701640218) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 3288473613) (lf 3178841) (lf 8191147084731138834454) (lf 3288473613)) (node (lf 62125695688721) (lf 981880382318559276) (lf 62125695688721) (lf 62125695688721)) (node (lf 132506252353737) (lf 136347495596090) (lf 132506252353737) (lf 132506252353737)) (node (lf 1941675) (lf 1130507972423172152) (lf 1941675) (lf 1941675))) (node (node (lf 10805780631) (lf 8926167047) (lf 7969732118148251156512) (lf 10805780631)) (node (lf 1515577) (lf 1035953265466703916) (lf 1515577) (lf 1515577)) (node (lf 66526963769429) (lf 1008926169741606996) (lf 66526963769429) (lf 66526963769429)) (node (lf 958547) (lf 7674521151578461880332) (lf 958547) (lf 958547))) (node (node (lf 1297089471455625232) (lf 918834388467810358) (lf 6789194543922755797030) (lf 1297089471455625232)) (node (lf 125907840311491) (lf 8486529190285791756334) (lf 125907840311491) (lf 125907840311491)) (node (lf 17114603743) (lf 1022401787203895308) (lf 17114603743) (lf 17114603743)) (node (lf 136905775456473) (lf 8191048001141289992206) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 1646727) (lf 3309873) (lf 104463537258516) (lf 1646727)) (node (lf 3020251171) (lf 1117010364258517078) (lf 8560262136579375169606) (lf 3020251171)) (node (lf 8117504253868195217548) (lf 981884780365381686) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129454243941) (lf 1022408385615937568) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1543675923) (lf 3375461) (lf 8560172038198548529174) (lf 1543675923)) (node (lf 3959857203) (lf 100059450884140) (lf 3959857203) (lf 3959857203)) (node (lf 51132995625029) (lf 1035951066443415610) (lf 51132995625029) (lf 51132995625029)) (node (lf 893029) (lf 15235268670) (lf 893029) (lf 893029))) (node (node (lf 14698111115) (lf 17046011909) (lf 7969849211738563002400) (lf 14698111115)) (node (lf 16711622825) (lf 1080959575597154350) (lf 16711622825) (lf 16711622825)) (node (lf 1117015867454570648) (lf 139653412601940) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 2023603) (lf 96766418878476) (lf 2023603) (lf 2023603))) (node (node (lf 12013854883) (lf 1080963975187660854) (lf 8117396151526836600880) (lf 12013854883)) (node (lf 8486466154191170060422) (lf 1116992771199516724) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 53332287299617) (lf 1022399588314824718) (lf 53332287299617) (lf 53332287299617)) (node (lf 25502318700) (lf 7305658328797149446158) (lf 25502318700) (lf 25502318700))))) (node (node (node (node (lf 1138821) (lf 3293449) (lf 8191327224318187470862) (lf 1138821)) (node (lf 56628003282983) (lf 17046126599) (lf 8191345257408394657840) (lf 56628003282983)) (node (lf 15638077641) (lf 123151745450036) (lf 15638077641) (lf 15638077641)) (node (lf 1013430876934635680) (lf 1022421578950361108) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 13624254603) (lf 3547567) (lf 8117261029244364079126) (lf 13624254603)) (node (lf 34637904994343) (lf 1080987064797626464) (lf 34637904994343) (lf 34637904994343)) (node (lf 1071978771065127054) (lf 8486511180285328752694) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 136904835915977) (lf 1022424878559035428) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10268876947) (lf 3441009) (lf 7674566195271317061658) (lf 10268876947)) (node (lf 65425170178103) (lf 112155823800364) (lf 65425170178103) (lf 65425170178103)) (node (lf 103367511405016791359471638) (lf 139651667624012) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2089199) (lf 1022439175700070488) (lf 2089199) (lf 2089199))) (node (node (lf 1810581) (lf 1116988374025961518) (lf 118757993938976) (lf 1810581)) (node (lf 1564833) (lf 1116988373153038382) (lf 1564833) (lf 1564833)) (node (lf 9224362949183415074970) (lf 8412724223781565628506) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 16645005540) (lf 5903624714399380570126) (lf 16645005540) (lf 16645005540)))) (node (node (node (lf 106501) (lf 3211543) (lf 8191048004439824875540) (lf 106501)) (node (lf 8486285992611741450374) (lf 117656804573268) (lf 8191345261806441168952) (lf 8486285992611741450374)) (node (lf 1679437) (lf 1080987063388209204) (lf 1679437) (lf 1679437)) (node (lf 130307766132901) (lf 1022431474689376278) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 3154239499) (lf 3244369) (lf 6125057705276382412822) (lf 3154239499)) (node (lf 105015105872015) (lf 1117019160351539302) (lf 105015105872015) (lf 105015105872015)) (node (lf 16174948557) (lf 981896874993221690) (lf 16174948557) (lf 16174948557)) (node (lf 893003) (lf 16845684774) (lf 893003) (lf 893003))) (node (node (lf 1253401) (lf 3187075) (lf 104463939911706) (lf 1253401)) (node (lf 105015642841255) (lf 1026938369496236076) (lf 105015642841255) (lf 105015642841255)) (node (lf 135804116066455) (lf 8855473095452583051340) (lf 135804116066455) (lf 135804116066455)) (node (lf 132507191877809) (lf 5903597691702104670220) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 4228079631) (lf 123154228576308) (lf 7674728330355460833316) (lf 4228079631)) (node (lf 13624729795) (lf 8265105211006091182126) (lf 13624729795) (lf 13624729795)) (node (lf 15101305037) (lf 1144050659827318880) (lf 15101305037) (lf 15101305037)) (node (lf 16577781975) (lf 8191029986742780477454) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1630343) (lf 3309863) (lf 8191147083631627206676) (lf 1630343)) (node (lf 11879653543) (lf 17046741076) (lf 8117459212916736180292) (lf 11879653543)) (node (lf 114912724082829) (lf 1035927976698921014) (lf 114912724082829) (lf 114912724082829)) (node (lf 108203214782563847118798886) (lf 1022421579353014298) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 5436219409) (lf 3293529) (lf 7969822184643240591382) (lf 5436219409)) (node (lf 11216124826914795094032) (lf 1116988373152940076) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 5839167571) (lf 1026938369496236090) (lf 5839167571) (lf 5839167571)) (node (lf 1958059) (lf 1022435875017654328) (lf 1958059) (lf 1958059))) (node (node (lf 14563877013) (lf 95666437472300) (lf 6789194540624220913696) (lf 14563877013)) (node (lf 66524279136281) (lf 1117019159478976556) (lf 66524279136281) (lf 66524279136281)) (node (lf 103972048106303450790821912) (lf 1117012562409111636) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 811091) (lf 84671790792716) (lf 811091) (lf 811091))) (node (node (lf 15100813457) (lf 963870384875814966) (lf 8560118003799113007142) (lf 15100813457)) (node (lf 1026930679425286276) (lf 9150666020136072118318) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 17114587351) (lf 1022413881831981068) (lf 17114587351) (lf 17114587351)) (node (lf 136905641238713) (lf 7010483402019495477262) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1646725) (lf 3408183) (lf 7969930269934786052116) (lf 1646725)) (node (lf 3959808043) (lf 1008926169741606919) (lf 127556637229126) (lf 3959808043)) (node (lf 8707854109071898083468) (lf 1116992771199762486) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129454243881) (lf 1022424878290599968) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1812127763) (lf 3506533) (lf 108861718052886) (lf 1812127763)) (node (lf 12282388643) (lf 981884780365135916) (lf 12282388643) (lf 12282388643)) (node (lf 51133264076821) (lf 1035953265466703930) (lf 51133264076821) (lf 51133264076821)) (node (lf 892973) (lf 1022431477910601798) (lf 892973) (lf 892973))) (node (node (lf 1319067) (lf 95666437521454) (lf 7305793446681575456800) (lf 1319067)) (node (lf 1414164371814629402) (lf 7527091332868290822190) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1794139) (lf 8265123247394833252438) (lf 1794139) (lf 1794139)) (node (lf 1859795) (lf 101164465455116) (lf 1859795) (lf 1859795))) (node (node (lf 29140078370853) (lf 1116992772206690358) (lf 8117423173124600873008) (lf 29140078370853)) (node (lf 5973286983) (lf 117653516009524) (lf 5973286983) (lf 5973286983)) (node (lf 12986944728738600452128) (lf 1130493675953225742) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 208914994790492) (lf 7674638246268285353998) (lf 208914994790492) (lf 208914994790492)))))) (node (node (node (node (node (lf 90119) (lf 1148555359906676926) (lf 7674701296663068655630) (lf 90119)) (node (lf 88255274378863047984037892) (lf 8926167098) (lf 8117450194722365145136) (lf 88255274378863047984037892)) (node (lf 5973352521) (lf 136347495383092) (lf 5973352521) (lf 5973352521)) (node (lf 123710025179297) (lf 1022425976594284558) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 1646745) (lf 3211577) (lf 120956211920916) (lf 1646745)) (node (lf 26941055131661) (lf 1035947770123173978) (lf 120960238452816) (lf 26941055131661)) (node (lf 16040845521) (lf 8486466144289054965814) (lf 16040845521) (lf 16040845521)) (node (lf 62129454227497) (lf 1022438072430329888) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 10403111059) (lf 3457383) (lf 118757322850326) (lf 10403111059)) (node (lf 29140480991253) (lf 1116992771199516716) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762974726248130400632852) (lf 139653412601914) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1957999) (lf 15235334214) (lf 1957999) (lf 1957999))) (node (node (lf 1269901) (lf 918829990555516974) (lf 107762877497376) (lf 1269901)) (node (lf 34638576148527) (lf 8486322024702932336686) (lf 34638576148527) (lf 34638576148527)) (node (lf 12765570287955625000986) (lf 8486511197877514797142) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 991349) (lf 8117450174931155845132) (lf 991349) (lf 991349)))) (node (node (node (lf 1204359) (lf 3260685) (lf 122055320911886) (lf 1204359)) (node (lf 88859811120682653817520134) (lf 963882479503720524) (lf 8117423177522647384120) (lf 88859811120682653817520134)) (node (lf 6107521035) (lf 17046339636) (lf 6107521035) (lf 6107521035)) (node (lf 811043) (lf 1022438071625023508) (lf 811043) (lf 811043))) (node (node (lf 13624369291) (lf 3342661) (lf 6493974572352735019030) (lf 13624369291)) (node (lf 91277957943850287122169870) (lf 139653010219104) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 62128917192781) (lf 8855464076158700388406) (lf 62128917192781) (lf 62128917192781)) (node (lf 136904835899593) (lf 15235055652) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 5838921751) (lf 3424627) (lf 7969732114849716273178) (lf 5838921751)) (node (lf 65425170161703) (lf 1080976068271767596) (lf 65425170161703) (lf 65425170161703)) (node (lf 119311441748119) (lf 9150548943038434689100) (lf 119311441748119) (lf 119311441748119)) (node (lf 62129856913457) (lf 1044959922884509788) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 4228128795) (lf 100059182432261) (lf 122056528871456) (lf 4228128795)) (node (lf 1515681) (lf 8412634127599762243630) (lf 1515681) (lf 1515681)) (node (lf 6510321755) (lf 1144039664308224090) (lf 6510321755) (lf 6510321755)) (node (lf 7986798679) (lf 5682272792713718054926) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1220741) (lf 3211553) (lf 7674566191972782178324) (lf 1220741)) (node (lf 2751782949) (lf 123154362794068) (lf 8117450202418946539582) (lf 2751782949)) (node (lf 51132458688525) (lf 139653278367796) (lf 51132458688525) (lf 51132458688525)) (node (lf 134705543946405) (lf 1022439171270885398) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 783705509597364358) (lf 3473749) (lf 7305658333195195957270) (lf 783705509597364358)) (node (lf 8781505959783715651726) (lf 139654083944560) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 15101206673) (lf 1117004865827602490) (lf 15101206673) (lf 15101206673)) (node (lf 811051) (lf 1022438073504071728) (lf 811051) (lf 811051))) (node (node (lf 2214797333) (lf 3441021) (lf 118757591285786) (lf 2214797333)) (node (lf 135801968320663) (lf 1117012562409111596) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061472918) (lf 1144050658485141580) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1085498367919587536) (lf 78074720927756) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 6375858199) (lf 136348368306228) (lf 114360215797796) (lf 6375858199)) (node (lf 46734412161093) (lf 8412697177994545545262) (lf 46734412161093) (lf 46734412161093)) (node (lf 6510338135) (lf 1144050660095754340) (lf 6510338135) (lf 6510338135)) (node (lf 66528305946681) (lf 6789095451536813932558) (lf 66528305946681) (lf 66528305946681)))) (node (node (node (lf 598033) (lf 3522861) (lf 8117396136133673811988) (lf 598033)) (node (lf 15637749925) (lf 1008923973201428566) (lf 114362363281476) (lf 15637749925)) (node (lf 130306960662733) (lf 7896125297933001785398) (lf 130306960662733) (lf 130306960662733)) (node (lf 135805189808295) (lf 1022438072027676698) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 11879456909) (lf 3490139) (lf 8117423158830949711894) (lf 11879456909)) (node (lf 16174686383) (lf 117653515960364) (lf 16174686383) (lf 16174686383)) (node (lf 14698602707) (lf 1008926169741606970) (lf 14698602707) (lf 14698602707)) (node (lf 1663147) (lf 15235219512) (lf 1663147) (lf 1663147))) (node (node (lf 1269787) (lf 8925954092) (lf 8117360113933724549152) (lf 1269787)) (node (lf 11511308765289750265880) (lf 819750793317351470) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 123709622509721) (lf 139653009899604) (lf 123709622509721) (lf 123709622509721)) (node (lf 2056437) (lf 87970325725196) (lf 2056437) (lf 2056437))) (node (node (lf 2885984291) (lf 1026920779524898870) (lf 108862791794726) (lf 2885984291)) (node (lf 56630687883331) (lf 100061195714612) (lf 56630687883331) (lf 56630687883331)) (node (lf 53332690051105) (lf 1022438071088152588) (lf 53332690051105) (lf 53332690051105)) (node (lf 1121531563521802424) (lf 8191075022739054264334) (lf 1121531563521802424) (lf 1121531563521802424))))) (node (node (node (node (lf 155659) (lf 3416479) (lf 104463134605326) (lf 155659)) (node (lf 125905424130211) (lf 125353251864634) (lf 108863462883376) (lf 125905424130211)) (node (lf 14027399367) (lf 981896874993221684) (lf 14027399367) (lf 14027399367)) (node (lf 123709890896033) (lf 15234875406) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 1006739467) (lf 3359035) (lf 6051225692985136201750) (lf 1006739467)) (node (lf 11068532859376786292772) (lf 1117012563415990362) (lf 120960775323736) (lf 11068532859376786292772)) (node (lf 14966939791) (lf 8265123229802647207990) (lf 14966939791) (lf 14966939791)) (node (lf 108807456308923179341512744) (lf 15235022880) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 14161240211) (lf 3391851) (lf 122055857782806) (lf 14161240211)) (node (lf 11363716796102272647188) (lf 119852807700524) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 48934106587207) (lf 963882476215369804) (lf 48934106587207) (lf 48934106587207)) (node (lf 16175194343) (lf 1022439175163199568) (lf 16175194343) (lf 16175194343))) (node (node (lf 1319061) (lf 963865986829303854) (lf 108862389141536) (lf 1319061)) (node (lf 12819292335) (lf 918829986595946542) (lf 12819292335) (lf 12819292335)) (node (lf 122610379350227) (lf 1144039664039788630) (lf 122610379350227) (lf 122610379350227)) (node (lf 958565) (lf 114358605185036) (lf 958565) (lf 958565)))) (node (node (node (lf 1335435) (lf 3178773) (lf 6124994653782087483412) (lf 1335435)) (node (lf 100617059377319) (lf 1117004865827602437) (lf 7969876246530466807864) (lf 100617059377319)) (node (lf 14698520779) (lf 1080981565829988404) (lf 14698520779) (lf 14698520779)) (node (lf 1859747) (lf 1022401787874983958) (lf 1859747) (lf 1859747))) (node (node (lf 9887797105876965343236) (lf 3293511) (lf 7305631311597431685142) (lf 9887797105876965343236)) (node (lf 105015240155303) (lf 1080989263955099748) (lf 105015240155303) (lf 105015240155303)) (node (lf 12396716473473078755400) (lf 9150620988537844842550) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 9150666052579048063176) (lf 1022421580158320678) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 118209782161559) (lf 3252619) (lf 7010555466210603302938) (lf 118209782161559)) (node (lf 105015777091763) (lf 123151745450028) (lf 105015777091763) (lf 105015777091763)) (node (lf 135804250415303) (lf 8486484170782192386124) (lf 135804250415303) (lf 135804250415303)) (node (lf 13577312605488510992464) (lf 1044959923018727518) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 6375612439) (lf 112155286732805) (lf 8117360116132747804708) (lf 6375612439)) (node (lf 1597507) (lf 1008901980485746734) (lf 1597507) (lf 1597507)) (node (lf 53332555767885) (lf 1144050659424665690) (lf 53332555767885) (lf 53332555767885)) (node (lf 17114800375) (lf 6493929531958414721038) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 122887) (lf 3195173) (lf 87970862596116) (lf 122887)) (node (lf 3288670245) (lf 126452763508820) (lf 8117540274411494113342) (lf 3288670245)) (node (lf 51132458639373) (lf 1117024657037197364) (lf 51132458639373) (lf 51132458639373)) (node (lf 9003056068993060733092) (lf 16845553686) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 3288473615) (lf 3424599) (lf 91269531746326) (lf 3288473615)) (node (lf 26941189365777) (lf 139654620708871) (lf 26941189365777) (lf 26941189365777)) (node (lf 132506252353741) (lf 123151745450042) (lf 132506252353741) (lf 132506252353741)) (node (lf 1941731) (lf 15235153968) (lf 1941731) (lf 1941731))) (node (node (lf 5972959257) (lf 3383707) (lf 127553684439066) (lf 5972959257)) (node (lf 9076626847213796245654) (lf 1080987063388209196) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526426882133) (lf 1080981565829988436) (lf 66526426882133) (lf 66526426882133)) (node (lf 1085498367650955440) (lf 81373255860236) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1318945) (lf 17046077447) (lf 120957285662756) (lf 1318945)) (node (lf 97926681079912863791333380) (lf 8412724199592309817390) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 140202833862875) (lf 1144050660901060720) (lf 140202833862875) (lf 140202833862875)) (node (lf 13872496543863466033208) (lf 7674539167076483022862) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1187975) (lf 3457327) (lf 7969849205141493235732) (lf 1187975)) (node (lf 8560118009301034123428) (lf 1035945571099918422) (lf 127556503011396) (lf 8560118009301034123428)) (node (lf 121509793800333) (lf 8855355989767643299894) (lf 121509793800333) (lf 121509793800333)) (node (lf 9076843046387410583718) (lf 15234973722) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 14027202705) (lf 3473761) (lf 7674728322658879438870) (lf 14027202705)) (node (lf 1080961229026295952) (lf 131948911951916) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 14698569875) (lf 1117012562409111610) (lf 14698569875) (lf 14698569875)) (node (lf 925805) (lf 1130525565012131902) (lf 925805) (lf 925805))) (node (node (lf 50031738707987) (lf 125353251864620) (lf 7969822190140798730272) (lf 50031738707987)) (node (lf 16711622839) (lf 963865983540690990) (lf 16711622839) (lf 16711622839)) (node (lf 136904298930329) (lf 139653278367828) (lf 136904298930329) (lf 136904298930329)) (node (lf 2056439) (lf 7231916387398939181068) (lf 2056439) (lf 2056439))) (node (node (lf 11476967587) (lf 1080963973643681797) (lf 120957419880486) (lf 11476967587)) (node (lf 12027736550504451858438) (lf 1026920777309929524) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 53332555800657) (lf 15234859020) (lf 53332555800657) (lf 53332555800657)) (node (lf 2089211) (lf 7305649321597894688782) (lf 2089211) (lf 2089211))))) (node (node (node (node (lf 548883) (lf 3211529) (lf 108861181181966) (lf 548883)) (node (lf 125355399856260) (lf 136348368306234) (lf 8117540266714912718896) (lf 125355399856260)) (node (lf 14564270277) (lf 139651667558452) (lf 14564270277) (lf 14564270277)) (node (lf 1013431976714764448) (lf 1022413882368851988) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 9597722763) (lf 3506491) (lf 7231817313704694988822) (lf 9597722763)) (node (lf 1433647) (lf 139652607565914) (lf 127558113624156) (lf 1433647)) (node (lf 999913480043151502) (lf 9150566945342316298294) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 136905372803303) (lf 1022418281489170468) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 10182836929063844724740) (lf 3285391) (lf 7010483408616565243930) (lf 10182836929063844724740)) (node (lf 31339772796951) (lf 131948912001068) (lf 31339772796951) (lf 31339772796951)) (node (lf 52232641372183) (lf 1035940071327039564) (lf 52232641372183) (lf 52232641372183)) (node (lf 17114718439) (lf 16846028880) (lf 17114718439) (lf 17114718439))) (node (node (lf 1810593) (lf 1026916381478387758) (lf 114359947362336) (lf 1810593)) (node (lf 139650796011694) (lf 1008901980485533742) (lf 139650796011694) (lf 139650796011694)) (node (lf 9224371956933029675210) (lf 9150666042126304673878) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 7852564533) (lf 127552744914956) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 1597603) (lf 3293461) (lf 5903651739295679725588) (lf 1597603)) (node (lf 127005875298467) (lf 139651667558407) (lf 114361557975096) (lf 127005875298467)) (node (lf 1663115) (lf 1117012562409111604) (lf 1663115) (lf 1663115)) (node (lf 107598678076773038304280612) (lf 1022413882503069718) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 918813498284261508) (lf 3457357) (lf 8191075027137100775446) (lf 918813498284261508)) (node (lf 105015105904807) (lf 139653278654564) (lf 105015105904807) (lf 105015105904807)) (node (lf 101553901350691461164236816) (lf 1144050657008746550) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 9150666052579047833768) (lf 1022438072832983078) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 7896026202252887867526) (lf 3424633) (lf 101165404979226) (lf 7896026202252887867526)) (node (lf 135802505339063) (lf 17046339628) (lf 135802505339063) (lf 135802505339063)) (node (lf 118211661586583) (lf 8486529206778466173004) (lf 118211661586583) (lf 118211661586583)) (node (lf 13577312604388730732592) (lf 15571116136) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1812127759) (lf 5637570567) (lf 8560118002699601379364) (lf 1812127759)) (node (lf 13356277955) (lf 1116988373153251374) (lf 13356277955) (lf 13356277955)) (node (lf 123709890977997) (lf 8855473106447699329120) (lf 123709890977997) (lf 123709890977997)) (node (lf 17114783975) (lf 7305586271203111387150) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1171591) (lf 3162407) (lf 91269397528596) (lf 1171591)) (node (lf 7046832169) (lf 136347495596039) (lf 120959030493246) (lf 7046832169)) (node (lf 100344827939109294114897932) (lf 963870381587251254) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 57731273252903) (lf 1022408385213284378) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 5435957261) (lf 3211609) (lf 8560081966206000955414) (lf 5435957261)) (node (lf 62125695672361) (lf 1008901980485435436) (lf 62125695672361) (lf 62125695672361)) (node (lf 132506252353681) (lf 17046339642) (lf 132506252353681) (lf 132506252353681)) (node (lf 1958115) (lf 1022424879901212728) (lf 1958115) (lf 1958115))) (node (node (lf 12416393367) (lf 136348368306183) (lf 8117306070738196004896) (lf 12416393367)) (node (lf 31339772813353) (lf 1080989262411497516) (lf 31339772813353) (lf 31339772813353)) (node (lf 66526963769417) (lf 1026940568519524436) (lf 66526963769417) (lf 66526963769417)) (node (lf 958515) (lf 8117243009348296425484) (lf 958515) (lf 958515))) (node (node (lf 1319065) (lf 918834388602028086) (lf 8560081975002093977638) (lf 1319065)) (node (lf 125907840344261) (lf 1144039661355434030) (lf 125907840344261) (lf 125907840344261)) (node (lf 14967070935) (lf 1022405085738827788) (lf 14967070935) (lf 14967070935)) (node (lf 136905775456441) (lf 84671925010446) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 1187973) (lf 3375413) (lf 7674728321559367811092) (lf 1187973)) (node (lf 3959791659) (lf 139652339114070) (lf 118760544075846) (lf 3959791659)) (node (lf 8707800064226900869260) (lf 1008906378532257846) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 66527500755045) (lf 1022413883174158368) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1812111379) (lf 3391845) (lf 107762206408726) (lf 1812111379)) (node (lf 3557187619) (lf 918834384642424876) (lf 3557187619) (lf 3557187619)) (node (lf 51132995624981) (lf 1080987063388209210) (lf 51132995624981) (lf 51132995624981)) (node (lf 7315693645) (lf 1130525565414785092) (lf 7315693645) (lf 7315693645))) (node (node (lf 119857170497674) (lf 17046741036) (lf 8117423164328507850784) (lf 119857170497674)) (node (lf 16711622809) (lf 1116988373152989230) (lf 16711622809) (lf 16711622809)) (node (lf 1117012018962432152) (lf 1117024657037197396) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 2056419) (lf 7231952416195958210572) (lf 2056419) (lf 2056419))) (node (node (lf 12013887651) (lf 1116992771199516677) (lf 8191183127821809025072) (lf 12013887651)) (node (lf 1646665) (lf 139650190983220) (lf 1646665) (lf 1646665)) (node (lf 12986944728738600517712) (lf 1022401787338113038) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 25502318684) (lf 91268994875406) (lf 25502318684) (lf 25502318684))))) (node (node (node (node (lf 1204357) (lf 3326217) (lf 118756785979406) (lf 1204357)) (node (lf 56628003266595) (lf 17046757434) (lf 120958090969136) (lf 56628003266595)) (node (lf 15638143177) (lf 125351037141044) (lf 15638143177) (lf 15638143177)) (node (lf 1859683) (lf 1130507970007253012) (lf 1859683) (lf 1859683))) (node (node (lf 10403045515) (lf 3490115) (lf 8191048005539336503318) (lf 10403045515)) (node (lf 26941189316623) (lf 1080987064931844192) (lf 26941189316623) (lf 26941189316623)) (node (lf 1071978770662473870) (lf 8855446061760190873654) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 136904835915945) (lf 1022431475628900388) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 83572884127876) (lf 3457393) (lf 7969714100451206758426) (lf 83572884127876)) (node (lf 31339772698647) (lf 963882476215304236) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511432038939215052822) (lf 8043744298613848326220) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 17114718383) (lf 1044959922616074328) (lf 17114718383) (lf 17114718383))) (node (node (lf 1810573) (lf 1116988374160179246) (lf 8191345248612301635616) (lf 1810573)) (node (lf 12819308721) (lf 139649654145070) (lf 12819308721) (lf 12819308721)) (node (lf 9224371956382669815962) (lf 8486511200076538052698) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2023543) (lf 6493920524759159963662) (lf 2023543) (lf 2023543)))) (node (node (node (lf 172037) (lf 3293463) (lf 84672327663636) (lf 172037)) (node (lf 8486322021408760414342) (lf 119855693643860) (lf 120958627840056) (lf 8486322021408760414342)) (node (lf 51132727140427) (lf 139653009899572) (lf 51132727140427) (lf 51132727140427)) (node (lf 134705812644037) (lf 972859989528608790) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 9961448974183116652550) (lf 3260753) (lf 7969732112650693017622) (lf 9961448974183116652550)) (node (lf 131404458745999) (lf 1117019160485757030) (lf 131404458745999) (lf 131404458745999)) (node (lf 14027432081) (lf 1008918473160097850) (lf 14027432081) (lf 14027432081)) (node (lf 892971) (lf 1022418282294476848) (lf 892971) (lf 892971))) (node (node (lf 1677910037) (lf 3219847) (lf 107762474844186) (lf 1677910037)) (node (lf 105015642841239) (lf 1117010363385823276) (lf 105015642841239) (lf 105015642841239)) (node (lf 9076798002144061571270) (lf 9150621000632472748108) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 132507057856721) (lf 6493893502061884063756) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 6375563279) (lf 125353251864628) (lf 7969876235535350530084) (lf 6375563279)) (node (lf 14161600707) (lf 8855401021365870575662) (lf 14161600707) (lf 14161600707)) (node (lf 123160135155916) (lf 8855473108646722584676) (lf 123160135155916) (lf 123160135155916)) (node (lf 16577781943) (lf 8559964868217642598414) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 204807) (lf 3375405) (lf 96766955749396) (lf 204807)) (node (lf 12416524455) (lf 17046339591) (lf 8560181070686570725444) (lf 12416524455)) (node (lf 112713566560397) (lf 1080963973643714614) (lf 112713566560397) (lf 112713566560397)) (node (lf 108203214782563297027211302) (lf 1130507970409906202) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 9731956877) (lf 3359067) (lf 8117396137233185439766) (lf 9731956877)) (node (lf 11216124826914660876304) (lf 139649654046764) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 6107603027) (lf 1035945568885194810) (lf 6107603027) (lf 6107603027)) (node (lf 1859787) (lf 990893079735795768) (lf 1859787) (lf 1859787))) (node (node (lf 12416458905) (lf 8925904940) (lf 7231916398394055458848) (lf 12416458905)) (node (lf 66524279119913) (lf 139653412601900) (lf 66524279119913) (lf 66524279119913)) (node (lf 103972048137830297584074776) (lf 139652607197268) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 811059) (lf 6493974566855176880140) (lf 811059) (lf 811059))) (node (node (lf 1843361) (lf 981884783251111990) (lf 101166210285606) (lf 1843361)) (node (lf 1026932878448541828) (lf 1144046258425298990) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1144037465621479638) (lf 1022418279878557708) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 136905641107641) (lf 7231844330904412749838) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 1253521) (lf 3424567) (lf 8117504222524730900500) (lf 1253521)) (node (lf 3154468875) (lf 1008926172358901850) (lf 8117540284307098763344) (lf 3154468875)) (node (lf 14966989003) (lf 139650191228982) (lf 14966989003) (lf 14966989003)) (node (lf 66527500755017) (lf 1022425977802244128) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 10134659219) (lf 3539301) (lf 8117504223624242528278) (lf 10134659219)) (node (lf 12282388627) (lf 1008906378532012076) (lf 12282388627) (lf 12282388627)) (node (lf 48933972254741) (lf 1117018059967332410) (lf 48933972254741) (lf 48933972254741)) (node (lf 16175177957) (lf 1022435875957178438) (lf 16175177957) (lf 16175177957))) (node (node (lf 14832378011) (lf 819750798618968110) (lf 7674728328156437577760) (lf 14832378011)) (node (lf 1414164371814563866) (lf 7896026214343152943150) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 52233044189211) (lf 8412697199984778100822) (lf 52233044189211) (lf 52233044189211)) (node (lf 1859763) (lf 104463000387596) (lf 1859763) (lf 1859763))) (node (node (lf 55528357437477) (lf 139650190983173) (lf 104465416306736) (lf 55528357437477)) (node (lf 7047028807) (lf 119852807700532) (lf 7047028807) (lf 7047028807)) (node (lf 123710025212121) (lf 1022408384407977998) (lf 123710025212121) (lf 123710025212121)) (node (lf 140203773386943) (lf 8117360104038119899150) (lf 140203773386943) (lf 140203773386943)))))) (node (node (node (node (node (lf 155655) (lf 9408965512754617893054) (lf 7969849201842958352398) (lf 155655)) (node (lf 88255274414891845003001860) (lf 117656670355514) (lf 8560172052492199690288) (lf 88255274414891845003001860)) (node (lf 7047094345) (lf 17046126644) (lf 7047094345) (lf 7047094345)) (node (lf 123710025113761) (lf 1022431474152505358) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1646761) (lf 3227961) (lf 122055723565076) (lf 1646761)) (node (lf 24741897609229) (lf 1080983766262743130) (lf 122059750096976) (lf 24741897609229)) (node (lf 14966988943) (lf 8855401025763917086774) (lf 14966988943) (lf 14966988943)) (node (lf 66527500738633) (lf 1022439171941974048) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 12013723795) (lf 3539303) (lf 8191345243114743496726) (lf 12013723795)) (node (lf 31339638464533) (lf 139650190983212) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974726246480931749908) (lf 1117024657037197370) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7584211047) (lf 16845946950) (lf 7584211047) (lf 7584211047))) (node (node (lf 14832328845) (lf 95666437783598) (lf 7674737335355692335136) (lf 14832328845)) (node (lf 4228341815) (lf 8855256906177794457646) (lf 4228341815) (lf 4228341815)) (node (lf 12765570287955624935450) (lf 8855446079352376918102) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 8121131109) (lf 107761535320076) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 1335431) (lf 3293453) (lf 127552879132686) (lf 1335431)) (node (lf 88859811120685952419553286) (lf 1008918475777507404) (lf 8560145035292481929272) (lf 88859811120685952419553286)) (node (lf 12175256454401242972170) (lf 981902372551442484) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 1876195) (lf 1044959918052671508) (lf 1876195) (lf 1876195))) (node (node (lf 7453250302387237781643) (lf 3162439) (lf 6789122477532624715798) (lf 7453250302387237781643)) (node (lf 91277957943849737030778894) (lf 1035953267547095140) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 53331750395921) (lf 9150611981338590085174) (lf 53331750395921) (lf 53331750395921)) (node (lf 136904835899561) (lf 16845668388) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 84023517546404981246148614) (lf 3473779) (lf 90170288537626) (lf 84023517546404981246148614)) (node (lf 93696104730989123407855654) (lf 139651667558444) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 122610110881991) (lf 1144031966787190860) (lf 122610110881991) (lf 122610110881991)) (node (lf 62129856716849) (lf 14764761180) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 6375612443) (lf 100064484048948) (lf 127554087092256) (lf 6375612443)) (node (lf 1450145) (lf 1144026467215704110) (lf 1450145) (lf 1450145)) (node (lf 51133398294605) (lf 1144040763819868250) (lf 51133398294605) (lf 51133398294605)) (node (lf 7986798647) (lf 5903633721598635327502) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1351813) (lf 3244321) (lf 7969714097152671875092) (lf 1351813)) (node (lf 3288670247) (lf 125353251864660) (lf 107764890763326) (lf 3288670247)) (node (lf 51132727140421) (lf 1080990361923141684) (lf 51132727140421) (lf 51132727140421)) (node (lf 9003074085041039229124) (lf 1044959918186889238) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 1187857) (lf 3490133) (lf 7969741119849947774998) (lf 1187857)) (node (lf 8781505959783715618958) (lf 139654083772423) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16174948497) (lf 139651667558458) (lf 16174948497) (lf 16174948497)) (node (lf 614443) (lf 1022439173015715888) (lf 614443) (lf 614443))) (node (node (lf 3825410069) (lf 3473789) (lf 8191345245313766752282) (lf 3825410069)) (node (lf 7010591510958326464662) (lf 139652607197228) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798001593970114710) (lf 981902372551442516) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1085498367919587504) (lf 5903624713299868942348) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 6375858191) (lf 136347495333895) (lf 8117540260117842952228) (lf 6375858191)) (node (lf 55531042054213) (lf 8855419035764380090414) (lf 55531042054213) (lf 55531042054213)) (node (lf 6376087639) (lf 9150666050922397696102) (lf 6376087639) (lf 6376087639)) (node (lf 66527500640313) (lf 7010456380421731205134) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 598041) (lf 3359023) (lf 8560117993903508357140) (lf 598041)) (node (lf 12416589993) (lf 1008923973335646294) (lf 118760409858116) (lf 12416589993)) (node (lf 121510062301325) (lf 8043699250522946633782) (lf 121510062301325) (lf 121510062301325)) (node (lf 9076870068535266394310) (lf 1022439171539320858) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 14026940557) (lf 3539291) (lf 8191210135125922136086) (lf 14026940557)) (node (lf 132503030849681) (lf 119852807651372) (lf 132503030849681) (lf 132503030849681)) (node (lf 14430134467) (lf 1026940568519524410) (lf 14430134467) (lf 14430134467)) (node (lf 9224444023323630321834) (lf 16845832248) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 6107127827) (lf 112159112134700) (lf 8191147090228696973344) (lf 6107127827)) (node (lf 11511308765289616048152) (lf 95661404356654) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 136903762043081) (lf 1035953265466703956) (lf 136903762043081) (lf 136903762043081)) (node (lf 2007267) (lf 7231862344203410636812) (lf 2007267) (lf 2007267))) (node (node (lf 2886000675) (lf 1026920777309929479) (lf 8117504232420335550502) (lf 2886000675)) (node (lf 12027664485213765386246) (lf 963870381587218484) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 53332690018385) (lf 1022439170599796748) (lf 53332690018385) (lf 53332690018385)) (node (lf 9187586568371679461560) (lf 8560009904213916385294) (lf 9187586568371679461560) (lf 9187586568371679461560))))) (node (node (node (node (lf 286731) (lf 3514795) (lf 7674728318260832927758) (lf 286731)) (node (lf 92370051022980) (lf 126452763508794) (lf 7969930285327948841008) (lf 92370051022980)) (node (lf 14564270279) (lf 1008918473160097844) (lf 14564270279) (lf 14564270279)) (node (lf 123709622460577) (lf 16845488142) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 1812045835) (lf 3391803) (lf 6493947550754970746902) (lf 1812045835)) (node (lf 11068532859376786292748) (lf 139652607197189) (lf 122060286967896) (lf 11068532859376786292748)) (node (lf 14966907023) (lf 8412697182392592056374) (lf 14966907023) (lf 14966907023)) (node (lf 108807751488355205353373736) (lf 16845635616) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 7748434236364146507923) (lf 3457387) (lf 127553416003606) (lf 7748434236364146507923)) (node (lf 1499191) (lf 123151745237036) (lf 1499191) (lf 1499191)) (node (lf 52232775721031) (lf 981896874993287244) (lf 52232775721031) (lf 52232775721031)) (node (lf 17114734831) (lf 1130525566220091472) (lf 17114734831) (lf 17114734831))) (node (node (lf 14832378005) (lf 981880385204600878) (lf 7969930276531855818784) (lf 14832378005)) (node (lf 17114325175) (lf 95663149236270) (lf 17114325175) (lf 17114325175)) (node (lf 122610379350171) (lf 8855473100950141190230) (lf 122610379350171) (lf 122610379350171)) (node (lf 958549) (lf 118756651761676) (lf 958549) (lf 958549)))) (node (node (node (lf 1597579) (lf 3195157) (lf 6789077440436839301140) (lf 1597579)) (node (lf 127005875314855) (lf 1117004866834595916) (lf 8117450199120411656248) (lf 127005875314855)) (node (lf 13758980235) (lf 1117010363385823284) (lf 13758980235) (lf 13758980235)) (node (lf 1876069) (lf 1022405086409916438) (lf 1876069) (lf 1876069))) (node (node (lf 9887797121270329483268) (lf 3342663) (lf 7674566193072293806102) (lf 9887797121270329483268)) (node (lf 97318524477583) (lf 1117018060839911524) (lf 97318524477583) (lf 97318524477583)) (node (lf 12396644407632368042000) (lf 1144040761403949110) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 9150666052579048063144) (lf 1022425978204897318) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 118209782145171) (lf 3309943) (lf 7231916395095520575514) (lf 118209782145171)) (node (lf 101717107957911) (lf 125351037141036) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311441649815) (lf 9150566957436944203852) (lf 119311441649815) (lf 119311441649815)) (node (lf 13577312605488510992432) (lf 15235530846) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 4228128783) (lf 112159112134708) (lf 8560081973902582349860) (lf 4228128783)) (node (lf 4765294659) (lf 1026916379263664174) (lf 4765294659) (lf 4765294659)) (node (lf 6510321749) (lf 8486529217773582450784) (lf 6510321749) (lf 6510321749)) (node (lf 16712130791) (lf 6789077437138304417806) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 188423) (lf 3227941) (lf 7231862348601457147924) (lf 188423)) (node (lf 3825541157) (lf 126452897726548) (lf 8191327250706466537534) (lf 3825541157)) (node (lf 100344827939109294114947140) (lf 139654083772468) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9003074083391570215076) (lf 1022405086678351898) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 5435957263) (lf 3473751) (lf 6789194535126662774806) (lf 5435957263)) (node (lf 62125695688749) (lf 139654620831864) (lf 62125695688749) (lf 62125695688749)) (node (lf 123709085556881) (lf 126450682986554) (lf 123709085556881) (lf 123709085556881)) (node (lf 2056429) (lf 16845766704) (lf 2056429) (lf 2056429))) (node (node (lf 5973155865) (lf 9060122629) (lf 7231862355198526914592) (lf 5973155865)) (node (lf 9076653869361651826838) (lf 1117015860944044076) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287348809) (lf 1117010363385823316) (lf 53332287348809) (lf 53332287348809)) (node (lf 1085497268139327664) (lf 6493929530858903093260) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 6509830169) (lf 17046757428) (lf 122056797306916) (lf 6509830169)) (node (lf 97926681115941660810297348) (lf 8855446057362144362542) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101321431) (lf 1022395190134030348) (lf 15101321431) (lf 15101321431)) (node (lf 113643491687329514818043960) (lf 7969687072256372719630) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 1253511) (lf 3244337) (lf 8117423157731438084116) (lf 1253511)) (node (lf 1400875) (lf 1080981567239487574) (lf 8117504250012521594950) (lf 1400875)) (node (lf 130305886822541) (lf 9150503894947532996662) (lf 130305886822541) (lf 130305886822541)) (node (lf 9076870067985174806694) (lf 16845586458) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7674638256168252850316) (lf 3490145) (lf 7969876227838769135638) (lf 7674638256168252850316)) (node (lf 1466419) (lf 136347495333932) (lf 1466419) (lf 1466419)) (node (lf 981902380672499858) (lf 139652607197242) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7584194637) (lf 1044959920871243838) (lf 7584194637) (lf 7584194637))) (node (node (lf 50031738707979) (lf 131948911886341) (lf 8117396142730743578656) (lf 50031738707979)) (node (lf 136901614297257) (lf 981880382318608430) (lf 136901614297257) (lf 136901614297257)) (node (lf 1117015867454570696) (lf 1080990361923141716) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 2023651) (lf 7674638245168773726220) (lf 2023651) (lf 2023651))) (node (node (lf 12013838499) (lf 1080963975053443126) (lf 122056931524646) (lf 12013838499)) (node (lf 127008023060679) (lf 1035927976698888244) (lf 127008023060679) (lf 127008023060679)) (node (lf 53332555800609) (lf 16845471756) (lf 53332555800609) (lf 53332555800609)) (node (lf 2056411) (lf 90169483231246) (lf 2056411) (lf 2056411))))) (node (node (node (node (lf 548899) (lf 3227913) (lf 8117504219226196017166) (lf 548899)) (node (lf 125355601207428) (lf 17046126597) (lf 8191327243009885143088) (lf 125355601207428)) (node (lf 15638012101) (lf 117653516222516) (lf 15638012101) (lf 15638012101)) (node (lf 1013431976714698912) (lf 1022418280415428628) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 10403029131) (lf 3522875) (lf 7674539171474529533974) (lf 10403029131)) (node (lf 26941189349415) (lf 1026943869403299936) (lf 127558247841886) (lf 26941189349415)) (node (lf 1071971074081079438) (lf 1144034164334084150) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 132506789404873) (lf 1022421580024102948) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10182981044251920580612) (lf 3375473) (lf 7231844337501482516506) (lf 10182981044251920580612)) (node (lf 34638441930791) (lf 136347495383084) (lf 34638441930791) (lf 34638441930791)) (node (lf 103367511432038939215151174) (lf 1080976068271833164) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1958119) (lf 990910671921840216) (lf 1958119) (lf 1958119))) (node (node (lf 1220749) (lf 1035923580733145134) (lf 8117540257918819696672) (lf 1220749)) (node (lf 1564857) (lf 1026916379263451182) (lf 1564857) (lf 1564857)) (node (lf 9224371956933029675162) (lf 1144046261109653590) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 7852433461) (lf 5534689832924518449166) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 7158066364012550996100) (lf 3326229) (lf 6493947549655459119124) (lf 7158066364012550996100)) (node (lf 127005875364007) (lf 139651668041804) (lf 8117540271112959230008) (lf 127005875364007)) (node (lf 14698504387) (lf 139652607197236) (lf 14698504387) (lf 14698504387)) (node (lf 107598678076771388835266596) (lf 1022418280549646358) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1171471) (lf 3490125) (lf 8560009908611962896406) (lf 1171471)) (node (lf 96218744414351) (lf 1080990363332509798) (lf 96218744414351) (lf 96218744414351)) (node (lf 14027432137) (lf 112155823800378) (lf 14027432137) (lf 14027432137)) (node (lf 9150666052578913616040) (lf 1044959919260631078) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 963870386017198214) (lf 3449251) (lf 7969849208440028119066) (lf 963870386017198214)) (node (lf 101717107859607) (lf 981902372551442476) (lf 101717107859607) (lf 101717107859607)) (node (lf 122609976533143) (lf 8855464088253328293964) (lf 122609976533143) (lf 122609976533143)) (node (lf 132507192074449) (lf 16846225512) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 4228079639) (lf 117656670355508) (lf 101166076067876) (lf 4228079639)) (node (lf 13624713411) (lf 139649654358062) (lf 13624713411) (lf 13624713411)) (node (lf 15101305051) (lf 1144040764222521440) (lf 15101305051) (lf 15101305051)) (node (lf 17114783959) (lf 7674521152677973508110) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1237127) (lf 3227943) (lf 6789194534027151147028) (lf 1237127)) (node (lf 7046897705) (lf 136348502523988) (lf 122058542137406) (lf 7046897705)) (node (lf 114912724082885) (lf 1008906378532044854) (lf 114912724082885) (lf 114912724082885)) (node (lf 61029808136231) (lf 1022413882771505178) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 3288604689) (lf 3227993) (lf 96767089967126) (lf 3288604689)) (node (lf 62125695672337) (lf 1026916379263352876) (lf 62125695672337) (lf 62125695672337)) (node (lf 8855446076609772716176) (lf 981902372551442490) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 2056431) (lf 1022425979412856888) (lf 2056431) (lf 2056431))) (node (node (lf 14563877015) (lf 17046757381) (lf 90170691190816) (lf 14563877015)) (node (lf 66524279136309) (lf 1117018059967332396) (lf 66524279136309) (lf 66524279136309)) (node (lf 66526963769369) (lf 1035947767908483156) (lf 66526963769369) (lf 66526963769369)) (node (lf 974947) (lf 82472767504396) (lf 974947) (lf 974947))) (node (node (lf 15100813465) (lf 100064484294710) (lf 96768163708966) (lf 15100813465)) (node (lf 918844288368394372) (lf 9150620984139798331438) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 140202699612375) (lf 1022407284762116108) (lf 140202699612375) (lf 140202699612375)) (node (lf 136905775325369) (lf 6493974567954688507918) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 1253509) (lf 3424565) (lf 107762072190996) (lf 1253509)) (node (lf 3020251147) (lf 139652338728967) (lf 120959567364166) (lf 3020251147)) (node (lf 8707854109071898132620) (lf 1026920777310175286) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 66528037642343) (lf 1022418281220735008) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 3422724115) (lf 3424613) (lf 7674737329858134196246) (lf 3422724115)) (node (lf 3959873587) (lf 100061195714604) (lf 3959873587) (lf 3959873587)) (node (lf 46734814781461) (lf 1117015860944044090) (lf 46734814781461) (lf 46734814781461)) (node (lf 7315693613) (lf 15235317828) (lf 7315693613) (lf 7315693613))) (node (node (lf 10805797013) (lf 17046011911) (lf 8191210140623480274976) (lf 10805797013)) (node (lf 1116994424628641944) (lf 139649654095918) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 9150593986187843141784) (lf 139654083772500) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 2056403) (lf 7674674273965792755724) (lf 2056403) (lf 2056403))) (node (node (lf 8338730055520019054755) (lf 1116992772072472630) (lf 8560118009296671146032) (lf 8338730055520019054755)) (node (lf 4899528773) (lf 112155286782004) (lf 4899528773) (lf 4899528773)) (node (lf 106389051217826615441096736) (lf 1022405085873045518) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 25502253148) (lf 6789194530728616263694) (lf 25502253148) (lf 25502253148))))) (node (node (node (node (lf 1335429) (lf 3178765) (lf 8191345238716696985614) (lf 1335429)) (node (lf 56628540203047) (lf 112159112200268) (lf 122057602613296) (lf 56628540203047)) (node (lf 1663051) (lf 126450682986548) (lf 1663051) (lf 1663051)) (node (lf 827491) (lf 1022425976996937748) (lf 827491) (lf 827491))) (node (node (lf 11476787339) (lf 3195205) (lf 84672461881366) (lf 11476787339)) (node (lf 25841409253391) (lf 1117015861816655968) (lf 25841409253391) (lf 25841409253391)) (node (lf 1712209) (lf 9150593966940080570422) (lf 1712209) (lf 1712209)) (node (lf 136905372803301) (lf 1022435873675477028) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1237015) (lf 3482023) (lf 8117288053041151606810) (lf 1237015)) (node (lf 34638307680295) (lf 981896874993221676) (lf 34638307680295) (lf 34638307680295)) (node (lf 103367511432038389123694614) (lf 8265105227498765598796) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1958063) (lf 14496325720) (lf 1958063) (lf 1958063))) (node (node (lf 990879889287708812) (lf 139649654759470) (lf 8560280130087163756576) (lf 990879889287708812)) (node (lf 12819308705) (lf 918829987132964910) (lf 12819308705) (lf 12819308705)) (node (lf 1810525) (lf 8855446081551400173658) (lf 1810525) (lf 1810525)) (node (lf 8121147495) (lf 6789068429939049660430) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 303109) (lf 3326231) (lf 6493974571253223391252) (lf 303109)) (node (lf 8486322024707362447494) (lf 119855827861588) (lf 122058139484216) (lf 8486322024707362447494)) (node (lf 44535388921869) (lf 1035953265466703924) (lf 44535388921869) (lf 44535388921869)) (node (lf 134705812644005) (lf 1022435872735952918) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 9731956875) (lf 3342673) (lf 90170020102166) (lf 9731956875)) (node (lf 7010555477762724118670) (lf 139653412855910) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 15101206729) (lf 1026932871938015290) (lf 15101206729) (lf 15101206729)) (node (lf 909387) (lf 1022425978875985968) (lf 909387) (lf 909387))) (node (node (lf 2214797335) (lf 3375485) (lf 108861986488346) (lf 2214797335)) (node (lf 100617327796375) (lf 139652338729004) (lf 100617327796375) (lf 100617327796375)) (node (lf 8191327264458147414166) (lf 1144040762880344140) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 132507057856689) (lf 7231763265011608305676) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 6375858203) (lf 125351036878855) (lf 8560172045895129923620) (lf 6375858203)) (node (lf 8338874188302428700867) (lf 9150548926545760272430) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1826911) (lf 9150621013826612281444) (lf 1826911) (lf 1826911)) (node (lf 16577650871) (lf 82472901722126) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 598023) (lf 3391789) (lf 7231952420594004721684) (lf 598023)) (node (lf 15637749927) (lf 17046757460) (lf 108864805060676) (lf 15637749927)) (node (lf 121510062301381) (lf 1116992771199549494) (lf 121510062301381) (lf 121510062301381)) (node (lf 131407277777063) (lf 1022425977399590938) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 10805715087) (lf 3391835) (lf 8560117995003019984918) (lf 10805715087)) (node (lf 11879702697) (lf 100059182432300) (lf 11879702697) (lf 11879702697)) (node (lf 5704933443) (lf 1080981565829988410) (lf 5704933443) (lf 5704933443)) (node (lf 1859755) (lf 1022438074040942648) (lf 1859755) (lf 1859755))) (node (node (lf 14563942553) (lf 100059182366725) (lf 7305703374689027883040) (lf 14563942553)) (node (lf 11511025036863824265240) (lf 1117024657037197356) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 103972048137830297449857048) (lf 1026943867054456916) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 679987) (lf 7231844329804901122060) (lf 679987) (lf 679987))) (node (node (lf 15100813465) (lf 1008906381015384118) (lf 8117423167627042734118) (lf 15100813465)) (node (lf 1026932878649892996) (lf 1144050656471875630) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1843297) (lf 1022425976460066828) (lf 1843297) (lf 1843297)) (node (lf 136904835801273) (lf 7674566188674247294990) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 1384593) (lf 3473719) (lf 114359142055956) (lf 1384593)) (node (lf 11745452195) (lf 1026940570734198874) (lf 8191327260602071187536) (lf 11745452195)) (node (lf 14027415695) (lf 8043744286519220420662) (lf 14027415695) (lf 14027415695)) (node (lf 66527500754985) (lf 1022431475360464928) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 10403094675) (lf 3359079) (lf 114359276273686) (lf 10403094675)) (node (lf 100067571941522) (lf 1026920777309929516) (lf 100067571941522) (lf 100067571941522)) (node (lf 51132995510293) (lf 139653278367802) (lf 51132995510293) (lf 51132995510293)) (node (lf 16175177933) (lf 1022438074980466758) (lf 16175177933) (lf 16175177933))) (node (node (lf 10403094669) (lf 819750798753185838) (lf 7969876233336327274528) (lf 10403094669)) (node (lf 1414162721943142426) (lf 8043600166933097791534) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 51133398278171) (lf 8855419057754612645974) (lf 51133398278171) (lf 51133398278171)) (node (lf 1728691) (lf 7305793435686459179020) (lf 1728691) (lf 1728691))) (node (node (lf 55528894308389) (lf 139650191630390) (lf 7305793455477668479024) (lf 55528894308389)) (node (lf 5436416069) (lf 123151745237044) (lf 5436416069) (lf 5436416069)) (node (lf 123710025212113) (lf 1022413881966198798) (lf 123710025212113) (lf 123710025212113)) (node (lf 1148555360443678942) (lf 8191147080333092323342) (lf 1148555360443678942) (lf 1148555360443678942)))))) (node (node (node (node (node (lf 286727) (lf 3162371) (lf 8117423154432903200782) (lf 286727)) (node (lf 88255274414894044026257412) (lf 119855693643834) (lf 107763951239216) (lf 88255274414894044026257412)) (node (lf 7047159881) (lf 112155823800372) (lf 7047159881) (lf 7047159881)) (node (lf 123709890961617) (lf 1022435872199081998) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 7379454317793767374980) (lf 3277113) (lf 127553281785876) (lf 7379454317793767374980)) (node (lf 26941055082509) (lf 1080983766396960858) (lf 127557308317776) (lf 26941055082509)) (node (lf 16040730767) (lf 9150548930943806783542) (lf 16040730767) (lf 16040730767)) (node (lf 66528037642313) (lf 1130525562998865952) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 14161207443) (lf 3309929) (lf 120956346138646) (lf 14161207443)) (node (lf 11363716797751741530148) (lf 112155286781996) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 102762974726248130400518164) (lf 139654083772474) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7584210991) (lf 1022435876628267088) (lf 7584210991) (lf 7584210991))) (node (node (lf 1810587) (lf 95663149137927) (lf 7969885240535582031904) (lf 1810587)) (node (lf 4228341807) (lf 9150404811357684154414) (lf 4228341807) (lf 4228341807)) (node (lf 12765561280206010400794) (lf 1144037465016500310) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 8121131093) (lf 8117459182130410602508) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 1597575) (lf 3326221) (lf 5682272796012252938260) (lf 1597575)) (node (lf 96218610196643) (lf 1026932874152804428) (lf 104465953177656) (lf 96218610196643)) (node (lf 1679563) (lf 1008923970718318644) (lf 1679563) (lf 1679563)) (node (lf 1892579) (lf 15234924564) (lf 1892579) (lf 1892579))) (node (node (lf 1155085) (lf 3211591) (lf 7010483406417541988374) (lf 1155085)) (node (lf 97318524510375) (lf 1035953267681312868) (lf 97318524510375) (lf 97318524510375)) (node (lf 62127843418129) (lf 1144039661892304950) (lf 62127843418129) (lf 62127843418129)) (node (lf 136905372803273) (lf 1022413883576811558) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 100615582834835) (lf 3506547) (lf 91269800181786) (lf 100615582834835)) (node (lf 93696104730989123407855638) (lf 117653516222508) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804653084887) (lf 8265123241897275113548) (lf 135804653084887) (lf 135804653084887)) (node (lf 62129722695729) (lf 15235514460) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 2214780943) (lf 100059182432263) (lf 91270471270436) (lf 2214780943)) (node (lf 12416589985) (lf 963865983540953134) (lf 12416589985) (lf 12416589985)) (node (lf 6241869909) (lf 9150666044325327929434) (lf 6241869909) (lf 6241869909)) (node (lf 7986667575) (lf 6051207674188580175886) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1613957) (lf 3277089) (lf 8117288049742616723476) (lf 1613957)) (node (lf 3825541159) (lf 125351037140999) (lf 108864402407486) (lf 3825541159)) (node (lf 44535388872717) (lf 1117019159478976564) (lf 44535388872717) (lf 44535388872717)) (node (lf 9003074085041039229092) (lf 10067140630) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1140973581) (lf 3359063) (lf 8117315072439892623382) (lf 1140973581)) (node (lf 8781505959233624260750) (lf 139654083960944) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 123709085556937) (lf 117653516222522) (lf 123709085556937) (lf 123709085556937)) (node (lf 13355938164704931299370) (lf 1044959919931719728) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 5972893717) (lf 3506557) (lf 120956614574106) (lf 5972893717)) (node (lf 9076653869361651925158) (lf 1026943867054456876) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777753) (lf 1026938369496236116) (lf 1777753) (lf 1777753)) (node (lf 8892402629997261095088) (lf 6051198665889813790732) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10551816850932691550222) (lf 17046077445) (lf 118758262374436) (lf 10551816850932691550222)) (node (lf 55531042086981) (lf 9150566940944269787182) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025195735) (lf 1144046262183395430) (lf 123710025195735) (lf 123710025195735)) (node (lf 13872496543863466164312) (lf 7231817309306648477710) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 79791760605869320014184452) (lf 3408175) (lf 101165002326036) (lf 79791760605869320014184452)) (node (lf 15637815465) (lf 1026938369496236039) (lf 120959433146436) (lf 15637815465)) (node (lf 130306155323533) (lf 8265060179407863906358) (lf 130306155323533) (lf 130306155323533)) (node (lf 9076870068535266394278) (lf 1130525562596212762) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 11879587985) (lf 3318163) (lf 104463671476246) (lf 11879587985)) (node (lf 16174686377) (lf 123151745187884) (lf 16174686377) (lf 16174686377)) (node (lf 14430134419) (lf 1035947767908483130) (lf 14430134419) (lf 14430134419)) (node (lf 1941613) (lf 972881979761164350) (lf 1941613) (lf 1941613))) (node (node (lf 6107127819) (lf 8926167084) (lf 96767761055776) (lf 6107127819)) (node (lf 12416639145) (lf 918829986595897390) (lf 12416639145) (lf 12416639145)) (node (lf 136903762043033) (lf 1080989262411497556) (lf 136903762043033) (lf 136903762043033)) (node (lf 2007251) (lf 90169349013516) (lf 2007251) (lf 2007251))) (node (node (lf 87650737709102135901454371) (lf 1035927978779656246) (lf 114360350015526) (lf 87650737709102135901454371)) (node (lf 12027736542807803314182) (lf 981884780365135924) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 53332690018337) (lf 1130525561656688652) (lf 53332690018337) (lf 53332690018337)) (node (lf 1121531562716496056) (lf 87970459942926) (lf 1121531562716496056) (lf 1121531562716496056))))) (node (node (node (node (lf 548875) (lf 3383707) (lf 8117450176030667472910) (lf 548875)) (node (lf 1026913085091496068) (lf 131950321729594) (lf 8117504237917893689392) (lf 1026913085091496068)) (node (lf 15638012103) (lf 1035940071326974004) (lf 15638012103) (lf 15638012103)) (node (lf 1013431976714764496) (lf 1022401787740766228) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 2885787659) (lf 3440955) (lf 6789095455934860443670) (lf 2885787659)) (node (lf 11068532857727317475340) (lf 139652607549530) (lf 127557845188696) (lf 11068532857727317475340)) (node (lf 16040845455) (lf 8486484158687564480566) (lf 16040845455) (lf 16040845455)) (node (lf 132506789404901) (lf 1022408385884373028) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 46732801122323) (lf 3506539) (lf 6493974574551758274586) (lf 46732801122323)) (node (lf 34638441930803) (lf 125351036928044) (lf 34638441930803) (lf 34638441930803)) (node (lf 52232775720983) (lf 1008918473160163404) (lf 52232775720983) (lf 52232775720983)) (node (lf 1974511) (lf 1044959922079203408) (lf 1974511) (lf 1974511))) (node (node (lf 1319053) (lf 1008901982968873006) (lf 8117504229121800667168) (lf 1319053)) (node (lf 17114325167) (lf 963865983540740142) (lf 17114325167) (lf 17114325167)) (node (lf 122610245066907) (lf 9150621006130030886998) (lf 122610245066907) (lf 122610245066907)) (node (lf 958517) (lf 120955675049996) (lf 958517) (lf 958517)))) (node (node (node (lf 1335443) (lf 3227925) (lf 7969669061156398088212) (lf 1335443)) (node (lf 100617059360931) (lf 139651667558405) (lf 108863999754296) (lf 100617059360931)) (node (lf 1663171) (lf 139652338729012) (lf 1663171) (lf 1663171)) (node (lf 57731139018789) (lf 1022407285433204758) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 13758472331) (lf 3162443) (lf 7969714098252183502870) (lf 13758472331)) (node (lf 105015240155279) (lf 1117018059967332359) (lf 105015240155279) (lf 105015240155279)) (node (lf 12396716465226405969936) (lf 9150666024534118629430) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 8855486620552901755048) (lf 1022431475763118118) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 819738705199775878) (lf 3375481) (lf 7969786158045244817434) (lf 819738705199775878)) (node (lf 105015777091751) (lf 131948912214060) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804250415255) (lf 1144034165810479180) (lf 135804250415255) (lf 135804250415255)) (node (lf 111225344864161882050265136) (lf 16846143582) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 6375612431) (lf 112155286732807) (lf 96768029491236) (lf 6375612431)) (node (lf 5033746499) (lf 1035923578652622894) (lf 5033746499) (lf 5033746499)) (node (lf 6510321741) (lf 8855464099248444571744) (lf 6510321741) (lf 6510321741)) (node (lf 16712130775) (lf 7010438366023221690382) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 319495) (lf 3260709) (lf 7969732111551181389844) (lf 319495)) (node (lf 7046766629) (lf 131950455947348) (lf 118760007204926) (lf 7046766629)) (node (lf 100344237589254090412032012) (lf 139654620708916) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1892455) (lf 1130491477735243802) (lf 1892455) (lf 1892455))) (node (node (lf 2214731789) (lf 3490135) (lf 8117360108436166410262) (lf 2214731789)) (node (lf 62125695688745) (lf 95663149137964) (lf 62125695688745) (lf 62125695688745)) (node (lf 132505178579089) (lf 131948912214074) (lf 132505178579089) (lf 132505178579089)) (node (lf 1941707) (lf 1022421581366280248) (lf 1941707) (lf 1941707))) (node (node (lf 10268893333) (lf 100064618266629) (lf 7674584212968361459744) (lf 10268893333)) (node (lf 9076653868811560468630) (lf 139653009899564) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526963769431) (lf 139652338729044) (lf 66526963769431) (lf 66526963769431)) (node (lf 958563) (lf 7231799293808627335180) (lf 958563) (lf 958563))) (node (node (lf 6509830161) (lf 100064484081718) (lf 127554355527716) (lf 6509830161)) (node (lf 97926681115943860034904068) (lf 1144037462332145710) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 140202833862871) (lf 1022399588180606988) (lf 140202833862871) (lf 140202833862871)) (node (lf 13872496543862660726840) (lf 8117261024846317568014) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 1384583) (lf 3260721) (lf 8560145015501272629268) (lf 1384583)) (node (lf 3154485291) (lf 1080981567373705302) (lf 114362497499206) (lf 3154485291)) (node (lf 8707854109071898132676) (lf 1144026467752575030) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1908841) (lf 1022407286104293408) (lf 1908841) (lf 1908841))) (node (node (lf 1204243) (lf 3514795) (lf 8117450180428713984022) (lf 1204243)) (node (lf 3691421747) (lf 17046077484) (lf 3691421747) (lf 3691421747)) (node (lf 48933972369429) (lf 1026943867054456890) (lf 48933972369429) (lf 48933972369429)) (node (lf 7584194605) (lf 12751495230) (lf 7584194605) (lf 7584194605))) (node (node (lf 14698111123) (lf 136348368306220) (lf 101165807632416) (lf 14698111123)) (node (lf 136901614297241) (lf 1008901980485484590) (lf 136901614297241) (lf 136901614297241)) (node (lf 1008925627905540248) (lf 1117019159478976596) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2023635) (lf 8117360102938608271372) (lf 2023635) (lf 2023635))) (node (node (lf 11476983971) (lf 1080963973643681799) (lf 127554489745446) (lf 11476983971)) (node (lf 15503909063) (lf 1080963973643681844) (lf 15503909063) (lf 15503909063)) (node (lf 53332555735073) (lf 1130484879860072462) (lf 53332555735073) (lf 53332555735073)) (node (lf 208914994790492) (lf 6789149494732342476814) (lf 208914994790492) (lf 208914994790492))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260681) (lf 114358739402766) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 17046741050) (lf 118759067680816) (lf 1368103)) (node (lf 14564335817) (lf 119852807913524) (lf 14564335817) (lf 14564335817)) (node (lf 1013431976446263456) (lf 1130504671472320532) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 11476770955) (lf 3350935) (lf 7969687076654419230742) (lf 11476770955)) (node (lf 26941189349391) (lf 1035951068658057312) (lf 26941189349391) (lf 26941189349391)) (node (lf 1071978771065159822) (lf 8412724203990356328502) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 132506789404841) (lf 1130507971080994852) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 10182981059645284720644) (lf 3408241) (lf 7305631313796454940698) (lf 10182981059645284720644)) (node (lf 34638441930775) (lf 17046126636) (lf 34638441930775) (lf 34638441930775)) (node (lf 103367511432038939215151126) (lf 1117004865827668044) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16040911023) (lf 1022438076188426328) (lf 16040911023) (lf 16040911023))) (node (node (lf 14832279693) (lf 1080959577006932014) (lf 8191327234213792120864) (lf 14832279693)) (node (lf 1564849) (lf 1080959575597203502) (lf 1564849) (lf 1564849)) (node (lf 9224371956933029609626) (lf 1144050659156230230) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16712114405) (lf 5682263785514463297550) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 1089541) (lf 3162391) (lf 6789095454835348815892) (lf 1089541)) (node (lf 6715398561535624495238) (lf 117656670355540) (lf 118759604551736) (lf 6715398561535624495238)) (node (lf 14698504331) (lf 1026943867054456884) (lf 14698504331) (lf 14698504331)) (node (lf 130307766132933) (lf 1022425977131155478) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 3154255887) (lf 3211601) (lf 87970996813846) (lf 3154255887)) (node (lf 105015105904783) (lf 1080990363466727526) (lf 105015105904783) (lf 105015105904783)) (node (lf 15101206733) (lf 963882476215304250) (lf 15101206733) (lf 15101206733)) (node (lf 893027) (lf 15235072038) (lf 893027) (lf 893027))) (node (node (lf 963870385950048390) (lf 3473785) (lf 8191210137324945391642) (lf 963870385950048390)) (node (lf 135802102669463) (lf 1008923970718318636) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804653068439) (lf 9150611993433217990732) (lf 135804653068439) (lf 135804653068439)) (node (lf 132507192074417) (lf 5682236762817187397644) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 6375563287) (lf 119855693643828) (lf 104464611000356) (lf 6375563287)) (node (lf 14161584323) (lf 8043744282121173909550) (lf 14161584323) (lf 14161584323)) (node (lf 14832853197) (lf 1144046261780742240) (lf 14832853197) (lf 14832853197)) (node (lf 17114783927) (lf 8117243010447808053262) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1368199) (lf 3260711) (lf 8117360107336654782484) (lf 1368199)) (node (lf 11342766245) (lf 17046339589) (lf 127556100358206) (lf 11342766245)) (node (lf 121510062301387) (lf 1026920777309962294) (lf 121510062301387) (lf 121510062301387)) (node (lf 108203214782563847118798918) (lf 1022418280818081818) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 5436088337) (lf 3277145) (lf 7674674279463350894614) (lf 5436088337)) (node (lf 11215841098488869093392) (lf 1035923578652311596) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1728595) (lf 1008923970718318650) (lf 1728595) (lf 1728595)) (node (lf 1958091) (lf 1022431476971077688) (lf 1958091) (lf 1958091))) (node (node (lf 12416393365) (lf 17046740999) (lf 91270202834976) (lf 12416393365)) (node (lf 66524279136297) (lf 139653278367788) (lf 66524279136297) (lf 66524279136297)) (node (lf 103971162662587912732344344) (lf 1080983764853276756) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 974899) (lf 7231817308207136849932) (lf 974899) (lf 974899))) (node (node (lf 1319057) (lf 963870384741597238) (lf 8117396146029278461990) (lf 1319057)) (node (lf 8412634141899923931268) (lf 1144040760867078190) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 17114587355) (lf 1022408384273760268) (lf 17114587355) (lf 17114587355)) (node (lf 136905641238745) (lf 6789122473134578204686) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 1384581) (lf 3473717) (lf 108861583835156) (lf 1384581)) (node (lf 3154468899) (lf 139652339130454) (lf 122059079008326) (lf 3154468899)) (node (lf 8707854107422429315212) (lf 1080963973643927606) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129454243913) (lf 1130507970812559392) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 5570207763) (lf 3457381) (lf 7969885235038023893014) (lf 5570207763)) (node (lf 3959840787) (lf 963870381587218476) (lf 3959840787) (lf 3959840787)) (node (lf 51133264076869) (lf 139653009899578) (lf 51133264076869) (lf 51133264076869)) (node (lf 893005) (lf 16845930564) (lf 893005) (lf 893005))) (node (node (lf 10805797005) (lf 17046757420) (lf 104464342564896) (lf 10805797005)) (node (lf 1414164371814629418) (lf 819750793585803310) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1117015867454455960) (lf 139654620708948) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 2056371) (lf 8117396131735627300876) (lf 2056371) (lf 2056371))) (node (node (lf 1351717) (lf 1116992771199516679) (lf 101166881374256) (lf 1351717)) (node (lf 5436416071) (lf 5637619764) (lf 5436416071) (lf 5436416071)) (node (lf 12986944728738600517664) (lf 1022407284896333838) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 208914994790492) (lf 7305703364793423233038) (lf 208914994790492) (lf 208914994790492))))) (node (node (node (node (lf 1597573) (lf 3195149) (lf 120955809267726) (lf 1597573)) (node (lf 88858040197222780681601030) (lf 112155823800327) (lf 127555160834096) (lf 88858040197222780681601030)) (node (lf 6107537483) (lf 131948912214068) (lf 6107537483) (lf 6107537483)) (node (lf 843875) (lf 1022431474555158548) (lf 843875) (lf 843875))) (node (node (lf 13624270987) (lf 3227973) (lf 6051252714582900473878) (lf 13624270987)) (node (lf 61026049777679) (lf 139653010202720) (lf 61026049777679) (lf 61026049777679)) (node (lf 53331750395977) (lf 1144037462869016630) (lf 53331750395977) (lf 53331750395977)) (node (lf 132506789388489) (lf 1022438072698765348) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 5838675991) (lf 3359091) (lf 8191075029336124031002) (lf 5838675991)) (node (lf 34638307680279) (lf 1008918473160097836) (lf 34638307680279) (lf 34638307680279)) (node (lf 122610110882003) (lf 8486466156383682871372) (lf 122610110882003) (lf 122610110882003)) (node (lf 1974385) (lf 15235481688) (lf 1974385) (lf 1974385))) (node (node (lf 2214813719) (lf 139649654046727) (lf 120957017227296) (lf 2214813719)) (node (lf 12819243169) (lf 8043699246124900122670) (lf 12819243169) (lf 12819243169)) (node (lf 53332555817045) (lf 9150593986731289870426) (lf 53332555817045) (lf 53332555817045)) (node (lf 8121147479) (lf 8191020979543525720078) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 565253) (lf 3359007) (lf 6789122476433113088020) (lf 565253)) (node (lf 8486322024707295297670) (lf 123154228576340) (lf 127555697705016) (lf 8486322024707295297670)) (node (lf 51132458688581) (lf 1080989262411497524) (lf 51132458688581) (lf 51132458688581)) (node (lf 128108474179749) (lf 990874388038123542) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 11745239183) (lf 3375445) (lf 6494001593950499291158) (lf 11745239183)) (node (lf 8781505959783715651750) (lf 139653412601863) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16174948553) (lf 1035940071326974010) (lf 16174948553) (lf 16174948553)) (node (lf 909355) (lf 1022431476434206768) (lf 909355) (lf 909355))) (node (node (lf 3825410071) (lf 3391869) (lf 114359544709146) (lf 3825410071)) (node (lf 105015642742935) (lf 1008926169741606956) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798002144061571222) (lf 9150666036628746534988) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 132507057660081) (lf 7305550241306580729868) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 4228046863) (lf 126452763508788) (lf 107763145932836) (lf 4228046863)) (node (lf 1613893) (lf 1144031964773924910) (lf 1613893) (lf 1613893)) (node (lf 53332690034775) (lf 1144040764490956900) (lf 53332690034775) (lf 53332690034775)) (node (lf 2039929) (lf 5903651735997144842254) (lf 2039929) (lf 2039929)))) (node (node (node (lf 204817) (lf 3440941) (lf 7674674278363839266836) (lf 204817)) (node (lf 11879653541) (lf 981902375437156438) (lf 7969930296323065118788) (lf 11879653541)) (node (lf 130306155323589) (lf 139650191015990) (lf 130306155323589) (lf 130306155323589)) (node (lf 128108608413863) (lf 1022431474957811738) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 11879456911) (lf 3440987) (lf 101165136543766) (lf 11879456911)) (node (lf 132503030849705) (lf 3892740140) (lf 132503030849705) (lf 132503030849705)) (node (lf 6107619411) (lf 1117010363385823290) (lf 6107619411) (lf 6107619411)) (node (lf 2056395) (lf 1044959920468590648) (lf 2056395) (lf 2056395))) (node (node (lf 14564139161) (lf 100064484048940) (lf 7674638256163890004000) (lf 14564139161)) (node (lf 11511308765289750364184) (lf 139654083772460) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 123709622509769) (lf 1035951066443415636) (lf 123709622509769) (lf 123709622509769)) (node (lf 13651122103079349665842) (lf 7674566187574735667212) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 15100813457) (lf 1008906381149601846) (lf 104464745218086) (lf 15100813457)) (node (lf 1630279) (lf 100059450884148) (lf 1630279) (lf 1630279)) (node (lf 53332690051161) (lf 1022431474018287628) (lf 53332690051161) (lf 53332690051161)) (node (lf 1121531563521933528) (lf 7969714093854136991758) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 1646737) (lf 3522871) (lf 118757188632596) (lf 1646737)) (node (lf 11745452171) (lf 1026940570868416602) (lf 118761215164496) (lf 11745452171)) (node (lf 14966988999) (lf 8265105215404137693238) (lf 14966988999) (lf 14966988999)) (node (lf 66528037642341) (lf 1022435873407041568) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 12013707411) (lf 3408231) (lf 8117540252421261557782) (lf 12013707411)) (node (lf 31339638579237) (lf 1035927976698888236) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327135043605) (lf 1080990361923141690) (lf 64327135043605) (lf 64327135043605)) (node (lf 15906676941) (lf 1022439174492110918) (lf 15906676941) (lf 15906676941))) (node (node (lf 1269909) (lf 95666437570606) (lf 8117450185926272122912) (lf 1269909)) (node (lf 11584834533905444192282) (lf 8264961095818015064110) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 50033349713947) (lf 9150566962934502342742) (lf 50033349713947) (lf 50033349713947)) (node (lf 9224480056518695862450) (lf 7674728317161321299980) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 55528894341157) (lf 139650190983175) (lf 7674728336952530599984) (lf 55528894341157)) (node (lf 5973286981) (lf 125351036928052) (lf 5973286981) (lf 5973286981)) (node (lf 123710025212065) (lf 1022418280012775438) (lf 123710025212065) (lf 123710025212065)) (node (lf 1148555360443678910) (lf 96766553096206) (lf 1148555360443678910) (lf 1148555360443678910)))))))
set_option maxRecDepth 524288 in
private def p35741 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3bdc4be8f2904a200fc043813902aa05647258e2901e213f408a882d1276220c1b1836506360c1475c820f1d494f366a885b11a4d4f2e2d485a71a1d25f636a80530dc2015c16080550ed61ddc1a58ee51d9a392c7068eb906360a6c4be53c982aa04ba9e3c88510d94f161f8849aa78715ac9e0c4d3010d4efe49a887aa77b1e4c491c93512461d7a414c93910514eee9be8890a6271e8c28a93130cad4ee636f86d527614ede45b93b59276207a9d9c15d01cf039c04353b180a6016424a53ab8daa1d143b1876b27354e963b586d50ec61a9c3a193a3882e1f7a9cec0e9010d29f63b5876327461f8c9d58a7d02ba3a3253ed3ab0ec61dac9d187e10d4e1aa49ce8e8d274a29f40c98f28a74b1b7c36a8749274a039c9d953ab8ec61dac9d187e10fc64e7436a93ab27621d249d287630ed61f8435386a90dbe1b5417493b3810e4b940298494a7631a9c35487ed14fa3ca43038d53897216ea53ec7ed1aa61fb42d384c514f94eae3b1876b27461f8435387e3273a1fb438f80750ad60564714803b276212e42dd83dd1e523bdc27e8d53a756168c6a953b18fda3c4c06b93b327623ca29d9c5ef1b32169c6ae53b19e261fb436f85bb030e10e40cd8e6d1bda11cc04683d901560ecc40f8f0512760fdc45b84ae94ff13143a44a7d94fe29f404348bf917e140a9d7d2ab10f14e8e9d186a704d24e7436a83a10e9213143f58373273d4eb640b8115122620c2980c0672602235a9d5cd531aba16a42658d10a74f4e9c40a53a991aa4e9e49588b8a74b3c4c36f8047008211cc77b8ded088e289a9d1c6d527430e843a2484d925621329cfcab11566021a9cec76b0daa1d8c34e874527370e843f0539981c2021a9cbc15f010d4e5617183a8a7270ba41738086a72309cc1bd538fa53e1e34968538d8fda1c6421888050ede164a9c5c179030e45ca9c4c2f502d24adc2c18895912a226447253878fd61ecc38987fea6c71e9c9b15379a6f2300a465c93511954e160af8265270703ac0435381913222529bcd37915d94dfe43e937d923a240a9bcc6e726f2252c49e88ed0fe14de64459379189d4dee2a4928ca6f309cc36686c926ee2fc43db838d0ffd4dde17a838506ed4dd61bc9373a58224f29b8c4df0b054dbe26f85bf0b014db60b4936b8b8216129b4c94111d14d9e36d87790b314d9621886e4a6c7048c1945361897212529afc42708dd4d7620a8086a6b706841515359893a19bc3a15357a602019a9aac845110b24ac442488991ce22229a9c4df0a2d4d4632f86b0901f203c42d534f8dfa1d0a9a6c7110e914d2e48686c6a6931c343fe533788624cda9a3c12322154d163da87fc9017202c49f5343901e24f43f85341a6461b9299fc4b70c214cf64a588daa6770fbc94b53398e1a200a476c78d1841203640688ec8ae3040c09b456d8a92145a2a1c56d010615c2113c227058d14f62a1876f0a794cde38786e4a66b10cc2178034a6670fbc3dc866d0936124415c80e10185196e30f865aa663189c38a83ef0f7219b23fcc78d0ff14cbe1c887fea65b097412b8646a657189c3158238a64f4c9c363490991b624242c087590d8d4ca640789090d8d4c9e4878581264b203447148dd92822372991c42d085200d2990c6290c5600d2459c91d11654c7e396931d927e250448b531b89be048c28e531989b616942c0531790d2240649a8900a62b09bc16682a09217242c36353139206247446653118d8e238448e890ca61f09e417a837ea61b1274395530b91b64c264a5893ca60f2474435530581f6046a981c36300ce221c980c913102d4bfe17d877f020e0d2297ec0470132116c059420f808a095c10752fb89c6165297cc10101fe1dfa97bc12f0f7a04c294bc7bb252d461e28f85270efd46168c2918707ee46328c2c3f90806461297ac04302ae021a979c65f081e4b9a107c1e9041d45e68bc83f707ea45ea8bcd18507fa45e28c4c6ff0dfa1aba8c0d2f323120fd48c052f387f610048bc52f1856607bc140448989124bc41f8847f076611ba978c409081611ba977c4270dc90006007800109f60f22973c05725cd4bb602b825b010d4bae128835c8b23164437252e988561b92973c23b00660fc2972c059081e021a971d1a50e52464a970c6270fd61ecc3bf484b9276212a96ec05725b94b7e12b805703d208ea96ec23b003a021a96dc05704b208f296cc00f0006000403383e51022229649c88a4a5af1fac3d592ce898f131c04352d5a5a616141bc88db0ea6203c49e87f6a5a7222c449880f101a24f447185830b0a1d44968c6b90fed4b3e38d838f0ffd4b361b88373010d4b2e20c8086a5934b243fb893d101e222c48f83770d861d7a964c6b70d761d7c1bb92c7924624d444752c580f615ba961c71d09354b064a5888aa5334a642cd52a78c3a1e4c37a92a68a0f18742d586f3078e141c1828634a57f15242f952bd8c4a191295dc7bd0efd4ae620987dea56f05a41bf52b58fda138c2e984310b254ace3f684e30ba610c42cd52b18f1e4abe37c87f0a55b0de43a992a4a557250444652a985e20dda953c1ff0c694a961bd86bb0fe14a8e0b482790b061d741bf490b9282242a950c2f506f94a7e26d85a70b014a761d984090f2e0f6294dc16906f54a6627484eb00694a5e3138717046a19b2356c7b710091aae35580850d59) (ReplayFast.packedGroup 6 0x36c7c980392896151c3e38937126224744a08903121a24fc32b86c70fde0fdc21d93e8a89750cc57b54498f3a4a1c3928135221a3cc43c18b7b2892151c2ba87c7126e247448186570a264a542e88b88a8932dec8869433251e069c2a792e303be2dfaa23d443288a04d40aa94310e5248cc3e2927ea88b51148ea91f706364352a22d43f0e5248cc18d90fca88747bc91f831b221a15c409a8151026e01eca1dd43b23495106893915703423fcaa1fd1ef0e52479aa1ec09b018550ee01480c3287340940d0914aa86f087433a91eea1a7474c8fa831b21a550d610e8123219550ce886928f204a143c2889295091a49e285fc123043a42fa864c21d219150c690f92170f8a47da1dcc499092e0ee41f8542f87e218a41dd877ea8571dfc086942aa85b13942738034a8571b74a1553db828e00fc9ed542b8db6029499054298eca1db43ef542780a6015c16054258f2e1a743ef52b98dea07fc14550a980b214f21b7c36f215147868f0926a8c8b1e5c95c8644a83f04ac88a541d8f5e14fc3b387e2a78b45fc31791528fd300b421993c48fcf1f9c3b087e8a8371f643eb8160a8334f7430c540d881a104c1de53dd8ad24f72a05c15502a61f8a9fac70f084e125a88ac5670a7942a61b680869fb73f6c85481b322294f9688e90b103663f8253fc70f09721d222bec70f14fd01a6073806925ae011c53e93f528162ac4039807700ea4eac349807925ba0b8c388866f25ae4f9415f826d0dc6285c3c5861d0df227f44e48abd05de1e940ff8633281a23d44a589351116247c4a192a10ebe1fdc0b1857d09ae16742cc8a8ea7cb1e2c37c871125ae0e049f28a16a8174fd403482e3275619bc96b804714fa0dac1c583a903b62ac43c5861d0df2272454f81ff0c6623d449a89430fee16b452c53e5939209cc0ff82f127ca50329fac06925ae25ca9b4c38313f9264e4af89590706258a435c61f0e121e94a0e406981ce01a4a0789c901ce01a4a07804714fa2ac4073806910d6503c4ce80e7281e264c1c38a16932701140ff91b690d721ac4ac496ba6d224fa435c96b070e258a034c04714fa01a400e80770702506c1868237280e264c4bc89bb135226fc30e827905ea21ac1bb499380d201dc00e941b061a08dca038381008e29f4a0c93f51326282c552826f2552187c435c21d0f4a1c24448891d10d6240c38782a1281619629fad41b28320bbc1c081ff27ea507c4bf53f5a83650640ff801d0df21e3c0348077061a08dc1c0826f27ea4aa4445894b0e1e50329fac1ff280e01149fa8a0ca83b087432c541ba83650744d2838d1391508e0a29302a83b0e040238a7d283a264c5059421a552222c4a5893d256150761c081ff283a25fc178941f84e60ddc445894b28262612a0ec1ff003201cc03480c3003a01dca0e8239072e500aa0ec0451fda0e5c8d3829b235d203e407888aa837256ca0cc38112d71e3c0238a7d12b2258c4b592a90de24d0aa0bc7670a461f8aa0ac61d11e221cc31983070cde0d443f054138f161bc430e88f110e624f431a830b09fa1fdaa08c78b0de21fc2a03c627280d503e3d593e690f7048c49a887b064d503630e88f110b618cc145940b8cde0b243a2530990ee218648e8860a36b07fc8da4909a6122422a04c70f09821262954c2792551501e34987ad27c1501638784c10e91500e34994018e161d129ffc58d02e54d0e9a1888aa7b713ec9ed45218a421dfa8f0d1e10ca649729fec2fd0efd4fee13c838306ed4fe60c98476a7ef0c1c47bc8f7123a21da9fac21d234d4fce47a893510bd4fc636c8748a7df4c1c4485221a0d20c1491052c7a58e1d7a9f6c5cd0c2d21964a58864a7d7090c75a53d1a7a2019a9f4c06727a202b29f3c70d0ffd4f964a5888b06ed4f8e38784c10e854f863858666a7731ebc2b087dea7571c441718744a74b0dac3d887e094fb18943cb869d0c89039e07393ab14fa4e9425c87eb146219bc3f592f514b14e9e48e88f69bdb3b3475282871bd94e960738041008e4eac3378a7d0fd61b7c2398a590fd628c497ac78b1e431bc44bec61d078e16c431888f5126a23564a187f6903f24ac40a80668abb12c49d3806681cf1d8c3b593a527561aa436a897d0e9229f49dc80e70d2618b43bb87730dc21c7c3df8f131d1a035c2ae87dd1dca052417480870ace05540ac8e4b1c52013401d88d51e0a0fdc1718215103e3a940fa824d25b60c349814ef791ea24d44a148d59c5200ec06b83f100660ecc77b83fd05c6207e725804d1dca052411c8eb90636091c981455d9e261d8c3b580e71d1a035c3df87e31e42100c0a585f1096222e445b892b1276235440f855d0ab614249f083f107663bdc01f83c709f613dc7148f2925ea065c06f8ded1c1a022c05553e18dbe1b5478285111c96054c04380df09294f7e0a9808685570aac11c40e7a766039c3f14837927220da9eec56b010d039e0ad80e692432504490875e92fb29f49d593a5098a1dac3b1897d0fc61d049ee92cca75b4eb403353dd9e423b343ba876b0dc21b5402a805300ae01647258e0d1d720b047828541053614444c553dba7aa04549ecc8d3105b24ec41653d78b5234c29eac3ff0ab94f4e03380a927a34ed440953cf908a07424bec4c512f94f2e2d193ca92fb1f743a086a9098218b43f687bf09720f742dd8ee51d9a)) (q (ReplayFast.packedGroup 6 0x247448d48e7926a24ca43ac93510e9230649a88c0912f24d447a4425912e1092451c897114522f644b88bc915b225c45647a991ce1ea2458c8e7120d21c6473887090b3239c42c485191ce214244ec93b1139206649c8818900f24e440348539272214a3d4c92d0f511d7e494875e915f249c3af489b924a1d7a424c91f0ebd1b1e48886c69037243c36344259162109240cc8af08490ec644d83b083cf21240f340679036019a409c81900cd204640980669013204403340179012005a319c61d0c6518d630e8634a55b18a4a0652a580aa4f2294ec7eb281d47be3f593e6a3cf189c9f050d389724fd253fc6fd14fd43263f59338a17f1fac9a44d8d8bae4e325eac7eb26892dee02a92f696e318949964aff80864c122b8c0550ae129f63f692fa93ef028497849f384ba4bca49fc7eb259d08de02b82368473015c11c423b80ae08ea11fc057047d0fc602c83f090031fac40047ff8fd61ffa401c7eb10051ff63f587fc900b1fac40246ad8fd61ab211ec0570479165e3f685968b2b1fb42ca459b8fda166a2c9c7ed0b2516663f6859883eb18ac0fa43bd8c520ef2336c6270cd904c602a813082670154099413780aa04da09ac0550269030e02980c281670104059411b8086046a097c055025d191e31286468c971894325466b8c4e19aa334c6270cd1199e31386668ccb189c332420d808a083210ac0450429084602282108427011410943d7808e0f5a1eac04707a90f6e02383da87b3011c1ec43dd808e0f72324c6250c911936312864c92131bec53e48178fda4d9a3f7c05726551c96023929c859f32a45c282cf0d921b3c3738cb10e4a19bc4458caf0ce6328c37f8c6b160209bc6578783170a32a438488170b7a17442eb8c9b192216bc20f89090fdd205e6578b85026a0ee424883f1005a00cc061823f01ba24fc40b90d5243a06ac8b3493fa3da455c0d590ca8e4b32c449f872513da021c65786cf0d922e1464282d10aea326c4fb85c30a9e4a3c946825d11c647a414c924e8e4b01f439286b3243d24fe36686c9170a1eac3fe87ff11c70e042de85d10bae326c64885a3160209bc62d88db82d24b4c94d42d18ba20ee416884908e4b01f439242cf859e1c6465842cf859e32c4446cc850fd61eac3fe85d11936175c64885a309be16f43ff838118b605a42c188db11c6252c477893d11264ab240ac6f718d50b3e40a8ca9190a1e8c5c287090c3e27b409a8caf059e1e0c03e893f0d56189457f89f30cb223f44a5892f0f8e153c658888d19352bfe4fb888d196127de6578c850aea326c2a7921693e72e1414d8cb1195e32143f5888d013e15d464d854f203524fe3d187090c3e3cd4799921f221a027c812829b23de196411f88fd0066252c1f8892f24f214443e3488d8fd617443fe83b90eda027a40ac93f1029201e4038016902b20546428caf0ae627b444687c523d24b7c11f91c7005e046c5f7830520fd223691b854b18ed2056337888d102924fe337888d9962222e3f387eb0f561ff42e8856e902b2e143378caf15fe0a645f7888b16010b46061802d07e10b3e35982cf047a04d404382d1102a37146578bd9217e364a40ac6b315fd0b4609a823d05a237146578bd9286a364a168c72504a6031409a823d05a227ac4f78ca9190a2e1433d88172196479c8ed811f0f8a019c8f488150aea24ac2ee88b90961205e654867b190a094c062865305360a6444687c513e6205c0a4811f216d205e4f789eb00ce205440b892b122621b4443893e93e7037480d85750c060ee249fc2db06ba222e958893d1296222c9548c5a911b437c800922f01ba45bc24681ab24790b4609a823d111a24fc16890df06aa2dc249fc21d1b1a048c86f83551889223686591db06aa048c6154725826a08f435987251b8a32bc5ec8d9302464322392c135047a1acc3c18725195232145c2879d221a47bc14d8299204a50cc06e8547234a1f1c0cf8931128224fc44692a518b524361fb855c8e4b08f4359944285a3048c5dd42cf847a1c945bd807b027224345c38cab13e627dc167921f0cee19e411e91d52422194c90583f1005a00c406181371ffe033486942cfa87e0b44167829b17aa1ca433b930324652f56943923f204a4c0c06183f7005a0fc493c490d80f624342b88151026e00c401483f101862f548b3913103423ffa5ead43f25c650e4394926f202e194c14d8bd496f71c9411e8135010e03144868b87195627cc4fb8b7b243e19dc33c90d3a3ee434c86a4b7b826a24344fb89f319560314a1f82cf05362dec3948677246643f4869c13f26052dee09a8c870ae650ca486c90d288a434a486d43f288a48fc18d910c8e4b08f4392807b121a50c40ae815522ce43540d3819f1ffe50f4898490d80f6511ca1f8b7b121a15c40a8943b026d2dee33a872917063c4c788829b202e027e061809d013e1b92486c07b0dd644345bd854702ba46944868b830536067c812943d229524363c1879d12193cc60338113105a204a5bdcb7b059a0a6ca254b7ba51e44345bd94330a9e069c5bf81dd25c51c9611e80870e4a2bfe2b994308e4b511ca1f87250cea2e0c1668afe8e4b04d43c186eb0e4a2e0c641829b0f3e50cc2a3890d8f8e240e4988941127e1fc2392d23f026a443409f92870e4a3cc4122804f018a1e0c375879d28920b3414d8295204a) (q (ReplayFast.packedGroup 6 0x51e6081947782a604baa3ac4c30c2d4f269f38277193650cca388caf19624f8464293c90a9e057c946547382be15daa38c81b27cf4f0c9f3546f83be4b32a35c2690d5d4f9e65885d728d617649f3546d84d21acaa35d46b0bae3242a35cc9b0bb232143d587190ffe137c65487a30b460e045f78c5b0f1e0bc496454698f06168c2a8938f12621f2aa33c2c3058a09f411d546389be152c94f851528bb232c46f52cf90e2204a4f7c249103d0b469f4858484ef32a430f82d128ba09dca0b8c850f4617146488cb1086209ec94c8c77195e1dbc2a584d90f0e164c2ce88151286230447389230a061f2c1808bee93d746948cc87c522dd09dea2e8277027201ec0408ca913d627bc91e9463195e1acc94a92cf04aa19ec0ae81552346442c0cf81a70352452481192550136030c1578293243a0354a32c81310e20b62a31d45d10350b3e37982cea8c32374499545da7860b42471c6f90fed0b4664d943305a23214471881b195e51362a7943b8a864a32471c2d111c6514c9f3cc85193632bc2a1944c91c7238c6584b858b6e11ba471c7190f561ffc96b88e317094e3e46e880b271d4e2601680c285a3326ca1982770272020465489eb13de14241688caf0d664e2491e9295259e095433d815d02b205548d190852216073c0788125106e2022168c7af0102159c3f382d10fc509de13b93e728c250ec65848158b3a16cc40a87f6a8771c6ca2b945d0ffa32143b7943b2819518665885d127cd517e25b84270921517638d87ab0ff9516e40587f6a8970b8416e8086a7cf326ca19944b27ce512c40d54598b42107c9b754578e362f52a2ac38f28a31c6c401544ba712512ca2894538bae32c2a28c575190a326c657944d9922153c2d1944d2515513e0b49142a89b316c0b481872285512e13b92d71961512637b87f4a88f18c42809445918a23e2a21c5af287f1bdc3fb49378f1a24daa1ec7b5127d09de13b8cb12866326c2de929927c21dbc642943b8b8a3244a1ac431266550ce2de85c3111b32c49f08c8484ef223413b93c3281a505e9f08cb0a82b32bc6548ca30d5619cc94a540f8f064fd2a06cc85195e31dc2b9854b25194fd637b85a926ce4fa698587f6a78717446584277911a09dc9e193e7993632bc63b85770aa24a329f0c71917a94f2664d8caf190a15d42a7928ca78712742428cb1193632bc2ec85d7026a32142ba8c910a9e137c2d1901b220617cc0d988e911ba160a446c88d10354e3640685f2911b4e244468cb0a57f16b495f488d84ee120c44653898bb232c29b3c4df0b524d2e20f8580a69316cc2c953458f564ce638c85d10ff94cce2da8592a65f3f9c0d48fbc84ef09dc658932d8f6a176494c532b84a24c0a993c25f04294c6613386aea62b4dcc9545313820604ba987c48d20354c163c385510f8d4bee20f8584a5ef204c43882da929714f429d84e7025d24ee2e384e30b2524de2d687f28773099c168c7970d5d0b3e1e3863084ef0b3c13b8c8513e216f42e185c51962326c6488719077210c406f82d084ef0b3c13b888b195e1e0c642813519522e14384861f196224dc3398ca312761b2437386ff160231ac137894b072e200a49dcca9195e19cc651888b25b64bdc97d888b195e32142e88c9b0aea153c93983f1254600cc49d52fb995e0f7c32991db0f8a17442ba91e8a5ef4b6c654929923da1d8432992bd254649da49bccaf190a4a5488689370a224a3c2e88574926f32a464287a30cae4df42e8893719364bce2a787c6a5e309e41bf493b8c92247e12f820c9117099c359427784ee16f440dccb104f71eac94c4277859e32a464287a3170a1c2430f89f113d627bc4f68cb10f564a6438c888b0bae174433782670d5e324464d80870f2e137c2d180c501be1f8c2a3891f07be0f841f18495083a109c9b78c6b11c2237c99286f726fa232c40d865926a609ec13b8219127524e605b893889271b5c24942cf93e20b3a8f4d1e90ca649ca967d23d0f8a4a32951c3b307e14a6638c87fc9297175c2e88c911936137c20f85a1264d250614e89069277047c0908939900e202249ac54b0f8d24ce20f9318925b1e4ca0a492b8e2a4cca486c051121924a601c93e8924f0e1c95145078f26141a492c27311b5027e029809e8fd300843f4491f8c3e4c4a48ec4d12785246e1c2938892271fb494c46458c4a1912244c059091124463b79416921f1fac99742ab80ae0aaa47ec7072629089e13e822691e70e0c987400187fe0002318c61d0c61044e01d81128caf187c32b4207807a081a101c03d0405081601e8204840300f410043cb807e0f2a1e4c03f07910f3601f83cc815300e405440ab807202aa056c0390159049602681248177012c05d4221809e0882111c04f0445087e027821e822f00ec08b43cf807e0f3a104c03d041108960278224822b00ec08a43e780a20f9a1f4c05107d10f9602883e487d701441f546598c3e196242ec94110b923be4a088f29093252c42441e79296079a463c94b11f922ee4a588c6907f252c41f48a19226228242bc91310ad213e489884e9047244c411486f922621ba454c9131175005e4958016913f24ac44f485592562152417c92b105d226649588a890ff226443f48639132218a420c89910810ec647783b0919f23bc46748c591de231245ac8ef1169241e48e934a91eb) (ReplayFast.packedGroup 6 0x57660b4909cabaf1a4c9d255d584720d1a277c87511ce248c18484ef0f95574e3e4891991ce2462ae8c68f0e161d0aae7c5630c2d57363868bd4ab9717449e155c9a8a60f541d9853aab8f4e9c47055c58c62113445ac8b511f1570e2e587fcab83098c10a55bf882a0f72adec2ef109156ee0b48123213956e61398376ab6f07a411b55b5896e4d7a477c8ef122d56ce3c787f0ab63194c94955a989c6520a3fcc5ad0ff12416435821d10ff241443f832890371a6c40d866c867756a40aa8131254a148c19d95a6ab5b56b42d685a3165156be3548069010d56b659585a7167d56ae26a80e1093556a608281072b4f1f5c3e8877eab4b0c1410055a38266568608381050efd55960aa9564ab3f1b2436b8472ab3b1abca6786b488f311e43678470ab37044c1ae9599911220caacbc3f5075a045441a83c88443194c110559582a6096c19a8374a5df0f641ea86ff25dd53362a185770102533435955938072034c40455918da21b8c23a4001800202aaac7c41909aa563639d87350dc9562e37d86b0907b181c3a44499915a20f2249c493093156263898804ab0f17c494655858792228c413558381d613528f4d1e9251d560623284d4aaff0d3426a557d8d921b5c23a4835914620d29fcc6d70d92063c9fc557b8e524a52abcc671079555de3ee86b2a63f1bac98f557587f6207aab9c30d0246548c88155718f761c5c11a8666869b116423386e4868b0d343b88344aadf109c23a489ba6fa226aaa7c0db2a9d55b631f83d8aad704243bf556981e20452ab3c6070add55962968130aac714242b74337866e0cb43bf5561867a1dfaaafc84d104202a2aaec45d07a9556e0798114aab320b408a485190a220ca05dc08b0175555e3bd876d0695555612f8210a63f4c7c3fb555384c20842aa8c7b1068d4d76023935caa9f024c059554daa9a357c2d18d54aa9b16b42d38d9aaa97138c29f55498f3e153c2df8514aa8f4b1c9545545909224baaa1c2f52591550677b8630aa7f032c064915eaa7b035c0668fd4a403100c1fe9200aa7700ec01f803d209954e62018f0e9d633bec75886531e3554de27c8114aa6b16dc2ed5533866204d2346c81311621a32a98c4df09b2356aa97c6f90f1a1fc2a96d163242617c4907552baa56313c3ca8d76aa571e1c3c48c22aa5350343f955278efa14fa951c40925455496023804108e5548e0a88134aa431c54119866c9073044c4168838aa3f06cc7ec551d90ea0c22a8dc2ef298154663c187f2aa2f1364a6455158f1a238aa89c5490bed544637994e2aa1f208c418550d883e1142a85d35711ae1562a84d5091a9615446c955098a9e15246b95507846a0d3aa82c1030261540e1778326aa03048c19354ff84f24a6aa7ec2f104e653a2a7dc7150f720fbc33254f988361ad2a7bc1ff0f2618ca487c7b70e36243aa7ac79d124553ce17c8238a9e30e1c13c92b6a9df0e1c13c88e527024adaa76c19f26a553ae3db838d295553a60b4837ca9cf07fc1834b238dee2c8aa72c4db0b05538e1e38634a9c31c6440154df843a4d8aa6ed3350dc91d7e43f875ea9b7109ca38c71528e14dd63cb9374a9b31b042c054d78f1e238aa6ac7ab1001534e0498034a91f1c6ca4754d1a70225243fb54cf8f5a19b2a66c7b90cd9532e177878f2981532609194c78a96145aa50c2f5294153162a59352a987053c0974b238df22c8a9bfc21d10d64dfc19254c18c3e1e9449154bf870a341aa5ec66f0ccd52ee1399376a973067c0d190e0a96f1e0c3c68d72a96b212449e54b385ea4d8aa58c085010215daa57c21d23bd51a63d09468a95b1eaca55c7190ffd52a64578516a94f085c33654a582461e9c2b6c4d90ad9528e3c19442a9430bbc600549f82464d4aa4ec1230f4e4d4aa4dc2f506f152669698378a92f055409a549584f2246a9e3c6c50b110b6e9e382daa92701ec26a54918862164aa47c38f100952360c3859aa91701ec2bb54898dfe0f62a43c78d28864c2c499548584e60bc41be5483885616dc2cc54818f1a15243f9947f92d617da180c8c111ce248c28183010f95316e378878b0fed056e0ad8c5b278632c29a4c42b269151ee25b85b30c294dd63d69374a8e30fbc2485453876e0f529e1c7b30e261ff262dd3c318b531de3ca892298b731dca298c9b02b6324465893870b7a167c1c08c5b124a2c02a31c66f07be19929bac6910cca19ac364871716e24dd411b54338e2e1992a0ac1ed04194f9e07082c2a6eb07a43234ca985e232a2999d38d128d32a69ba87f0918722cc46148af919e22ba642c19f21cd31ae1259464911b097411b481b83e208da0add3e72866056c2188cb125321dbc99944ab89f642120add3e7192222340ad9433097a32442ee93e719524a14a3d8c85103632bca0a862d0f460fcca078c6b09560f4c45c9269113e0f2c1e783e30842518a446c5c5111951360ed8616a8674f9c64d943328e232bca3d944d190951f61e488a300cd505e463892ea7c3202c46446458d4619129e4c1db0c31205637f83d3257909de04d80c282b732c40ad8ca928e232bc3ce93c927ce09dc1a893e1190a1714648929908621dbc63b85930a961e1c3e58815281b202c49853e1a7ce4f820add47127924f9c13b9417190a50340ad815302be468c885928d0c2e069c2889023090249daa3dd3e7282d)))) (q (q (ReplayFast.packedGroup 6 0x5a1620b860d0ae955d60289574ad07006c0118086ad0307b417e567f803200840435599ab32045ab3ec0130016112cac280aaacf701441d6947cacf309a4358567789864f72b3ac7150ccd59ce0a1955a812f025c04c86e4ace314a4b35566f882e0554294856eaadb1054ab6561184ae58429d6c03b275959b601d814708064eb2b35c1552a0959a623e84870dc9229e1fa83ad07ca0f2444e88a6accf124c21384912afa599638e9642a7971e0c3f84d0da79634329e6c6fb27c534369e685ad0b5e3432b31c2a905621b92acbc0f309fa565a22cc0e508b20264059429181e60c14089428985121aec14856618c7a083ab2fc1550a5204c2b2ec04f2cb7204c444835c8447216411153d9822a4f642ab56598a62041c098565782064a92962c07f258959562188598aca708e401580c2aca3090c0f08204ac9f1bf423b52cb81d64b2aaaec4112ab959362888e44ac97026c99056499cc217c472f563b80aa015caab56318be23b6269fc0c91c0934ee70881471cfd34e633a8d64987f189c61f9631078e34fc620c6711a7530fe33f86731a720f1c6b64c3d8c4a189c61e8c410cea30fa9f5d63b27d63a82b23c14b02863882b22c0db2c87024c0615641811a02a2b1fc6250c565552b1ec1590aed554eaa98c46ac77093c1248e8eac73033c06b8dde9d8f11ac1ed4eb59e1e17c478d4ea79d4e3b1c1228eb49d4f094c1248ea6ac331034b0c56379c4217c470f56358e8251aab19c0f327b558c631286271ae635be6b486711add58be68b8d130ce63442aa9c67118953b4e312862b2aa536be6d78dad0cfe36ca6d7c6730cea36ba72bd2c110e5394676b8ed3088e376a707ce571ca20c147074e798c5e39e2b16c051009a38da6a4c0d525ed351e31286271a9219cc6a3562b8eda1de42a0847f0a7d58a67998f1f0f8a3b8aab0d6271d06558473f5627ac4e17c42f78f16ac4f3c242f68f06ac4b1b142c356238c4a18ac1318210a88f1bcc1e39446ac433bd427d8f1eac3f39e427d8e7eac3b16fc9b8561b8c4a18a41ec56198c4e18a429283f0ac2b3c7c78885f11d15583e22e841107ad560618d8e2caac317ac73e53a38ce24d467508e25060a3b7a980c3051d3d228e03388a3079d4b9e20880e508c21352967c6250c4e01c403786ae9e330394ac04effa59e0b5a721c6a70e852b2e3b6876508324e8a533c7930c5e0c1a529ce751cde0c147084a479dfe3c642888e42938b189431389bd8106020435749b382e205bc01a4109821205ca4a8c40f1389016e026805b1f79198e98085568cc31b2436882c28c870554296805d881a15ca02dc04f1fe6016c19a90010cc601448098aff1f42017480d81550a5a10342b987250f2e1f5c808820f137a409202ecaff1f42013c7f9805b066a400433180512026190c27d901108120172321c04f1fe626cc1828fed041e18f43cb90250f8a294a02ecaff1f42198c02886432025016e331805120261984296901b00ba2bfc7d0805b2022190e39283b3114218ec321902480b72bfc7d0805d00a2404c330852d203614d481185090cc6013c7f984fb12a226cc523805b0c5a083c7f6862f060a409480087d92b29291e02a85e70bca3f9c80b815101d2021c976825720020c147f649c584ba4d42450c3b307b1017602890130cc214b480d8535204614240278ff307da103c205840925be409480b90111fda1794317805b09f62bfc7d0405b8012016c02e8557079a228446b46618cc2020c09a466194ce406c0289013009e3fcc4f99025026e198c0289013006200bc07d83f11f421984321c663009e3fccaca90010f8a294c4e284fb060a40447f6864307b119860289013009e3fcc33087610e4a1e5cb0790111fda13ec3178a4694cf0144809804f1fe627cc812866302aa1034099857301f61c943ed87971f424044800820f137b3fb4182862f1379198e0278ff300a2404c7068e0b14ce0554296840d0ae62b2c09980312b42198c1f84acb80aa0d0c19e83350fc2197ca1745398862125a299c5330a721dfa533c04f1fe601448098e0d1c16299c29985390efe568419e81f1159608ec0409612959701441f7901294cf406c0278ff300a2404c533865f0cc6585481292e7067e0cd49c390010f8a2b2a973ce0b1c1a2abead0813694cf406c0278ff300a2404c7068e0b25464044b0c92e725be27cc7f6864b204a18bc5238a670a962aba973d2e7067e0d0c19a92ff02614b9e041808107e24b9c1dd83432ac15866b0d89f32c32054c3f3561b86860cd43f15619826627cc01787e72c2f096c11d56158cbe198c3ef561396f655840974aff829e2bfab08c1e90419552626f9548ac1f084410782630ccd5836336888d0cc9582e32682632579582607180eb08e5581e39f87390dc958163a583a70fcd580e96680870d521f9ab00c3c72b8957fe21384b928e157f62158592abf7098410a55f98e161a4c3a155f78f620d22afad5f50fce15a42b5874da7261d2e3a686c90e9557d6269860109a24b343f355f38dfa132c3a155f182a204c2af7d30b0b0d57b63cf85a30a9e57ae3fb940d0f8d57a61f794fb2bb6151433692a504ba00bc11b55e78baa201248cc9190e5557961ef849d0921578e0a98134abc3231c49e55df928a23d439555dd89c614eaaedc3ef0f7214ea9e7c81f279d12ae93484ab2519) (ReplayFast.packedGroup 6 0x1c1433a879d0cb157763da95dc9db70bbc76d579581e6044abc9c03b007e1412bc8c6750f3a1f22bbac61f2ee95e3e21885c90b2d4ff6018803327f95e3613f827d00695116a22863491df1e4437688ef059d1c861e387910c3a107c2d286ed274e22cc48382cf0e42113248ad6db12295e2e27d9194916b22d4a864edb8f0e21d447384ef06121f2c27c8edaaf13138c3bf550d8b4a5432bc3c03307a25cf2bc2c2fb006924d63c38934899b1c7421885c92e6209f426657838b0e1b141bd574f8f0e5d3ab9fc7872e7d5e06362837ca6cb1c749b2577f87b211e27bac235068d24d63cf89349ee73dd42228f72aefb020cbbdc0810d695de6aa7819caeef223c2c386c112455dd63d18922aee70a8498b8658a97b4c1c47a82a10e5a085ca5e575f842e0d441a3573f8c3e1e74b9f51a189b61c1c13c86ed245646843aa875b2621199e38987b30ccd5d6e07e811aa623237c472892327021b0c1bf44ef8f0e13ba91ac41307a948ae2d2975aa0bb48ac82e9234a343169420f9310a16b17444004fe5a3423f940e090b488e3109cbaf440988f210242385741ae8205ca1c8c71b07221ab2bb8c0b1015e030abb7c2170ccd531e3cf94c6aedb12dcab7576b806205ca918d56b02e53dde91884471eed4ba637e92e8a19f458c7fdcffb034e433abb4c0e301654c46988975aaecf466c27c9196aecb040c198522ba46a13e427e922aaec73f8485881c12335417682e84f720c15d8627d915aaebb06bc7d55417843a505a8acd75d22b144a633a872c8af744a48f9857b23e15d7e25b8496aebb44a40d291f2a0d713f4835446d8ede166a22dc45b08da1b92b85c61f0f4a0874b85575b89b6107c2c357538b4a5d4a477c8ef0e595d6636497578dae11babaac41307b15d4e3c886e90cfe136c1e3841f0c62571c2c357518e0e1cb2b57c6910f5a199a1dac3b507a94dd6b5780668c8f1e5c34893750c8e192c20483b30dfe0f52ba7c79f0a961f2aba6c15902355d2e0428572ae93055409855078f76541a266c4cd0b255d1e33a8dbea46b48d483184fb24595d1626d8586ac17582c35992bca82f1e7438286750cb2505c3e457438dde0a32ba0c02d09d95cfe26d8920ae7b1934b05820ca0af484c82b84fb24055cee10e8325054221f6983887cae730e1463d573782a604c2b9ac2f502d2137c963949aa8af173ca2b46338de21e2c31957338b6a5cc6b9689b30b2a165c275972f886e00d2b96c4e9086a164ab95c627149a4c82266c7790dc9131e26684c6ae531fc49b99376ae4f19cc43557258f2619fcb8f42d1883e16a416855d3aba61cb2b91c26f059a4ac495c972190c625229e0c4d127814c5698a95b2ab730bc4adc4d398cfe34e2b8fc3550f421f22abfc0e52afd533620d94ccab5f1a9cad7492b8c4e24aa051c6df014515660a38558acf70fd4b3d559b828a566a40dc771103552062d69480a9931e9ca64542f80b250bab80c14d2e015bde20396f6920b1e9448255178f4e545ab78c1452de14e7602a939c8523051414855a582860452110c249044155de12695a4a8f709a4abb538f8b9251ea311c5a7271d079e31181e6ae3b104c2b943b18c420ec2b42c15d2d090cce0a78332acdf1804b3756a384d25a8ab8dc1570235574637d95d0aa431eeca9040bb818e02eaa9fc0cd2a7d54f606c953caa67054ca994b238dd62c8a155c2590555599606d9664ab6f095cadb405b8096016a450c40911415c66209961aab131eccac440e78d9a039a051d56b014605ca9ecc14727b15c5e9c089490fe55c563d590beae271be459557118d3a1e5c9d2570f8f7619b2b86c41b0aed4e5e132939687af0f5c01680b2ae17248443c8324ae130f54b5e83d8ae0f100c06c8808ae0b105c2b957038e3a09dab80c7c506c519ae3dc866aadff01340a0881eadfb1e5c32356fb8d9e125a29ec5610a795be638e8494aa6f03cc0a39536adef09541e4c14d103d002601f889f103e00241e456f581be09dab79c6d90dc6126ab78c305022d5bbe131863f042200ccab652cb84ce4b2ab76c0a301421b92b75c0eb04ce1d0417556e981d21352b73c6f7083e16a4226539d82a24e729d7c2f506524ebc1bb56e58f6a47bab71c6fd084e434cb70d6632dbf037c04f56dda63a1cc2488c7670ede1f8a162c53d0f5e244429d42bd858a1b6415e42a38e0e0a8ab6dc61f0e0a4ca2b6cc6912ae15b5e34987e6adab0544b6a813109d6164aa44d48908e911c623884750dfe2282b6ac1512da75964a828598ada3138c2ea8592ad9f1da41a456cd86d60d22b65c6eb2b655b263b787670fbd55a609d95688663054c198812ead8f4d5c46b855aad8b0f54b4c83b509215b0e37d8646ad8359d41f8556b821655aab5fc08b018e02aab5ec6ff0c8d5aee0f0821ead7300fc1fe9356ad6f103404356b58faa1f6c97c56b380a24f3ab58c8272d5f22f425656ad887202aab55c08d2d295aa604680d327a25a52b53c73b0d695a96304955982ba15da24cc12509320fa22acc5592ab2234ab51c15f0fba0dd2b50c3ad07c95a7e20a83d8ad3b103c1f8569b82be1f7420d8572ad330ecc20483d4ad2f104c2b7569581a6111c0555693811a02aab48c7b50bb22002b47c269010d5a3634e86fb0e895a2ead08130866703ec098432b86660cac3bf568984c64b92b43c7b71001)) (q (ReplayFast.packedGroup 6 0x33dca2d8ce30d1231543d083132f8d516e3448c552fbe335c26c95e719e6516cac485bd299222ec497974f06aa2ff2c19c6752a892d2e5a5983b169660ccbef8cf6b0270af412e9466a8b71bac66b878719e219d46c689350b3a516c4984b4b969660cac01c6fb30252d2e5a5980318722d3a5a5d803169557762eb9454969757745a595e78bae4322aeec7bf2fbe150c34495dc9dcf138c2e9982d25652d2e61c98350f0e2d2c37587f7128a250c9be95e7169256242de85d51dcd579e33a97b510d62cdcaf38ad29dcf1efc2a18ee7166d600e34482f5306d5776c018c7e9b37326c37598350fee25144a1937d11ce577464c95890e261ecc2ea8d9b18fd577634487870cea1c1449a86570f8e31fc1ef85470baa5772c1ac59d1b1960cec1a98393066338c67b983d8f424e1c678973f11925f1c26d96e52192335c2de94c8b06760d461c98390f4260cc59f5839b06a1a2462a868918722beac1ad835307160ee3df85433006335ac1cc68918aa1a24c1bc2f117d15896b12837eb06b0bd41778bfcb067169c26d878725915f1e26d878719e6169c37587f7128624f449194f5267a1b0467897c70b0160c659f8c3984e654bc9b9837686271e1c17a8ce319e6169c37587f71286239c189974f2d22335a189c78705ea338c2d38cf30dd61fdc4a2937d06220c4cbcb8cf10f665a4461c582f89b656242de81690b0560b63dc83ef2bb6595c2a25317a62e0a92c15c25d047960a61c282f509b605a49888589258f1b1436092c7256d3b9e17a854b09b21e843c3838529923b9c4575311870a0bd40b49310b04f19d432b582585c629faaa2c78709b25512c11c3872551608631386ab1e65607e37482cd29ee60769f992b8b0370bc4185581985920d441d448f783fe53dc47b830a9caf0bc413981ff06fa395c185534d85c64d3245fc78709b2152c42488beb02f22a42565815a58223c2c09c68f0e8960460ff9412b01f5fdca8a580b86d2074c1d44db382d2169c94d889327024c944a48db29b5b4ad40bd92b28d1336b4344980ab01b16dc95a580b99ee30ec1c58bcf300e1be45a758098b6e57f2c02c22f068d600e2a5924eae5f5cb4b978592af0305c421b859aa9cb138c21885d3291936b63448cf70d1236b46c387bf0a865e026d6c78729ca1a2461d87f3127a36b45a792c105e209ccbf8837ca9cb1a243df94e50a86361cbc0cc3b05e25e044a192b1169d5e063cf854b09b21e1c4739775124624d46da8ee70cde0e1cab88bcea9cb36b4a31c59d25694d4e33994f69b5b1a2467b87871b42169c0b48cf71b5a30ea6d9d2d12e8936b617887f3127a4cf496097812e89366e2de85149af319fc6d64c39928624f499e8d9b0e2656242de85151af230e4bd54d9b9286232c4a2937d3006240c9a94689871a1a24613c7b72fe914563cf854b09b2232c473851528c624d25dccc27300e2ee26c1c2f1296a56ca47fd30b2f551a261869801071a5a4448788ff2b1216f43c38bcd0dd6602426d85a70c461fdc4988943127a230499e858129ca1b0461c854b0f3e24d4ba7850306021a24079959a987305a466b48ff871a60043db88ff120716f440048ff8f0e23fc10b8d9b06a230e437589030f0e5d3cbc88d82987333cc61c82f11b65366e3c38347068a0bb408e8db30dd6366c26d85a70c461fdc464894329ea531c6c14d9b967e35e46cd952f2f6a250a6d9cd9d09b636ca47fc787300a188c46488ff12624d4c08e980b05da1d5c1a483512e9e1f246c286751b05602e2d384db0f0e36cc37597970fee2d24678893d04e6531696094e89b671e1c5a58db32a5e53d44a15353a98a5e5c9a98d82a98b36cc6c2879d298960266718bc1300e30c25e6cb4b19e630e45e686f9300f0e1c98a5805967e600c61895e12561600e6ce97971b3560063db838d23dd53fe1c394feafff16c4a1f578585f25e12bfec0e104ed5fee2ea95ccaff309ccb9457f7a6e64e42a46d48d0b25579e38d95e6afeb175c40057f389de223aaf3c7b52bcd5fc60b192b2afdf0fbc3dc87152c195fb6841928b09f6499abf5c7bf0a12152c2a19236af1b205cbc68598a3cf1eec8f357e9a332440c0cf9142ae2f5c5c95457e7830e060c23a57e5882615dabf1c7670a895b8eb718a7eafc31bf402380412fa55f7e3da85d510015f768cc901b034e440abedc5d725312f562ea8bd4afb3152c61353538a961e7c9a957718b6e5f542eb977121a55f5e21585b72906205cbc6c4e909d65e3437257d58dfa12e4ab75173a00e438c0d39172afa712e4be8c42708e55f3e20883dcaf9b05a4915520d8bde4832bbdd70d08365deaadec7a12b795f2e3898664aa8b1e7caa28934af93104c1ee57c78b7a5622be2c8f511d55f0e02380450c995f062759482af7f1364a6357bd885611d2bddc945078e22cc22657b98d1e55c2a7ac61f29e95ede36d877eaf470bd43c697a2af1f16d4bc757b58f1a5ec2bd9c78d1a4a34f4bd8c4d92ee95ebe2188596af471364bd1554b8f5e552a1e5c62f07955eb6020804303395eae2d394e4ae8b169cba257a98f2e5cf2a80c7a72a0120964448824af4f1eb433257a58dfe5bf2bd1c7a725915e863379570af3f015c02c866ca2531c1489455438f42550a0e3c123038d5e76277979b92861fca277c7a105de13ba47ec21d11f95e660f4834aaf2f) (q (ReplayFast.packedGroup 6 0x16b458f43578a96136457587870f420bd418683568d1716f4310c4b70c290d5e09195171192248478e94971c8d0ca6aa184d90c42136c5758c2509ae0d5c3c387a10f7e0dfc58f85430aa24a2c2db8c092ffe250c49e93bf11ce4b04982868b1856175c17a93c328aa43249468c2916d60e0410e88f3036e0ca2345c5d70cea4f0c6144621aa861d643c383552f3914662eb949086ff172ca1a435795d60d5c26c837f0f0e4ddc5a5855130920c3a1acc8c308a10d5e1bf871f15d61e1c3d082f5296a38fca948c2f117e187c35b86210fee250c46088cb11ce140c28087cb0f8e10041ab868b11620d644558833022603c41f38518917f1e8445f878705ea38fc4918943287e61da71fc7870f420bd445f8aeb0a963494bff8943127a248c9608e3e917f0dfc57587870f421efc17a93c928c622fc2ee8543291e16dc78a548f8f0e54a43c3986918693c5678a89211192170ca6448bf95d61e843df82f5061e132c2dc81db25164a0c792919f2eae15cc06b9545117e050c0af815503a2101401d923b220e21141ab804d103d518e575837f28c64f262a38551061e335e26585b927910dfe5758cd709b20dfc58f855128c71e1c9bbd529185d3b9e46e936e99af1efc575837f0a862c7c3c387a105ea335c491979a99af154478e437f95d61e1c1bf985d128624f49608cd70f0e1e8417a89231c7f1b0c9bb437f83b63b9c2da8aeb0f0e0c345dc837f19af13646ca86eb19ae2cf21bfc7870f420bd43f98943127a248c96086c31d0238fc17a8385033e0dfa773c78715d62d2cc358d810a9661925a5c4db09b23602575d86128c66184c3e97fb30c20c347739873163e61f4c3087a115d61bac3fc894311ce4c1433a85d50f6a523c1c286eb0ff224f496082f518722d2c56b4aebb0e62c7c1c282f518721e1c2a8952915d561f6c3e946330c161f6c3e9861061a171c0ed85b5233e29f494886132cae61fe0d59106b0fb2c7c2a8878705ea54a45778385187161ee37c8cd6b0f31a3c3245877aa52304ac3ac4f720e9522e03f948ab0e72dfcc3049198e0a19d448c5871a6e64feab93c7050e554d662a88943128e239c406930526b217ca98bc21d262e5c9ac30d32d30c161be2d3986292332464982586d8cea226ac32cc352a531e841aa95290f956186c309864b0d71e1cc34c7a130c5619e226849d0c2d6196c32952f1689619649e92c129762d12c31c3852c494fee17a93fab0c3169c26d95438f0e0e14aa1585fa5820df2c2ec7f7287e1bac6a0533f8b9a4cfaae6c5cf2b99616e13c8376b06b1ee4c1a58599aa2153c6a2583da5562374c1e58578e1e1252c2ac4a30dda1cc2c29c42708ed61462d6928aa9bb1c3ca6e584f8862166a9b2c7ed26c961362608614b097130430b584983b660dac23c4310b92166ac22c6d708ed610e3c282f506aa07fcadc9841afe2223ab8fc7892e3d15fe3ac857f307f09cc3778906b07b162436292b6b07707542da84310b921c3c2608dad0922017430757578dfa132c20d84132eae57cac1cd54f2ed210cc24b5837898260ce2da9832b06b0fbc2a2534f8e1e4d3ac19c5c90c2960c6c01815f0c2560be24586e4b0531b3c36b8744b007184cb828614901f203c14657f38e1619a244dc61f113621aa1f6c6950f721c2c1f68664afd716e42658614a64702bc216847498ab1b8416146898dfe4c8c3448034829f053c0994b7f8b6a4ad2344c3d108dd0c3e3448b1f061e5fac62a838f16fe0e0457d942117d15fae58f8689193d5f7e2719808aa070d54a815461af821714a3088c889df0d5427786bb0d6e5fcc9bb57d984f25dbabe3c70f2dc5046608c8160af831e842a585c5293d5dde9598d86aa3b008ca8e562585ea05a498897772c495dc62e2936728ba527a236c5d7086211b4bed576fa9a20dda66bd4d129752f363859802963f2c7c26d8bcd061e0e043c3976e963f2f3417a830f163e335abb7c5a72a85338e2e2982899af0e04c184bcd963e60bc67187a1265a335c2a585c5293e188c46444ef8f0e0d54ad9972912861b0c2774b1f963e0c3c1c08787072e0e54be3838f179a1bac3f8893d25825dbc9bb94bb04f22b4abb7cb0d17262ff4166835523ed3b6e38987b32edd2ee609b85712f812c7e187839507021e1cbef982f071e5dc43f989431db616dc58f86f72fb25e8c5dc57d999ae2ff41aa97ea9db71efc2a1928b1db65f62c17c30f07025f1abf8c875060d5f7e1c097fb2f8d5dc62d8830f07022c7cbe3838f2ee15f1e67b97c7169d2c7e65d8b1f2f8f0bd461c4edb8f420d5476d55e78dd61fdaa8ec06d0235536603d82eaa96b1874a5a8c5aa8b70a1c7c74c7faa3a250a5a5d7f111e51f3633986f511ed0c7e10e888f277e0c92187c6890f0e2d2c18787cd063e516c64585a729b2326c37587f7128624f4473933d305e326433a89352d2231faa6cc6890f0e4324b728c7f0b7a322c1c38b7f05c629fc9fa8c66a8b72d2c1c2830e9b37250c49e8923267a53623e6c6890f0e1f34a2d838518fe1e7caf38d9aa98f187cc19545b8d12327c3e68d8728b654bc5a7545b9286239cba7835518751f36bef831f8d120c4e1c28c9e861f2d2c344878718aa1e8467b945b19c6136c189870d219260f4b7285bd063e0c3c66b94c70a96232445d88dd125e24cc3e68cbb0cde4d3e25c934e8627) (ReplayFast.packedGroup 6 0x1be4bfc4c7789b631da5a6c0af08ed240e67a8b4d12063274c2e8d6127df1e34c3d4903969a61744815343a6860df2481cdb9071a1be467a827302d21edc9f7932519ea62941be875d1206160ac52d38112921fd2c32c635112e250ca08445384f26192227c4530d72113ac51c6270c4a1ac2c50d3a7181d627e9c38238b13b1bac3f8589b8ea60df2c4cc6f30f1616a43fb53ef969a251ca978d6085430e0c9fd821d27de0a82c4bc6eb2629610617892a90f1e6102c4ac26906e9250621c85ba853f0a7c4a05893812a00d2bc4c7ed2f11541e1c59506b1230fbcb87588fa52e08d424682bcb11b61ac6dc85491b2d4dce9b9837cb1174dccc2d554987be55221abc42706ad622680090df034e45ba342c3c50d0a18c2c43c16929d21d742c1458989be05a42c452f38f3e4bcaba5c5b92e9562160e681cf2cb5620e237819b08e52e1621586fd1709620638286588a37048c28d587d8b6a24eac3bc5a718b561ce3878490b0df0a3c068828ab0db0934319586b8aa20c3a9aac14903a24d541ae5869a4a206b480e5867a9f6071ac32c38706f50a163628284b0c360d41f794712a4204b499a548798b6250c46089451166136c1e394872dce1794280585d8b46169c6b04ce38f4e338ac1dc3bf30431364c10450589b60f1c2d28504907303c409d8838b043152428058098b6a076c30a57f784de0b3415156d1a6725b42be9c96b2a2552a626c854929515f064b592bea9530bd409187a729515d7e2e29366ada35f6c6cf55f382d24e3a47fc8ff0ff157a63389726abc3175cc274927a67a4b0449346599286239c4a2937d0f3a1e043b487610cb25d7c3e454358dd61fe2a06c7152bd14e3e915930b1c7d4d1e3b487611ee935cebfb952e9adf13043a54d6d8ff2170447f4d6781ae596a69cd40d1c7d340e38695c299e31724a1a4ce78f3a1bac33a95ea99b71bacbcb95e10fed3336c1d9836997f359c6b986731ad9316669c8d6e926f1e5c49b4b118d3a1d2a142c28508a124de38687ab270920fe2eb928c8a731eacbed41c7907e33c40e385c30a71071e666883f19e216b43c681c71a064cb466d951311d2202c4718b10838f4d1c666883f19e216b40e38cbf126e17c44648ce7085616dc9459291271e494c68196d1071a336c62c84d92fa61e9c28b538f834606a48a39671220d339e6818ce7126e232441f8cf1268e17c49968cdb293a60229a3cccd107e33c449b88e9257e14e2680c1ad203d24de41f8cf1199a202c49b4cff8e32124241fc83f1a0533e60ed938e907f57cc66d81c7197e20fc2de85c519ce22c458f483fabe6336c0e38cbf107e339c58f85cb09d65e1c09b934718b120fe66695f319b6188c4648ccd0ba209ecbc38d012f8231620e3cccd1c7e24f499e81c719ce24cc2e285399a064cb466d41c799f22dfc66d8cf9199a10c42e481c71a0611b4bed827b0ede1edc680859318b215c42a581232206181c87e41c7893a33e46668cdb1c7e24f441f8cff1a06172423687192fb6200c0b185390f6e0e0405a81c718b15c062489359881a0fc267fc1cb306533e66668e3f128e20344a188c10b621e3467894e519b613642e192bf0a92140425183c719fe33e438797010df634043cf9358b02708bc13e82beaa27170ca895809a9d631629c2c6fb0d3a5a34a1286450e864e143f057ff92d617e2bf8d6ed24615faea879568afa706a40919253071a3162be5c123220d5e76081979b813605cabc3c38d2d0d5a3e20c968eaeaf408c0d3910aae97076c3105701877e0f1c4848cf8acbb0dac3d887e2abe74cb4681554384b207bc1538236aa5304d409787af2b4154463ed85230efd53de90b905b09f6481aa71d183233213ec82548b5859e0f1c45a54c98a8e13ecc3354c7884e524625c846ea91f535c0ff97f1128551ee2e293f4a8c718cc77b8c5a90e30ffc20196e685af21c416b467b8dfa19ea9fbc0f127594f2620f8906a6a71bd49a953778c4a60829a4c79129c50f2e20083caa5d31bfcbc34f158fda4ba2770c2552e01391e3c895109c7f1e34bff4c298dfa5f4a167c791059d303e37a94f69817106ca3d43018f120c025b5c03d2cb92d9e03e86b495d71bd4a7b81ff27ed26be37e8744935719cc6e048bf917e515218fc2f5063e4fea461d5c30ede164a1bfc5cb06fd22fe386893f071e0b8c9d5934d0f661214c09437f86fe22c63b792988d6f136c2d38d9b0fee1adc35c892311be4a7a434c4db30dd1b0e3d997ca8d17132c23a84792afa10a4b4f95f28cfb0e14bd1467b89961d22277c8df11ca248c9c086c306f90d5e25c849086530ca4458830d05ea1e8457584ef0cf60d540ed83568cf7152c26c87870f7e1a2a1abc4ef09b20d5c194859d15d61e1c3d087bf05ea0c3445f85a70b62302c4d789ab0b964f0ca2a9803181e2d9c04081392f6a531c44d838304f21c2410e823d10d219ec33e8c39054235248ab48bf8b62304a277caeb06520d5c27785b118110d5e1ab88be8d175d3c49889211dc23c740af974b06e90d5e46183290b3a076c34583569187230c1948aeb0f0e169c27787a105ea30940ed85cb278651549a497eb18522dac26b986d18552c7e2e5980891870ca445888c309b21e1c3d082f5163e0d54ba789311016248435b95b2963f0ca42d381db271e30d2461caeb09de30ba45fc3291163))))) (q (q (q (ReplayFast.packedGroup 6 0xa1c7374df39c5637cc0d38e4ca6a3097411c4e79ac761db43bd8e789cd358ec08b876d0ef639a49a883991cf30d241a381511cf14d463b6877b31fa0e7c1a34e798da6189436586270e921d1420c80e904ba56bc3584e69b1de39a4c7c9395022e4d44b1d862507520e0473c98dd19f939e63c786f90c4a1b2c17882732b725dbc44893a7181e39e4a028db0a72b63e47349394b2033b0c74f82871bc563fe12682511d2163f6313862b31f94e56c80811731fe4e545ba58ff8ef61db41a386f9022e0a4c3f798ff05ce304c25c98fab2031be408b86d30d960e5c3a498ff0972304ac7fc62518861e2c4be8c22b1f32bbc08b876d0ef6189c31598f907020d1c1d498fd85ce0b8c11c58fb8da61b2c3a458f98f1e39a408b86db0c361894365862716ae2d6c58b86f131e62b6c38492a904f222446cf93a7120e167431883bf087e524459258f387164e52c70c76d0eca1f8abc0c22b04d5555e31386290a5a0fc29d1c5ad0b5e346273cc62515624e8a734ce791cd2045c9a8c76d0ef60b9c17187ef072e0d1a986c6d30d961d12980cabd0ce62b2273cc3a11cd319bc36581170da61d12732c76d0ef6189c31583490556555a712ce791cdd045e08b836b0c4e189435598e0822f3994186862b0c5258ecc799301261a5e0476f8e25028a63bc9a88ea1049a0d74acd888301de03cc9da882d264239a408b89b3012a026c61a8c051bd23824af996beb1df18943158212af0339946e4876526024e929ebc2f12b7209cc0d1837ca74716742d197471b454c363128627008a272455893a315794c063128627260201e403b86aea60363ccb1198ed31c6271431386250d5619bc732876d0da61b6c3bd86290eca1f8cc67841b068e0e2cb4f98ef26025a742b781312cd6076c01480c3016606742fd849aa60358ec3bc85610a5204b49909781261a16ec9eb8e2326023b72c77c6290c4a5a7c3138e650ef61db4c678347071663bc35587650fc6106cc7689c50cde58ec37586db0d9663e42b0812d264202bc5a684730b3a1274986878f2bbe1fdac7cc6cb0ade16e4ada58f7860a566a986c6eb0db6189436586271886312461d8c2325ea1c143fc8c13128a02bc23988f526196386732876531c163d601e824d279d4f5ec7a85a327ad63d66d085af1a5d2d3636d86cb169963ce732876515fe63b4c70d3a531c1598e13196632b3b106cace57478c5618a4ba358f1860a3a72c77c7070e0a2f5ac76c76d0ef60d24aab838b31c963ae1788306b1d33a8c76582871bd5639e7518ee3060a389ac72c25d0fdd638e312862700fe01f435758e1a6ee37263138dc8ae8f26cc40b4dc9ae8e19fc3388dc8ae8f189431397471b85637e3948ecab1bb07fc75158db8db618943658629082211d41ed58d98ce64ddac6ac7e308364c62732c6270eda1b4c36d877b0c4a18a43b298d50d5627141b598d90716341cc6787e30696106c357807d1cca636c096969d092a59bc24d58db8da61b6cab2965f093539960618277005204c4b2f8561256636dc6d485c102d23992c6cc6270c4a6354355836b0eda1decc678346b1ab18946e086271b8e63541b5887d1da631343398ea131af07fc5af564b8206592ac6ac6251b82189c6e3876d0eca1f8443e86731e65634e12c83a8b1a32f6c1c38d06b19f1db431286270eca1aac12e87e3319b106c35758918e2a6242c65c38b0751630ec618902b03f09bcc0f58c98832628ac63cc4f188619cc62458c58da21b643a258c3861e358a9ccc417278215da8b1c4172731454e8a99163050e3d82c60d1551ec60a1c8b358bf861e240ac5ed19f250617a494858bba33e4a2c2f89282a38748448e182871f155bee36496fab1730c3c51f545ba396516c90d58b78bde17b493f56c5882a5b12b5ec66f2d7962d6c3587caa5775e1495d58b38dee1e0c33a95df287d62c635386a9010d530e3b08767298562be80f9107034e467a673c78319cd57f627195fcaf6f10c4bdb58ad8e32109c24d58ab80e201b42b753618e1e0164029842726c1629e38987b32f3d60b603680710ae550e6a1c91a4af4f1c3c367847b0e855ade2068417092151461c785d128a15a2634997a6acc70114b4454c380aa01642a253638b6612dc23c4dc59b8a341a6e5c86b038d37161bf8cf30b864cb466e4da78ede20026c9d663013d352607d94c29a0b0164b5b4caf8b8236aa43ec87d1a092d761288d4890fb2d746e542a5a6c621f41524bd989c660b25aecb5d1b4e32bc5ec85d728a232bc1c78bd8995f4cb4c53888f277e2d746d38d932fb61edc3d98caf1b8a0874a5958a796ba369cc538caf31531edcbed58a796ba369c47996d182c611b2625c1532a092d76b6885c116ba312cb6885a329ae24f4960933d1a0a09ccc43460f896e183ac2ec427096e1252b68c90330ba369c6e58d0502d25b44657838505ea174499695cb28aa364c6e28bd909be171410e983d10f252cab68c38d2da121fe2e894e08cb721fc32d42a18e120a82c52c5a9287d61762da8dcb0862172c2c9876f26715b463db96d0a9670e14a59500983424022bfcd52307515ede38c849aada342d46e5440b88160fc26dcc38f2729367e178878f2edd33d609193ae8b371fb4bdb859a920736e44818d9f19ea061c2364cf59b72240c67a8d9e9ac31dbc2c787fc99eb14643b796d0993b) (ReplayFast.packedGroup 6 0x571636d86d3092d555e2069556ab5f5ac4b5f54d38eda1de4a48c05500b21502a13c85712054c3602994d29b5f105c2b748578c4a189c6d7484581f64c823f7c6db0d965242342c13f06364c341b18857110d102e029942686bb189c314840a840b18ac3148041312503de12c82ad0fdd03d604680d10151001642288851086212c41681450076093418296f102260d941ae8005002203dc07a87a10f0e207c100820510921bd44788684ab031bccae25525855e09da110c6db0d96066c237954e802b0884329801507d14e56300856ea6a7030c014812ea63b013c1248810801b00340544f3181e23cc2986c2470636087a96fc0c901aa37f24d5c6d30d9663f44d598e50e8926ae4d586cb27564d3473cc25d319126ae171876d0eca24b43f09927071639e41d4492d86d6644a3c2c76d0eca633c3f046338ce619c443e44f1925a067c0d08df0822f045c27883810c660e241c28b9b25be3014312930d272a2c5c0ff89ab0f094c361c28cfca5bf1b4c36e862725be58fc15f4b6b8e5a4c74c4e49fb864238d23c2ce931d420c54c938e8e8c67045c5f9811713f62e243c28b0504de0b243138cad0c4a329c9ca876d0eca07fc95c885f112e18cc9a9866f0fc232ca4fdc78505c61e149ca94c12b011e1608b84f10702189c3158785047e643c5c44785a72a13c41c081170eda1b4c36e86cb0eca0afcc9387e10e8a5602278c4f12a4a1e1408b86d30d9627ec3a48b6b097231ba5b5c1170eda1d949ca87e10c4a329c3c586f10cde25f463d49fb822e18942788ca70f161bc43c2876d0eca4e543f0866f0db61b2c3148cb113f631ecb4f897d310631ba4fdc1170c4e32b43828625194e1bc4337849d2bbe50423c2c1170c4e13c46568625194e32cc33993771de20e6408b84f11966549436986cb0e3e4c343a499273192090413195af022e189465387850c4e32b433989fb13fe4e547658ee31d463adc7458f1f01aa05243789411128a4e9c31883ff16d607fc97b55af822e189c2788cad0f3a189465387850ce6151c3e398dd1261560608b8627195a189465398d9196513c62789525872e3bc2a60c76d0c4a189c3b298d50fc1383e313862b04b208ea279d5811ce913c6c8c84f30c4a189c4d58c0515de312462182f50df209cc3c594bb2ede224444793a7298218c42788c22925b38b40d98df489e7646470782ef272a1db430d86250c4e18ac3b281c719fa084c58b878f0f4a1bc40ff8e9306aa26ac684892d181e23dc424889712861fdc2798cd2a84f010c3158629013603f401a4f218dd61bc46e04e0fb23226acc8c99230c4a56bcc84862b04260bbc36e86d33232509c08b9927057e0e64c85992b1c1e01e403b80472a4a3c84c644e0fae8e066c315862913665d1c0cc8e0eb21705a42e085a329316426c848db09e431894365862700ee01a43574e0f8c4a1e3c3158213272a383c0ce81690b3a64acc3d85b716ae2c947908b32ab5f1b743699919284e4e5408b876d0d961d944d59923324e64943f1991f0ad6642cad75925b23226acc9186250d96189ca0286aab2474e54c919924b23f1894c8f87a5272a1db430d86270eca1f8c3f085690ac21abc03b9929325616d4ba3592b968a60546d159298f1e21a4b9a8d4e93574e543b686cb0eca19bc9d587e11355646e139976eb233646c56d862517a61b4c3658b9b16ea605433787453231649e313862b04ba08eac92d3950eda189436587650fc24eac6848dc316c226acc0a592386aa3b7ac90ce311c8a194c71b5581ab0239c2c8ec3291ae1646ec8e86270c56045c149823f32363adac8fc6250c4e36fc5ad98151891647614986250c4e647410e8dbf0de24c54624591d8c4e18ac08b823f07263aaac8dc1c7043a2e6a9cad3951e66045cc899917072a0e849ca93a13232643e75b990f1de16466312862717ae2f6c3388bd2b22f1b4c36e83a1072a0afac8ad9171df13726c8a8e7a93573724312862710fa26ac6e35539aa72101c2028f06aa7354e478d560f8c4a18a4b0759179e1e194c75759159ce2194c744590db21a3ccac89c6270c56585ac88c6270c52174c1f8590d9d6e194c781561fac3e3842c83cf331dea18bc75159059c4a3a22b1ace272c6639aa9cad9050fba1894313963528d61064c8383a3259e638c13489c526ba18640cc819b272963beb198e54b1af3704c6b8c4cac6b6434b1a98eea7631b4c36d93b0b21b641c3659404b2171b4c36e86cb05ca0b040708748b20f0e54c835909b02a2d3ac83c6d3320e1b7431381170c5609a411d83a1057d58d63128627083258d2c83c627022e18ac134823b072a588cc859909321a641cc888ef0b20f18945e999071d4564463128627083251ac3a0990f85323b2ac86c627022e18ac134823b1d6d642e08b86271b6a2f3c64f821d1d560e0c67b5909b20a1f741d19614b20f2dd40ff8adab20b189c08b82690c4a1ac40418374b20731bc68c8d4306523312c7cc863051d605660798152b71549636d86250d9601045588973139254940ff8e691461636e20d8e9984ce628a734ce9b1baa111c74c41179cd2636c134811706d66324c77c6d30d960e843a458dd90165042c6dce69022e4e8636986cb274158ee31286292c360f6c2dc98daa72b1b6c36584731e2237ac77a93952c4358847135395888e3462715cdd31ce6)) (q (ReplayFast.packedGroup 6 0x3a142a285130aaf3624b1f8e24881737ac06880c701a6081419783bf0db61b2c313840b0aae17fc306835d0c0e18047168df51ce639ec7418e851bc203dc289844b1b9211dc68f45ff81a63c422abcf110eda1de430686011bea12042a2440b8eda1de420585cd0a7d102e6f580d1018e0814197840b0bfe201469f85571c5a1814305850d0a1e390269fc32f0c4e39fc7038ec10c0a182c6f080f70a1a3c5c758844b1a3d201619783bf0db61b2c23b860b1d15155e2ee80d1018e081402f8063065e189431388051bea39cc73d8de101ee0eb42888dc907d2347c6c488a5078e23442ab4805865e1814305850d0a1e3c9a2ffc40b1bd6034c102832f077e1b4c36d86cb08e639f471c8ef91e0e144440285ff09212016783832f1e12143e22584f71a15102e6f580c701a60cbc313862906ba5a7471c8e051e0e3c3c2468f0b0a1e06dc72f840b1c3e13ec6a34221a56a3432102c0cf01920884b1c8dcd040a373c24281ab1bc908160678221040a58e46f08de90192373407b8dd709023774329880500a6592c69f4805865e18943138045100a2a9269fc221019e03246e696391ba212140d28de4900b18bc6ea4221865e0efc40282211a7d394e02b8e0f272e3992402c0c91c1608140498485018a1db43698e53100a045a729c2af0185378620c98de840b0354c6a92df01ae3afc10281ab090a3b12102ce33040a121472a81a51d89363e1298255049e394c75d4a47aa1e5a4a42bc3f726ad0cbe77a97191dea636419743db8c4a18ac753955527d50cbe1ed88570492363c5238de107b6215c1278d8f048263741974e539da63a42197d913065e291caa98e95035238ba6f0cde11d4e38c40cf8e53034e06a46fd8ddb1d553786c6e8ed327d5215e1ed8d8f1da6215a6edc0df2a49215e52393eb32260cbc19a8eed035239121edcef50c4a22846c783511bb63b1c1ed8de1148e3bd442b960f1e0e035ca9c8ea9285210e47678e61033e5a4c71e8821103e2bfcb234ecf830e215a1edcef510ae583c52381cb2c2a3bd431286293252215c77a960f2a72363cb248ea9148e052c1a88ef52c1e011c31286292c360f6c038846b2c723b1c4088067276a22f42568ef91bbe5a4c72f80ab2d7e4b6470285112c9638e2763c03d00726492754cead31ba58b26edcef510ae18943148ec69b1f3bd442b86250c523aa46c78ddb1d8e37a275ac0f32759376e77a88571d52363c3b687650fca291cb0786250c520f6c2358de11bbe376c3e285f10b72240a754c6250c5609047548255049e08447494ea9848218943158edf049a3a861088ea09b1f363c5238ecf1dea215cb0795391d52291c06780391dea189445096b31e013aa677a88572c1e3aa46c78a47019e00e476795392d625acc76a4ea99b1e291c06780390eda1d943f28ecf1dea215c31286291d523ad471083db114210e477d957510424bb275ac7c512063bd431286290b720f6a754cd8f148e029c3b687650fca3b3c77a88572c1e54e4b588ea90f8a58ec4814ea99d523bea6c7ca471d9e3bd442b960f2a72189475a93e72c6e363c76c8ea911423bea754c255148e033c01c8ef500a255d44108039102220b4312862b0c52586c1ed8085087202ac0058113042263c26c7ca471dea215cb078eb527ce58dc06780390eda1d943f28ecf2a72011c3bc86270be23b5c3e282552c62592477c80512aea2044410882d2d5a1524c8c961b1c0a01c4042964b1d521504c8a8d8ead5b1b4c36d95691c720154b258494ac935ac477a5631948e3bd442b960f019e5924b1896b11df158c604680390c4a18a4aba88212d594f9e52380cf00723b3c77a88572c1e189431483db114210e40c09649011a02ac41093e72aea3bec2f88ef8a7cf648c12a9630a5db02acb5f808d1c0e102c730425b8da61b74313862b04b608e411d92ed065e03ac9f359259baa3b4c6ed592384aa093c76b8ed31d35351e3b687651a8e1f7c6a6591f8c4a189c33f8675154d211602a884490af3bd431286292d3e215ac72c05107f24f3a42bcef531ca215ac6ac0d5019e3762c49c14b027a38f2b26c5110cc5215e42b8a469d5b01440278eacac4f635477e5429b1263bd242bd62703961b4c36586192852240c3a188571e65554e312862b04213b3e0a581491db134fe06b8d3e9abf357c3398d5c9d531db43bd86270c5608e411d82b90691311678d964d1e0127ee75489fb1d9d30f63138c3d2aa618cc33f8c44ad5b5ab41ed56f78ef21dec0c1810c948f647c7458ef52e323bd4c6c8ef53246382c52381db2ded554e313955318795bde3128629091a64940bd818d03225bdcc94c43907b55bdea9c8f031e223c7c7998deb1cd6389c028803901a65a4c0a38821103e5bdc1298ee3074e3b2ac92c6cb0da61d0ca148f1f1e223ccc79385eb284d291e0ed86cb0da61d0ca148f33148e509ac91d8e51de93a6636986250d96189c3558e990e91647e77a98e51dea02d436986db2d621252c8cc6250c5213e41ed8f09087211acb5f8ddea7ef04ec9fb58fd8da61b6c24a58df8c4a189cc6f43c987f20f22c72c4112c35637e3a09318b1bb0cd4c8958d98c4a18a4b4f58d59e2e144472058938c4a18a41ed56f19e66637c78856b18c4a2282523cf111e5a179478f450d948e5ac4286850f1c6d5ac677d85131c79081602a81030409) (q (ReplayFast.packedGroup 6 0x1f969b686c5310d0b4637b82d08f9b06ec0d990b28c9f3f8c0db8fa4863b444ca8f90a6806f0c7496b803689ff061c95944f5a6722822021d17f2f16411a01bca5913920c744b98037156213d454780430b6a13fc0ed97ac89ff07fc0b18a1705e209ccc2f9412808707fc37c8a590f2a01d4021804500f22a7c2d687f7128a4e9c9539349146216dc82884fb301a15bc8e244f592e607fc37c87950082011c26d85a70fee25149d38c0f269219bc5188c290fca13d4a7d89fd14e60bbc3d394b4806f27244b986f90f2a0074022804712121e5cbd4864b15861bfc337869114622af42d887050fee25144a188f5118216c437c8957008200dc022931f0e560b2416982d5093a128c2508a9f03b660ccc608a8f279e136c0a1814b0a0513d633795710fc90e469e2919c863b0c744b9831d14b22b246558a17139201dc03a807300f20e443c384f509fe2af438b87bb2f722b0cc4e89430a2a4cec53944ff9592011402384ff0cde19d432486fb158513fe1788ac90f0e01dc03a807300f20e443ce86b7151e193c1c587cd0d662b243ce878709fe250c47387c7199a61aa3e6c045008e192c32486fb15866204c4e44f5863a29645648cab142e272417886f90f0e0114023807700f22ac430e81ff28261f3447b8abd0d624c043ce84f5237923de55886f915921e1c03b80792ae219bc35a897d2fc228c23e6c7cd11ee5e8455e4a0d8292418227fd2b112e50c7618e871b00ea006c00c8079121e28fc5068a1313ea04bc0b98bd50ae629c427f8d47317d13fe0918043008e170c2a48e3b205e43b427f94a8941b28fc487871b003600640b98bd5141a01e403a871b003600640b98bd50ae628fc6a398b90bae170c0218047095528fe487871b00ea006c00c8079140627540b9838517aa15cc51b8a511a8e28fa18ec31d140634fc51f807500f215dc48789d5070a2944a1e8a3694a3243c03a801b025e2754528854f02460e3c8704d3f921e275403a801b28ae04cc51b81231a8e576451d431d921e0c7469f8a1313ea240ca2b8a710f4e1e344348a891a8f172ca2a4d3f863a243c03a8079061e515c2b98d47065234fa6a3c075003604cc0218047139e28143d0854b024640bc87684fd21fe16e42da8a012ee2281a69fc043008e273c4eb854b2286499483f84fd2fda16d40b489da863b01d403c85dd0aee34fc487932d063a28364eb832914090c762368d3f0aa2351c50385bf121e273c3cf807500364cb4099807300ee01e41c7938725ba2834a4f812311924384862831d2e7d351e2368551121e0ca4a2789da9a7f284c48789f528aa24fc3da8a7109b225bc13985bd08da2a242cf891a89eb13d44244d398f0657b268fc9db136e0d545444cab93fa29645648329142d27ee6148a3093d31be4c8d49358cc24d32402c791288d1f96561867115791816c0e8c0e8bff34e449a453d85e21e542d886f710090e4629e80870bfe1f94218987d13d217fcb41853d010e18143f281310b6a16f41c88a7308621fb402280470b261d9c3be876f13f613045619507285e2af4655864b15620f1c338925b0a2643c2655c6b307165b324fdc71d003e1244a8383f093d314f404385ff0fca27a42de8391146127a6020804726c523861b583a8900b53441bc47e58b7a0e442188a9f0b8629cc305c4e32919181629e80870b7a0e4452c45ff8a7a021c2de83912cfe5a0c2ff860514b216f41c885c1153e169c0b98a1702d2451c1c8933b157a182c56187050722285c30f85b914625f3420f88e1307e25ca305c2e3098250143a5944d0df6158435846058b8a29ca2ffc5bd07222a3a2abc4c1289914f62de839100aa014c02c929709264b0c21884270d9e2a4c51a8a1b0b8a17040b48a7715461ef42a294c3098214f4a29960b158e2b3452e97531565143e02b80530dc61b5c163450d875a019c456956307c913ce06f8259055a0baa24cd57710a20a42205c7b72671097e3d2889a84470d54a3440638de65802008c011032a00440318183031e08142788e4c80c70044b7b805f808218ac314930c802308146f580d104be102cb15835d00223af47398e331d8214440c9832f077e1b6c36584770a1e3b0a008c40b04be58ac1ae8205065e0efc31286271bc213cc008830d1c1e0e9c7168e7f1d12372473d85110aad00462798deb018e081400880f7074e37d2008c4f30816378412f962b06ba081402f806300c20cbc28683a71cfe39c46e48e7b075a14441f4849911560044111450d89e608141d38e2c89e7102c6f0825f2c560d746f580c7040a1db431387651cca1f9470784f30a1a38f47228e3532421f14655450d9cca383c3b68de10eca1f94b15835d0c4e58a46558c871d62144428684851c0513ce7328e0f09e617fc724831b1d6d17fe7328e0f073e27ea205c5ff1bd5097e6f580d31e22097c6f580d1018e37f4240860502ba105c205880484bf18142058deb018e031412f84811c15097e1d3825f1bc2399470789e91c12380c3298dfa84bf378420b860b074e097c4f4c15d082e20163b68779090a15142b7425f9cca0cbc31286271be238246fd8dff063627a465089e70c5e4ecc12f8df68c170cbc312862701ee394c7048045154a18bc6fb46059bd6034406382051bea39cc2428481040a378407b8dc91d1239ec716832f077e1db43bc86250c4e) (ReplayFast.packedGroup 6 0x1e342d393e92e8901ce139880f27f5010601f844707fa51f201bc1a71e6d007e3c797d8803b499c31791ca80371e3caf34019887e010400c8ac32d9600dc00c899d142e10fc49e92c13045006621f80370032006c4cc878f0e32007444d401b8032006c21f86eb00e61c6400f889a80e71bacc038a12808f1bacc0340198e3237f400d86eb087e1e2400c8037008e01cc4bf8df72e5101ce3758047059a26b2023c03712f6601c4e740458dd60e0c98a401b808a010400d887d006e265c21f94eb13da0bbc1aa87a1141e4aa418f888f10f63752022c041006e265c1c38a0e80371c6400d83811135006e38c889b00824d1454c87ab071a27b450794a100890066020803700320e0400d8997071a27b450794a105422ad43d9933915320116c8597db1509006e21f878f0032006c00e86eb003f0e0498a87ab0f1e1c641c6932d0ffa5f6c27a89cf140a16f450382ef0f4e168c26f8d9b0fed00769a287ab070200dc4c7838d265a5f6c4bd897f131226343d385a309be589200dc6eb003210fc01b801b003a0e344bd897f0652261200ec6eb07021e3c98a8707006e007403b838d046e273c1aa87a1282e574c0e3866f0ccd006e1c0803713324c5450940198e3200642e888028033011402380190ec21eac03c804100ee1ecc359864b003e5a441f8895712a610fc3c787190036175c6c684310b3a12443fb849d128a250c47a88e700e621f44f68aa91bd25c7a039c0370e621ccc3838a091331006e0208a9d087e1e3c01b8959003626345428d1f1512276ca0b8a8080372a7421f878f00821fdc4a1893d267a006c43e8a6d155237a4af6401b887e1e3c020801b263e282462c89f514e22ae417797b4803700dc35e870726de262200cc719003200dc03980c3100216f4bfa90b512a65a4421f889b003629c44eb8a6314be088c51b401b80ea006c0998077006e007411b843f0f1e257c26f896312b6263c32c89dc92c7010401b89970cb227b24adc959003e01e4375895b128a24f447a933d0b02107435e931f0e6219bc24e96c10929257e01b898d0cb2276a4acc5ad12b1256ea1a95e712b3168c51d49538e321edc3ff489b8f561ffa32cc3890246439a21fc89b136a19644dc843f006e25e44e485c30e325f6c3ff89b7071a168c26f89a5292a26a244dd32d1391196621f9339139110fe02089c1006e25e44e4801d00ee01e43d987ab0f6e08e44df89c30d6650dc4d2406989be161a020c07500e6011c03b807912b6010448480690dfa10fcc00897314624e7a21fc04112b600dc21f895912be264c4b3896305de259221fc077006e007411b940700d21bf402389090cb2280c4c28a4b148a28746fb843e8cb3196494e838100d21bf43738047121200dc44d8df71b3e16c417889651301226e5058dcd1401196601b899d13fa285c177936912c901064ad8037003a011402380770082226cc008ab1142e1bec51386492f86296411c8abd0cde6004564879d061a25bc38487690ec21e3c4a983470742501454f85ad0cb21fca4a9c381072e4aa444788e7280a2b249828a9e913701044ad8075008a011c03b83751136254c4f189f513fa273c37d8a270c925fec17889d513ce19bc4eb861f2a89254e44d82ef13620d5453987a100ea01e437d97c3195626543b08d030aee61ac91b489b92a60bbc4d88789113526c601b899914262ab49fd93bb1bc9226e1aa87a11136265601b8045008e291450189850df6289c3248383149619bc9bf489b8f4200dc0228047065229cc4bf8a070df6289c32481c709b619bc44d495393c627d44fe89cf13b61bec51397c30f1e0bc44ea89e70ec2169c26d879d23de0e0496440418082011c3168953132a60044ea8dd713a126564ad897314b201040238dcd13f525be01b899d300225ea4a9c95b0f2600dc00e8077061a0bbc11b895313320d544b78aeb12b125be01b899d0cde19cc333899492a701dc03a830d06ea256c17787930c5a26c44a98a130de209e49fd83831b3e25bc448888f258237c40ff93a710c221d4a09863506166104147986f080205141a9967d275926c61aa8045236a1bc44d6c037061a264c98a896292b72724c00895b138626944d483291361256e4e49801134a011c484971500d226ec4d486fd0f1626b44ad85d130f616bc4dc4a319462373452c443f8e1210fa6fec7b7071a1ffa54ed8b915390a8613c82a0941337a45044dfb8f26539a6fbc03704f209cc4ac4df1955a284cc0a896e9bd319fc3398ab48d8f11248ff44438b5e128c941443f8dee18740ff8443254e10fca6b894510c237a4483443f887e112cc7c86c688871bdc47888fb112e4ca44318943051e110ca6b4de988820a3a6eec70b2d11375e4f1895f1b9a2692513c6fb1bb9259613c878d008e242403486e70dfa616cbb792c10b6225946eb9811144d379602280470df619246ee866f10d62ae26eec045008e61e26ebc0690dfa26b24b2c6fd12c9375601b801d14da5fbc55a4dd185de25f26e7c5a70f1a1bdc9f4893291c30b8c1c588e09b9b0f1c2d88d89a9ae3bdc9534d47842e501a69fc04d27ed274661489d0954b1e2ca214a8f885616dcb274a73948a278c1948a0a94cf0d54177830694a307fca314a3f94ce4a9a504c675154925f630e93bc915f137c457949c92af1b9c37886eb2f862aa247bc6eb0fe9)))) (q (q (ReplayFast.packedGroup 6 0x3b1e20f85a126d53b162e48a629d87130430c4ebd8106524a755cf632306111c8c94e95898a0b9405f8e91935a1d22742c6ed09465c9a730c383003d397ebcf8aba92fb0bc44be4e578f7a1eec95143b7882a0edc1ec41018b32040408d4e5381e663da71ec0d32d25273e27192b30ba614ec4e74e3bad2a111cac24e398c4a1e5c3bf4e3384aa61b270fc1592d2d381e3d686910f2e1f82702c75d06f137fe67d8c03181e2c526fbc41f314a16a4af74df1859a181204bc097016537a6116869723cd2a6620c84d484671eec38a979f31220fbca7d823304ba14ec3ba8a27086651c424d841901c20274043809f2b1e507c37f96a68a7753ecc48825d04660fbc3dd87152f3e2a6429d9835025a05545038ab1093537962f997c50e55375e16697509bab1184057868892db00e401e803f007641447a3846b209925a60eb81d31551113e01c803d007e1bdc3fa89451166218422886c5051e25a4227896c95871e3c5614db38d3a1d0a227c039007e113a68fd1cf2382194c8d34d058f561f8a66dcf551f1a14447c44abd8f56340a1acc039007e169420f86ed06b22af2655c0e305d530fe97c974c942f18fc8aa494b8f2e15843d787df0fc61a8c352836b06e6252c02c8a171405252e3d7856112952f662dc8614942f285ca3a4aeb8d3a4f32564c3510fcd258e37d85cd09824f8ca02869f12c6573c5044ac3807a00ecc0d444f8946113a55ec4db2f252ae61859309051d2ad61b987e681eb034412293d101e9096e93684471f0d006600c825a908b00644224ab18032458a557c0192e8d2ab600c939895530064c584a9f8032341254ec01925752a6600c9860926f006449b4a8980324e123a6c0190e992a1600c94dc8d1300643444a8180325e12539c0192e5d29c600c978c94db0064beb4a6380325cca263c019098d133600c84cc94bf0064b984a5b80325caa52cc0192781292e00c939c948b00649cb4a3d803259da4d9c019136528ee00c92ca946f0064b014a31803257d2513c0192859287600c944a942f0064a374a13803250aa507c01928310dbe00c836e941700649ee491d80322472504c0192725281e00c9334940b006499049138032244a501c01925c900d600c8034810f00640434a0182825932363ca010d8e483c22392028d8f112c3634a019ede3db42228f6a93fb111c7a949fb848a09447f7450d87ea1432089d71f022624ba4fac7790ede1dd43b38aae93db243cc4f49e78032105c9c149e3a65e06fc0d690b693bb1e44a4349db8f5e54424ebc709262d215e028885693ab0e24a6f498f8df2263a00fc2f1003d0f2602883c88d0b091c34242858d760a124e8c78f291d21a63c688688c0b09cc30249cf8ba62f62282c7910a0922d637988b493931714a4e49c38f06336a004c13b001127061fa96a08cb310cc32c49bf84865aea4ddc5d72f6d22fe48788be92331e7448c468b8dfa1a2a4dcc78d1b6526de2849572936b586c97749b18f7250324bbd86b30b1255e3c98aea92ab1e4c72b49398f1e5c5a089c7892b79028e36d80a2808300fcb3d400f987e0cba004c0f10225000e2238009104202ac001800f0081245619a947690af035c42b45ab888e255a1f1c3e322ee468c0e28fe687c70f8c92a81ad20450f8e0d881af20150f8640592ab05e256cc35d8376869f0d3c1a381072e6d0a7688381b3203d086e0d08fb6843329ec2d38a428243168c2d68a3c823f2a8c08f85ad14b9047e4d8870f00b2014c36b89ad023e28d423a871d00aa0484883901f233e06cc0bb914682432b1c4d0806b00a60154037897705d60b347fd411f93621c54560870f158e1c744d089551546128c14e92b514ee047c2d58a5c823f016402b804900a6015487d91e524da405408f8121043608641f083e3017224e214ec9b10e1e2b1c3768aa309461c54560871d13421c0c029805900ae2a4c2d0841f23ca49b480a8653053a245439549b180a6016424985bd092a109c2188a351526373c52e49ad8d921b3c24a49a98ec21d9c2a049a5a01e069c877499d9ec2463c223917e93333d3c22490ea932f17ac8c84995896e517c24996652af9264e49995c7059d263e139989b0fe11fbe9a78a7f09721bf4213870f0c52189c3b6832f2d3a0efc2488495185258243f79643055e47bc2dc9534931b00649a78a7f04ce12e4387842721a61244b7180df081e4b943b287790eda628c2b3940b0a7d12660f084989313123cc1749858a52525a4c0c1532cb20cdc09781350a6e56824bfc01925fe4d024bdc6fd280e189c07394032bf2550c213960692f31a5ca00497380324b324b7c0192d1d0f361d683f50799259e1fe803f01ae052440849658072031c4044963803207749c9495f868a53cc1a4495b8f061e346ac49598f0623b63c788ec92af033cb494953807600e47a2487b91ce4efc3d083552e3e0c943378eda901f1bbc13782cd05151ff66b586f50ffa303c44b89432b651ff66b586f514b656cc399c27305e207fc3c986f5128a250c49e93a710c221d496092a7051661bcc75830b06fa100412881451d691af6c3598bf0a92337a32cc27f01820292323c89327024c944a485870d721fd227ac019010e4e5c13387e0887f006407592cb272e1f8218fc7172db25abcb08864685571bec34e96fc80f30d24155834a80ef006402a93de80eb) (ReplayFast.packedGroup 6 0x3ea6027804b1f5100de0cf8036a577015c12c8086a42b012c7db513589be618a876c48d2415425e079966c9f2f3ffc89881b321a92d068b38fff034e4352587d167033e43524f1c5e90be2485244fd03d206a06847cd468393c6402c8bb81a721cd0f3e5878b408007111cb4a800310421a0c44f83ce9f2b3e547cb4a0da0de28327d1d097035244d26bccd7912053d6e0a281430276429276aced51eb53e667f38f63011643b279bc0531e6d20a6b3f80b2817720a405d4f959f3206840cf8f949f3340a40d98f989c771f3471d81ad03523e8a943c38517110d8618d8360a4df4aec94383fb24dd4aee20283f724f13db695d80cf01ae3db295dcf5b01a6457a79dcf3b1faa031c7ad4f39a5764b2406980cd1e714b267af80c71fb94aee06780d701923d0200ac3fb00294ade8908fe7036642da7fec1a703563ff2909d017034e43f2816c149027a40b2907c05301b6021a7fcd53f2a7a3fe26bcc6751af14836907920d2425483e2f885ed241d45967ea90a3038245924c7c6eb0e62245c955880b282262743368783131e33ea79dc0cf01923cea0ecc7a72e6907560ea81d9010d4a6e2f7921096d71bac3c18b6aa4ff44c486a81b7243943b67b1904b21da42da936c5a312d5496ec2984d4a4b31b3436f8474a46f50443c59540a46712648ab5225817e03b2818c13f206148861289026a06744fc8c9819f21f9409e0a2959906c93e5e7cb9033034e409a1e4c3c91041480e0658fdca3ff1accc538086a12b069c84a4fb380963eca8f8c0cb01a23ce28f3c0f1024928060268a00a21344340d39024a06f06bc0d391089f3b40dc81681b31f3904ce0818132a3cb039426a4967905a259a8ecc6fd298d474e3cb92bca3a34eac1718660a37b05542b751b582ba5a5a8d8c4452b2d46ae1fe96a8a33b1fac3f685daa3231b2c36d8472a2ff3434794517ba2f647c412591b0a2f7093412891aaa2c7458c8bd8253048a47628bdd16323a209248fa5163848e095412891d2a297476c12291f6906b0d3405943cd906a0f3287fc53113e9403e0a498f49fef055454f4feb8bfa118c75e4fb984b208da7d7c54f1391044e30f86750225181617886053032255a71dd0912226069c7e247cd8f9a06e40d181b51f491f3618e81a1033e3eba327c0130f9a067c0d28fb88027004c3e6864e80273efc84481c1223d002e9ed84fb0016004c71d4f7d8892111c8074f3f9fd63fdc1438f3e84b712747be825b24b13df622484451ef943c61228251218143b6bf580a8a1d705149d650e1a1c243ac7c784451f0943ae223844924cd43869318f8b08964a0a869c24d04a246ba862c3fd000542d620884d4956305a499e92c1278e4a6a544c7a709be16a4c3148c38f2e2a22389c71309a2134c48e897305ce0ea244cc56127d9208e26f85c50b050f9e2d397ab26165452104cdb1127a4b049fd8bcb25ae62fc6ae42078dc61b642e588c280c3014c558400d875a226444f957907cd002600488311046213c104820700c20032846c1eb041941be0a3814b029a40fa830c0290185005642988a500294146ad095f0a09b05742b747cd83421f32817c08129b13fee7e0910f034e42327f7c02f00520a0276cced90dc93e1e30e861f0cda381c5a44f6f83fe4ae49f98e4696af00ac5ab4f6b823a4f940cf81a71f9d3d968bd844b1ebd3d4ea17892f07e13ad67d98f951f6201441fa8eb49e9f0bc417a8bf29e9b17c489f4383870631ba7a2c5f120f93cde06f80869e1f52b42ed4f0b9642361c2e28da09deb45bc91b85f124653bb606e80df07513b7e213871509293b6e02a805706893b660f9828116af00a417e494b8b9a252a5aac05704ba021a12fc2ef04bd2d4e10a95c106e21f9a0f6c1ed04252d4626184bd010d2d1e3c8879518852d06ac39284967301fc04282ea965b44c489f872922951ff66118b330ffa334a590c5c30b823602587c5e90bce49fa57ec4a31a0d2b5601f803d00723d92564ccf7193e0e0c5e74a3f87120e1c62f4a37ac22085416e82be931b19bc564493f85e26054adc866f1122223c3f393a710ea0d4451f492f806200cc17e4901810a02042b748cd919a18bc91048cda0de0c1491248bb98a20bbc5fa468598be0bbc60241e183c21a12428c2b708fa1b923f7c38716e91f3e4c687ef2f8d19b63368b5683bf15c487341dd83be07743e78aa90ad218343a647cf83be077451b8aa909a25812389c4d309a225cc3f387410751080e0f0824304062144ab4466d8e261ed4336893f15a91c4e5968b390e26175c5a04713965a1c4c2e88b468e2753ac57e87a70cda2b5449f838f25ae1ecc5aa8b510a9e272446688c911764df446e892f28b22c84389982516a61aacbcb9257062a1f3a389c66f0cea4d3c5a9466da9d62bf41c48b2d0b7a19b45a8821d0e262d049968b3909be2c3c17a94b302d23b62389c5d7165919b63d98b0f0cda0f7c38997db16811c4ea758afd05ea09e41c48b2d0b7a4adc44788cb265a2ce43d3931a8cdb53ac57e8b0f05ea09e438987b3071219b410b97db1682240495b4b2d965a5e1c57e4b2d965a09ec5aa4b2d961e0ca45964ed9b07a21e276bc251279d25ae2fc896b0fe9240644793bf29664cb459c46578ce2303a285c79f1202239ca7a86570a161f1a76acf4d034e3cea3c3c78731693b3e1aa87a10f95)) (q (ReplayFast.packedGroup 6 0x3ecc00e98c11682622488481e1059a2f44076930310224d5caa687a5113a221c30f8d1f0ce20f2c1b288a3172a13746c1401dab5a007433649658f561fac3f097f12ad646244b2913f25c148163b289c50fc143ce18d90f8803b007494941e1a022069c87940a38e3e11943d580a30fae106c826856f138a07841c687eb2ad644fcad385d712c944fe2c7974083c34b5c3ee902f075103b68f591cb220e078491d40a38146060c23240a38bae119489f87ab2956028c3cb92e52eaa03b40c3847881db0e5c87a40a38f561f841b884650fd652ac38c839b01465bc497680ec81471f84051815f153e12546ed979b2de255aa8dad213232544fe2328177227e05ec8da8478a27f52b41cf913e88cb17442325157a2de42dc18d9156a1e31e5c97c971b0fc127ee902970893db1ca49314465a1e21fac38f85433156240496287bf13da105cb37847f0ade413438c848502be05649de846525ce4b5ca7582eb015e2814abf93c1211a3e547d5821b1f8e13f44fd53bd8a861eac4f694ab082e15bc0ac815f0272121487884270e32413423f966f0f7e2404c5587eb1426067422e84631e921b9496b94eb072e43a484693c11f8e3fee7fd93bca78307bc11b4ffba56e6224a208ffb063606847de53bd9f664adcc448ffb21a64c0c0d083f520253ad6bac849493db150c96b92c512021c7c17590f10e3253ac2a187ab120227b496b92c50fd64ef475a9119272e1234061809f083600acb069188a77b150c3d5839929554eee09d814521bd4ca6994921e8d6f1e3435b49fb9f2a3d6c95b988901aa2d5c4fd9124a767622495b814900824eb67fd819f21f137ce1cc819c94271d943bd8779142513c62788df2a1d343a48f8c0d523e14eae09e814921bd4e0e88690d50e5243f2994d1d50ca6482a901c72924ad425636498448f9b1f349014fcb86420c6c9134fb5a1ce432c18a90de9ed73dac7da81a121293ed67e5819f1f6946e601f803d237144fe2eb913e93db1eacb2f9497005e04141b5838d13d944fe826841b21eb16ec9c141f3a1ea168c99441f183e20bf40f982c089eb405c89f81b321f90a7614e914681c7038c27a5397a5c62cb40cf9033161e1ca488650f1a1e24e5a9cfcc85224242dc0da9176a73b3dc47c987291f154b3648792cc990b321489c81a9213932160d18c8493db27b41a3539980e201b42ba507da0fa416a6c9c48b1b254e5e2e88542a10f3af42ba507da10e1ca483e53858342402a878d0f103324e143d5839729554e168788159270a105c9ca53938f1e4fd29c2c5d121e205642b7841b1fb6175c68653839a1a3f6e941921b0e524a4a7e3cfdb1f633f1c0d0819f1f614dfe90d905b09fa481a878c5d121e144667ea92b6a1e31eaca55839708da16ec480871f258a42b475a87ab29561c643f594eb07320e540ce80970e02553c4d687971c0e10347a950ad882e135284ccf49033e43c47aa91ab21e53ad638f86270c4a6334b7849fb8342067c4fd8eb49fab3f547fdcfd3034e42727eac1a1033e3ef27d5cffb1faa06840cf8faa9fab3f540d990a29fbb037c27a4f6ba15a3f740d99118961f2c3c898421ba1323dac10d93e4a6d71a6c04352e3a5c6459a8aec09f01861b3c0169700a2b742c40df8fe0a21f443c8ae915b2b2e40f29b4c62311d14d8e21884270b7540de23c9591084e104c4da83b30921408601d93ce9f7740dc8108fbaa69302540595341ae3211ba216c479005a10b4a4453358b1a16ea997c2f903de5542994c6751a554c862f18d7888df1b2c36d846ea6371b2c36d8476940b1dec3bc8a04829f03ec0a74fb3809a3eca810c1ab20414c2e042930aa157014402690aaa62f01fc03d8572a61b106c359930b810215ca84ccf6b21314c26b9692e4826705540994bd18d0219dc5e851d7a3ae11e2982d61931f940b619f823a9a6719fc33a8d329eb740b47ad4dbf8c3a187c6df530184d60afc0f5c1eb04254bbe76d9781010d4b76b41967f02e548160f696811c7141560a19054a1eb168c2d78d2ca0ab052482a505f8286052482f5043a1ea410a8b4c8212d7d453e540877ea1eb45a4182914e9fe30144027804b1fe13db601592dc9e9300ec01f80391e913d7e7b68f5e9f6701447d950e9890a3cea81fc251240940a61fb83fd21d13d6e7ad9029027e40fa86ec051009a43d286bca070921433686b813d0292433439490dca5db55acbcd4f6d81aa3db27afcf6d01b203447af4f47807600f401c8f46a5cb00b4bb541f183e20ce417e52cb882e03ac92d51d7882e496a6dec493081a4b2a004c305001133be21384948d0f1a0434386771b7908263368c37192e33bc10492b09c770c5c19091d6863b38ec18e52df85024b760178172a1af04f40a490d6a59b1edc4af4a05821a2812849c62927f93ea60268fa89f8f3f1c0d39092a5971c64861c497092610bc1f85065807e035c8324ff9809a430a3e6c0d51ff10c7618e87cd1f7e06fc8445203a4063fe2904c19f035206ac89b502d828640b2902c3171ca5480e06c92028177012c045c08b0072207c05d8821059a02a28fed1fd240a0fd490451fd88020fec8fe52c9adda00d20f6c1ed042618ac3bf51ad849a09548d6506587fa4f3a82ad0550e5241925abc24d060a409a4b2cb5702e5228e01e862f0802228a05dc0bb12c9430e028804f2185) (q (ReplayFast.packedGroup 6 0xa8e02580b720b207140dd912a84d7159495a932d011214b42949205065a159c3d787bf07520cec3f094fb0f2e09ac10c81832cae4b947b6833f07165d54109926284d70e0457f80551a1a56b421c84bb084e021c961824123e62f041c9826f061a0cfc7f8826b03ee084c40780331eda216cbaa889f22b221948fe803b028a0a8c98180c9221d086680f919f0342451a044d2b50f5e159c2b2871f0112014c23e80e1090e01842428481215a25cc27282190a8a1d9c3ba84e70fc230fcbcd8b5504c6022c0c7839908ee3ad481f91f324fd022e07083a9033a119c42840898112062c1d1818f01d205e41cc829d265a4ad43d785670aca1424090808708ca1f5ca7d808b2a99089e01c881f104202acb5f808d25b23f22045c7670ed2043412095ad02421c7c7cb90c705aa1c7432c82bd0cc2089c12b925b006a3d1c39283ab07ca19dc04593bb20623e721f2d1cf050e3e4a045c05b00ce22b41f28f890116404a232c7e116aa0af48f98f9681130224c5741e1aec64af45e84089a56a4cb424e87af0ace159438f81211a1a12ec4b9808709ca0224973819503063f1c7ca84fd0ff902262b292b5024225cc1d483810f5e159c04384e504823434ad6932d0f7e02243b187d729f607840b1817f25ca5d5441b84651f7520de7a485090a4a20da0f0c4390f5e15940ce8013172a5d34292802f04263f1c01f8f3b318262249d993ab0b5a0782044cf3b024225cc1d4808709ca0904ad686ef1a1a10e43df871f0fc219bc5aa869b2a9a1c1472d816302fe4b947ad9755212a475c8c486d12ad60b040b9839323e62f04044830d06963b5439782ed0156245c41092ab110a114c1b18cfd12ae301272dc19d1f5630fc8f986d50dc20b026b9cd73034a06c472d4d739dd6068c7334881a4065d8c0d881ab21c520de7ad8fb31e762d04c4498af04a2228c6b9830d06c64c0c44083fb106e43e48f390769ae70e041c9943308cb11943fe8d730b5a33da232c4650b5a1ff2970d0cb034e3fca95ec1ab035e3eda935d529254a1e5c0189754a3e756b41668bc0a0b34164a1191f2a4c70074a2d954d17820b349945203b0d2466a4edd20324910cb63ed856713b60cb4a94522189fa4882914c567245108a6114834aa4530154a9485231539484eb868577082e104c23c90f497832f045d585a3175127ee84989faa40b1b5436f849aa34f12ec04351898d9a1b7c23b5165ae324c6a272c7970d4a1f8210cd755114213942a24121824208628aec7612fc544163c1989c9c1b3a3472581a71c1943c627e89eca18f56b41668bc1176927b693589ed240d421e18b8315218d2f062d685a7178140deab7957d0d9a40da831d04b2242462cacb9182a07f420c91d921b220e494c8a3903f2395291e0698a46a0bf4a14abd921ca0ab1b8c0fa8a069ee70d145aa93a49ecb2d3c1668bce9a67415482f4c419a66310215dc3bf065e0aec15b845a9b7b18a431386db0da65c024cecdbd13393be67b98449089648a275ac6c90da20afa6decef91ec92f4680e919b034e4412219c4271d690abe0a1906281bb00eca1140a38dd21bbc336405d8e3e028c9e180dd02b20ccc94c827b29c21c643b08543262e4c34b82857300ba36f420996b728be1b3c219843101860abc15c8bd1030218249cb4bd1a57a600c0ba818917a22cb269bcb49224242dc0db91a296932d240cf81a5221531066208d3697a33f6c87090f1210e2f42878d295036e4432843cc590e52169c9948d2a97a343f40db9284972b43c4ba68ae980620f6206ec0dd0146421a3f4d54f0fd202ca310c1af03563ef206ec0a30c422ba43108183014603740094ae9a8aa5912343c0cd01b23ffa310cae90d0e2f44051868715d2150c310815d2d0a2e542b940dd8146515457493c301b9434601683d88d0f028c3439087af0e525a343c0a329c20e5c05193c315d2515406e871f22ba434484384c30d0e09dc0ce4f5da28e441c0cf919e8d0f1c7c574915d210e177405192990ede434428c93c328aa03743db87611e764c2c9869803306208f409c91631f5206749848f6d246a08347a48f5d0c964f3c3438fbaa2bb028c9e18ae928aa4a643b687190fd636f498b915c81bb1c64b428dbd01ba030c01684332e013f960ed85429f773eec7f241c1a16e468c0e08fe690a3214404f5087882e421a884c0ef01e203cc0b9909ca1e734fc87590dea1a3105c30390869ebb3cecc608f5ca0cf093412391a69ffb43cc8f14f999f32459279dd1f11e753e667fe975d21a107860e88843276a3ecc5a081e104a24f3c7cc83f508965afc8094f9983c20fd47c44f5da306467c82584fd1f313d0620083fb24b9193e0a1814920cd004e009864f169342740d5914895d3028c13d4ad7882e11e2232c66d0ce22d2207ec1c715d24c5456b40a38146119407e974c9df311242228f5c9b0742343724d1f88f21bfc31d97bd2fe12f462dc8542972b104c23c49659ea2069c7a048a3a2124692051c5d10145190684686410dc9028e2a185d10145137619793cf20ca0fd477c43cb82be15ba051c465030611940c380a281db03240678f428147119438f80a3258a175c38c92e529d64b5c3d584170ade057c90287ff2ce2121423f90ad084e10e409c904d12021efc1cb90e912ca1e043cb87d7042a5d543618477047a1b9c8b18f470d86) (ReplayFast.packedGroup 6 0x2044033889d115a1882293c24f04aa458c10791a88a1b0144286432d802a0cb427fc4ff0b750cb638f8565002a149c78c83ab0a5a14a40cc85090872118c22e8777065a27dc4958ecd243a06bc0d88fff0cee47ea4fbcf35252a06bc0d890250cee495a495cf4112550cb60a1864f1c520cb2495c25301aa01447a495751012204441088a5113a18847c292d901551dde7829277035e06c480992470cef038424388508c430eb4abc83e88a4f00540c38a70875700540c383ab25c60f9669b8485256d0eae00a85650e3e29c415d819f0356069c7e980e1090a121c26a92091cce118c42842bba13a06845a484851f790a3695985ba84d7148c29683bd245107066b98e871c9e06f473b40ff859a2c5a032c7771db1005638f801500ca5bc4967832f077e11bc044ca0d1e4d019600a832f077e1c7c20b80650112063c98d96e881130cbc38f8ecb1e4e3a2c9bb8253040a509c2f181cd0b5a16bc79680410a4a3c0a00ac089002a106caac80ff0306022400a81c12e1a055469b41c181fe060c29480150836022438f970d0102057c35983a92232591415c9330815f02bc0e040ff8e3e022400a826b01fe106cb86977b010205640af81550c5a1acc0ce87b9051903fe07f841b29165c3426a808100da05640af8155084e1bfc359819d075260d449587150eea5bb2135c089002a09ac29385290e3e5c34bbd808102b2057c316819d051b0a3495a8f6d1a1a0834883921b1f1e420c91d91cb050e0022146d2592afa347a135c5250a520054044871f01fe1c7c242841b29165c3426a815902be109c24186ff033a0ea470694cd13ee1b92057c6212ead00768e683052109005600a801d031e060c538401d811202bc0ae801c815f0054057808302b2067495a90f514da1bfcab740af8112007695a9212802b0224a45871f082e13542bb92b529f605640ae815f02aa00549738183015e34dc5878525090a3ecc14e92b7311250e47ca8fc72a9a03541288677221213f487940158112105c2bb815d02be0ea40aa8159027201b4040948b0e3e1354a7d8427265a4ad40ce92e51eda08347a38015003a12047cc81e1114656b4aa68675051a32bc481401da9f64ad4135809b04ee289c15c85450ec25c24325801d31820aec88381ab25210aeeaa6932907ca4c84146426ba5863e648f981e0802b0ea4a7d92b50a12149424290e91f662d044519889315e094cad691f32a9a6304166838b0cea19dc11d880926064b8400a8ffc84434a44c3f919e81ff1aaca7c825d266102262b287af0ace019413580890fae1f741d4822100aa14a40c7818b02f2075c53e80870482098c07f8d0d1e5254a418680b681ff2d543ee957d2b2203fc15f830d016e47cc1d5422184d602243ee83a90fae01942b38565031e05e40eb8f730442494c88381b5228d08862b287af0ace088407fc7d72afa11e492c87ff023e021c35283b721265d52044c26b00ca022415d85290a5a2e541d4817903ae29f4b3390f4811309ac2b387af0316046c1d480ff0fb65e2404442bb84d60aec5cad2b501131f6c1d180650f5e159487a8a710306022215dc0650ace1ebc2b283a90fc2063c0bc81d70f2e4ad4596907d1fb643d409095ad087211e404388a12eaa09040198213273a00ec9c193bb238649bc02680d327a238f2135d2b5172a1f5c1cc80650f5e1594135818301123434794833b2ad65e6cc57426b8aca1ebc0328399172a1f5c5e082bb0a5209ac19d42bb87320e5403282bb22312f060ca8c3f011245fa15dc5670aca0674aa7920f2c8a098c7ad90331a6e2c3c06c85251eba10e45e08e8d0576418a5e0c5ef03a2210c423882d115212b41fb9077245e44f414891c0972b0e641ca80650f5e15943f0879714e24ad453690f494e34b8c5969397034a14a482f4a6d83064b94bbf4a4b95020d22506caaf1a19277606990c4869f1df41a744cd87ee13324d8c5a913b9022e2da808a92ff14ec4d8491782862832485c6f1246d1a167a78684913f1c4474a48858dde375a432d3052b89217609d91e6906f09448d643578e1e0d5a40ccedb12fd1f9638394bc8e5f13e4a64443f882e10fa152c38905491c0e2e087e4899b034cad7442d8e0a62ca12bc7ed14e107b63f68a6c81171fb42664089a4b210b461f9231033901963d7856500ca4ad479386250eca1dcc3bc81ed0f7e04846869165097606544b9832f1d96639c71392211dc501962b2871f256a022402a852900ca0384856897315fe5e74045818f0732095c2bdd2910547451c0de925284af159402a80e112e6159c03092b52f3a121cad68aff0f5e139412085290ace0eac12b87d704c60a342328ded05460c34a9444659eb20a1c89242a3837a489c8388e53236d095e1d591f3265a53ec980954d04ae0a8a1d5d1fb226206f490e42a3ab5a47cc1f297810ce2082414685c11b450a367c882872399022e243808b04d73a3473681a51e5d02e6948919f034a451a032c0890a5a14a495a849d0f5e159c2b287bf0e3e48141968aff04d6063cb7481790732292c21c84270482139424d92c301461c0c9fc87152eaa49ac01983ab061a084c7a38065016f48ec84191471ca6472a032d5ad2a9a47cc5e0861f04de119405b80b90546019433b872f122e2174485828d0156208440e888510320d8c2bd44659fea3e6c7e08e531fd1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16c42d68d3088eb33146028b171b9a33f2234c4ff2569115e073849d1a1a115c262870f2d1a1ff42348b25168a19b437b841f2f76316a234c7fd1a1a16ec2a386f904e654544a2893d128e22cc960880d08ea0bc46cf837d08d2072c0b481bd0bea3682234c6f904e6367c1c084691052125e1b883a888eb304c61a8c43078e5b9a234c2730df20bc46cf837d0702058c1d4819d0fb630fa22bca1b198a30146698b171b9a1c3c4618cfc885313fc95a800907b107ce53f81f2881b07fc960941283e700240f98dad07b336a46838169065907cec0681f2865b36dc6268d071aea2d7c13982f10b5a4dcca8a41f38aca00246d48db7189a341c5638b5f0b4609cc37c8d9f07020ea425d8972820336dc6838d7516be16b4c0740bd8b5a168c6ab4009801202f438f83a129820cbc1df963f0db61894365862726ee30f46bc98e702b205fc0cc819502023c9c6f592cb08ea112c0f942b1856211d2175c0531fb90ac6214977e817b02f41968009072e0e9415884ff256a34348cf925305d614a40d4910685d7467c0d89290856300241cb83a5301a0ac429482eb07b2060c9cf43d9aade11e437f841307b229b4018974d03390bae0c3939e856300241d083a5072e4cb47768053056240dc1d596672c8a103450e856731850ac638f8009030e066c69b84270a5e055429684910562567c59c82eb01865f9427290d0865b0cb405e8009074a0e5c22b85290d05115e249852d063a061c95a8d0d11010cb600480bd084e0e9422b85290a4a1254196911888af002405e8427074a124c24b852d065a004a1f2c1a324a90eaec5e83ab2326178c94243ab8bc217bc8d1432d8dae1b24bf342278dd65b7447b40bd865a02f411381870e3e00241d283970ace0f94817871f082e1c7495a8163093a0b249728f6d123e0f8c24084f322ba533499897090c960884aa68705131d089e19680bd044e00241cb83a507560f9624286828757105c95a80eb25ba0b74b7a80ae865b02f4113871f0012105cac185292bfa0e5c1d28261af3a0f8a113c187017b02f40048397074a06fa05ec00902aa015420b8a1d017a0e5c1d28aff0a520674b2283e2817b00241cb83a5017a06fe69b8485063902f638f8009082e560c23183a1074a0e5c294815500aa28ec50e85770a5e1f841f184870ec65b7a00ac1bb1fb1002600a8009032602f40c38e6b1d16067c72440bd801202f4b78801503261c7c20b832f007e5c6436986db0a1214a4aab81992b5610e47658f331d16389c78180d51b1e3d040a18620817b00540c3871f002a002431389c50836638c5aa86250da6598c605819903363b8c75b8ea31cd6389cc748498801300540c98008806f51fc3fa400d801a00dc0da81b91f7900de7e981bf2139003680590e7036644e2004c015030e00540cd8015051a003420d80092c7a1c7c196977b0c6e18ec130970d02be0ea404086b302aa10e405e91191a6e00dc8c39331044e2622196c261001a002438f977b002a0a3437f97d084c30034004970d02be0ea438f841b01021acc0aa977b2916005485693310e2a1bfc22e96110c9a1d8c428826085773e9414d90a08567098ca0a4009802a061c004828d002909ae45283e8844f0ce415993c080130024006841b0ace089c1358055234d09ae0048227002a061c2b3806104c33f541f24227802a002422e871f001a106c78c8199030e115c23187d70fba098c12e8227057614b4294826b04c25bcc05242bb9d7239b47148ee51d4a37b424c4261acd202741354227801a1c7c004825d04c6005422e841b1e3206647a4818708c61f743df8f5b044e3cec69b8fc70a4a3fea113c07d0fba1ebc2428487090215143ba885107510026004800d08361c7c11386af04c214a4a6d4261802a066400687dd1eb6089c0cd8f5f030e002421c871f206634dc58791190a4a09844a9916f1ec644848c590ab04a25a4c1fb93d084c3106c2b38053010e34dc29286af0fae321401b918726621c5491283391035089e0068009002a066c03e82270a5214b424984270922567c38e93892d3d089e00a81872232003412e8263002a066c7af8187033200243ee8567206634dc2928227209645bc8909155318248ca113cd370b3a098c4b6825d048201f420d8c85044e11a4b4f802d01860adc01b8988844f3fe45878f5b213244f4286913a80131bfc00686a50fae159c20d80150012117432680610976021c02a8e0d015e50548c340bd9eb6254c8c99167209645bc7b19121216e38f4128804d104246ac41791830522285a004c01503361bfc00686a50c5a1f5c2b3841b084e11cc31f83d100120154294852d010e124424980bd0daa48a2004c015030e066c0cc800d0fba4464113904b22de3d8c8aa98c1001242da113c00d265a00540c3819b0fae159c20d8053010e489405e8c851a6e147c01b8053153a0e4a01bce6d033e392a006c261001a005438f84172916135422e84390aee055409c96a51e3214240c3832d1e76016c45183e500263eac7d882bb006e14941298401044d0cb62428d3684c300540c3819314e1003600a81930ace159400a83ab0a5a0cb427f81990e3e4b8c78c843908ba09848c08f63234a462c8c18fe7001a45a2130d2e300c209048c089531ec6412c8d291672316460c068800d0a1a20840a2916f015a0984c60462180a2) (ReplayFast.packedGroup 6 0xffc77d45eb8bd6493a54ecaed1b1e2a748b5502b80120172804c131026a00bc08295d4a00f1a6c6764c3d807600fc83a43218642476a525c7bd14952d669bb98e7187903fe07f8b9a85432c0c58a8ad905422d6279bcf371f1915063d789110a813ff62b0941c847f0404a0e4237847e08da731c6d127e125e638796fb0e9108fe4bc823e9c770fe41ff925c9baf197c9a84bfb9c76421c86d42af97f605241574bfba2da05148234391a2a60e44336453f8ec21d9c29f4917a4f641ec27d92608a570cbc7118e632c663c5a290c52b0a4121365fd8c32895b245c8378ffc800f12b49ba88b9009e0134003884d217240acabb90c095db052c6eb4add95be2b84576832915b93ff68b58fdd828a05248224567880612b49d48fdc8467189c11945658ace15940434ffb8d22474a34cc69926d53fd6131820c9fd3100c3314fdd8806156a6c1d5c104c61bfc6c14ee783fe1bd41474bed983a071c1948bec97f7305c5fd832917cd34e69798d3912621ae477346058c0a6052113c2cd044d3f56ab8866f25e53f4626f85bf1b353b3e3c48ece972b2e545994db38df636ca33bc05300b219da7e4c41b0add3f0e30f870927913f060fb96bc9f6f00cc1f84fb18f061e3c6164dd18f4e37427d2cb5121ad1d3e63e8d45065235fa302c3810c091a6e6d58329192913be3a784ee845b1eb434d822c9c0b1e0c3e3475b82a6568a3acc7a30eab136470244ef8eb21d543ad84ef0b0d381617887952a8d21ee177887a8a173814bc14311af220c442854fa38ee21f8a7ced325128e51227cdc67f181d10de21b84350a1e00d27ccc98d2e153e5e33a8b6a89ff1e3427f49238f4e0bd44914f93a64a251c47b4f8b8dc607d21aec6d306ba126a116c22d2ce91b5e36786d70e853e263b887e09d0f1d9c3b787e0906f5e9cc2b4527906e149c8d9824b23e9276e4ed91fa9af335e474391749f0b06dc88981c3211130965fc816918493dce76d8a4a9ebb091c12891d481db03b40638fe68a4f094c2934ea5865e0efc8c8410b821644fa691cea51a453d6605092de9e9b33442a78cc69a47342c2a88d229e6b3cd42a8854918593cd660a854f184139de73b911b22e206d485743cf879e3cd27a3cf4d22413cde7b185f11f153ae638e908d0c7226245e043cf879e3ae279ac3cf23311a86350869f010d0f961f291a2876b10441da4f2f80aa054c1b781349e0b465c0d1924c9e0744842f391489ddb024cb22822f00693bae06c825112512f06b088bc09af33a1c6bc42298ede1df411445eba49217ac9294a218b5a16bc51042a783de0a9c1404ee588020fd49384ed59daa068c8044ed5a26e06b47e84e879d0e3b5276cc2e32de93b56904909b036242423e9c7d90fa61dfa75cd1a30bca464a0dbc1b7037a429a752c54f0a92345a74ad1211fce06e48bb4d738e7235ca743c1a3033e439273bd4b91f45399e92a81a92215396e15683449c9f0e1c5e746c98d92456c8b94e4b88324792189c31319ed392686693ce9c531bc43c598649c1b1e3c17893429bdb41ac9204ddf89fa41fa6ebc141029a42926cfc03f007a45326c7c149027a43626bcd11f036a42ca6b9c73f144d0b0e13e871d0585347e906952d22be17ac8b04b6780fe2d9a672cb05070a2c5a60dd4bf02b5302e3c7878d1845257e3d8895e97a308d41a24bc1a11a0b025d3d197035244025cac2cd17692d269438b9a95af32241948d96953b04fc8574a7d94fa15442a48bbc94fb2ecc2a78ba687b31e343c5878f18350da637c83d886cf0da41b38086932f3c9c78f85ed1d1517862f0899694db62346a7854f0a9235da521ca173175178e2f18a42932f265c53685e70bd249ea4cbd195233617948c745e18bc2265a538c4cf0992021a536d2810be24a22521d19f2516179c9484a25a49e17b48bb4a17b16e46642f59192932f290c4cb91968bc7285c51245e18bbe178c2f0918c948717b42f7927c944f039404b4a25a34617b49464a178bbe178c8cc49f78d9e1b5c3a4498f865e0efc7518eb731ce641cb2844958e1e12e424a8a7e92a70e349c392cd31a60d121c1cba507063312495cfa10536414a461c6ff2e7922b6197844b088a377a41ac0e51069220687c910d0ca6432a414cf6d25ca040c964481ba11e3f0c0d391108eef1be413993428e671b248ad938a8d931b240d481a7200d1b2687181ad1f6d1a967de829b219519de387849a8c970564bf2463b8836105c3a5462188262b5a2fac32f08020fd47804545870e24e208bca43152a0f1c5124101a65a045c08045258742530228fcd0d1c82398c0cf8e82892b5b8424a450d80a601642494469a4ea56c48f54101a65a04020f9c70f19dd040608081f30aca159c172c3a5072e282402a80530d050b7e16f82e5010d040600485650ace07cc1d283970202174c00485650ace07cc1d2839702025f7c234410182020b8416e8a1d25ba3cdc02a831c8203341c6d498d102d2040227fc78f183107ce99681f288eb32e45858ce51b9a2fea214c387003d0f66378866c865b2e9497a8bd283e7151c0f9832d0e962c4433787dd14fe10a41d483810ffa11d427f83d9164a4bd433644298326047c4b443d9968e1be413989e91b3e1d74609880518850cb62148009065a058cad483d888af251439998a083e707cc21485670f5e1594234845689ff)) (q (ReplayFast.packedGroup 6 0x1494003405f8ad215ac3b6876501c60084bb44019832a4c6a003c01900160404003805f082e05642b740198016055c02f8417000e0404c55856f02aa006419783bf2636060c5a68a048033002c080800702ae62ac506801880bf00640ab800700160cbc1df846f020262ac506401982ae3c9a003c76d0eca001c00c87e1032a3b4c0c040198016001c0bf85dd0c4e18a40809359065e00fc3ee96231d26065446b8aff1c6a58b4c769927003239cc73d8e4d1ba638ac73883f501e90066b16832f007e4f3c1fa8e37033e3972003c00b0ad215ac2ee81570c4e18a40809359065e0efc3b686250eca001c02f87e11da617d475480191d4e3c9c71384fd14460cbc01f820502864f3a02fc00b000e055c36585690bba04043ee9623055e5014b1186010bba189c314935931c6633c75684b71d261b6c3bc85930c4e18a49ac832f0da60d743f4819d11ae59acbcd8f5b01de017c7088a531c5613f4570405f865e00fc9e781d107ea210c70e882d09fa5692003c0070eda1d943f08ed300be060c0c0405f82ae002c003876d0eca1f842b48101033a1de43bd886501b6017c797810c800f055c30a86d30d961d24005856b0bba04043ee962331c6633c313862926b23ab474985ab065e0efc01f82af08e659c40c18f5b115a13748bc8e7d1c56001a239c32f077e11bc01f819d016600a40988f5b09ba39f47088e4d236239ea157c61b1d063b747118e9f055e081400281d082af06640ab41018ac204020abc1570eda1d943f0800b08e6181c08087850336061c20b8607065e0efc36d87790ee61214a468c290b751e1630386250c4e2404c66447388e61db43b281570fc1166e0a181491c2911ce005859b030e11ca2cdc6d30c4a1b2c313963f04c61d24c66447382ae002c23986270c52166c080935901ee1e123b9c76d0ee615bcc55815514251e161978e8b1e223a8c7138e6b1dc609344b382908b3711cc005841b0eda1d942b585fb05d63a2c79681af1c1511ce0ab800b08361b4c36587491d262714239851f820215ba239c1570f0a002c31386290ac24d64756819b08e5055e0c3815683030cbc1df862520b1055e00581570c0e105c08083ca82af002c3ee8ed30c4e18a40ab810126b23aa40cd81811bc64fac239c32f007e3a2c7888e271cd637ac0a191aa8303002c3ee86d30d961d0c19786250c4e5bc47518f330c5e36ec496990c82af002c2b085fb1b7903de70180f71d59002ec70800b02ae5d6c2398a6900162bfca8e832f077e1b6c365859b08ee205c0ab81810eda1d943ef896f1a1a038410d4473801605fc0058181065e0efc36d86cb0b3611cc534881715fe147a534c1990015166e0ca800a8a573c8c2f68f1a8017166c295800b0302265c3b687650fbe3784365832f077e1b6c312818308ee045c5578d0d1e2e388c27d962332022caa2cdc1870a5714ac4cb8ed3125a002c69d81810eda1894313876503360e541d087df159651ac38f8a7f1d6e013c7658e8f11ae0cbc01f876d0ef21dec3b285bb0b3664441cd990f28c9288ec828dc91ac9235e1028e7301a2374a295c1810da624b41b58395322e226c5648e188017060419783bf1e0e235c23795610a56060c00588ad1a1e13dc27e8e208a57235c40b832f077e11bc0c087bf1a1a14aa46bc187074216acc7d8f070f7e1db43b287df2c2a09a44e298e3125a280c7698ea91c26235a2d5c2051cfa036473944cd865e18945118a39078e29a20c0c76d0eca1f8c0c0876d0c4a1b2c31387650fbe2b2c6f0940528d50e6e576832e83031db43b281810fc5065e19783bf1cfa374c4ce8e7b099a37d20c0ce7f032e060430c4197832e39fc2ee8ed31e0e189c3158aff002238b41b596171d5e39bc72a85ab073638bc0d4819f1cb138be71782431c6139be197803f10224f3c9da8e7d1c9a5aac6e941979cfe065c30c4e559cde090c7384dd99d46090c75b45ab865e00fc0e893cf10863a3c9da8dd91d7e16ac72a4e7f8bba41dc30c81850f7e177419796351e3d235e69d87bf065e00fc9ab93cf11ae39fc77493d49c270cbc7478ec131de384a749cebb31fe092c7494e2db12638b2701c0510096380a783c32f07fa0ffc7834de38eda1dcc02b80f731ba284a69dd6471a75002e3df832f1e2e3c24711800b1bc541de1978f1f07fe1efc1978f1f1e22389c0058dea9dd30cbc1df961e9c331efc1978ee91c3258cc72c4ebbb1fe3aea716ce7f028238b2757c04f009a38c274dceaf04863a6a747c24b048a3a3a83ac07100d613526afc903061e357a837c65314d541aec358f4ca0c7240c54a8673152d4166c8398e90cd9414e2e98332a08f01c403798a29ceb09741a54e359c6a39d409f8e2c9c6b04f40a48e34a07f1c44a3350378e1a363a818cf7b236e0a1c8fd4fcbaba2363a7dac9f730ad3b7e92485f1249d367e01f803d2372367c2f891ba8643014402690dd215617c487b43179f6a0c5c1904b67a33a3f2a35ac6ab16ce1ad450184191dbd3f5e29b814e846f29c473141ef8da207bc11b486f910e21bc16c45918fda16427aecf5d22950a6e14d91da9d2b3a540d681a31fa53f2e99b85da9f5b1c3c372847b0e91206e40d8fad1fae06cc8524fad8342067c7d64f479e8e450a7b5d1df1f96439a77dc21b1f8e11147b54375810602141ba4d8f8e96562c3a44aed87ea) (q (ReplayFast.packedGroup 6 0xd36003834c813f001c04f44dd800e4be2266c00725fd12ce00386e488e7001c3bf446f8df21bdc592446b8c3e1d7c4ea43e98e9e33521d6c3ad07d111561c488fc886b36ac2a58ce72bce36944a187150a2a232c3dd9517192910be1a8979087b7001c38e84930922030436f842f229d0ed636886d90e850e6e0168033086a244a1b0cda90b8a36521aec13722310d3e37d874685d715c434142458f06579c4a188e7128a23d43758ce7138610b48949791009e091425382ea86231e0caf3894311ce1c1433a831113850cbe3ce826a85d705347f442af8e0a36946c8975f1a790a36656991d038d09ae3829826847f2f741c38d0884232564af3410d9af204347c29209212107160d88f84802b005410881bd036207147df4211802a3b5488f81b91fc50056108823f002a444a11fc1a5035e3f12108ced522e908163b48fa283f733f497a8cd280330ff400c41ef87023a520f5cedb149507667fe823e836f20dc249419780a63bb20c0c5dd14d9055e0ee8712822f550c0f7410d834a06da076c0a701d9004609f801081ef170ca5240f58ede0d3a075c14d1fb9038e1ff8ee4814b11541da400387fa000a044c7a7115d01e60f58a3680bf11ac6ea4041870a0762008c24706c1003e1268e52800f001c020807100da00442bb804101d603d4008800f065e0efc0528121263605dc40b4041830203d45578011001e0cbc1df8d0d031e4c6a00cc44701a65a549db84b28023076c007c007065e0efc31286270c560064037805700b2411c0078dc91d122a9c1088e24801f0064003806d00de01c400786250c4e18ac0209063002217b41068577000e411c02c8057065e18943138e9d1d6218bc55340118032003c00380eb002214249cc40418032001c82380551c8a014c0d38e088023001c82380590bea01540088057009203d4197803f1c823acc77e8f23027a09241d6865304d6202200cc00f01ea001c19783bf0082006423784172c7a03d400c832f077e2d34020846f082e4c6c00780070aee05540c18a04808303d400780070c4e189402089971abd010602f80f5001e0cbc01f86250d96189c7918e891e36081429583ff09ee052c6ae8a41155e354468685a92b5a01e433180410b8a142478084891e5501e6312862b048207ec750405f81ea001c19783bf0c4a189c35591d9003303d4044800f80f2003c00c86d300b21b6c029860109350066003904700b201542ee94d301d60064265805f099a31142d880230042001c3128a5b14aa19cc524401981d6001c823805900ae0154197876d0da6055c1ed801901c6647c27b8eb11cbd00662fa8011065e00fc78d8e4500323c02075d4d3000e411c02c805700aa03d43138f231d663bf4b13906e80f34ec4007405f80b20154003904729a6133462280570c4e28b451481970a963ac2007c11701ee017c0c0800f0d961b4c3a280eb082e28243b6877b0c4e18ac0ac81552c7e01e4707810c801f03d419783bf0d9656d430086db0ef203d42c98007001d045e00386270c4a1aac365805f31b6501207bc0f70da61b2c3a1818101ea0cbc1df846f000e045c007c00f26ed03de02f800731b603da0cbc0070c4a189cb17400f800e1894071800f0b62169c694411781ea2aba02fc0f50c321304197818100be001c08b418181ea3c9a0abd4d3000e411c02c80550c4a189c5378aab156e18cc62240f5832603d2086c32f007e3a2c7998eb7131e08142cd840110964c7207ac0f5030e3a2c79681a51cd503d60c980f5030e0e5c7458e6b03463bc2075c0eb082e291207ac19902ae03d4086819b000e0604a58955282af03d4003810d083652c4c51410d8da61b2c086874502ad043600386d30c4a1b2c31386ab0e9211fc0cd819311ae001c31386250d5634ec36986cb0e92632413182411cf21c7c197803f07363ab476598e925ed03d60cc80f5032e378436593e30219065e0cc80f50d965014086c60702ad03d60cd8ea50da603d4003832f0c4a1b2c313819731b61d0c7998f111bd6003c223810c832f066c36980f50d9620f400386270c4a1aac3158213030103d60ed819901e9055e003832f077e588408bc0e326ed03de00386d30c4a1b2c31387490d5503d60cd85dd000e1b4c36581172c7e0e840ab8d3b1e0e001c19786250c4e3a64355840f0e3e26ac07b80f51cfa374c7748e5513b903d619783bf040a03d4734900f1ca1055e3a18b58822f066c312862b0426001c36986250d96189c3a486ab0301038e00386250c4e3164071410d988234d207ac0f51caa074442388a909663a6a07ac32f007e019c9e788bd096639f2071c0070c4a189c65f40a5a9a6016402a832f0c4a133408b8a212c4d017e27b8f1e803313dc5004007800e017c0ae8101003218346d740198eda1d9405280190fc1029602f8101000e106c82686031b79017ec7080198746001a005c6070519001e19783bf02ae038c00c80070eda1d949cd800b0202017c07181591f91017e00580e302b21db43b280070ad20bac02f817f0dba1b6c052884509e1038e003815700161db43b280e3268237849cd40e382ae002c08080e331560222071c76d0eca038c07a93a10fc103d6005800700be055c0ce856b0eda1d942b482eb0bba189c314810126b203dcb1f832f007e1f746f08615032e3ce4b38859b1cca383c6ec84dc81c7) (ReplayFast.packedGroup 6 0x17eca4b81871a6d135e4048d3686df18ec81b424586de011412285fb2f0e15842dc85b509ae20646ad44d786de01142fd8561048a5e1c2dc85b509ae3384662855719d9135e1b780450ad215ac12285fb2f0e0dac2fe85b90b6a135c37585b50b7217ecbc3859d0e8620a403a8b74905305a43c686eb070e007c8d08c1289af341cc688d751a82135c6d4474d84f2236a2feca1d3195097e0d5905e848b4d142da85b906de01142b085470b3a097c2fe8829048a0e143a64245848a17146a74829998a33842e2936728ba27223a6c78d05ea338c4f48b3c8bfb31ec6378c890aaf1e34a3d446ba4aa45dc0d590e6886b28fc5a4436f886a1a4c2ab828d086a1a4c2ab846b0c0e134c268836f0fcd155e21a86930d36181c235c5690ad61d320e2c769068d04366bc81c5021910d623585fb0ad615a42b0860714121d3433787d70fba1f441d48381162227dc073859d0b7216d421a8f5330e510d6b8a80e711c21ff41ec83690fee24f4960870f092250bc176855708ea616c21a455787b20da43fb893d25824cf40fd81690a1511ae34d98010aae0cd602285b5066a11ac6ad85b912b216f46698169106911ae57587fc866b16742dc85bd066a11bc6e7882919890cd62ce85b90b6a011434d846b066a0e2c42243358b7216d42fe846b0b3a2114c7982e3269a3ad40c38335273d21166768743986a10a45e4472f8df61a843a1469b808a1a6c0ab42d1a7ea0b440b48cc68d3713042e8944c82af1cbc2dc8c7b02ae35dc022869b0b3a308c1aa82ef18462ccc40c89d112c635aa397c0450d36055c2dc88453206107c37b884b0e5e317a425c32928c2338458b8c051b9a258c67e48459a861304425944c8d3716d40ab867da00e356a0fdc1fb19890e0e37b86f11a51055e2da859d02ae097e6ad8c95168a4fbc6764157808a612c02281570b7216742fe85bd05c61d2c353825f070224d41d4954f244a25ca12fc2451b9e33145928169301d0916669973904bd055e0228393048a055c30b42458b7216742fe824484bf334c4928b32848b0914b6b869307421d2a122c5bd08de091426d878d1b9e0e0c12f8ba488d71be437b8b1c886b2e7c5e18ad11b9a2db212fcc6f1a7a097c609442d9aae33a443e8329192109166698c7b176a39846114045848a102c2168245008a056c2da8d57268a21f41948ce8808b10b4122932d0b6a16e42ce934508d6256c37585d12b965144a7086170702127421a83e909b2213400f8045197111ae6ac8c711a8a0c44ae58d54886b2df45db867d172110b61228845085a102c0ad932d296e21f42dc843506523304a308cdc886b352c6678a891a2910b6122840b048a4cb442282450b72167421a842d28a21bac3c684db2b961a6c65b8c511176071c2358b8a885b10b4a2a884b8b7a373a216c5d12672572ca7086170f360e0424e878d09b61bac022807502d246844348b62808b071c2168b99008a317460182ef08d510d612288450b721674a2886eb0ba2572c30b849d086a2564428884b18f121462168c1d038e15145d7484b99a22a246a64845a68a091241ec79716724c6234dc78d00ea2f846718c08886b32d46038c611cc22e72122c5b5048a33b46d48d5b0b7234bc2ce883d0d3636ac21a8617093a10b461a8da5008e2f241c5929709020f8a21ac59d0b9a16f43c684351b0120f62da85b91a5e356c4228c950b3a20f2422c7b106d60a343f1866f0f2e4bd46d1483d8f1a61ec5a2425f85de3e6412f453d8f42540a146c36b0fcd091614685b50b7217742ce82450a7a350466286eb1053304c03ac1690f1a0bc43fb8075127a1b14a62453d8bba14f412242278e0e089a29ed5f30a7a34246838dcf271e16f42e28163034a06f4a268ce11a6e45dc24e833f085a4cc40e3453d8dee107c3c687b106d61f9c3f1866f0f2e14f467e872f82d201d229ec41f078e264cac085bd093a5132122cd1919a635d452b81690a7a54ac6bb943f1bee24f43ae95312582353c12294f11ae24cec5da453d8f620dac3f187970ff90a362dc828d1a3231bcc818cc50f1a21a467187a510523492146c59d051a306c6838d7509af05a429e8c4c851b1bdc20f828d09b61e346e785bd1bee1cbca1f428d99a631ecb9c883d0b7a1714a268d4f093a2114a958d770f420a34c3184d72bb521164a587fc907b0bd40b49498906f067c8b7472f82c606944a28d37233222cc6a4872f209520d61688d18905322642e68d3d098612f41f78973058911ae3d3846a903334646118d4f0f1e51ea40bc66f0cea619a022cc8719be2ef40228c2c901309dc05742db84a20b6c1b1428d885a0a323f4d7fd015d16460b492d4800f001c2c847d3800e56323c2c00716cd1dfe0038fac8ef7001c6c14521800e14823adc0070eb51de60038eb88ee7001c3e9476d800e35ca24ac00709291d960038a268ebf001c414474f800e20d2389c0072d15019600380648dcb001c42846dd800e364a320c0070c811b6e0039050812f001c04b46d3800e30fa365c0071301116e003845a8cc7001c4c44653800e206219bc007066d18ce00395288c5f001c542462b800e5bb2314c00726c9189e0038f148c4b001cab5461b800e59a2195c007065517d600396b48b57001cb034533800e14ca2cdc0072b4114ae00396128677001c19d4525800e563a278c0072b4d)))) (q (q (ReplayFast.packedGroup 6 0x5140c781931ee2486c2248e3d104220bc08a953726fe485c2098185a09a054e080857681f7031c7b840cf88322d52064c1db22ce00160e58005168243540d5921d090a4844064818513ba03ec90d929b019e07447b888470892605a07dc0050396061c58740cf800a072c0c18b0e81930fdc8764005800a032490e81a5226205fc82d9217243a179c0e581872436184c27c84fe8193001490b80cf22620c3c002921702a614d49058aff20b600ec06483f900a2277407d93ce8193035c0649211090a3ffa07dc1530a6214dc07d8ecd035a47dc7ae825521a6487cb30852b08e604acb4041ad81f63b34365891523aa090c12491af243e18f4afd40cf800a054c29a920b0a6e03ec0d081a31ffe47ec19881af019e2bfc82d40cf83423ffc90b81ad0be2033a0d6d21713ba06b406741afa3ee09047ae825521a607a481682b9067e487c32e960c835b035c01d98e482a706bc9088485000a485c0d7921105220ccc07d813102a6416c09b805b1ffe03240d081ad226247ec19f8f5d04260c3e2f6818724350a461fc847f2415084e01d89dd279d06be19980fb0262054c09b8005242e27742f88403042600b4019829100b63ffc0d691fb067e3d740d74291a42e100c2f880d702a647dc199905b007601ec040808313ba3b34061848d24164a5c0288291056a0d0c33181af04aa434c90f96610c7221a43584291a416014494b8293242e100c0408083061a47547ae8813121a216438f8225137e4ca48d789bd0d6618fc31c97a8842703ec098807b026e015410991fb034606b48988fff01365c0c13b98130069084e0029217080617c407d813102a60ccc09b89dd067e47547ae804f035f035c810905a81f7001490b805513ba072c018802901de03ec081905b226200ec0d081a31ffe47ec0c2848f090a1234908920b0be201440d79533052204d41a0833f04263d7430c80450e3e2432148d05b242e3b34041807b01860ae415b8f5d2cda26d4a7b421381f600c4766859b09fe22b4a7b87972d3e1f9a0d7d217080603ec82d80ef00623b3428485370b9a4f642cd830f29ee240c2b38797325100164ee81551402281400291fb23ee59c4b2f8529130a5964898802f020a03ec1a0833f0342416c7ae8fff00763b34242848d2422482c42b8831052246bc10682131c724c2a0c2c0d7019f12149084005940247ec5028155243a06bc0d28fff2262040c98995052aca0cfc57f81851ee2033c0024185830a4ad4bcd4005a0b63d7490e91f70076482c02889dd1d9217a40e893cf000a0fec1fa91af243e5bbc90345e9834a44c40d78fff0bd248441c597fc940b28048fd95332eca14a489881a5243928060d181b1226259c490e49dd829204f40a191f721aa416c07d971a87af025c37d83d6938b3d1483f49ab848e092491f47e584de0b343f249818e2a4cc42598b712781259e2e1937a874f1d0430c42658ac21ebc4c093b90ece52443f382650e961344269897284cb0e9c2b089810fce09943d793b90ece524414683730d3629644b343a78ac226043f383a7130235ba4cbcaff0ebe06724c7c6f713130f643fb49818b9a1a9c4c086a903aa1584c2549818ac2173443249638f4a258a4b7ca3514ba2a4c4c98ab28d17335c345934f0d524d840588a0a8d174d3c34e85b90d15259e3f383a70c311c6e38d87fe8eab1e9c3aa49638e120874bb9495b9fe60c6c7de494b93ea16622e7c5610b9e184a3e1c3270f86145a28cc71908da358428c492d805204da492c7a72269246e47f8bb2922717042d182f504f2246c3a885c10b4605a449392f1127a224c3fb93250d724db247ec59b2549235e99685d100ba22ba467c4c10ba21852457c69b0c2522b64818899861e13fa434d40b0e250a2e37c92af2e420a2a432c0552151125625c86fd085657e43e78495170a174c95144ff999613fc60c4851a65a017227fcd632e2656cc49e92c1300e2eac27f838f165652ec6138c7289ff0bc4b898d5102d213fc9a182731655212e3828f968b3f15242cf8818906b32dc604878f1a4a20d458d86f904e6102cb948c62906b349441a8c091a3a60043db838d1a4232dcb65893d267a4b0442297f51a3521162d18702906b318c604878f196e327458d482984f21e8c10e8cf490334c9440688cf2c3a53b42fb48098342406a3a1c78f18fe4ac2321c05d1689157e9588ef71f35155e17a8b62837706ec2ab855f034a3f8427c8fde8abf407427c90188aaf3f3c27c8fcc837706ec0d081af228213e48a241bbaece06ec88e84f922350f967cf81a120710cde26081c1066e4fb41edc55f0ac6282219bc4c1066e4fb40e043378c0e27dc2fd824530e6061c3218d36866b1e0caf542c19cc60b02157c1550c8615ccc39841b0dad07062ab81c130025e1c2fd80448383061c1228557066a011430385fb0b6a16e40e08d37262e190cba49061092507062ce895916461fdc49e933d12860e2c98585470b3a070408681550c865d24b8e8573252e00bc083841b041a1c7424886cf0c921e641ed83370f360ea416482af06c30f948a442af86c223044ac87fd1b7e0abc5a5931f0a02631c62083c70602370a19ac4c10e860cd430b47438aae09143038743262e17ec404966b09ad20263038743262e17ec69b81552e9215cc830863b072e00523a1d8f305c65a6c3a545578d36) (ReplayFast.packedGroup 6 0x47bc3db929d314e015c29d82c7053e1e0c55d899b295e27e229dc05900a61b8cc2b429fa19216f48f787b72dca629c163805723be4fd44ec898b043a29aa0dbc52f00b2015c029936130ae28d420e84310a1e1bdc54989a1036e2b343c198a500223bbc8ef829f128906de029805930ae10c49b0850d0b7a06dc337870f1b6625ba0bec0cd095e22dc9da81b32d7e44e40be8f7a8a6f0e1c4d045318b521642297c05300b21c3c1cb8e908a5716c427f452980b2014c677452380b2014c4dd451f804600849ff42c780ae014c38882c68a27016402b8ac10e2a533a273c6ff2f7912965378549149d12563b9989488f710c42c9817b309d097699987f484631bfc8e94175a2ee44e40d29254822f1ee438a933129f65e7c12e841b022e158c24a8b51010e502424880df13ed045e08b983502aa53ecb86871529f64cc412e8117306a055423d87d70462018490281748463124436f8632822f53ec08b81012e19045e29184e70eea4cc43dc87152f3e11ec03d815d022e124424986cf140e08c404f4117a22a1dd4a7d9331139e1294aff873b022e0ad62dd8d0d03c1045e30d82b5022d12963ba876729f64cc438a977d1d7a109c37f849b09660ad44c0449588f653ec20d933104ba1ee438a979f0ac2517c2b194f916a2021c24884932d8a1b3c05f897f2b6e1d9c326447ba9f64cc412e87b90e2a5e7ca90853b01f2139c2b18fa488e7039405944498d7a3d321fdc819128d0f36c3887f2875b1c24159439f85e2155a1a1c9492d950d0602980590a1a62b483a43318f4e0c3e2d18fd085671e9410e865a852337142df8ce884931e54bd842438e1a189a120c5c3257d08462e0892683bf313c10881df06fe30ca108c21116e6077c61995dd189d0846481824110fa077c6198c03048630442d78c4f042224f4960846d2fb6058c3db88f317e1090e0ef8c330b6e1464627424183be30cc627870d30022f545f88c2d04862dccb68824084874de445f424198060e1417a92f1111e4efcbed89d50f66311a0efcc4f180609045b9890f287a0e3c5f88c2d02d20e1409181df2271090662782410b8a4cb461642418482313c6018387122653ac5f84241980609e462789030482102c5f84241980605a49508893264a5eac6104233aebe16a47ce4213808a18420f9c0d51dad07a612882550e5906be76f9176835b0e6400641aba2ee4e1489c417591fa14bca4b413fb1161fc2092c0e7092a176a07cd33b046500fe23d87d31fd6120c2594011802200fc80040ed879a045201fc3a31fce004480080551f7a0e540d4900a8023015c02a8fbd12b600440d7803f03563e8201fc0551f7a00fc0c4817d1fce067c7e9403f9e8600e400880592026009c01f80ed01f20fec1fa9025202255b40d68fec81f306bc02b805512b63fcc1238fbd027e016cb2d403f835e004402b805512b63ef409f81751fa603e4092883b11124bac01f41af804a01bc0d7820d1fd900fe0da8005073e402a008c0551f7a0164809806d00e2142428885132036408c9ca801100aa3ef402c90130a22406c284805712b63fcc123813f00da01c40f988870ae61efc1b1401180aa3ef402c90130a22406c284982d03d2004402a835100ae009c3df87b1069654743b48fa10fc20c1401f8fed2ada4042008c1e9042601547de80592026144480d850900ae3fcc0f481f3110e00443df982c83e70164809901707ee015c02a895b129e3ef428990230a22406c7f98247027e016c42b93571fce180c4ef84a9094a27c40f989d2842701547de80592026144480d8509202e60b402c901307ee015402b8351068a3ef47f98247027e016c3df8011110e25341209356807f405c02a805706a20d147de805920263fcc123813f00b600fc1098011110e5ae4120c8570d0e0e7c7f3421380aa0d4402b834b035e0acc7f641af860a06ba0f4c059202601547de8511203601c403685090a264e5481141ad80ae01547de895b035a06bea8e8fa0835b0c140d5c83910b9064638792e6830b522c08092c482a31b5cc3940c9809e27ba002c00522ce032486a8151226206d40c84151800a05e48b341458c96040470f412f8a3e15da07dc40f1bae197c7db40c982f2062c82d80c9028a03ea064c0c901f70e8c8fb40e98ab219cc1d640c98316416c89880f3035648441a881851066222406483f3082e1064208921729ee487ca188ee10ab20c342849522819344c40c2882b114a06ac90880e902a20154064808701f6481c09789010a1214b44e0920a825f03ec903815100aa06ac90880e9010e44c40c2883311120d440c5905b01e6485ca7b83ff025e0c34a9185090ab250c45aa91d5062a06461cc91fa81f7054402a81ab242203a40439131030a20cc444818b20b606b490b80fb026a0c34097c00f1dc246bc131921e81f706b48988509242e054402a81ab242203a40438241030a20c442783510316416c079803b035e0a4429a920b00a24d5c07d921b09f21564a18826316aa46bc8ea800f060a5944186862d15d204ba07dc485032203ec7ff41afa42e032490e81af115a177c90d845d2b920f540188b7a835f1ebc3f18725058906b60a880550356484407480870192054c48041858316416c07981ab2422054406481150326486c9bf95370822061490b41ab8316416c0a880c902f244c407983a323ee)) (q (ReplayFast.packedGroup 6 0x146c1f68d0a8a3750f468c43ed9a324b5c68b878305661bac3cf8509071e514427f8d2307da339caf383351a26250c33787b31196239c36197f52a92146a1f6c59d1b1a3432159cd1907da344c2a88b9d0e12345429b98012b9a31846858389024632d417a82b3120a0f7c33785d1098205422a8c53728a2346229bc4ff196a14dc28f85bb1a1a34540b48d19228e60042a8857118c25f2c68545378a6e345468c85d72e2914de27f85371a32154668a870d30025b945ea943d18c20e0428f8b9d122632d229bc4ff1a2a342c2a18d231a3260046308123136e440c8cc8137026a578c2b8802900f636e48a180c310110fb629b8d14822f0fb4a7d869703aa045c29dc4c127d914de68c9801163234643d98c070a5e345c63091ef07020e5c65a8bcd30863442297cddd2d3224246888cb5180e1bc450f95b308ae2c62294c1dd0e96186417482e700b1148e139828a8a3f33246ad8c170a3e31c4c008d572d9624f496085232b722ca2291cc170a5233246ad851f18e260046ab96cb0f1e0e1c2918ba88a53356c28f840b18e1148e6ad92d71ab6250c47388cb1ab250f428dc4ff1a8a25dc3cf85c325e619bc33a85231aaa1b0c63883df0a35148e33786752ae2355228fccc9182e1e3c64e8b28822f17341f781168a272564c4e45118db21b44070809e8a1f0ba4135450dae9259ac27598468427168c3c18d388023004410944f5802222ba276c01111ad13560088996866f004419b41578022055a263c0110e5d12be00885fc87b700441ed404580220112252c0110d35070600881c0848b0044122439b80220e6a11bc011046d126e0088698892b00442b2446980221a82231c01114e10d9e0088366887f00443af42df80220b7a20ec01120a9075600881d4868300445a841dd80220772195c01112d1017e008805e85fb004476242c78022279a14fc011087d0a560088aac84d700445544257802224da118c0110c5d087e008868883db004454041e9802229ca0f2c01104ad06de00881ec82fb004453141218022131a045c0110115047e0088a5e81c7004452c40cd802228f2063c0111365021e0088a3a80e30044518406f80224d72036c011143901ae0088a0e80b3004450540578022247201ac01100690156008808680a700444b940398072440a024c9c5209500e685b85f121f9009e3c186eb0fee250c473894511ea4df430f87050cea270c673879d22525e4401381e90e56053420e9707120e214c14a81e5043d009e382867504d6579439540258dde1f92011d5df27950086387843109350046066811f0092004425c805900a626ec2dd80208023016402989bb265a1c6401098a7009201b40358023004e01bc03884d51e320d0421c845d0b7a62ac2768039004a22b48ff805500222ada012c7eb004600943d58e390f2e1ffc102832b05f9015601c98ab009201ac03884d50872016402b823123d222b40089508807362ac024806b00e2135421c805900ae01bc3578039153612948f48ab6807362ac0088a9714ca06dc54a40118dd6014c008805900ae015401c8a6b1472298444081b311fd00e602980110092127402c805519b600e406396bf1042038c5418a4d26d24afa071c05900ae01548f0888123d205f407186792dfd008602c80531376048401041b78ce205f2010c05900a626ec011802100aa05cc14e411f95460a7c52e811f036e29da08fca5d053e2a8c08f8a930b46015c037807108c60b1c55989b1146a4cc49b086ae858f2a8c08f8a930b460a7c231866f00b249d402b91eb0092127403682c725165c34289869d0caa2b1c37585c11bc90b1e551811f1526168c14f846314ba151c2a88865159a1a7456386eb058d118e02c80570cd611a4560429f939a2a8c08f8a930b46012424e806b00e21e3c14f84631582125426a8ac708ba579c375870514ba251448c88f5159a1cac3378230892b047c6a9804888c7016402b84630d1e5fca231caa30b46012424e806b00ae01c426a8ac708ba118c99895e71ff629dc4a381810b7e4e3214fcaa3023e2a4c2d18049093a01b402c805700a601bc55986f118b6251447a8941146a4d8456395e91582144c38a86b50cd1047e024829f097228d408f85d314ee16f4551849d14ba5f0471f42c78b7a014c0088049093a015488381a712d50a7e08f85d3009201ac03884d50b6e29dc5518a5d036f15242d698ab2515047e2188aa3009201ac038867709aa2974c068a773156259a024c049019a047c28681b70326047a0dbc05300aa147c88c40cd80aa014c0ed9119015e01b4035806f00e2172496e4049809201640298493036e0334036806b00ae014c02a806f00e21c642eb85d91bfa14a496e800d09ea0e5c1c78005058e128c41a89d3053e260a163c05700a6015453289df13220a7e09186a4836f01b4035805500de01c4508850d0e32175c2ec8dfd150e29bc96e95bb13e105f602c805700aa49e48f48511110103362e8850c81930b3400240498a5e012406490c90bae008c010817300a6015400640c99436014c02c98570a1e14da024c52f036e148c14f91ef0f6e1dbc3b887eb0e3e01b402c80570092014c02a801121ce49248ef9247019a0fdc0be84af20e222e401d813b0192207c92b8247092a489a14fd0c9253a5b940368071053e298454585d114f615d42a7924e853f) (q (ReplayFast.packedGroup 6 0x1ebca128b5304ca039c36e831d0ba604a420e84dc88470b8c1c98421872e0dac1d287b105ce0b8c17484210e6e09ac3a0873d0d4e1a4c4af940b025605540e2965326a24cbc28d8785218510861b587b105ce0b8c17493a50fce15440aa8101153e377480444119c721b3432244058b5a334a1f7c7ef18090fae8a49085247a003c8e6416b82da05aa043c087058e1f9a18bc3171ed50fa61c2838902250d3e5fd834e87af489c92787c524ad07163b081c4878b1a8c3f343c18f4e4eba1d8c38d0d590d66243853686af0564b8e434fa3ba2fec871831b24450c8e3d781010fc50c6623d8f0a859f01143094299948e556a133c71f1d79054e127860d02ba054a04bc6d9012d093e20b860d2099089612980d51a7d0646230841101ca06441eb92e680df099c03742018e3e01120f3c4172acd05b6b2a8f0e82d753542ca8f0b1a1a4942088cf551e86069c7b1406b80b2011403540dd802e037431681110b4e316c4a2893d274e218499e816d0b7a05aa0b6c4db0b06160436281e7077e30a4053816902da30120f3c4db0b021ae43168b470c62078e337934e82db3b9c58b416b8972109c37e83571142620a06ec0dd02da05ac07f8d0682d7079c0b581e302da0374a6b894510c207f695c826f0225079e2d3811083c7037458b416d82d6037408885a71a0e136c58b94d714a2250c337867f0ce234240e387ad0e2e55c43328c5f1ba20fbc670416b980a0376088801701ba313457782730dd218b45a385790b4e1fdc49e933d258253fc5ba871d02d226e43819887187616f40d881c30b72076c238911d2f3a42c206ec11109b618b45a3861d05e205ac5af98d7158a1bd413985a70fee29446c489d113d2018c4a28943078a0954424886110ea1f0418c986f01ba0c2a0b5c6e900ea044631687fc811f1084211880680c70bc4a09401780c6023c3c9862d0c3a1ff426d81e3146628bc5928cc50dea07fc17882730402093c95c986f051e094c0b681fd01560444410830b12aa215443b887302d64e9c96088490c6a56e41e0801703ce0c8c14c8224849f0bc40ff86f50f26217c430889710ea251431a830b09fa535a0b6c27305e207fc37a84db0f26207c410816d049e0a3c42f885b10ea25f496083072b721f0418c80dc850b0f0440342258ca20892127c1fd015505b613982f103fe1bd43c98955157205b4055420189b6101c20085a70a7d07f60468423069d078e31687fd011e373431687fd0b4a0f1c379841f00c6023c3c9897112ea1fdc9c7894512864e9c45988c11c8e1144b73845903fa023420280d327a5018e0318201011e331468c86e900eb169c03a40a98b8a1622031c24f1326171412785a5011e1e4c20f8063093a080438f84db100a151c4c985bd0152078cc3540a989b622d44c985a5100a1e4c20f806301a6128c20182cf11e24cf491588f9118a141422c83c7021e023447d8863093a16f41ac861d0ab6234446988a5276a02a40ff880f050a212417782f307d20fac1d8880714ea2afc4cf933b13fd0fa616788f10dd20fa2142c2cf0ab6236447886e90e3e1d5c4ab82850f520fa638296db050623ba142c54706a65b1c0f18aa0849f093c0474201811e08041f6824f8b52294459942018402023c2d38a511649080604782cf0b4a225c4a194d7059e22d4478933d2456169426d87931326201420f80630bca100c0699641104e22f4258408f8c5a304c611841f0b4a2d1c26d83e90bba08042de808f116a0b3c402806301a623c447c85470806127499e88c52456141422c9795106222a4258871f03c7076c008408f9846304c1f4808f128a61da047cc230de616941e3841f274e22cc723844d2a1a093c06984050a02023c142955f03c5140661183c70de622cca86841f0b4a113406985dd0c5a2d1c4e389cb0e42157422c88c111a9116626d85a5078e14140a385008403308c4999325128e61da0f1c1e3050a08021f4cc13184626c461d434f89b609cc178895506fa224444993a7264a4a9c27e8586862322b42e085c307d10b0634e834e85230a4466e422384d6131405f889f13e60b020f0c1630396068464281a32016525c24281ae8227044c5c981e10b5a2e320f0c56302262e4c0f08b9117362d942b28b8f0a9e088c4a188e71d9e62a45bb4223aa32158a0f0cb9b16ca15945c7856302262e4c3cf85bf0b462e341118b770b3e60044a3801b172d05f62e894e1072e5012089c1130ba22e6a089c565171e044c0be85c5172105f618885650ac61efc0ed980902fa16d43099803005e5d340aa81e10b2e11640ce41e1affa0782188cb8d0b6233e45c5411397362d940898b91062214662ce851886234f0c0e3861f16ca5e1c5bb82ef0ac60d542b28b8f02461e243cf8311172e43241c0832710f2248426c8b8c8227158c3c48565171e137c0898b8b0b524d2c46f8b9b2f0e4f0c5bb951b038d044e0898b9b0e1a43241cb867a822715945c784df0ac62e5c5cd978727862ddc08981c68acb4cb45cd456397322e6c9968b8f268a2e4c38c853917221eac3ff8b8d0b7e188c46480f7071a2dda2abd4350b5a5f4a07cc5bd01f23c2a2a8c7612d9d14fe3c894450a0109a629f847f135101de134807689bb176c29a985688931774224411b89ba046a29bc0e10dc90fb665a82b30dd60fb45ce9807180d146e0e0861887db) (ReplayFast.packedGroup 6 0x182043c019000a028407c80cb0bba039cb88871f06d60c343df80870fce2d4c354832b075203ac39d8735011214dc02d81b321a6025c23f8541067e2bfc095892b08c609ac01d90272b7e538c07d80c50c9e4c0a04bc01921a6016c39d800501ce00ac3c2847f0afa09ac09c8125012e56fc56a91f101f6596a0d9d88920020cfc14d40fb9c7649941fa927281d700145218ef5030e06640cd80eb06be3d1c7af888305b620b4c6097951389021e00c800501ce5c4438f836b061a1efc31d8101030a4134480856f010e085409c815902aa1b3c36886fd09ae5f2461e81b30a4a06ec07d848d1eba24ac352988901e2566a0ddc005135a5914b2982771ebe3fe47ae81bb226645bc0cf90de837740ccb2d82db22f240a40cf846483671d2c293847f090a3eccc4491191146060c7a08f3b2cb505c6686929082af11fca4682b4825310c4a4640f981425c4407c878f2e220da401587fd0b5a1fdc4a28861025233f458b80dd1b1209bc7738ced077e029c5474129ae220da42d6842881f30da401593a30ffa10a467e8b171b9a3312065d7110bba0064015836b0d261c2c6ee96d70e9660a474389af0a8e127423f948d01f2343409440a1ae220064015836b01961a4c38595d728065b5c4d787810dce151c05081570b5a16bc297415782261fdc4a28943274e23040ab8987175a115c567415782260bc45e98adb174a141c4e840cbae2200ac5e980a1022600ac5eb8adb03fe032c5df87a3176a018e30e878f05e21364424806281975c44015836b02021ff43f385ad0cde2942050c02b16e9027e60692f5186d02261b580870fce006404481d9058a04ac2be8a028113021cb888215003215f41b587e71222081400c83a901ce0a4c135809f0112613c1b5830d00563c2c050819907d502862f184ff002606ec57f83e5209102260bf818702c20cfc09380891eb23db4118408983d23e2ca464087ae22085400c836b0f62039c01582930c7604048de80cb00f604e40ac809f010e061c044930907e202841a5823900423db2050c0e705f20bec0f680a10461022607385db0f0a163c0b898c509e20be414040878526039c04f836b00320ea431d8101237a5c44186802b0e3e1efc00985db0f0a049473198c5012e0f7423f8df30b1613c419c8fb315aa3cec40d8fab1f8e022499583f51e7e4eb488b81b3010d04a61b4825c813f1c3c04f40cb803218ec2be80548113206c16d8faa810f0aec851402b80560cac01581dd253a0e7400c87e70c764cb4826402b8f5642fc2eb802b04ae032c04384750a3d021e06587ab217e16f4c008257011204a462b80870f164fd4629412981961eac85f85bd0112373c0ab92d7022604a43c59899128a4df411e87e702020b4211ec66f0d26372a044c0cb0056600445d802b0196055c5838257197a1e2c30e980118a24b5c08987ab217e16f45fa823d0fce151c0808088847b19bc3498c0f038e23c4463886a8113022441a4157872a4a72094c7ab217e16f412b8bff010e1e3c9fa8cd8819700acc00825725ae032c2ce81291a1a147c2e7878d0b6231945cf8d29106a4fec30e84d91246223a094c0cb00561c7c2d385a90565032e01587ab217e16f494e838130024b5c065816902524b4c229949b16f1032e065802b253a0e04c00825725ae0e0c0438c7d1af62edc17a878b2fb1032e01587ab217e16f494e83813002095c96b80cb0dee04a428f97a316fa007c5f341298dee107c29840cb81962de43a68c648197032c5d18b9f0f162492065c12304f20d3c46d83c11a8e34aa043c7ab0bb242fa015ca7f003300641cb929c80330b9c1d282e901ce10841d081570252006409287ce803300ac1d282e908420b9c1d0815705c6039c00c96eb010e1f9c0aa93630b56032c1cb8187063900660158129074a0ba421082e70742055c171801905ca143c74386d70fce0ed49568a9f082616ec6ee8909047a085404681f5018e0e5c1d3404f80a2013c8f143b7a0ce26ac8ed43a7874a04d49cf408d8ed23e2200cc39701060b9c1d382ab07ba0b8c21083a5005610d4094871f0336061c9228f7b02ea44e48bb9249011a078400c43a7841a4c9c01983d512110d3e1c488288133123c04c40978da2025a160c78914cd0ac620584ec82d71b0427740cb8dc2144205dc0cb0175000e0698002829f0b047e5409981be1b72032c641042900ae17482e3084204a40a7802b280e05ac07380650166553c3b6802d01324d64c2b4065a3b2118497e86fd01ce1c3c9a78db300ca0edc278402b9f724b6c015897b0165053e0b5814f074a04a4210819d02660e5c17482e3056209dc39942b1afaa05ac0a783a1074a04a4210819d02660e5c17482e702ae0b8c686817101861a0a0a7c39702d60e9417482e708420e840ab812905c6053c0ac8e1f0a1e021c54f8e870dae37740bf81952c9e166496d8d0d069e4384637416b874a0ba417384210742055c17187e70e82290c564869d0d4e1cf4135873702520e5c48880e702d6058404f857102da00520b5c39702fe0654158816a82af01640ab83a70fcd04a61d082e705d2125407383a50fce1cdc135873d0252060c0bf818702c24ad426a412988460b9c17484950fce1cf439b80e705c60e94094809f002904a61d2842305d2108417384952dae0b8c3f3982b0e7a1d041358737040a))))) (q (q (q (ReplayFast.packedGroup 6 0x9c15281df0486174426081b2804f021c0ef8243054a08741948bef00ba2f9404b8be90a96269c4d185d10e32572c9468bed0b8a009c28c884c812f152c2d6943519ce250c5f68719012d021e152821d03be2f7c5fc808718020b5444c832fa86a250c46580f685ab021c60081df04860a9402e821d17f2152c5ef89b70561021e1528bf905aa2ff404385c5199a2132043c1df05aa2ff45ef82a517f2048c10e97bf1192202c0ef8243043a188c71f884d010e2fd216acbdf054a2fe410e81df0a96090c2ee80f70b86150c4648623107e2132152c1df265a090a10ec1df048608743da929903be090c2ec821d83be2f8c3d08bf704861e0c60a81230152147c10e88ad0a863cd42e185d7220215c44fa984e843b1e0c5f18bf70f4202a428f8123070a0bd42e5945527862da45f682790e1208741d682a507be02d44dd42c5aa5e2b72121cc0517e60ca461142138f6e340a043c0870485078e58281e315f6076c1098b012b9a0704467421383c60e9c57d41e3960a4cb457b81e31602084c57c82c5286a2bd2162c5a3127a4cf4411816915e1095e2d185c30f061e7c2a783fb2bcd084e57b81e305aa2c020f1c1e315f20b1423d41e395ee16fc10981e315e5084ea0793f516061e2c12b866c83c72bdc23d81e304250b1657b854f0f3e1e0c3df871f0bba25744b0832f15e616bca518943128e175c473880d0f96170c2f985f7093e07345ae8543058a278a197c7eb0bae1f3a16ac5c300ba2bd42d694350a92251c2eb880d25124afc2db84a315e50246388826b05be1d12033c8e711ea4df437c827326861c143ce867510965b6ca7a832f2f221f1c74282d305aa0ebc048857f07f20534212806689bb166cba444d995ae338226ac0dd1885134e57e8cc4892b19bc34884950e591336607830080a30144026851c88cb055423244b98ba6552a258d24f24aa179c8bb436590de0d920f2c4310e3a079224ac7051b69121e2d188da88f700ac58142118b4605a42e08211127a579c3a8875329de160a23ad6791cea1ac2216c7ab0f6e10b2238c18b210908f611e97ed1bbe4992232d4970f621c4a230cef91eee48b222cd50506660672226c8171109010e226804322fa13e482041e9846207a213fc34f099a194c13f803488af076c5ec4453acd6184a228ccb316c23274684444d808613dc27e904488530c5c0ad41c38386399c8d141c3838606c485b44238fe61fd43a887530d76191c1be40a985ea0e1405443e187c221e429e40a989be4b1c05484df2621054e139815280471bac011442190fa2cbc58983291601004638f8010883b00242a1440d8cda03745a243fd88621f4a1facd69302a2cc2067c2bd23a2033c49a43698daa3152180cca7081a329c20e83f50bba14241f58ca313c2279463a854909b216b43c6802b194a150c3cf8f1d0cda0da447183351286251c46088e706022034c1085030f964afc2fb83fd028609546b3441d8b860fd664b83eb1946329c1fa802b19490fd61f58ca3194e1c3463a83f5191a570c3b78b1f18d216c41f58ca3194e1c34ae1876f163e31a437b85cb10060e041c78b8118ae007c5f543f587d6328c65387eb0b8a0fd43e7940f18d10fd62e88ca687d7329c4288ca707d60e3c5c08397000a0b3433643eb87d6325c653871f270e32841fa8ca50d5619d4947854f081b4cb464043f5a95a329a1f5cca7074f076c158413b82760e9a1f2c4a50c310f761318054876b13042ed43a7809a00ec798439d84d61d2a0d5c1ef03550e0e0d38fec840f081c3f3435f9e960c147b3434f85f260121a5c7bd2a4e0d2219cd035225e13ec896432d9bfa226c1ba431d8b6216a428f42dba20e467cc5781a91bb6494a162c39721910aee00c83a8856b037c95d429b808a186211ec23d2fd9081e0ee829b040d0ace02692148537134c268805280e316740ee8ec30b3a08e40ee8019309a01c41d4802b00ae09942b5870f04460e4a11cc1dd04ca0dcc1b8823901c65a6c103423d89f261d211cc37301c614a2118c6090489081e30c81e980ae12920ddc3570bea5d320d9c1db030b070430a41578572594a0a9c6f91c1902aec3780ab051d04961398e0c81f709cc2e0816925a621141be93250ea6251c47140f982d21704a8c80a1a5a624f499e8844813f176c94840978f66170c28a40878b66081a03cc4b92f9d015e0158079012e0e0402b808703ba2dd434580a12702027c60240a19292308c71f8c12813f53fcc1b8c34810f025c1c0805700f2021c0158c3a812f006404b863b06d60ea408081dd2099015e04b80190c760dac02b866f0e9660a4743809f0202054c2b780a102aa1c2c6ee89af0902055a075c2f1081a56e2050c079010e027c27f9711005633dc6c38dbf1b6a1d645e7409f80ae19bc00c8d6e80af025c00c80a1013e1a4c6f480570e95028604f8019012e18ec3498de91bba1d2c240818502a63fdc23f8fba813f025c03c80872e22040401580a1013e6422050c02b19ee00ac04fc68b0141025e1b587e70656027c04b40cb8b624bd44f4866c81430da40fd87fd065a0bc400f92a90b625ecc447409f84ca130428d409786d600643f3832b07520e0403c802b0cde021cb8884ff012e29fc04f40979b622d3c49f8cf6811324fc5b740798e2223841c5971100320dacc05832b00f21d2c14691d12f02) (ReplayFast.packedGroup 6 0x7f467e42a196ea2b6c0a88bd2852b2d1461a81511b450986bda81c684af1ec4ab88bd1268e502c24d4205a8225b2c62141518f1607fc2914025872e00940a894eb004a0e5c1d28500804b02f40128397270e0e841d282c905c650f438d890f040a1efc17584f3062e26147eb81350ae204dc041802f01de222c48f89eb07ae068c0ec420582b6212c64c884b1906175c12b8c8e804b02f41cb83a5004a0b8ca1e871b121e4b5c3cd890310fa40ac0ef96cb127a4cf4960820518ba21142eb8c92840b1e3c1758903094a0bbc18784850bae06bc1c28cea804b0e5c0128151adca600417483a505d63b64061892d273d00961cb93870592054443e80250e3237f41504151872e4e1c1d083a502a20404815820512a64b6c21442058f564e1c0aa8901201105b6341967103550546682883d0fcd02f61cb94e1017a0a540b683a502a259ac1024151872e0542102c1870bc507668939133207644e48928247062a63da0b6c16d017a0e5c1d281c32a0a025a0b6c397074a05b40aa81c282db22b41d0820512220e941cb80bd02da07642b881c283b30e843f383a5072e0aecb2e8797137a4d1c817416d874a0e5c1d082bb002a05b43d884f3068d05b61cb80bd309e0c4c7859254817b0e5c05e81d902a30e9404b40bd8a1e0e5c1d28151058e00240b680bd04c24a42163c3a5072e178c130c187012d054628783a1072e0e9417181510bc60f3c258853f086a0b94095834a82a3098417382e900320e5c1d2815102aa04320a8c2c7153e5c340a8453f899216ea14ac397074a070a130c397074a070c0ec82e700320e940c385e302aa0a541d541d98a1e0e5c1d28261074207644564537868a10a21b0c5a319d905b61b08da882bb076c0ae856f02f205b20b8c15b193e31ec2ab8c8882db076c2a1841b0a6e0e641d18193031e3a1c0b6965502e114de1cc81db0746150c82694d508363a1c0c9817902d914c60898bbb1762338c5e242f9880e0be2297c5db1e16417a203c999089611147a842259ebe121479d414b829603541298407044a61ac34645259aee1e345b086f904e64abc49e92c103be56e470681db0702058c0ef8075012e17246d543dd832607021e2c7e716a60f141ee451d840a106c046446ba116427c0d08fa68387070c2354519969e36c43028cf6806f1bdc2d780368a231744307450f8862182a04fcf0b013d141e2d685a30a3d14165218505030e3d1a282c3cf233206849874401a03617c480b425d8946097212ac1ff112e21d460792a71bf60c2c12a840121d5072609185c3039113b61458ad909da2c52280d02f0a0206ac98986828a0340bcb7a80df26a64e7a277c39700090a2e012828b0dde077cc038d0885172f74012c4ef10fe240c01287b70516077cb65893d267a4b0408988452fea2f1a145c4ed04de1c1c16684ef10fe240c0ef878f2e465b2c1458945128607dc47a88c1110a615433781df0f1e006c67d86ff2d22334432484a50b5a60ea276c04703bd009601284ed0dde1156c0381de804b13b4277887f1206317428089450e324c1c1f48455038e1ecc01245018dde1fe466844ef872e0e3400282cd09db2e1c08988ed193912966cb8cdf09da2ef413c84a502c613bc43e9801190e0bd466f8b3b1f621dda277ccdf0dd638340ef44ed99be243c27644a5894a13bc6bf8cdf29d6321c1c282f5321513be66f890310fe0e34276cc8709da2cea252c4a5177a337c1c385d72f5e167449c81de89db3ec464e44a5871e175c6d395e088f70e5c43f41858b7a0612234c9db165a06d49c143b987521f9c3f184190771109668f905709fd0fee8cf8d0124a50fe6bb0903c87bf1fa469b42eb85d606aa006c1ab2a4600321d7cf0522810cc62e0934a80d3107c2d48f9300d1006e00d8cc482fb0064b46401b875e600462883311976006c661817d0ba2572c43f945109821becb7d81c70702044c65e8b07016a09bc4eb43af99820cc41d38cba8663006c661932d106a0cc465c83af04ae33021d7c01b19864cb441a83311972168c3c1980118a22c1c7d793e111c50cc62eb801b19864cb441a854f0b861774a1d401b803600ac660401b875e32ec29c8cb90b462fd43c7801b265a53ac41a8c5111760cc21d7d34519890eb66d58ced0cfa30d417887830cde2a3454881d303ae076c6d08b450df256ccc038945128624f45e493a711ce303c9798da31b0211a46d4806726763692183c19b0326167461a8ced168a1e3c95882f104e61be44a189e91c1a21d41c083ad07520d4418381f7034663021d6c59d168a30d43c78ced05e227a437c82731c1a06640c982c90742148c0d1916f060a412a19bc1db066d04b60188029025a3dca1b0c5c11b6d0be687d89fd21dd05c6785817085ab4e8c2958d3081f7168c07d41718c4205c2162c1db07c90a9649e933d1286239c669878f061a0bbc1aa87a11d9e5d3c3c3854719c2076c5bf84a519da169c63b84db0d823a046cd81a50b0d090e11e84fe843b3f6480185f1200906ce38487a52e7506c66da8cf71b0e36c461d87a300c505d60ba81b1248613e483441b189f613dc83641759bda492a04bc17506c206c40de9120810f0be4bcc4027843a0b1410e8087054a077c1948be5004e22642d6879f134e268c3c18943128e2304473880d30424bcc3c3840104aa16b4c429512804f)) (q (ReplayFast.packedGroup 6 0xe340ad92d7003e16b43c6932d0a620f3400f85ad0f1a337467480f71192237440592d126dd026e996801f013616f414883290e320ec40ad409b822a056c1c69687022a056c3df801f0bba150c2d68109013603e42eb8d7c81371edc00f85ad01da026a084c11502b61edc3df801f0bba150c2d68cdd0256026e3cf85dd30d6232447489310ada17cc2fb974f023a069c24e81cb03520d4473b821d24960d2404d858d021104ae31185d719d1045600f85ad0652337407b88c901db202ca8c401f803e0452012c36b0f620e2c1d4802505ba0b8411a806b00b20ee200fc01f01da04ac216933882570dfc00f40ed81da04ac66e8075185504ae00f85a70f1a4d1420585d110fa056ca3089252e96006a08ac12b1b520454626412b9a0e313409582f118722d7a095c12b01da007c1c08c1b31a203d411782fc825733c400f40eda65a03b4626932d022b341c03ac16900ea0bc435d86b906fa2254ba240eda65a007c5bf8da8803f007c6db85391159007e6ce8cf30f1a007c6c280ed19c6326a076d4eb1b6d007e9968db6803302fc26196fa800f000c08a80070dfa0b8c17483a50006132c22b85b90c324c8c06186fd0e1e4d3cc2e95b509120ecc3479754800f0b8c00c8397074a000c43f800701da04acc2481510b7a54ac0b0801f003604fc676401f88de007c1f680751a5d007e09f83870a3e16c400f4161979204fc5d241518982185c157810c827f4fd46e78d4e8257000c08ac3db074a14ea076c397000621fc1d082e300320e940ef80ed07b60fbc1eb874127d903b600c81df0f060e5c001887f309230d407685c5185d03b661793f51825001e001818702fe001c1ed82e32cd65bd41cb83a50d05001e1cb800310fe0e8417182e7074a184c30c874101c613440b080070fda0ed47b692e50256247c1ea84351da20f5c70d817516ae3a5a003c003074a184c1d082e70c32038c0b084d10e721cfc3a0839710fe0b8c164862b087e171c003857104da423414082a7006607141ea96c301da0f5c08a8adb17a62ed45d28f6f07dd04561c38c05162e331467e8f6f0ff903b61718019072e077c11f8175236e23346b440e9944a0fea022c561008a24ea00bcd81002e362a06fc5610b9a0b3a069c71f195502f61c190bc8003034c2238000813b051c27d81151056229407683ff01d1023600183a880df10047f3406dabc65fe2033c79f0f4e31b2012c7b1038a0d1419188688007009405e8397074a000c036806719ee342403781ab030e10141fd406f962e1e0c957894510c20b240378d0709e6212c0e38715091a5c3a037c0df074a0b241718ed9090a030c0fe848f273e131c04e86fb02561e12033c0bd000601b4186802507420e5c1d282c92a56019c171806f011a2b6c1c38939021f2d3c2d68b32811b0bc417183a505921be40a88777300e2f4c0b181690df606ac5e487ed013101be2de8aef18760fbc5ba82730df24abc2919227090e04fc49e824d186a0bdc960959b272241c40b19053273d019e00180252a5602f403685bd0592019c0ef8aef189a30ec42592af1892250c49e87bb267a4b044228c350e2a273c61785151845019e00180252a56019c5af92af127a4b040374067800622b41d28397004a000c03680bd2a560bc4023989d128621d45618067127a4b0499e88e7059221140378b61168a212c2e98b5b1faa2cf2037c2f107420e5c1d282c90a461ddcadc816303464e7c8b7830515fe412a033d89d127a4b0499e8945128640bc5e78bdd133e2b6c42280670eee2f245eb8163139e4e7c0d5813101be4182036c003004a0e841cb83a5059201b4037810f0f0602348b7922719ca068c3428776811b1e0c0468cb103c61bacc4e82730a4624f45f98e0d060a4b040b195b9273e068c6a4904a821f54ac228408d8f060d5464e8aee80df01b41d0839705c610d491384352a5611440378aef193a2fca037c35503c650845c4406d9a12317c58b8c05054a4ac2001c025017a0e841cb83a505920aec0378d071432285458b8c050dd65b2c3c7894512864e9c43088f510ea01b4342808d264e33f495c81ff181e37ec71992a70d7e09c413a828922aa0c2c34081490e62000cac9810f0509023668386eb19ee0b247038797038e0c8c382919d05d61cc404c86ff09a501b6012806f180a0e941cb83a10576341cb65894510c20b24036902f058e07f2037c3a5072e0e8415d8025017a0b24102806d00de023434182ad0a6e0c5c1f581e302a22fca046c025074a0e5c1d082bb017a0814036806f1e420b244c290ff0fce19bc04681d902e2174c2b8417182e206aa0ecc5bd052a05a447f87fc82e31fb4a4187010131023628c8c3a80df081416487970646176c8ce82eb01320ab437386ff00de35242b8813708ca43fcb2a802f01de1f9c2ce891f0fea07644a288f5011a12546db408d85d612140d781e1070a05c2037d39f062e061c16d8c9f0b5e31ba036c025017a0e841cb83a50f6201b43cb83232cba46740b684dd1cb501b61cb83a105c2095c1d282bb00da26f43f3808d02aa57da036c2e1074a0e5c1d082bb00da1474aa895f70ffa13cc57f816d03561f9c0c3806f04790816164902f0a020b1c99382a1070e45dc8db98d704f20e1c1028945127a1c1c98392c126b60dea163c7b11c0e1e5c272895f064640220fecb17180a) (q (ReplayFast.packedGroup 6 0x62bca828218808b245c022907909fa497a022c4f909ee41ca00cc7ed0b9210c4bc785b519e261f43b3876f008a076c00c85c90385011636d84528033076c678876f267210c4c3e85b5003210b42e483f72e96600c309838b02aa022c110401983b6172417b81dd059e15ac17b84b703ba130c67887670ede0a7c066978f0862076c022966b097a0bf49a285c900a600641d4822907250bde0ed98328467324c252823318d90b96c3585ad0bed056e936815b12d50a2e14283690629088e111822f05bd045e20c82a4815317140b484df0f3e0bd40548123070a60f443c88c90f8501a603487b505ca01a408b943d05162c5208bc06905ee1704a1e811685ef01a4a1e828b1685045e37581690422246a034c2f700d22c5408b890310fe0e3c276411782d2168c0d4406985ee1294145806928a2240c4878c5d065e3342034c4a50b8a03ec0b4890300d20f9c1ee811707d90bde2528b4305160bdc4818351121e324a17bc2f716850d46197851e85ef514414542e5a672240a14ccbdd262a3422009c1db00250a46148828900a9004e2e8801284c7001c0b04013853213d4009815905ee0b9400383b50ae5004e13182f7053213d4a4b801327860b9443f800728aa59146f9930b0c0e0dba131c1870815084e1ea81db07aa172c00393c306a2084c17b826309ea0ed498581dd07fd0f562eb846d07be0f521fecba724990f7e24482e5115a125c1fe838f02f60f7c1e743fd8fd64a64003876f0b261b8c1e683fd0661125e24b838d0ae1125e1318bd4892b0adc13b448984c62f540158542890f448c8a8819f217511be8ab98c103c50d961288364880f25643fb44038a0e22b2153c5af0a550a663db82a6828f051c14c43198b7a244418c43f78b920b3c286931709ad0f8667b8c9f193a2d3a011c7050cea008a1acc0d101aa3d8a1a0d07d02c1096e4ed8160848f0a041ac41b38ec61dac3f141a98b82028447b413d98762d3c6c48db081af467c88381a924a5022e16a859d256a022cc8185b11a9e31ec6698d7702460e141f08c228117076c2ce84310b261dbc3b3807109ea15ac00c980906820e4c14f8496803310c438e96b7011600640299809019a13940d9404b80963cf47bf83f7091a096a025cf83027a3dfc2f780d7009606840d38f57080e15c4b3583332a660cfc7c08f4908c23da42018247279d04f60a4813d08c254cc203446592ca11940d3900d08964052232c40721f5037e0ed80de88c716f4ba540c98192044a1b4c47f02c1030601a80c106d1115e26681e280bf017c32c42e7800e09c418741178fd61744173805d0a21009638f8024803f045c00f4007800e007a19bc337003d084e109801e889f1c7c269442db092007a048c091003d0ff61fe801e859f1c7c16741098212007a038c071003d08e611c801e85770aec00f429b8e3e0a6a067c0cf003d0e761ce801e840f081c00f4429a07e007a03cc079003d015e02b801e805700ac00f40218042007a095c12b003d088e111801e80d71c7c035426584ca007a210cfb5003d102e467801e880b131c00f436f86de007a200d873003d08de11b801e87ff363c00f414f829e007a1fcc785003d0fbe38f8e4a87d71dfc00f43db92f2007a1ebcdb3003d0f56864801e82fb05f400f43cd93ee007a1dcc463003d0b7e16f801e876b18ec00f43b38e3e5ba21c3c71f21590e0e38f959c86ff1c7c85a437da3a2007a1bdd825003d0cae195801e86a32af400f434b8e3e2a621a4c71f089d0cc6c14801e85570aac00f4317b18a007a135c26b003d0c566ee801e861f19ec00f42f7ab9a007a175d801003d0ba65e6801e85cf1f3c00f40e381c6007a172d715003d0b8eb46801e85c31c7c97342dd9c86007a16dc71f28d90b46a02801e858f242400f42af94fe007a073c0e7003d0a9e85f801e854b1c7c35942a18d3e007a14ac69d003d0a4634b801e85131a5400f42858d26007a140c73b003d09e639a801e84eb1c4400f42718e1e007a131c70d003d095e37e801e849b1bec00f423f8d52007a117c6a7003d0876267801e840b131400f41e9897e007a0f0c71f0d550776260801e83b3132400f41b38e3e1c020bac749003d05c63a3801e82c31d2c00f415b8b5a147a0a8c3f922c101ee09a813700f6418209fc963131a06ca07cc5a301f1037e13280de808b0994022412d8b420cc2095c1090a5104563de812c821307740f440f78fda343207acdcf05a103b61318778813705245ae401f803e35d400f8ccf0136007c07a80f68137026c0b4893d258203b443f8381071a526c0ad40ed813604242d180ec8213026c0b48423127a4cf496088230a1621141c0887f2d22361207ad2b1165d026e07a801f10fa1e0c04d830d199e327421040f5821214e407a4109803e35d207bc01f183d03d600f851e8137007c28f809b02b503b600f84fe8137007cc548d74806f136ca65401f8136007c2d680ed189a15145ed80751b520bc43c681090702306c5af827311c6250c49e92c106fa058c0de81a3006e3504a4195a901ea365411a97b51b8d00de076827305e2007c2d6878d11c624f4960837d02c6250c04d854517b601d46d48dcd1b8200dcb6c8dc72f6a03da01bc01f0bba21f4c3580368213026c00f85ad01da0bc43c689e916bd03de9598d9481db341c04dc09b10fa14e404d887d295a) (ReplayFast.packedGroup 6 0x841238400802b00b4138800705c600ac3fe802d001e001c01580570726012c05582af00360a9c00a82b3009900560168057005602ac157801b054e1bdc14583b50ade056413882e301ce0e04aa784851be60584085866f09e20bb400a404d806600b400780070056015c1c9804b04e20b8c0558901042a0abc00d82a722f65f241da856f02b254ec09c92c50526039c10d90cf02de042c9a4822503e2519427883c3134a0e42025c27105c60abcbe483b500ae00ac01980ab0ade056448082152a7604e4149801b0f7e4cd40cd804b10363e547e38fab1e760d94128830505b211ac436804d105e207c1e195688097162c2ce828b04e20b8c157802b0036039c1c082b7090a198c0b086e70cde13c417687fd002b0f643fb92f50196250c1308cd8801f5d24082802d292e1ec4199966b02aa00cc0ae8057009615a4257800f07520d1c12c82b501a600542fd819c801f05740258059005a525c02b8397001e4b8c746833a80b35d240148155096e181c2398458801f525c0ae8155006600b40258569095e015cba480310f62003c2dc84592c8a02c4035822d09ca4d64baa8432801f00cc0168333292e015c1cb8059067e05740aa804b0ad212bcba48029005e00c4186966b003648d4007807d045a030c0599359092617ec6f94059828605246998e170675003e02c80c5041a17740e88843105a01c419d86cd0daa5ea41c18e6d034a068400780db091a379c78684471de5003e7008def001e37e2038c9ed165a0d040d2967320be13f42fd8fda8097525c19994eb005a015c019815d2e9204140838029005e1ec4b35815512024b14046856f00063fdc106833f07160fcc209841b082e104429785272a76030c9718b2d29061f347f88d33279e068400d84a3202d00b67f280710a8600642a3839700960174002802d08c60e043758959019a250c49e88e72582025c1c580ff172a2d2c5588c3525522f2204bc02708a23b3c0f195b918bd00b62a1801b005a5c14303860102aa0c74110402d8a864c5c0e0809700c20d5c0169234812f4d24059954f00525d2488c402d805a4b940598df28097150c0198071072e3f94985827103ba0b9c1da8573029e04e40ac81552f9207040ee8271072e0f7ca9d82e7003605842ee8615012e3bec210818312a20be4230899d0d8e3ea40d3846504a207cc7be90650095025eaa7806080e3150c43f8019262e4c2c019854702ba0bdc038811d02aa525cb358131066615cc18682fb005e106c0d5906103820ea404b820d055a5de42de8513068e07141db881512861e6c05b88cb0ffa2d2c2d385171b0101c63418019273e4b9413b871d273e0ea40c181c3030e0aa43008061082648d492c89b480c311e410340338066057cb4d806100665a6c131803301c6057c1d1841703ce15bc30080710171038e019815f074603dc090841703ce15bc071860100e20db40998220824300ccb4d826281ef00cc0af969b00c35c141314033806601842a183a303810186019823106d61f6c3ea815f0066079c1d1969b00c216ec3f6875b07424b8c9c1825f266a4e5a030c15f0066079c02e969b0b6e0e84297403381ee00cc09083cb0826105c030412186e20dac3ed87d502be0e8cb4d82d50ad2048430a80b124b211e40dd819d021618944fd40f782be15cc2099705006601861d0825a8067057c019857308265c1400d90e10746150cb4d837500c20e5ca99838b1fb627b4b2284452369018600d90e107461854aa7816c8067057c1d183710066105c030856f0c020e541f1403387420dc41b587db0faa0bd400d969b1fb603dc16a8569056227b4be4923500660f6c366820d2df90f6ea29909285635a6c1d192e3089611149ce80db202e3c4c3ad81a7270503deb4d84ff079603dc20986d305610bd600d85dd258a0e1c221425b88f25a6c1d192e3072a060c12d81a316590b562b48052856343c41a04207a1c2006a0e4c4e109be15620bec2712a9e60e41ed4145845e15a410340fbae8602a6053976c814317740ce81450bc500de62f8cd3006e071a033cf03228501462e081690b460284211401b80a2076c00d82b10025006e609801b003234bc03a83ec80a3014400d8067164a304c13980a90dd634c4b658e0d127a058c96095b907da06f40d1948107ed02a6698817d1a5d019e00d806718261e3c02b8c6f164a0b54c3d406785aa006c6a18c13164a34c43c187f3128e203449e92c105e252144f481a3037a0b941f6405180360f740b4932d106a171426f83ff00560bac033840b01f6168c9b888df119601440f185c5003605a42d1937111ca210446f88cb277e03ec00382f5070a02a40e489c92a020014515854d0135102e48180a918cd0ffe0be88ad25ae2e840238c0c82fb05a40be83ec87bb4cb40948d27106a0f74a758c65065e0fb21eec129003600ac1758d2d18ca1e0c64e8b1c82fb1bac6b6412b83ba0582084c27102f902ae0ee826504e2076c084812b058a08e42b583dc811f1ae4047881d01550fde959883487bf05d40b0824d2b810f76111839287ab3e3414391c686df1feca564171800e05c21b4c47909ce5a7a1afc77b03e904a61af85d702510d7e2eb88b086a313fc25183ec85fb170418342f7800e0ea211cc239057505b60b6829a859f0d7c7bc429f9fb60582114c94b223103364ac87f08117)))) (q (q (ReplayFast.packedGroup 6 0xbac283928b24a611241c2804b046500b60068007055e006c37b932d042600ac17580130b76150c2838381071e009c9458449262a29f2006c3a7005a0034017827b120500be0068898805b0034456800d008600fc05a94ad25ae0dbc6fe8381072a13fc0168ae7161a018403a85d5167d00b681594ad072a1f9c33792d7009a1e5c051878109fe0e0403597f710ce202c3fb85a702520102006c043007e003438c932d005a121407083b1005e0e3c13b807b1a6d00be38c8043007e00b424283b108fa00e4996902b001a20043b7948d00d200bcbce831100960ff2017c31100960eba016d32d0e3240ac021803f001a011401695892d0e17840c3810d00f604dc09a8031005e020c04083f1047633fc37182be805b011401c932d0e3240ac021800d005a01241969387121e290c16d806d030e4e5a024c045001a0232016d02b001a00b40c38a42805b010c006803f0072175c0348045265a40ac01694eb00f500b60168e76808b00e4996902b008600fc006838d071e290c03d964509da06640c390332fd23cdcc3580491e8e128c0a34039a65a1c648158043007e00343f587bf0f5652b496b827b29d65f6c1ca9645090a1234245807b0fce3d7c0028a431dea0c8401c8a9d23e616ec3bd8199030e09444b6843900923d1c0cf9185260604ec03e82cf1dd6410a021c47b000500fe006803f10fe023434181ab2d22312a01fd32d007e0e3c1c683950702003402e87e7000a13b402186750e4e01143338217220a0e3c1c683811286016408982cd03c621ec56f4059927a4b044a193bf071e0e341c0805903c621eca598ae280b30b34139839f06ed01160e380fd059a09cc3c197291705010e4518571287100fe1d3803f115a40ac01f838f071a0e54006932d008660ac0f08045026a44640c381831486016408b820b1fe9011604180810549010e9968719071e00fc00284ed071a0e5400687b327865f6c021888d2c1a3d7423f8505148601bc2aa8553033602ec79b4043805e3db41ae403fa65a00fa020c06b1b32607c618403f872a01343eb879716a61e041c7838d070200343f5803f0306066c0ca84ad0a72010438c83a704f616f402d813700623fbcb4f953b00521d3c52187cd09fe01ac043905d008601141668c8b186229e41a99201279d021e07a801b069a290c27f806b0b4e0b34212405b9f5647cc10d40418a720e540268797071e0e341c081e30cda187402d8395009a1e5c336861d071a078c3c08087161201045934087801a169c10c403f874e00fa02dc51f166a2c2c568875515c900fe02d8395009a1e5c05187d7071e0e341c0800d007e13fc030806b059a3eac57f8137033a00c42ce969f1312054419c894503424c1cbfb403f80b60e5402687970cde0e3c1c6800d00e2167413d803f00fa0c045288005059a2d8a03ec395009a1e041c7987b019100fe0cc859d072a01343eb87970cde0e3c1c6800d0fd619b4a319119026a04dc0178fef111a00fca208ef51e8e126402440719be62bfc88c405b8f565f6c02d406b822602245e540619f0e078c5738b3715a61d54586405b872a01343eb879716a605fc006838d0ae2506c0c3838f25ca3db4b4f888d074e090c02cd7dd011617b4237404d8f560c8c02e87e2809722b44bb80f9089100361cc804b074a076ca5685d70bb201a402e819302f253ac006806d090a22b402685eb220606d48a1404d83b622b42018977089205a40d4404b87325382016c89920d625dc1088a7c801f00b40ae804d0096003c88c404b801e012c0ae804d1a6d012e0ae803300320234001804d00961fb402e848b091e121400793970fa21f5c36980590b6e006c002903309460d443c683e107163d9202cc7ed2caa37cc3be84eb09d2024cb22954f006a0ae415b835e809b006496289010066012c0ae966b009a09dc218871d011a000c0bf8183030e125415c862900b20894242848d1ff2016c8b1938325c60d0414f80f1007649bc72485ad21e5016e1c1863700c10166a46811f0efa3a1c0fa86392b8101360ae80332cd605bcba68f5b0032240402587bf0006060c0c3804d061a1ec40358f3b000a62bcc44811100b209441b1882500b501ae043820c80b70a9c056404d803200cc0ae800303063cec046966b02de5d347ad92c51202012c02e8393009a001402d98891146044412887290e3a46d45e083872f4a10e402c866d0d0224a202cc111000a0a1c05e98c0809b017400c803302ba05bc001808d07260134b35804b0fda13c408580ae809b1c740f8404b8032150a016c15d005a190c02e8ced04e630d4178851f0dd630e4706838102c6003c9cf402d8af200b402e803300421bac2a380dd1816012c6708c0519a6286450a8cfd0b8a54c49fa85a71c0e0f9c3fb81c702ce05944a28943127a218446097b5267a140c179929f06061b14047404b82d2012c6178c230b8a0f9a025c16918160bc4a428075111e1ff46a78e072a625dd46b8402195de2c5c03a8b32803b0054019805d001e24049628f0b09ae13bc91e80af221634dc12882b902fe3db4bcd91ed210a0834077831b003a566a00ac02d0f7e00cc1388007055e0b8c1da805700560e4c0558293120215bc10a813902b2005478585db0b7634348cd90812432472491c80d5060a0d9200ac033005a039c2188015291a13a474382852d3a) (q (ReplayFast.packedGroup 6 0x972020c959000a0d642de80870156031407580ff0abe0b4c0308041008e067c29e80b30716623c1d4842f038d011e017904b0bf217dc1729096808307bc0d184851d1a4b8c07698c0807716743758407128e203449e933d0b7a010400d84a325f617cc01d8130808316742db81310b0a23fc36280491c1a013201dc5d3021500c600480410ba600bc28380090082174c2848031084e00bc7948003083a001401d84b5090a120c80f8067008e0864c57817f25ca10fc11e86d11369019e1cc817924a606e48a3403ba51610e49418a430952062c0c781790746420c7c78409228e48ec01d8e3d24ea09441e440479e5210e4521847f090a120c93a8219315e229c21f845f24cd010600780412516042c0174041801202f4018842700820e94b6a8399031e05e4a4181ad09d212141b48468808300c4004800f005e290c00184b50976121402083a90d060d9c0364041801e00240178a43090a00c405e919d090601040238163070216b43758959009232a4026404780e206aa020c003000a00bc5218191032a060c233823d036e04f2018c0090082011c01880bd086200bc00d84a32506099c24296d3011605dc14e4047808200bc00d84a3001214242e980312506039417083ef08fe12141c39267252649d49458047315e0864081809502e5011e0bb8189228e420c079809c808300bc00d84a30dda00242de80410396075c1d28005008e142401892831e4a3e3c2fc847f090a0d2c1bf80d111d649d480f929324ce094c39184411382241c455829705060b5a023c041074a00140eb802f0036128c004800f017a10c4b6a803125063e3c9459107090a0ecc1a58141203e0fcc949825301750106018802f0036128c00492831f1e099c020848504310106017919f039a002424283fb203e62bc1cb9765262659c4002923b07164a2c12884ed0aa602ea018c2a70035002601880470012019c0e5804080cf057c01740318012011c0b397af2292019c0188d3715fe0672018c4391f220e9400280d12d26208441781d3252200c4946953708e1019e9488f91005e006c251844b250a49a405081d706fd0026023802f00ce03c4023802f0b7603dc004813308ba0664255413383260f3a07bc0f10b76011c0b3802f001210e47c8928d030e452407b9285079e051c0c6908481ef452421c850908ba49a445392770902408c0d08193234503c6a728047005e019e007810b2519011e033819300ce00bc2e180f71b5a003c02380f130a103de01785c30b82024407b813329f6023c33a85072525019e017815f005e170c0a481870332539420e839b00ce011c1e7955d034a538a0b3c18f005e066c0afc5e30012003a0aec5ad00910086003805706e60e740b096a303ae290a006c00d004105660068c0a806f003401b410f801a043a0a8c00d0531053e00683188293003417e4143801a113a09ec00d172904ee00681fc802f003400b4139801a149209bc00d06c1027e006809e826700341d64131801a0c1a094c00d09a9049600684d88243003420640dd801a037208bc00d0869044600681fa821b00341fc40ff801a03fa085c00d030104260068ce4820f00343424105801a2c8207ec00d0ff903e60068f4e81ef003465740f1801a6232077c00d12e103ae0068b1681c7003463d40e1801a2fca06dc00d072503560068ce081a7003461740c9801a2f72062c00d1a1102f600685da817300345ba40b5801a3222059c00d18bd02b60068cec8157003450c40a3801a285204bc00d1869024e0068bc8812300346c0408f801a3692046c00d192902260068c48810f00346024083801a2bba03ec00d16c101ee0068ada80df00345a2406b801a2cf2034c00d16b5018e006897480c3003467e405d801a2f4a02dc00d1b4501660068c42809b0034611404b801a2cca024c00d19a5011e0068d4e808b00345da404384ae09d416f8091043a05d2020c179234500c668686210aed00be0068cf709fe00340178041006218b426a402f808200bc6184041801a00bc03a8da0805f00340178c9f001a01146c384ff0062011c02481ff00821e9c031402f805e0114007800309fe012c27f80410062011c178804d28264b04c11800d008200c41789413258201143168b4f008606c45e78dcd290a0e0438b801b02c63ad40db404b806218b41078047009a012c714404d806207fc024404b80620f1c00d85b70f2201040258c5b238a250c27d88753036011a025c4f709fa413c57f817f0316121a024c00d169d011e0068c3a808b0034018862d09fe011c022859d0b6e006c1e3813c808f01040238043008101160228041006222b402b86e906d61ebc271838b022a0d3c21b859902c600345a781251875011e0068e4e808b0034020831309fe010e0068031187603ac5a74041801a33da018c00d187600340188da119ee01d427f403facba0c8c0074031801a00c467b8c3b115a015c01f8047179d00fe0068c3b001a00c445680571b625b646da8cf7169e09cc37582f12d9638344a1816309fe0924bbb4031806222b201cc2ef06aa1e8443a93bf05820c241938203064900c6104800d18762d3c0848cf7006256e49c0834280630034189402f80ae22b2016c8712a1500ae2d797ff2945004e3ae94e8801b0034009802d005622b2016c02d001a004c1098007055e16ec015932d0a86) (ReplayFast.packedGroup 6 0x8c375800900060dacb2e828d12221e5c33780fd001a004497a890b00360efc2db948302fe08f2006c023012601bc05680971be2016a001c0030032008c004802503a6075c1d28005022e036c07f800d0746625c0c783c5206201ea012c02f004a078c025832f29ca01aa012c02f004600b408b8027004900b601180da804f00bc2db801b0946167437584b100aa4cd49598066804b178c52180db090a03a2001c023012601bc166802500060012012c08d0046024c1c4806f059a09bc00481db048a184c14d809705de04fc04787ad004a024405681230782120c23f94a6804b037c00440238012008c06f8025005e0134011802f006a006c25186eb004a34343fa893d258201444b581cf039a251c40685f3267a250c43a894511660d2428480090f7e009c0558087015a1e3c09688711b9e1d740e4802d03f20c2a013c02f006a006c25186eb004a34343fa893d258201444b593d7004d01462e0806f012e02b402c81bd290900d60178025006a0136075805100dd00d60128035015a013406e8060809b00bc3758025026e1fd44a180ad010e1c74001800900461ebc3cb86ff25d20c7c01b836b071604541a780c104fd00d6011802f004a00243d786eb04e6014404b878f2d96383464e894502c602349d3836b071604541a7933b011e195c02d879725d2230c02f8034804f014404b4025a9ca008e026801900461bac01280830f1e1fdc4a180eb05e201ac004806f09be5dd403480272db20482013c06b01d624940f1402580ba008c02681db0012091400786130536009c25e85bd0986006c02981b3004a019c036815927ea61ec046406d810e4e4c056406781aa034c05a878f30f5008e0268019009a009c011405d8032013601786eb0012003c033806d0946006c02687f5128624f446092c102b201d43f685b700ba520c0f287670ede13a438e86d10dfe1f7c1b4845b01fa065411e405d8b6e058c0c1805d08f2139c1df982101f901d6017800f017a04cc04f404d805e01b4251801b005e16b42ce810f0a0e057402680fd02a61bfc0b181e480db019c007802f00da285c01786eb00e9019e01786eb093a01b4033801b0b5e01d602a87f5127a4b0403580d501a60174adc93d7037a25aa02ac7f5128e203449e92c10b86090402a896a80db003c01786eb0012072c0bc83a3032624440a7965502b5019e24e800f005e1bac033800f005e16dc2f1802f02b2627449e92c10b6e10ac0368003090a01d41c0838b045262bc083816306f2057203ac5b7085606fc36482c30cc2060c06385ad08ee0f4407e406d893a00bc001800900da1fb42db8bb902b20dac3d8838b069e627408f893d128e1214960880d0e3a198415e81b7067a058c2c78e3900ba090407e406d893a003c01786eb00cf02f408285e30b3a1fd44b5893d128e4b04406805504820354048816900bb01ac06a948501a5016605695b900dd0156025804927ae013201cc05906020184730805c8063013402480e31cc20112013c00f03b612dc28d4023863a006a006c083059a02e2004c00d004e0034083800900722564c4e8943127a239c960803100aa02ccb8f8ecf0092152c011403191ce03ac08481e3065200c202ad4bb04e653a400c808c808f021c07094bb0105008e40b8124802705440ef400d8dd6003400980c508aa0322009c783001a0024c4e894511ea008c00d801900ce51ec00980eb0226113406a4013883e16a4c4e893d258225140b494ff02d6004c03d86bf307d008e3c1989d127a4b044a28861001a1bac0048019008e19fc00886ff0046019c02a804d008a601c0244067801a1bac04b8093300e02b202ac5b9007603ac089826f01f5011e004800d00321e0cc4e893d2582008c5b58707022602e402280750125008e006813d01fe008c01dc07529fe02e2011c06f059a024a008c05d00b2601c030400d801200e43c18293001a006cc4e8945128624f49be88e72582011c00880ef00c6020c01d80690f3a19d4011884b2f22381425384a1029a0d6c77f403b80324cc4037947b00d5004600d8783313a25149be893d2582011c008803b00aa09cc00980192ae219bc99880910bfe147a009c169002637da02ac019266202b4a3d80d48023006c3c1989d128a4df449e92c1008e250c473838b061a076c2ee861f0f3a1c1433a802310965e44702849d05920b4c2a38011057a08042de954f00aa00642e680f501590156253983f087610f47b093d726a9011e10b82352f2e01a401dc089038e52140b48019011d0036004803912b262744a293a7001a00ec04380eb1f36018201dc009007200344ac989d128a4e9c00c812101fa00ec020c129012d00ee7cd807500b500e609c80c4801b00244ac86ff071662744a188cb0b72076c00c871d084e12dc9af956f26460f441e980a7016207b41b38039001e00442de803b2df201041a28347023a1dac3cd84b3013209b413e821f024e003428f97bf012100361b3989d127a4b0499e894311ce232c4a2886107161bac006828f03ee4bbc33787c9008e0124a7e804c808f1adcbd597bf05fe3092020c22b032e015409381188077395c7ba92a2807316e42e6933f03d614b44ca4031ae4a1e2401c4009801200c400181930336061c0cc859d0b7a00bc37588f71286251c9df88e7101a00ec0208169026216dc2e9801b0216))) (q (ReplayFast.packedGroup 6 0x3b3c22b400b800600043c7801903ba09c425285cd063a1e644c78491128a14849d382ed1bfe032c1fa40058006001c0024009800600040a281d504890016001800103ba09c418782d1079a0004001824d0032005c0008003049a1b3400c81dd04e209942e6801f0f7a1e640be96fb0922103c4a886b12cf2020408d800505f65e6c0048345066e37ca004c003000207742e6852d289900160008003081e1ef4132824d0d9a14cc23a40018006002c003802f04e20abc00d85af0002072c0e981d7000a0024006800f093a036424f8161080a19bc3369463154a00f41258947101a17dc03e80630aaa4bda007c02b00f900360018007055e006c2d780108013000c000802f000e0abc00d85af0022000c00480010396001c157801b0dee00bc2d78271001625ac006849d07d2003a004c003000e001400081d703a6072c157801b0dee00bc2d7827100160a4c0048013003a008424e80d9093e0584202866f0522071c05587a5018a028c030833528c6155463540218056031200ec5c10b8602b46d680d48027000c0178007055e006c2d7800103961bdc138800f093a25ac008c39902f2064c151400f8006001c1d1818b02f2064c1ef917b016d00260018007000a075c0e982710746062c1cc817903262564067923b0af63274128848507be02da000c00300020e541c08007055e006c37b802f001600241c5800d01d6020c98a807a801b000c00382af00361bdc2d789590fee251c406893d25824cf44a188e7001a2114adc8013012e003ca7280d2801b000c00282af00361bdc2d789590fee251c406893d25824cf44a188e702260b2c0098087001e0354a728059001a1d74096400f80064bcc2e1854f0cde17cc24e8160801b000c04380ab04de1bdc2d787f7127a4b0499e8943128a01640288dcf1d8e05947e18255038e0ba403040098006001c00283810dee00bc2d7800b12b21fdc4a193bf00121bdc01785af12b21fdc49e92c11286239c9df8875001a02cc07c89e8801b000c4ac8c9d008e031405580a3020e14f4b8f82c103fe0d547678743029645ba004c38112b2078c04180eb00fa14f46548355106d0006001800707520004004820506ce0abc00d802f0b5e00340c3947901ad0036001800707520004004820506ce09c400581bf2b2a01dca3b831700520afc06181aa8013000c00383a904e2002c01781750d9a09340048a43079e061c9cf87990d95002600180070002002ca3983a88003000c0f48007076a00bc00081af1486061c7a3819b02c21054157801b03463aaa000c003000e09c40f4817502c2103c4d6802f076a290c0cd8199051210540048085042a0fcc03f82af00360e542568ef502ae000c003800504a23d7c6cf804f1d563cdc04d8811138a0a1c1ea91c3276a227400091be8017002c1ca8003001600341b88057000e008c214800306e6001c05f805303d20e72006c00b0746000c017800b06e60dc400680210772006c2d78057001e045c929400f872a002a006c00300160dc41b980e7000e003412b85b7077208dc1f581610fba009a006c003001a002c1b9805701ce16ec00787dd0fb218cc25c400f800600342dd800700160584198860b266a12141ca81aa801b000c003800d0b76003c1988025291a000c003800b06e6003402b81350021003e001800700160dcc019800d00ae04d4135800f00234cd41ca939e801f000c0178205079d003600182ae8017004400e80030022001c00781d303ae0cac0bd800d073a1f9c005824e801f000c13a801100ae001c15d82af0b76539400a87e7001e088a00ec1930006015c06d82ba8023000c0178011003a0cac2f1822f025e05541d582bb01ce091c057401d8fce040400180110fce001c1988e870b260584127801d057500460018007051600443f381010006001c00881610fce093c15d800300290046001805701ce00bc1958011005a11fcb4e8a43125e0eec278402d80060044195802f02020c8c29a826914850046001832b0576039c01780110202150452182790502121401694e5087d00b6001802f1486039c0038071055e1d92008c00306560aec14a8057005a000c14080bd021a036c2188015002201e413e81e5077a031a016c00306560aec01780151485009e001802f079e178c1dc85ba804b5b240198e868047000c0038285062a0584240837c801f000c040800f156a19bc1b980230036015c0e982bb020e0f6407e81110702032a011c00306f50046001802f0bc6290c05e82810b1e0792007c00301ce09c415582c707ae0294032400d800609d412b804303b20b72004c003049a09c40f482a102e1000e00680fd000600241b5801080070034024800d0006008c375800f0b3a168c2d4802f00361bfc09e80450096038c0548072801f003401186eb0061003600180230f1a169c0078025001a03e408b89e8801b003c004800301ba169c3c680230dd600343fb8039010e250c7038036801b003c006802f03b6002412280030b4e008c1d0839501fe045c8fc4025801e000c2d380230dd601ec04181e31cc203aa007c00300120dac06e800f00c200463cb803e801f000c2d3878d0dd61fdc49e92c1004600ea006d435127a4b040018023007603ac0ac989d128a23d44308023001203fc0ae81130276089c40788850f2e3f040a140038012000c080800e8007) (q (ReplayFast.packedGroup 2 0x16c000878f03b614240c293f4801700040ed800b0c0a0482005d2f50a3e16a452880ea800b0004001800500160026173801a800b000c000800503ba09940a2823f001207541f280150471002e00080030dee00140ee866f000e0b140ed82d1079a151cb5186cd049a0bdc1c080cd001625144a193a711ce) (ReplayFast.packedGroup 1 0x8007000a000c00c82d1049a0102003c003000d00160018001000a001c09540058002000c00480010006001400c81dd0cde001c168824d0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35741 : (runProg 6 (evenMask 217) (s35741,get4 s35741 0) p35741).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1.H1 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z726 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4131 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4215 := (m.poolC true [22, 41] [2] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [1] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6048 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6060 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 63] [48] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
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
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h62 h63 h64 h78 h94 h96 h103 h106 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u96 (R u94 (R u78 Z1529 78) 94) 96)
  have u90 := (R u96 (R u94 (R u78 Z1538 78) 94) 96)
  have u86 := (R u96 (R u94 (R u78 Z1540 78) 94) 96)
  have u126 := (R u96 (R u94 (R u78 Z1542 78) 94) 96)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have good : Claims4 f s35741 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3260 u128 128),(R (R Z6991 u64 64) u128 128),(R u1 Z4 1)⟩,⟨Z885,(R Z4374 u93 93),Z7662,Z885⟩,⟨(R u4 Z1834 4),(R (R Z5336 u90 90) u93 93),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2485,Z6060,Z2485,Z2485⟩⟩,⟨⟨(R u68 Z171 68),Z3581,Z7167,(R u68 Z171 68)⟩,⟨(R (R Z1070 u86 86) u93 93),Z4630,Z7837,(R (R Z1070 u86 86) u93 93)⟩,⟨(R u103 Z2010 103),Z5475,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2678,Z6333,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z422 65),Z3787,Z7284,(R u65 Z422 65)⟩,⟨Z1291,(R Z5098 u86 86),Z1291,Z1291⟩,⟨Z2157,(R Z5578 u93 93),Z2157,Z2157⟩,⟨(R (R Z2805 u86 86) u126 126),Z6646,(R (R Z2805 u86 86) u126 126),(R (R Z2805 u86 86) u126 126)⟩⟩,⟨⟨(R u78 Z685 78),Z4206,Z7466,(R u78 Z685 78)⟩,⟨Z1553,Z5216,Z1553,Z1553⟩,⟨(R Z2316 u61 61),(R Z5795 u63 63),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z2946,Z6858,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3375,Z7034,(R u65 Z24 65)⟩,⟨Z940,(R Z4476 u106 106),Z7697,Z940⟩,⟨(R u53 Z1888 53),(R (R Z5379 u90 90) u106 106),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6150,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u65 Z218 65),Z3637,Z7189,(R u65 Z218 65)⟩,⟨Z1151,(R Z4671 u63 63),Z1151,Z1151⟩,⟨Z2042,Z5494,Z2042,Z2042⟩,⟨Z2705,Z6394,Z2705,Z2705⟩⟩,⟨⟨(R u15 Z506 15),Z3835,(R (R Z7306 u64 64) u128 128),(R u15 Z506 15)⟩,⟨Z1358,(R Z5132 u86 86),Z1358,Z1358⟩,⟨Z2217,Z5676,Z2217,Z2217⟩,⟨Z2865,(R (R Z6688 u64 64) u128 128),Z2865,Z2865⟩⟩,⟨⟨(R u15 Z707 15),(R Z4252 u63 63),Z7486,(R u15 Z707 15)⟩,⟨(R u96 (R u94 Z1643 94) 96),Z5251,(R u96 (R u94 Z1643 94) 96),(R u96 (R u94 Z1643 94) 96)⟩,⟨Z2350,(R Z5822 u63 63),Z2350,Z2350⟩,⟨(R u57 Z3003 57),(R (R Z6900 u64 64) u128 128),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3467,Z7074,(R u68 (R u65 Z62 65) 68)⟩,⟨Z970,(R Z4563 u106 106),Z7771,Z970⟩,⟨Z1931,(R Z5405 u90 90),Z1931,Z1931⟩,⟨Z2605,Z6218,Z2605,Z2605⟩⟩,⟨⟨(R u103 Z323 103),Z3710,Z7216,(R u103 Z323 103)⟩,⟨Z1178,(R Z4708 u63 63),Z1178,Z1178⟩,⟨(R u103 Z2064 103),(R Z5528 u93 93),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u53 Z2731 53),Z6474,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z555 4),Z3875,Z7389,(R u4 Z555 4)⟩,⟨Z1386,(R Z5166 u86 86),Z1386,Z1386⟩,⟨Z2239,(R Z5704 u63 63),Z2239,Z2239⟩,⟨Z2904,Z6725,Z2904,Z2904⟩⟩,⟨⟨(R u15 Z723 15),(R Z4298 u90 90),(R (R Z7551 u64 64) u128 128),(R u15 Z723 15)⟩,⟨Z1720,Z5285,Z1720,Z1720⟩,⟨(R u15 Z2405 15),(R Z5859 u63 63),(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨Z3061,Z6920,Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3531,Z7123,(R u4 Z153 4)⟩,⟨(R u68 Z1010 68),Z4592,Z7804,(R u68 Z1010 68)⟩,⟨Z1963,(R Z5444 u106 106),Z1963,Z1963⟩,⟨Z2658,Z6274,Z2658,Z2658⟩⟩,⟨⟨(R u68 Z367 68),Z3738,Z7260,(R u68 Z367 68)⟩,⟨(R u96 Z1216 96),(R (R (R Z5078 u86 86) u90 90) u106 106),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u57 Z2102 57),(R (R Z5558 u63 63) u93 93),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u117 Z2750 117),(R (R Z6529 u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z595,(R Z4131 u86 86),Z7429,Z595⟩,⟨Z1418,(R (R Z5191 u63 63) u86 86),Z1418,Z1418⟩,⟨Z2274,(R Z5771 u106 106),Z2274,Z2274⟩,⟨(R u121 Z2930 121),Z6789,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u1 Z814 1),Z4345,(R (R Z7611 u64 64) u128 128),(R u1 Z814 1)⟩,⟨Z1773,(R Z5315 u90 90),Z1773,Z1773⟩,⟨Z2456,Z6010,Z2456,Z2456⟩,⟨(R Z3100 u128 128),Z6942,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3321,Z7006,(R u1 Z11 1)⟩,⟨Z890,(R Z4394 u93 93),Z7671,Z890⟩,⟨(R u68 Z1848 68),(R Z5354 u90 90),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2493,Z6094,Z2493,Z2493⟩⟩,⟨⟨Z175,Z3586,Z7173,Z175⟩,⟨(R Z1097 u30 30),Z4638,Z7843,(R Z1097 u30 30)⟩,⟨(R u103 Z2014 103),(R Z5480 u63 63),(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨Z2684,Z6342,Z2684,Z2684⟩⟩,⟨⟨(R u65 Z430 65),Z3801,Z7290,(R u65 Z430 65)⟩,⟨(R Z1311 u30 30),(R (R (R Z5105 u86 86) u93 93) u106 106),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2189,(R (R Z5585 u63 63) u93 93),Z2189,Z2189⟩,⟨(R u53 Z2819 53),Z6658,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u78 Z689 78),Z4218,Z7472,(R u78 Z689 78)⟩,⟨(R u15 Z1570 15),(R Z5221 u63 63),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R Z2321 u61 61),Z5802,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R u57 Z2950 57),(R (R Z6868 u64 64) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3382,Z7038,(R u65 Z28 65)⟩,⟨Z945,Z4496,Z7706,Z945⟩,⟨(R u117 Z1903 117),(R Z5385 u90 90),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6168 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R Z249 u14 14),Z3645,Z7194,(R Z249 u14 14)⟩,⟨Z1158,Z4678,Z1158,Z1158⟩,⟨Z2050,Z5499,Z2050,Z2050⟩,⟨Z2710,Z6406,Z2710,Z2710⟩⟩,⟨⟨Z523,Z3841,Z7332,Z523⟩,⟨Z1367,(R (R Z5149 u86 86) u106 106),Z1367,Z1367⟩,⟨Z2222,Z5681,Z2222,Z2222⟩,⟨Z2878,(R (R Z6700 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u15 Z711 15),(R (R Z4258 u90 90) u93 93),Z7501,(R u15 Z711 15)⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5269 u106 106),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R u62 Z2356 62),(R Z5834 u63 63),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨(R Z3024 u63 63),Z6904,(R Z3024 u63 63),(R Z3024 u63 63)⟩⟩⟩,⟨⟨⟨Z88,Z3477,Z7079,Z88⟩,⟨(R u4 Z980 4),(R Z4568 u106 106),(R (R Z7786 u64 64) u128 128),(R u4 Z980 4)⟩,⟨Z1939,(R (R Z5411 u63 63) u90 90),Z1939,Z1939⟩,⟨Z2609,(R (R Z6230 u64 64) u128 128),Z2609,Z2609⟩⟩,⟨⟨(R u4 Z339 4),Z3718,Z7225,(R u4 Z339 4)⟩,⟨Z1182,(R Z4726 u63 63),Z1182,Z1182⟩,⟨Z2068,(R (R Z5543 u93 93) u106 106),Z2068,Z2068⟩,⟨(R u117 Z2737 117),(R (R Z6489 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z563 4),Z3879,(R (R Z7396 u64 64) u128 128),(R u4 Z563 4)⟩,⟨Z1390,(R Z5173 u86 86),Z1390,Z1390⟩,⟨Z2243,(R Z5756 u106 106),Z2243,Z2243⟩,⟨(R Z2909 u128 128),Z6740,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4310 u63 63) u90 90),Z7561,(R u15 Z728 15)⟩,⟨Z1734,(R Z5291 u63 63),Z1734,Z1734⟩,⟨(R u103 Z2429 103),(R Z5867 u63 63),(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨(R Z3074 u64 64),Z6925,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3539,Z7137,(R u68 Z159 68)⟩,⟨(R u68 Z1016 68),Z4600,(R (R Z7816 u64 64) u128 128),(R u68 Z1016 68)⟩,⟨Z1967,Z5448,Z1967,Z1967⟩,⟨Z2662,Z6286,Z2662,Z2662⟩⟩,⟨⟨(R u68 Z378 68),Z3759,Z7265,(R u68 Z378 68)⟩,⟨(R u96 Z1228 96),(R (R Z5083 u86 86) u90 90),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u121 Z2126 121),(R Z5562 u93 93),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u53 Z2754 53),Z6582,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u15 Z615 15),(R Z4161 u86 86),Z7438,(R u15 Z615 15)⟩,⟨(R u96 Z1426 96),(R (R Z5198 u90 90) u106 106),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2285,(R Z5776 u106 106),Z2285,Z2285⟩,⟨(R u121 Z2934 121),Z6810,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z840 65),Z4352,(R (R Z7626 u64 64) u128 128),(R u65 Z840 65)⟩,⟨Z1789,(R Z5320 u90 90),Z1789,Z1789⟩,⟨Z2463,Z6022,Z2463,Z2463⟩,⟨(R Z3104 u128 128),Z6947,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3351,(R (R Z7015 u64 64) u128 128),(R u1 Z15 1)⟩,⟨(R Z914 u90 90),(R Z4408 u93 93),(R (R Z7677 u64 64) u128 128),(R Z914 u90 90)⟩,⟨(R u68 Z1857 68),(R Z5360 u90 90),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2502,Z6110,Z2502,Z2502⟩⟩,⟨⟨(R u1 Z193 1),Z3594,Z7179,(R u1 Z193 1)⟩,⟨(R Z1102 u30 30),(R Z4647 u63 63),(R (R Z7850 u64 64) u128 128),(R Z1102 u30 30)⟩,⟨(R u103 Z2024 103),Z5484,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2694,Z6354,Z2694,Z2694⟩⟩,⟨⟨Z456,Z3809,Z7296,Z456⟩,⟨Z1343,(R (R Z5110 u86 86) u93 93),Z1343,Z1343⟩,⟨Z2198,(R Z5666 u106 106),Z2198,Z2198⟩,⟨(R u117 Z2836 117),(R (R Z6670 u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u78 Z693 78),Z4228,Z7476,(R u78 Z693 78)⟩,⟨Z1597,(R Z5227 u93 93),Z1597,Z1597⟩,⟨Z2336,(R Z5810 u63 63),Z2336,Z2336⟩,⟨(R u57 Z2954 57),(R (R Z6882 u64 64) u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3417,(R (R Z7052 u64 64) u128 128),(R u65 Z32 65)⟩,⟨Z956,(R Z4510 u63 63),Z7719,Z956⟩,⟨(R u117 (R u103 Z1911 103) 117),(R Z5390 u90 90),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨Z2581,Z6182,Z2581,Z2581⟩⟩,⟨⟨(R u78 Z269 78),Z3670,Z7198,(R u78 Z269 78)⟩,⟨Z1165,(R Z4690 u63 63),Z1165,Z1165⟩,⟨(R Z2055 u39 39),(R Z5505 u63 63),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2716,Z6430,Z2716,Z2716⟩⟩,⟨⟨(R Z541 u79 79),Z3859,(R (R Z7342 u64 64) u128 128),(R Z541 u79 79)⟩,⟨Z1373,(R (R Z5154 u86 86) u106 106),Z1373,Z1373⟩,⟨Z2228,(R Z5692 u63 63),Z2228,Z2228⟩,⟨(R Z2883 u64 64),(R (R Z6709 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u15 Z715 15),(R (R Z4274 u90 90) u106 106),Z7518,(R u15 Z715 15)⟩,⟨Z1680,(R Z5273 u106 106),Z1680,Z1680⟩,⟨(R u62 Z2365 62),(R Z5842 u63 63),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨(R u121 Z3029 121),Z6909,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3495,Z7091,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z987 4),(R Z4578 u106 106),Z7791,(R u4 Z987 4)⟩,⟨Z1949,(R Z5419 u93 93),Z1949,Z1949⟩,⟨Z2622,Z6238,Z2622,Z2622⟩⟩,⟨⟨(R u4 Z346 4),Z3725,Z7235,(R u4 Z346 4)⟩,⟨Z1192,(R Z5065 u86 86),Z1192,Z1192⟩,⟨Z2073,(R (R Z5548 u93 93) u106 106),Z2073,Z2073⟩,⟨(R u117 Z2741 117),Z6500,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z577 68),(R Z3935 u106 106),Z7406,(R u68 Z577 68)⟩,⟨Z1394,(R Z5178 u86 86),Z1394,Z1394⟩,⟨Z2254,(R Z5761 u106 106),Z2254,Z2254⟩,⟨(R u57 Z2917 57),Z6758,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4322,Z7567,(R (R Z784 u14 14) u32 32)⟩,⟨Z1744,Z5298,Z1744,Z1744⟩,⟨(R u103 Z2435 103),Z5966,(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨Z3086,Z6929,Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3550,(R (R Z7144 u64 64) u128 128),(R u68 Z163 68)⟩,⟨(R u53 Z1030 53),Z4610,Z7825,(R u53 Z1030 53)⟩,⟨Z1972,(R Z5465 u106 106),Z1972,Z1972⟩,⟨Z2667,Z6298,Z2667,Z2667⟩⟩,⟨⟨(R u1 Z389 1),Z3775,Z7270,(R u1 Z389 1)⟩,⟨(R u57 Z1242 57),(R (R Z5088 u86 86) u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2141,(R Z5567 u93 93),Z2141,Z2141⟩,⟨(R u62 (R u53 Z2758 53) 62),(R (R Z6598 u64 64) u128 128),(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩⟩,⟨⟨(R u78 Z634 78),(R (R Z4185 u63 63) u86 86),Z7456,(R u78 Z634 78)⟩,⟨(R u96 Z1438 96),(R Z5204 u90 90),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R Z2291 u106 106),(R (R Z5782 u63 63) u106 106),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u121 Z2938 121),(R (R Z6828 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z851 65),Z4356,Z7639,(R u65 Z851 65)⟩,⟨Z1815,(R Z5324 u90 90),Z1815,Z1815⟩,⟨Z2472,Z6034,Z2472,Z2472⟩,⟨(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64),Z6964,(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3357,Z7028,(R u65 Z20 65)⟩,⟨Z924,(R (R Z4419 u63 63) u93 93),Z7682,Z924⟩,⟨(R u68 Z1863 68),(R (R Z5375 u90 90) u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R Z2506 u128 128),Z6134,(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨(R u65 Z208 65),Z3620,Z7184,(R u65 Z208 65)⟩,⟨Z1134,Z4658,Z1134,Z1134⟩,⟨(R u103 Z2028 103),Z5489,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2700,Z6370,Z2700,Z2700⟩⟩,⟨⟨(R u78 Z467 78),Z3828,Z7301,(R u78 Z467 78)⟩,⟨Z1348,(R (R Z5128 u86 86) u106 106),Z1348,Z1348⟩,⟨Z2213,(R (R Z5671 u63 63) u106 106),Z2213,Z2213⟩,⟨(R u117 (R u103 Z2846 103) 117),Z6678,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u94 (R u78 Z697 78) 94),Z4242,(R (R Z7482 u64 64) u128 128),(R u94 (R u78 Z697 78) 94)⟩,⟨(R u96 (R u94 Z1635 94) 96),(R Z5232 u93 93),(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨Z2346,Z5817,Z2346,Z2346⟩,⟨(R (R (R Z2998 u90 90) u106 106) u126 126),Z6886,(R (R (R Z2998 u90 90) u106 106) u126 126),(R (R (R Z2998 u90 90) u106 106) u126 126)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3424,Z7065,(R u4 (R u1 Z36 1) 4)⟩,⟨Z966,(R Z4556 u106 106),Z7727,Z966⟩,⟨Z1924,(R Z5399 u90 90),Z1924,Z1924⟩,⟨Z2599,Z6210,Z2599,Z2599⟩⟩,⟨⟨(R u15 Z295 15),Z3691,Z7202,(R u15 Z295 15)⟩,⟨Z1172,Z4698,Z1172,Z1172⟩,⟨(R u103 Z2059 103),(R Z5524 u93 93),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u53 Z2724 53),(R (R Z6448 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z546,Z3866,(R (R Z7369 u64 64) u128 128),Z546⟩,⟨Z1378,(R Z5159 u86 86),Z1378,Z1378⟩,⟨Z2235,Z5698,Z2235,Z2235⟩,⟨Z2895,Z6716,Z2895,Z2895⟩⟩,⟨⟨(R u15 Z719 15),(R Z4286 u90 90),Z7540,(R u15 Z719 15)⟩,⟨(R u65 Z1698 65),Z5278,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u78 Z2389 78),(R Z5851 u63 63),(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨(R u121 Z3039 121),Z6914,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3505,Z7115,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1002 68),(R (R Z4586 u63 63) u106 106),Z7799,(R u68 Z1002 68)⟩,⟨Z1954,(R Z5426 u93 93),Z1954,Z1954⟩,⟨Z2635,Z6258,Z2635,Z2635⟩⟩,⟨⟨(R u4 Z353 4),Z3730,Z7243,(R u4 Z353 4)⟩,⟨(R Z1207 u32 32),(R Z5070 u86 86),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u57 Z2086 57),(R Z5553 u93 93),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2745 117),Z6514,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4122 u86 86),Z7423,(R u68 Z587 68)⟩,⟨Z1404,(R Z5184 u86 86),Z1404,Z1404⟩,⟨Z2266,(R Z5765 u106 106),Z2266,Z2266⟩,⟨(R u57 Z2926 57),(R (R Z6778 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u78 Z799 78),Z4336,Z7586,(R u78 Z799 78)⟩,⟨(R Z1762 u106 106),Z5307,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u103 Z2444 103),Z5982,(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3093,Z6937,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3574,Z7158,(R u68 Z167 68)⟩,⟨(R u53 Z1038 53),Z4623,(R (R Z7832 u64 64) u128 128),(R u53 Z1038 53)⟩,⟨Z1976,(R Z5470 u106 106),Z1976,Z1976⟩,⟨Z2673,Z6318,Z2673,Z2673⟩⟩,⟨⟨(R u1 Z398 1),Z3782,(R (R Z7277 u64 64) u128 128),(R u1 Z398 1)⟩,⟨(R u121 Z1276 121),(R Z5094 u86 86),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2149,(R Z5572 u93 93),Z2149,Z2149⟩,⟨(R u62 (R u53 Z2762 53) 62),Z6630,(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩⟩,⟨⟨(R u94 (R u78 Z681 78) 94),(R Z4190 u90 90),Z7461,(R u94 (R u78 Z681 78) 94)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5210,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2295,Z5789,Z2295,Z2295⟩,⟨(R u121 Z2942 121),(R (R Z6838 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z875,Z4360,Z7656,Z875⟩,⟨(R u4 Z1827 4),(R (R Z5331 u90 90) u93 93),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2478 u64 64),Z6048,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨(R (R u62 (R Z3184 u30 30) 62) u64 64),Z6976,(R (R u62 (R Z3184 u30 30) 62) u64 64),(R (R u62 (R Z3184 u30 30) 62) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3261 u128 128),Z7003,(R u1 Z8 1)⟩,⟨Z887,(R (R Z4382 u93 93) u106 106),Z7663,Z887⟩,⟨(R u4 Z1836 4),(R (R Z5337 u90 90) u93 93),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2487,Z6074,Z2487,Z2487⟩⟩,⟨⟨(R u68 Z172 68),Z3582,(R (R Z7169 u64 64) u128 128),(R u68 Z172 68)⟩,⟨Z1079,Z4632,(R (R Z7839 u64 64) u128 128),Z1079⟩,⟨(R u103 Z2011 103),Z5476,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2679,Z6334,Z2679,Z2679⟩⟩,⟨⟨(R u65 Z424 65),Z3789,(R (R Z7286 u64 64) u128 128),(R u65 Z424 65)⟩,⟨Z1296,(R Z5099 u86 86),Z1296,Z1296⟩,⟨Z2159,(R (R Z5580 u63 63) u93 93),Z2159,Z2159⟩,⟨Z2806,(R (R Z6650 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨(R u94 (R u78 Z686 78) 94),Z4208,(R (R Z7467 u64 64) u128 128),(R u94 (R u78 Z686 78) 94)⟩,⟨Z1564,Z5217,Z1564,Z1564⟩,⟨(R Z2318 u61 61),Z5797,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R u62 (R u57 Z2947 57) 62),Z6859,(R u62 (R u57 Z2947 57) 62),(R u62 (R u57 Z2947 57) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3376,(R (R Z7035 u64 64) u128 128),(R u65 Z25 65)⟩,⟨Z941,Z4480,Z7701,Z941⟩,⟨(R u53 Z1891 53),(R (R (R Z5381 u63 63) u90 90) u106 106),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6154,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u65 Z219 65),Z3641,Z7190,(R u65 Z219 65)⟩,⟨Z1153,(R Z4672 u63 63),Z1153,Z1153⟩,⟨Z2044,Z5495,Z2044,Z2044⟩,⟨Z2706,(R (R Z6398 u64 64) u128 128),Z2706,Z2706⟩⟩,⟨⟨(R u15 Z512 15),Z3837,Z7315,(R u15 Z512 15)⟩,⟨Z1359,(R Z5134 u86 86),Z1359,Z1359⟩,⟨Z2219,Z5677,Z2219,Z2219⟩,⟨Z2866,Z6694,Z2866,Z2866⟩⟩,⟨⟨(R u15 Z708 15),(R Z4253 u90 90),(R (R Z7487 u64 64) u128 128),(R u15 Z708 15)⟩,⟨(R u96 (R u94 Z1644 94) 96),Z5252,(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,⟨(R u62 Z2351 62),(R Z5827 u63 63),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R u57 Z3013 57),Z6901,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3470,Z7076,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z973 4),(R Z4564 u106 106),Z7772,(R u4 Z973 4)⟩,⟨Z1933,(R (R Z5407 u63 63) u90 90),Z1933,Z1933⟩,⟨Z2606,Z6222,Z2606,Z2606⟩⟩,⟨⟨(R Z328 u79 79),Z3712,Z7220,(R Z328 u79 79)⟩,⟨Z1179,(R Z4718 u63 63),Z1179,Z1179⟩,⟨(R u103 Z2065 103),(R Z5529 u93 93),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u53 Z2732 53),Z6478,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z557 4),Z3876,(R (R Z7391 u64 64) u128 128),(R u4 Z557 4)⟩,⟨Z1387,(R Z5169 u86 86),Z1387,Z1387⟩,⟨Z2240,(R Z5706 u63 63),Z2240,Z2240⟩,⟨(R Z2906 u128 128),(R (R Z6730 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u15 Z724 15),(R Z4302 u90 90),(R (R Z7556 u64 64) u128 128),(R u15 Z724 15)⟩,⟨Z1723,Z5286,Z1723,Z1723⟩,⟨(R u15 Z2408 15),(R Z5861 u63 63),(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3068,Z6921,Z3068,Z3068⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3534,Z7124,(R u4 Z154 4)⟩,⟨(R u68 Z1012 68),Z4594,(R (R Z7807 u64 64) u128 128),(R u68 Z1012 68)⟩,⟨Z1964,Z5445,Z1964,Z1964⟩,⟨Z2659,Z6278,Z2659,Z2659⟩⟩,⟨⟨(R u68 Z372 68),Z3739,Z7261,(R u68 Z372 68)⟩,⟨(R u96 Z1217 96),(R (R Z5079 u86 86) u90 90),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u121 Z2121 121),(R Z5559 u93 93),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2751 117),(R (R Z6530 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z599,(R (R Z4134 u86 86) u93 93),Z7430,Z599⟩,⟨(R Z1419 u32 32),(R Z5193 u90 90),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2275,(R (R Z5773 u63 63) u106 106),Z2275,Z2275⟩,⟨(R u121 Z2931 121),(R (R Z6792 u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u1 Z817 1),Z4346,(R (R Z7617 u64 64) u128 128),(R u1 Z817 1)⟩,⟨Z1779,(R (R Z5317 u90 90) u106 106),Z1779,Z1779⟩,⟨Z2458,Z6014,Z2458,Z2458⟩,⟨(R Z3101 u128 128),Z6943,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3331,(R (R Z7008 u64 64) u128 128),(R u1 Z12 1)⟩,⟨Z894,(R Z4398 u93 93),(R (R Z7672 u64 64) u128 128),Z894⟩,⟨(R u68 Z1851 68),(R Z5355 u90 90),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2495,(R (R Z6098 u64 64) u128 128),Z2495,Z2495⟩⟩,⟨⟨(R u1 Z176 1),Z3589,Z7174,(R u1 Z176 1)⟩,⟨(R Z1098 u30 30),Z4640,(R (R Z7845 u64 64) u128 128),(R Z1098 u30 30)⟩,⟨(R u103 Z2018 103),Z5481,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨Z2689,(R (R Z6346 u64 64) u128 128),Z2689,Z2689⟩⟩,⟨⟨(R u65 Z431 65),Z3803,(R (R Z7291 u64 64) u128 128),(R u65 Z431 65)⟩,⟨(R Z1313 u30 30),(R (R Z5107 u86 86) u93 93),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2191,(R Z5663 u106 106),Z2191,Z2191⟩,⟨(R u117 Z2833 117),Z6662,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u94 (R u78 Z690 78) 94),Z4220,(R (R Z7473 u64 64) u128 128),(R u94 (R u78 Z690 78) 94)⟩,⟨(R u96 Z1584 96),(R Z5223 u93 93),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2322,(R Z5806 u63 63),Z2322,Z2322⟩,⟨(R u62 (R u57 Z2951 57) 62),(R (R Z6873 u64 64) u128 128),(R u62 (R u57 Z2951 57) 62),(R u62 (R u57 Z2951 57) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3412,Z7040,(R u65 Z29 65)⟩,⟨Z948,Z4501,Z7707,Z948⟩,⟨(R u117 Z1905 117),(R Z5386 u90 90),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6170,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R Z250 u14 14),Z3649,Z7195,(R Z250 u14 14)⟩,⟨Z1160,Z4680,Z1160,Z1160⟩,⟨(R Z2051 u39 39),Z5500,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2713,Z6414,Z2713,Z2713⟩⟩,⟨⟨Z529,Z3854,Z7334,Z529⟩,⟨Z1368,(R (R Z5150 u86 86) u106 106),Z1368,Z1368⟩,⟨Z2223,Z5682,Z2223,Z2223⟩,⟨(R Z2880 u64 64),Z6702,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u15 Z712 15),(R Z4265 u90 90),Z7508,(R u15 Z712 15)⟩,⟨Z1659,(R Z5270 u106 106),Z1659,Z1659⟩,⟨Z2359,(R Z5836 u63 63),Z2359,Z2359⟩,⟨(R u121 Z3026 121),Z6905,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3489,(R (R Z7081 u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z982 4),(R Z4570 u106 106),Z7787,(R u4 Z982 4)⟩,⟨Z1942,(R Z5412 u90 90),Z1942,Z1942⟩,⟨Z2610,(R (R Z6232 u64 64) u128 128),Z2610,Z2610⟩⟩,⟨⟨(R u4 Z340 4),Z3719,(R (R Z7226 u64 64) u128 128),(R u4 Z340 4)⟩,⟨Z1185,(R Z4727 u63 63),Z1185,Z1185⟩,⟨Z2070,(R (R Z5544 u93 93) u106 106),Z2070,Z2070⟩,⟨(R u117 Z2738 117),(R (R Z6490 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z564 4),Z3881,(R (R Z7397 u64 64) u128 128),(R u4 Z564 4)⟩,⟨Z1391,(R Z5174 u86 86),Z1391,Z1391⟩,⟨Z2245,(R Z5757 u106 106),Z2245,Z2245⟩,⟨(R Z2910 u128 128),(R (R Z6747 u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨Z758,(R (R Z4311 u63 63) u90 90),(R (R Z7563 u64 64) u128 128),Z758⟩,⟨Z1735,Z5292,Z1735,Z1735⟩,⟨Z2430,(R Z5870 u63 63),Z2430,Z2430⟩,⟨(R Z3075 u64 64),Z6926,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3540,Z7140,(R u68 Z160 68)⟩,⟨Z1018,Z4604,(R (R Z7817 u64 64) u128 128),Z1018⟩,⟨Z1968,Z5450,Z1968,Z1968⟩,⟨Z2663,(R (R Z6290 u64 64) u128 128),Z2663,Z2663⟩⟩,⟨⟨(R u68 Z379 68),Z3761,Z7266,(R u68 Z379 68)⟩,⟨(R Z1231 u86 86),(R (R Z5084 u86 86) u90 90),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨(R u121 Z2128 121),(R Z5563 u93 93),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 (R u53 Z2755 53) 62),Z6592,(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩⟩,⟨⟨Z618,(R Z4166 u86 86),Z7439,Z618⟩,⟨(R u96 Z1427 96),(R Z5199 u90 90),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2287,(R (R Z5778 u63 63) u106 106),Z2287,Z2287⟩,⟨(R u121 Z2935 121),Z6821,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z843 65),Z4353,(R (R Z7629 u64 64) u128 128),(R u65 Z843 65)⟩,⟨(R Z1790 u39 39),(R Z5321 u90 90),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2465,(R (R Z6026 u64 64) u128 128),Z2465,Z2465⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6952,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3352,(R (R Z7021 u64 64) u128 128),(R u1 Z16 1)⟩,⟨(R (R Z915 u86 86) u90 90),(R Z4410 u93 93),Z7678,(R (R Z915 u86 86) u90 90)⟩,⟨(R u68 Z1859 68),(R (R Z5362 u63 63) u90 90),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2503 u128 128),Z6122,(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨(R u65 Z202 65),Z3595,Z7180,(R u65 Z202 65)⟩,⟨Z1129,(R Z4648 u63 63),(R (R Z7851 u64 64) u128 128),Z1129⟩,⟨(R u103 Z2025 103),Z5485,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2697,Z6358,Z2697,Z2697⟩⟩,⟨⟨(R Z461 u14 14),Z3823,Z7298,(R Z461 u14 14)⟩,⟨Z1344,(R (R Z5111 u86 86) u93 93),Z1344,Z1344⟩,⟨Z2207,(R Z5667 u106 106),Z2207,Z2207⟩,⟨(R u117 Z2843 117),(R (R Z6672 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u94 (R u78 Z694 78) 94),Z4230,(R (R Z7478 u64 64) u128 128),(R u94 (R u78 Z694 78) 94)⟩,⟨(R (R Z1605 u79 79) u93 93),(R Z5228 u93 93),(R (R Z1605 u79 79) u93 93),(R (R Z1605 u79 79) u93 93)⟩,⟨Z2342,Z5811,Z2342,Z2342⟩,⟨(R u57 Z2955 57),(R (R Z6883 u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3418,Z7053,(R u65 Z33 65)⟩,⟨Z958,(R Z4511 u63 63),(R (R Z7722 u64 64) u128 128),Z958⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z5394 u90 90),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨Z2582,Z6186,Z2582,Z2582⟩⟩,⟨⟨(R Z277 u86 86),Z3675,Z7199,(R Z277 u86 86)⟩,⟨Z1166,(R Z4692 u63 63),Z1166,Z1166⟩,⟨Z2056,(R Z5507 u63 63),Z2056,Z2056⟩,⟨Z2717,Z6434,Z2717,Z2717⟩⟩,⟨⟨Z543,Z3860,(R (R Z7352 u64 64) u128 128),Z543⟩,⟨Z1374,(R (R (R Z5156 u63 63) u86 86) u106 106),Z1374,Z1374⟩,⟨Z2230,Z5693,Z2230,Z2230⟩,⟨(R Z2885 u64 64),(R (R Z6710 u64 64) u128 128),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u15 Z716 15),(R (R Z4275 u90 90) u106 106),Z7520,(R u15 Z716 15)⟩,⟨(R u65 Z1689 65),(R Z5274 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2376,Z5843,Z2376,Z2376⟩,⟨(R u121 Z3036 121),Z6910,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3498,(R (R Z7106 u64 64) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z989 4),(R Z4579 u106 106),(R (R Z7793 u64 64) u128 128),(R u4 Z989 4)⟩,⟨Z1950,(R Z5422 u93 93),Z1950,Z1950⟩,⟨Z2623,Z6242,Z2623,Z2623⟩⟩,⟨⟨(R u4 Z347 4),Z3726,Z7236,(R u4 Z347 4)⟩,⟨Z1195,(R Z5066 u86 86),Z1195,Z1195⟩,⟨Z2076,(R (R (R Z5550 u63 63) u93 93) u106 106),Z2076,Z2076⟩,⟨(R u117 Z2742 117),Z6502,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z580 68),Z3963,Z7407,(R u68 Z580 68)⟩,⟨Z1396,(R Z5179 u86 86),Z1396,Z1396⟩,⟨Z2259,(R Z5762 u106 106),Z2259,Z2259⟩,⟨(R u57 Z2918 57),Z6760,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),Z4324,Z7576,(R u96 (R u78 Z796 78) 96)⟩,⟨Z1750,(R Z5302 u63 63),Z1750,Z1750⟩,⟨(R u103 Z2438 103),Z5970,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3087,(R (R Z6931 u64 64) u128 128),Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3563,Z7146,(R u68 Z164 68)⟩,⟨(R u53 Z1032 53),(R Z4618 u63 63),(R (R Z7826 u64 64) u128 128),(R u53 Z1032 53)⟩,⟨Z1973,(R Z5466 u106 106),Z1973,Z1973⟩,⟨Z2668,Z6302,Z2668,Z2668⟩⟩,⟨⟨(R u1 Z392 1),Z3776,(R (R Z7271 u64 64) u128 128),(R u1 Z392 1)⟩,⟨(R u57 Z1244 57),(R Z5090 u86 86),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2143,(R Z5568 u93 93),Z2143,Z2143⟩,⟨(R u53 Z2759 53),Z6620,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R (R Z4186 u63 63) u86 86),Z7457,(R (R Z651 u79 79) u93 93)⟩,⟨(R u96 Z1439 96),(R Z5205 u90 90),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R Z2292 u106 106),(R Z5783 u106 106),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u121 Z2939 121),Z6831,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z854 65),Z4357,Z7640,(R u65 Z854 65)⟩,⟨Z1818,(R (R Z5326 u63 63) u90 90),Z1818,Z1818⟩,⟨(R Z2475 u64 64),Z6038,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨(R (R u62 (R (R Z3181 u30 30) u61 61) 62) u64 64),(R (R Z6970 u64 64) u128 128),(R (R u62 (R (R Z3181 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u30 30) u61 61) 62) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3359,(R (R Z7030 u64 64) u128 128),(R u65 Z21 65)⟩,⟨Z930,(R (R Z4420 u63 63) u93 93),(R (R Z7684 u64 64) u128 128),Z930⟩,⟨(R u68 Z1864 68),(R (R Z5376 u90 90) u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2507,Z6136,Z2507,Z2507⟩⟩,⟨⟨(R u65 Z212 65),Z3629,Z7185,(R u65 Z212 65)⟩,⟨Z1135,Z4660,Z1135,Z1135⟩,⟨(R u103 Z2029 103),Z5490,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2701,Z6378,Z2701,Z2701⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z3829,Z7302,(R (R Z490 u90 90) u106 106)⟩,⟨Z1349,(R Z5129 u86 86),Z1349,Z1349⟩,⟨Z2214,Z5672,Z2214,Z2214⟩,⟨(R u117 Z2847 117),Z6682,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u94 (R u78 Z698 78) 94),Z4244,Z7483,(R u94 (R u78 Z698 78) 94)⟩,⟨(R u96 Z1637 96),(R (R Z5234 u63 63) u93 93),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2347,Z5818,Z2347,Z2347⟩,⟨Z2999,Z6889,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3428,(R (R Z7067 u64 64) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨Z967,(R Z4558 u106 106),(R (R Z7729 u64 64) u128 128),Z967⟩,⟨Z1926,(R (R Z5402 u63 63) u90 90),Z1926,Z1926⟩,⟨Z2600,Z6213,Z2600,Z2600⟩⟩,⟨⟨(R Z304 u39 39),Z3692,Z7210,(R Z304 u39 39)⟩,⟨Z1175,Z4700,Z1175,Z1175⟩,⟨(R u103 Z2060 103),(R Z5525 u93 93),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u53 Z2725 53),Z6450,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z548 4),Z3868,(R (R Z7376 u64 64) u128 128),(R u4 Z548 4)⟩,⟨Z1379,(R Z5162 u86 86),Z1379,Z1379⟩,⟨Z2236,Z5699,Z2236,Z2236⟩,⟨Z2897,Z6719,Z2897,Z2897⟩⟩,⟨⟨(R u15 Z720 15),(R Z4290 u90 90),Z7541,(R u15 Z720 15)⟩,⟨(R u65 Z1700 65),Z5281,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2395 u106 106) u126 126),Z5853,(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,⟨(R u121 Z3040 121),Z6915,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3527,(R (R Z7117 u64 64) u128 128),(R u4 Z145 4)⟩,⟨(R u68 Z1004 68),(R (R Z4587 u63 63) u106 106),Z7801,(R u68 Z1004 68)⟩,⟨Z1957,(R Z5427 u93 93),Z1957,Z1957⟩,⟨Z2639,Z6260,Z2639,Z2639⟩⟩,⟨⟨(R u68 Z361 68),Z3733,Z7244,(R u68 Z361 68)⟩,⟨(R Z1208 u32 32),(R (R Z5072 u63 63) u86 86),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u57 Z2089 57),(R Z5554 u93 93),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2747 117),Z6517,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4126 u86 86) u90 90),Z7426,(R u68 Z589 68)⟩,⟨Z1409,(R (R Z5186 u63 63) u86 86),Z1409,Z1409⟩,⟨Z2267,(R (R Z5767 u63 63) u106 106),Z2267,Z2267⟩,⟨(R u57 Z2927 57),Z6781,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),Z4338,(R (R Z7587 u64 64) u128 128),(R u96 (R u78 Z800 78) 96)⟩,⟨(R Z1763 u106 106),(R Z5309 u63 63),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2450 u79 79),Z5986,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3094,Z6938,Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3575,Z7159,(R u68 Z168 68)⟩,⟨(R u53 Z1039 53),Z4624,Z7833,(R u53 Z1039 53)⟩,⟨(R u103 Z2005 103),(R (R Z5472 u63 63) u106 106),(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨Z2674,Z6322,Z2674,Z2674⟩⟩,⟨⟨(R u65 Z415 65),Z3783,Z7279,(R u65 Z415 65)⟩,⟨(R u121 Z1277 121),(R Z5095 u86 86),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2151,(R Z5574 u93 93),Z2151,Z2151⟩,⟨(R u117 Z2780 117),Z6634,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u78 Z682 78),Z4194,Z7462,(R u78 Z682 78)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5213,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2299,Z5790,Z2299,Z2299⟩,⟨(R u121 Z2943 121),(R (R Z6855 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z877,(R Z4365 u63 63),(R (R Z7659 u64 64) u128 128),Z877⟩,⟨(R u4 Z1828 4),(R (R Z5332 u90 90) u93 93),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2481,Z6050,Z2481,Z2481⟩,⟨Z3257,Z6978,Z3257,Z3257⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3263,Z7004,(R u1 Z9 1)⟩,⟨Z888,(R Z4386 u93 93),Z7665,Z888⟩,⟨(R u4 Z1837 4),(R (R (R Z5339 u63 63) u90 90) u93 93),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2489,Z6078,Z2489,Z2489⟩⟩,⟨⟨(R u68 Z173 68),Z3583,(R (R Z7171 u64 64) u128 128),(R u68 Z173 68)⟩,⟨Z1082,Z4634,(R (R Z7841 u64 64) u128 128),Z1082⟩,⟨(R u103 Z2012 103),Z5477,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2680,Z6338,Z2680,Z2680⟩⟩,⟨⟨(R u65 Z427 65),Z3792,Z7287,(R u65 Z427 65)⟩,⟨Z1302,(R (R Z5101 u63 63) u86 86),Z1302,Z1302⟩,⟨Z2161,(R Z5581 u93 93),Z2161,Z2161⟩,⟨(R u53 Z2807 53),(R (R Z6652 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u78 Z687 78),(R Z4214 u106 106),Z7468,(R u78 Z687 78)⟩,⟨(R u15 Z1565 15),Z5218,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R Z2319 u61 61),Z5798,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨(R u57 Z2948 57),(R (R Z6862 u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3378,(R (R Z7036 u64 64) u128 128),(R u65 Z26 65)⟩,⟨Z942,Z4488,Z7703,Z942⟩,⟨(R Z1893 u39 39),(R Z5382 u90 90),(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6162,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z225,Z3642,Z7191,Z225⟩,⟨Z1155,Z4674,Z1155,Z1155⟩,⟨Z2045,Z5496,Z2045,Z2045⟩,⟨Z2707,(R (R Z6400 u64 64) u128 128),Z2707,Z2707⟩⟩,⟨⟨Z517,Z3839,(R (R Z7319 u64 64) u128 128),Z517⟩,⟨Z1363,(R (R Z5137 u63 63) u86 86),Z1363,Z1363⟩,⟨Z2220,(R Z5679 u63 63),Z2220,Z2220⟩,⟨Z2869,(R (R Z6697 u64 64) u128 128),Z2869,Z2869⟩⟩,⟨⟨(R u15 Z709 15),(R Z4254 u90 90),(R (R Z7488 u64 64) u128 128),(R u15 Z709 15)⟩,⟨(R u96 (R u94 Z1646 94) 96),(R Z5257 u63 63),(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨Z2353,(R Z5831 u63 63),Z2353,Z2353⟩,⟨(R u57 Z3014 57),Z6902,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3471,Z7077,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z976 4),(R Z4566 u106 106),(R (R Z7775 u64 64) u128 128),(R u4 Z976 4)⟩,⟨Z1935,(R Z5408 u90 90),Z1935,Z1935⟩,⟨Z2607,Z6226,Z2607,Z2607⟩⟩,⟨⟨Z334,Z3713,Z7222,Z334⟩,⟨Z1180,(R Z4719 u63 63),Z1180,Z1180⟩,⟨(R u103 Z2066 103),(R (R Z5531 u63 63) u93 93),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u53 Z2735 53),Z6482,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z560 4),Z3877,Z7392,(R u4 Z560 4)⟩,⟨Z1388,(R (R Z5171 u63 63) u86 86),Z1388,Z1388⟩,⟨Z2241,(R Z5753 u106 106),Z2241,Z2241⟩,⟨(R Z2907 u128 128),Z6733,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u15 Z725 15),(R Z4303 u90 90),Z7557,(R u15 Z725 15)⟩,⟨Z1726,Z5288,Z1726,Z1726⟩,⟨(R u15 Z2414 15),Z5863,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3072,Z6923,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3536,Z7126,(R u4 Z156 4)⟩,⟨(R u68 Z1013 68),Z4596,(R (R Z7811 u64 64) u128 128),(R u68 Z1013 68)⟩,⟨Z1965,Z5446,Z1965,Z1965⟩,⟨Z2660,Z6282,Z2660,Z2660⟩⟩,⟨⟨(R u68 Z373 68),Z3741,Z7262,(R u68 Z373 68)⟩,⟨Z1218,(R (R Z5080 u86 86) u90 90),Z1218,Z1218⟩,⟨(R u121 Z2123 121),(R Z5560 u93 93),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2752 117),(R (R Z6532 u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u15 Z612 15),(R Z4142 u86 86),Z7431,(R u15 Z612 15)⟩,⟨(R Z1420 u32 32),(R (R Z5194 u90 90) u93 93),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2276,(R Z5774 u106 106),Z2276,Z2276⟩,⟨(R u121 Z2932 121),Z6798,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u1 Z823 1),Z4347,Z7619,(R u1 Z823 1)⟩,⟨(R Z1787 u39 39),(R Z5318 u90 90),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2459,Z6018,Z2459,Z2459⟩,⟨Z3102,Z6944,Z3102,Z3102⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3337,Z7010,(R u1 Z13 1)⟩,⟨(R (R Z911 u86 86) u90 90),(R Z4402 u93 93),Z7673,(R (R Z911 u86 86) u90 90)⟩,⟨(R u68 Z1853 68),(R Z5356 u90 90),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2498,(R (R Z6100 u64 64) u128 128),Z2498,Z2498⟩⟩,⟨⟨(R u1 Z180 1),Z3591,Z7176,(R u1 Z180 1)⟩,⟨(R Z1100 u30 30),(R Z4645 u63 63),(R (R Z7847 u64 64) u128 128),(R Z1100 u30 30)⟩,⟨(R u103 Z2021 103),Z5482,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2692,(R (R Z6348 u64 64) u128 128),Z2692,Z2692⟩⟩,⟨⟨Z436,Z3806,(R (R Z7292 u64 64) u128 128),Z436⟩,⟨Z1341,(R (R Z5108 u86 86) u93 93),Z1341,Z1341⟩,⟨Z2194,(R Z5664 u106 106),Z2194,Z2194⟩,⟨(R u117 Z2834 117),Z6664,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u78 Z691 78),Z4222,Z7474,(R u78 Z691 78)⟩,⟨(R u96 Z1586 96),(R (R Z5225 u93 93) u106 106),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2325,Z5807,Z2325,Z2325⟩,⟨(R u62 (R u57 Z2952 57) 62),(R (R Z6877 u64 64) u128 128),(R u62 (R u57 Z2952 57) 62),(R u62 (R u57 Z2952 57) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3413,Z7042,(R u65 Z30 65)⟩,⟨Z952,Z4504,Z7708,Z952⟩,⟨(R u117 Z1907 117),(R Z5387 u90 90),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2560,Z6174,Z2560,Z2560⟩⟩,⟨⟨(R Z254 u14 14),Z3651,Z7196,(R Z254 u14 14)⟩,⟨Z1161,Z4682,Z1161,Z1161⟩,⟨(R Z2052 u39 39),(R Z5502 u63 63),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2714,Z6422,Z2714,Z2714⟩⟩,⟨⟨Z535,Z3856,Z7335,Z535⟩,⟨Z1370,(R (R Z5151 u86 86) u106 106),Z1370,Z1370⟩,⟨Z2224,Z5684,Z2224,Z2224⟩,⟨(R Z2881 u64 64),(R (R Z6706 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u15 Z713 15),(R Z4266 u90 90),Z7510,(R u15 Z713 15)⟩,⟨(R u1 Z1663 1),(R Z5271 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u62 Z2360 62),Z5838,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R u121 Z3027 121),Z6906,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3491,Z7087,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z984 4),(R Z4572 u106 106),Z7788,(R u4 Z984 4)⟩,⟨Z1945,(R (R Z5414 u63 63) u90 90),Z1945,Z1945⟩,⟨Z2611,Z6234,Z2611,Z2611⟩⟩,⟨⟨(R u4 Z341 4),Z3721,Z7227,(R u4 Z341 4)⟩,⟨Z1186,(R Z4728 u63 63),Z1186,Z1186⟩,⟨Z2071,(R (R Z5546 u93 93) u106 106),Z2071,Z2071⟩,⟨(R u117 Z2739 117),(R (R Z6492 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z566 4),(R Z3910 u90 90),Z7403,(R u4 Z566 4)⟩,⟨Z1392,(R Z5175 u86 86),Z1392,Z1392⟩,⟨Z2247,(R Z5758 u106 106),Z2247,Z2247⟩,⟨(R Z2911 u128 128),Z6752,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4312 u63 63) u90 90),(R (R Z7565 u64 64) u128 128),(R u15 Z765 15)⟩,⟨Z1736,Z5294,Z1736,Z1736⟩,⟨(R u103 Z2432 103),Z5954,(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨Z3076,Z6927,Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3547,Z7141,(R u68 Z161 68)⟩,⟨Z1023,Z4606,Z7819,Z1023⟩,⟨Z1969,Z5451,Z1969,Z1969⟩,⟨Z2665,(R (R Z6292 u64 64) u128 128),Z2665,Z2665⟩⟩,⟨⟨Z384,Z3762,Z7267,Z384⟩,⟨Z1235,(R (R Z5085 u86 86) u90 90),Z1235,Z1235⟩,⟨(R Z2131 u106 106),(R (R Z5565 u63 63) u93 93),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u53 Z2756 53),Z6594,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z619,(R Z4173 u86 86),Z7440,Z619⟩,⟨Z1429,(R Z5200 u90 90),Z1429,Z1429⟩,⟨(R Z2289 u106 106),(R Z5779 u106 106),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u121 Z2936 121),Z6823,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z845 65),Z4354,(R (R Z7631 u64 64) u128 128),(R u65 Z845 65)⟩,⟨Z1799,(R Z5322 u90 90),Z1799,Z1799⟩,⟨Z2467,(R (R Z6028 u64 64) u128 128),Z2467,Z2467⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z6958 u64 64) u128 128),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3353,Z7023,(R u1 Z17 1)⟩,⟨(R (R Z916 u86 86) u90 90),(R (R Z4417 u63 63) u93 93),Z7679,(R (R Z916 u86 86) u90 90)⟩,⟨(R u68 Z1860 68),(R (R Z5373 u90 90) u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2504 u128 128),Z6126,(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨(R u65 Z206 65),Z3596,Z7182,(R u65 Z206 65)⟩,⟨Z1130,Z4652,(R (R Z7852 u64 64) u128 128),Z1130⟩,⟨(R u103 Z2026 103),(R Z5487 u63 63),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2698,Z6366,Z2698,Z2698⟩⟩,⟨⟨(R Z462 u14 14),Z3826,Z7299,(R Z462 u14 14)⟩,⟨Z1346,(R (R Z5112 u86 86) u93 93),Z1346,Z1346⟩,⟨Z2210,(R Z5668 u106 106),Z2210,Z2210⟩,⟨(R u117 (R u103 Z2844 103) 117),Z6673,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u94 (R u78 Z695 78) 94),Z4234,Z7479,(R u94 (R u78 Z695 78) 94)⟩,⟨(R u96 (R u94 Z1633 94) 96),(R Z5229 u93 93),(R u96 (R u94 Z1633 94) 96),(R u96 (R u94 Z1633 94) 96)⟩,⟨Z2344,(R Z5813 u63 63),Z2344,Z2344⟩,⟨(R u57 Z2956 57),Z6884,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3420,Z7056,(R u65 Z34 65)⟩,⟨Z961,(R Z4512 u63 63),Z7723,Z961⟩,⟨(R u117 Z1914 117),(R (R Z5396 u63 63) u90 90),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2585,Z6190,Z2585,Z2585⟩⟩,⟨⟨Z281,Z3677,Z7200,Z281⟩,⟨Z1167,Z4694,Z1167,Z1167⟩,⟨(R u103 Z2057 103),(R (R Z5522 u93 93) u106 106),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2718,Z6442,Z2718,Z2718⟩⟩,⟨⟨(R Z544 u79 79),Z3861,Z7365,(R Z544 u79 79)⟩,⟨Z1375,(R Z5157 u86 86),Z1375,Z1375⟩,⟨Z2233,Z5694,Z2233,Z2233⟩,⟨Z2891,(R (R Z6712 u64 64) u128 128),Z2891,Z2891⟩⟩,⟨⟨(R u15 Z717 15),(R Z4278 u90 90),(R (R Z7521 u64 64) u128 128),(R u15 Z717 15)⟩,⟨(R u65 Z1692 65),(R (R Z5276 u63 63) u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u78 Z2378 78),(R Z5846 u63 63),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R u121 Z3037 121),Z6911,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3501,Z7107,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z990 4),(R Z4580 u106 106),(R (R Z7795 u64 64) u128 128),(R u4 Z990 4)⟩,⟨Z1951,(R Z5424 u93 93),Z1951,Z1951⟩,⟨Z2632,Z6246,Z2632,Z2632⟩⟩,⟨⟨(R u4 Z351 4),Z3727,(R (R Z7237 u64 64) u128 128),(R u4 Z351 4)⟩,⟨Z1198,(R Z5067 u86 86),Z1198,Z1198⟩,⟨Z2082,(R Z5551 u93 93),Z2082,Z2082⟩,⟨(R u117 Z2743 117),Z6506,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z581 68),(R Z3970 u63 63),(R (R Z7410 u64 64) u128 128),(R u68 Z581 68)⟩,⟨Z1398,(R Z5180 u86 86),Z1398,Z1398⟩,⟨Z2261,(R Z5763 u106 106),Z2261,Z2261⟩,⟨(R u57 Z2920 57),(R (R Z6763 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u78 Z797 78),(R Z4330 u106 106),(R (R Z7577 u64 64) u128 128),(R u78 Z797 78)⟩,⟨(R Z1760 u106 106),Z5304,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2439,Z5974,Z2439,Z2439⟩,⟨Z3088,Z6934,Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3566,(R (R Z7151 u64 64) u128 128),(R u68 Z165 68)⟩,⟨(R u53 Z1033 53),(R Z4619 u63 63),(R (R Z7829 u64 64) u128 128),(R u53 Z1033 53)⟩,⟨Z1974,(R Z5467 u106 106),Z1974,Z1974⟩,⟨Z2671,Z6306,Z2671,Z2671⟩⟩,⟨⟨(R u1 Z395 1),Z3778,Z7272,(R u1 Z395 1)⟩,⟨(R u57 Z1248 57),(R (R Z5092 u86 86) u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2145,(R Z5569 u93 93),Z2145,Z2145⟩,⟨(R u53 Z2760 53),(R (R Z6626 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u78 Z679 78),(R (R Z4187 u63 63) u86 86),Z7458,(R u78 Z679 78)⟩,⟨(R Z1444 u90 90),(R (R Z5207 u63 63) u90 90),(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨Z2293,(R (R Z5785 u63 63) u106 106),Z2293,Z2293⟩,⟨(R u121 Z2940 121),Z6833,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z859,Z4358,Z7641,Z859⟩,⟨(R u4 Z1822 4),(R (R Z5328 u90 90) u93 93),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2476,Z6042,Z2476,Z2476⟩,⟨(R (R u62 (R (R Z3182 u30 30) u61 61) 62) u64 64),Z6971,(R (R u62 (R (R Z3182 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u30 30) u61 61) 62) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3372,Z7031,(R u65 Z22 65)⟩,⟨Z935,(R Z4474 u106 106),(R (R Z7686 u64 64) u128 128),Z935⟩,⟨Z1871,(R (R Z5377 u90 90) u106 106),Z1871,Z1871⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6142,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u65 Z213 65),Z3633,(R (R Z7187 u64 64) u128 128),(R u65 Z213 65)⟩,⟨Z1141,Z4662,Z1141,Z1141⟩,⟨Z2030,Z5491,Z2030,Z2030⟩,⟨Z2703,Z6382,Z2703,Z2703⟩⟩,⟨⟨Z493,Z3830,Z7303,Z493⟩,⟨Z1352,(R Z5130 u86 86),Z1352,Z1352⟩,⟨Z2215,Z5673,Z2215,Z2215⟩,⟨(R u117 (R u103 Z2848 103) 117),(R (R Z6685 u64 64) u128 128),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u78 Z700 78),(R Z4250 u63 63),Z7484,(R u78 Z700 78)⟩,⟨(R u96 Z1638 96),(R Z5248 u106 106),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2348,Z5819,Z2348,Z2348⟩,⟨(R u57 Z3001 57),Z6890,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3430,Z7070,(R u4 (R u1 Z38 1) 4)⟩,⟨Z968,(R Z4560 u106 106),(R (R Z7731 u64 64) u128 128),Z968⟩,⟨Z1928,(R Z5403 u90 90),Z1928,Z1928⟩,⟨Z2601,Z6214,Z2601,Z2601⟩⟩,⟨⟨(R u103 Z311 103),Z3696,(R (R Z7214 u64 64) u128 128),(R u103 Z311 103)⟩,⟨Z1176,(R Z4706 u63 63),Z1176,Z1176⟩,⟨(R u103 Z2061 103),(R Z5526 u93 93),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u53 Z2728 53),Z6466,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z551 4),Z3873,(R (R Z7382 u64 64) u128 128),(R u4 Z551 4)⟩,⟨Z1381,(R (R Z5164 u63 63) u86 86),Z1381,Z1381⟩,⟨Z2237,(R Z5701 u63 63),Z2237,Z2237⟩,⟨Z2898,Z6723,Z2898,Z2898⟩⟩,⟨⟨(R u15 Z721 15),(R Z4291 u90 90),Z7544,(R u15 Z721 15)⟩,⟨Z1706,Z5282,Z1706,Z1706⟩,⟨Z2401,Z5854,Z2401,Z2401⟩,⟨(R u121 Z3041 121),(R (R Z6916 u64 64) u128 128),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3528,Z7120,(R u4 Z147 4)⟩,⟨(R u68 Z1006 68),(R (R Z4588 u63 63) u106 106),(R (R Z7802 u64 64) u128 128),(R u68 Z1006 68)⟩,⟨Z1961,(R Z5428 u93 93),Z1961,Z1961⟩,⟨Z2646,Z6266,Z2646,Z2646⟩⟩,⟨⟨(R u68 Z365 68),Z3735,Z7246,(R u68 Z365 68)⟩,⟨(R u96 Z1213 96),(R (R Z5073 u86 86) u90 90),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u57 Z2091 57),(R Z5555 u93 93),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u117 Z2748 117),Z6518,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4129 u86 86),Z7427,(R u68 Z590 68)⟩,⟨(R Z1415 u32 32),(R Z5187 u86 86),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2268,(R Z5768 u106 106),Z2268,Z2268⟩,⟨(R u57 Z2928 57),Z6785,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u96 Z803 96),Z4342,Z7601,(R u96 Z803 96)⟩,⟨(R Z1764 u106 106),(R Z5311 u63 63),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2454,Z6002,Z2454,Z2454⟩,⟨Z3098,Z6940,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3577,(R (R Z7162 u64 64) u128 128),(R u68 Z169 68)⟩,⟨(R u117 Z1062 117),Z4626,Z7834,(R u117 Z1062 117)⟩,⟨(R u103 Z2007 103),Z5473,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2675,Z6326,Z2675,Z2675⟩⟩,⟨⟨(R u65 Z418 65),Z3784,(R (R Z7282 u64 64) u128 128),(R u65 Z418 65)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5096 u86 86),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2154,(R (R Z5576 u63 63) u93 93),Z2154,Z2154⟩,⟨(R u117 Z2782 117),Z6638,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u78 Z683 78),Z4196,Z7463,(R u78 Z683 78)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5214,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2302,Z5792,Z2302,Z2302⟩,⟨(R u121 Z2944 121),Z6856,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z879,(R Z4366 u63 63),Z7660,Z879⟩,⟨(R u4 Z1831 4),(R (R Z5333 u90 90) u93 93),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2482,Z6054,Z2482,Z2482⟩,⟨(R Z3258 u128 128),Z6979,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3317,Z7005,(R u1 Z10 1)⟩,⟨Z889,(R Z4390 u93 93),(R (R Z7666 u64 64) u128 128),Z889⟩,⟨(R u4 Z1838 4),(R (R Z5353 u90 90) u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2491,Z6082,Z2491,Z2491⟩⟩,⟨⟨(R u68 Z174 68),Z3585,(R (R Z7172 u64 64) u128 128),(R u68 Z174 68)⟩,⟨Z1088,Z4636,(R (R Z7842 u64 64) u128 128),Z1088⟩,⟨(R u103 Z2013 103),Z5478,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2683,Z6340,Z2683,Z2683⟩⟩,⟨⟨(R u65 Z428 65),Z3799,(R (R Z7289 u64 64) u128 128),(R u65 Z428 65)⟩,⟨(R Z1310 u30 30),(R (R Z5103 u86 86) u93 93),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2162,(R (R Z5583 u63 63) u93 93),Z2162,Z2162⟩,⟨(R u53 Z2810 53),Z6654,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u94 (R u78 Z688 78) 94),(R Z4215 u106 106),Z7469,(R u94 (R u78 Z688 78) 94)⟩,⟨(R u15 Z1567 15),Z5219,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R Z2320 u61 61),(R Z5801 u63 63),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R u57 Z2949 57),Z6865,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3380,Z7037,(R u65 Z27 65)⟩,⟨Z944,Z4490,(R (R Z7704 u64 64) u128 128),Z944⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z5383 u90 90),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6166 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z228,Z3644,Z7193,Z228⟩,⟨Z1156,Z4676,Z1156,Z1156⟩,⟨Z2046,(R Z5498 u63 63),Z2046,Z2046⟩,⟨Z2709,Z6402,Z2709,Z2709⟩⟩,⟨⟨Z522,Z3840,(R (R Z7331 u64 64) u128 128),Z522⟩,⟨Z1364,(R (R Z5148 u86 86) u106 106),Z1364,Z1364⟩,⟨Z2221,Z5680,Z2221,Z2221⟩,⟨Z2872,(R (R Z6698 u64 64) u128 128),Z2872,Z2872⟩⟩,⟨⟨(R u15 Z710 15),(R Z4255 u90 90),(R (R Z7500 u64 64) u128 128),(R u15 Z710 15)⟩,⟨(R u96 Z1649 96),(R Z5268 u106 106),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u62 Z2354 62),Z5832,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R u57 Z3015 57),Z6903,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3472,Z7078,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z978 4),(R Z4567 u106 106),(R (R Z7781 u64 64) u128 128),(R u4 Z978 4)⟩,⟨Z1937,(R Z5409 u90 90),Z1937,Z1937⟩,⟨Z2608,(R (R Z6229 u64 64) u128 128),Z2608,Z2608⟩⟩,⟨⟨(R u4 Z335 4),Z3716,Z7223,(R u4 Z335 4)⟩,⟨Z1181,(R Z4720 u63 63),Z1181,Z1181⟩,⟨Z2067,(R (R Z5542 u93 93) u106 106),Z2067,Z2067⟩,⟨(R (R u53 Z2736 53) u61 61),Z6486,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R u4 Z561 4),Z3878,(R (R Z7394 u64 64) u128 128),(R u4 Z561 4)⟩,⟨Z1389,(R Z5172 u86 86),Z1389,Z1389⟩,⟨Z2242,(R Z5755 u106 106),Z2242,Z2242⟩,⟨Z2908,Z6734,Z2908,Z2908⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4309 u63 63) u90 90),(R (R Z7560 u64 64) u128 128),(R u15 Z726 15)⟩,⟨Z1729,Z5289,Z1729,Z1729⟩,⟨Z2428,(R Z5865 u63 63),Z2428,Z2428⟩,⟨(R Z3073 u64 64),Z6924,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3538,(R (R Z7127 u64 64) u128 128),(R u4 Z158 4)⟩,⟨(R u68 Z1015 68),Z4599,(R (R Z7814 u64 64) u128 128),(R u68 Z1015 68)⟩,⟨Z1966,Z5447,Z1966,Z1966⟩,⟨Z2661,Z6284,Z2661,Z2661⟩⟩,⟨⟨(R u68 Z377 68),Z3756,(R (R Z7264 u64 64) u128 128),(R u68 Z377 68)⟩,⟨(R u96 Z1226 96),(R (R Z5081 u86 86) u90 90),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u121 Z2125 121),(R Z5561 u93 93),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2753,Z6581,Z2753,Z2753⟩⟩,⟨⟨(R u15 Z614 15),(R (R Z4150 u86 86) u106 106),(R (R Z7433 u64 64) u128 128),(R u15 Z614 15)⟩,⟨(R u96 Z1425 96),(R Z5196 u90 90),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2278,(R Z5775 u106 106),Z2278,Z2278⟩,⟨(R u121 Z2933 121),(R (R Z6805 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z833,Z4350,(R (R Z7622 u64 64) u128 128),Z833⟩,⟨(R Z1788 u39 39),(R Z5319 u90 90),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2461,Z6020,Z2461,Z2461⟩,⟨(R Z3103 u128 128),(R (R Z6945 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3341,Z7012,(R u1 Z14 1)⟩,⟨(R Z913 u86 86),(R Z4406 u93 93),Z7674,(R Z913 u86 86)⟩,⟨(R u68 Z1854 68),(R Z5358 u90 90),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2501 u128 128),Z6106,(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨(R u1 Z181 1),Z3593,Z7177,(R u1 Z181 1)⟩,⟨(R Z1101 u30 30),(R Z4646 u63 63),(R (R Z7848 u64 64) u128 128),(R Z1101 u30 30)⟩,⟨(R u103 Z2023 103),Z5483,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2693,Z6350,Z2693,Z2693⟩⟩,⟨⟨Z450,Z3808,Z7295,Z450⟩,⟨Z1342,(R (R Z5109 u86 86) u93 93),Z1342,Z1342⟩,⟨Z2196,(R Z5665 u106 106),Z2196,Z2196⟩,⟨(R u117 (R u103 Z2835 103) 117),Z6666,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u94 (R u78 Z692 78) 94),Z4226,Z7475,(R u94 (R u78 Z692 78) 94)⟩,⟨(R u96 Z1588 96),(R Z5226 u93 93),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2334,Z5808,Z2334,Z2334⟩,⟨(R u62 (R u57 Z2953 57) 62),(R (R Z6880 u64 64) u128 128),(R u62 (R u57 Z2953 57) 62),(R u62 (R u57 Z2953 57) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3415,Z7048,(R u65 Z31 65)⟩,⟨Z954,(R Z4509 u63 63),(R (R Z7717 u64 64) u128 128),Z954⟩,⟨(R u117 (R u103 Z1909 103) 117),(R (R Z5389 u63 63) u90 90),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨Z2576,Z6178,Z2576,Z2576⟩⟩,⟨⟨(R u78 Z263 78),Z3661,Z7197,(R u78 Z263 78)⟩,⟨Z1163,Z4683,Z1163,Z1163⟩,⟨(R Z2053 u39 39),Z5503,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2715,Z6426,Z2715,Z2715⟩⟩,⟨⟨(R Z540 u79 79),Z3858,Z7338,(R Z540 u79 79)⟩,⟨Z1372,(R (R Z5153 u86 86) u106 106),Z1372,Z1372⟩,⟨Z2225,(R Z5686 u63 63),Z2225,Z2225⟩,⟨Z2882,(R (R Z6708 u64 64) u128 128),Z2882,Z2882⟩⟩,⟨⟨(R u15 Z714 15),(R Z4267 u90 90),(R (R Z7511 u64 64) u128 128),(R u15 Z714 15)⟩,⟨(R u1 Z1672 1),(R Z5272 u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u62 Z2362 62),Z5839,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨(R u121 Z3028 121),Z6908,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3493,Z7090,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z986 4),(R Z4576 u106 106),(R (R Z7790 u64 64) u128 128),(R u4 Z986 4)⟩,⟨Z1946,(R (R Z5416 u63 63) u90 90),Z1946,Z1946⟩,⟨Z2613,Z6236,Z2613,Z2613⟩⟩,⟨⟨(R u4 Z345 4),Z3722,Z7234,(R u4 Z345 4)⟩,⟨Z1189,(R (R Z5063 u86 86) u106 106),Z1189,Z1189⟩,⟨Z2072,(R (R Z5547 u93 93) u106 106),Z2072,Z2072⟩,⟨(R u117 Z2740 117),Z6498,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z574 68),Z3914,Z7405,(R u68 Z574 68)⟩,⟨Z1393,(R (R Z5177 u63 63) u86 86),Z1393,Z1393⟩,⟨Z2248,(R (R Z5760 u63 63) u106 106),Z2248,Z2248⟩,⟨(R u57 Z2916 57),Z6756,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4314 u93 93),(R (R Z7566 u64 64) u128 128),(R u15 Z767 15)⟩,⟨Z1738,(R Z5297 u63 63),Z1738,Z1738⟩,⟨Z2433,Z5962,Z2433,Z2433⟩,⟨(R Z3077 u64 64),Z6928,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3548,Z7143,(R u68 Z162 68)⟩,⟨(R u53 Z1027 53),Z4608,(R (R Z7822 u64 64) u128 128),(R u53 Z1027 53)⟩,⟨Z1971,(R Z5453 u63 63),Z1971,Z1971⟩,⟨Z2666,Z6294,Z2666,Z2666⟩⟩,⟨⟨Z387,Z3763,Z7268,Z387⟩,⟨(R u57 Z1239 57),(R (R (R Z5087 u63 63) u86 86) u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2140,(R Z5566 u93 93),Z2140,Z2140⟩,⟨(R u53 Z2757 53),(R (R Z6597 u64 64) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4178 u86 86),(R (R Z7443 u64 64) u128 128),(R u78 Z632 78)⟩,⟨Z1430,(R Z5201 u90 90),Z1430,Z1430⟩,⟨(R Z2290 u106 106),(R Z5780 u106 106),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 Z2937 121),Z6825,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z849 65),Z4355,(R (R Z7632 u64 64) u128 128),(R u65 Z849 65)⟩,⟨(R u103 Z1808 103),(R Z5323 u90 90),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2469,Z6032,Z2469,Z2469⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),Z6960,(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3355,(R (R Z7026 u64 64) u128 128),(R u1 Z18 1)⟩,⟨Z917,(R (R Z4418 u63 63) u93 93),(R (R Z7681 u64 64) u128 128),Z917⟩,⟨(R u68 Z1862 68),(R (R Z5374 u90 90) u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R Z2505 u128 128),Z6128,(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨(R u65 Z207 65),Z3613,Z7183,(R u65 Z207 65)⟩,⟨Z1132,Z4656,Z1132,Z1132⟩,⟨(R u103 Z2027 103),Z5488,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2699,Z6368,Z2699,Z2699⟩⟩,⟨⟨(R Z466 u14 14),Z3827,Z7300,(R Z466 u14 14)⟩,⟨Z1347,(R (R (R Z5114 u63 63) u86 86) u93 93),Z1347,Z1347⟩,⟨Z2212,(R Z5669 u106 106),Z2212,Z2212⟩,⟨(R u117 Z2845 117),Z6674,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u78 Z696 78),Z4238,Z7480,(R u78 Z696 78)⟩,⟨(R u96 (R u94 Z1634 94) 96),(R Z5231 u93 93),(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨Z2345,(R Z5815 u63 63),Z2345,Z2345⟩,⟨(R u121 Z2974 121),Z6885,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨Z35,Z3422,Z7057,Z35⟩,⟨Z964,(R Z4554 u106 106),(R (R Z7726 u64 64) u128 128),Z964⟩,⟨(R u117 Z1917 117),(R Z5397 u90 90),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2598,Z6206,Z2598,Z2598⟩⟩,⟨⟨(R u15 Z289 15),Z3690,(R (R Z7201 u64 64) u128 128),(R u15 Z289 15)⟩,⟨Z1169,Z4696,Z1169,Z1169⟩,⟨(R u103 Z2058 103),(R Z5523 u93 93),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u53 Z2722 53),(R (R Z6446 u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R Z545 u79 79),Z3862,Z7367,(R Z545 u79 79)⟩,⟨Z1377,(R Z5158 u86 86),Z1377,Z1377⟩,⟨Z2234,Z5695,Z2234,Z2234⟩,⟨Z2892,Z6715,Z2892,Z2892⟩⟩,⟨⟨(R u15 Z718 15),(R Z4282 u90 90),(R (R Z7538 u64 64) u128 128),(R u15 Z718 15)⟩,⟨(R u65 Z1694 65),Z5277,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u78 Z2383 78),(R Z5849 u63 63),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R u121 Z3038 121),Z6913,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3503,Z7114,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z999 68),(R (R Z4585 u63 63) u106 106),(R (R Z7796 u64 64) u128 128),(R u68 Z999 68)⟩,⟨Z1952,(R Z5425 u93 93),Z1952,Z1952⟩,⟨Z2634,Z6250,Z2634,Z2634⟩⟩,⟨⟨(R u4 Z352 4),Z3729,Z7242,(R u4 Z352 4)⟩,⟨(R Z1203 u32 32),(R Z5068 u86 86),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2083,(R Z5552 u93 93),Z2083,Z2083⟩,⟨(R u117 Z2744 117),Z6510,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z586 68),(R Z3971 u63 63),(R (R Z7422 u64 64) u128 128),(R u68 Z586 68)⟩,⟨Z1403,(R (R Z5182 u63 63) u86 86),Z1403,Z1403⟩,⟨Z2264,(R Z5764 u106 106),Z2264,Z2264⟩,⟨(R u57 Z2922 57),Z6771,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z4334,Z7584,(R u96 (R u78 Z798 78) 96)⟩,⟨Z1761,(R Z5306 u63 63),Z1761,Z1761⟩,⟨(R u103 Z2441 103),Z5978,(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨Z3092,Z6935,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3568,(R (R Z7157 u64 64) u128 128),(R u68 Z166 68)⟩,⟨(R u53 Z1036 53),(R Z4620 u63 63),(R (R Z7831 u64 64) u128 128),(R u53 Z1036 53)⟩,⟨Z1975,(R Z5469 u106 106),Z1975,Z1975⟩,⟨Z2672,Z6316,Z2672,Z2672⟩⟩,⟨⟨(R u1 Z396 1),Z3780,Z7273,(R u1 Z396 1)⟩,⟨(R u57 Z1254 57),(R Z5093 u86 86),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2147,(R (R Z5571 u63 63) u93 93),Z2147,Z2147⟩,⟨(R u62 (R u53 Z2761 53) 62),(R (R Z6628 u64 64) u128 128),(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z4188 u63 63) u86 86),(R (R Z7460 u64 64) u128 128),(R u78 Z680 78)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5208 u93 93),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2294 u106 106),(R (R Z5787 u63 63) u106 106),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u121 Z2941 121),Z6835,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z864,Z4359,(R (R Z7642 u64 64) u128 128),Z864⟩,⟨(R u4 Z1825 4),(R (R (R Z5330 u90 90) u93 93) u106 106),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2477 u64 64),Z6046,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨(R u62 (R (R Z3183 u30 30) u61 61) 62),Z6975,(R u62 (R (R Z3183 u30 30) u61 61) 62),(R u62 (R (R Z3183 u30 30) u61 61) 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3373,(R (R Z7033 u64 64) u128 128),(R u65 Z23 65)⟩,⟨Z938,(R Z4475 u106 106),(R (R Z7687 u64 64) u128 128),Z938⟩,⟨(R u53 Z1879 53),(R (R Z5378 u90 90) u106 106),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6146,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u65 Z214 65),Z3635,Z7188,(R u65 Z214 65)⟩,⟨Z1148,(R Z4670 u63 63),Z1148,Z1148⟩,⟨Z2041,(R Z5493 u63 63),Z2041,Z2041⟩,⟨Z2704,Z6386,Z2704,Z2704⟩⟩,⟨⟨(R u15 Z500 15),Z3833,Z7304,(R u15 Z500 15)⟩,⟨Z1353,(R Z5131 u86 86),Z1353,Z1353⟩,⟨Z2216,Z5675,Z2216,Z2216⟩,⟨Z2859,(R (R Z6686 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u15 Z706 15),(R Z4251 u63 63),(R (R Z7485 u64 64) u128 128),(R u15 Z706 15)⟩,⟨(R u96 Z1640 96),Z5250,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2349,Z5820,Z2349,Z2349⟩,⟨(R u57 Z3002 57),Z6898,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3460,Z7071,(R u4 (R u1 Z39 1) 4)⟩,⟨Z969,(R Z4562 u106 106),(R (R Z7732 u64 64) u128 128),Z969⟩,⟨Z1929,(R Z5404 u90 90),Z1929,Z1929⟩,⟨Z2602,Z6217,Z2602,Z2602⟩⟩,⟨⟨(R u103 Z317 103),Z3707,Z7215,(R u103 Z317 103)⟩,⟨Z1177,(R Z4707 u63 63),Z1177,Z1177⟩,⟨(R u103 Z2062 103),(R Z5527 u93 93),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u53 Z2729 53),Z6470,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z554 4),Z3874,(R (R Z7387 u64 64) u128 128),(R u4 Z554 4)⟩,⟨Z1384,(R Z5165 u86 86),Z1384,Z1384⟩,⟨Z2238,Z5702,Z2238,Z2238⟩,⟨Z2901,Z6724,Z2901,Z2901⟩⟩,⟨⟨(R u15 Z722 15),(R Z4294 u90 90),(R (R Z7545 u64 64) u128 128),(R u15 Z722 15)⟩,⟨Z1712,(R Z5284 u63 63),Z1712,Z1712⟩,⟨Z2402,(R Z5856 u63 63),Z2402,Z2402⟩,⟨Z3052,Z6917,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3530,Z7122,(R u4 Z152 4)⟩,⟨(R u68 Z1008 68),Z4590,Z7803,(R u68 Z1008 68)⟩,⟨Z1962,(R (R Z5430 u63 63) u93 93),Z1962,Z1962⟩,⟨Z2649,Z6270,Z2649,Z2649⟩⟩,⟨⟨(R u68 Z366 68),Z3737,(R (R Z7247 u64 64) u128 128),(R u68 Z366 68)⟩,⟨Z1215,(R (R (R Z5074 u86 86) u90 90) u93 93),Z1215,Z1215⟩,⟨(R u57 Z2095 57),(R Z5556 u93 93),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2749 117),Z6526,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4130 u86 86),Z7428,(R u68 Z592 68)⟩,⟨(R Z1417 u32 32),(R (R Z5189 u63 63) u86 86),(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨Z2273,(R Z5769 u106 106),Z2273,Z2273⟩,⟨(R (R u57 Z2929 57) u61 61),Z6787,(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R u96 Z804 96),Z4344,(R (R Z7604 u64 64) u128 128),(R u96 Z804 96)⟩,⟨Z1765,(R (R Z5313 u90 90) u93 93),Z1765,Z1765⟩,⟨Z2455,Z6006,Z2455,Z2455⟩,⟨(R Z3099 u128 128),Z6941,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3579,(R (R Z7166 u64 64) u128 128),(R u68 Z170 68)⟩,⟨(R u117 Z1065 117),Z4628,(R (R Z7836 u64 64) u128 128),(R u117 Z1065 117)⟩,⟨(R u103 Z2008 103),Z5474,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2677,Z6330,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z421 65),Z3786,Z7283,(R u65 Z421 65)⟩,⟨Z1290,(R Z5097 u86 86),Z1290,Z1290⟩,⟨Z2156,(R Z5577 u93 93),Z2156,Z2156⟩,⟨(R u117 Z2785 117),Z6642,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u94 (R u78 Z684 78) 94),(R Z4198 u93 93),Z7464,(R u94 (R u78 Z684 78) 94)⟩,⟨(R Z1473 u61 61),Z5215,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2313,Z5793,Z2313,Z2313⟩,⟨(R u121 Z2945 121),Z6857,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z882,(R Z4367 u63 63),Z7661,Z882⟩,⟨(R u4 Z1833 4),(R (R Z5334 u90 90) u93 93),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2484,Z6058,Z2484,Z2484⟩,⟨(R Z3259 u128 128),(R (R Z6981 u64 64) u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35741 ok35741)
