import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s30506 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227973) (lf 90117) (lf 90117)) (node (lf 88859811120685952419553286) (lf 138550679928886) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1441185969377509408) (lf 972878681226281016) (lf 1441185969377509408) (lf 1441185969377509408)) (lf 909411)) (node (node (lf 1812045835) (lf 3506547) (lf 1812045835) (lf 1812045835)) (node (lf 25841409253391) (lf 14630469716) (lf 25841409253391) (lf 25841409253391)) (node (lf 5167996939) (lf 1153012773601722382) (lf 5167996939) (lf 5167996939)) (lf 141303419314385)) (node (node (lf 12013756563) (lf 1026938369496236039) (lf 12013756563) (lf 12013756563)) (node (lf 134702322458773) (lf 1022431474018287628) (lf 134702322458773) (lf 134702322458773)) (node (lf 48934106488855) (lf 6789194540624220913696) (lf 48934106488855) (lf 48934106488855)) (lf 16577650871)) (node (node (lf 12684845197) (lf 14362001454) (lf 12684845197) (lf 12684845197)) (node (lf 9224227824150619963546) (lf 1022431474957811738) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 17047478490) (lf 7969849224932702535736) (lf 17047478490) (lf 17047478490)) (lf 3260685))) (node (node (node (lf 1204363) (lf 3244369) (lf 1204363) (lf 1204363)) (node (lf 7046832169) (lf 8855419042361449857082) (lf 7046832169) (lf 7046832169)) (node (lf 97926681079912863791333380) (lf 140752723607612) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1859755)) (node (node (lf 9887797121270329483268) (lf 3473789) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 7583703085) (lf 131955757547606) (lf 7583703085) (lf 7583703085)) (node (lf 114912724082829) (lf 8191237152325639897102) (lf 114912724082829) (lf 114912724082829)) (lf 974899)) (node (node (lf 118207768879251) (lf 1106040) (lf 118207768879251) (lf 118207768879251)) (node (lf 105015777091751) (lf 1022420479036063758) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076798002144061571222) (lf 1153025968949411872) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2072701)) (node (node (lf 2214780943) (lf 8412535051706494795828) (lf 2214780943) (lf 2214780943)) (node (lf 139100906021045) (lf 1022439171941974048) (lf 139100906021045) (lf 139100906021045)) (node (lf 134705812644005) (lf 1153030369009254462) (lf 134705812644005) (lf 134705812644005)) (lf 3195173))) (node (node (node (lf 188423) (lf 3490139) (lf 188423) (lf 188423)) (node (lf 3959808043) (lf 125358016593996) (lf 3959808043) (lf 3959808043)) (node (lf 98531217821735768226848774) (lf 1044959921408114758) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 16980517101)) (node (node (lf 2214731791) (lf 98961684070407) (lf 2214731791) (lf 2214731791)) (node (lf 3959840803) (lf 131956697071716) (lf 3959840803) (lf 3959840803)) (node (lf 101553901283135817486237712) (lf 6493947550754970746902) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 1728691)) (node (node (lf 3825475609) (lf 102266124582956) (lf 3825475609) (lf 3825475609)) (node (lf 3825655861) (lf 1022420479438716948) (lf 3825655861) (lf 3825655861)) (node (lf 119311374549144) (lf 1153049058962374692) (lf 119311374549144) (lf 119311374549144)) (lf 115457101795695841518534718)) (node (node (lf 270361) (lf 8043744285419708792884) (lf 270361) (lf 270361)) (node (lf 8523341879) (lf 1022420480646676518) (lf 8523341879) (lf 8523341879)) (lf 135805189808295) (lf 3522863))) (node (node (node (lf 1187975) (lf 3441003) (lf 1187975) (lf 1187975)) (node (lf 90673421238059478307651596) (lf 14362001486) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7047094345) (lf 7969786150348663422988) (lf 7047094345) (lf 7047094345)) (lf 8523735119)) (node (node (lf 11879587985) (lf 13691314252) (lf 11879587985) (lf 11879587985)) (node (lf 31339638464533) (lf 1080989262948466788) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430134467) (lf 6493974574551758274586) (lf 14430134467) (lf 14430134467)) (lf 138554908639412)) (node (node (lf 3959644171) (lf 11543707692) (lf 3959644171) (lf 3959644171)) (node (lf 101717040758936) (lf 1022424877619511318) (lf 101717040758936) (lf 101717040758936)) (node (lf 2072781) (lf 7969840213335401267248) (lf 2072781) (lf 2072781)) (lf 17249059056)) (node (node (lf 99517145063587) (lf 1035926878395613236) (lf 99517145063587) (lf 99517145063587)) (node (lf 17047216314) (lf 1022425978875985968) (lf 17047216314) (lf 17047216314)) (lf 66528037642313) (lf 3440955)))) (node (node (node (node (lf 155659) (lf 3162439) (lf 155659) (lf 155659)) (node (lf 1035920284480454790) (lf 1035927977907241014) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13624713411) (lf 140752723574840) (lf 13624713411) (lf 13624713411)) (lf 811051)) (node (node (lf 10403045515) (lf 3408249) (lf 10403045515) (lf 10403045515)) (node (lf 91277957943850287122169894) (lf 983124) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 13758980235) (lf 1153018271159943182) (lf 13758980235) (lf 13758980235)) (lf 9445818464107210014928)) (node (node (lf 46732801155093) (lf 14630838362) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002839869819446395028) (lf 140752723214348) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122610110881991) (lf 7969786161343779700768) (lf 122610110881991) (lf 122610110881991)) (lf 13872496543863466164280)) (node (node (lf 1319061) (lf 15301640238) (lf 1319061) (lf 1319061)) (node (lf 4094124085) (lf 1022407286104293408) (lf 4094124085) (lf 4094124085)) (node (lf 811075) (lf 1153040264211398712) (lf 811075) (lf 811075)) (lf 3195157))) (node (node (node (lf 1597587) (lf 3424597) (lf 1597587) (lf 1597587)) (node (lf 12416524455) (lf 131953878499386) (lf 12416524455) (lf 12416524455)) (node (lf 125907571876035) (lf 1044959920871243838) (lf 125907571876035) (lf 125907571876035)) (lf 1941613)) (node (node (lf 13758734477) (lf 3383707) (lf 13758734477) (lf 13758734477)) (node (lf 132503030833297) (lf 8486529212276024311894) (lf 132503030833297) (lf 132503030833297)) (node (lf 130306155323533) (lf 1153040261392826382) (lf 130306155323533) (lf 130306155323533)) (lf 111830139851395718072385586)) (node (node (lf 963853893275631750) (lf 17046741118) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 135802102669479) (lf 1022431474152505358) (lf 135802102669479) (lf 135802102669479)) (node (lf 1777753) (lf 7969930276531855818784) (lf 1777753) (lf 1777753)) (lf 1711436586065690684)) (node (node (lf 6375612431) (lf 8486340042399976734772) (lf 6375612431) (lf 6375612431)) (node (lf 12685058221) (lf 1022413883442593828) (lf 12685058221) (lf 12685058221)) (node (lf 9003074085041039229092) (lf 1153049060707205182) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3162407))) (node (node (node (lf 1237127) (lf 3375461) (lf 1237127) (lf 1237127)) (node (lf 11611234443) (lf 138552156323916) (lf 11611234443) (lf 11611234443)) (node (lf 1035937878814244998) (lf 140752723771472) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 15906676941)) (node (node (lf 3288473613) (lf 12080701492) (lf 3288473613) (lf 3288473613)) (node (lf 12550840499) (lf 131956831289446) (lf 12550840499) (lf 12550840499)) (node (lf 131955422757064) (lf 6936768487716607623190) (lf 131955422757064) (lf 131955422757064)) (lf 8121131109)) (node (node (lf 10805780631) (lf 9371864818334892130348) (lf 10805780631) (lf 10805780631)) (node (lf 66524279136281) (lf 1022431474555158548) (lf 66524279136281) (lf 66524279136281)) (node (lf 12765696389844703002650) (lf 6936804525309719674918) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 141304358887615)) (node (node (lf 2617548835) (lf 8486484157588052852788) (lf 2617548835) (lf 2617548835)) (node (lf 34638576148527) (lf 1022431475763118118) (lf 34638576148527) (lf 34638576148527)) (lf 9076870067985174806694) (lf 3375413))) (node (node (node (lf 1187973) (lf 3285391) (lf 1187973) (lf 1187973)) (node (lf 97318390243469) (lf 16107044942) (lf 97318390243469) (lf 97318390243469)) (node (lf 14564270279) (lf 6493929531958414721038) (lf 14564270279) (lf 14564270279)) (lf 17114734831)) (node (node (lf 1543675923) (lf 119852807913477) (lf 1543675923) (lf 1543675923)) (node (lf 93091568007182266614972436) (lf 1022398488668962828) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 981902380672499858) (lf 6936768489915630878746) (lf 981902380672499858) (lf 981902380672499858)) (lf 8121147479)) (node (node (lf 12550627467) (lf 12080021550) (lf 12550627467) (lf 12550627467)) (node (lf 33539064487979) (lf 1044959918186889238) (lf 33539064487979) (lf 33539064487979)) (node (lf 69825364451415) (lf 7969849220534656024624) (lf 69825364451415) (lf 69825364451415)) (lf 3416479)) (node (node (lf 99517413531813) (lf 12214452278) (lf 99517413531813) (lf 99517413531813)) (node (lf 4228358177) (lf 1044959919931719728) (lf 4228358177) (lf 4228358177)) (lf 132506789404901) (lf 3244349)))) (node (node (node (node (lf 548899) (lf 3293511) (lf 548899) (lf 548899)) (node (lf 2751782949) (lf 12482887738) (lf 2751782949) (lf 2751782949)) (node (lf 14161633475) (lf 855787291548303420) (lf 14161633475) (lf 14161633475)) (lf 1958125)) (node (node (lf 13624369291) (lf 3506553) (lf 13624369291) (lf 13624369291)) (node (lf 91277957943849737030778894) (lf 1080989262411497556) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1679437) (lf 8191183109130111352846) (lf 1679437) (lf 1679437)) (lf 9445818464106941382832)) (node (node (lf 10182981059645284720644) (lf 15436144742) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 31339772796951) (lf 1022405085873045518) (lf 31339772796951) (lf 31339772796951)) (node (lf 135804250415255) (lf 7010591498306157215776) (lf 135804250415255) (lf 135804250415255)) (lf 1024123)) (node (node (lf 1220749) (lf 17046683694) (lf 1220749) (lf 1220749)) (node (lf 68723570860085) (lf 828750299010629664) (lf 68723570860085) (lf 68723570860085)) (node (lf 1859747) (lf 8191237177614407335996) (lf 1859747) (lf 1859747)) (lf 3326229))) (node (node (node (lf 172037) (lf 3211609) (lf 172037) (lf 172037)) (node (lf 15637749925) (lf 8486529196882861523002) (lf 15637749925) (lf 15637749925)) (node (lf 1026930679425286276) (lf 1022425980218163268) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 7584194605)) (node (node (lf 5301739535) (lf 3506559) (lf 5301739535) (lf 5301739535)) (node (lf 131953275011216) (lf 131956025983066) (lf 131953275011216) (lf 131953275011216)) (node (lf 44535523106831) (lf 6936768486617095995412) (lf 44535523106831) (lf 44535523106831)) (lf 2007219)) (node (node (lf 1253401) (lf 125352379449351) (lf 1253401) (lf 1253401)) (node (lf 105015642742935) (lf 140754333843470) (lf 105015642742935) (lf 105015642742935)) (node (lf 12691760790363645214744) (lf 1153040262600785952) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 17249050861)) (node (node (lf 4228079631) (lf 8412634130898297126964) (lf 4228079631) (lf 4228079631)) (node (lf 1135011022429913260) (lf 1022425978070679588) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1892455) (lf 1153043563685855302) (lf 1892455) (lf 1892455)) (lf 3375405))) (node (node (node (lf 598023) (lf 3506533) (lf 598023) (lf 598023)) (node (lf 24741897609229) (lf 1026932873280389196) (lf 24741897609229) (lf 24741897609229)) (node (lf 4899528773) (lf 140752723837016) (lf 4899528773) (lf 4899528773)) (lf 15906480301)) (node (node (lf 5436219409) (lf 12214255621) (lf 5436219409) (lf 5436219409)) (node (lf 12282388643) (lf 16107110512) (lf 12282388643) (lf 12282388643)) (node (lf 131955422724240) (lf 8191183113528157863958) (lf 131955422724240) (lf 131955422724240)) (lf 8389566549)) (node (node (lf 12416393365) (lf 11543412780) (lf 12416393365) (lf 12416393365)) (node (lf 8120639513) (lf 140752723279892) (lf 8120639513) (lf 8120639513)) (node (lf 14967070931) (lf 7010591507102250238000) (lf 14967070931) (lf 14967070931)) (lf 9445881521099734106334)) (node (node (lf 12013854883) (lf 131953475846196) (lf 12013854883) (lf 12013854883)) (node (lf 8523341883) (lf 1022418282294476848) (lf 8523341883) (lf 8523341883)) (lf 57731273498665) (lf 3522869))) (node (node (node (lf 1384593) (lf 3457393) (lf 1384593) (lf 1384593)) (node (lf 8707655931444491223180) (lf 1080990361923141710) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15638012101) (lf 1153003977508569102) (lf 15638012101) (lf 15638012101)) (lf 13577312605488510992464)) (node (node (lf 5570256915) (lf 1106004) (lf 5570256915) (lf 5570256915)) (node (lf 103916265447589) (lf 1022407284762116108) (lf 103916265447589) (lf 103916265447589)) (node (lf 64327403610133) (lf 7010591495007622332442) (lf 64327403610133) (lf 64327403610133)) (lf 8523800631)) (node (node (lf 120409073868939) (lf 12482723886) (lf 120409073868939) (lf 120409073868939)) (node (lf 94905178124558541550665754) (lf 1022408385213284378) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8523604059) (lf 1153043562209460272) (lf 8523604059) (lf 8523604059)) (lf 3178761)) (node (node (lf 8412526037914533249156) (lf 1135007169977679926) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4094107697) (lf 846777891659677752) (lf 4094107697) (lf 4094107697)) (lf 1049465172316979368) (lf 3408193)))) (node (node (node (node (lf 1138823) (lf 3457357) (lf 1138823) (lf 1138823)) (node (lf 3288670245) (lf 102262635135034) (lf 3288670245) (lf 3288670245)) (node (lf 55530505150531) (lf 1022435875286089788) (lf 55530505150531) (lf 55530505150531)) (lf 1958115)) (node (node (lf 9887652990688889487364) (lf 3375485) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3288719401) (lf 131949449314388) (lf 3288719401) (lf 3288719401)) (node (lf 12249124497688531386436) (lf 8191201123528620867598) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 958547)) (node (node (lf 1237015) (lf 16107233392) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407855638) (lf 828740403405979662) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 122609976533143) (lf 7010609512704666730528) (lf 122609976533143) (lf 122609976533143)) (lf 2072827)) (node (node (lf 2214813719) (lf 819754093462863924) (lf 2214813719) (lf 2214813719)) (node (lf 68723570810925) (lf 1022424878290599968) (lf 68723570810925) (lf 68723570810925)) (node (lf 107598678076773038304280612) (lf 1153040264479834172) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3326231))) (node (node (node (lf 1220741) (lf 3359067) (lf 1220741) (lf 1220741)) (node (lf 1400875) (lf 13690896460) (lf 1400875) (lf 1400875)) (node (lf 56630687899719) (lf 1044959921273897028) (lf 56630687899719) (lf 56630687899719)) (lf 8389501005)) (node (node (lf 9664848006) (lf 11543830572) (lf 9664848006) (lf 9664848006)) (node (lf 3691421747) (lf 1026940569861783642) (lf 3691421747) (lf 3691421747)) (node (lf 100949364644899552838074382) (lf 1153024868632461332) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 2056419)) (node (node (lf 5972893719) (lf 98967589650476) (lf 5972893719) (lf 5972893719)) (node (lf 9076653869361651925142) (lf 1022407285298987028) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564376776) (lf 6936768495413189017636) (lf 14564376776) (lf 14564376776)) (lf 14093884496544902529118)) (node (node (lf 6375530511) (lf 12080283700) (lf 6375530511) (lf 6375530511)) (node (lf 516155) (lf 1044959919126413348) (lf 516155) (lf 516155)) (node (lf 131407277777095) (lf 1153049062854688862) (lf 131407277777095) (lf 131407277777095)) (lf 3408175))) (node (node (node (lf 335897) (lf 3457383) (lf 335897) (lf 335897)) (node (lf 33538393350157) (lf 688206) (lf 33538393350157) (lf 33538393350157)) (node (lf 5436416069) (lf 140752723886174) (lf 5436416069) (lf 5436416069)) (lf 7584211023)) (node (node (lf 14026940559) (lf 12483354682) (lf 14026940559) (lf 14026940559)) (node (lf 1482805) (lf 17046683768) (lf 1482805) (lf 1482805)) (node (lf 6107603027) (lf 1153024868766679062) (lf 6107603027) (lf 6107603027)) (lf 7852433461)) (node (node (lf 14564139161) (lf 8855419034664868462636) (lf 14564139161) (lf 14564139161)) (node (lf 833265998702641304) (lf 1022408384944848918) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 122610245066907) (lf 7010609521500759752752) (lf 122610245066907) (lf 122610245066907)) (lf 9408965512754617893054)) (node (node (lf 55528894341157) (lf 8486529193584326639668) (lf 55528894341157) (lf 55528894341157)) (node (lf 140200551866551) (lf 1130506872374657072) (lf 140200551866551) (lf 140200551866551)) (lf 66528037642341) (lf 3522871))) (node (node (node (lf 1646761) (lf 3359091) (lf 1646761) (lf 1646761)) (node (lf 26941189349415) (lf 1026938369496236116) (lf 26941189349415) (lf 26941189349415)) (node (lf 1663051) (lf 6936696425724523053070) (lf 1663051) (lf 1663051)) (lf 132507192074417)) (node (node (lf 14161191059) (lf 8053751815) (lf 14161191059) (lf 14161191059)) (node (lf 134702591025317) (lf 1022420478901846028) (lf 134702591025317) (lf 134702591025317)) (node (lf 12544308436063486509076) (lf 1153024869035114522) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 17114783959)) (node (node (lf 12684894363) (lf 639022) (lf 12684894363) (lf 12684894363)) (node (lf 105015911276699) (lf 1022420479841370138) (lf 105015911276699) (lf 105015911276699)) (node (lf 8523604047) (lf 7969840217733447778360) (lf 8523604047) (lf 8523604047)) (lf 3293449)) (node (node (lf 56628540203047) (lf 981884782378696758) (lf 56628540203047) (lf 56628540203047)) (node (lf 11806195463340117327904) (lf 1022421581366280248) (lf 11806195463340117327904) (lf 11806195463340117327904)) (lf 893027) (lf 3522881))))) (node (node (node (node (node (lf 90119) (lf 3260741) (lf 90119) (lf 90119)) (node (lf 127005875314855) (lf 139650191573046) (lf 127005875314855) (lf 127005875314855)) (node (lf 1597507) (lf 1022435875017654328) (lf 1597507) (lf 1597507)) (lf 909387)) (node (node (lf 5033271307) (lf 3539315) (lf 5033271307) (lf 5033271307)) (node (lf 34637770711055) (lf 15301640276) (lf 34637770711055) (lf 34637770711055)) (node (lf 6107553867) (lf 6789194530728616263694) (lf 6107553867) (lf 6107553867)) (lf 141303419314353)) (node (node (lf 14161240211) (lf 14630469637) (lf 14161240211) (lf 14161240211)) (node (lf 6936804533563976614036) (lf 1022435872064864268) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103367511432038939215151174) (lf 6936768493214165762080) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 66528440295481)) (node (node (lf 1269901) (lf 14630469678) (lf 1269901) (lf 1269901)) (node (lf 9224218816401005428890) (lf 1022435873004388378) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 17047478486) (lf 1153025970560024632) (lf 17047478486) (lf 17047478486)) (lf 3293453))) (node (node (node (lf 1335435) (lf 3342673) (lf 1335435) (lf 1335435)) (node (lf 7046897705) (lf 981886981401952314) (lf 7046897705) (lf 7046897705)) (node (lf 97926681115941660810297348) (lf 140750105829436) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 2056395)) (node (node (lf 11610988683) (lf 3506557) (lf 11610988683) (lf 11610988683)) (node (lf 7583703057) (lf 14362280022) (lf 7583703057) (lf 7583703057)) (node (lf 14027432133) (lf 1153029266276384782) (lf 14027432133) (lf 14027432133)) (lf 811091)) (node (node (lf 118209782161559) (lf 16912523388) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015777091735) (lf 1022421578547707918) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076770979996205891734) (lf 7305793446681575456800) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1711436586065756268)) (node (node (lf 4228128791) (lf 8855256909476329340980) (lf 4228128791) (lf 4228128791)) (node (lf 12685107373) (lf 1044959918857977888) (lf 12685107373) (lf 12685107373)) (node (lf 128108474179749) (lf 1153035866567475262) (lf 128108474179749) (lf 128108474179749)) (lf 3227941))) (node (node (node (lf 319495) (lf 3539291) (lf 319495) (lf 319495)) (node (lf 3154468875) (lf 126457528238156) (lf 3154468875) (lf 3154468875)) (node (lf 127008023060679) (lf 140752723689542) (lf 127008023060679) (lf 127008023060679)) (lf 16175177933)) (node (node (lf 3288473615) (lf 12080021509) (lf 3288473615) (lf 3288473615)) (node (lf 3959840787) (lf 15301804132) (lf 3959840787) (lf 3959840787)) (node (lf 12396716465226405969936) (lf 6493974572352735019030) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 9224480056518695862450)) (node (node (lf 5972959257) (lf 9297996777246626889772) (lf 5972959257) (lf 5972959257)) (node (lf 31339772813353) (lf 1022421578950361108) (lf 31339772813353) (lf 31339772813353)) (node (lf 14564262040) (lf 6789194543922755797030) (lf 14564262040) (lf 14564262040)) (lf 141304358953183)) (node (node (lf 270353) (lf 117659824472116) (lf 270353) (lf 270353)) (node (lf 516143) (lf 1022421580158320678) (lf 516143) (lf 516143)) (lf 9076870068535266394310) (lf 3309873))) (node (node (node (lf 1253511) (lf 3457387) (lf 1253511) (lf 1253511)) (node (lf 97318390292645) (lf 14630469710) (lf 97318390292645) (lf 97318390292645)) (node (lf 7047159881) (lf 6936804511016068513804) (lf 7047159881) (lf 7047159881)) (lf 8523735087)) (node (node (lf 14027071633) (lf 638981) (lf 14027071633) (lf 14027071633)) (node (lf 33538661720085) (lf 1135039055815180400) (lf 33538661720085) (lf 33538661720085)) (node (lf 14430134419) (lf 6789122479731647971354) (lf 14430134419) (lf 14430134419)) (lf 2023543)) (node (node (lf 6107389979) (lf 138550008840236) (lf 6107389979) (lf 6107389979)) (node (lf 101716906541208) (lf 1022425977131155478) (lf 101716906541208) (lf 101716906541208)) (node (lf 16913219788) (lf 8191201142220318539824) (lf 16913219788) (lf 16913219788)) (lf 17249042672)) (node (node (lf 99517413499043) (lf 1080962874669400116) (lf 99517413499043) (lf 99517413499043)) (node (lf 17047216310) (lf 1022431476434206768) (lf 17047216310) (lf 17047216310)) (lf 66528037642281) (lf 3473723)))) (node (node (node (node (lf 548875) (lf 3211591) (lf 548875) (lf 548875)) (node (lf 8486322021408760414342) (lf 9298239977124063477814) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14161584323) (lf 140749837393976) (lf 14161584323) (lf 14161584323)) (lf 1007659)) (node (node (lf 11476787339) (lf 3424633) (lf 11476787339) (lf 11476787339)) (node (lf 91277957880799342247591950) (lf 16912449620) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 14698504387) (lf 6936804512115580141582) (lf 14698504387) (lf 14698504387)) (lf 9445818464107210014896)) (node (node (lf 10182836929063844724740) (lf 15301910628) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9002857884217955877012) (lf 1022398488803180558) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122610110881943) (lf 8191147090228696973344) (lf 122610110881943) (lf 122610110881943)) (lf 13872496543863466033208)) (node (node (lf 12684894349) (lf 16107044910) (lf 12684894349) (lf 12684894349)) (node (lf 4094124077) (lf 1022408385615937568) (lf 4094124077) (lf 4094124077)) (node (lf 1876195) (lf 1153043562746331192) (lf 1876195) (lf 1876195)) (lf 3227925))) (node (node (node (lf 1597603) (lf 3473749) (lf 1597603) (lf 1597603)) (node (lf 15637749927) (lf 12483231802) (lf 15637749927) (lf 15637749927)) (node (lf 125907840311491) (lf 140750239850558) (lf 125907840311491) (lf 125907840311491)) (lf 7584194661)) (node (node (lf 7527046280383705464964) (lf 3408255) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318323159184) (lf 1026938370838528086) (lf 97318323159184) (lf 97318323159184)) (node (lf 13758931085) (lf 1153043559927758862) (lf 13758931085) (lf 13758931085)) (lf 2023669)) (node (node (lf 7896026202252887867526) (lf 17046683655) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 135802102669463) (lf 1022435872199081998) (lf 135802102669463) (lf 135802102669463)) (node (lf 66526426882133) (lf 8560226086891635212320) (lf 66526426882133) (lf 66526426882133)) (lf 14020088513050675347516)) (node (node (lf 1812127759) (lf 9297996781644673400884) (lf 1812127759) (lf 1812127759)) (node (lf 139100905971885) (lf 1022418281489170468) (lf 139100905971885) (lf 139100905971885)) (node (lf 8707908163813707907236) (lf 8191327254005001420868) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3211559))) (node (node (node (lf 1368199) (lf 3391845) (lf 1368199) (lf 1368199)) (node (lf 12550758563) (lf 139651667968076) (lf 12550758563) (lf 12550758563)) (node (lf 8486466154191170060422) (lf 999917871176597592) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 15906676909)) (node (node (lf 5435957261) (lf 1026919677798285319) (lf 5435957261) (lf 5435957261)) (node (lf 12148170915) (lf 15436021862) (lf 12148170915) (lf 12148170915)) (node (lf 114912656949392) (lf 8191147084731138834454) (lf 114912656949392) (lf 114912656949392)) (lf 8121131093)) (node (node (lf 12416393367) (lf 11543363628) (lf 12416393367) (lf 12416393367)) (node (lf 8120639541) (lf 1022435872601735188) (lf 8120639541) (lf 8120639541)) (node (lf 12765696389844702937114) (lf 8560118003799113007142) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 141304358756543)) (node (node (lf 3422871587) (lf 8855419039062914973748) (lf 3422871587) (lf 3422871587)) (node (lf 4228341815) (lf 1022435873809694758) (lf 4228341815) (lf 4228341815)) (lf 1908841) (lf 3391797))) (node (node (node (lf 1253509) (lf 3375473) (lf 1253509) (lf 1253509)) (node (lf 103915460010125) (lf 983118) (lf 103915460010125) (lf 103915460010125)) (node (lf 15638012103) (lf 6789077437138304417806) (lf 15638012103) (lf 15638012103)) (lf 17114718439)) (node (node (lf 1812111379) (lf 688133) (lf 1812111379) (lf 1812111379)) (node (lf 103916265447603) (lf 1022399588180606988) (lf 103916265447603) (lf 103916265447603)) (node (lf 48933972369429) (lf 7010555466210603302938) (lf 48933972369429) (lf 48933972369429)) (lf 8121147447)) (node (node (lf 14698111115) (lf 837769590141796398) (lf 14698111115) (lf 14698111115)) (node (lf 33539064487963) (lf 140752723296278) (lf 33539064487963) (lf 33539064487963)) (node (lf 6376087639) (lf 1153025970023153712) (lf 6376087639) (lf 6376087639)) (lf 3514795)) (node (node (lf 125906229502117) (lf 12214501430) (lf 125906229502117) (lf 125906229502117)) (node (lf 4228325425) (lf 140749300326448) (lf 4228325425) (lf 4228325425)) (lf 1080992019110461640) (lf 3309885)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342663) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288670247) (lf 102262635085882) (lf 3288670247) (lf 3288670247)) (node (lf 8338874188302428700867) (lf 1022424880169648188) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1941731)) (node (node (lf 7453250302387237781643) (lf 3539321) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1450033) (lf 125352379449428) (lf 1450033) (lf 1450033)) (node (lf 44535388921869) (lf 1153022669206519822) (lf 44535388921869) (lf 44535388921869)) (lf 9445818463007429755056)) (node (node (lf 12147925139) (lf 16107044869) (lf 12147925139) (lf 12147925139)) (node (lf 31339772698647) (lf 1022407284896333838) (lf 31339772698647) (lf 31339772698647)) (node (lf 122609976631495) (lf 7969822190140798730272) (lf 122609976631495) (lf 122609976631495)) (lf 1040507)) (node (node (lf 1548437) (lf 131949449314350) (lf 1548437) (lf 1548437)) (node (lf 4094074925) (lf 1022418281220735008) (lf 4094074925) (lf 4094074925)) (node (lf 1876069) (lf 1153029269363392572) (lf 1876069) (lf 1876069)) (lf 3162391))) (node (node (node (lf 303109) (lf 3227993) (lf 303109) (lf 303109)) (node (lf 12416589993) (lf 9298185936127558189114) (lf 12416589993) (lf 12416589993)) (node (lf 1026932878448541828) (lf 1022431477776384068) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 8389501029)) (node (node (lf 5301985295) (lf 3539327) (lf 5301985295) (lf 5301985295)) (node (lf 131953274978448) (lf 14630715482) (lf 131953274978448) (lf 131953274978448)) (node (lf 52232238784527) (lf 7010555462912068419604) (lf 52232238784527) (lf 52232238784527)) (lf 2023651)) (node (node (lf 1677910037) (lf 11543101484) (lf 1677910037) (lf 1677910037)) (node (lf 135802505322663) (lf 1022399588717477908) (lf 135802505322663) (lf 135802505322663)) (node (lf 103972048106303450790821912) (lf 1153043561135718432) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 17249050813)) (node (node (lf 6375563279) (lf 12080234548) (lf 6375563279) (lf 6375563279)) (node (lf 1564735) (lf 1022431475628900388) (lf 1564735) (lf 1564735)) (node (lf 57731273252903) (lf 1153043564356943952) (lf 57731273252903) (lf 57731273252903)) (lf 3391789))) (node (node (node (lf 204817) (lf 3359079) (lf 204817) (lf 204817)) (node (lf 33538124898317) (lf 8855473095452583051340) (lf 33538124898317) (lf 33538124898317)) (node (lf 5436416071) (lf 140751984877656) (lf 5436416071) (lf 5436416071)) (lf 1957999)) (node (node (lf 9731956877) (lf 12214255623) (lf 9731956877) (lf 9731956877)) (node (lf 12282388627) (lf 138554572243056) (lf 12282388627) (lf 12282388627)) (node (lf 1080978823225868432) (lf 7010609507207108591638) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 8389566517)) (node (node (lf 14563877013) (lf 1135001672419541036) (lf 14563877013) (lf 14563877013)) (node (lf 94300641405253634983526424) (lf 1022401787874983958) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 14967070923) (lf 7969822198936891752496) (lf 14967070923) (lf 14967070923)) (lf 9445881521099734106302)) (node (node (lf 8338730055520019054755) (lf 12080578612) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4228309039) (lf 846773493613166640) (lf 4228309039) (lf 4228309039)) (lf 66528037642343) (lf 3408183))) (node (node (node (lf 1646737) (lf 3482023) (lf 1646737) (lf 1646737)) (node (lf 8707709976289488486540) (lf 126451891093582) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14564335817) (lf 7231817309306648477710) (lf 14564335817) (lf 14564335817)) (lf 13577312605488510992432)) (node (node (lf 10134659219) (lf 125351037140999) (lf 10134659219) (lf 10134659219)) (node (lf 103916265447573) (lf 1022408384273760268) (lf 103916265447573) (lf 103916265447573)) (node (lf 12544308436063486623812) (lf 7969822186842263846938) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 7986798647)) (node (node (lf 981886983751221386) (lf 13690830894) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 94905178124558541550600218) (lf 1022413882771505178) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 69825364418639) (lf 7010609525898806263864) (lf 69825364418639) (lf 69825364418639)) (lf 3211529)) (node (node (lf 8412526040113556504708) (lf 117659958689846) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4094107681) (lf 1022420481854636088) (lf 4094107681) (lf 4094107681)) (lf 1080992019110232232) (lf 3440961)))) (node (node (node (node (lf 1204359) (lf 3359055) (lf 1204359) (lf 1204359)) (node (lf 3825541157) (lf 1135009369000935482) (lf 3825541157) (lf 3825541157)) (node (lf 46734412161093) (lf 1022439173821022268) (lf 46734412161093) (lf 46734412161093)) (lf 1958091)) (node (node (lf 9887797105876965343236) (lf 3391869) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3288719377) (lf 119861129461846) (lf 3288719377) (lf 3288719377)) (node (lf 12248998395249496195084) (lf 1153024868229808142) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 958515)) (node (node (lf 5838921751) (lf 983045) (lf 5838921751) (lf 5838921751)) (node (lf 93696104730989123407757334) (lf 1022418280012775438) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804116066455) (lf 1153024869437767712) (lf 135804116066455) (lf 135804116066455)) (lf 2089211)) (node (node (lf 2214813711) (lf 819754093865517108) (lf 2214813711) (lf 2214813711)) (node (lf 11658900734477227950124) (lf 1022425977802244128) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 107598678076771388835266596) (lf 1153043563014766652) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3408159))) (node (node (node (lf 1351813) (lf 3391835) (lf 1351813) (lf 1351813)) (node (lf 3154485291) (lf 1080976068271833164) (lf 3154485291) (lf 3154485291)) (node (lf 56630687948871) (lf 140752723673156) (lf 56630687948871) (lf 56630687948871)) (lf 8389500973)) (node (node (lf 9597698182) (lf 1080958476085460999) (lf 9597698182) (lf 9597698182)) (node (lf 3959857203) (lf 1035947769116541018) (lf 3959857203) (lf 3959857203)) (node (lf 1712209) (lf 1153025968144105492) (lf 1712209) (lf 1712209)) (lf 2056403)) (node (node (lf 2214797333) (lf 8855247897879028072492) (lf 2214797333) (lf 2214797333)) (node (lf 9076626847213796245654) (lf 1022408384810631188) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311374549144) (lf 8560081973902582349860) (lf 119311374549144) (lf 119311374549144)) (lf 14093884496544902529086)) (node (node (lf 10551960982613844508686) (lf 1026919677798547508) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 8523341883) (lf 140752723410980) (lf 8523341883) (lf 8523341883)) (lf 135805324288199) (lf 3440943))) (node (node (node (lf 598041) (lf 3309929) (lf 598041) (lf 598041)) (node (lf 33538124849165) (lf 131948912214094) (lf 33538124849165) (lf 33538124849165)) (node (lf 5973286981) (lf 140753059471464) (lf 5973286981) (lf 5973286981)) (lf 7584210991)) (node (node (lf 10805715085) (lf 13690830853) (lf 10805715085) (lf 10805715085)) (node (lf 29140480991253) (lf 139654889193596) (lf 29140480991253) (lf 29140480991253)) (node (lf 6107619411) (lf 1153025968278323222) (lf 6107619411) (lf 6107619411)) (lf 16980549861)) (node (node (lf 7969822190145161576596) (lf 125355869110316) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 101717040857256) (lf 1022413882503069718) (lf 101717040857256) (lf 101717040857256)) (node (lf 9224371956382669815962) (lf 7231970450385677025328) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 141304359002353)) (node (node (lf 88253503491431971867082756) (lf 8855464075059188760628) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12819316918) (lf 855780692867924016) (lf 12819316918) (lf 12819316918)) (lf 62129454227529) (lf 3277113))) (node (node (node (lf 7379454317793767374980) (lf 3391859) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 34637904994343) (lf 1035945568885194836) (lf 34637904994343) (lf 34637904994343)) (node (lf 5302231115) (lf 7010483402019495477262) (lf 5302231115) (lf 5302231115)) (lf 141303419363505)) (node (node (lf 10403111059) (lf 9060679764) (lf 10403111059) (lf 10403111059)) (node (lf 134702591025301) (lf 1022421578413490188) (lf 134702591025301) (lf 134702591025301)) (node (lf 1761367) (lf 1153025968546758682) (lf 1761367) (lf 1761367)) (lf 17114783927)) (node (node (lf 1319067) (lf 8053702702) (lf 1319067) (lf 1319067)) (node (lf 105015911211163) (lf 1022421579353014298) (lf 105015911211163) (lf 105015911211163)) (node (lf 140202699612375) (lf 8191201146618365050936) (lf 140202699612375) (lf 140202699612375)) (lf 3326217)) (node (node (lf 88858040197222780681601030) (lf 125356540198966) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1441185969646010416) (lf 1022424879901212728) (lf 1441185969646010416) (lf 1441185969646010416)) (lf 1007725) (lf 3547567))))) (node (node (node (node (node (lf 155655) (lf 3293509) (lf 155655) (lf 155655)) (node (lf 127005875298467) (lf 8486529194683838267446) (lf 127005875298467) (lf 127005875298467)) (node (lf 4765294659) (lf 1044959920468590648) (lf 4765294659) (lf 4765294659)) (lf 909355)) (node (node (lf 9597722763) (lf 3252619) (lf 9597722763) (lf 9597722763)) (node (lf 61026049777679) (lf 15435874388) (lf 61026049777679) (lf 61026049777679)) (node (lf 6107521091) (lf 6936768483318561112078) (lf 6107521091) (lf 6107521091)) (lf 132506789224625)) (node (node (lf 7748434236364146507923) (lf 14630821978) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857885867424759972) (lf 1022439170599796748) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103367511432038939215151126) (lf 7010555469509138186272) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 66527500640313)) (node (node (lf 1548443) (lf 1080983764853276718) (lf 1548443) (lf 1548443)) (node (lf 9224227823600260169882) (lf 1044959918455324698) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 827491) (lf 1153029269094957112) (lf 827491) (lf 827491)) (lf 3326221))) (node (node (node (lf 1597579) (lf 3375445) (lf 1597579) (lf 1597579)) (node (lf 11342766245) (lf 125356808634426) (lf 11342766245) (lf 11342766245)) (node (lf 97926681115943860034904068) (lf 1022424880303865918) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 1663147)) (node (node (lf 13758472331) (lf 3539325) (lf 13758472331) (lf 13758472331)) (node (lf 91882494582086001678942224) (lf 138552827412566) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 114912724033677) (lf 1153030365788028942) (lf 114912724033677) (lf 114912724033677)) (lf 811059)) (node (node (lf 118209782145171) (lf 16912539772) (lf 118209782145171) (lf 118209782145171)) (node (lf 135802505339063) (lf 1022424877082640398) (lf 135802505339063) (lf 135802505339063)) (node (lf 9076798002144061472918) (lf 8560172043696106668064) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 14020088513050675347516)) (node (node (lf 6375612439) (lf 819754096281436212) (lf 6375612439) (lf 6375612439)) (node (lf 139100906021037) (lf 140752723378208) (lf 139100906021037) (lf 139100906021037)) (node (lf 134705543946405) (lf 1153040264614051902) (lf 134705543946405) (lf 134705543946405)) (lf 3260709))) (node (node (node (lf 581639) (lf 3318163) (lf 581639) (lf 581639)) (node (lf 11611234467) (lf 131955086458956) (lf 11611234467) (lf 11611234467)) (node (lf 127008023044291) (lf 1022435876628267088) (lf 127008023044291) (lf 127008023044291)) (lf 16175177901)) (node (node (lf 5435957263) (lf 12080685108) (lf 5435957263) (lf 5435957263)) (node (lf 92484965266054652776169490) (lf 138553766936676) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 132505178579145) (lf 6789122477532624715798) (lf 132505178579145) (lf 132505178579145)) (lf 2007157)) (node (node (lf 5973155865) (lf 112161729380396) (lf 5973155865) (lf 5973155865)) (node (lf 66524279136309) (lf 1022424877485293588) (lf 66524279136309) (lf 66524279136309)) (node (lf 1794139) (lf 6936768496512700645414) (lf 1794139) (lf 1794139)) (lf 141304358953151)) (node (node (lf 10805772432) (lf 119858847760436) (lf 10805772432) (lf 10805772432)) (node (lf 8523341871) (lf 1022424878693253158) (lf 8523341871) (lf 8523341871)) (lf 9076870068535266394278) (lf 3277107))) (node (node (node (lf 1384583) (lf 3506539) (lf 1384583) (lf 1384583)) (node (lf 95119232770189) (lf 119854821228622) (lf 95119232770189) (lf 95119232770189)) (node (lf 13490512069) (lf 1153043559793541132) (lf 13490512069) (lf 13490512069)) (lf 7449731119)) (node (node (lf 14027202705) (lf 1089614) (lf 14027202705) (lf 14027202705)) (node (lf 93091568025198314593337380) (lf 124807724097604) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14698569923) (lf 7010483408616565243930) (lf 14698569923) (lf 14698569923)) (lf 8523817079)) (node (node (lf 12550627475) (lf 139649520484396) (lf 12550627475) (lf 12550627475)) (node (lf 1531963) (lf 1022431474689376278) (lf 1531963) (lf 1531963)) (node (lf 1826911) (lf 8560136023695180660784) (lf 1826911) (lf 1826911)) (lf 3162371)) (node (node (lf 125905692565667) (lf 102266795671606) (lf 125905692565667) (lf 125905692565667)) (node (lf 4228358201) (lf 1022435874480783408) (lf 4228358201) (lf 4228358201)) (lf 108807751456828358694338600) (lf 3506491)))) (node (node (node (node (lf 286739) (lf 3227975) (lf 286739) (lf 286739)) (node (lf 1035927981128999046) (lf 112162668904506) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 13624729795) (lf 855787289937690684) (lf 13624729795) (lf 13624729795)) (lf 614443)) (node (node (lf 13624270987) (lf 3449251) (lf 13624270987) (lf 13624270987)) (node (lf 91277957943850287122169870) (lf 17046683732) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14698504331) (lf 7010591488410552565774) (lf 14698504331) (lf 14698504331)) (lf 8892402629997261095088)) (node (node (lf 10182981044251920580612) (lf 15301640199) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9002857885867424645268) (lf 1022399588314824718) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804250415303) (lf 1153018272367902752) (lf 135804250415303) (lf 135804250415303)) (lf 113643491687329514818043960)) (node (node (lf 1319053) (lf 983086) (lf 1319053) (lf 1319053)) (node (lf 8389107771) (lf 792721501991600160) (lf 8389107771) (lf 8389107771)) (node (lf 1892579) (lf 7969849227131725791292) (lf 1892579) (lf 1892579)) (lf 3277077))) (node (node (node (lf 7158066364012550996100) (lf 3490133) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879653541) (lf 138550948364346) (lf 11879653541) (lf 11879653541)) (node (lf 918844288368394372) (lf 140752723623998) (lf 918844288368394372) (lf 918844288368394372)) (lf 8389533805)) (node (node (lf 1171471) (lf 3441023) (lf 1171471) (lf 1171471)) (node (lf 131953275011240) (lf 125358956118106) (lf 131953275011240) (lf 131953275011240)) (node (lf 8707800064226900869260) (lf 1153049057485979662) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2007267)) (node (node (lf 963870386017198214) (lf 17046757502) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 105015642841239) (lf 1044959917650018318) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526426865737) (lf 8191327234213792120864) (lf 66526426865737) (lf 66526426865737)) (lf 17249050869)) (node (node (lf 4228079639) (lf 918833285667848244) (lf 4228079639) (lf 4228079639)) (node (lf 16980091061) (lf 1022420480512458788) (lf 16980091061) (lf 16980091061)) (node (lf 9003056068993060733092) (lf 1153040265016705092) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3227943))) (node (node (node (lf 1630343) (lf 3424613) (lf 1630343) (lf 1630343)) (node (lf 12550758539) (lf 8486529206778466173004) (lf 12550758539) (lf 12550758539)) (node (lf 1035945575395639430) (lf 1044959922616074328) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16980484301)) (node (node (lf 3288604689) (lf 1035926877187244039) (lf 3288604689) (lf 3288604689)) (node (lf 12148170899) (lf 138553901154406) (lf 12148170899) (lf 12148170899)) (node (lf 1080978823225868432) (lf 6936804516513626652694) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 8121131061)) (node (node (lf 14563877015) (lf 94566053691436) (lf 14563877015) (lf 14563877015)) (node (lf 66524279119913) (lf 1022439171136667668) (lf 66524279119913) (lf 66524279119913)) (node (lf 12765696388194831515674) (lf 1153043561538371622) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 140204310257855)) (node (node (lf 11208532131) (lf 125356405981236) (lf 11208532131) (lf 11208532131)) (node (lf 69823216705591) (lf 1044959919260631078) (lf 69823216705591) (lf 69823216705591)) (lf 62129454243941) (lf 3424565))) (node (node (node (lf 1384581) (lf 3408241) (lf 1384581) (lf 1384581)) (node (lf 6936768500368374268044) (lf 16912449614) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14027399365) (lf 6936651389728249266190) (lf 14027399365) (lf 14027399365)) (lf 1974385)) (node (node (lf 3422724115) (lf 1089620) (lf 3422724115) (lf 3422724115)) (node (lf 101716973740197) (lf 1022401787203895308) (lf 101716973740197) (lf 101716973740197)) (node (lf 46734814781461) (lf 8191147086930162090010) (lf 46734814781461) (lf 46734814781461)) (lf 8523800679)) (node (node (lf 14698373275) (lf 12214255662) (lf 14698373275) (lf 14698373275)) (node (lf 32439015923739) (lf 1022405086678351898) (lf 32439015923739) (lf 32439015923739)) (node (lf 69825364451407) (lf 8191327243009885143088) (lf 69825364451407) (lf 69825364451407)) (lf 3547567)) (node (node (lf 6641602578041397330052) (lf 1026920777310175286) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4228325409) (lf 140752723509296) (lf 4228325409) (lf 4228325409)) (lf 1080992019110461608) (lf 3350935)))) (node (node (node (node (lf 1138821) (lf 3375437) (lf 1138821) (lf 1138821)) (node (lf 3825541159) (lf 12482936890) (lf 3825541159) (lf 3825541159)) (node (lf 1613893) (lf 1022431477239513148) (lf 1613893) (lf 1613893)) (lf 1941707)) (node (node (lf 1155085) (lf 3187075) (lf 1155085) (lf 1155085)) (node (lf 3288719405) (lf 1080990361923141716) (lf 3288719405) (lf 3288719405)) (node (lf 44535388872717) (lf 7010609502809062080526) (lf 44535388872717) (lf 44535388872717)) (lf 974965)) (node (node (lf 12147957909) (lf 16107217008) (lf 12147957909) (lf 12147957909)) (node (lf 65424767508503) (lf 1022408384407977998) (lf 65424767508503) (lf 65424767508503)) (node (lf 122609976631447) (lf 8191183119025716002848) (lf 122609976631447) (lf 122609976631447)) (lf 1007707)) (node (node (lf 1548429) (lf 6863008549512073887796) (lf 1548429) (lf 1548429)) (node (lf 8389107765) (lf 1022420480244023328) (lf 8389107765) (lf 8389107765)) (node (lf 57731139018789) (lf 1153035866433257532) (lf 57731139018789) (lf 57731139018789)) (lf 3211543))) (node (node (node (lf 565253) (lf 3277145) (lf 565253) (lf 565253)) (node (lf 15637815465) (lf 13690847308) (lf 15637815465) (lf 15637815465)) (node (lf 1026932878649892996) (lf 1022435875822960708) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 7315693645)) (node (node (lf 79174434898054) (lf 11543085061) (lf 79174434898054) (lf 79174434898054)) (node (lf 1080961228892078224) (lf 138553095848026) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 100949364644900102929465414) (lf 6936804515414115024916) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 2023635)) (node (node (lf 2214797335) (lf 6862999537914772619308) (lf 2214797335) (lf 2214797335)) (node (lf 135801968320663) (lf 1022401787740766228) (lf 135801968320663) (lf 135801968320663)) (node (lf 12691900403601495359512) (lf 1153049058693939232) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 9445872513900345131196)) (node (node (lf 6375858203) (lf 1035926877187457076) (lf 6375858203) (lf 6375858203)) (node (lf 4228341815) (lf 1022435873675477028) (lf 4228341815) (lf 4228341815)) (node (lf 108203214782563847118798886) (lf 1153043564893814872) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3457325))) (node (node (node (lf 335889) (lf 3408231) (lf 335889) (lf 335889)) (node (lf 33538393350181) (lf 1035940072535146572) (lf 33538393350181) (lf 33538393350181)) (node (lf 5973286983) (lf 1044959923018727518) (lf 5973286983) (lf 5973286983)) (lf 7584211047)) (node (node (lf 10805715087) (lf 12214919222) (lf 10805715087) (lf 10805715087)) (node (lf 12550824099) (lf 139654083887216) (lf 12550824099) (lf 12550824099)) (node (lf 1728595) (lf 7231970436092025864214) (lf 1728595) (lf 1728595)) (lf 7852564565)) (node (node (lf 12416458905) (lf 117659287601196) (lf 12416458905) (lf 12416458905)) (node (lf 101717107974313) (lf 1022405086409916438) (lf 101717107974313) (lf 101717107974313)) (node (lf 14967070875) (lf 8191183127821809025072) (lf 14967070875) (lf 14967070875)) (lf 9445881521099733975230)) (node (node (lf 1351717) (lf 138550545711156) (lf 1351717) (lf 1351717)) (node (lf 8523341879) (lf 1022420481317765168) (lf 8523341879) (lf 8523341879)) (lf 62129454243913) (lf 3424567))) (node (node (node (lf 1384601) (lf 3506545) (lf 1384601) (lf 1384601)) (node (lf 8707709974640019669132) (lf 131949449314382) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15638077641) (lf 6493974567954688507918) (lf 15638077641) (lf 15638077641)) (lf 13577312605488510795824)) (node (node (lf 10403094675) (lf 125353386082388) (lf 10403094675) (lf 10403094675)) (node (lf 134702859493557) (lf 1022413881831981068) (lf 134702859493557) (lf 134702859493557)) (node (lf 12544308436063486623764) (lf 1153022670011826202) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 7986667575)) (node (node (lf 10805797013) (lf 112158239719470) (lf 10805797013) (lf 10805797013)) (node (lf 94905178124557991190806554) (lf 828747000475746330) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6376054863) (lf 7231970454783723536440) (lf 6376054863) (lf 6376054863)) (lf 3227913)) (node (node (lf 1368103) (lf 963870383869182006) (lf 1368103) (lf 1368103)) (node (lf 4094042145) (lf 846777893270290488) (lf 4094042145) (lf 4094042145)) (lf 1080992018976014504) (lf 3473729)))) (node (node (node (node (lf 1335431) (lf 3457359) (lf 1335431) (lf 1335431)) (node (lf 7046766629) (lf 117660227125306) (lf 7046766629) (lf 7046766629)) (node (lf 55531042086981) (lf 1044959920737026108) (lf 55531042086981) (lf 55531042086981)) (lf 1958059)) (node (node (lf 81000834017446539126980612) (lf 3416479) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7583703087) (lf 125358687682646) (lf 7583703087) (lf 7583703087)) (node (lf 12249124497688531386380) (lf 7969849201842958352398) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 974947)) (node (node (lf 84023517546404981246148614) (lf 1089656) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93696104730988573316399126) (lf 828740405016592398) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9076798002144061571270) (lf 7305766425083811184672) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2056411)) (node (node (lf 4228128795) (lf 8043600170231632674868) (lf 4228128795) (lf 4228128795)) (node (lf 103916399665325) (lf 1022431475360464928) (lf 103916399665325) (lf 103916399665325)) (node (lf 130307766132901) (lf 1153049060572987452) (lf 130307766132901) (lf 130307766132901)) (lf 3522847))) (node (node (node (lf 1613957) (lf 3440987) (lf 1613957) (lf 1613957)) (node (lf 3959791659) (lf 117661435084876) (lf 3959791659) (lf 3959791659)) (node (lf 98530627489893313900199942) (lf 1022431477910601798) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 7315497005)) (node (node (lf 1187857) (lf 1089582) (lf 1187857) (lf 1187857)) (node (lf 3959873587) (lf 1080983765390327898) (lf 3959873587) (lf 3959873587)) (node (lf 62127843434573) (lf 1153040261795479572) (lf 62127843434573) (lf 62127843434573)) (lf 1859795)) (node (node (lf 3825410069) (lf 9297969755648862617644) (lf 3825410069) (lf 3825410069)) (node (lf 9076653868811560468630) (lf 1022413882368851988) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564376728) (lf 8560118002699601379364) (lf 14564376728) (lf 14564376728)) (lf 14093884496544902398014)) (node (node (lf 10551960982613844475918) (lf 1080962874132299828) (lf 10551960982613844475918) (lf 10551960982613844475918)) (node (lf 4228309039) (lf 1022413883576811558) (lf 4228309039) (lf 4228309039)) (lf 135805324288167) (lf 3457327))) (node (node (node (lf 598057) (lf 3359083) (lf 598057) (lf 598057)) (node (lf 59926403915789) (lf 8053751886) (lf 59926403915789) (lf 59926403915789)) (node (lf 7047028805) (lf 1152999579327774732) (lf 7047028805) (lf 7047028805)) (lf 8523735143)) (node (node (lf 11879456909) (lf 13691297868) (lf 11879456909) (lf 11879456909)) (node (lf 33538930286629) (lf 8855473108646722584676) (lf 33538930286629) (lf 33538930286629)) (node (lf 6107586579) (lf 1153040261929697302) (lf 6107586579) (lf 6107586579)) (lf 16980549813)) (node (node (lf 1269787) (lf 126455380754476) (lf 1269787) (lf 1269787)) (node (lf 101717040857240) (lf 1022418280549646358) (lf 101717040857240) (lf 101717040857240)) (node (lf 1794253) (lf 7305757426680649449520) (lf 1794253) (lf 1794253)) (lf 141304291885296)) (node (node (lf 88255274378863047984037892) (lf 1026919679140855860) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 139650796044470) (lf 1022421580829409328) (lf 139650796044470) (lf 139650796044470)) (lf 66527500738633) (lf 3359035))) (node (node (node (lf 1138699) (lf 3424627) (lf 1138699) (lf 1138699)) (node (lf 26941189316623) (lf 117655797940308) (lf 26941189316623) (lf 26941189316623)) (node (lf 5167996995) (lf 1153009475066789902) (lf 5167996995) (lf 5167996995)) (lf 132507191877809)) (node (node (lf 12013723795) (lf 14362386518) (lf 12013723795) (lf 12013723795)) (node (lf 134702859460773) (lf 1022424876948422668) (lf 134702859460773) (lf 134702859460773)) (node (lf 48934106587159) (lf 7969876230037792391194) (lf 48934106587159) (lf 48934106587159)) (lf 16577781975)) (node (node (lf 10403094669) (lf 688174) (lf 10403094669) (lf 10403094669)) (node (lf 9224227824150620029098) (lf 1022424877887946778) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14967062742) (lf 8560136028093227171896) (lf 14967062742) (lf 14967062742)) (lf 3195149)) (node (node (lf 88859811084653856798556166) (lf 131953610063926) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1441185969646010400) (lf 1022425979412856888) (lf 1441185969646010400) (lf 1441185969646010400)) (lf 893003) (lf 3178821))))) (node (node (node (node (node (lf 548871) (lf 3342661) (lf 548871) (lf 548871)) (node (lf 819747502366670982) (lf 8855464076158700388406) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 13356277955) (lf 140749837197368) (lf 13356277955) (lf 13356277955)) (lf 811083)) (node (node (lf 10403029131) (lf 3375481) (lf 10403029131) (lf 10403029131)) (node (lf 91276186993368266130636814) (lf 16107044948) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 13758980291) (lf 8191147080333092323342) (lf 13758980291) (lf 13758980291)) (lf 141303419117745)) (node (node (lf 1220629) (lf 14630469639) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424759956) (lf 1044959917515800588) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103367511405016791359471638) (lf 7231916398394055458848) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 13872496543863466164312)) (node (node (lf 12684894357) (lf 119854821228590) (lf 12684894357) (lf 12684894357)) (node (lf 1548349) (lf 140752723329050) (lf 1548349) (lf 1548349)) (node (lf 843875) (lf 8191327247407931654200) (lf 843875) (lf 843875)) (lf 3178773))) (node (node (node (lf 1335443) (lf 3391829) (lf 1335443) (lf 1335443)) (node (lf 11879653543) (lf 126456320278586) (lf 11879653543) (lf 11879653543)) (node (lf 112713432342723) (lf 1022431477373730878) (lf 112713432342723) (lf 112713432342723)) (lf 9224444023323630321834)) (node (node (lf 11611021453) (lf 3359103) (lf 11611021453) (lf 11611021453)) (node (lf 132503030833321) (lf 139652339056726) (lf 132503030833321) (lf 132503030833321)) (node (lf 14027432077) (lf 8191327224318187470862) (lf 14027432077) (lf 14027432077)) (lf 679987)) (node (node (lf 819738705199775878) (lf 17046683653) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 101717107859607) (lf 1022425976594284558) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798001593970114710) (lf 8560181050895361425440) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1711436586065756220)) (node (node (lf 4228128783) (lf 102266661453876) (lf 4228128783) (lf 4228128783)) (node (lf 16980091067) (lf 1022408385884373028) (lf 16980091067) (lf 16980091067)) (node (lf 9003074085041039229124) (lf 1153043563148984382) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3309861))) (node (node (node (lf 1171591) (lf 3514795) (lf 1171591) (lf 1171591)) (node (lf 12550774955) (lf 13691191372) (lf 12550774955) (lf 12550774955)) (node (lf 963880284776317062) (lf 1044959922079203408) (lf 963880284776317062) (lf 963880284776317062)) (lf 16980484325)) (node (node (lf 2214731789) (lf 12080021511) (lf 2214731789) (lf 2214731789)) (node (lf 12282405043) (lf 139653278580836) (lf 12282405043) (lf 12282405043)) (node (lf 132505178579089) (lf 6789194535126662774806) (lf 132505178579089) (lf 132505178579089)) (lf 8389599349)) (node (node (lf 10268893333) (lf 8855355984270085161004) (lf 10268893333) (lf 10268893333)) (node (lf 8120639543) (lf 1022425976996937748) (lf 8120639543) (lf 8120639543)) (node (lf 12765696389844703002698) (lf 8560081975002093977638) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 141304358887647)) (node (node (lf 1335331) (lf 8412697181293080428596) (lf 1335331) (lf 1335331)) (node (lf 1040447) (lf 1022425978204897318) (lf 1040447) (lf 1040447)) (lf 9076843046387410583718) (lf 3309875))) (node (node (node (lf 1646727) (lf 3539307) (lf 1646727) (lf 1646727)) (node (lf 103915728511141) (lf 15301640270) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027399367) (lf 1153002877996924942) (lf 14027399367) (lf 14027399367)) (lf 16175194343)) (node (node (lf 1204243) (lf 1105998) (lf 1204243) (lf 1204243)) (node (lf 93091568025198314593337364) (lf 1022395190134030348) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14698569875) (lf 6789194537325686030362) (lf 14698569875) (lf 14698569875)) (lf 8121147495)) (node (node (lf 14698111123) (lf 98961684070446) (lf 14698111123) (lf 14698111123)) (node (lf 34638710399003) (lf 1022435872735952918) (lf 34638710399003) (lf 34638710399003)) (node (lf 52232909938767) (lf 1153024870511509552) (lf 52232909938767) (lf 52232909938767)) (lf 3260675)) (node (node (lf 125906229436579) (lf 112162400469046) (lf 125906229436579) (lf 125906229436579)) (node (lf 4228358193) (lf 999895880944042032) (lf 4228358193) (lf 4228358193)) (lf 108807751488355205353373736) (lf 3522875)))) (node (node (node (node (lf 548883) (lf 3260743) (lf 548883) (lf 548883)) (node (lf 1384489) (lf 8855355991966666555450) (lf 1384489) (lf 1384489)) (node (lf 14161600707) (lf 1022421581634715708) (lf 14161600707) (lf 14161600707)) (lf 109412288176133264657432618)) (node (node (lf 11476885643) (lf 3473785) (lf 11476885643) (lf 11476885643)) (node (lf 91277957943850287122137102) (lf 1035953265466703956) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 981896882577490058) (lf 7231952417295469838350) (lf 981896882577490058) (lf 981896882577490058)) (lf 9445818464107209818288)) (node (node (lf 83418980840614172431630340) (lf 15301927012) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1499191) (lf 1022401787338113038) (lf 1499191) (lf 1499191)) (node (lf 119311441649815) (lf 6936804522011184791584) (lf 119311441649815) (lf 119311441649815)) (lf 13872496542763149099064)) (node (node (lf 1548449) (lf 16912449582) (lf 1548449) (lf 1548449)) (node (lf 33539064504365) (lf 1022413883174158368) (lf 33539064504365) (lf 33539064504365)) (node (lf 1859779) (lf 1153025970828460092) (lf 1859779) (lf 1859779)) (lf 3293461))) (node (node (node (lf 106501) (lf 3424599) (lf 106501) (lf 106501)) (node (lf 12416524453) (lf 139650460008506) (lf 12416524453) (lf 12416524453)) (node (lf 8412634141899923931268) (lf 140754334236734) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7584194637)) (node (node (lf 3154255887) (lf 3473791) (lf 3154255887) (lf 3154255887)) (node (lf 1080961228892078224) (lf 126458467762266) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 52232238784583) (lf 7010483405318030360596) (lf 52232238784583) (lf 52232238784583)) (lf 2007251)) (node (node (lf 963870385950048390) (lf 1035953267681312868) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 100617327796375) (lf 140752723230734) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526426865689) (lf 8560262115688654241824) (lf 66526426865689) (lf 66526426865689)) (lf 141304224719037)) (node (node (lf 6375563287) (lf 112162266251316) (lf 6375563287) (lf 6375563287)) (node (lf 16980091053) (lf 1022424878559035428) (lf 16980091053) (lf 16980091053)) (node (lf 9003074083391570215076) (lf 1153043563551637572) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3309863))) (node (node (node (lf 204807) (lf 3457381) (lf 204807) (lf 204807)) (node (lf 1417261) (lf 8855464088253328293964) (lf 1417261) (lf 1417261)) (node (lf 1646665) (lf 140751984681048) (lf 1646665) (lf 1646665)) (lf 16980484269)) (node (node (lf 5436088337) (lf 98964099989511) (lf 5436088337) (lf 5436088337)) (node (lf 12550856883) (lf 139653412798566) (lf 12550856883) (lf 12550856883)) (node (lf 131955422757008) (lf 7010591492808599076886) (lf 131955422757008) (lf 131955422757008)) (lf 8389566565)) (node (node (lf 10805780629) (lf 963864884029325356) (lf 10805780629) (lf 10805780629)) (node (lf 8120639529) (lf 1044959918052671508) (lf 8120639529) (lf 8120639529)) (node (lf 104576584825607806998102042) (lf 6936804530807277813808) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 140203773386943)) (node (node (lf 12013838499) (lf 126455917625396) (lf 12013838499) (lf 12013838499)) (node (lf 4228341807) (lf 140752723427366) (lf 4228341807) (lf 4228341807)) (lf 66527500755045) (lf 3473717))) (node (node (node (lf 1253521) (lf 3441009) (lf 1253521) (lf 1253521)) (node (lf 8707709976289488486564) (lf 17046683726) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14564270277) (lf 7231799294908138962958) (lf 14564270277) (lf 14564270277)) (lf 62129454063665)) (node (node (lf 3422740499) (lf 688135) (lf 3422740499) (lf 3422740499)) (node (lf 101716973740181) (lf 1022405085738827788) (lf 101716973740181) (lf 101716973740181)) (node (lf 48933972254741) (lf 6936804518712649908250) (lf 48933972254741) (lf 48933972254741)) (lf 8523800663)) (node (node (lf 120409073868947) (lf 1135007169977434158) (lf 120409073868947) (lf 120409073868947)) (node (lf 94905178124558541550665770) (lf 1022407285701640218) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6376087631) (lf 1153040263674527792) (lf 6376087631) (lf 6376087631)) (lf 3383707)) (node (node (lf 8412490009117514285188) (lf 1035927976699134006) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4228259873) (lf 140754334122032) (lf 4228259873) (lf 4228259873)) (lf 8855486620552901755048) (lf 3375425)))) (node (node (node (node (lf 1204357) (lf 3440973) (lf 1204357) (lf 1204357)) (node (lf 7046766631) (lf 1080966172667183162) (lf 7046766631) (lf 7046766631)) (node (lf 46734412128323) (lf 972880880249536572) (lf 46734412128323) (lf 46734412128323)) (lf 1941675)) (node (node (lf 42334217707533) (lf 3219847) (lf 42334217707533) (lf 42334217707533)) (node (lf 62125695688749) (lf 126451891093588) (lf 62125695688749) (lf 62125695688749)) (node (lf 59928551661581) (lf 7231970431693979353102) (lf 59928551661581) (lf 59928551661581)) (lf 958563)) (node (node (lf 810731505810817156) (lf 16107044871) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 93696104730989123407855654) (lf 1022413881966198798) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 118211661586583) (lf 1153022670414479392) (lf 118211661586583) (lf 118211661586583)) (lf 1007675)) (node (node (lf 846764701211852940) (lf 7527091336166825705524) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 8389107757) (lf 1022421579755667488) (lf 8389107757) (lf 8389107757)) (node (lf 107598678076773038304280644) (lf 8191327249606954909756) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3277079))) (node (node (node (lf 1155205) (lf 3342681) (lf 1155205) (lf 1155205)) (node (lf 15637881001) (lf 1080976068271784012) (lf 15637881001) (lf 15637881001)) (node (lf 1630279) (lf 1022439174357893188) (lf 1630279) (lf 1630279)) (lf 7315693613)) (node (node (lf 79174434898054) (lf 11543085063) (lf 79174434898054) (lf 79174434898054)) (node (lf 1466419) (lf 139652607492186) (lf 1466419) (lf 1466419)) (node (lf 100949364644900102929465358) (lf 1153022669609173012) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 2023603)) (node (node (lf 3825410071) (lf 7527082324569524437036) (lf 3825410071) (lf 3825410071)) (node (lf 9076653869361651925158) (lf 1022405086275698708) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12691900403601361141784) (lf 6789194542823244169252) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 2089087)) (node (node (lf 4228046863) (lf 981883680853753908) (lf 4228046863) (lf 4228046863)) (node (lf 4228341807) (lf 1022439172210409508) (lf 4228341807) (lf 4228341807)) (node (lf 108203214782563297027211302) (lf 1153049062452035672) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3359023))) (node (node (node (lf 598033) (lf 3424615) (lf 598033) (lf 598033)) (node (lf 26941055082509) (lf 1080976068808933452) (lf 26941055082509) (lf 26941055082509)) (node (lf 7047028807) (lf 140752387334238) (lf 7047028807) (lf 7047028807)) (lf 8523751535)) (node (node (lf 11879456911) (lf 12483338298) (lf 11879456911) (lf 11879456911)) (node (lf 12550824083) (lf 16912449656) (lf 12550824083) (lf 12550824083)) (node (lf 5839167571) (lf 8191201127926667378710) (lf 5839167571) (lf 5839167571)) (lf 7852564533)) (node (node (lf 14563942553) (lf 119858310889516) (lf 14563942553) (lf 14563942553)) (node (lf 101717107974297) (lf 1022407285433204758) (lf 101717107974297) (lf 101717107974297)) (node (lf 14698504347) (lf 8560118009296671146032) (lf 14698504347) (lf 14698504347)) (lf 9445881521099197104318)) (node (node (lf 55528894308389) (lf 139650057355316) (lf 55528894308389) (lf 55528894308389)) (node (lf 8523341871) (lf 846773495223779376) (lf 8523341871) (lf 8523341871)) (lf 66527500754985) (lf 3473719))) (node (node (node (lf 1646745) (lf 3539313) (lf 1646745) (lf 1646745)) (node (lf 8707709976289488437388) (lf 14362001492) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15638143177) (lf 6789122473134578204686) (lf 15638143177) (lf 15638143177)) (lf 132507192074449)) (node (node (lf 12013707411) (lf 126452897726548) (lf 12013707411) (lf 12013707411)) (node (lf 101716973625493) (lf 1022418279878557708) (lf 101716973625493) (lf 101716973625493)) (node (lf 12544308434414017740820) (lf 7231970438291049119770) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 17114783975)) (node (node (lf 10805797005) (lf 117653516173358) (lf 10805797005) (lf 10805797005)) (node (lf 105016045559963) (lf 1022418280818081818) (lf 105016045559963) (lf 105016045559963)) (node (lf 8523604055) (lf 7305757431078695960632) (lf 8523604055) (lf 8523604055)) (lf 3260681)) (node (node (lf 30239724216359) (lf 119858981978166) (lf 30239724216359) (lf 30239724216359)) (node (lf 3825606689) (lf 855785090914435128) (lf 3825606689) (lf 3825606689)) (lf 909421) (lf 3506497)))) (node (node (node (node (lf 1597575) (lf 3211601) (lf 1597575) (lf 1597575)) (node (lf 3825606697) (lf 119859250413626) (lf 3825606697) (lf 3825606697)) (node (lf 97926090784102505085681668) (lf 140750105632828) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1859787)) (node (node (lf 9887797121270128132100) (lf 3441021) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 3288702993) (lf 126458199326806) (lf 3288702993) (lf 3288702993)) (node (lf 12249124496039062568972) (lf 1153025967741452302) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 974931)) (node (node (lf 100615582834835) (lf 983047) (lf 100615582834835) (lf 100615582834835)) (node (lf 105015777091763) (lf 846754801915494414) (lf 105015777091763) (lf 105015777091763)) (node (lf 8191327264458147414166) (lf 7674701306558673305632) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2056379)) (node (node (lf 6375612443) (lf 100067638165556) (lf 6375612443) (lf 6375612443)) (node (lf 12685107381) (lf 1022435873407041568) (lf 12685107381) (lf 12685107381)) (node (lf 134705812644037) (lf 1153029269497610302) (lf 134705812644037) (lf 134705812644037)) (lf 3178789))) (node (node (node (lf 122887) (lf 3473755) (lf 122887) (lf 122887)) (node (lf 3154468899) (lf 119860458373196) (lf 3154468899) (lf 3154468899)) (node (lf 98531217821732469624815622) (lf 1022435875957178438) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16175177957)) (node (node (lf 1140973581) (lf 1105966) (lf 1140973581) (lf 1140973581)) (node (lf 3691405331) (lf 126459138850916) (lf 3691405331) (lf 3691405331)) (node (lf 12396576851988690042896) (lf 1153043560330412052) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 1859763)) (node (node (lf 5972893717) (lf 100067101294636) (lf 5972893717) (lf 5972893717)) (node (lf 1515577) (lf 1022418280415428628) (lf 1515577) (lf 1515577)) (node (lf 119311374549144) (lf 1153040262869221412) (lf 119311374549144) (lf 119311374549144)) (lf 14093884496544365527102)) (node (node (lf 1318945) (lf 98964100251700) (lf 1318945) (lf 1318945)) (node (lf 516151) (lf 1022418281623388198) (lf 516151) (lf 516151)) (lf 128108608413863) (lf 3506479))) (node (node (node (lf 79791760605869320014184452) (lf 3391851) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 90673421238059478307651620) (lf 138546787287118) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5973352521) (lf 6936768482219049484300) (lf 5973352521) (lf 5973352521)) (lf 7449927727)) (node (node (lf 14026940557) (lf 13690830855) (lf 14026940557) (lf 14026940557)) (node (lf 33538930286613) (lf 1035953266674679908) (lf 33538930286613) (lf 33538930286613)) (node (lf 14698602707) (lf 1153043560464629782) (lf 14698602707) (lf 14698602707)) (lf 16443547829)) (node (node (lf 3959644179) (lf 131952938975276) (lf 3959644179) (lf 3959644179)) (node (lf 833265998702641304) (lf 1022420479572934678) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 2072795) (lf 7674692308155511570480) (lf 2072795) (lf 2072795)) (lf 17249059068)) (node (node (lf 88255274414891845003001860) (lf 8855473082258443518004) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 139650796044470) (lf 1022424879364341808) (lf 139650796044470) (lf 139650796044470)) (lf 66527500738601) (lf 3391803))) (node (node (node (lf 1006739467) (lf 3473779) (lf 1006739467) (lf 1006739467)) (node (lf 61026184060967) (lf 1135024762163740756) (lf 61026184060967) (lf 61026184060967)) (node (lf 6107537483) (lf 1153011674090078222) (lf 6107537483) (lf 6107537483)) (lf 132507057660081)) (node (node (lf 14161207443) (lf 14362402902) (lf 14161207443) (lf 14161207443)) (node (lf 134702859460757) (lf 1022425976460066828) (lf 134702859460757) (lf 134702859460757)) (node (lf 52232775721031) (lf 1153040262198132762) (lf 52232775721031) (lf 52232775721031)) (lf 16577781943)) (node (node (lf 1269909) (lf 8053751854) (lf 1269909) (lf 1269909)) (node (lf 9224227824150620029082) (lf 1022425977399590938) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139652943790294) (lf 1153024871048380472) (lf 139652943790294) (lf 139652943790294)) (lf 3244301)) (node (node (lf 88859811120682653817520134) (lf 12214796342) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1441185969645944864) (lf 1022431476971077688) (lf 1441185969645944864) (lf 1441185969645944864)) (lf 892971) (lf 3195205))))))
set_option maxRecDepth 524288 in
private def p30506 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x38ce1ec8ee48fbb1c9471987dc903b21cc40e4ef3914a3bc63fc83fa9daf13bc76b4eef85760b92427c2e5109e21cc3e74eed847a0e2c71f4eeb85720d0418b487d911a135443e4ded9bda1aa242bc65f0de607e442b828e8f6f22a43db4ee984222f322b4c56900bd3b9e02f8569014101a6034806d05553b9633487529dc7199c2e24ee19bd61fba76fc873109d3b7638d871f07c11dd6442877500bd3b1e763805e9d97017c76581da8f2722543c94edb8482390a43dc89d10f61aa276cc4ef0eef1ddc02f4ed79dae04344188789912e1e2276bc45b0a6d15a63be87728acf15a45378567154d15a62b4856d14c115ce531857315351f5644687d49dab223443ec87d0d511f2e44e87ca906722144194ed3903e1df644b877c9da3038c03d4ecf882a13ca766c05f03ba3b2e3d087728eef1ddc08688690f1938ae02f8e2b10693b26263807a9d8f1dd444288209d8b0aa403d47a3910a1e8a761c19504e1370e6e183fa9d83056403d4ebf9b921b442fe87229d7b0dcc759854e9d770cf419b80fb029604a275cc249048a00b26eac3a31ba93ade16b82d51cc93ad638a82bd02c6377c2a48eb38fce1fec4214eb18e361bdc33587529d5f1c5c1e68e789d5b03840e24e899d121d4a417c88d105d3aae072807a9d531fec3f347d78fae216643988589d4f199405988a7852a0a323eec8a70fba1cee389873b0d420dba752cdeb11313a7e44c883991521f7441c838d1bed38fe38b83b51c7d37de38b83b902c63a7c1b8860d1bed3a8e07284d300f20ad2750c8a90fba3a7e1dc8dc69d3b0ab41e18d6a9d371c7c39a86b106f9206e454881a9d33035c05b4e978b9a19ca74ac5ed1d2708cc1b14e91872e0a541ff4e8f9c56017a746c0b319553a2e2df85f09d131adc1be486390c6183a743c6690ea1399e37c87508ddf1c44377873c91371c7c36082d505ae399c2ad47698ed2226a742c4bd0ce9379e23f8dc88edf1c54699876f1bcd3a063288e809d07091c1d18e81815209ca3b7c8390e721dbc34a88990e45395e45488389bcf1c542a585490c06395a0b8c71f02e212346f38e7e8e7f1c4c39f4e7f8e3e09340b883829cfb198439f47298e2218ec1cb82950e520ffc73dc89b113a1fc273cc6f10e7934ce38888a711561dbc3b488991076152c2a485fd0d321c8a29ec3f31a6514e629c80770a790ac671987b6855b0ac403882ac8a4b20e43b7886b0ce9147e29286b50a3d39de38987230f8239d638986ed0cba1cea2dbc5870b6d26fe36889be9ce71d6c3a94e71845608942d44e6f8b1a1644104485d8ede2174307485f8c1e0a2442f889d0f7139b6307889911522172420c6451a4a08223b5c76b108139ae44e883a9cd31234733416f812205bc733c48b0059399624484870059398e39c84cf899e20ea730c6c31cbf02442088103005939761d2864f04dd396e32883a31c81396615086729caf1a7c39c4e558b1e1644016481990e62062729c6731ca3226c44e886c9c9f18c472286730f6e22a44354e4d8ca23842725c6571c931c4c39d4e478b16192c70847c19c66229a3b6c76d0f81215e2da87bb111a215a722c23b052e0a221aec35d0c1d390e307883f10e6218a720c0a904e938fe15e836e9c7b090415e83749c77053409347398e261ce271cc15906c538de120829d051138d641c8e33915222623dec8730f7938c605d80b9004201bc0944e2f81e6045a103c04b040d38b602f87db1c5721a43bb4e2985a61b0c07f83389c4f101c2244e25807608940e681f09c470c8c1ac430d806a04fc277811086070c0c358830c9c43012c11382069c3f0c941b040f781f203dc3614d2f85920df2695c2c7067134a66958d2f08c234a2695c46308be34aa70ec03902a201ea70dc5bf08d6383270cc1cd03de07b470bc6df060d38560e681ee9c270c1c18186df046217c2693c04b048a0822692c227044a09ba691cd231a4e11446924d2388ae11746914e118e3e091c313400180160004277841e9c1b012c7064e0f809608a403d4e0d841600ac2254e0b809a11ac03d4e099a161d2c6864e078b1a1c6c37b86c29c0b05d40bc830a9c0711d434085f28f43225c3d04dff844a37fa700c155038937fe02581cd041537f600580030002017c21e877110132254404472b91321caa6fdc7110fba1f943b7876b113221042a4854b0d3217f43954df9879e02cc0dd4df78d4e15326fac24704ea060c1c14df38e32191c36d87349be311d403d4def9bde1cac44c876f0fba21e41b786090d5137be2fc85ff0d520dbc6f6c87d111a1f826f5c8a90fb937a638982bd0de20dd46ee873a899f1da445544c9899201cc2674de78d82156a6decdbd0ab537961a083fc9bc70b2418545a78b16169a6f0c1d50526097a3fcc76d0ff1377e0b1837487331b4c31d83990e49377645587df913a1f7a6edc2bb06dd376623885f29baf1c4c41c883b0ede1da444c88ab0e4617dc39c4dd5848e0e026e9c2cf07c53746389873d11561da441d847f0c7a374435185469ba31c4c331823b0e76373e30788ab06bb227442f435b86ba01d41ad4dcd8d8e18e43924dcb8d9a0d2c3854dc98e2a13642a34dc78e2a058c1b94dc5852a198c1e283fb0e76370e3f78dc19152229a6dfc63b072e1ca26dec4e509ce00b26ddc6fb0eb117b60378075056917ae2f580790bd9) (ReplayFast.packedGroup 6 0x3e0e0ab85431f0301cc0e24f7f852a0fea7bec15506c13dee0f588669ef30b241834f778af20f1c73e4f3187463cc27bac149024d3dce3c487709ee307ac32585ae9edf17f43914f6d915a1cf27b5c38b047a0dca7b4c8450fc13d9e26b84f29ecb091c1be4f6385921b0a763cec709813d863b588b10e793d7e45587690e453d7631986cf0e453d6e04580ba9eb3091c6974f5783c609ba7aac4d91bad3d4e205842c9ea31bdc33587509e9f18ec1cb87249baf1b444548dd70a8e22ac30187389e9b05b41c14f4983ca00b2737c5c30b8e18447378f49040d3d2e3e087249e9307342d44f47880e111a7a2c7251d4a0dc27a1c22b040d32fe2778cbe9e831b4478c4f3f883e1fb402f480f901e221a79ec33f06093cee3b588649e731da44444f3782b2150a79ac2370bdd3cce36485cf0e113cc612383829e5f08dc2f94f2d908a20f2795c39f070520ee791854a8fcf0f443f3883a9e53022405d4e458c6a3912739ce731bcd3c9e0f583049e4b22ac7358de69c47388c6dc4f239c6a1c92454ce6b0ed222a2790c11d0f261d9a78fc6db0b4d3c760448e989e37022405b485189e620b44284f198c721c8a773ce350e4d3afe71a87229d7b036405c4eb589063ad46e4464d8c9a1cd275dc5090a813ad641f881d096d3a2611a85ee9cf3120c2a34e7389e620a441e4e4f81f6049a722c41d0b2d390612083749c7b08d42f94e3381ae02e2718c23b10c5388e6c587051b693866203844a85030a044314df5816a1d9a6f7c52b0e0d37a60178ee69bbf1c5c75e4ddb8e3e37d26e2c7111bdd0236023808c9b7f0f2c75a4dbd9e023aea454c7111d7d227614b8e4e9083012c42048978e3a36f244ac03b1c3122363898dc490af161c42b488b8e363a22442c7171bbd220e1e68de891031c6c719487f8e2e376a43cc7111b7d21ce0a58e2290e3196c7224869809238c2433c6511c81214e38d8e7287930f2471e484b8e2639e2000c45b00010dce38b83728b2f16142cb410b8062042a0eec03303b9077e01981de83b700cc0ed4421806a108220fc035083d108e01a8422813b00bc04e409f805e027a04cc02f0131026e017809a814300bc050411d80820472087c031021d07f602181fc83ff010c0ff41fb808607ea088c0310221109601a84248403010c100410d8062043221fc045087d10f6022843c88830114220473d8e261cf22dac5870b691ece44e87b2904f22744134847913a212a3e3c8a90f8d203e4548852802721a4009480390d2200a3d2c8690f491e064348780901b21a44074801910a20023d6c8850f591e2e442878a8ff7221440647d98ff61f623e8c7fb0fa11e763fd879c905b211c416486390e6218a426c87310e12116446888a8f9b22343e64829911a20a2403c88d10991fb63f68806906f1fb441b48238fda208a409c7ed10251de6422877890b7211442d47eb908a1faa3e1c8450f851ebe42287ae8f4f21143d347ff912e1ffa05ac89501691ea644a87a88d53220c354486591021aa2430c87f0d511f1e43c86a88c1f219c30747c590ca183a3bdc8610c1d0b163e282c48ef31f1c162405f8ef6017a3b9c77900bd1dc63b9805e8ecf1dc402f40138ece004a78bc41d0c6a1b5424f809504ea07542cd47e78fce1fec4598740907715c41e8816306e21a9c38983730c1a1a8430287411156227441d854e9cfb1c4c73e436f8e2e0dba1bac71706e90dc638b83708e471c443914dcd8e2237323a0c7130e81152e38a854a8a9f1c542a745478e2a151a2a4c7150a91153638a854c8b3316142cc459b8b0a166a783c04d1e0d3c160238f049c77012471d4ee58e363b9274cc0471d313b8e2c68ee29d0719447414dd58e3e3752743c71b1d0d399e38d8e669ce308941034e6f8b1639c2717c0391c5d389e0268e269cbb091c72e4d2f8e3e34ba70ac2251c29386e1158e1a9c0708dc701420980960822105c04b0415112e026844a889b01342264449809a1122223c04d088d1d5638d87548ea71c6c3a947578e361d5a3a8c71b0ea11d6638d87589b771c6c6dd420d809608320f7c03b03dd0e1638f83848ab71c742ad41d38b22074a209c58f082502ee02380ba8b9316342e44129809204a2095c049025504be024812e825b012409640b9808e02e205bc047016d02ae01b80aa822f00e408b41278092049a2d4c58b0b5116b62c585ac8b8f16342e345c58b1a17122e1c58d0b8507b601d81ec83e300ec0f841f3807607ca217c03d085d10b601e842c886700f42194431807a10c221ac03d08690df638f837c86ff1c7c1bf43818e3e0e021c1c71f07050e6638883988b57162c2d545af8b1616ba39ac7190e69007601d801c8ecb012c73740b58eca004a046c0b5011602343134f1580be042c3c487729e27112c2c7840f0d853c46361810501253c3e310824d04961b0c786c4e109c600b2049c62101253b5e09f80351dad024e30f80931ca93c2e6a28d4f06263322784cd1b1afe0fdc6b34f07881a1122782c08d016d3c0e31b81d904bd347e026851e9a3b29b42b68ab4803b019400e81f098f7347463d84b11a3d3c06024804b06793bfe2c3865f0de607e42da47dd8e221f72395c7110e553bf636786330e4b1c443924efb8b960a4c3454ef98f9e1ed643987b49def120c6e447278e221c9a6edc2411bb53bd60fa82930511)) (q (ReplayFast.packedGroup 6 0x8fc12180c51be9128625084a90c4d410e10d8033008204dc7475041827e03a4280811ca017034c805503f82021b0a81ec0d9016d073e0e781f0a07708c401380f7060240e62d081f0a06f168c2fa503580b6015c02e81db0f4e1e3c3c190338216002404c453b89f614ea818c32f0d8540be3d38782a05b1dfc04c502b8b4610c2814c4a30859409e075810ca04b146422350238f120432266c4490bd21332810c59f0861407e04280d3016d1cee6e08deb0e75407635f86b30675406e38b901910c61f8c457873aa0331a743528ddd9c9237741b75017848e3cc41d182c905aa09cc13a9015845a07c2729ce530e45404e11781eea0230ae41a082e4a01f038470049ab8392077c0ff85930b6217c249ec9ab071624f2806c3930712250a805c0850155402627988271111401e372888ca00b2114384500392820e5c51650018bee39227ffc7c7110d3ff615e8dc4897312e41fd4ffb864a0c847714ff9842608023eec66304821f727fbc45f188d3fd60a8830a9fe730fc5e585b318993b7606b8edd01193f96191812c9fa71dcc42d85e69f4b01c403783629f0f0c8c758c14b06c13866120828c9b7f021405b4d6988ca386252dc1c903b528ee13481ee941f2d3c1718bb8937b035c1554935872e0e341ca893483870c847c341bd837a070c2af855d15a62b545438a450da218e439188991b823f1c4c5481d848e20747f34947848e0e0240ec6b107051ece0a4812c838716040dec1bd0abe070a2a9c6dd07420b2439a8617070512e63d987f0837b1d8c0de44b7877e35a218dc3c31d4d06f60e1855d0af6154c2aa8ad31f5227f438881bd1d62375448b8a0f128e26f41c38725113e2a845438ac913a2135c15c8f9a837b0efc3a6874f1542046c37a8a69150e29144c586d108f602cc3328a3b037a296c450889f0f7a20743ea84b9086e12dc7f2831a94771e6c3b48a5a8387070c5584a37843a3a3a50bc4d71f49283e1bf83810d6e18743a9493b859e0f641bf41c3838628dc2b0893b1476283c50b493b946e3f4c51b893b077228a249dc8431d5220f4414883f1dbe070c2b08a3712763fcc398872d14523dac1b88a87148a257c4e88ad109b21b2c6df89fd058e3fd4185810709ee105420e85af15813fd60ea81eb158218d47db4dbf8e2a1bac6df493b90863aa40e18a37075e0eb45148f6b06e224ea7f9c8431d5228a47b58ff30e6a1b744e8837185760e241b84ff38c9e257a7f8c06f05653fbe23f849e946f28dc2a285809477152c2a4847f09b228ea7f6c9d1158207644af4fe98dca1cf26b4c11b0dea3f8251bc1c30e3228dc16786fb07b20e9c7d48fd906fe1cb4156817f1fd214e45508a8715a2257c4c5852b07860a546b44fe9859e0df431086c31e023c3c28a806d007601ac19c830b06c528de0e18fe90ac228dc2a384d9150d3fa60e183a70ac220f44fe83bf0e321c542a2857d0df23fa4396874b122a24645438ad109b20d1c37586cb1fd60adc1648ed506b62fda7f5cf0f06f93fa651b83a7107e206476f876b0e2a37cc534898b150e291456086650b0a18d43e28e310472257c3278f169fcf193c1d287349fcb0fdc1474dfb82c637ea7f1c1f5051d3f5e06584c31da73b4c04e41c38a8a3f5c3b181c29fc30d047efc2b906313f761e18fdb84763e4a7ecc24707460df27ebc7370b0137ee1c683b91bf53f4637d83d90ea5070e56a81c31fa13f561208dc69fa33f447e9c16314513f465698a8709b228a4534898b071a0ee424182411bbd070e2a28fa903862b4a7e7c64f0e693f3616786c29f971b947d843d190861dac75488b107a1283e26c8de7141e15221eac3d510953f2615c8ed487a30f4439f873d0c0a1a841ba4fc787ae3f0a7e2c39110fd3f0e331873e9f0b1b7439a488b9f0a222c39a4fc18dce3b527dfc6df0d853ef606380a0941f058c5074fbb83b20b927d4c3d9059e1bec7d48752928f18e44a34fb989b215227dbc41d0b353ed60f5830a9f330f8c48b41c3838616026f2c39f1a5d32be0bf817b195d296e43c872312be18cc7238ac0922f0e7c7cc41f785923c3c69741c393fa0efc0fb81c292270e546f241f7877e158c2be815d0df22a1c534898b0da202cc3328ef7107e1dac3de881d1146244c21b81f71e9e257a0fbce831baa0a4c3a781f7051d244e24186650971070e0e189fc896f07dc4c543d3868e1c2a0e1c1c30ac507de0fa81f90b922b220e1c49114b620fc3de881d07a6070c0e08917122629a44c584830166199425b84b908a6130c4108775053207dc1474a5b8a92152c26c848314b50f4e53483d313153ece3b6860e9e4f1b7c7934fb18e461f0439e4faf9e1e0e0a7d6c6491f571b7c2d34fa98c3a0e140c2837c9f4f021401649bd8da61b444de4a1782c6285a7d2c11b0a5614127d1c52b09e53e860a381269f3f07ac2d449478c76251a7cec6f303f23bfc3ebc7d7062d3e6e2c386f31da93e66164837e9c6319947184f978cca21727c5c5cb0b8928de241847f146d0f4e1e98f8a9f2b0a4c7c9c0b30cca0a326dfc163057a36fa7c8c2931d053e3e03c80750a8536fe6df85490c123cea25bc4830166199425b4f8d857a0dc26fdcdfb06e13e2e24180b30a9606ec3ce88429f131f443544f8784520832445c6110c2e222a7c2c6ab0d621d4c30e837c9cc31d243a28e611c21) (ReplayFast.packedGroup 6 0x267a85fc58b0b1a08dc2f8807706c5319e2c5859118cd42f685d8abf0bb22b2285dc5cf0ba62b023e4cdeb0f9142e624a8b08a0b72ffc5fd849515ed40c62ca8b9896c7200c3cb4a7b808a01045b14a798b16163453d85cf14f13e7e35986bd0b1a163c22485229eeb316c628870518113a2e3a5876093630d2c4d84e2b8b16164411881f09c5330ec2778c509c432e642778b9e9c37162c2c784309c1b09f40fe4dff86262d526b4cbb9169e0b846024cad87722e5a654cc0507ee2fa2652cbab0b2a2fea651c0df0995320635986bf0b1a164403a815904120cea63fc57914c1319e11781f08ae71cdc2b3857296632e9460483f717d924c61138208883318d420c847d093d23e63ad8e8691e711d434280e509a123060b581670059169632b86e51c91110e36f8f9e860311ac49840078082001c63841d19c5614c2095c455080a13bc21f8533101a20d2028ce25216a013e32585a6800f010c6408045194a074400383271926013c36f85ad195204ac2358465195a0144651412b8dbe010c6408045194a145c6518931195a014638288f311f231fc277830118cd013e0228ca5009e16b4654404f9c5e319c0218c81000e0c9c64981d1008a329402884ef1946119402740518086320446082e118fe38942d08cad0e0a23e2027ce2f18ce07440228ca5080e013c28b400783a20114652812b0a1e32a42218b3118ce001c65184070a2e1b7c027c59f0b4a32b2003cb3118ce0114652812b0a1e32a427d8043190213bc02788c1000e164c7128c7f05c2416c649404f89de13ec002804f00a20b640878c898f2220dc2984b3188860114652812b0a1e32a40e88043190238bc18082fb0dbe31fc6498517194623cc656893184563a2a479c7050b2a24c228bc4070861110e0228ca50256143c65484fb03a2010c640844308d611946ff8cad194631fc2ca800709de319c71786df1219001e003804f00a214c42118803106904ae0218c81008a329470d8cad0a2e32a4479807700f211940958ca301e6319c27788f90e0a0d8464948f38a2e32a40228ca50086320470d8cad025e074401480f318ce169436f8431194613bc47c88f30e0a165464982f918fd16960e880431902416c649870511f2233c27782e1194631fc2d284308a2f0114652814d0a2d07460228ca503a216b60a6851b8a1e145e234853e865f170410541d183a231f40a48043190201146528b31165e0cbc28b85c120c6049a28bc043190201146528b31165e3dd4014802701fa082c28b807908950cbe0e88c7d0292010c6408045194a2cc45978331066a0cbc1938e290a2e04a20e8c043190201146528b31165e074428b85ad0a360cc41938c9f07da324a28dc045194a2cbc0e88b31008632042e09063025e145e28b851b0d8507460218c811ad20cbc0e88c891d62324a644c3f71c4232226b4c227045232241fb8c9292031e2408545ad9952010c6408045194a2cc45978d69194638346ff8e1b18fe16b4656859511e6240429589309c1b38341988335064e38a40944e0d80ee01d42258e0d081e0cd481850b78452082a717c1471c5d42d60e681eca0eb1adc35885a7080e39ba16ac2d504960df27a1c5c91e86170a324c5af0462169a215c649085616ba364c6c920e9037606e80e50959109e32184c5084e12b233fc67f0cfa189a44dc6c11135225e312824b049a225a859c3d91b7542c611b815506c5375e26c856d1bad42be3788e48a15b149c0a68542a157190439cc3a11f091a4e7a587388d231a4c30886909cf31c8c71a8e7883bb08740ee50a999de067c6bd50a7829604b244dc55b091a226a852c4df0a3932fe6d78cbf1b693f3638f8fcca1471d6c39a50a1859a03dc185509f9c9218141b7509d8f9a211476a82e709d61c2a84dc709213321144374eef86963bba84bc2cf06f939663188e5886db18241b6887aa12b126425d8688a12717a43338688a12319a4733508f8e0a13ca430c86310c13e2680882b91f1142367a9842d080e1472845cedf107d42262388434a10f0ae43e350858a421f5408c8318a1070d1c1da8eed1dc33b841fd50818e361bec16386c2a0ff0a841fd507d847a0dba83dc5cb052619ca79ec8af115a3b7c42285990e12075479e5069852641a2835d06b115d41e60f5864b04dd211e423886ca00b401445650778bb216648398708a0eb17642cb5073908e2222838cdc11c9141be1668113060d41b613b827303c60924016506b909a19ca7bdc2471ef534ae08c8d2a87231b4c1c88724a0d307541374f9f8c963e7a0fbc71f03ed419e3688722a0cb0a0c0fd506381fe03f436147fb818a026c3bf87fb096210f2830c4ef01d2043a82fc6110c3612b282ec2d504960e0a824c451080a0434824841ea0b7052c114832706bd416601780cb0ecd415e2dc84488a1b16ec286844aa0ab031c017804101d21dda000c0010135075e0eb8422a0a71b7c2d747c388d616fc224479990261e622edc4ef080a107a2eac10705c213bc18489ba854b19ac3ac41fd8ee61f0c15241dd808600cc0e485d503fa1ea43cf87670bb60772828c0e509a53fc603a8ff0a09f055c0e2504d842e37a2825c077038941263f68790a08f37ac3f783fc8bab00cc2ea85cd1d99394e3168e52a08b115c3ba4df580f20aca254c62d0da6090e1ca8724847f11843378289051e))) (q (q (ReplayFast.packedGroup 6 0x57400e864f075e18841398aef0387403c0e144ed82ba193c1d78621012a09d41398d2903860bdc80781968387193c31083af04e609d4694858b0d5a1cd411686bf1e6200742b0858f0866439c183906f031204545c98b9507ca2e5c0e1809301ae0acc3ad83e0838718841398275045a019c030854312ea0aca00ec58b0c9e1ab41d785610b1e10cc2af86210e6a16342c8824f003a2d7c4208275045a34a40e1817f05ee13b460e8b7918262be45f9803508ba031c861814104461dfc3ba804304122f02276c64f075e18844208275003a34a435687350ac2157c11681c305ee162c2c7843309da0fcc5fd44ed849e0ebc00e858d0b16193c356873516be18844208275045a34a42b0855f038605fc17b85250b1e10cc276866d0d0e11741f98af716ee416c5ff80811fad14961f98c0489db162c2c689db15822afc2e98ac283870b642c6858b16be06fc2c784330d7e1ab4127819721b20c1c0ae84ed0ba229542eb8afd08ba0fa457d81c30a4a02f415945d78b16163c21990d90bae2a5c1f48b42952f1d847c3874b166606945a645d7818e0574149858b0b1e10cc2c6813b152e1dfc3be878b0216001407483e91572276c22e84970bae1dc255ccc251f0e2d8254bc13b018e0574149858b0b1e10cc04c8003001201fc085878d152e435c5924a978b1616344ed845d092e3a3c2ebc5d70bc62b7252acb0718722d3c0638a55014212542648c4694ab04ec52a45d18b1a162c5af8591049e19b434388cd041217445838c39169e311c06384950276028452ac77f0f16042c07483e916d23e1c61445d1a1b2437406785250ba22f1486f8b448ba3033c29284950ba114965748af3027614922e8c0cf0ba22ba405087851046130a2e8c58d0276003c57985258086085c747878d02160fa40748afb1f0e2baa007c0a10efe1e2c400810b000a003c6f484210bbe174452a44ed8b1a162c5af858f086616441278c1d1682304c57c845d0276031c2768687182a082424a904d178113b62c5858f0866304c149858d13b6125c55f858b2175125e4ed858b0b1a2a5c56f8ab914a22b84276865508fe153424a84970a49295e426883e93b716344ed8a97083a295c529c5cd14a9276e2ec85cf14a6107454a48418b1a162c32786ad075e1cd400e8b5f0ac2163c219862121ce1afc0c180a3032209a418588411676233c4ed82dd07e6307460989dd0b2a2eb24eec58b0b1a27624edc58b0b1a2fcc6028bab194a0b8c4ecc9d913ba174c4ed4b3b96821ab435f830b119e0fcc59f48cf8d7a1afc119836300c6052c465c1051ca9210635686bf075e0074134864f03220c2c0c1858d0b161cd45af85610c42164412782a70d0e21044658131028204ec1b18b3e9197162c2c78433119a2ee486c88cb16722d3c5a28b3b1d9a2d22465c58b0b1e10cc4668bb91db21ab435f830b21de43b402188cb05c62e9a466d0e31872116462348cb8b16163402188cf119623342e78bcc977343947748bb8a1df162c2c78433019e311c5d98c3305c616544e650eda1b21dcc74787a70f1a43b4171810b001a076a876c6ad0d7e0c2c5b7902707e62eac1b18159175e13bc5da50cf85c6296a76cd0d9183a2eb45a08c131782305487290e302763b362ca80430392033c7664b5f8d0617aa00ec58b0c9e0ebc2b0858f08661884873858d04e609bc0c180a701460644875801d1c5608c416c85f100ce113c23b8e5501ce02dc8678a7121da2f545a08bc1019a084c86a4a71828604ec5a5401d803a2d7c5de8a711db2301411790ec94e318640988143026a04ec5a58b330a8614e42d684730a161a345384ed99db20fd459e4ed9a1b243b403c806500ea08bc72a854317a22fec5df80e71db2300a876c6bf0b16164435681f1060e43b41fa8b7303322d6a876c3f507d23e1c5ee50eb8c42439c35e86bf0b1616342c886ad009634941058e251caa0c1c193810496bf43642c68591183a2f545f98b791682304c11080cd045e319c09d80eb08ba0b64085878d1d1e010c0208bc116be43a6193820a803b436435f858b0b221ab419f8141060e07c400e8e2500f201d41078e550a86039c1f98c1d17aa2d046098bc118323b66066845d00863b62873c03b006e09d2861c0c7202b020404c4d298b16164480a415382a6150a4f1c0d101862ca24bac683054e1a1c4ba49e193c6278216ecd2916820b7459c4d2985be0b845d649758b221634104861f0b162e4c5cf8b9917462e746948b8b028a00d411187050086430c51d81f115de12b416c80cb092a3a3c52a89750fb607e41a950c3972a2e4c35f858b0d5a2e2418282dd21853fd61ad8ff506c1439610e8217174d438e230845d18653b2e0e48ecaa1b7436c3b850e1818e033c580504d8086413286ed0d9169230cc5808bc90276117406390dca1bf04ec86ec043042e1dd43b8877f20671e2481950db8f12044253ec4ab086529e653c8a7ca1b300c401a8b44a1af035c1594a7194e22d3286ac0311e29434e3c6810aa1a30bdc63350cf808600fc58a50cda13219ca706c66f1c192ef65de8be904262f325dec221042e2ef2865c15908d2150a538c58d169e2d2459e8b3b0cde2d1c25785b314e143265a385011665431e03b807906c5431602480fb1ca92a5e2c5858d15322a4e54985cd152d278e2e689e2a18716544ee50c1868e) (ReplayFast.packedGroup 6 0x35641928cc90042068c0db8d03190a3e0606a80b686c71e543c4805901ce0d8c65884ef02190d8e107815106c52b8608181ad19d1013e0f6804f03e10cae570832a9d6305646564ae197aa2f6481d8cb1061e00a416c82ed06ae138c76c8d5b15c23584656c4770a7d2b861928cc900b200a483087870f2641046ae846b088d0cae5ea8bd905a60c94664820f004e07c42d086c3020633a41958155066b0664681432b841e0d8a192c20f17aa2f6419283351a9e0c9c1958d45042e08446b290e51a710cd61928cad17aa2f6410a821b0446351469c8d65066a3e02192c20f064a353c0a58eb09203006c00b846d1da10c960798cb100b2083c07380270052085410d82231a8a34e46b2820b0b7e357476c8d5b120201dc0a681491ac2340c277904909220c92480c2231aca083c01382151a8a082c2df8d5d0052086c69c8bd517b216f48318ae11db2356c20282d90b6203cc658805d00b2039c4808d6109de043c3c38809087e13ec09649018052086c69c82231aca3b646ad8477120214fa7c0cae120c5240610784fb1202353c758d0eb06bd24060798cb100ba016410780e7004e2f545ec82150436088c6a28d391aca082c2df85bd0b623574831840515c210fc16c880b9202202a656c20f01e643ac181802701fa0c1c36f81ef049e00a47588d651db2356c6a782151a8a047c1988d59195a0fb46814cad842a35141808d5d041e3e0400d801700f617d46f880d501c619b462f8c851abe12c465650eb9d623594875820f17aa2f6487883270dfe351487282111a7143c60a5820f06c13ac61078217044635146a783271d6143ae107802721d6359410b82231a8a43a46a750eb85b203cc658805d00b2083c073802117aa2f6487590630dbe17c4039846b08ea11dc2388d5d1abe35846ad84ef021e1e3440185db092a317c0c68d0321df437c876c0b7190943ae07980fd041e1aac183814b06560d82872c0ff004e418c17690388a6f082c6a24325827e00a486e80e7021a1e4441b805d0a6214dc27d834f1a9e111c6ae8501199203ec0a5832519d1438e64290df8342066c66480fb19d1437627790d9885a356a7dfc2c71f7d101e2038465085943160658495013542ee040809aa16b055c06a81c4864b06640ce8cc91fca3562094c0f302510c7e192831f0d85414611b8362a09b11cc2a05045842a08446a782f71a7140de0229044a067005c00d807aa05f005400c807a85db0be417686c2a0571df48194855808204cc3b387930a7604722dbc87b10aa16da813c4731e8f14242234f3f895610b279dc045080a3cfa177c2370be1045e08b82ef05f61b0a774c13b204d3b66238902a9da7089485a477780621dda766c031027e117c3bb409d80fe125404e4df1806e036c03d4cad88b2031424a807f1da61302269c47309a52fe61c483b710fd2e8636387248e770eec11e873a969b102c219409f813e40bc52d4b4381d60b840854b3b84ae0272579c471206d2b862d08e2495bb053428581289573010c22b85b30ee62a5e3d781fe94ab322408645158a2a03fc0944a0f81f638ea0efc2110392077a4edc237045e16a24bacf3b0a9923ee2328f4691ef03946f848f5806a116c74748cf8bae0fb460748418a022da23f5c3ef07d22f523c7cd2504111e0e3c18bd507ee2fca3c1c3f307ea2f422ebc3f307d22fe22e8c0891ca913265078c1c84d31884134449794060ed451742dd85ba2eac5f982e3167d0c360608b2884d309d46948272838719bc5ce401d966e04fc5cf400f8c9e1ab41d787350c42162c2c7824f0ac210cc00e800f03862e64134819104e62bbc1868b9d0d0e1322134c01d075e070c5ca800f0c9e1ab42af85610e6a2cdc24b826905b20b8c16f8b8918ce2e4a24bc58b0b1e10cc5cc86210b1a093c0ae818304e62bbc1498b5f17460c345ce868720a2276c24b84731c422a44292c5d3151d0c3624a80cb014109a600e81c3166e162c32786ad075e15842c7843317321cd4310858d16da065c07580a304d22e8c2f5868116be2e741378b8f08b243ac11880d1171617c4021821308ee2e7c09f90d484d3070c1d78197014600742c5864f0ac2163c219862121ce1c8435e86bf04d20c340828e5509db019c0318542861b14e435f858d0b221ab4024814d0b5a142c72a854317362e84092807908e60d841058b9d060e2e2c25785b3136909a65b68b3717322e5435e86bf0b161ab41278b9f1c420c343c787eb07360d9c5cb84ed1caa04141348b89061616544dd426984d22e3c1f88b93045e3e1a276c58b0b1a23ec47a85cf11ed070e32786ad075e188435f818d031209d41398d2901c23804183400f803a193c35683af0ac2188487387350b16163412787210efe1e0c3c587eb09da149413a8273045a2d7c694800f02f6070a007c2d90a4a162c2c784330d7e16343568b9517322bbc5b68ba3073605fc22e8b37060e17440448b11017e175c088800f1c4212540ac854308e62e722ebc13316aa3e1c65645d18ba2042c09990c516a9174607380e91caa01245aa4525830606345b644ed8efe1e2c00e864f075e1c84276818d014606445ca8b3701d614945c982df027a042a292c15d0c42439c2928c67119e09ba292cb3701d62e543c187eb0efe1e2c35f86ad049e0b6418581e90736042c1b38133172e3e1c5aa44ed89da)) (q (ReplayFast.packedGroup 6 0x3324014844f05f6357407b8d5b08b63584287844680bb00a402e8d5d08d603dc6ad809d08b611646b08d5f204e06b66b180af034a340a057c15701c640ca04ec05d1aba03dc6ad846b196204cc020803100b2006c0138029015e1434132806f017a1dd43bf81ad0162340c6f880e301aa317c6af8c85013a093c0f681ef059a385a0d6c0210036005c0138bd517b206b4758830f1e1a0bb41af4265802e382c0adc1571a0602c62358029034a3d1c6b140af80ba357407b8d5b196204cc020811900b2039c01080171ac213bc05780b104ca108c705815b0eee063462f843d817e43b2211c4ef0266010402c80e7017a1dda132c02703da04cc020805901ce09943bb434d80de37c40718c5f092a357a132c46b002e00a45ea8bd9017a382c0aa8d03018e033c62f8d5f04ca415c25084cc816302bc2d08593196201746ae80f71ab613bc099804100620164010801705b20b340f59061060e1e344018e8f084a02f42488e0b0156055462f80c71a0502be02e8d5d01ee356c2358cb10266010408c803100b2009c0f882d9059a41843c3878d0f523a3c05e80b11c260c1c2d885bf0d5e35147858105040202bc57040b1804e07c4235802917aa2f642f885bb05da138c223405d996200a417d805d1ac202c487a43438196357a058c5010266010401880590042009c20284ef0666418416c81f10b26108c3fe87ff101202c43b843338a02010402c80210f0e1e344048e8f016310f405e80b121d9017617d805d196211dc07b8d5b06860c3c08c801b002e009c05e833300f50d0e202830f0266010408c803100b2009c3b3880906860d3410583611e150d3623b85b10a7610fa1a1c30f02320cce0ac82071e150bee22880f71ab501766588133006201746b080f71ab60bec29c4325818243b217dc40508ee010402c80e70036005c27d811d02561e543cb85b10ffe3a3c05e807b02ae340c2f880c7019e164c62f8d5f0842075e2488ca2835b11dc020805901ce05648198eb1017a13ec790412b823a1e6421f40f780523b6202ec027005243d482087950f1204cc09590610b260b640f84059804e083c02e8325199203dc6a7821b044634e46b2805908d611dc2388d5d1ac2356c0d68cb119120b641a181f10b2604aa0d6c325199203dc6a782231aca0164039821b1a7208546a2820f0042009c5ea8bd9207616f410583331ab206dc876405981ee353c1118d65043634e410a8d45064a3324107802717aa2f6402c80f5207633a42de820b066606b46ac405981ee353c10a8d45041e009c02c8208825713bc202904116c6108a02cc02901ee353c10d8d390446359476c8d5b196208546a28325199201642d885bf1aba075c6b08c890a020d3409541d781ee353c10d8d390446359410a8d45004e083c17d85bd20720c946648bd517b2075c29f81571a0642841928cc9020241420ebc0f71a9e088c6b2821b1a72009c10781f10b3a40e40f682151a8a0c9466480210036005c5ea8bd91e1a075c3618273020233a40cc8d030653055c6f842fb805203dc6a7821b1a72088c6b28ed91ab632c410a8d45064a332402e805901ce0b641668e130b6216fc6ae84051912358429c84fb101610fa0ebc0271a4e16f410382d30d8503e62999023106103de0eb83251992083c01480f71aba43ac16c82cd0b8203e4658832906163b6417d432981f232c42e090eb05b203dc6ae81d7064a332410780290dbe43cc17dcd5b19120ca46b040f98b8243ac16681d7041e009c5ea8bd901f20bec82286c31a8a16f41054c898a02017402c906109de32222e0c02703ae1702875c1d706b517061078d65042e081c6a24363838a340a197c1ab19090cae2df820a81ef075c1928cc9041e009c5ea8bd9065635841b180f719623df41ad83611a060b64166830b00ee0cbc6b282171a8a082c2e090a18d86040c828c19919d10cbe1928cc900ba01640148ed91ab613bc8308791106e14c401484fb088d03de0eb820f004e2f545ec815101ee0d7c822832f1a890d8e0eb836306b52b8678d8c8486c71abc3558bd517b20bb436f8d39042208746a283011ac90cae0eb820f065305641b041d78042006c00b802700522f545ec832b1a72084410e8d451aca0ca40eb85bf21d63c341808fbf06c620360ac905086c72f645ea832b1a7208446a2832905a600840138017003600a410e8d6503ae16fc8758f0d0d860c042cf8d5b1f7e039c1928cc9061e016427d83630239075e6ae832b1a7208446a28329043a3594169830f064a332402e8059041e039c010801b002e009c0148bd517b2075c0ac84771d6213ec786811d0d861e5c810880d1ab6101421f85b10be23efc82841d79aba3584073832519920c3c02c8501023a1e543ff8789065634e41088d4506423564194821d1aca0b4c8508ae11ab61014878805d00b2418427781d695c30c94664802917aa2f6423884310b3e2b8436150a1865634e41088d45065208746b28325199201640148bd517b20b6485086df05f632c48308d5b21e711c4218432b861e0c94664805901ce00a419586ff06521c046a282171aca3ac46b090eb1aba140408e87950f121ffc87982d905ee32c483090f59db2356a879c05d041e009c0f885930b46356c202842309de43c6658815120a143ae235844a86c70d8c6b0432b8656359410b8d450642) (ReplayFast.packedGroup 6 0x104231803100b2009c18781ad036e317c80f8c850402357c25880c50882204c02f4201805211b4252842c836f009c1878207061e3324020805d1aca020c6b0846300b632c4018805901ce3c2c128890106b2357c16c80cb1e2906b62d885b30a6d056e86e807f0243124404d40d3819e0742041c0831a06034c6ae84690052111c2878509023f167466440d38106340c06980f79abe008486f903d1909034e02d805d1aca32c401880590106340c0678457008a039c747878d02160b640698cc9033206940d18ce91ac635640b280f707c103fe2d9820081ef1d2c71c8f0881a7020c68180fb19d2067c6b180af8a1614e2041c05b00ba359465880590036005c0ab80af1abe11840418cc901a6357407b807b01aa32140d58ce9036e356405e81570062039c0b28855061e0f6a07bc46f1ab614ec0188059206e1dfc0c6817b18be33a404090c481a7020c66481570036005c234807b01aa321405881b91ac502c623481571d75020e0ab80830a363572041c0fb19d201746b280af1abe055c02d8cb10062016400d80170052020c6ad846f1be201ec62f80bd010240dc3bf809b092210b2041c04501f633a4230803100b2063462f8081019615a4862405b80ba359465880270262016c09d8133027e04f46818cc91ac2353c07d80ff19d2020c62f808101a6356c28d8d5d080a02c46af80af88e602ba069c02917aa2f6423785a120c610c429f86df024a0d7a058cbd517b21254862877f100210842c985951a7207c417685110a71020e658813b03590176658801b0106017409d813f1a060ca46b0405d8106017469c8cb10036005c0588d6108ee0ca468180f700f6034c87140f788ee01640738027029a05646648d4f05c2042c3c3878d0f521e9407b811f061e081a08fc0e702161e1c3c9811d09f614e207bcd451e1626aa058c083023e32c402c80e7002e00a4058810d0f0e1e343d4880301ee048424884ab1ab6116c47a85db084a107c6ae8593002211ac70583010be235142d881ff02b609460a481551e150486658811f010600a405880e700b204846af8ecd019e06b60c68d028243020c658811f005202c407b80e7021a1e3402c84750242356c47a818d02b7340c0608dbf19090486014842c81ef016407380bd01be3b346af40b189de356c2388f3e810732c408f8c5f010602c40ad8d61027e09440738059005206b409080f70eee11542238d5c84a30164073844f08ea0d0c3bb412189f6317c04180e7196202c40ad8d61027e04343c387930d621abc35581ad206604846648105023a148c18780271e360cac6428f0b21be055468141ad81ce04fc086878d023e016401480bd1d9a23d46af8d5b0b3e17d4263842e82b7047c02c80e70036005c01484772042356c1288cc90266056c03d853f017a1ddc22884591aba357c28481ac82b704cc02c815702b6340c6ae845120a9094623b811f00b2039c00d8017029a01ec05e82510eee11442d68d5c84a303ec6748081002e11dc00d814d00f6016c09d813d1a06353c057834d01aa3ac46af8c8509f6143c6ae84050ff502c66588bd517b202c4099813f027a33246b08d4f064a418a058cc5f016202f407bc0bf190a008405b40b198be020c0738cb1023e01640148777089e03dc24880b108b64362058ccb118be020c07b8491023e039c02c8777089e00a46b090d9089e00a45ea8bd908a211646ae8d5f0a1a02bc8318d030162332207bc11f01ce01643bb844f021a1e343c0802100522f545ec809b0016020403f8ce9190a03ec081810119921b0c07b8d610a1a3574229903d1abd03de07380590eee113c0868031005203dc6ae85bb0891020e08f805d1a7232c4018805901ce00a45eb8bd317aa2f641998d61027e13bc27884eb1ab611c4218842d0b3e12442518d5f0196117c74787710eea37a43c6877d10420974128810b01360b6c040808319d2040c08086c30dc621842618659097d047e020811f19910cce02e8d39066632c22d0c5110a7d0cce23b85a1199203ec0a68ce90a7e0ccc2858d03033e358a2d0c13308ee00c407383331a06031c2d0810b05b20b844068d4e8b43010423b805900521e34747854302b6357422884531ab640a46af459d834a358a199c1570a850ca623b832884db13bc86e84ab1ab503de22a8332813b09b430b827680bb32c402e8cc901ee340c04e814900523b646ad84ef1ac2133623b8542813b32c402e8cc9099a047c07b8d030292027402c80e70036005c3bb80bd00f611d46af853b819614ce0c68c5e899b2f545ec813f027a35846a790e5064b1444758411f804e00a40228043099a35746a2812508d616fc22540fd808a1dda07bc02921ea32c402e8cc90276027402c80e70042006c00b802701ee03f46af847500f6053408f8d6109de13341928776899b01140218d5d0656351207ec0f7013a01746648cb1019e108c6b0814d08ee03f2211c0cf02760164073802105f713bc3bb803f21d903de658805d199203ec674813b013a0164073802900e601bc05e80f71abe03f46b084ef0eee0114132c19f1aba40946b140fd996204ec02e8cc917aa2f6404e80fd196200c402c80270b5a14fc6ae84fb0a22142c022906321ca358c3b390391c2612bc40485b1088103de05e806f00e604ec02c80e701b2321401f877709de150c6b0409d80ba)))) (q (q (q (ReplayFast.packedGroup 6 0x2440b9442f87120a741a6442b834206946484423872a0a7477984a8883f0f6484b435f9ebe42ba1acce651d6e05941c1427784ee2a1c317862d06b10cd63f2876b0a990ca61a3870885d31b347774277865209dc50a83a306be0ba44dc8f7b06690d7e54186350c660d6651c856115150ba61948277142a0e8c123871f0c5223c4476858b05d22a34334862706562a2c31c8a3910ce3adc0f28f3102ca3992195c75b1be50ba654486cd06960ca413b8a150746091c2fe85f70c5223bc372832b1c9222bc45688ab116620644228e6b0ff21c2438585cb08c60d6454586db0ac2157c2d485a714722a040ea841506be10040a182e90d4e0adc2a6815d1e610ba63e685fb0bf23b5417484db09ba29521afc7cd0746091c2fe85fb0bf218a4149822104e602540c1849b1e62034415b8ed505d2137476643598bee0ca413b8a15048e0e8c1958a890dca392445987f9069618e41ca8a391f220fea199c7bd1f2509de1948333075e09da1a6c3b71dc22fe2199c33304ef2a2c31c8a390aba2a0413b89b905760d342b28dfa866709dc4dc82bb0712158451c8635150637cc3ad833284ef0d342b283290c520ea41af8a8b0ac21b7413b8a390e6a0b1c31a875b13d62a0c54684431d5e172c2f488af150a216477f897c869b0ca42fb86290bfe0d641a689b907520d7c54586dd0e6a1d6c546888313d60b1c13bc32907520d7c54586290dba1cd42b08a390c6a2a0c22181eb0d0609dc0c8830a86bf0ca41d488f111da18cc31c8a83049228e21a6c35f069a2a021afc35f06b20dc475488a50fca1dac15d83890bfa153434c84db14ee0ccc848875b0e4e2a2a199c33315190d8e75488a50e4d0d7e1db897c84931b7c0f5886708560924122802d059a044c1854359869a058c540434d8aba28e431c855f15150d0e1d58f84866b0b243148a391bb618d40f58a8286670eec19286e515110cbe20385c286570ecc1e0837d059e27aa194c9510c762a2c31e856114710c962fb85ff1bb90c561198ec0862321ec3e9831686031bf42e342fb808204e43ba42ed83da3eac0f742db80f201cc155428381b23c6a136c2331fe20d82132c1450ee9097611a88f684a3024404786268403036426541b782923b420d8c6f91dc906b638f8f6282b70e2c841410d9e623844081c16902ca395207fc0d7011903f623d849881f30a7433940f78b1e163435e86b30a3a036e233844881a7196c14640838a0606bc283405d8d8e1a4a02dc1d91a7101660a58323024d00a63be90ba8007000c038802121da00a486f8d028053005c0014027820640fa005c07f0015006e14180fe802f01d403881c4801702fc04d4003800603d40798ce919920cd4001814f001640cc07a8ce901e6332406a832e8017000c0798cc900e603d46748021035643b2001c05901ce006c00b8cb100ba359402d80831ac2118c00580d301ee05240018d5f01c6240403d8d5b08ce13bc07e8d5c8007002c07b814901063584658800309de356c0138045007e3574642846501aa40ca013ccb1001603ec67480f70106358400180d300ba3594231805b0062016401487710efa009c03980db21ba317c24890ba804f32c40738021001603ec67480f70106358402d805d1aca118c02c80d300623a3c3c6810b05b21dc43be8027031a317c0408099049e07b469c82e11a9e03e40d890ec81f321cc6ac4003801603dc0a480d300ba35940418d6108c6016c658805901ce006c00b8777021a011401f80030f1a3574642878101aa01ec2328d5b218a14ca07bc0d3001601746b280831ac2118c02d8cb100b2039c68180f71abe03e46ad84ef08463b5c3bb806f0e0a010c6a78d45064e0d8207cc0fb19d2118c02c80e701f21ddc022819f1aba358c28c88fa81f3008407c807321dd03e607d8ce90062016401490dd04da124462f808101361dfc81b826481ef002c07d81971962034c02e8d6501063584231805b00b2039c01080df04020bec6ad40d3817a002c00d801701a601ec0a48d030182031c07b40d380ee00840698c5f017a407c64280c106c5034e05e843c801701746b280831ac2118c02d8cb100b2039c0148cc90082002c6ad84ef0eee034c27d85011aba111c2338d5f0196031407bcc5f203e3212069c10d0f2220dc231853080173324020805d1aca020c6b0846300b632c40188059035a056c681800b01a603da005c463036e06b4020800b01f106de0d6804100620164073846d1abe033c3b38e8f0f261e3408e810b06820b648638d4e8017118c01880590052437413684910946317c6af80c720b240dc74788090efe208441a809b098614d400585d3087d03e623181ad008200c402c80e700523574232840704da128c62f8d5f018e03e482c8e8f1a9e1e4c3c6811d02160c3c16c835a835b00a427d85011aba1194223415b8a6606b46ae84651992010402e8d6501063584231805b196200c402c80e7005203e46a78155206602f406a87710eee32143be815a81f33574232846300620164073802917ae2f4c38280f909e213ac86e84310b2606dc2518d5e836f010406590590ee61e4c42d811d0bca179c1888313062a19542db41ad9992010402e8d6501063584231805b196201640738029035a41043ca87930f1204340c68c5f20b2357c23684a321b906b6658805d1aca016c0418d611992) (ReplayFast.packedGroup 6 0xed41c48e7307f60a8c21782bb0d960772084c3b5071239cc1fd82a31d0a1bac21782bb0e2e1b2c304836d0d523e243e988890fa20422742c42f07120aec36583b51ce63e341fd87e1054607763e687d5108a0ba4084c2e7021207721bac717107a210c76a8ea90c120dd23ecc38905760d2c1dc86cb0dd639cc1fe819906321f4c3ec87df0f96224c71f82e70e1613ac1b64e738dd60e2415d834b0e2e1fcc3f88e710fbe182471f4e718d9642720eec6eb065207747754e698e963342732c24919d1397e1248e26998f11fc6634e478cb62dd208bc61f022d33a62c5864b09ba33a470b4e438542056a6e3c6cb083a23ec83985369a8b161438b82bd1a890cd626c816308fe0cd46e34e39892619d2216d053085a16a2713c4dd088616ec205842c9c2f1374221842d88e210b26e9c6df1f6905f604e817d060534e632d829d16eb107469c49758e2a2dd44ba4dcf8dd63f226aac4070b55342e37e8ee299c7161c6e74ce19baa374c7984cd797e23e22668c0b30ade3242667c07500de0aaa663ce431ab9330e0be82748f73342c67081af19850bde7c98e151cd61ee208bc2f7022e074c72f4cc584660aaa64cc0fb00b131de0cb8ce31a2a029c05181b3016e31da646c3f5215131b664681a1199d31ae1f98c6b19ae06a46364c6b834a068464c442b8856345466281b918ed10ae2158cd1035231aa641c39d1eb131d602c8df11e3631d2634ce1718d201640938d5500de06a478d8c8298d3331c6348df11e35385e1f98d63034a06a46648c85024e01bc78d4e1589b215bc241854e9c1319647424c878ade379a63ace09198606e463a4c69990e06940d48c689bf70d1c2dac1f90b6937c6038806f06c134062e9867299cf339c6804c879aaa321c02c81a11995331e6aa81a5198d339e673819f1aa937763e983189b9f07e41884d278daa10746938d5d89b235726b2cedf10323c5a6afc62b20ed357623f854c9aa732d46bc84ef1ae935466b98d5107ea34426a2c6eb1ffe23ea69cc62b0bb214dc42386729a4f422c2cd4d0980b2049c08a830699d3102431346c18682404436083fa99bf10242194be784660d822cbc6d50c56176426c841d08fe2f9c2cb4cb1859210cc5a68435005606b403b807903de387c1824c89868e23ec1fd87f911252f9e845854c971b196c33940d38f7a18c432d823b10c6034c5c681a917cd320657981ed085931c61f1837e94b71ba4295870a8d831f2c3f845b983322e42222c04d088a00b202dc39300b5168e114820887db174c52d43eb8b460fac1f68d088b47354c1f78d1288271b0435b90750b46104c2dc840d1c8d104e7a1861b0825317e20385a708d62f4a5ecc0e505692f5e2168bd38c9217cc2d341ed95e601e423881ed0b5125be84b861d1b75203e1df896e8b6b1b9c32a85d30b6a203c384496f878625ba5b1c63104c12d0e72c909906512cee38a84d910f52bce2d7864903d91bbe1e385770ddd2b861e385710e792ae61e385710e7d296e72c885d10d52956333868d1dea3b8a286c2451ead051e649850d18e1022e79480bb01160e0a096c50d025a051c1834a3b8d9e26ac84c88fa913b199414a823b1139285e08d856b19bd26ae2ec80f892031bc46e08deb1c92181471f48fb8bb20ca2166c6c1059a39a42ad47a98dca1b1c3f887ef0ed2370480087248e0f09042cc85970e121c1c1a7835108b6076c3cf87a10f521dc414d83ff01823864143865f03fd03e632d80f8840b08140e943298dd60ca2036c2470592219c0f188fa80d700ec036803900d60d8418148fb848e3a0c4338651045a0acc01d806106b2043247bc06d00763fd418248f5805a0134220440f8056103c22048cf85923cc241dc83b0e49225644086e507e2225244ec4831f663e4a44ac5d9200a1692441c6410a121aac39a48818cae18ac2d285d920d51f261c481d9071e1f24174486187260a5411d8f0290ab3f4430e841e90a70e341208efd10773a9471f47d783f21f5c2e78efe906f0e3439288991bd60eec3788e3f0c0a1e6241ac2470c8a3492418c247212d207614e8e9687ab1c943e083d490270e643e08fc68e771b5c2ec873a901b0f841f1824702da0b3c1c1480b88fe20ea3fed09b0ce51fee32782471d351f9e4db847f13591e667a58e488f2f0e447528fc48f23173477f438f85760e3c83e45258bb2149239dc3450dd61c222dbc5870b6d1b2638f8fae8d331c7c7f5443d8e2610f2218c62308610d7e316835e8d27114479d409f8422027a305c2171571045e0a881168c031c7c78745fd809a3c4a1a6c389069909261d482488bf71b447b340f98c5a03e22fcc38b0e75006e10b801a80bb1b9402e436d8c160db22fbc6012031179e37a8a168bb715c43f345c789b239ca2e0c65b113908961128894888319ac22041b7809206da2dfc13d168516f60648b3a8b77162c7df45ad8422433a2d0c33f119d167e1cf8f7a837b15940de459d8dce3cca094c147025114fe1188af28a77084452d4427890e109a29bc62b0d9109a630982688a670534640451b8c7e424a28bc3a5103914461168a3a8a1b052c7f245098cd2214a1e4c7170791141e37d8880800f00fc003446588ca145a278c46f1c350a9637b82a489bb1b7c7b844a5839a39c2251c4651c4d126e01d8e1488831bdc7a1443d8b0e373c73a4431804e)) (q (ReplayFast.packedGroup 6 0x2740c8830284a30944506426d8dd60f4a128ca2902e727946e38a248033006416a817283d30d2c1a3899482e727941ed8347077e33c46f88e0119ca0fd41368cea820310ec2db408fa18e3cda00cc2d50032040437d8763075e003c327871b0e5a060c0138173004a008c047825104e609d4335822d03e20acc0398bd682030d6c3b183af07b627941a383bf02f635447f88f1d1c9e31b200cc24f0ec61c8416c839b0fd21e2c0bf81830dba057416a83af001e193c38d810113ca1bec1638dd90862009c1858173007607540128019011e41b431382930ca62894506863516ea349c510410182fe060c0bd82d9061e0d1c1df83db0812039c080906f061637c40f482b306c204c40858caf07ea32ca204c71b02e6009400a80190122023c044906d0c4e09d47f8874703d2049c1b0842a85ab0b5479882d71baa1d243a58763075e091c20f88cf06b6003c327841308120d2c4cf440988123b747f881271d5a10aa209c7490e961d8c1d7800f0c9e0d1c2048edd1fe2049c7568c6c881309cc0c8818d18ee0fd4673437d94ae382216ac763075e091c327818304ea09cc116817f02f605a40b2872d083e003c7f88f1d0566049c1b0807300c203947bc8ffd13fa091c873841f05aa1d2c4ce842b0696265a16ac24721ce107c16a837d081200b40f884131c22317c3a3842b07ca0d2c1f98c7b133126760ae871b0e960de42158e61069607944d085971339102612390e705aa0df401681f1082610245e94ffd8ec60ebc123841f0c9e060c13a8273045a3fc41b08165024e3c740bd8d11868e31b621583bf0e9631b46884feb853a196c39d4fe5955a27dc6e38ab09fc73cfc3934ea784823a9a7edc89f105213ca7e4c89f1b9b211452d42618c763d3c14a823b04c222824a4cf4f1b9a25227e0c3b51e7d3efe722841d211d3ed62c38fc09bc318fc3468de10b5137be0f590531bde374a7c8c8a50ff2227c42283fb1f221c22009c0130f193cce1c683b51e653dfe1de8f7e9f5f128c23285e908853eb6380860083771b4470a856f0166210c3b5879d114606ec39183f50bfe0bda7d5c14b1d253e8e22186831c393e462e582930d190b361668f8d8c3e1b0a72dc1d5048e396a7c4c38d1d3d3e1683483fa859b0b2c1664f7b8c121a941b74df7871a37da795c1d51f6d10862ca84208c1b0b24795428f890a0ff207cc6d10c5a1c8c45087bd113e20a444c8e57114a1fe414e865b109a03e433a8f71051e118426c828b1dee3724306828d0512031410b84bf10421dd47bd87789ee3118426c828b1f721534306828d0512031410b8f71035210047bdc145027a13d2147c043007e0a3a7b8c4d90a9a385430684bf051a208401f87749ecf0f8c6414f63890a0ffa7abc47b10c51eb620e8fa2850f066c1a7809b1c320a1c3bf865f0f5a07fa148c0b305213a7e74f87269e8f19944314e2d9c5a0d4a7a1c1d504bd3cfe1c68f3a9d630a7432d8ee51d623862680c6551a013b461a386eb057a0ed47684f3b914a1fe444c8deb113e1f541a386eb057a3b4676b8ed107f937de3928df711313cce3758ffc9e4310542d54f15872a3c0e3ff8a31913e1c9a4d4c2951fb5268e1a58347134526161a58a5a92b315bc77b481f86961622401c959052a26123ffc6eb057239c23bcc29d0cb6181c200477382da233a381c3c31f25181e0cf819b0a8e183414645e182ba233a2c4c3c307f506d66ae81b51bcd12166ae819f1bcd0b16164839d1e4d0a9637c90a4847f0f6464141cb9e9e39ec78140ed859e0f647ec401186a20d3c1a586d109b218b4391889f10520a2c24888991cae228442687bd0e2226ac07c829d0cb603b42e585e10ba61c1438186751b92153427984f50aca1054075801114623eb44d440ed8cb613643068607090a120c07640118dee172c33585c503ea196c15281cb076600fc062823f0ee6162400887790f8d0a2e018803509ed072e33586f7054a17141d98fe2836b06d40cf840081db0d2c368862d0e46227c41488a1109a1ef444c8711135603e414e85e10e0a1c0c33a84f309ea1f1c21080ed0ffe200c162881f039612fc062828a9e2722943fc88a10f7a0f0c78946e78ba61b9c3844f13880206a41464f0f86960f0c2114f03872e41fa77fc3bf07f53bd60b18e149de7196c1db823d0c621f8c6f587b50f7a21343f7825f16c6386433a867307f60ffc10d80bf001611840a085689ddf3574759837081fb12f407e4ded8e2e0af477686f51bd93b961db824106e53b8609281729daf0ed47c64ed183320c6219ac3b906693b367ff8a5a844b08941814ec189be1b0a6fbce571bd637da70ec3a90dbe137422181eb1ba63c9c4ed8471013a029c70e42d385a600b2427c6cb109d3aee0b185969d63066c1ff4a5b8d96296a739c6cb1ce514de20e85369d5f0edc6b14def882a041c27b484f8dd237ba130c7b504c1166631881d90bb2357c2cc86a1109d19c625e8670908f19642ec862b083a12f429b88470ce1376616384dd0886389c79389db0dfe376274bc16306eb0dd46ae4e598b960ca2438c65b0f7a21344388e971cb104263f081091c7d1cee31585d9219a1cea74dc7bd109a0a243398e9783ea3e2a739c5870dce2cea6b1c4d90cb6090438b862f1aba331c34e86a506e91f4633586f70b890db611c886285471d2c0d48d6283bb) (ReplayFast.packedGroup 6 0x13cc20a85a70b9603520b9c5d901ab2d0c32d8972815705cc06a80ab12ae27dc558863105420d1c0da87f5109a1fa20dac9571efe260a055c7630c8e1b6c2c583a70d9602ac4af89fd123224543758347036a1f344228a5b0e122a842e586f90b52075480889d1059206b40f386c902d23c320dac7f31efe262a055c763074e191c36d81b50a5214ac055835b10ca0ab46a782a1127e1bac5f884d90e2a1b2c4aa89390df21ffc66b883d03aa379c2d785a90aca11c484641b58ec60e9c32386db036a0d6c4328d79081214e441e86f91aba379c0ae856520ba320457981ed0816101c85641b58ec60e9c32386db085602ac1a384fb127e14e415082ad1ac103560b98fe50ec60e9c365871509b2035429581b513fa2b0455086eb068e1074147835b1fda335c4e8428f8df2245448c895f074e1b7416481f70d9205940b482ad1316395414a8cb11ab506d629587150d960a3c1ad8865036a24fc4fd8599133d06d65f88dc712b6273415087ff0fe63bfa06ac4d90d9603544fe81b5158105ce3b183a702e6162c36d8647058a14a429586c10a6e255c482890915360e4c37c842d13891b062c5895f1232245455083930df22744216c1ad05921384364842d02d2079c78645378ec6191c36d83a70d9602ac43285370dd61b044448e6b1aba379c0ae856520ba3204579840b080e1b9c4e1839312a91b9e37c851c8d831b9c38485cb0b52169c76984070d820e4c4e18301139d1b064aa830112b902ae3b186db0b161b041a380aa8d831d8c1d382c900d61c6c49f88d513e60a8437c86990d861b243a584e302f605fc1568f7918d231d2055c763074e0b2403584d90c8e1b6c2c5871b0d961bac360860d122e187412683b30e961d1415686c310a2223c44488930f7a39ac3fc8d5d01563de40c4886f0542339a437c779126502ae6f889db06c23df40558115032d214637387090b9616a42d384a51ea6171403386c9153d1b06164806b0b161b2c0ae816502d205fc6ae8f791bc620f44ed81e7108a0d84373870900c6172c01685a7081606b470386f9153d0b163b183a702e6191c36d86cb0d82257c55889fd07261364375834713a21c2c2048889107a209c6ae815d05891b063b181730c8e1b6c31786c112ae27dc1508347081221bc3f4ce0914c51b063b183a70c8e1b6c36584d90d82219429b84090dd620f43858d5d11120574413905d09e6105457946c188fe136438a8763074e191c36d86cb08560cfc1f2834707e23de449f810702fe062427a891710561d2c15680d312d910ae164847f09b21c5431786cb081220f46ae815d070608e4162882b105a2244385869d0dd6218c32d896c858b0b241c1824d0d9613d42798107082a3de43248df11efa02ac0cb41738ec60e9c0b9852b058a257c558891915822454550863d0726107437c89d10dba0b24364815d1aba349c41f825b10323fba162c5e308560a3e164806b0dba0b141a3828f13f5178e29b8dc70a7f256c1c989cc8a6f24fc1c9899e858b1b2c36e82c900d60a3c4fd890f12b62a7437c86990d920ecc3a4815d131235742da883f10e22afa147cdc70b2e23544f9815d0df21b220b9c6cb02e62ac44fe8ac109b206d63758347083a402438541738856035626c80d513f6256c37582a1068e1b2c3858889112639ac3fc81b481ab1b2c14740198ec6006406a8172851f1074428853682e71c6c46b88d9141a05cc37d81e91cbe1e2a0b9ca1f0e2a283451483af13ca05cc1a383bf00560d6c4d38bf10ffe1fcc41e828e81ab0b143b183af048e107c36589e7148a0efc29f8a411ffa035229fc3470dd632246af829303aa3972162c763075e091c20f800f0c9e1c6c16289fd037a0d1c7fe88cf1baa0d6c3a482d59af6023467742c58ec60ebc123841f0c9e1b2c16a899501aa060c13a827303aa0a4c16289f7138a0efc36042c58ec60ebc123841f05aa0b144ca835b01aa05ec687817f196a04ec32787e90a5214b4295853e81ab1d8c1d78247083e26541ad82c5001e193c38d8dd519de1d2c3a48d7b011b067c0d98d0f19160354046453f8c5e093c0ae817b030605fc6ae8d0f04ea09cc6318d53107e0a4c01780c70a7e101c4268e091afa35dc2f18dfd206e40b24cac2470e363d643a48ce8858b0cfc16288648fd31d8c396864f08121fcc41e8d5d02ba37541d9828e85ab1d8c1d78247083e0b54215caad1b8e27da16ac763075e091c20f87e905aa2194294842a85ab1d8c1d78247083e1fa4432835b001e193c16a8dd5202e1d240c88e1119be354a432c34b218110ae3b183af048e107c3f4835b1af21d8c1d78247083e1fa41ad800f0c9e1c6c16a8dd51e62405c3a5874905ae029c0c68e3b011a10aa16ac763075e091c20f82d48fd31d8c1d78247083e233c16ac15d1ffa165c4fd40198e360b5400c86fb0862389c506878b943e28a44d3834b12e2136414e83c30e8e21b443588771cd61edc3fc87791ab91d1e31785b79c122842218ca0d03d328a45128d3912e1006616a876303d20062209cc87142109465c88d1510f606bc6ee41e984a200ac1ed81e888131b2c41488450e1e1c2c2e5869f07a73b3c2d341e983d20d6c3658a1f13ca269c51489710e2a136437583bf05722fdc4328ed50ed61eec3f9877880570ebc26e844303d6385c20384710056110471e8f2f0737))) (q (q (ReplayFast.packedGroup 6 0xa44634c38d0d9631a444c872698d30ee46f58839138a3f144c14c63871a1b2c39383b911323cfc41c89f698bf157414885898d963d3c45287f91132395c1cb8bd70696245414a8588922b24544c14bd7938a25644d94bd392e2269c14a881e96872d0c4fb4b91943a26144d349999332287a148c55d05212e360598575194d26a647f89551cbe2a724cec2950e0627a243cc16d07b2245a2ffc971135228422f3c845105e14ac43c42918eb60a442ff85e7156921e64ce8a5a8bff0a442ff898312ae0a5411d887911422dd63de83c3157f3e4c5314a21908a20a436584f50e160d44085499d867e34ac28245ff8bce19a436585ff157e3d3c44c8e5714421b2c7a7889910721b2c4ce8f4e957f2afc7c48940957f24cc334839f144224ec3b5815d11460f0c39381bb129517fe2f385ff0d963d3c45287f91132395c1cb8abf168725644f44abf868e3dfc48ac95912f117fe32186690d9624cc49f83bd129625642b780b30cca20fc41e876b1d6a1ef442288a309760ca439185cb0bfe3e5434645e78eb6179c4b148938b9e2b322f3c75b0bce280448a8a2d131e0edc11d829502c6224a2f3c75b131e0a540ad8a2d05920ef411d8925124618dc36f8a6d0ade0bdc7c9815d0f76183448b882f0e8a179c3008aa48c6f263c38a8ac50b0a18dc3834a578d963efc2ce4a21a1660e7c2b2893b13b705747dc49cf9e9e1c8c31c894493470d1c7bf49a193ce0d1c4a28973132f0e5c7bf4915873e24ec20f898f02ba08e414a83c311270bdc53648539be23312383c89d14d90a46322824f05b219a43ad86cb112624544c1890512122ad448189070492236c5568a1f0c66214c1db8241071a1c944fb88a1113e226445286fb1dbe1ef44228deb0ff20dbc35082c10e0e172c2e78aaf1dc607d45318665052124563ad86cb132e3e243cec4d9131e24541db81630f3a29b24cbc9970eb6236446b82490f16267644c8e571333256450849978752191433482c91e623a0c2d88c8300d60a9c78e874b11b6018c46a88bf11ce0d841a38cd0932b248c49288db14591e7670a856f12320bdc42183f50f3a37e248cc48302c60ee42b78dde922b09044c748df89b239ac59d836b0a9d236e1d482c9048e043443381e306b1224e3ad856290ef1c8c7ae8639148121be51689e50e4e3ce41364851941a28943c5841d1fb5209e3ec87e994020e344f247d98d9609b444488270ed213cc20a84dd0f160e3429b858515891e2e5168f5d14491b0626c8e6b0ed235742a68f6f14911a66150829d126519d61a383b504da224c3fc83fc8b8f171c76b46558b6e1e2a324c3a51ec9171e7b4826c80331d8c2b080188b830a541a6459993461b2c55889d1158227f438a84d90b0a1bac15c859902e614ac4438aa10652167437c85cb159219ac2e281f5077e0c422ccc59904d916de1d385b1848e107a2d7c1d50139166644381738dd6421a00cc1730032291229bc717057a1bac7ff826c80330064015876289c70b1c08a8357060d10be33585c287db0a745c6410983aa041c185402b947e136401581090c8e1b6c38d897307da0ebc6ec837d135d0fb64b9829d076e236c46f894507163bcc7ea4109948225cc31585d90b0a1c5c120829d0cb619cc436835d090628d2015c6cb13ce390c1a38d4502122514520802b135d05ce0b983ec88170edc1c4834b208e2fe21f6c0190ec62ac40ee833512bd07761d7898b076e0fb42958aa103ba058c007864f08fe245448c871b1dde35744e8883f0dba37648408edf10322b0427084e31d723c5a1f6c98b076e0ebc38d81dd02c6193c26c86cb1dde35744e8883d0dba37644148ac1083a13ca0eec98b076e1b2c0ee89fc82e705cc00c840b12ae260c31783ed085b11ec531442b876e21b443588770fbe1edc3fc8eb087db196c1db8e4313ee1bec11e838b0e2e0fb4557866b10e21f8c3fa8f7b1f663ac2205c17300321b2c19a840992660edc0b18d6287db161c32a83ec866b08f41c5833483db0a740f641738ec60ebc32780190e3605cc204840b155a1b6c6ec8413938a0d2c21789828817211c5314409849e27dc1a38dc7155a00ac4e287d91d0905ce3b183af0c9e006438d8173051e1b6c6ec86cb0772058c7778eaf12d10df61a5842e851f1b2c0b185971d5e26220b9c28f005621940b9899f085e25b21bac3b503bb0af4375816306e904261c481dd02110dd626c8374851f05cc75d89fa82e7136436583b5057a1bac74b40ab82c6357200cc0190156283400c80ab143e05cc4a0424b8c5e0df4643417394520a84209862f107e21342db40ab8ec60e9c05586fb083e24ec1ec82390c2e1874310824b049a05744b78173147e29144a2897305420f0c17b8a3483db196c33a41738aca0b3c780816502ba0e9c0b986db1f9a05fc162802d0d32102c6de86490b4e07d410485cb0b6206f40f6895713060f0c2e041ed9aba20fc41e828f0a5607b2162c03d007616ba147c95513022a7c1e1887083db1b2c2e38409082a0cfc1838af282e70ab40de817312ae2ab44c182a11c8d05ce31787150b2e256c4c482a10cb60f0c5ed8cc681571d8c05580d5874e1b2c51f88dd11c229144a289e705420d1c0b98a410db6191c06a852b147a1be40da835b135e0e4c1568d4e836b162c21640d58d9605cc52083470dd613643858889104e) (ReplayFast.packedGroup 6 0x12241b2875f07720f8405d8da7193e06cc0dc8cfb1dc2336a5e9c4cd1c16147a4e8cd9b19f206cc64d433986ca00441f082c70ebe0ee42c08da713a2187419c835717ae285c1c38e8113f90ce66d387011b060ce40918bd31ad62f5e7198ead193e06a46904bd387e2285e6c78185142d2d0e16d869093a3369c32189d11eb6327c0d981a919f605ec69049059252248c48288e514771b946eb4a179b4e363c67d819f031e34824fec38d0716258a4e8cc2d185e189a254c53910ca0d6c3b18c0b180e362429589c313e612a455248f797a62502407c3c312e116d63b1857b09be0bdc2da855b076626541c6815d0e4e3a944cc4779886e10ba301ca2d143a135c301465382da245a2dac57b11720bdc7a8865307b2289c51689710ba60a7472942f78df215ec3aa41cb8a5636620ddc0731be900462ae801080db362465b84ef1b0900460dd80190922004403682f711ee136438a886506b61b2c0e58c070ac227544c78a01077a16d437582b902e60c44566888703ea19ac19486f71f150bde432835b0032301c17b886506b6301c3bc880e922b269c6e789e4901f1c4443289f7138a12a637582b909520e54383ce71113d0bde388886513a227f41ca87ff113e18da036c1bb00320bdc008806d03961584516898f07b20b3c14e8fd91d39072e0dd856115a501b600c806d0c5a1b2c39188991cae2f5c7878914837b0d2c211406d9f5228a2008c2f7037600643658561002206f45168ab515a628041cf8715068e263c407829d0b6a2b34335806d12c60ab43188beb0e0d06f60de801105ee124436581cb0ef31b2c3168723114a1fe444c8e57113e211441488a1109a1ef426c8b43122a0d1c1df8329053a196c0f687791ee1072e4c189f7143e0ef451d834703961c6e556859f12ad144e75f8958837b0bdc0dd8019156228a4164839f131629a4045856f016606f465540118ac20bdc0dd8019142e287c51681bb145225c432d829d0df60c3c38d86cb0c5a00443918e53113e172c2ec85d3108a28945138a5b0b763d4421785131439285e1cf88548f3b14ac4c0441388262ac217bc79d05ee06ec2b0899593aa2b4c1be898e8f3b0bdc63446378d961c9a17bc56105ee2ad453681bb15a6249449183b902c63bd441f8843109a3aa47b5896304922b1431585d907da263a1fcc38d0d9631d464442f787720e340dd86cb1d3e0e345588a631912260c450829d04820cca0ddc55d03750a462e58ee283770a440dd88f705ee14e42b08aa50a5615ac2be8db485ef1e7414881b1076606ec31b88f7132a141c2b0886506b629b44ea898f140202cc37582b905ee0e4c4b18e831c66324a17bca6d131e02cc17b896307463a0c7198c8a85ef1994059823b052a229c17b87bb0f7a1f543fa831903320fe24cac561145918de37c86430cd215844918925156a29b45168995073e0b244b1898f04760a5417b815d0d921b7c31b47c9938a255c3e48aac93333b941b8896891ef158455a479d837615843ce8ab4837715740dd48b98af6399a413c95518da0ac47a746038e421b2c50e852b10de209c1cb894088033b9c77b41bb8e220a4436581bb0a721004301835b10ca301c6c4852b13863c544f947578a721b2c3938d99184222942958e110ff2268a301c2910376100432186690afa1d443ab86ab0d6e0f6c1cf808b11ee04b43038397196622e43b588a31eba180c49f8a1712a922e62be8b4312b2285c53046079b36326c0dc8cd888031bec2be8e8683770a4432186690e3606ec200860706b621946048cb1072e0e5449c89b312d2269c74180b301fe324a303c58918ed100663481bb852206c41d986f90c8619a46538cb1070e0e5c65784011eba0f6c0358cb30376180e46d859f121d06ee1648397070e22e44a5895b12661b7c0dd815d0d9110063348291194e190c6588397195e0e1c0d883b31cce159436588a1113e226445287bd108a395c3fc8b43068e0ca42e5868b052610044cc891500d632cc26c85491b92180c3034cb39212236c4ab4caf8e423f4465788d911ae25043b5824911461e2a658c1b1076619a43658727113e226445288451cae1fe46578b43068e0ca477d83fa995f3f444cc4ca7852206c41d986690d960e3474f838d0c86298c4c180b30482199464488a10f7a3864453829312ae1a3c1d48ebd1935322648289091e9e3bf44ab82491559321e26b86e90bcd31b65308955063626024d1c9f312aa268c4c042918aba0a42464cf7b10f50a46148875b119227541a589251246190c334871b156a31b4516898f190e258c05483a31d0616c413480ff06b6384475b8a6d1cd23f62643c8c90eb6263c14889d506960e4c11d82950eb60f0c1fd87f50f7a31ee3818a6c98db23243ad8ab5052227544c78bf90fca1dac77a8a6c919315744644c5f86963f1452d8980930b25544c289389193317c14886430cd21b2c6368c7b0e4e0e1c1ca89a7118a232449c824701523d744338269139a07941ac8e10990302cc6454c7b8522226472b8c7b072a2f5a63dc6cb0522317c6368c77113e1f3463d88a50ff2226472b886512b2252c5088e8305260fec1df89e898f727144ab89f7143e0e5472d901098ef1b2c640872718ee226472b895918f532061c38395134e16c449c4c7b94220b3c1ec8fd9129531de4ab80ed143d31d679d89f698db)) (q (ReplayFast.packedGroup 6 0x182415f86e5072e0b241cf8c7102ba2b844558e6b1c2a29b2304cab51ece0e5c4ab452d87f20e7c008875f0b0203e46cd42bf8aba004455b8011000e280c493892b07f20b2416c839f0ac21d7c56d8f6712ca0e5c15f83bd13210afe26c8715068e1bac3658c1f0e4e227c45288451daa1fe41368329057e0fec1fe852f0a5a08840668e8f0f1a042c638817f1971181e3308e48852313641a386e50e261b2c59d8311111207d41488328839b1c4c0e643f98aba0fe2192c325106d17fe5008dd713d10fe600885610ebe17fc37280070d960f7c1e38c7518560fe430382bd167622ac570460798c628021fcc561000e0fe455a45ff802217fc51745db8bb622222ffc011000e280c1da86cb0ac22b6c1c68fe28bef0aec1c4871706961ba429584d70d96296c44487cb10f60ba42c28587189e305c0ea8ac7159e1d8439785e90b51176e38b87df119116963af85390d962a9c4eb8a2f09ae14ac374834b0e2e0aec6278ecc8b13198c72440078ac2001a2c1c52b0dca1cf46cb8d2d115a0fcc6e6456d8ad634b229ec75f0a722a9c56d89d70a560d2c1ca8da51b1236647d28e0106460ddc6988cdd033233fa003c0110ebe001c2b686e50a7214f4552855d18da2a6a2b6c0110ebe14e4553852b0aba2a9c2bf8ab70ad636d229ec52b0b0636d428dc57718fd133e5528f4f12a9071e33181c68973162c36d8fcc896737ac313823906e5001e2ae8006891317fc4a0448787262232238c983138a2ab44ab834b084f0e4c4308295097106f61dd86e50e2606f2200c7e1080107360e686a91daa3aa4200c8ad213d0d6673a8e73115506f61a582bb071206f473881cd8c1217da0dec38906960eec3f087f3115a0dc41fe819f1fd1001e2b0800680bb133c7dc40078022001c02e81cd18ea0b3c08b81cd18ea1d7c0de89d515b60aac4c7834b0b4a0a7445987f907f60e1c2c08a6d01163a320dec6cb0c5a06f47af85a4837b275c0de8990839b04c40e68ab515b61b9432b85da839b0ee40e6405d800e004407c811700b903e607c82db8af215c453140f9956e15bc537405d8022017463a8581058e1d7c16d8387011632ac07c833994da02cc4c740f980221244365839701f21b9444a8f550e3503e655b80f913210b6e3af839f1b3501761dc805d055607361c686371132370441c85a5156d01761dc85810ebe315c19c805d156a2b6c536816307a23bd202ec6cb0c5a073432b805c800f00440038a6883c32b6c1e2898e839b2adc2008a6e838f19844bc41b986c621fa098c38d07122752003c011000e1d7c380830f01ba0b3c16d84890b0202ec09882ab03723f641d1847106960e546bf83230c0d04c624480bb0022160463484870c36189448286430ebe124465581e1049e02a41d18e83054e0aa4632886706b200bc05f807f038e07346a68427098a23cc03d8ee31b7204c4783860b1b61109e3448db31db23f5c22c8dae85b70374167800700221d7c16d82ab03723cc41d18e8305523c6c0bd8427072a11c64e289d70ada26ca213cc9b0352346a16dc0110b0231a438f89050c861d7c2488c5903c2093c12380a91e623a0c08682a918ca3c6c33f8679195636cc6dc807f08c23f5a0f0c1230372275456d8963131e0d2c80341b98b1225944a58a3b12ad048e09189d50726258a091c395072e24e208bc3c3078e264206ec01118ea1d7c1f083b90b02369c155838d142d001e0088a690022037463484870c36189431189050c8606e4163875f0e0231d42c0839f1bca18341ac88db01160594091800706ae0d541908117185e074c34484cd1db232fc644860682470b1c09183230662074c0f086770b02190c3af86890d1e133476c8ead02fe0b6c6448d991b2613bc65c42db8a7a366a0fbc63b072e1e6206ec011120a190c0dc870118ea0e7c06e82470152233c741886702d2059415382a903c607dc2c08c6911b63c3433e905f1f5e149a101c4711c3507de024812300f6109c01640dd802224143af870101ba1604003835706aa30bc28d86670a3e01cc16d8bd30d21001e00881b918ea0e7c48282c70e020cec00384c5044a045461782030a3d001e1cf80110ebe1f0c333808b000e01dc66781151c261a4206ec011037231d41cf8905058e1d7c3808049024607dc2598355064634bc30e858101ba19de2628ec88967048c0248011037231d4163875f0e020cdc2c089d10116001c26284c70cee19f42a181c51c463224784400780221d7c0038543099a2d0a003c0110ebe001c2488c93191235fc64d8d991b2a0d3c1a880c5096614b44718ec69927366c6c58e2307e219e46b849d18e3e004448286430ebe037426284c71d7a150c0e280f70c4e0dec4e88c890a7b14f46c54c8985560e5c63bc9650ae2255a155cd1d15b5037638f86430d121a3c2668235055601cc06e8e1b0c4e180435786df08ca14720fbc049073e1c041988327122e07dc36f849b02fe0c0a63aca1f145a28bc3728c6d8ae23d520dcc011037229a656a8ab115a61b946eb8a6898d324b449289091476239a28fc5430a42147c2708448985f131426385431a3e01ea28dc6430d121a3c2668cc50a3e0374251851b08c91f0e32186890d1e333c26685210a3e13843e14bd787760edc4c848df844e0aaa19cc6cb071a2ad456d8a6d0dca1cf424188df115506e600883390b02) (ReplayFast.packedGroup 6 0x6d417686fd082a2b3c7f7825904a612044c844858dfa1b22240c5870cbe07e442f410985920422218c2c918e2280c1a3815d1aba210c3fc8f7f13210dd630486dd06da00ac06a8ab708121cc40038929125a0b241ba843108fa2a9c38081b50d922b1c0ae817f1bc6075431a8d2688fb15ac52d8f2d1bcd10c655b8929125a00ac164833f07e63de40bf818907063eb429c8aa70afe14ac2b644098aa637cc39c815d158e19042cb8ad486eb1b7416486cb0e620dd44b28109919e057408443759322138c494892d059218f414a823b06ea097c0ea830b060a05fc19f835506fe0e0c1fd8e1f0fe618044228a5b154d0dd63d887b51cae1fd47b1436d8c121b7406a802b003221542a98df30e723f9c0ae817f0c5219046f182ad03aa3f9438a847f1aba349c3b5898912b62b0414a823b0cb62fac3e2431182ba357206ac0d500560e9c00383870d96292439388991cae28fc4ac8a3481ab035400383c312e503560038a3f09b21c54525802b0d9603544d7834b0ac600646f9885512e629044f3835b0b0a3fac37582b902e60fe452283110fae221c51e866903ea290c19486f91f1503560038a4b0056182400c86dd0e7221547f3864101a907a62b881e881bb206476f85850c6a0db478b402b81ba0f1c01541e99cc6379a06ec1e9143e00ac06e8007141a1b947248251915639ac2b88de683d300ac0de81e904a227120f4c375075a07a21bac02b03d209441ba43d1883a2732197c5e9065e169a1bac1bd0776271436e83751be61cd455686410c9e2ac41e8895686eb0eec37287370d961d841ba89f7068e0af44c186631c9222b43ea8845062e0ca452d81f50b962a6c0fc8d0b155d0dd60de89c50dba1cdc3b08641120e240c48483750e320eec37287130d960b1c2048957001e3e8c55685850c6a260c12086631c9222bc4568f3d0b9e177c5578edf10c61bfc7db848108fa1b0c43e841385860b0405a879f03b510260de89c5058e1b9431e8983071608f4331888d052a17e419f87b11e860c121e8c2a111010dd60038a3f04a313640b1857107a215220f4c02b0d961b940f4837504a10df631c87dc86eb1b2c00386e515c2058c36088aa84a30eec55a838d0c721e643308a6283d3001c3728a4918da28fa015c0070c1200ac5258ab7145e07a41d68250866b0d2c2e041e9800e292c0f48df3158e107419a87350dba275c1a583890c450cd66f98ac70c82193c56a89650bb20e2c6ce90891b2507a655b800714961b2c0f48375140507a655b8007149607a4128c9d7071219fa0f4c7610c822adc0038a4b0d961b7416381e912ca058c084c4d91aba20f44148def158e107431a8d27021213da0f4c007066a292a015c609000e1b2c00c802b03d2287c506871509b2094420489a706960df41ad8c07122a063c41e84851a2d0df65148007141a18bc50f847f0e2a19544b889410d320ab432d823b17d60d74436874684a3287c1d6837d0d960d6c26c89a70696279415c86eb000e283423f8185031e25d44d389e505721bac1ad834b09b21c540038a0d0d960efc209883d1bce12142b282508827269c4f282b90dd61f5448a85b906310df60038a0d143e1bec47c880f0aca379c41f87bd075e12220f4c02b0c12006420481e9070e001c209867f135e29141be8972881300ac1d6860883d310241d681e910ca0d6c0c2816319e9102632083ad03d2219438b83870d9627dc4e286eb076a0af41d787c912ae1b6c77687e10f9a211417482e703aa16a42e585e90e1a2abc2758f9a83d30eb41c386fb11f214242b283b303d213640b1867683d31bec28483b3075a260c4e2824117f20ebc3f189570f7a0a5455f402b8c12006400386cb1be610c4355802b143e283451281e90c6a107423f86690c8223e42b28de7107e3b7c40c86791c8900ae36e86ab00550a3e4fd8dcf13990776844843508da1a22015c0191be6001c36586430cfa00646f980070d9600ac204828f03b9102631b84090d32182a33fc3b902c6357475989988057001c0158a448cfb13646f986690c8223e428485650766058c2a48677107e0e2476f8819135e2734722847f083a18d433cc5cb212919de4cc8eb30a91190e0038a3f138a2ab41a58389083a188e6bf8d93218e10d2218c609003237cc00387350c8210c400c87350c82193c00386cb0c4618de1568d67071625144ab84098812257a311c6991006257c19a8a4480331d6c00c460b852a262a304c0070ac517fe31c8796857f14ac55242ab93fa400a06ec66312e100462c08d7a800f15842ae8007057e0374155886500221d7c1ad86090dca301c60586cb0bfe2ad44ea84d91b9e22b457045ff857e037430486e5072a27146eb89b28557267c1ca8a0081bb18241e38007057e21941ad80110ebe35fc06e83a30c121b946038c0b0d9617fc15589391e06258a155c6090dca001c15f835b10ca00443af8c071816182c4ea82ab0ffe3db2305c6e5000e0afc1ad886500221d7c6038c0b0d963d3c0fb889f0cc21ffc4d945ff8bfe27da304c007057e0d6c43280110ebe301c60586cb13ae280c56d8ab70dd60ae41ca84d91daa28c206ec55d01b90fe627d852b0a72362215fc3f9073e001c1fc82bf002214b6164816d18e10afe2b083f9000e004429686090c163d9c00882bf0dca258c63b8f548c17004400383f90a5a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x620adc2ad1ab1009e36583b9143a14ac43740138026009c0ad86cb128228b44b889e51e320d1c148ce7b132d056e155829105ee258c500829502b50bde12086cb1e32228444c87bd1bd638fc4ce893e85231b2c4c7896d1f823c62009c01304c30ee440741b58cd21d8a07cc2f70af61d8c3348dba8027009c15580190d96098437d8013036a0a4438886391e32228444f8899114a21146f587f911ee2664197853918be26144e180f912d214ac394819f1b2d0cbe2bd84df1ef626640ae855b08f20cbc49c8bf912650cbe11e838f10c625a433289b2852328b44b1898f066a2752130c2ab0ebe0f846c74013858e0aac00386cb0df606d41488539002625045168a1d12e218f478c84d70a5608ec14a88a11b3221446b087b50ec61d2436f86830d0e3782009c2d90d9609844b188b7116a25544998f1909ae14ac374889f113237144148deb05860b042798ee51442105c0b0801284c303e429c80070d9609844e784cf063f14ac6cb83118aea29b2130c23d0e2e228444f8899114a21146f587f91ef63dac1b7815d0d4e098452d83fb052a2602130c8290f6a18f400c833f06020c4435786df04c2156a188c6cb060a0c1c0ea810704be13d414a879c81f314e4365874b1b3214ac07c8aa485231bec0da82ab00321c7426f857b0b760c44148894112e228943c5863d052a227c45283011de10c463b182ad1ea2359c2f586991b3a2b042e78ac885231bec00c871d09be16ec2bd80070d960a444b1898f158a18f420e8311100e21141808e450b3a172c566842f1ff6101c6ba4311852a08f43dd8c7a86030cfc20e86cb100e20a47db8e4503aa1c14181810709f10a4600c84df000e1b2c31c8f191142227c44c88a51dbe20a44228deb0ff20a1c1fd83fd0522256c4998e450b3a3b940cf85cb12ba3fec6bd42919ed60a540ae89890ab632340cc841d19be0c8c66a42879dbe1b2c143895b12663efc120828f8d4e0dba143cf7b1dbe1c5c00c84df0d9608f47b5836f02ba1a9c2ad8fbf04c311e44c48e3114cd06d615580190d96363c3b186690eb215ec29c8d8d0a562a9450e80f992aa017611e8826805714e40e58aa6804f0aac00386cb141a29244a2823d1e9e228444c88a50f7a37ac3fc8eed12e60edc13082951dca3a441b7808107f6031c160828680330064372805d04a201740138609036a193c01583a500321b9438980070d9627dc1e0834701f227144c186631c9222bc45687d5108a3bac52d870903ea07e454d85cb155e0c041b684071e3e2ab207cc027036a00ac00c87371ecd017602e815d00321b94003832e80bb06d4304802b074a091c00c86e50e6e0e041d9805d051e03e4188428f805618240da83a5048e0e041d983830d6e009c467886500321cdc28b87610dca1b2c4e289f71306198c72488ad0faa2114775870903ea07e42e58ee3155d01760158609036a0e94123838107660e0c35b82b70d62006439b85170ec2009c3278007147e279c1ac8a430522094c2c28a40804f00ac0da82470c120e9400c86e5059e0e0c0ae805d000e00643728609005606d41d28247059e0e0c0ae832f0e6e0a3c18f88310766193c873800f0e261c7c3658983138a198c1a58e49115e22b44228a5b0e122a6c2e5870106da2ab436d84b90b52009c27081e502d200b21b6c42d01b90cbe02e8a3e863f0e9412382cf070620c432790e7001e1c7c36e87391bb605fc0c1876102ca05a40f1830704e600b418f867b08223842147c8e104a224220ecc3c50b1106d60ec81b500321b94003825102e71b940b9894483b306d400c86e5051e00ac16486090742076400c873718e10c46792873c83b300ac30483a100320b240da86e503b20e0c147c15d00bb2b842b8805c83b300640da86e503b209461288ae083b30064003802b0c120e8439b86dd078e138c16481b511ba23844a289731f5a0a542b88539147a15fc29585831d5a35b20dac95700321b944c183c70cc60a5411d8e4916ea22ba0b9c9af0696121c4b9410983aa349a00cc01900560e9c30440d58ffe227a04ac2951fb9006606a802b0c12042400c8ab713ae1c5426c81b514060d6c0ec8965077e0ae4375834b08fe136438a86cb012a05746ae883d08fa1f544228dcf1f6a2a9c7758329180e2b3c0fa85cb1a161d8204ac64f048e0ae4375834b000e1b2c28b83830ec21cb41478ac7202e161420e8635012a05cc40a849e851f1adc4c8825319c62b3a129c667065d076637589d706961b2c1c98cd717e235fc0ea81d902e61cb43988ac7110e39642d441b5821200644eb834b156e182406a802b059e264423e8aa70e02094c08b81b512c9094e38082cf08fe24a449682470c9e3cc46ed815d02d2357441f8edf10323c5c56384b903ca3c320dac929125a0e4c2138295158e0fec36d87f10d9239ac18840198212182406a802b0d96006444588551be60ecc1ad8865180e302c6bf81b509b211fc12982470c9e145c0ae8d5d107e20f476f88191e2e0a3a129c86506b6001c2f185990cd219040ee8d85083a14fa0dac86506b6001c2388aad1fca193c20e866903ba3612084c36d022e03541b686cb0056182436e8ab708121cc408489650c7a001c23f8715125224b41ba8a03068e10c47cc815d02fe35747bc8de3107e20f40ea822f08fa20644228d27154e0ca456385cb03ce) (ReplayFast.packedGroup 6 0xa3c0778123038329240e08a2c8247001c3658f4f0c76228444c88a51dbe20646e087f91fd20fec5258ac714de10742cd847b02450a3e4a2896312ca18e47e540ef800e1b2c0778f4f0f1629240e0cadb14da08f431e82f681df001c36588a1113e226476f88291b8237ac7f48a2f14962b1c11e828f1f7d01761dc83c7145d008e00c802302da017400983a7073e03bc0e0853910ca0d6c1c386cb031e0bac2958d8719e6067c68942eb899e39ec4d1405d804600640b68013074e0e7c07781c1000e1b2c02e894512c6261479c8f1880bb0064011816d00260e9c1cf80ef038214e4432835b000e1b2c19a82eb00ba14ac1fc874b077e360202ec05d04762602175c6cb140227cc104cfc91e310706432835b00260e1c00c80070d961be42bd82d50232185423c861b091a0ecc45c80bb0ec607044a28963127e24e4499894b0e223c64059889f16321ffa0e0c86506b60cd431e81c104123d3c4c78a6d04763dfc05986650fde2c6458e885c84131bac31e88a1113e22947c888190f9a1fe425d8f7f07f612744b4825720210706500896d13d23c6411d8295016619947898c9081df004c011839f074e00640b683870d960b3c1ec832f070a14e411c8f5b00ba14ac077834b14b6223c44487bd0ed20704393896283833d3c4c7831b14d903be4d9896901660f0c64e405d904e2a92011c0230032070400940238046004c1d6812d0412180c077805d002508260118013075a0064102c6f90af60f6c08c412d80260e1c00386cb128225144b1893f1e320ed479d405d870e14e416c80070d96081426b852b0dd2017433a8ded0b8e067c625405d8d96001c02e88d311a228041048f1907720b0c160889f025a28844148161053f1e1c2798417016903be00c8539070e1c7400386cb040a135c295855101de162c36f829f0d861d343a183b91b490a7e3748387056e0bac1048347180237b2104ca0107723712102c23d147a2a944f9863d107503be00386cb00ba03bc2c2841d0a6e13cc5008829113e3c620dac6cb10dd04b600386cb0b8e3dac4f38a011d52229478c412384ae127a077cac51e6627ea02eca491e66279a011c0190026070409686fb0026006438e80070d960eb4011894512c6255478c84d70a56227c414884509e6213c20e85cb12b616ec2a882fc8047004c1d6812d0df603bc091805d0a56006427286fb058e14e400386cb040a20a4422884f14b6172c19f829f05fa2d340da80b910d202ec03980710676008c223842f04110bf626a86af0d960f4c308863f0ec61d4214fc973146a0a542ba8b8d1c6635b202ec6cb00b9048e00983ad0a72006438e80070d9616ec0c38479091a337c091805d040a02ec2958829036b06d420e85fb062236aa0dac989171a299a0c3c1850ab504663aa81b50eb103be1638013075a0b6409685390df6006438e86cb0aca017426b852b0dd2081441788450bce1414281884f14b61d2c08c804108ae0cfc1a78351189e314c19d8ed501de0a7c17e855919fe0664698818721aa32f217ec33f058e1bec08c833b18a20b642dd908109360bfc69f8cbd2086434a14fc0bd053e237c6b7420584c21eec44f8f4f145a263c7538a6c80bb2a9402e8a1c825b004c00c812d0383157c1d8412d803215ec26f86fb00260e1c38e80070d960b641d685bb01f20ecc0968941128a258c45b88b51266256c12086391e321074450889f1132229476f8819105237ac3fc8fb71c8a0dcc1b7828707f60ff410c85dd02c21a9c06681c1082613dc3b8902b083104b600c83ad01f2001c365818509be1c7437d85bb058e0eb42bd82d508f2189430f848b091a064c36182fd025a078410282a509da00b2152c12502090816312820503a60cc429384691e0d07862bd84df0df60a94290804d024a0cc40e9802c824728345248973146a290438b823d1e9e18ec091412d91ba248c46b88bd11ca242c31e87111e3208f4091c6650b0a39b2009c2ab002501ae150860a802707840098019025a048c164816d06fe01ac1f142bf8f7a1c0a035c019002604b40b681230c1a189416a81e1000e1b2c15f8019002604b40b681230c1a189416a853905920dfc0f0806b072e2494500898f154a225c1a382950a561d2c1fc88531add0b5626f857b0ab504b60f08013003204b43af852d06b621946bf42bf928a258c49f89551e320d1c7e4412d85aa14e40f086cb025a0d6c4328bf117ea35e429589f3099e03544e1412d85aa004c00c816d20ba0784164806b122e183473f86170c3a189415f86af09ca139c096802d00ca011c0308063124a23541b081c51a221d5a15fc5390032156c3a58d990eae0afa19aca491e9e39ec4d042d5802600640b681e10e3a137c2bd855b0c2a189430d861f0c1a0d6c43282d483c30aac009801906720cd4091839710f207844c78adb04760a5437286631c9222bc3de8f9314d90ce600386cb128a258c4998f191132370419c89650dca076219cc6cb000e25144b18f19113e2114009801907b21bec197896f12aa26142b28c86866b004c00c86cb06b21d7c19a86e5078e0b3c04581c7193607dc19c43358032004c1ac875f066a00aa1acc16d12750cd60098019000e1b2c1978a4b13222b6c11d82951e32228408b87bd1f2629ba197c3d901f10bde330847b2035072e29c81cb1439004e00982ab8abe)) (q (ReplayFast.packedGroup 6 0x1b429c871d000e1bec71386cb02c2059c0b58ac5145a2a942c2841d0c6a1c5c26b852b0dd213cc4158825105a3b7c3e388911c8a3edc1b58a5b0b96173c0ea833f159a0c0c217817f080e33f20b5c0070d960e3450e84d70a5621420b0c76302d61bec08c801900260ea443c806d0e3a001c71386cb010604b40be8f1902c2227c50e8a251052135c3d6417d8a720c7c552416184820ecc00983a900da006438e80070df6389c16c86cb1e3218e4450889f1132229476f88291bd61fe4772836f02ba1a9c35082c305820a2c0b9890d153a14ac0b081c682e7211441483b30d960c047228a5714b60ff41fd85cb153e3fec646412d8d9626044c78f19025a3f22041c007141a28f44b98a411492135c29586e91dfa227c44c882f108a37ac4278ee50b96173c0418779148505ae00c801307521d8c322887900da1c7400386fb1c4e1b2c2b2874b04c2045c0e0816702d628b45128a110e223c6423d81ae82d701b400c871d000e004c37d8e270e2e09041c68ac514da2a942c2863508f6199426b86e90bce1dea0b3ca0d071a292208bc5390d9630346088d8d0a562a9451e8a1d1302298478c8639048202ee23d86651cd901b600c857b09be1c7400380130df6389c1d480bb11723d4484886110c3a186c30c85eb05aa42040c1817b02fe09d413982f91fe206ec21a854301de01b41f98d310e0a34d2077cd991b3a1c146bf40bb8032004c2af80f910f20ea438e80070df6389c36587630e92191408b8173017605ac0b385570382001c00c83b301de004c322871d0d9605f446c88d7144a1e2c72a88a1113e189c76f8845048a39142ce85cb144e1114217417d80260ecc38b8241071a2b145368635083a161432286cb08f6199406e885d0c1e223c42488150eda16747228499159a172c25d8a54817715ec0e083b301de0b5423c848d19be02ec0be8711071a3c645128a11035f228433280dc82fb2b14536841d016631cc6478ca1035e0c8c6374173822e001c00c871d00261bec71388790abe03e41d980ef0ec619143a483a90d9605cc0ae816b02ce060c2ab81b304c63b945168a250f1618e4450889f114a3b7c42287f91c8a3edc2ce83fb0b96075451382931ff605f2131c7e31d5237ac76f88a50fde1c9c1fd8ac5052618d4795809c836725c44c788bd117e3c6472a84b3113105ce365800700321c7400986fb1c4e0ea443c855f01f215ec1d980ef05aa11e42468cdf017605cc4c4841d0365045e00380190e3a004c37d8e2710f2157c07c83b301de1d8c322874907520b1c19f828707e60fc408b817b0aae05fc18383030d5a189c131828f1a0e107414fca25071a2b12147d089086a11b434641c192e20e344c741178032004c2af83a905aa11e409681170032004c2af83a90e2e09041c68ac514da161431a866503810a1e00380190e3a004c37d8e2710f2157c07c83b301de0ea4096828702ba0a3c7728117945a289408b878a851f1b2c3f08ea9114a1c9c562863506010a1e00c80130abe03e436580070e3a1bec71383a910f215ec1d980ef025a0b5423c848d19be02ec0b941c186021dea0b9c1b3083a05cc51241b399ee36440d98c9682e7090438b8ac514ce3c6431c80b30cca228458f886282bf1894245848d21ce00b2096c6cb131e262478c81178c720c0444f40ef941a25cc5208a490b0a090438b838d1dfa18cc45088991bd60dcc0ae82d508f23d1c51a40d58db616a2011c5f90f61004e155802300260e1c3af80ef022e0d6c4328c071816035450089d515b60f0437587ff115a181c53640d5804603bc08b835b0ebe21946058c070032004c1d8816d19ea03541e386e510ca004c1c380070d961ea41fe8199025a251449f8639033e0f52096cf4f03ee227c33087d513663f7c4f440d590ca004c1c380070d96280c4a480d513ad048e4f488371421045e0778013073e04b40118387000e01740e0802301de004c1cf83df0ebe017409683870d963d3c44c8dc1022e3fa42b28a16822f18ec5178a03047a20ea077c02300260e1c00386cb01de057c1d8812302e63c6431c88991b821b2c08b853d0dca0a3c3cc415f81de14e4011875f050e057c5528adb0a5615dc6da415f8046004c1cf805d01de001c36589cf113e22646e08deb02be1b94724828f8cc61bbc4c0415f9052008c009839f00ba0b641c380070d9628bc0af8964850f008c009839f00ba03bc29c875f050e2a9429583e11b490a1e07780230aca004c1cf805d05b20e1c00386cb139e0a3c44f8899105237046f58fe9145e057e4958a4b124e2a9c11e8f6b06de057c26b852b0dd2058416081c7853e2882077c02300260e1c00c80070d96137c07783b102da0b3c09181731e3218e445088990f7a370417581870c4a0e141d981c7050e25920e3c6e5038e1e62175c565022e0a3c7f4828794de02544c8417392c6275456d898f06961b94243412382e6292a077c01300321c74163870109be048c0c3861f0d860bd42dd839f0046063c00386cb00ba03bc1758877050e22644b28dc105ed0bae56d857914d90a1e003805d01de0bac31e875f0d963d3c44c8dc11bd60bdc51782871ed6067c68b42f78dca071c7244287913237ac44f88291142004c1c38287145d0bae52585791469048e00c84df0e3a1c042dd8013073e008c2b2805d01df004c1c380070d96) (ReplayFast.packedGroup 6 0x4e11382ae800f009c00f8007002600640b683a3048e0f8c1c040278026001c00c82cf004b05b4798401f8032157c00f8025004e0d6c432802b0ec612a41fc8aa08057004c3228669000e091c00c86cb02da0e8c82e8f3121ce0adc35f82d71c22122c246815f11ea249446a88bf11fe244447387110dd6135c0fc865f0201009e00980ed000d0096003801300320cbc0b680250c2a0b52012c6f90af6091c0b683a320ba0b54798817121ce122c16b80251135001e0158083000e00ac5068027003e1b2c78c8f39172100ae01580270a72004c046864f00da06f42fb8aa680db004c327806d003e275c4e186e50776135c29589690cc6392445788ad1dbe20a44228a5b109e172c36584f31f7e105478f89cc811b00ac0368027003e1b2c2d286e5077606f44ea86390a363ec2015c2ab004e007c36581310056023415d80b501762fe44c08209131d02ee36587e11d5221144528a5b1e322a9205ac0070d9628f44b984d70dd2296c1db85da811b007c00386cb135e275410489c28057004c00f8131004e14e400386cb067e0d3c1a8834b1186231c4d789d512d2270c78c83b709ae14ac37488a1113e22646e28edf105221146f582c3058217ec7df84f5109e266420a841b082e27342e5864b0b5600ac135826702161e1c3c680b51d1e020414d8c60805703bc6c6874b1b2e15d44d940278032157c013808d145e1c4c00f89a70056279415c86eb06b60d2c0038a0d0d9628b43af83951e32301c383408d8032157c00c857b0df2007c01389a70056279415c86eb0696001c50684df0d9628b408c83951e320ecc0da889f0a524212015c02700561b2c0038a0d145e25c41e286e50cc6392445587691e32020e1558a2c80570aac00c857b004e25c4380801f134e0d2c0038a0d11ae236426f80130e3a1b2c51680f9072a3c641d9889f114a108c3e688450ff228a41fd83fd0c8a0a4c01581870c4a187c245848d022a1b0c3708193032a061413882a51e9100ae149834b0d9602ec294808f0e16323435081830b5e0b92013c01f004e21941ad80190056020c1ee8d830abe1d7a015c0190abe006410280278032007c015802700ba0aac046411585a20b4a046c02700da007c365808d037a2b6c2ff8990811b25a44ea837d13ad01b600f8007149606f44d74027803e0064013802b8abe04c2013c261003215ec26f801f00261b2c01383af030e1854312802b00da0d2c046898f17f20d343f082930f9a0ba40ea8ec2811b0d2c26f81870c4a185478c889f114a1f343fc82e907f607541498ec28057007c00386cb135e29244b9836317f1009e00c855f0032007c00386cb004e00ac3b18995117218e430d806d0f2e16d44c5402b8d96001c00c8013003e15ec01387010232137c38e86690c8a00ac370806d06960aec05d808f17e635ec361808d065a2fe42058ccd04c606640c18cee81771c043738521080e0c8c7178d528057004c32286690d96001c00c801f0af6009c38b871d0b1600ac294808f00da0d2c15d8d7b17e202345fc87e110521f344228e7105d21c3c34f81d50b963c84279408d931e18e40468f4480db1c5c4b489d504823c6431c88991bd626647bd815d05aa11e47cb89b280571b2c00380190026007c2bd80270e02046426f86e70a4201342038323024a0cb47178d53069623144ea8f19113237ac4cc815d05aa1894245848d02be07940f04027935e29240dc8972803f00642af801300321dcc00f402591ea019c02480630a3d007e012801f004e1fa4375800702ce1b2c0158a2d145e3c6431c83c1113237047248661024500ae0128027071a2b6c00f87e9057a0ed438b875f068e1bac36583df1856360c6f88e011a420fd46b58be702b204540a58da51976336c27581a51daa22b44254025803e009c0128603071a2a9426b852b003e1fa43ec8012804f007c013875f00260ea403689e5145e0f04015406d804e007c03680838776125a036c01f00260ea4013875f00570f7c6c74027803e004c1d48025004e001c1ed8116804b0064102801f8032157c00980190ee601b43af801300321c7400386cb0056059c0128539003e0a7c0b5841d145a2a9456d83bb0a5622546d68ad3211219140ee8db70cce224a00fc3a9058e389c79384dd0886192c70b86df058a1bfc1aa8357085217cc00f807b05523872012c0070056059c00c871d0e02137c2dd829f083a13ec00983a900da1d7c02e880d1b3e101c2199089086a368401284031b5201cc227846f08da01142ef85cf016e36946d1843f193e14bc06288090962238c3b3402b80260ea4036875f049e006438e80070d96020c29c802b0396366437283bb0a56363c5528a3d11fa1c9c31c87a91cee1e647d888a1113e226454f86050cae159476f8deb0dfe0dbc1b98aa113521a9c0ae81728107004c1d4806d00321c7426f87010b761b2c00380830e02006426f875f00ba363c05d841d1b26101c844843508de148c19180ee81771b2c5628ac70c721b947d8857914cd020e5258a411492283431983bb0fba25ca036c0190abe01b400c871d000e004c37d8e27075221e40b082610106001c0b38539002605ac5628aa514da10742958575108e36946d68db515a61d3c32281dc810714e43658c1f1846366404181cb0a5604b41208aa514c23c6431c80ba82c3006443c80130752))) (q (q (ReplayFast.packedGroup 6 0x5c6692820c8247010c0e5408b8786227200fc1710412048c319808b003e28540b1824512f905c60b88a80836b3b444f5417194b225f40458a150412048c33282410e2216141c68efd114205c42ae8a38828f161405d886b03ed045e0b184831bf21e6c73587df0a9e1a9c720408b92fa045c14b81e50d620e7c04581e10af6194c43c801f0dba06d44f8814714bd06d63588117052e21e4012801f0d8a27ac1368950828f0d1c0da8146852f0a5c540429f9e9e39ec74842978dba2a2c10486330e2a16147ae88991cae0a5c4be83c314b2120c44e854b0bc2254214bc56f14b1051e059814685233a8444c41f78cb207da05dc71701750a3e0ca84ac822f007c08b81bc851b001c51c4287800e007a08bc01f000e045a06aca1501aa27aa0fbc5d90ce1045e00f86e5022e1b74545897d04ee1b143588663078a1e640fb838d12a2009450a4117822e15c4540426d868e098a08bc01f000e045c091c6dd1515045e00f86e504121b1431983c71f61009e2b78286803f082408b8123003e009c07ec5711eee09b2013cab3004e28ac08b801f01fa2a247a0865303c222641d98565131a37047e140fd8aba291a00fc01f15b1009e00f8209022e18cc362838d15b22f5c3ee898c803f082408b80fd071a3bf444c898d01fa082408b801f156618cc388858504821574523802714d503f6535801f0412045c31987110b0a1b143588ab314561574523847b01fa0a3439288a1004a2584718898c851b0e1c7a640fd8e2208e4123898d12c2009c1cb872a803f2a244c6828d14d6120c08b80fd0cd2082431987110b0a1b14490891d145615bc6e48287107e0e1c1cb8edf1032007c4b082390c8a236c78b8a46851b045c10486330d8a37da145c56b15450a1e7918ef6839b01cc82540fd81fa2a22091c1cd115503f653580fd0af21b7456b820902463d720d9c38d1455048e07e81b30cae22646e081230e7d09b67e3897a8367082436e8ae30c6603f483388991b8229d473e8123878e03f610486dd0d562b6407e81170c66048c52e8a750aba29943b18f5d114222644268e571072284c4bd83c30cb62074539866b10e23d444a6856513b6233a091c209022e18cc36281b31532048c2898abc836709b4104811701fa1b140d98a190aba18cc2898a2283672a2456c80fd022e06cc14e83c30166082436e86ab0ec60a2c2b2856f0eaa3d441ec8287051a173442b428b81fa045c10486330d8a0a2c2ae8ab2851b157455d428b89b239e20d9c2090c6606ca143c55d13f109b610481170c661c4407e858504da2a642ae8abd1326256424186651db509b608b82090cb209b405983cf04820e3414e8efd05620a32136c209022e18cc07e81b38d8a25fc289855d130d048e2ae80fc822f1b7456b40fd8dba2b5c544826d15a208243198ad9148e107453580fd0cb212f423d8817102a201c40d81b30b9617345658f510246159408b426d8dba1d8a104c2090dbe2b0a131c2911e9d094e19988a0848b0e347728ea51741082636f80071505081623582310be907a66ae8e351e810796329874b03c31ac4357839f02da0e0c312855a83bb2a4454c85cf152907462928a92839b1da47ae41cb84223b2a0e3c46f007a011c06b8314821f04fc075810e838315a486141bd800e2a3205ac58b016906e622e842083671b54722417d8eb6220a0b5c3a50ff5059e19f85d4825b1c7c730412582761dda091c6f7085d0406120836e81ab001c06a83cd0dd639243308a5881e3118c0e840d5800e22ac3ef8eed12a2048c2af856101aa1a5c36588af150228e413b897d08fe059a06ac0070dd60494456884501aa048c327802b0e6e1d84078855f0faa0f3415e8717068e0ca418b85cb03ea2a0454185850b3a3b5454284db1a1629da078c4430b961a0c384833f0201035606a86cb0d9a26e206ac30f06b622ac1e687370dd60af41b2812d068e070406a88ad108a0ca43ea83cd057a1bac1a38317042e0c64136813908c604b42a2812302fa22cc3fc88ab0fbe1f34457856101e226ec3f389ad02d6259a078c38906e20fec1fe81cd05ce03c4066877681ab22b442283290b960af41a381230c9e1f3406a81d5038e04be00389b8825b22b442287d5079a1bac15e834706520c5c2e581f50366072c09681bd14b6271c47d859d025e272a096c8ad108a0ca43ea83cd057a1bac1a38317042e0c64136813908c605f445987f9136e23a41c481b907f604b41fe41cb836622b442283290b960d1c091864f0f9a0af406a81d5138a071e1c482e48367157c091c1b3071a048a0e0cb3b07ba2fda0dcc3cd0dd60af4366838904da13f40e641b5823629fa0d9c007151506be6f88e0082fb010c020831c82e7110c83d907882e318e47ab416b8b0a18d40b341158b96045454241678e2e198c120886282c33c943a0415f8c9e0d0a098c3470631048e3758122821f3dcc08741238d8e048a097c9c11a162722096c0cd03a104961c383cd12020af4375834708021f5418c87ef07fa066476b8ea9116606947f44123857a0f341924117886e12d208ac6fd01f104060f5839a81f3169c2038e6e81df190436d825281db418c09740d38cae0d7a05dc241004d02d62c685eb18b502363ad85068107198c0f4406d852e034a015c6dd075a1cd2013c66508f6217200fc4831e8d006629090cb0a4d) (ReplayFast.packedGroup 6 0xe4c1ad8cef1a9e343c07f819b191502a60128961004e029c4c6829500d601bc4ff82d70592274c1ad8393068233bc6a78d0f199e06640938ccc814f26341cf89d3074e2b5c369802512c201bc4ff834104c5004600880a7073e274a053c01115b201bc4ff8027004a258416c834106b602cc3af80a919ea067c05340b3874e0046035806f13fe009c012896118e20b244e9835b07260d040698cef1a1e157c0cf801080d701bc4ff8027004a25840df806b15b23e6437889d306b60e4c15c834101520e9c2af8bf115662b8454488ab0db22cea054c0a915ad01ae03789ff004a25840598ad7074e03bc4e9835b07260d046bf875b055a01ac6a740ef923a24842af8ab3074e01bc4ff8027004a258400f82c90aa6245c4c6875b0e961d1414a82ad0d922a8c3d9828b0236332a059c1bf010600944b0898d02e20a7a054c0a91cf60e62037c027010600944b0898d00de06fc05983d91276245c1d3815a816702cc4c6406f80de00944b08027131a08ec0418165074e157c49d8ab315b215c43318fc7115e1ef4453819b01dd05960128961004e263411d82cf0106248448e8ad7072e05944e9801f073e18347d6893b15462b643af86630dde33e4457819b0f7a229a0b2c02512c2263414a823b01060e6445087bd011b3e4c535406f804e2634041802512c201bc05983d9011a245c0adcad713a61b4c14f40b395b2198c0128961010602cc56b855f156615c455c8a89115639ac6f381098ac2291a059c6631d220a7c3f7869520e101be0128961131a0a5404182ad1a0a0f643b08d0c804f009c0b68ab2804f01bc1d38ad7073e274c3698387004a258431d8a6b004e2a22037c02512c201bc0848ad902ba02cc0be8ad70c76020c0f38c0d0e2a263444e8a6a8167020c012896115a20a8405989d30726056a059c02512c22b4415086310e2a020c6f2898d055a08e432d8d5917b60e5c56b8561148e331c544406f82d205940848ad90e2a020c0128961124224741bd837706f20f644ff898d04760a540fb8ad1055a18c403780b307260e5c4e98ad7003e1584523847f09022b2c33586f71c0e103c01681cb03a60c1408fc2291fe901be4b0817500de0e4c4e9801f06160c1c1178f7c80df27fc0fc806f1be2049c08f41f99c0207146a7814906823c2c11289d283ef00940848ad907b20ddc0b281e702f602ca08fcf0b1a9e08941a089d2816725844c682950166016478d8f1d00de37c478481270e96047a02cc1e900b2049c6678f09054632120f4c1f703d237c46628cc9034232120fbcc6b0e9633640d08c9a83d3322c0d08ccc816725844c682951a063c7405941e7804a25841c9839713a62b5c3ad90aa816731e40598a6a821315c408441e584760a5424041718da22a22053c02512c22b5c31d8083070e0e7c4e986d31e96029a084c15d01df020c0f3876b1162029e73e8a6a81070f0c4c64025814e2b0c0128ad7074a15842af8a4715122acc041832b15a2263414e824b14d5020e56c802515ae157c5598a89014e2b0c2b08a47074a37cc3b082510dc61bb40778aca804b091c04182cf074616c41c1898d15b205743318025156615c46998ab881070e8c4ff8721014e2b0c325808313a6091c1ad839506820efc069898d08462b4433481090dee17a43258ee30b8612944338d54821326344ff8acb03f205c46a440a78746029a054c3bf1225029e04189d3014e2b6405481e515ad034e56b875f072a35fa053c247083e27fc04189d306821b5c1df80a701522b5c3b183950c8a3bf444f88a50f9a1fe47c290108153091c0548a470abe193c5598a8908fe359441f895914d5029e0548a470c6a029c56b855f0c9e3f9c28b8ab315121ac46ed815d0211029e4c68247083e27fc1df808313a60d041ad80a9148e18d436b85930e3e0e542118bf315a21914334862701a6405c0538f05190229aa069c15d02da2acc405856521220a2a054c08313a61b5c2c98585048e19442ae88671d0602a455981d51a52389480b871503d22b6420f89ff06b6263478e83410ac22b5c319839501a640446458d4908f21f3c142828083d307a42b08ad683d3020c4e981e5872a3bf43e08f7714d5034e04189d306823934334898d15a20ef4211408381a6291c2cf8ac30ac21dcc5598ad7119e05747ae88990106395c2a6848314d5034e16480d3004a2aca041c8991b82228442c808315a2320c1d982c9003e135434f8e4b15b208fc70389ff131a1e4456540d381062b4464183b3119e057400f847f03ca184c327864b15ae2b0c3678f5d1132395c2a684d509b606b455187010df227fc0698ad883cb0e740418ad10c5e233c0ae82c91bb607540f58ac31a4e2a22086c0870059020e38f8247119e0e74322808303ca248448e877315660434523847f02ba152c41f8edf10322a247328f17158504360868ad9010607943b98ab3148e233c0ae85650516399c3ad8ad703d22a220b0cf610a95043604189210c8a24740f287731566320c1d988cf05921c7c0b48165021a39542b88a6b148e2acc00f8661091e104436186e302c22a22041c2c90cd2199c56c8acb004a020c55941e58c8a248448e88da810719743768571078e1d040f28561131a291c0418a8883cf3ee454441e5915615c456b88a91511078638e8ec08397079c24d85c9040a171200fc287003d)) (q (ReplayFast.packedGroup 6 0x2f403980430b1616343b8831185520bbc61c42fd861e2f1402187ab0f2a00c435986bf0d7216343568b61026603a408e84fb06022f7c1098311060601cc05e82fd0bfa1dc45928c3104fa10e47fc43038606071418bcb2503422e62188c13301d2047427d86b30d7e1ae42c686ad00ee05642fe8c35208230c217ec6b30d7e1ae42c686ad00e602f406c85fd05fa1dc2181c1c51732066478d8b7c86030c047198b24860306848078b9885ff010c10b877081c3038417f831303d22d8217fc2ff05ee30e438282bf18690bfe0fa82ff1d5a2ebc19f86bf0d5a053c0a48b450612407417089a485ff0854021858b0b2208b42888d2915fa0b641a987db05fe30ea12ec0cb017e30cc592804704b90bfe01780e105661a0c3438c33119a032c74742fd9866114c61842a9889e0aa422b81d983b230c217cc6bf0d5a056c1838d2885ef162c2c68b5f18750bd65928dbf15f90bae0c58c1285d3063457e42e78276042a172c3f717bd0b5e2fe8c3085a70f044b542d18182033458b42058c42184c10242cd8bae16845f9422b8456037201cc0390332066c58642c58ce6394401342c3967e0fdc59e420b8b1a1644113820a857f055c75640f5857e2e4a01ccb5503562c42016c0390b22163c04480f500590b062c685910456082a15fcdff17150ac61588c3c855f0abc5cd42b7856e118c2308c44856f3fdc62642b1988e16cc5e442af971616cc5d142ab892210ca144c28918b50aa622e846318690a962c68591216d0a8e2c6858f08910a7e618859517610a5e5da84ef16710a2e57e8b0309de2ba2144cbcf0b66310a143c00f0ebd0a167108b368503316c61d8595177509b60df8ba282e705cc5f241038c421afc081426788ee133403a802a84c711dc11a42518c32184c345868f1662093611b80dc846b08d401541278b161644093424b87ea304a124caf91826125460a42459c522d4211fcb6903322e1211ccaef171e095c5c4422596e62ddc1fb8b6c841b2d4c58781a116d908265b78b7304ae2bb2102c0a304e907e61a5905a83ef089c3b241ed870a0ec20f4c14903890236241808c83cf162c2c8803b045a3b140f741d98b1a163c287844a83a72e9c2ca8bc48397173c00141c388da386a081c103070507062c68591126240720dfd031171106f6310861304e20a9c3b241b385c22ed20bacc3d1862125457f4173967a13bc5ef417197762fb412b8b0882d32eec60482e116a105963c18b9517260fc45c7415b8b1616441338127845a07ba08bcba303862e3a084cc2101ff30241f98ba481fb2e6457e8b7d018e04ec0e040fb81f61742077c1bd0005037623a802a81a7001c00140b38c762e82055c00711d902a637c84df0092013429340a7877215bc08b84830482058c48c854f07ea0afc41f40838d3a218a037c65d047a18f421e406b88ce112a02cc71d1f1a156a012c01f0e3a137c2bd86f9059a0b52001c0251566000c2af8ad680070094559855d148e2a240418a6b00de18e4368800314561c940358059113101be00181b2804b29ac012876b000601bc515408d8ade152a037cef5151101b62c286331cda3bf2035c6a30d2e1a743528dc480b302ec4c6402b8b1a162c2f8402580562b5c451802515a218b40018a2b071a05c4392402b8fca000c515802b13a62fe44c6402b80561f940018a2b00b2258411e838b01060dba02cc00314560ee40128ad100d60eac327855f0ac22a245598a4708fe00ac0128ad110ea1f940018a2b0e2e221405582390c0a20fc0b980dd158500ae0128ad1000628ac38b86a500b200ac1b4836b00da2b5c2af856115122acc5238cc70cb229aa036c00314560e34015c00314560ee4015405995a218b4317810915ad00ae34d802515a2228c0138ad700b200ac035c62f021100ae0128ad1000628ac43a87f70f7e247c48d898d057a0aec32d829d07da07b41ff83fb1c320a242308217018a050471640278c5a1c92012c06b15ae009c32288b1000628ac012838913a600ac2af875b156603f456c402580d62b5c013864511621f940018a2b131a2fe41db810113a61a8401581d9004901ae4c6800314560e344518efd1586009c3f28921123a2fe41db810113a61a6c12487250c72291a02cc003145609044c6402792c2009c4b087e5000628ac1c588a3131a2fe41db810113a61a6c7a78ad70c8200aa013c98d000628ac1c588b10fca228c1db81010d361a847a781d915ae00963ad8ad8802308c40f74003804a01bc4ff806b0022029c05480590682274c00181e7055a01b2001c06f004e004405380a900b20cfc4ff834113a6007c18284a503aa3de40128961131a0a5411d905d0106000c156822d03de0cac56b863b04be1ec43db808c8007000c7d08f0a80b3029c01380a907060934310861d0c2e0dfc01289610022263414a806b00de1c7c05989d301a637c466280b700da000c02c8d0280db007c013837f131a020c0128961124224741cb81e715ae2b442af85530ac22acc3a58745148e2a2438a86c908fe1364036828b107e151a069c71f004a2584013806f00d6029c008898d052a02a41c186170c3a188405989d306fe034c1cb81e715ae0ab42a9874b19cd034e38f802512c2009c037806b014e00444c6829501520e0c30b861d0c4202cc4e9801f06fe353c687906f01fe34240f440b385b2) (ReplayFast.packedGroup 6 0x2df2044c02104ba00846198069002a2fec09e80311d1e010c5e2808900f21d92044c031004230cc034801517f604f47478045054630c2034c44f08be114c0ec8c34804300545fd813d020e00c435f86ad004201a45be80eb01120b64184810b05f21e345ef80b1164a00fc0618e8f07ee2e6407181c502ae05240a540b1802a041c35f86ad01120c2417c8bdf060e2fec2c5859101b20fdc5cc81c5075201d40f74089802a2fec0588b9905ca01a45be80eb002a2fec09e808902161e343d2810705f22ebc2c6859118761a1c49882ad178a093c29d40b1802a2fec09e80e3016203845e2820b03d20702058c0fd175e01a45be80eb002a2fec09e808902161e343c08bdf01622bf412b809881632f7c00a8bfb031602c207ec06916fa03ac00a8bfb027a0224085878d0f02041c2c5859105f207cc5ef824f01322bf413580b187e2304a04cc08101920262044c06916fa00545fd8021027a041c018858b0b1a16442c782e105be2ebc60982f903e238ac0f9826b17be01e461c824f15fa032480a877f206e079a034c06902f62e62034c0690182069a034c01517f604f4018858d0b220fcc1fb8c3b18262f7c343815b030224c45d78afd178a0b840e482ad049e40d409140218b1616341078223043e30e45ef868508ea17ba00ac069002a2e640108bdf030a092a043c1851825006e13883b0802b01a45ef8021003600543be817902ee304c57e8259019206da034c021002a1e242c5859100d22bf401b80870a2206045d78c1305c605dc5cc813b0216039c0748e5500922d82034c01b002a1df41088069164a01fc058809880d3084407e8021002a1e2402382d7011209f45cc813b2056042c12780e700d2395213ec6bf0d5a05547028e928423006c0728021017e3c6c59240fd80420b646338baf05c6304c07e80c702f22e6207ec01b004200543be80fd036f026403f81a785062c9207ec01b0163093c058402181fa2e6400a877d16fa008457e81a7201e2f7a0d3c0c90422405207ecb7d00422bf400d80150efa430c127821117be02c611980e5056a1a1c61d402196fa00840588bdf01fa0bac07580150f12042c16c82e318ce2eba07ec1550036037c01b80150f4204fc0998c3516c211cc70781b7178a08bc5d7818b182609542d640b1803600dc07580150f1208cc058810b027e04cc61a8b6108e606da058c5910b1614445d782e305d500865cc8b7d203e0aa200dc03100362f14021825d034e2f7c1098287173204ec010827d164a407c173828700362f140d38bdf0426010c058803115fa084407e42e7834e2f7c00d8bc50062010c12e8213050e2e6409d802104fa3ca459240219866008405881fd07ea093c1088c1315fa187c309828f0302402c5be82a983362c92143c1a717be005412e877d05d2084480a817b16f908462c58591049e095c8098bae834f00543d0801b178a09743be8211164a0aa457e807f034e2e6404c824f024e0a1c5d741a784222c940d38c250602066c5b08c9916f90aa61088b25055206045be818b03362e62154c5910b1614445d780150f12304c1718183031a2df45cc827b81d60b9a108c01504ba1e2402382d7175e0aa45cc813b042200dc0428e5501ce065460982e302150846018801b178a00543d0825d05ae2ebc10880b100860aa457e827b18260bd4127818501f90bd606b8cc485af011c11980150efa162c2c8803b18ce07bc28882d9049e2bf4815901502662df407d8b60855300543d0801b178a2ebc0c68afd050f063c609827b84b616b212ecc3303f7032c0678afd031a2e62058c44f0161005600a801b84521d9200ac01b15fa00dc5e2801516c204cc17b8031008607ec3b881070d7a1afc1808bdf019a030c5cc8b25008e02140bb88ca83f716342c7844f0162093461c845703cf1124618414b889e1acc35f86b90b1a1ab40f38c3480372f1400a8b6102660bdc02180310d661afc35c858d0d5a052c00d807702b2055461a8b99018e1dc40f3c4551f3e0b5a0a5c073017a1dc405880d901c60c5a058c58b0b1a052a00dc01506062d8200ac01500362f7a00ac015017a032406182f4802b2f1410980b1184a00545e280430062162c2c681e70ee2113c18841e78c4204fc61a8a0f07b618341ad414b85de2332058c01500362f7c1f781af173100862c5858d0cda19bc2f58c388037052c5f38015978a1eac35986190b16164418782fd064600543ac8c3b003630e410b802103f607245d7822f050e07ba010cc250d6618643ac83c501dd006e61b8c250d6630ec5e286bd0b16163470182ef16be30cc235847717be30c428e8c3504f613fc2578976802b0c8c612830f0f56162c2c68015027604fc5cc8c3501622b746188021003630e423b82ee8037006c7c08b24802b0c8c612830f0f5600c42c5859103ce0bdc00a8c3905520bfc12e81c9175e00ec633822f03de0bc46418c13063a2c9406180bf06350c76024858d0b1e03ec5be8367144e16cc61885190899097683280b9164900560f38323184a052c024830f00861eac11b831d175e072483281fb164a09ec05b8bdf002a02148178afd089e09743b8431d846e162c2c8803b00f603742278c330ee2032c068831b95fa14445ef42f78426085c5ef82f71871079e0a580490b161634039831b0422084c10b8baf17be30e40f38f348637)))) (q (q (q (ReplayFast.packedGroup 6 0x2601d800521763ef404d800b00fa002408583931c3601cc05b8b0f030a2c8207dc12f0076050c19f8005038600f42c5858f1c3610cc03384ab21c204843b8805f0efa208c25f8c3d160242ec5c0809b001637f4594850101f62d92090c031006600bc0908ae8825f04740628a7a825329f4870410d800a162c232803b000a070c62380cf02860adc2c5858f188201140168b07005e1dc43be8e1b086601cc248809b001601f405b8b2c805b00142c5858f14f90056002858b0b1e00b400a810d14fa2c1a08bc0eb0eed0436002802d002a162c2c7843309562c0c0948af6805b18842c586130b1a1644107802d0442088c10e821717a22eac5df81ef02b61e3a016cc05043e08545f481f71799005601d8117000a070c15b8015189a311c602803b018e00bc002858b0b1e386c219846500e601e42488c41008a04346f488211952093c261866d0569005600281c3005a2ffc01d80c7005e045c15b801517fa011481b88210b16163c70d843300e601e42488de90986093c150866d056a2f42016c03b018e00bc08b80050b16163c0978129169610cc2328491187e40dc3bf802c82672d240bf8b80825f00ec08b800503860adc00a8129187e088c01d80c7005e001402290370efe00bc3b887890b1616442c78e1b086601e4248809b1bd20024127810b03de06ca040c015000900b604d800b01022cac0168b8282432bc48688af680db012403640cd819a031c57a411d808a010c5e34117828603f60a08c0281e7033c18640d1950a173c541409f825e000a044cc4d10823102023c6870ec500fe2c689dd01fa072c2ec89de8077022401f80050b16163c58890f303862e8c08e8b89043a00cc023803d0b1a16445ce8461022e13c45cf803b171e052c068809f0f460bec5aa80f31caa021411c8121045243a2090cb8b0a760b64717409f805a2db43bf858b0b1e29f42198aef092202042de403b973a00ec0658aef010a3a6201dc11d03ee035c08b802d007636fc577403b9716010c5b68ba3173a11845c4821d0066162c2c7808100761dc43be8121086500ee5b68081171613c45cf814502722e4c5aa803b092238bc16c82f3013e096c5ca411797462e742308b37203e2bbc0658117026604f409f8b93038e2e7a099c11d171207dc5c5804317460874019858b0b1e1dc43be8f1d16da0aac85d4117973a407c57780cb166e2e8c230811d171208740198047007a18643108613022e1a3411c8271117605dc07d8b550266162c2c782ab1bd105de45d8aef166e2db480a877f0eea04fc2788b9e82972e4c0948ba2823b2e8c08e8b9309e22e7c094c705000504765d181c3173a162c2c8858f045e319c86881ef05b22cdc2788b9f027e29f4018824f08c22bbc065902b05fe1d945c540fd8b1a27844ee407f8c32162c309858d0bd608d4347403f800a00fc044807e815b0ea40f7407f8b1a128c5cd84b101f900fe002858b007e02242328b9a807f001403f80fd0312080c0e18c4708ae10dc5a486bf0b1a1644356803f12620ac48078bff05f22ecc18482e1136900fe0188c47007e02b45f189e3044213c4622813f0eea1dfc2c5858f08661244255800b160103862c5858d01c1043622a826481fb070c5ce40e18d0a3a22062c327054901fe00284530112080c25d80c50b16163c70d8433092212ac577807f01361e1441184c10cda06ec08b4089800a073470d403b8b16163c21940218e96160200ac58b08c900160028b450076038427d80fd186a022428c8c3108aa05fc0c9818903222df46098b9915fa050c01090c30efe20cc00a41078d661af4024804d0a4503f6070803b0a160222043c087000503860028b45025202265b08005168a06240448b988187011c7d340b188e6054a044c005168a06640d08b7d005a2c92043c58b0b1a42f2036c0f31ca901ae34085ea805b011c01640698b1a163c035403b986e00145a2803b000a2d140bf819f16f900ee0c48b988043093c12d8259175e049c5ef40158a62001c29a4005800a00545fd8107043e086c5ef82f9175d0016010801517f604f40028b6101d201a457e806d0216097401d406d802a2fec2c5859105b20b8416f8baf182609ac0f94069800a2d840748041004230cc00a8bfb027a041c0188ae50c32162c3098591019600ec08582d905c20b7c5d782f91c4a38ac0f98bdf178a407461c88cd0d1a093c00783130cde37a450381fd1416124c13f827900d900ee0748041186600545fd813d006216342c787870f1a1e4c747844f119a114c618844b09f60474187831305822f12002c021186600545fd813d0062012403480890f1a07ec0028b25007e1dc43d0803b175e0b842df810b16fa039c00681db01622bf412d8086816316442c78037021900ee0108c3303f601a400a8bfb027a001459280890f1a041c35f86ad00760b64183810b01d606145be403b802a041c17c8bdf007e2fec09e80310b1616447128e2b03e62f1461c824f1c1900160108c3303f602243c68069009200545fd813d0062162c2c880b117be00145d7803b01f62df4075810b05b20b7c7128e2b03e6304c5e28c39049e09ac17f8afd0efa0262002c0890f1a02c45ef8021186607ec0348049002a2fec09e803105c216fc0858b7d000a003407d8771006e1e8457e825703b502c600a8bfb020e0be45d785bf1e3a) (ReplayFast.packedGroup 6 0x55e028815682cf16443614051841e014409941578436088c69d41558efe2004212414f8062436a088cbef17da1b0a017c111005e1e320a5c62d0d8e0b120a3c2570141048e12b812280d31e24034413f829a150209ec74b0ebd04e6309861f095904ce09981390442084c6a541398266350c10b8d5682670854111821f1a8d04c61a4831902721c2a096c13d0eed04ae26d856b0a9104a612d81238b2a256a090c5670ae62ada086c3bf05721c5426d811b10f61f4c7f0410b83aa0cfc05540238cae08f415083bb071617e4011901b10d638e2081c231046e01f207dc0fb01560b2c10340fb858e02aa011c23d0cae0a840118b62804f09041c6865b053a18b474d87e31142040434d802681eb0e7446782470592374c32581eb1985026606482130ad20262029c05302050096029802481e7014c24240ed80a60c52074c05311810386029812c81b7014c788409380a6024a06bc05302dd03560298e5480f7014c03d40918122123a067c6bd0d6a1aec35780ec819b014c2398eaa80db055403640338066048a065c00701a901163758130805f011401740b3872e02ca061c01f09c502f600f81ac8173007c83740b7803e4202055c01f060902a600f830a8137007c18340978af602a2045c7150115021637987d6810300d4349407d803e0c22036cfa5038901560028afb092a309a017c45700a900a6017802880d7165427789ba80d3116401a80cf02821dc202bc6c70da626fa02ac033146d014e0558002809718ac0a3403d8dae3eea01dcdc30e7d004e06b8012806f001420a8244801b00340c8800d0306003400586bd0d7e041401b803b00722db201dc18d001900de01b85910b1e030a006c00b00a6001420a86210c26012c064803b00da01ac034800d17c22e3c5ad8be50a0206240c78b3d02e609cc0749049012e253a006c06d007601ac034804b017e002c05e8005082a162c2c68015007a0034187820b1c022d545888b9f17460abc5cd8501155206fc78d815b21a2065a006c1f7007a01b400a803b00d601a4005805300ae015405e800500fa38045cf8b8b055e2e6c2028501087e04ac408800d152d01f601e800b017a38045aa403d80da005401d806b00d2002c0e0820b00fa00f40428b92807b0704105801500d601a40408189007902162c68b9f17460abc3828a088103062417c407d8382082c07a807d1d5901ae35986bd00d6148a03ec1c10416005403b814f1f3e0be4034803d0102001435f858b0d5a2d9c5b48b3316ae2d7403e816681030204042809b179a0c4c602409b823629e2042c0050b160a5c2778007169e43242ca8aaa8103300c1898bca807b00142c5858d007a0a5c0428ff30102313201ec6bf0d5a0c242c5858d13da27bc4cd803d1ad1021600284ef000e43244fa406d8076012c06480cb001602f400286bf0d5a2e745b28be3188a07dc5e48e0117fe070418981c5029e2d2417c830909de2ecc170899a807701b402580cb00162e740ab803a81031654502406d817a413c036407d800a10542ca81d3194a0c4c5ab406d88e6012c064800b017a2e3c2688687174901ae2338f9e80972bac0058aef009605ec576404b817a06ac05c8ae6807702f40e2400b8016031c0608ae71d7a4382005c00b01e602f46df400b8b22002c2c68931018200ec025802d164e00140058015165a16442c585111626165405e8b150b6601ac1198b2f0d0e0aca035cb2b165a162c2c68b1b0e0a2b7a025c0c1007600b459380050016005459685910b1614445898595006e02f42c6847300d62c340258b150b6624bc18a81c116360c4c502406b88e60014060803b005a2c9c202800b002a2cb42c8858b0a222c4c2ca8037017a01240a6831500f62c6c1138b150b6601ac40281d7037101ae0e4805700aa1ebc3d3885b03fe077c1a285e48097012c1058315038100f60028415053e16cc0e9403b810a3a64005402d8b1a163c06d401588ea0382005c2d1203e0332004c58b0b1a01aa002c00509e2001410180090016085c00a803b005a00241078764805b00b45de8b5903322dc40d08f1d162900b60628bbd018a2ee40ad8bc107d22f0c10786210d7e16342c8893110e632641918bb905e20e0c1ed400b8012083c00a803b0c42162c30985910016319c0f782f1183a00b413983e918523e1c5b4823f03423c74596402d80760054004800b18ce0bc460e858b0b2214441fa8be8801700ec5dc82a506420c9c61481a316d1002600a800503860adc01d803d0b16163c0058c45189a033c0048a7d21a2386c2198b0302fe01cc03c84911706066485d8b670f0a01b44118193040a130c336866f056a2f92004c00b010230fc00a812f007600140e18c45019e313415b858b0b1e29c45a58031206e1dc43bf8789086612442558009160500a60148770801700142c5858f055600140e1803b0b16163c094800503860adc00a810d010203ec097803b02860cfc03e802d0242002c3b8805f0efa208c85d809b168e05fc5bf409b8386026c70d813302fe01cc03c84c30cda19bc1598b7281372d2459a84c3096219bc5858f1d1679002e097803b02860cfc090805f1046002a03ec00503860adc00a810d010203ec097803b0286162c2c780310ee2017c3be87891046002453e800b800a070c5808aff098612c4336866f15ce2bd406b82330565)) (q (ReplayFast.packedGroup 6 0x301200dc0c9003a001420a86210b16184c097801b04e205cc16c8029041e2ef403d83570549062e09e855d031609ac0f480ac84d7188435f861304e209aa0c5c621000a10542c58613025e09c40b9858b0b1a03440c5426d8e661864309868d0ec5099657d90bb16f5083612d87330c421afc3098009040615540ca820d04e20994135c07d03db188435f813d03d909960048005082a187c309828f217e04f41cf805581a628540d083b900a9096e30c861304b6097634580b484b7063c128c58d0b1609442f5403f8d7e01f401f4259a1a205441198e930302044e08989bd01250866868816483a3086462340b5800a105412281d10169016e310861304e61afc2c5859100b6026c0f98177839206e202dc6210c2609cc30c82570d1a084402d817684af1afc2c585910022095605490be844f08cc35986bd0d7e1ae43568f87137a036a0eec689007d07462c5858d03a207720a2c12f027d03fe108809a80ff02a411386bf0b16164428880a90b1a093c05180d51f560b7407f8931028901de03b807f0bd901ce66282ad00e601fa0d4cba318aa06a459641778272001420a858b0b1a092410b8c1d02ee293a0ebc1d701dd05165ca800b028907762c5858d03b9075e0eb8c2c825304a460d424b84de089a0dcc6bf013609a409c8005082a2f545a08bad15f209240dc8bf2825300142c58c55160a04a45db42238272158a10bc005175a165460e4215842a088c10b8bbe842b301410a8bcc83372e5c591819b16f5082e1668b9717260f945ca413580a60be416e86bf00fa001401a800d026a070406a820b01462ee40e48e8f172a2d045bc878d04f50296052823f8306035211ec053039108e68688191046f0604117c0050b16308462d8b0902522eea114cc2116a20b8c5dd422783923082110c09d0392048a10fc0050b1626e41e889ae8437095412c8af081d316442c7856301d2065a096c38d184102b600284150d661af435c858b0b221ab4056804e81d7001420a80eb022e04b20a0c13b02822cfa034c005174a31245dd8b51170e302410d80690b7d04fe310861304e2001420a858b027d08765d28b51022e2e1a10cc495160d08260fb811c83ff027409183f5028d050e119868717b10266002803518322de40a18af9175a2f545e0845b04ae010c04c4147830200142c581fe825f001420a86b30d7a1ae42c586ad045e0bc40274123800a162c57c8bad02463072030c1830b160274005812f0b22163c2b180e900ce0184265412f89220fd40028c1916822be45d68c1d09de051a090c7eb07ea303a050c20504da0abc547402f8016001401a8415025e07c43b88de90f120a2c5748ee915d900a60028035025e07c43b8877d005e02840148208805f001420a8af105162ba457f802f160d03260058b8f01922bba07bc0f7024105be0b781830271080e00284150c3e184c10142139d02158a108c005082a184c2c8822f05d9006e310861318ce006a0f8c1f10009072649a900d1279050e5ca8143183100ce5dd8033179d05165d680331781016e35f80a90c42162c309826f126a24f40e4805b07ea081207ec14501fa2e7a106c58b0b2238ac1d48010840f0c8c01c401d94e20072102c005082a0a12101c733034507fe5c48b9515de04a45d14145828a050c5c94041808601045ac40d18006001c06841fd8c82428a0f2c003000e0d1c4f541d38006243c2e78910827f0a040b8895a826f1864309813e80cb186430981d30d1500ae0338065005504d609a8b93026e2d5209ac13502822d720e9c24d0d1d05360a6904d03a5058623f8160827f142c09f41bb8cd206ea09fc1ad027d012e00180071472079452c8a15150e012c54141fb894e328a0f8c45108b630fa0d8c57d036216020f5c21b0446350201fc0b502d200fa0f4c07900e2132a0ebc3bb03ad079e016813883cb000c003897c83bf174c1a383bd1bf61a6c7ce41db868e0ef41fd41d9855a35aa0ebc3c505a5009e1db80268123103404841d5853a0382011ca39004625420a5c5d30295074e656868881830e944a340bf818202fc63e4139800a105409c41cb8d7e049c05440e381c638020e4c9530716286a0e3c4c7098a01ea0e1c087016906fe002841517762f3c0b4828103bd06ee250868e83730b8412b8936836f26c4528407f8c32184c03f86888367056474941ad88ee11cc34641ab800a11742288c40834f034c545406f88fe01ba080c3b70201068e147856283430a34001410f89360ea471240238c5e008a04bc1491d59009604b802481c3196c74d40c786f20382018c031021d00a60638028824b0ef40f240cb8006032c077405180a204920bbc17714a629420aac1550f71030606080c718b9067e20784e8833b1ab435f86bd01b500e601c820c8257058c0954199834232520b7c5550ac5055e0c8813881ab1afc35e80d482ab05540d2819919d904960ab816f1a6e08746ab40e781ce0492040c005168e2cfc0a08080825b348c5c9812d166d062e614819d17090606309862104e905e6309862104e505de2ec85d31499016e49a83891466016c4a141178276045a0b3c64715e5013e02781cf02cd055e0b7815682e709b411c895a813b001404e8af517aa2fa40948ba8820b219400140d5820a03520aaccc1033e332a0a3c45d0b2a05540a3416f8442086410f80511a79) (ReplayFast.packedGroup 6 0x9c43af8075073e187c0c385630a721244262801a80eb18641d890b306b5015602a80770b22162c310861304e6004403a407780aa000435986bd0c421afc2c585910d5a060c02c8077002201e6007821280ef015403ac1650d7e095202ac0170012000430f86bd030e080a00bc6190c26005c02a80750d16028403d817901be129c26980b480eb1ab435986bd0d7e09340888c2107e2302202ac055032a05145984055802e1afc12680dd020608c40ca80218c42184c138816902e224e200bc6190c261a3c0e140018002005c0108189031e063402d900f05f2060400a822e80430084000801700b601540c9810880b71a1c023800f0ac23a8a02ac02100020be400b801500aa08dc010800105f2184c35680550e6a00fc00b8015005a06ac1048619030604d402d850b0299016e17c803f0cda3dd407e8005006a10545d28c0918b60a0400581eb1fa501560c281950002015402d8001002e00540108b510b2216344988215030a065401681ab0412001420a8ebd01262e945848245017e039a02ac02100020be401f8185032a1acc30c86bf1e6206f402a8753066e075a02ac00100420be401f82a7030a1afc798801700aa0f6c29980cc80ab000400b80150042012e7ba80028043000400b80150042015402382390095015630986ad00f1012e000801700e200840298233002a011c025819701d2155402a80b5038e0d5c1ed81b080ab34a403a404b8002005c0238071003a00840298015005a06ac35f858b0b2214440c1807e8043005c0008193032a061402583ad0041012e0fb807102b600540168005082a162c2c68047050209141448a8e80431acc35c8fab1d7a067200bc021031e06340c4800102f6403c17c81810d661ae404b80170095008603b8055011e184c35687350abe0084105408f80ee003c0008233011e06440bf815102263a4a047c0550c261ab403b87350002003c2af81cb1d2a1d6c2c0407780ee0154000809b011e04f410540a3800a105435f858b015606040e48217049206dc5f9409b800a10542c5858d16be026c0c88157034242e4624409b8d7e0be404d82dd013d028662d8005082a1afc2c5858d050202a411489d880ef000402a805300ee06440bf825880ef162c2c880770a2205bc0cb407780ee023c09e82330d661afc3568ff501523eac0fb833c811f18643098689010e316a03bc58b0b1a2d7c06981a7025a285202ac001000a105430f8613032a0a3c02a800f0e660eb403b8e93000a1054001821f03f2068202ac001011e064c0ad818500d21afc03e80a103da04f4798805481431afc03e86190c260772034c58b0b1a2d7c06988ef00d1023e0c281950002064c047839f0752089c02a409995de2bb4574800b022d015600284150c3e184c147819500a9023e0fb82330d66186435f86b90c2642fc1ad8fab033a0cf409e868921ad01e600781430e6901d6134822e80e3039423980ec80b71acc35c80af1f1e012e4de819c8003000402581910326062402d8165001e01c202dc0010326012c356855f0b1616342f581fd0b01012e00081890002001420a86190c3e18843098591009606440bf827300b602c429c815302ae01e423b81ad0ac60bb416a875d027d016e02581650002012c0c8805300b61884309827300e3162c86881fe80b71884309819104e605fc35f858b0b22004402d824d045602ac02fc1c90131016e309858b0b1a17ac30c868f027a01c45cb8b8f07ce2e52025c193000300047c1804b001e000435f858b0b22016c7c781ef0152023c0b2405b8096000439983ad011e2cc2025c0010d661af435f86b90d5a016c025805302f6063402f8137216a036a02fc6210c26063413986bf0b1616342f5807b0152088202dc0010096016c02f813700ea01ec0bc80a3047d01ee35f858b0b2203fc0f940758002017c309861900b61a340d6804b00a6188435f858b015209bc0fd822080bf1d8c025816500b6012c029800100be08440bc80a3030602bc06a405f8c261afc05486210495016e02580010b16163423b82ef02c9012e000804b00b6012c000805f00ea06540c2826a80eb000430c861302b21d8c0d6854280bf065409f805b9f1e02b2025c2670003188435f858b0c261644000805f00a6012c0c6827300b6018404d81f305ba01b404e812307e201ae002858b18062cfc602806b175501b62c5858d002e07342f840618d7e018403682110151016e310861304e61afc2c5859100b6026c0f982210b22188430982730b161afc04d81f3001205da02dc6190c261d8c12b80e30d19012e000816500b60004030804b005a1afc0078211015215842c5835b218e080403a818303fd01d600284150b1616342c882070b460284038c7eb02422f72025c00100b601842b080530c261864346858b00950186007825680b700040b2805b000218843098071030605bc139821100c2051a038c00100a6017c0cb813d00e1016e02f800100a6002409e805b030601c680f82610335017e30c861304ba184c30c858b0b1a17ac34780dd00e201d40e282508003096c106826d005a07c40ca818f019200740c28733000a00d431086bf0b1604f43b183850316158c24884c5098e006c135810f0266047402f87710fda1df4132807b173e2bbc0008b3680f707c4002822507d60b0c27780ea8053162c2c680d103ca))) (q (q (ReplayFast.packedGroup 6 0x2a1c01489b904ee004c00183b9000a057c545897d071a2e84120829d04a62962002c0291372005c2b2801109aa1bec1638021150e1d8c3a583ad0aa22a040b18549018620fc28a87bd067a07d4002897c8027000c4a8801700422a1c01489b904ee0e2c15080131d1625f4156842b1ace34041d68a8500362a2a009c95100422a1c01489b9002e0a841c583b900221bec16381d90ec60eb46ac85ed0a2a3ab419e8cd31a32004c0cc401792fa0f3c12086fb00422a1c13b829d00562a2c001801714ee00c4542866b01c220fc019c55f02562a02018c56114720084543829d0cb6090438b82770b0e3404436835d08fe157c5404017805226e44be801109aa1bec163801f002e2a040538a58805725f40108a87053a196c1c680030e422a1c0a587631ea22a12010c277005600bc1c68725113237ac4be83b704823dec0108a810aba28e405d8a58805f1b1c001402d800609dc5d088a50ff222646f5889f0faa06d2013c00304ee0e345d08027113100ae54580291372007c0158a8d075a07f2015c0030dca0eec2b08a390abe2a0416d816302c100a60148a8b04ee0e4444c82bb071237ac080897c80530ee452c855f150215bc0b1848306e21f943b5854a804f37047bb8a5880430e3414882770e490076001800704ee075200dc66b0dee000c003802712f9006645287f911421ed412f810b07f5000600081ba802f00040f04015800202f2008c001016d003e00080c6801b000431340058cb60012005c6eb0261002637a810c800b0edc71b40018002018c0338543000200ac02680490b16163408388ff03a60222000c6b30d7a1afc2c586130b1a1ab4000800b001206440c9817f00a6016400887350ac22d7c02d800f0d66001447c80ef0b1a0032002c005010e07440d040118d7e1ab435e80010d66002c0bf80590326064400480110162011c00a86b30c321d44025801521a2060407b81288023002c0c880168013002c0c4800b0012064400840098012003c00580010d66162c2c685eb11f203bc2b0855f0326014c006c003000e017450a81a1150225440378a848013002c0c4800900160034008c1930432188430982730b1607fa004c00d002e002400840178d7e1ab435e80010d66002c0bf80590445004600686210c26002c0c982730b22162c008858d0bd6014c0bf86190d7e019434780ab045602c402f400d8322002e005800d002e063c0078127201e0b7430986ad0e6a16342c58b5f03963ab415f814900d607040824017801a002c00b8019031e014c80782f9003a011c0144019802e003400580010d661af435f86ad002a04e40bd80590ac5003600586bf0b16003400c800f031a006c03d809d0152048c10d802105ba24e2010c00f00c1006e036800a8033003431086bf0b16184c00b8273003201ec04e80a9047a048a00cc00d0c42184c00b827300161afc2c58591002202a400c8009216208f40dc4019801a1afc3108613002e09cc2c8858b002202a42c685eb00ca008200bc18d001500360c7800b8002005c00d8019001a002c00781cb024e162c2c680d10992027a014c1390145002e0008017003600340058047027203a2005c019003a0064002803518b22e945a88c5b1612002c09d845d046e34a409382d9049e40ac17f81a5179e03145b5401d85f208da006c61f00021af40c3801702b6003400d80190b1a1644498801d00b6080a00ec005006a2e9462d8bcf037e002c0a0845d0f420bfa006c00d002e056c000801b00321acc35f8185044e07dc5dc801d075a0d6c7d5833c803b1acc30c8759000a1d7c0398ba518b62f3c038800b08ba010c01b821c8033001420a86b30d7a16341318015046a04e42358003000e2a140d0851d02ea29dc21d8a58801b005c0ad801b000a093c00681850032007402d803f037a2e9462d81690016050422e8032803b003c30f80010d7a061c00284150c26068a00cc01500d10036007824f002e056c00d80010d66187c35e86bf0d7216343568029030e06141d481f703663eac8638bb9003a003400c80410ac617f424881ab1bd200bc5774029875242fa00dc0170b161644288819500360b7435f80a9013d006e0008017032a00a42c585910a22006c35f80a90b1a3eac052900b01a206a2014c6bf0d5a1af400086b30306016400b858b0b2214440ca8621001e219c2b1401b8d7e02a42c5858d16be08a404f40178c42162c30980550036005c139807b03fd005e00d81650036015400086b30d7a188435f86ad0306016400b807900f5005e309801b0c32015400b868d0d7e02a486381fa802f005c00d86bf0152060c00086b30c321d841ad87590646407c01c401b80521644016858b03e60b6402a810f177a02b400d81950192061430f80010d7a061c00b87330ac63e3c24880fd03ce06ac08e804f16da2cdc5cf82050061013e069814f010100a600b87330ebe00b400d80010c32015435f807d076242cc014402d803606540c2861f00021af40c3861300aa005c3998005082a1acc31086b90b161ab412783a904e2013c71280510192001420a85631f1e124407e81e7035604746f4828b0131006e309861900aa000400b87330ec61a34359875f0232006c1918f870d7a429c0168f8f0dcd006e35980010d7a184c30c8055002e1ccc3b1868d030a065435c819d005a149c06c8621025e) (ReplayFast.packedGroup 5 0x6bc05c400f92a200044be82d905720d040078a830db6059a007c39310c23be401e400d800225f42af8a8100122544006883f0f7a025452c400d82ba023452c400b80222a340028a150002157c54083a712fa00244a88295078609dc0be82ad17b6022c52c400992fa00445468005142a00041e1827711e2091c2db864f074a27ac00181e50dd6157c540800b13720d6c366800d018205ac324817d17ee15840bd81830e5a2a1c0048d5104ea196c14e81df0ffa29dc1168115039d00360008011151a001450a800311e2002c4dc85b713d60ae42af81e5074a193c4be83c3001e3f3c2b08df30d562a0c0428a850cd6145c38f8247001a0de46ed84a501221722007c00100222a340028a15000623c400589b90d9a16dc4f586eb03ca193c4be82770e8a1d6c543865b053a077c3fe873b150a172c54186db0ac203e2005c3a50c9e091c00f82c91bca233c0af800f03c6376a000c003002e25440028a150002320c4dc834b15160e540088a8d12fa0f0c1d185b106b635ca000c01712a22a2c0088a8d12fa001450a88f111d623bc1d983d913d60064149829d05360a64543802f000226e415c83410026000c44f86eb0faa21146e584b7001603c438440018e3e19a41238645001a007c1ce88cf0a1a09cc06b800f0002158a009c01712a22a2c0028a15002603d47ae8a8280332a2c13b80030d8e1c8c54580030d8e001450a8011151a0f644f5801712a225f4450889f114a213442287f90652076c2e58387072a26e400f82c901ea2a0c06889ab0fa22a1c252811f106a03ea00bca8b072e25f414a8005142a000c05988a50ff2076c4f582cf002e25f414a823b000a285413b839f0786006200bca8b072e000c4be8295016622943fc881f1371004e13b8012802300442bc8a5880230044545801712a20e5c4be829504760f5c3318005142a09dc7e38813007622bc4dc833f0f6a0b241cf8f430155005e0088a8b12fa198c39b8005142a09dc670815d02da2a042b8876e802726e402b824280231cdc0028a150abe2a042b88011115639ac00989510ac228e423f8ce102ba152a008c55f150215c4008401392fa08ec2af8a810ae20f5c331871304ee158451c8ab908fe374404188ae80233f1c4be4005800a00441b280ca802325f40098a7700221be4001800513d60f2c0108a870482077c1e48a850fc619ac00e4013800a27ac08d801300060f2c15e80210ec601143e98e6b0065004e001800513d6008454380291372390c4a8815f15160e340164011805226e40ae8163004a2a02002c00500421d840028a8d00422a1c01489b9003e009c54583ad02be193401140058042)) (q (ReplayFast.packedGroup 1 0x157c5408715074e25f40048951052a09dc4788a3908fe049454286f7001a41742208407001e26e400f82c90aa600540fe80f30e96033c156819f02aa) (ReplayFast.packedGroup 0 0xc00380010ac200445468005142a002c1ec89eb0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30506 : (runProg 6 (evenMask 217) (s30506,get4 s30506 0) p30506).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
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
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4525 := (m.poolC true [38, 47] [1] 0 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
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
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6057 := (m.poolC false [6, 27] [48] 0 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6059 := (m.poolC false [6, 27] [60] 0 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6495 := (m.poolC false [27, 29] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6535 := (m.poolC false [29, 30] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h48 h64 h78 h87 h96 h103 h106 h110 h112 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u46 := (R u110 Z2348 110)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s30506 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3635,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z942,(R (R Z5492 u48 48) u112 112),Z942,Z942⟩,⟨(R (R u32 Z1631 32) u64 64),Z6513,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,(R u53 Z2726 53)⟩,⟨⟨(R u1 Z180 1),Z3840,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1141,(R (R (R Z5761 u48 48) u106 106) u112 112),Z1141,Z1141⟩,⟨(R u53 Z1881 53),(R Z6970 u64 64),(R u53 Z1881 53),(R u53 Z1881 53)⟩,Z2902⟩,⟨⟨(R u65 Z430 65),Z4599,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1334,Z6006,Z1334,Z1334⟩,⟨Z2198,Z7423,Z2198,Z2198⟩,(R u121 Z3041 121)⟩,⟨⟨(R u78 Z686 78),(R (R (R Z5278 u48 48) u87 87) u112 112),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1497,Z6270,Z1497,Z1497⟩,⟨(R (R (R Z2451 u79 79) u103 103) u112 112),Z7700,(R (R (R Z2451 u79 79) u103 103) u112 112),(R (R (R Z2451 u79 79) u103 103) u112 112)⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3691,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z989 4),Z5562,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1735,(R Z6566 u64 64),Z1735,Z1735⟩,(R u117 Z2748 117)⟩,⟨⟨(R Z254 u14 14),Z3877,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u32 Z1197 32),(R (R Z5798 u48 48) u112 112),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z1954,Z7013,Z1954,Z1954⟩,(R u57 Z2922 57)⟩,⟨⟨Z523,(R (R (R Z4664 u48 48) u112 112) u124 124),Z523,Z523⟩,⟨Z1372,Z6062,Z1372,Z1372⟩,⟨Z2238,(R Z7460 u64 64),Z2238,Z2238⟩,Z3158⟩,⟨⟨(R u15 Z710 15),Z5321,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1533,Z6338,Z1533,Z1533⟩,⟨Z2601,(R Z7781 u64 64),Z2601,Z2601⟩,Z3489⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3739,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1038 53),(R (R Z5687 u48 48) u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1790,Z6646,Z1790,Z1790⟩,(R u117 Z2781 117)⟩,⟨⟨(R u4 Z339 4),(R Z4275 u106 106),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u57 Z1253 57),(R (R Z5839 u48 48) u112 112),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2053,Z7176,Z2053,Z2053⟩,(R u121 Z2944 121)⟩,⟨⟨(R u4 Z563 4),(R (R Z5108 u48 48) u112 112),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u32 Z1395 32),Z6130,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R (R Z2293 u112 112) u124 124),(R Z7566 u64 64),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,Z3237⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z5382,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u32 Z1560 32),Z6410,(R u32 Z1560 32),(R u32 Z1560 32)⟩,Z2659,Z3543⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3805,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1100,(R (R (R Z5718 u48 48) u103 103) u112 112),Z1100,Z1100⟩,⟨(R u4 Z1837 4),Z6824,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u53 Z2820 53)⟩,⟨⟨(R u68 Z377 68),(R (R Z4488 u48 48) u112 112),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1302,(R Z5857 u124 124),Z1302,Z1302⟩,⟨(R u121 Z2123 121),Z7295,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R (R Z2998 u106 106) u124 124)⟩,⟨⟨(R u15 Z613 15),(R (R (R Z5175 u48 48) u112 112) u124 124),(R u15 Z613 15),(R u15 Z613 15)⟩,⟨(R (R Z1445 u96 96) u124 124),Z6202,(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨(R u110 (R u78 Z2394 78) 110),Z7647,(R u110 (R u78 Z2394 78) 110),(R u110 (R u78 Z2394 78) 110)⟩,(R (R (R Z3315 u96 96) u112 112) u124 124)⟩,⟨⟨Z892,(R Z5409 u124 124),Z892,Z892⟩,⟨(R (R (R Z1603 u79 79) u87 87) u96 96),Z6466,(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96)⟩,Z2683,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3642,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z966 u87 87),(R Z5500 u124 124),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u65 Z1692 65),(R Z6530 u64 64),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u53 Z2732 53)⟩,⟨⟨(R u65 Z212 65),Z3859,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1151,(R (R (R (R Z5771 u48 48) u106 106) u112 112) u124 124),Z1151,Z1151⟩,⟨(R u117 Z1907 117),(R Z6981 u64 64),(R u117 Z1907 117),(R u117 Z1907 117)⟩,Z2906⟩,⟨⟨Z456,(R (R Z4624 u48 48) u112 112),Z456,Z456⟩,⟨Z1338,(R Z6026 u64 64),Z1338,Z1338⟩,⟨Z2220,Z7429,Z2220,Z2220⟩,(R Z3074 u64 64)⟩,⟨⟨(R u110 (R u78 Z691 78) 110),(R (R (R Z5292 u48 48) u87 87) u112 112),(R u110 (R u78 Z691 78) 110),(R u110 (R u78 Z691 78) 110)⟩,⟨(R u32 Z1501 32),Z6294,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7726 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3710,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1004 68),(R (R Z5568 u48 48) u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1741,Z6594,Z1741,Z1741⟩,Z2753⟩,⟨⟨(R u78 Z274 78),Z3881,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1224,Z5802,Z1224,Z1224⟩,⟨Z1966,(R Z7030 u64 64),Z1966,Z1966⟩,(R u57 Z2929 57)⟩,⟨⟨(R Z541 u79 79),(R (R Z4670 u48 48) u112 112),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1376,Z6078,Z1376,Z1376⟩,⟨Z2242,Z7474,Z2242,Z2242⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨(R u15 Z714 15),Z5335,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u78 Z1543 78),Z6354,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2608,(R Z7796 u64 64),Z2608,Z2608⟩,Z3498⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3775,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1059 117),(R (R Z5691 u48 48) u112 112),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z1814 u103 103),(R Z6670 u64 64),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u117 Z2785 117)⟩,⟨⟨(R u4 Z346 4),(R (R Z4288 u48 48) u112 112),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1268 121),(R (R Z5843 u48 48) u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2077 u103 103) u112 112),Z7228,(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u68 Z577 68),Z5137,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1404,Z6146,Z1404,Z1404⟩,⟨(R Z2318 u46 46),Z7578,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3246⟩,⟨⟨(R u1 Z814 1),Z5392,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1564,Z6426,Z1564,Z1564⟩,Z2665,Z3563⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3823,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1114,(R (R (R Z5734 u48 48) u103 103) u112 112),Z1114,Z1114⟩,⟨(R u68 Z1853 68),Z6905,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u117 Z2834 117)⟩,⟨⟨(R u1 Z389 1),(R Z4557 u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1312,Z5958,Z1312,Z1312⟩,⟨(R Z2131 u106 106),Z7333,(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u57 Z3002 57)⟩,⟨⟨(R u78 Z633 78),(R (R (R Z5201 u48 48) u87 87) u112 112),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1452,Z6226,Z1452,Z1452⟩,⟨Z2413,Z7655,Z2413,Z2413⟩,Z3331⟩,⟨⟨Z901,(R (R (R Z5457 u48 48) u103 103) u112 112),Z901,Z901⟩,⟨(R u32 Z1609 32),Z6486,(R u32 Z1609 32),(R u32 Z1609 32)⟩,Z2693,Z3601⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3649,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u4 Z973 4),(R (R (R Z5535 u48 48) u103 103) u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u65 Z1703 65),Z6535,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u117 Z2737 117)⟩,⟨⟨(R u65 Z219 65),Z3863,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1155,(R Z5775 u106 106),Z1155,Z1155⟩,⟨Z1924,Z6989,Z1924,Z1924⟩,Z2910⟩,⟨⟨(R Z466 u14 14),(R (R Z4656 u48 48) u112 112),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1344,Z6042,Z1344,Z1344⟩,⟨Z2225,Z7435,Z2225,Z2225⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u110 (R u78 Z696 78) 110),(R (R (R Z5297 u48 48) u87 87) u112 112),(R u110 (R u78 Z696 78) 110),(R u110 (R u78 Z696 78) 110)⟩,⟨Z1507,Z6305,Z1507,Z1507⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7745,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3420⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3726,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1012 68),Z5572,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1762 u106 106),Z6602,(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u53 Z2757 53)⟩,⟨⟨(R u15 Z290 15),Z3885,(R u15 Z290 15),(R u15 Z290 15)⟩,⟨(R (R Z1232 u87 87) u96 96),(R (R Z5819 u48 48) u112 112),(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨Z1984,Z7108,Z1984,Z1984⟩,(R u121 Z2934 121)⟩,⟨⟨Z546,(R Z4683 u124 124),Z546,Z546⟩,⟨Z1384,(R Z6100 u64 64),Z1384,Z1384⟩,⟨(R Z2264 u48 48),(R Z7482 u64 64),(R Z2264 u48 48),(R Z2264 u48 48)⟩,(R u110 Z3198 110)⟩,⟨⟨(R u15 Z719 15),Z5357,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R Z1548 u96 96),Z6374,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2613,(R Z7831 u64 64),Z2613,Z2613⟩,Z3527⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3782,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1082,(R Z5695 u124 124),Z1082,Z1082⟩,⟨(R u4 Z1822 4),(R Z6686 u64 64),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u117 Z2789 117)⟩,⟨⟨(R u4 Z353 4),(R (R Z4341 u48 48) u112 112),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 Z1276 121),(R (R (R Z5847 u48 48) u112 112) u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2081 u103 103) u112 112),Z7245,(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u68 Z586 68),(R (R (R Z5150 u48 48) u106 106) u112 112),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 Z1413 32),(R Z6166 u64 64),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u110 Z2322 110),Z7634,(R u110 Z2322 110),(R u110 Z2322 110)⟩,Z3258⟩,⟨⟨(R u65 Z851 65),(R (R Z5399 u48 48) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u15 Z1569 15),Z6450,(R u15 Z1569 15),(R u15 Z1569 15)⟩,Z2670,Z3570⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3829,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1125,(R Z5743 u103 103),Z1125,Z1125⟩,⟨(R u68 Z1860 68),(R Z6916 u64 64),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R Z2880 u64 64)⟩,⟨⟨(R u1 Z405 1),(R (R (R Z4564 u48 48) u106 106) u112 112),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1325,Z5974,Z1325,Z1325⟩,⟨Z2152,Z7344,Z2152,Z2152⟩,(R u57 Z3012 57)⟩,⟨⟨Z645,(R (R (R Z5228 u48 48) u87 87) u112 112),Z645,Z645⟩,⟨Z1470,Z6242,Z1470,Z1470⟩,⟨(R u15 Z2417 15),(R Z7686 u64 64),(R u15 Z2417 15),(R u15 Z2417 15)⟩,Z3351⟩,⟨⟨Z914,(R Z5471 u106 106),Z914,Z914⟩,⟨(R u32 Z1617 32),Z6493,(R u32 Z1617 32),(R u32 Z1617 32)⟩,(R Z2716 u124 124),Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3675,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z982 4),(R (R Z5548 u106 106) u124 124),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1718,Z6550,Z1718,Z1718⟩,(R u117 Z2742 117)⟩,⟨⟨(R Z249 u14 14),Z3873,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u32 Z1187 32),(R (R Z5783 u106 106) u124 124),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R Z1945 u46 46),Z6998,(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u57 Z2917 57)⟩,⟨⟨Z493,(R (R Z4660 u48 48) u112 112),Z493,Z493⟩,⟨Z1364,Z6057,Z1364,Z1364⟩,⟨Z2233,Z7444,Z2233,Z2233⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u15 Z706 15),(R Z5316 u103 103),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1518,Z6318,Z1518,Z1518⟩,⟨Z2582,(R Z7762 u64 64),Z2582,Z2582⟩,Z3430⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3733,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1023,(R (R (R Z5665 u48 48) u106 106) u112 112),Z1023,Z1023⟩,⟨Z1773,Z6622,Z1773,Z1773⟩,(R u53 Z2761 53)⟩,⟨⟨(R (R (R Z332 u79 79) u87 87) u103 103),(R (R Z4164 u48 48) u112 112),(R (R (R Z332 u79 79) u87 87) u103 103),(R (R (R Z332 u79 79) u87 87) u103 103)⟩,⟨(R u57 Z1239 57),(R Z5825 u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2003,(R Z7136 u64 64),Z2003,Z2003⟩,(R u121 Z2939 121)⟩,⟨⟨(R u4 Z555 4),(R (R Z5081 u48 48) u112 112),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1390,Z6114,Z1390,Z1390⟩,⟨(R (R (R Z2289 u106 106) u112 112) u124 124),Z7502,(R (R (R Z2289 u106 106) u112 112) u124 124),(R (R (R Z2289 u106 106) u112 112) u124 124)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u15 Z723 15),(R (R (R Z5375 u48 48) u106 106) u112 112),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u32 (R u15 Z1556 15) 32),Z6394,(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,⟨Z2645,(R Z7852 u64 64),Z2645,Z2645⟩,Z3538⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3789,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1090,(R (R (R (R Z5710 u48 48) u103 103) u106 106) u112 112),Z1090,Z1090⟩,⟨(R u4 Z1831 4),(R Z6706 u64 64),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u53 Z2809 53)⟩,⟨⟨(R u68 Z367 68),(R (R Z4396 u48 48) u112 112),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1288,(R (R (R Z5851 u48 48) u112 112) u124 124),Z1288,Z1288⟩,⟨(R u57 Z2089 57),(R Z7256 u64 64),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z2956 57)⟩,⟨⟨(R u68 Z592 68),Z5168,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1441 u96 96),Z6182,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2334,Z7643,Z2334,Z2334⟩,Z3263⟩,⟨⟨Z882,Z5403,Z882,Z882⟩,⟨Z1592,Z6456,Z1592,Z1592⟩,Z2677,Z3579⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3833,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1130,(R Z5755 u106 106),Z1130,Z1130⟩,⟨Z1871,Z6936,Z1871,Z1871⟩,Z2892⟩,⟨⟨(R u65 Z422 65),(R (R Z4579 u106 106) u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1329,Z5990,Z1329,Z1329⟩,⟨(R Z2162 u46 46),(R Z7361 u64 64),(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R u121 Z3037 121)⟩,⟨⟨(R u78 Z681 78),(R (R (R (R Z5261 u48 48) u87 87) u103 103) u112 112),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1485,Z6254,Z1485,Z1485⟩,⟨(R u15 Z2421 15),Z7692,(R u15 Z2421 15),(R u15 Z2421 15)⟩,Z3357⟩,⟨⟨Z935,(R Z5485 u124 124),Z935,Z935⟩,⟨(R u32 Z1627 32),Z6498,(R u32 Z1627 32),(R u32 Z1627 32)⟩,(R u53 Z2722 53),Z3619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3637,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z952,(R (R Z5493 u48 48) u112 112),Z952,Z952⟩,⟨Z1659,Z6514,Z1659,Z1659⟩,(R u53 Z2728 53)⟩,⟨⟨(R u1 Z182 1),Z3841,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1146,(R (R (R Z5768 u48 48) u106 106) u112 112),Z1146,Z1146⟩,⟨(R u53 Z1885 53),Z6971,(R u53 Z1885 53),(R u53 Z1885 53)⟩,Z2903⟩,⟨⟨(R u65 Z431 65),(R (R Z4621 u48 48) u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1335,Z6010,Z1335,Z1335⟩,⟨Z2210,Z7424,Z2210,Z2210⟩,Z3061⟩,⟨⟨(R u110 (R u78 Z687 78) 110),(R (R (R Z5285 u48 48) u87 87) u112 112),(R u110 (R u78 Z687 78) 110),(R u110 (R u78 Z687 78) 110)⟩,⟨Z1498,Z6274,Z1498,Z1498⟩,⟨(R (R (R Z2452 u79 79) u103 103) u112 112),(R Z7704 u64 64),(R (R (R Z2452 u79 79) u103 103) u112 112),(R (R (R Z2452 u79 79) u103 103) u112 112)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3696,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z990 4),(R Z5563 u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1736,(R Z6567 u64 64),Z1736,Z1736⟩,(R u117 Z2749 117)⟩,⟨⟨(R u78 Z262 78),Z3878,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u32 Z1202 32),(R (R (R Z5799 u48 48) u112 112) u124 124),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u110 Z1961 110),(R Z7015 u64 64),(R u110 Z1961 110),(R u110 Z1961 110)⟩,(R u57 Z2926 57)⟩,⟨⟨Z529,(R (R Z4666 u48 48) u112 112),Z529,Z529⟩,⟨Z1373,Z6066,Z1373,Z1373⟩,⟨Z2239,Z7461,Z2239,Z2239⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨(R u15 Z711 15),Z5323,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u78 Z1534 78),Z6342,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2602,(R Z7786 u64 64),Z2602,Z2602⟩,Z3491⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3741,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1039 53),(R (R Z5688 u48 48) u112 112),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1799,(R Z6650 u64 64),Z1799,Z1799⟩,(R u117 Z2782 117)⟩,⟨⟨(R u4 Z340 4),(R (R Z4285 u48 48) u112 112),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u57 Z1254 57),(R (R (R Z5840 u48 48) u112 112) u124 124),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2056 u48 48),Z7190,(R Z2056 u48 48),(R Z2056 u48 48)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u4 Z564 4),Z5113,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1396,Z6134,Z1396,Z1396⟩,⟨(R (R (R Z2294 u106 106) u112 112) u124 124),Z7567,(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R (R Z2294 u106 106) u112 112) u124 124)⟩,Z3243⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R (R Z5383 u48 48) u112 112),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u32 (R u15 Z1561 15) 32),Z6414,(R u32 (R u15 Z1561 15) 32),(R u32 (R u15 Z1561 15) 32)⟩,Z2660,Z3550⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3806,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1103,(R (R (R Z5725 u48 48) u103 103) u112 112),Z1103,Z1103⟩,⟨(R u4 Z1838 4),Z6829,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u53 Z2821 53)⟩,⟨⟨(R u68 Z378 68),(R (R (R Z4525 u48 48) u103 103) u112 112),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1305,(R Z5869 u124 124),Z1305,Z1305⟩,⟨(R u121 Z2125 121),Z7296,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z2999⟩,⟨⟨(R u15 Z615 15),(R (R Z5176 u48 48) u112 112),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R (R Z1446 u96 96) u124 124),Z6206,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R (R u110 (R Z2395 u106 106) 110) u112 112),Z7649,(R (R u110 (R Z2395 u106 106) 110) u112 112),(R (R u110 (R Z2395 u106 106) 110) u112 112)⟩,(R (R (R Z3316 u96 96) u112 112) u124 124)⟩,⟨⟨Z895,(R Z5412 u124 124),Z895,Z895⟩,⟨(R (R (R Z1604 u79 79) u87 87) u96 96),Z6470,(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R (R Z1604 u79 79) u87 87) u96 96)⟩,Z2684,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3644,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z967,Z5504,Z967,Z967⟩,⟨(R u65 Z1694 65),(R Z6531 u64 64),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u53 Z2734 53)⟩,⟨⟨(R u65 Z213 65),Z3860,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1152,(R (R (R Z5772 u48 48) u106 106) u112 112),Z1152,Z1152⟩,⟨(R u117 Z1914 117),Z6982,(R u117 Z1914 117),(R u117 Z1914 117)⟩,Z2907⟩,⟨⟨(R Z461 u14 14),(R (R Z4650 u48 48) u112 112),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1339,Z6030,Z1339,Z1339⟩,⟨Z2222,Z7431,Z2222,Z2222⟩,(R Z3075 u64 64)⟩,⟨⟨(R u78 Z692 78),(R (R (R Z5294 u48 48) u87 87) u112 112),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u32 Z1502 32),Z6298,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7731 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3712,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1006 68),(R (R (R Z5569 u48 48) u112 112) u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1744,(R Z6597 u64 64),Z1744,Z1744⟩,(R u53 Z2754 53)⟩,⟨⟨Z277,Z3882,Z277,Z277⟩,⟨(R (R Z1229 u87 87) u96 96),(R Z5804 u124 124),(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨(R u110 Z1968 110),(R Z7035 u64 64),(R u110 Z1968 110),(R u110 Z1968 110)⟩,(R u121 Z2930 121)⟩,⟨⟨Z543,(R (R Z4671 u48 48) u112 112),Z543,Z543⟩,⟨Z1377,Z6082,Z1377,Z1377⟩,⟨Z2245,Z7477,Z2245,Z2245⟩,(R Z3183 u46 46)⟩,⟨⟨(R u15 Z716 15),Z5338,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1544,Z6358,Z1544,Z1544⟩,⟨Z2609,Z7809,Z2609,Z2609⟩,Z3500⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3776,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1067 117),(R (R Z5692 u48 48) u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1815,Z6677,Z1815,Z1815⟩,(R u117 Z2786 117)⟩,⟨⟨(R u4 Z347 4),Z4291,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1270 121),(R (R (R Z5844 u48 48) u112 112) u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2078 u103 103) u112 112),Z7235,(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,(R u57 Z2949 57)⟩,⟨⟨(R u68 Z580 68),(R (R (R Z5141 u48 48) u103 103) u112 112),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 Z1407 32),Z6150,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R Z2319 u46 46),Z7586,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3247⟩,⟨⟨(R u1 Z825 1),Z5393,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u15 Z1565 15),Z6430,(R u15 Z1565 15),(R u15 Z1565 15)⟩,Z2666,Z3564⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3826,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1119,(R (R (R (R Z5735 u48 48) u103 103) u112 112) u124 124),Z1119,Z1119⟩,⟨(R u68 Z1854 68),Z6906,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u117 Z2843 117)⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4561 u48 48) u106 106) u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1315,Z5962,Z1315,Z1315⟩,⟨Z2140,Z7334,Z2140,Z2140⟩,(R u57 Z3003 57)⟩,⟨⟨(R u78 Z634 78),(R Z5208 u87 87),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1453,(R Z6230 u64 64),Z1453,Z1453⟩,⟨(R u15 Z2414 15),(R Z7659 u64 64),(R u15 Z2414 15),(R u15 Z2414 15)⟩,Z3337⟩,⟨⟨Z908,(R (R (R Z5466 u48 48) u106 106) u112 112),Z908,Z908⟩,⟨(R u32 Z1611 32),(R Z6489 u64 64),(R u32 Z1611 32),(R u32 Z1611 32)⟩,(R Z2713 u124 124),Z3603⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3651,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z976 4),(R (R Z5539 u103 103) u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1706,Z6538,Z1706,Z1706⟩,(R u117 Z2738 117)⟩,⟨⟨Z225,Z3864,Z225,Z225⟩,⟨Z1182,(R (R Z5776 u106 106) u124 124),Z1182,Z1182⟩,⟨Z1928,(R Z6991 u64 64),Z1928,Z1928⟩,Z2911⟩,⟨⟨(R u78 Z472 78),(R (R Z4657 u48 48) u112 112),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1349,Z6046,Z1349,Z1349⟩,⟨Z2226,Z7439,Z2226,Z2226⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u110 (R u78 Z697 78) 110),(R (R Z5307 u87 87) u124 124),(R u110 (R u78 Z697 78) 110),(R u110 (R u78 Z697 78) 110)⟩,⟨(R u32 Z1511 32),Z6306,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2560,(R Z7747 u64 64),Z2560,Z2560⟩,Z3422⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3727,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1013 68),Z5575,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1763 u106 106),Z6606,(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u53 Z2758 53)⟩,⟨⟨(R u15 Z301 15),Z3886,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R (R Z1233 u87 87) u96 96),(R (R (R Z5820 u48 48) u112 112) u124 124),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨Z1986,Z7109,Z1986,Z1986⟩,(R u121 Z2936 121)⟩,⟨⟨(R u4 Z548 4),(R (R (R Z5066 u48 48) u87 87) u112 112),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1385,Z6102,Z1385,Z1385⟩,⟨Z2266,(R Z7487 u64 64),Z2266,Z2266⟩,(R u110 Z3200 110)⟩,⟨⟨(R u15 Z720 15),(R (R (R Z5366 u48 48) u103 103) u112 112),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z1553,Z6378,Z1553,Z1553⟩,⟨Z2623,(R Z7841 u64 64),Z2623,Z2623⟩,Z3528⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3784,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1084,Z5698,Z1084,Z1084⟩,⟨(R u4 Z1825 4),(R Z6687 u64 64),(R u4 Z1825 4),(R u4 Z1825 4)⟩,Z2806⟩,⟨⟨(R u68 Z361 68),(R (R Z4343 u48 48) u112 112),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1277 121),(R (R Z5848 u48 48) u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2082 u112 112),Z7248,(R Z2082 u112 112),(R Z2082 u112 112)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u68 Z587 68),(R Z5155 u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1418,Z6170,Z1418,Z1418⟩,⟨(R u110 Z2323 110),Z7638,(R u110 Z2323 110),(R u110 Z2323 110)⟩,Z3259⟩,⟨⟨Z859,(R (R (R Z5400 u48 48) u112 112) u124 124),Z859,Z859⟩,⟨(R u15 Z1570 15),Z6453,(R u15 Z1570 15),(R u15 Z1570 15)⟩,Z2671,Z3574⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3830,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1126,(R (R Z5744 u103 103) u124 124),Z1126,Z1126⟩,⟨(R u68 Z1862 68),Z6924,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R Z2881 u64 64)⟩,⟨⟨(R u65 Z415 65),(R Z4567 u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1326,Z5978,Z1326,Z1326⟩,⟨(R Z2157 u46 46),Z7348,(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u57 Z3014 57)⟩,⟨⟨(R Z651 u79 79),(R (R (R Z5251 u48 48) u87 87) u112 112),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1471,Z6246,Z1471,Z1471⟩,⟨Z2418,Z7688,Z2418,Z2418⟩,Z3352⟩,⟨⟨Z915,(R (R Z5474 u48 48) u112 112),Z915,Z915⟩,⟨(R u32 Z1618 32),Z6494,(R u32 Z1618 32),(R u32 Z1618 32)⟩,(R Z2717 u124 124),Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3680,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z984 4),(R Z5549 u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1723,Z6558,Z1723,Z1723⟩,(R u117 Z2744 117)⟩,⟨⟨(R Z250 u14 14),Z3874,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u32 Z1190 32),(R (R Z5789 u48 48) u112 112),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R Z1946 u46 46),(R Z7000 u64 64),(R Z1946 u46 46),(R Z1946 u46 46)⟩,(R u57 Z2918 57)⟩,⟨⟨(R u15 Z512 15),(R (R (R Z4661 u48 48) u112 112) u124 124),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1366,Z6058,Z1366,Z1366⟩,⟨Z2235,(R Z7452 u64 64),Z2235,Z2235⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u15 Z707 15),(R Z5317 u106 106),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R Z1525 u14 14),Z6322,(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨Z2585,(R Z7767 u64 64),Z2585,Z2585⟩,Z3462⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3735,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1027 53),(R Z5668 u106 106),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1782,(R Z6626 u64 64),Z1782,Z1782⟩,(R u53 Z2762 53)⟩,⟨⟨(R (R (R Z333 u79 79) u87 87) u103 103),Z4175,(R (R (R Z333 u79 79) u87 87) u103 103),(R (R (R Z333 u79 79) u87 87) u103 103)⟩,⟨(R u57 Z1242 57),(R Z5829 u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2030,(R Z7144 u64 64),Z2030,Z2030⟩,(R u121 Z2940 121)⟩,⟨⟨(R u4 Z557 4),Z5084,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1391,Z6118,Z1391,Z1391⟩,⟨(R (R Z2290 u106 106) u112 112),Z7510,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u15 Z729 15),(R Z5376 u106 106),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u32 Z1557 32),(R Z6398 u64 64),(R u32 Z1557 32),(R u32 Z1557 32)⟩,Z2647,Z3539⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3799,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1093,(R (R Z5713 u103 103) u106 106),Z1093,Z1093⟩,⟨(R u4 Z1833 4),(R Z6710 u64 64),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u53 Z2810 53)⟩,⟨⟨(R u68 Z371 68),(R (R Z4485 u48 48) u112 112),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1296,(R (R Z5852 u48 48) u112 112),Z1296,Z1296⟩,⟨(R u57 Z2095 57),(R Z7264 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2977 121)⟩,⟨⟨Z595,(R (R Z5172 u48 48) u112 112),Z595,Z595⟩,⟨(R (R Z1442 u96 96) u124 124),Z6186,(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨Z2347,Z7644,Z2347,Z2347⟩,Z3292⟩,⟨⟨Z885,Z5404,Z885,Z885⟩,⟨(R (R (R Z1600 u79 79) u87 87) u96 96),Z6457,(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R (R Z1600 u79 79) u87 87) u96 96)⟩,Z2678,Z3585⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3835,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1134,(R Z5756 u106 106),Z1134,Z1134⟩,⟨(R u53 Z1874 53),Z6937,(R u53 Z1874 53),(R u53 Z1874 53)⟩,Z2894⟩,⟨⟨(R u65 Z424 65),(R (R Z4580 u106 106) u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1330,Z5994,Z1330,Z1330⟩,⟨Z2189,(R Z7369 u64 64),Z2189,Z2189⟩,(R u121 Z3038 121)⟩,⟨⟨(R u110 (R u78 Z682 78) 110),(R (R (R Z5265 u87 87) u103 103) u124 124),(R u110 (R u78 Z682 78) 110),(R u110 (R u78 Z682 78) 110)⟩,⟨Z1487,Z6258,Z1487,Z1487⟩,⟨Z2439,Z7694,Z2439,Z2439⟩,Z3359⟩,⟨⟨Z938,(R (R Z5488 u48 48) u112 112),Z938,Z938⟩,⟨(R (R u32 Z1628 32) u64 64),Z6502,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,(R u53 Z2723 53),Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3639,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z958,Z5494,Z958,Z958⟩,⟨(R u1 Z1663 1),Z6526,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u53 Z2729 53)⟩,⟨⟨(R u65 Z202 65),Z3854,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1148,(R (R (R Z5769 u48 48) u106 106) u112 112),Z1148,Z1148⟩,⟨(R u53 Z1888 53),Z6972,(R u53 Z1888 53),(R u53 Z1888 53)⟩,Z2904⟩,⟨⟨Z436,(R (R Z4622 u48 48) u112 112),Z436,Z436⟩,⟨Z1336,Z6018,Z1336,Z1336⟩,⟨Z2212,Z7425,Z2212,Z2212⟩,Z3072⟩,⟨⟨(R u110 (R u78 Z688 78) 110),(R Z5288 u87 87),(R u110 (R u78 Z688 78) 110),(R u110 (R u78 Z688 78) 110)⟩,⟨Z1499,Z6286,Z1499,Z1499⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7711 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3707,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z999 68),(R (R Z5566 u48 48) u112 112),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1738,Z6570,Z1738,Z1738⟩,(R u117 Z2751 117)⟩,⟨⟨(R u78 Z263 78),Z3879,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1205,(R (R Z5800 u48 48) u112 112),Z1205,Z1205⟩,⟨Z1963,(R Z7021 u64 64),Z1963,Z1963⟩,(R u57 Z2927 57)⟩,⟨⟨Z535,(R (R Z4668 u48 48) u112 112),Z535,Z535⟩,⟨Z1374,Z6070,Z1374,Z1374⟩,⟨Z2240,Z7466,Z2240,Z2240⟩,(R Z3180 u64 64)⟩,⟨⟨(R u15 Z712 15),(R Z5324 u124 124),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1535,(R Z6346 u64 64),Z1535,Z1535⟩,⟨Z2606,(R Z7790 u64 64),Z2606,Z2606⟩,Z3493⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3756,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1056 117),(R (R Z5689 u48 48) u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1805,Z6654,Z1805,Z1805⟩,(R u117 Z2783 117)⟩,⟨⟨(R u4 Z341 4),(R (R Z4286 u48 48) u112 112),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1256,(R (R Z5841 u48 48) u112 112),Z1256,Z1256⟩,⟨Z2068,Z7191,Z2068,Z2068⟩,Z2946⟩,⟨⟨(R u4 Z566 4),(R (R Z5131 u48 48) u112 112),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1398,Z6138,Z1398,Z1398⟩,⟨Z2295,Z7568,Z2295,Z2295⟩,Z3244⟩,⟨⟨(R (R (R Z809 u79 79) u96 96) u112 112),(R (R Z5390 u48 48) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,⟨(R u32 Z1562 32),Z6418,(R u32 Z1562 32),(R u32 Z1562 32)⟩,Z2661,Z3559⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3808,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1108,(R (R Z5729 u103 103) u124 124),Z1108,Z1108⟩,⟨(R u68 Z1848 68),(R Z6882 u64 64),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u53 Z2822 53)⟩,⟨⟨(R u68 Z379 68),(R (R (R Z4526 u48 48) u103 103) u112 112),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1310,Z5923,Z1310,Z1310⟩,⟨(R u121 Z2126 121),Z7298,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z3000 57)⟩,⟨⟨(R u78 Z631 78),(R (R Z5177 u48 48) u112 112),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1447,Z6210,Z1447,Z1447⟩,⟨Z2401,Z7650,Z2401,Z2401⟩,Z3317⟩,⟨⟨Z897,(R (R Z5424 u48 48) u112 112),Z897,Z897⟩,⟨(R u32 Z1607 32),Z6474,(R u32 Z1607 32),(R u32 Z1607 32)⟩,Z2690,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3645,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z968 u87 87),(R (R Z5525 u48 48) u112 112),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R u65 Z1698 65),Z6533,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u53 Z2735 53)⟩,⟨⟨(R u65 Z214 65),Z3861,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1153,(R (R (R Z5773 u48 48) u106 106) u112 112),Z1153,Z1153⟩,⟨(R u117 Z1917 117),Z6983,(R u117 Z1917 117),(R u117 Z1917 117)⟩,Z2908⟩,⟨⟨(R Z462 u14 14),(R (R Z4651 u48 48) u112 112),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1340,Z6034,Z1340,Z1340⟩,⟨Z2223,(R Z7433 u64 64),Z2223,Z2223⟩,Z3076⟩,⟨⟨(R u110 (R u78 Z693 78) 110),(R (R (R (R Z5295 u48 48) u87 87) u112 112) u124 124),(R u110 (R u78 Z693 78) 110),(R u110 (R u78 Z693 78) 110)⟩,⟨(R u32 Z1504 32),Z6301,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7736,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3713,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1008 68),(R (R Z5570 u48 48) u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1760 u106 106),(R Z6598 u64 64),(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u53 Z2755 53)⟩,⟨⟨Z281,Z3883,Z281,Z281⟩,⟨(R (R Z1230 u87 87) u96 96),(R (R Z5817 u48 48) u112 112),(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,⟨Z1973,(R Z7036 u64 64),Z1973,Z1973⟩,(R u121 Z2932 121)⟩,⟨⟨(R Z544 u79 79),(R (R Z4672 u48 48) u112 112),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1379,Z6094,Z1379,Z1379⟩,⟨Z2256,Z7480,Z2256,Z2256⟩,(R u110 Z3196 110)⟩,⟨⟨(R u15 Z717 15),(R Z5353 u106 106),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u78 Z1545 78),Z6362,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2610,(R Z7811 u64 64),Z2610,Z2610⟩,Z3501⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3778,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1069 117),Z5693,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1817 u103 103),Z6682,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u117 Z2787 117)⟩,⟨⟨(R u4 Z351 4),Z4295,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 Z1271 121),(R (R Z5845 u48 48) u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2079 u103 103),Z7238,(R Z2079 u103 103),(R Z2079 u103 103)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u68 Z581 68),(R (R Z5145 u103 103) u124 124),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1409,Z6158,Z1409,Z1409⟩,⟨(R Z2320 u46 46),(R Z7631 u64 64),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3256⟩,⟨⟨(R u65 Z840 65),(R (R Z5397 u48 48) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1566,Z6442,Z1566,Z1566⟩,Z2667,Z3566⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3827,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1123,(R (R (R Z5736 u48 48) u103 103) u112 112),Z1123,Z1123⟩,⟨(R u68 Z1857 68),Z6907,(R u68 Z1857 68),(R u68 Z1857 68)⟩,Z2859⟩,⟨⟨(R u1 Z395 1),(R (R (R Z4562 u48 48) u106 106) u112 112),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1316,Z5966,Z1316,Z1316⟩,⟨Z2145,Z7340,Z2145,Z2145⟩,(R u57 Z3010 57)⟩,⟨⟨(R u78 Z635 78),(R (R (R Z5215 u48 48) u87 87) u112 112),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1464,Z6234,Z1464,Z1464⟩,⟨Z2415,Z7679,Z2415,Z2415⟩,Z3339⟩,⟨⟨Z911,(R Z5467 u106 106),Z911,Z911⟩,⟨(R u32 Z1612 32),(R Z6490 u64 64),(R u32 Z1612 32),(R u32 Z1612 32)⟩,(R Z2714 u124 124),Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3671,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z978 4),(R (R (R Z5544 u48 48) u106 106) u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1712,Z6546,Z1712,Z1712⟩,(R u117 Z2740 117)⟩,⟨⟨Z228,Z3866,Z228,Z228⟩,⟨(R u32 Z1184 32),(R Z5779 u106 106),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z1937,Z6992,Z1937,Z1937⟩,(R u57 Z2914 57)⟩,⟨⟨(R u78 Z478 78),(R (R Z4658 u48 48) u112 112),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1351,Z6050,Z1351,Z1351⟩,⟨Z2228,Z7441,Z2228,Z2228⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u110 (R u78 Z698 78) 110),Z5313,(R u110 (R u78 Z698 78) 110),(R u110 (R u78 Z698 78) 110)⟩,⟨(R u32 Z1513 32),Z6310,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2576,(R Z7758 u64 64),Z2576,Z2576⟩,Z3424⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3729,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1015 68),(R (R (R Z5656 u48 48) u103 103) u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1764 u106 106),Z6610,(R Z1764 u106 106),(R Z1764 u106 106)⟩,(R u53 Z2759 53)⟩,⟨⟨(R (R Z328 u79 79) u87 87),(R (R Z4161 u48 48) u112 112),(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨(R Z1234 u96 96),(R (R Z5821 u48 48) u112 112),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z1998,Z7118,Z1998,Z1998⟩,(R u121 Z2937 121)⟩,⟨⟨(R u4 Z551 4),Z5074,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1387,Z6106,Z1387,Z1387⟩,⟨(R Z2267 u48 48),(R Z7488 u64 64),(R Z2267 u48 48),(R Z2267 u48 48)⟩,Z3206⟩,⟨⟨(R u15 Z721 15),(R Z5368 u103 103),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u32 Z1554 32),Z6382,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2635,(R Z7847 u64 64),Z2635,Z2635⟩,Z3531⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3786,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1087,(R Z5699 u124 124),Z1087,Z1087⟩,⟨(R u4 Z1827 4),Z6702,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u53 Z2807 53)⟩,⟨⟨(R u68 Z365 68),(R (R Z4344 u48 48) u112 112),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 Z1279 121),(R (R Z5849 u48 48) u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2083,Z7249,Z2083,Z2083⟩,(R u57 Z2954 57)⟩,⟨⟨(R u68 Z589 68),(R (R Z5158 u48 48) u112 112),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1422,Z6174,Z1422,Z1422⟩,⟨(R u110 Z2325 110),Z7640,(R u110 Z2325 110),(R u110 Z2325 110)⟩,Z3260⟩,⟨⟨Z864,(R (R Z5401 u48 48) u112 112),Z864,Z864⟩,⟨(R u15 Z1572 15),Z6454,(R u15 Z1572 15),(R u15 Z1572 15)⟩,Z2672,Z3575⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3831,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1127,(R (R Z5747 u103 103) u124 124),Z1127,Z1127⟩,⟨(R u68 Z1863 68),Z6934,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R Z2883 u64 64)⟩,⟨⟨(R u65 Z418 65),(R Z4568 u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1327,Z5982,Z1327,Z1327⟩,⟨(R Z2159 u46 46),(R Z7352 u64 64),(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u57 Z3015 57)⟩,⟨⟨(R u78 Z679 78),(R (R Z5255 u87 87) u124 124),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1473,Z6249,Z1473,Z1473⟩,⟨(R u15 Z2419 15),Z7689,(R u15 Z2419 15),(R u15 Z2419 15)⟩,Z3353⟩,⟨⟨Z917,(R Z5478 u124 124),Z917,Z917⟩,⟨(R u32 Z1620 32),Z6495,(R u32 Z1620 32),(R u32 Z1620 32)⟩,(R Z2718 u124 124),Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3684,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z986 4),(R (R Z5552 u48 48) u112 112),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1729,Z6562,Z1729,Z1729⟩,(R u117 Z2745 117)⟩,⟨⟨Z251,Z3875,Z251,Z251⟩,⟨(R u32 Z1191 32),(R (R Z5796 u48 48) u112 112),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R Z1948 u46 46),Z7004,(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u57 Z2920 57)⟩,⟨⟨Z517,(R (R (R Z4662 u48 48) u112 112) u124 124),Z517,Z517⟩,⟨Z1367,Z6059,Z1367,Z1367⟩,⟨Z2236,Z7454,Z2236,Z2236⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u15 Z708 15),Z5319,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1531,Z6326,Z1531,Z1531⟩,⟨Z2599,(R Z7768 u64 64),Z2599,Z2599⟩,Z3467⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3737,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1032 53),(R (R Z5673 u48 48) u112 112),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1787,Z6630,Z1787,Z1787⟩,(R u53 Z2763 53)⟩,⟨⟨Z334,(R (R (R Z4226 u48 48) u87 87) u112 112),Z334,Z334⟩,⟨(R u57 Z1248 57),(R Z5832 u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2033,(R Z7166 u64 64),Z2033,Z2033⟩,(R u121 Z2942 121)⟩,⟨⟨(R u4 Z560 4),Z5086,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1393,Z6122,Z1393,Z1393⟩,⟨(R (R (R Z2291 u106 106) u112 112) u124 124),Z7520,(R (R (R Z2291 u106 106) u112 112) u124 124),(R (R (R Z2291 u106 106) u112 112) u124 124)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u15 Z730 15),(R Z5378 u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u32 Z1558 32),Z6402,(R u32 Z1558 32),(R u32 Z1558 32)⟩,Z2648,Z3540⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3801,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1095,(R (R (R Z5714 u103 103) u106 106) u124 124),Z1095,Z1095⟩,⟨(R u4 Z1834 4),(R Z6730 u64 64),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u53 Z2817 53)⟩,⟨⟨(R u68 Z372 68),(R (R Z4486 u48 48) u112 112),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1299,Z5853,Z1299,Z1299⟩,⟨(R u57 Z2102 57),(R Z7286 u64 64),(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u121 Z2979 121)⟩,⟨⟨Z599,(R (R Z5173 u48 48) u112 112),Z599,Z599⟩,⟨(R (R Z1443 u96 96) u124 124),Z6190,(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R u110 (R u78 Z2383 78) 110),Z7645,(R u110 (R u78 Z2383 78) 110),(R u110 (R u78 Z2383 78) 110)⟩,(R (R Z3311 u112 112) u124 124)⟩,⟨⟨Z887,(R Z5405 u124 124),Z887,Z887⟩,⟨(R (R Z1601 u87 87) u96 96),Z6458,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,Z2680,Z3589⟩⟩,⟨⟨⟨Z175,Z3837,Z175,Z175⟩,⟨Z1135,(R (R Z5758 u106 106) u124 124),Z1135,Z1135⟩,⟨(R u53 Z1877 53),(R Z6945 u64 64),(R u53 Z1877 53),(R u53 Z1877 53)⟩,Z2895⟩,⟨⟨(R u65 Z427 65),(R (R Z4594 u48 48) u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1332,Z5998,Z1332,Z1332⟩,⟨Z2193,Z7372,Z2193,Z2193⟩,(R u121 Z3039 121)⟩,⟨⟨(R u78 Z683 78),(R (R (R (R Z5270 u48 48) u87 87) u106 106) u112 112),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1495,Z6262,Z1495,Z1495⟩,⟨(R (R (R Z2449 u79 79) u103 103) u112 112),Z7695,(R (R (R Z2449 u79 79) u103 103) u112 112),(R (R (R Z2449 u79 79) u103 103) u112 112)⟩,Z3373⟩,⟨⟨Z940,(R (R Z5490 u48 48) u112 112),Z940,Z940⟩,⟨(R (R u32 Z1629 32) u64 64),Z6506,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,(R u53 Z2724 53),Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3641,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z964 u87 87),Z5495,(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u65 Z1689 65),(R Z6529 u64 64),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u53 Z2731 53)⟩,⟨⟨(R u65 Z206 65),Z3858,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1150,(R (R (R Z5770 u48 48) u106 106) u112 112),Z1150,Z1150⟩,⟨(R u117 Z1903 117),Z6979,(R u117 Z1903 117),(R u117 Z1903 117)⟩,Z2905⟩,⟨⟨Z440,(R (R Z4623 u48 48) u112 112),Z440,Z440⟩,⟨Z1337,Z6022,Z1337,Z1337⟩,⟨Z2213,Z7426,Z2213,Z2213⟩,(R Z3073 u64 64)⟩,⟨⟨(R u78 Z690 78),(R (R Z5289 u87 87) u124 124),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1500,(R Z6290 u64 64),Z1500,Z1500⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7724,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3708,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1002 68),(R (R Z5567 u48 48) u112 112),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1739,Z6578,Z1739,Z1739⟩,(R u117 Z2752 117)⟩,⟨⟨(R u78 Z268 78),Z3880,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1221,(R (R Z5801 u48 48) u112 112),Z1221,Z1221⟩,⟨(R u110 Z1965 110),Z7028,(R u110 Z1965 110),(R u110 Z1965 110)⟩,(R u57 Z2928 57)⟩,⟨⟨(R Z540 u79 79),(R (R Z4669 u48 48) u112 112),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1375,Z6074,Z1375,Z1375⟩,⟨Z2241,Z7472,Z2241,Z2241⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨(R u15 Z713 15),(R (R Z5333 u48 48) u112 112),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u78 Z1536 78),Z6350,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2607,(R Z7795 u64 64),Z2607,Z2607⟩,Z3495⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3763,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1058 117),(R (R (R Z5690 u48 48) u112 112) u124 124),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1813 u103 103),Z6666,(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u117 Z2784 117)⟩,⟨⟨(R u4 Z345 4),(R (R Z4287 u48 48) u112 112),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 Z1265 121),(R (R Z5842 u48 48) u112 112),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2072,Z7227,Z2072,Z2072⟩,(R u57 Z2947 57)⟩,⟨⟨(R u68 Z574 68),Z5134,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 Z1401 32),Z6142,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R Z2316 u46 46),Z7576,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3245⟩,⟨⟨Z811,Z5391,Z811,Z811⟩,⟨(R u32 (R u15 Z1563 15) 32),Z6422,(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,Z2663,Z3560⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3809,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1113,(R (R (R Z5732 u48 48) u103 103) u112 112),Z1113,Z1113⟩,⟨(R u68 Z1851 68),(R Z6900 u64 64),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u117 Z2833 117)⟩,⟨⟨Z387,(R (R (R Z4528 u48 48) u103 103) u112 112),Z387,Z387⟩,⟨Z1311,Z5954,Z1311,Z1311⟩,⟨(R u121 Z2128 121),Z7332,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z3001 57)⟩,⟨⟨(R u78 Z632 78),(R (R Z5198 u87 87) u106 106),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1450,Z6214,Z1450,Z1450⟩,⟨Z2412,(R Z7651 u64 64),Z2412,Z2412⟩,Z3323⟩,⟨⟨Z899,(R (R Z5447 u48 48) u112 112),Z899,Z899⟩,⟨(R u32 Z1608 32),Z6481,(R u32 Z1608 32),(R u32 Z1608 32)⟩,Z2692,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3647,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z970,Z5528,Z970,Z970⟩,⟨(R u65 Z1700 65),Z6534,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u53 Z2736 53)⟩,⟨⟨(R u65 Z218 65),Z3862,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1154,(R Z5774 u106 106),Z1154,Z1154⟩,⟨(R Z1919 u103 103),Z6984,(R Z1919 u103 103),(R Z1919 u103 103)⟩,Z2909⟩,⟨⟨Z464,(R (R Z4652 u48 48) u112 112),Z464,Z464⟩,⟨Z1341,Z6038,Z1341,Z1341⟩,⟨Z2224,Z7434,Z2224,Z2224⟩,(R Z3078 u64 64)⟩,⟨⟨(R u110 (R u78 Z694 78) 110),(R (R (R Z5296 u48 48) u87 87) u112 112),(R u110 (R u78 Z694 78) 110),(R u110 (R u78 Z694 78) 110)⟩,⟨Z1505,Z6302,Z1505,Z1505⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7740 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3418⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3719,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1010 68),(R (R Z5571 u48 48) u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1761,(R Z6600 u64 64),Z1761,Z1761⟩,(R u53 Z2756 53)⟩,⟨⟨(R u15 Z289 15),Z3884,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨(R Z1231 u87 87),(R (R Z5818 u48 48) u112 112),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z1982,Z7073,Z1982,Z1982⟩,(R u121 Z2933 121)⟩,⟨⟨(R Z545 u79 79),Z4676,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1381,(R Z6098 u64 64),Z1381,Z1381⟩,⟨Z2258,Z7481,Z2258,Z2258⟩,Z3197⟩,⟨⟨(R u15 Z718 15),(R (R Z5356 u48 48) u112 112),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u78 Z1546 78),Z6370,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2611,(R Z7816 u64 64),Z2611,Z2611⟩,Z3505⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3780,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1076,Z5694,Z1076,Z1076⟩,⟨Z1818,(R Z6685 u64 64),Z1818,Z1818⟩,(R u117 Z2788 117)⟩,⟨⟨(R u4 Z352 4),(R Z4303 u124 124),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 Z1274 121),(R (R Z5846 u48 48) u112 112),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2080 u103 103) u112 112),Z7239,(R (R Z2080 u103 103) u112 112),(R (R Z2080 u103 103) u112 112)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u68 Z583 68),(R Z5148 u106 106),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 Z1412 32),Z6162,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2321,Z7633,Z2321,Z2321⟩,Z3257⟩,⟨⟨(R u65 Z845 65),(R (R Z5398 u48 48) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u15 Z1567 15),(R Z6446 u64 64),(R u15 Z1567 15),(R u15 Z1567 15)⟩,Z2668,Z3568⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3828,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1124,(R (R (R Z5737 u48 48) u103 103) u112 112),Z1124,Z1124⟩,⟨(R u68 Z1859 68),Z6909,(R u68 Z1859 68),(R u68 Z1859 68)⟩,Z2878⟩,⟨⟨(R u1 Z401 1),(R (R (R Z4563 u48 48) u106 106) u112 112),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1317,Z5970,Z1317,Z1317⟩,⟨Z2151,Z7343,Z2151,Z2151⟩,(R u57 Z3011 57)⟩,⟨⟨Z644,(R Z5220 u87 87),Z644,Z644⟩,⟨Z1469,Z6238,Z1469,Z1469⟩,⟨(R u15 Z2416 15),(R Z7681 u64 64),(R u15 Z2416 15),(R u15 Z2416 15)⟩,Z3341⟩,⟨⟨Z913,(R Z5468 u106 106),Z913,Z913⟩,⟨(R u32 Z1614 32),(R Z6492 u64 64),(R u32 Z1614 32),(R u32 Z1614 32)⟩,Z2715,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3674,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z980 4),(R Z5547 u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1717,Z6549,Z1717,Z1717⟩,(R u117 Z2741 117)⟩,⟨⟨Z244,Z3868,Z244,Z244⟩,⟨Z1186,(R (R Z5780 u106 106) u124 124),Z1186,Z1186⟩,⟨Z1943,Z6993,Z1943,Z1943⟩,(R u57 Z2916 57)⟩,⟨⟨(R Z490 u106 106),(R (R Z4659 u48 48) u112 112),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1363,Z6054,Z1363,Z1363⟩,⟨Z2230,(R Z7443 u64 64),Z2230,Z2230⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u78 Z699 78),Z5315,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u32 Z1515 32),Z6314,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2581,Z7760,Z2581,Z2581⟩,Z3427⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3732,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1016 68),(R Z5659 u103 103),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1765,Z6618,Z1765,Z1765⟩,(R u53 Z2760 53)⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R (R Z4163 u48 48) u112 112),(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨Z1235,(R (R Z5822 u48 48) u112 112),Z1235,Z1235⟩,⟨Z2001,(R Z7127 u64 64),Z2001,Z2001⟩,(R u121 Z2938 121)⟩,⟨⟨(R u4 Z554 4),Z5076,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1389,Z6110,Z1389,Z1389⟩,⟨(R Z2268 u48 48),Z7501,(R Z2268 u48 48),(R Z2268 u48 48)⟩,Z3211⟩,⟨⟨(R u15 Z722 15),(R Z5374 u106 106),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u32 Z1555 32),Z6390,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2639,(R Z7848 u64 64),Z2639,Z2639⟩,Z3536⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3787,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1088,(R Z5702 u124 124),Z1088,Z1088⟩,⟨(R u4 Z1828 4),(R Z6705 u64 64),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u53 Z2808 53)⟩,⟨⟨(R u68 Z366 68),(R (R Z4394 u48 48) u112 112),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1280 121),(R (R (R Z5850 u48 48) u112 112) u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2086 57),Z7254,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u68 Z590 68),(R (R Z5165 u48 48) u112 112),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1423,Z6178,Z1423,Z1423⟩,⟨(R u110 Z2330 110),Z7641,(R u110 Z2330 110),(R u110 Z2330 110)⟩,Z3261⟩,⟨⟨Z879,(R (R Z5402 u48 48) u112 112),Z879,Z879⟩,⟨(R u15 Z1573 15),Z6455,(R u15 Z1573 15),(R u15 Z1573 15)⟩,Z2675,Z3577⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3832,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1128,(R (R (R Z5754 u48 48) u106 106) u112 112),Z1128,Z1128⟩,⟨(R u68 Z1864 68),Z6935,(R u68 Z1864 68),(R u68 Z1864 68)⟩,Z2891⟩,⟨⟨(R u65 Z421 65),(R Z4572 u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1328,Z5986,Z1328,Z1328⟩,⟨(R Z2161 u46 46),Z7354,(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u121 Z3036 121)⟩,⟨⟨(R u78 Z680 78),(R (R Z5259 u87 87) u103 103),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1476,Z6250,Z1476,Z1476⟩,⟨(R u15 Z2420 15),Z7690,(R u15 Z2420 15),(R u15 Z2420 15)⟩,Z3355⟩,⟨⟨Z922,(R (R Z5481 u48 48) u112 112),Z922,Z922⟩,⟨(R u32 Z1623 32),Z6497,(R u32 Z1623 32),(R u32 Z1623 32)⟩,(R u53 Z2721 53),Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3690,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z987 4),(R (R Z5559 u48 48) u112 112),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1734,(R Z6565 u64 64),Z1734,Z1734⟩,(R u117 Z2747 117)⟩,⟨⟨(R Z253 u14 14),Z3876,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R u32 Z1196 32),(R (R Z5797 u48 48) u112 112),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R Z1949 u46 46),(R Z7008 u64 64),(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u57 Z2921 57)⟩,⟨⟨Z522,(R (R (R Z4663 u48 48) u112 112) u124 124),Z522,Z522⟩,⟨Z1368,Z6061,Z1368,Z1368⟩,⟨Z2237,Z7455,Z2237,Z2237⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u15 Z709 15),(R (R Z5320 u48 48) u112 112),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u78 Z1532 78),Z6330,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2600,(R Z7775 u64 64),Z2600,Z2600⟩,Z3488⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3738,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1036 53),(R (R Z5680 u48 48) u112 112),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1789,Z6634,Z1789,Z1789⟩,(R u117 Z2780 117)⟩,⟨⟨(R u4 Z335 4),(R (R (R Z4228 u48 48) u87 87) u112 112),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u57 Z1251 57),(R (R Z5838 u48 48) u112 112),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2052 u48 48),(R Z7171 u64 64),(R Z2052 u48 48),(R Z2052 u48 48)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u4 Z561 4),(R (R Z5095 u48 48) u112 112),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1394,Z6126,Z1394,Z1394⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z7560 u64 64),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,(R Z3235 u64 64)⟩,⟨⟨Z758,(R (R Z5379 u106 106) u124 124),Z758,Z758⟩,⟨(R u32 (R u15 Z1559 15) 32),Z6406,(R u32 (R u15 Z1559 15) 32),(R u32 (R u15 Z1559 15) 32)⟩,Z2649,Z3542⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3803,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1098,(R (R Z5715 u103 103) u106 106),Z1098,Z1098⟩,⟨(R u4 Z1836 4),Z6819,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u53 Z2819 53)⟩,⟨⟨(R u68 Z373 68),(R (R Z4487 u48 48) u112 112),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1300,(R Z5854 u124 124),Z1300,Z1300⟩,⟨(R u121 Z2121 121),(R Z7291 u64 64),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u15 Z611 15),(R (R Z5174 u48 48) u112 112),(R u15 Z611 15),(R u15 Z611 15)⟩,⟨(R Z1444 u124 124),Z6194,(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨(R u110 (R u78 Z2384 78) 110),Z7646,(R u110 (R u78 Z2384 78) 110),(R u110 (R u78 Z2384 78) 110)⟩,(R (R (R Z3313 u96 96) u112 112) u124 124)⟩,⟨⟨Z888,Z5408,Z888,Z888⟩,⟨(R (R Z1602 u79 79) u96 96),Z6462,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,Z2681,Z3591⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3839,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1136,(R Z5759 u106 106),Z1136,Z1136⟩,⟨(R u53 Z1879 53),(R Z6958 u64 64),(R u53 Z1879 53),(R u53 Z1879 53)⟩,Z2901⟩,⟨⟨(R u65 Z428 65),(R (R Z4596 u48 48) u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1333,Z6002,Z1333,Z1333⟩,⟨Z2194,(R Z7391 u64 64),Z2194,Z2194⟩,(R u121 Z3040 121)⟩,⟨⟨(R u110 (R u78 Z685 78) 110),(R (R (R Z5274 u87 87) u106 106) u124 124),(R u110 (R u78 Z685 78) 110),(R u110 (R u78 Z685 78) 110)⟩,⟨Z1496,Z6266,Z1496,Z1496⟩,⟨(R (R Z2450 u79 79) u112 112),(R Z7696 u64 64),(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,Z3375⟩,⟨⟨Z941,(R (R (R Z5491 u48 48) u112 112) u124 124),Z941,Z941⟩,⟨(R (R u32 Z1630 32) u64 64),Z6510,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,(R u53 Z2725 53),Z3633⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30506 ok30506)
