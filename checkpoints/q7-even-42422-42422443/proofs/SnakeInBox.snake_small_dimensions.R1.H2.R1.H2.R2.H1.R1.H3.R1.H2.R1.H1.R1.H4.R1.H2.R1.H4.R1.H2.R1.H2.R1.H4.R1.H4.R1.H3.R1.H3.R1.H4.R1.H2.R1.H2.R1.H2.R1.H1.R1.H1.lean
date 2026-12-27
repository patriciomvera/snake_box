import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s37962 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 2056411) (lf 7010483406417541988374) (lf 286725)) (node (lf 17044242358287) (lf 7516635141) (lf 17044242358287) (lf 17044242358287)) (node (lf 1548349) (lf 117655261069366) (lf 1548349) (lf 1548349)) (node (lf 999917878962176150) (lf 1022424878693253158) (lf 999917878962176150) (lf 999917878962176150))) (node (node (lf 1138699) (lf 3277079) (lf 8560117997202043240474) (lf 1138699)) (node (lf 99517413499043) (lf 1135024762768031830) (lf 99517413499043) (lf 99517413499043)) (node (lf 13624729795) (lf 1135024762163740736) (lf 13624729795) (lf 13624729795)) (node (lf 69825364451407) (lf 1044959922616074328) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 1204243) (lf 3195205) (lf 8117396144929766834212) (lf 1204243)) (node (lf 90673421238059478307602444) (lf 1026907583170576414) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1663051) (lf 9372081013107238862932) (lf 1663051) (lf 1663051)) (node (lf 1892455) (lf 8117504218126684389388) (lf 1892455) (lf 1892455))) (node (node (lf 14563877013) (lf 3391859) (lf 8560181070686570725444) (lf 14563877013)) (node (lf 1482805) (lf 1026915280557473836) (lf 1482805) (lf 1482805)) (node (lf 6107603027) (lf 1022431474555158548) (lf 6107603027) (lf 6107603027)) (node (lf 16980484269) (lf 8117423154432903200782) (lf 16980484269) (lf 16980484269)))) (node (node (node (lf 1597575) (lf 115457101795695841518534718) (lf 7010555464011580047382) (lf 1597575)) (node (lf 105014166282391) (lf 5100797957) (lf 105014166282391) (lf 105014166282391)) (node (lf 16980091067) (lf 1135009369000771642) (lf 16980091067) (lf 16980091067)) (node (lf 52232909905947) (lf 1130517867491098672) (lf 52232909905947) (lf 52232909905947))) (node (node (lf 7453250302387237781643) (lf 3424547) (lf 8191093047033168429088) (lf 7453250302387237781643)) (node (lf 10847144912192706764806) (lf 1144040758115811430) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 125908377215173) (lf 1144052852273938496) (lf 125908377215173) (lf 125908377215173)) (node (lf 1144036915530088606) (lf 6493920523659648335884) (lf 1144036915530088606) (lf 1144036915530088606))) (node (node (lf 7748434236364146507923) (lf 3457359) (lf 7674701309857208188966) (lf 7748434236364146507923)) (node (lf 6936768500368374268044) (lf 9298185920734395400222) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 51132727140365) (lf 1135033558256975974) (lf 51132727140365) (lf 51132727140365)) (node (lf 57731273498697) (lf 7231799294908138962958) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 12550660251) (lf 3359103) (lf 12550660251) (lf 12550660251)) (node (lf 103916265447589) (lf 1026919677798383668) (lf 103916265447589) (lf 103916265447589)) (node (lf 1744981) (lf 1130517865746268182) (lf 1744981) (lf 1744981)) (node (lf 7584210993) (lf 7674539170375017906196) (lf 7584210993) (lf 7584210993)))) (node (node (node (lf 1105927) (lf 3260675) (lf 7674728322658879438870) (lf 1105927)) (node (lf 8191075032088930599054) (lf 7516717061) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 69823216672799) (lf 9371927876426256826426) (lf 69823216672799) (lf 69823216672799)) (node (lf 9224362949183415074970) (lf 1022435875286089788) (lf 9224362949183415074970) (lf 9224362949183415074970))) (node (node (lf 9961593097067841052678) (lf 3178801) (lf 7231952427191074488352) (lf 9961593097067841052678)) (node (lf 11879653543) (lf 9297933719155262193694) (lf 11879653543) (lf 11879653543)) (node (lf 127007486189767) (lf 125351842578508) (lf 127007486189767) (lf 127007486189767)) (node (lf 761937) (lf 7231817308207136849932) (lf 761937) (lf 761937))) (node (node (lf 1237015) (lf 3342681) (lf 8117450194722365145136) (lf 1237015)) (node (lf 855780697633505422) (lf 7822257251347178405932) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 122609573945547) (lf 1022425976460066828) (lf 122609573945547) (lf 122609573945547)) (node (lf 909355) (lf 6125039686479826386958) (lf 909355) (lf 909355))) (node (node (lf 10403094669) (lf 981871589111578654) (lf 10403094669) (lf 10403094669)) (node (lf 93696104730988573316399126) (lf 9371900851529957670964) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 121510599237829) (lf 1044959918455324698) (lf 121510599237829) (lf 121510599237829)) (node (lf 111830139851395718072385586) (lf 7305703368091958116372) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 79791760605869320014184452) (lf 3326221) (lf 8117288053041151606810) (lf 79791760605869320014184452)) (node (lf 87650737709102135901454371) (lf 138547525812300) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 4362575929) (lf 139646433067072) (lf 4362575929) (lf 4362575929)) (node (lf 16980353237) (lf 1044959921273897028) (lf 16980353237) (lf 16980353237))) (node (node (lf 3288473613) (lf 3359035) (lf 7969885240535582031904) (lf 3288473613)) (node (lf 11611234443) (lf 7822257243650597011486) (lf 11611234443) (lf 11611234443)) (node (lf 5436416069) (lf 1026933972255146062) (lf 5436416069) (lf 5436416069)) (node (lf 1859747) (lf 8117360102938608271372) (lf 1859747) (lf 1859747))) (node (node (lf 963857191810515078) (lf 3408231) (lf 7674728341350577111096) (lf 963857191810515078)) (node (lf 11879686313) (lf 1035922479140929580) (lf 11879686313) (lf 11879686313)) (node (lf 8781650092566125265038) (lf 1022425976594284558) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2056395) (lf 6936768483318561112078) (lf 2056395) (lf 2056395))) (node (node (lf 846764701211852940) (lf 1144008872278605868) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 33539064422427) (lf 1144016568389681206) (lf 33539064422427) (lf 33539064422427)) (node (lf 65427317907527) (lf 1022408385884373028) (lf 65427317907527) (lf 65427317907527)) (node (lf 8523800631) (lf 8191327227616722354196) (lf 8523800631) (lf 8523800631))))) (node (node (node (node (lf 155659) (lf 8389566525) (lf 8117288050842128351254) (lf 155659)) (node (lf 52228882915343) (lf 138547391594550) (lf 52228882915343) (lf 52228882915343)) (node (lf 33539064504365) (lf 125351842578486) (lf 33539064504365) (lf 33539064504365)) (node (lf 1777753) (lf 1022438072832983078) (lf 1777753) (lf 1777753))) (node (node (lf 1812062219) (lf 3195163) (lf 8560145018799807512602) (lf 1812062219)) (node (lf 125906229502117) (lf 119855828041818) (lf 125906229502117) (lf 125906229502117)) (node (lf 1613893) (lf 119854284357696) (lf 1613893) (lf 1613893)) (node (lf 122610245099727) (lf 5534662810227242549260) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 1812127763) (lf 3162439) (lf 7674728330355460833316) (lf 1812127763)) (node (lf 95119232770189) (lf 8486430102297896402974) (lf 95119232770189) (lf 95119232770189)) (node (lf 5167996939) (lf 1026938370301657174) (lf 5167996939) (lf 5167996939)) (node (lf 65427989127239) (lf 8560280119092047478796) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 7969822190145161576596) (lf 3539315) (lf 8191327254005001420868) (lf 7969822190145161576596)) (node (lf 31339638464533) (lf 954862082686631988) (lf 31339638464533) (lf 31339638464533)) (node (lf 6107586627) (lf 1044959918052671508) (lf 6107586627) (lf 6107586627)) (node (lf 8523751535) (lf 8560226076996030562318) (lf 8523751535) (lf 8523751535)))) (node (node (node (lf 1335443) (lf 140204511576254) (lf 8117360108436166410262) (lf 1335443)) (node (lf 122608365609119) (lf 113258757996608) (lf 122608365609119) (lf 122608365609119)) (node (lf 16980091053) (lf 1135009369000869946) (lf 16980091053) (lf 16980091053)) (node (lf 104576584825608357357961242) (lf 1022439173015715888) (lf 104576584825608357357961242) (lf 104576584825608357357961242))) (node (node (lf 9887797105876965343236) (lf 3227941) (lf 7674593220167616217120) (lf 9887797105876965343236)) (node (lf 1384489) (lf 139647037456496) (lf 1384489) (lf 1384489)) (node (lf 1026937276495052932) (lf 1135020364117164108) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 6376104017) (lf 5682272791614206427148) (lf 6376104017) (lf 6376104017))) (node (node (lf 10182836929063844724740) (lf 3424597) (lf 7674674293757002055728) (lf 10182836929063844724740)) (node (lf 8707709974640019669132) (lf 9372080983420424912926) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827885064449117683724) (lf 1022395190134030348) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 13282160193960214593576) (lf 8191029986742780477454) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 12550627467) (lf 3473791) (lf 12550627467) (lf 12550627467)) (node (lf 846777897163571364) (lf 1144013269854847028) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 48933972254741) (lf 1044959918186889238) (lf 48933972254741) (lf 48933972254741)) (node (lf 62129454063665) (lf 6789122476433113088020) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 581639) (lf 3383707) (lf 8117459187627968741398) (lf 581639)) (node (lf 8191210140077751713934) (lf 138546787123205) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 140200551866527) (lf 1035930176393625658) (lf 140200551866527) (lf 140200551866527)) (node (lf 6241869901) (lf 1022424880303865918) (lf 6241869901) (lf 6241869901))) (node (node (lf 13892722831) (lf 3375413) (lf 7674692299359418548256) (lf 13892722831)) (node (lf 12416524453) (lf 7822230222052832739358) (lf 12416524453) (lf 12416524453)) (node (lf 127008023044291) (lf 1144040757645852748) (lf 127008023044291) (lf 127008023044291)) (node (lf 5973352481) (lf 6789122472035066576908) (lf 5973352481) (lf 5973352481))) (node (node (lf 84022336846697872777953286) (lf 3473755) (lf 8191246178216592326704) (lf 84022336846697872777953286)) (node (lf 1071961176731336846) (lf 94563100786732) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 114912858267791) (lf 1022439170599796748) (lf 114912858267791) (lf 114912858267791)) (node (lf 109412288176133264657432618) (lf 7231844330904412749838) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 14832328845) (lf 1134993976442454046) (lf 14832328845) (lf 14832328845)) (node (lf 31339772813337) (lf 1026919678603984948) (lf 31339772813337) (lf 31339772813337)) (node (lf 990910679573217476) (lf 1130500274231050272) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1859795) (lf 8560081965106489327636) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1646727) (lf 3260687) (lf 7674584209669826576410) (lf 1646727)) (node (lf 12013854883) (lf 963883578881130574) (lf 12013854883) (lf 12013854883)) (node (lf 35737953509409) (lf 113257214492736) (lf 35737953509409) (lf 35737953509409)) (node (lf 6376087631) (lf 1044959921408114758) (lf 6376087631) (lf 6376087631))) (node (node (lf 5436219409) (lf 3506491) (lf 8117504229121800667168) (lf 5436219409)) (node (lf 12550758563) (lf 86866519392286) (lf 12550758563) (lf 12550758563)) (node (lf 7047094345) (lf 8412679184486756958292) (lf 7047094345) (lf 7047094345)) (node (lf 57731139018789) (lf 7674674273965792755724) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 3825410071) (lf 3211625) (lf 8117504242315940200504) (lf 3825410071)) (node (lf 3691421747) (lf 927836088755142700) (lf 3691421747) (lf 3691421747)) (node (lf 62127843434573) (lf 1022439170734014478) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584194661) (lf 7674638246268285353998) (lf 7584194661) (lf 7584194661))) (node (node (lf 990895282450497676) (lf 837768495663366196) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 94905178115550791936065562) (lf 125351036977206) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 103367511432038939215151126) (lf 1022421580024102948) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 15638143161) (lf 6493947550754970746902) (lf 15638143161) (lf 15638143161))))) (node (node (node (node (lf 548899) (lf 139105000063196) (lf 6789140491931134230550) (lf 548899)) (node (lf 86441664369572614550798358) (lf 102263641604154) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 68723839311925) (lf 1144052852273938486) (lf 68723839311925) (lf 68723839311925)) (node (lf 14564384969) (lf 846773493613166640) (lf 14564384969) (lf 14564384969))) (node (node (lf 10403029131) (lf 3408159) (lf 8117504225823265783834) (lf 10403029131)) (node (lf 8412526040113556504708) (lf 1035953265466703877) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 46734412161093) (lf 125351842578496) (lf 46734412161093) (lf 46734412161093)) (node (lf 122610245034143) (lf 6493893502061884063756) (lf 122610245034143) (lf 122610245034143))) (node (node (lf 10403094675) (lf 3293511) (lf 8191291207615796346916) (lf 10403094675)) (node (lf 130304007577765) (lf 8043744273325080887326) (lf 130304007577765) (lf 130304007577765)) (node (lf 14698537163) (lf 1026940569324912730) (lf 14698537163) (lf 14698537163)) (node (lf 108203214782563297027211302) (lf 6789068429939049660430) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 50031738707979) (lf 3219847) (lf 8191327255104513048646) (lf 50031738707979)) (node (lf 93091568025198314593337364) (lf 837768494254080052) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14295916739) (lf 1022408384944848918) (lf 14295916739) (lf 14295916739)) (node (lf 8523735119) (lf 6789077440436839301140) (lf 8523735119) (lf 8523735119)))) (node (node (node (lf 106501) (lf 1040449) (lf 7674674279463350894614) (lf 106501)) (node (lf 105014032031887) (lf 117653516058629) (lf 105014032031887) (lf 105014032031887)) (node (lf 35738356244511) (lf 9298086856935755857978) (lf 35738356244511) (lf 35738356244511)) (node (lf 122610379350227) (lf 1022424879901212728) (lf 122610379350227) (lf 122610379350227))) (node (node (lf 11610988683) (lf 3211559) (lf 7231916398394055458848) (lf 11610988683)) (node (lf 7046766631) (lf 6641602572536254922782) (lf 7046766631) (lf 7046766631)) (node (lf 56630687899719) (lf 116555749425228) (lf 56630687899719) (lf 56630687899719)) (node (lf 778329) (lf 7674521151578461880332) (lf 778329) (lf 778329))) (node (node (lf 10182981059645284720644) (lf 3359063) (lf 7674692308155511570480) (lf 10182981059645284720644)) (node (lf 12819243175) (lf 7822230229749414133804) (lf 12819243175) (lf 12819243175)) (node (lf 1695823) (lf 1022405085738827788) (lf 1695823) (lf 1695823)) (node (lf 15638257833) (lf 6493947546356924235790) (lf 15638257833) (lf 15638257833))) (node (node (lf 120407194820755) (lf 774706006386376734) (lf 120407194820755) (lf 120407194820755)) (node (lf 846777897163456660) (lf 1135006070465986612) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 102762089264516544363790356) (lf 1022413882771505178) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 958547) (lf 8560009907512451268628) (lf 958547) (lf 958547)))) (node (node (node (lf 1630343) (lf 3260681) (lf 8560226081394077073430) (lf 1630343)) (node (lf 2214846481) (lf 139646903238720) (lf 2214846481) (lf 2214846481)) (node (lf 35738356228145) (lf 113254932774976) (lf 35738356228145) (lf 35738356228145)) (node (lf 68725718605901) (lf 1022438074443595838) (lf 68725718605901) (lf 68725718605901))) (node (node (lf 13892837519) (lf 3408183) (lf 8560136014899087638560) (lf 13892837519)) (node (lf 15637881001) (lf 837756396002263070) (lf 15637881001) (lf 15637881001)) (node (lf 8486466154191170060422) (lf 954876378217087054) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1859683) (lf 8560009903114404757516) (lf 1859683) (lf 1859683))) (node (node (lf 84023517546408279781031942) (lf 3375457) (lf 8560226095687728234544) (lf 84023517546408279781031942)) (node (lf 62126769446957) (lf 981879282807078956) (lf 62126769446957) (lf 62126769446957)) (node (lf 122609439694991) (lf 1022401787338113038) (lf 122609439694991) (lf 122609439694991)) (node (lf 1941707) (lf 8560009904213916385294) (lf 1941707) (lf 1941707))) (node (node (lf 14832378005) (lf 810742499986800684) (lf 14832378005) (lf 14832378005)) (node (lf 11511025036863824265240) (lf 1135006070466281524) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 990910679573102740) (lf 1022424878290599968) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 8389566565) (lf 7674701299961603538964) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 1646725) (lf 3195157) (lf 6936768489915630878746) (lf 1646725)) (node (lf 29140078338083) (lf 1035944469373550597) (lf 29140078338083) (lf 29140078338083)) (node (lf 96716463925156082222497824) (lf 981901273039798336) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 8523604055) (lf 1022438075651555408) (lf 8523604055) (lf 8523604055))) (node (node (lf 14026940559) (lf 3309885) (lf 8191327234213792120864) (lf 14026940559)) (node (lf 33538393350181) (lf 981871586225684510) (lf 33538393350181) (lf 33538393350181)) (node (lf 14564270279) (lf 981901274516242516) (lf 14564270279) (lf 14564270279)) (node (lf 107598678076771388835266596) (lf 7674692288364302270476) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 5972893717) (lf 3391851) (lf 8117450201319434911804) (lf 5972893717)) (node (lf 3691405347) (lf 954857686519414828) (lf 3691405347) (lf 3691405347)) (node (lf 7583965257) (lf 1022405086275698708) (lf 7583965257) (lf 7583965257)) (node (lf 8389501029) (lf 6936804512115580141582) (lf 8389501029) (lf 8389501029))) (node (node (lf 18144022454287) (lf 981883683739484212) (lf 18144022454287) (lf 18144022454287)) (node (lf 103916399648923) (lf 126450682921014) (lf 103916399648923) (lf 103916399648923)) (node (lf 119311441748167) (lf 1022435873675477028) (lf 119311441748167) (lf 119311441748167)) (node (lf 15571026104) (lf 7674539171474529533974) (lf 15571026104) (lf 15571026104))))) (node (node (node (node (lf 1335429) (lf 1139548160517701820) (lf 7305658333195195957270) (lf 1335429)) (node (lf 88521357615247) (lf 1144016568389681157) (lf 88521357615247) (lf 88521357615247)) (node (lf 12685107381) (lf 981886979388473402) (lf 12685107381) (lf 12685107381)) (node (lf 977398781112287384) (lf 1022421580829409328) (lf 977398781112287384) (lf 977398781112287384))) (node (node (lf 11476787339) (lf 3211553) (lf 6125057710773940551712) (lf 11476787339)) (node (lf 56628540153895) (lf 1144039658604183652) (lf 56628540153895) (lf 56628540153895)) (node (lf 97926681115941660810297348) (lf 1135033558256894016) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 140202699579551) (lf 7674485122781442850828) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 12013723795) (lf 3457357) (lf 8191345250811324891172) (lf 12013723795)) (node (lf 103915460010125) (lf 981871587702292510) (lf 103915460010125) (lf 103915460010125)) (node (lf 981897982089117834) (lf 1035953266137808996) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1044962122311188646) (lf 5903633721598635327502) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 10404369013426501148682) (lf 3441021) (lf 8560280156475442823248) (lf 10404369013426501148682)) (node (lf 101716973740181) (lf 927840484519837748) (lf 101716973740181) (lf 101716973740181)) (node (lf 14430134419) (lf 1022421579084578838) (lf 14430134419) (lf 14430134419)) (node (lf 17114718415) (lf 8559964871516177481748) (lf 17114718415) (lf 17114718415)))) (node (node (node (lf 1155205) (lf 925761) (lf 8560136009401529499670) (lf 1155205)) (node (lf 122606218043535) (lf 119855693643840) (lf 122606218043535) (lf 122606218043535)) (node (lf 69823350956063) (lf 9371900854828492554298) (lf 69823350956063) (lf 69823350956063)) (node (lf 122610245001371) (lf 1022421581634715708) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 43432789811215) (lf 3375405) (lf 8117360113933724549152) (lf 43432789811215)) (node (lf 3825606697) (lf 774706002426953758) (lf 3825606697) (lf 3825606697)) (node (lf 98531217785703672605851654) (lf 1144031961552699468) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 778273) (lf 6051225687487578062860) (lf 778273) (lf 778273))) (node (node (lf 117110136283283) (lf 3490135) (lf 8560136023695180660784) (lf 117110136283283)) (node (lf 16040468623) (lf 9371756731943835041836) (lf 16040468623) (lf 16040468623)) (node (lf 52232104501263) (lf 1022418279878557708) (lf 52232104501263) (lf 52232104501263)) (node (lf 893027) (lf 7674539167076483022862) (lf 893027) (lf 893027))) (node (node (lf 10805797013) (lf 86870344597534) (lf 10805797013) (lf 10805797013)) (node (lf 31339772698647) (lf 8043735278220454035508) (lf 31339772698647) (lf 31339772698647)) (node (lf 121510599237843) (lf 1022425977399590938) (lf 121510599237843) (lf 121510599237843)) (node (lf 974899) (lf 8560027921910960783380) (lf 974899) (lf 974899)))) (node (node (node (lf 598033) (lf 3195149) (lf 7010483408616565243930) (lf 598033)) (node (lf 10805829785) (lf 117656670355532) (lf 10805829785) (lf 10805829785)) (node (lf 4362592305) (lf 125351037075520) (lf 4362592305) (lf 4362592305)) (node (lf 68725718556749) (lf 1022431477776384068) (lf 68725718556749) (lf 68725718556749))) (node (node (lf 2214731791) (lf 3178809) (lf 7305793446681575456800) (lf 2214731791)) (node (lf 3959775243) (lf 86868935229470) (lf 3959775243) (lf 3959775243)) (node (lf 4899528773) (lf 9298122896727891165262) (lf 4899528773) (lf 4899528773)) (node (lf 811043) (lf 6936768482219049484300) (lf 811043) (lf 811043))) (node (node (lf 711652314142883974) (lf 3457381) (lf 7305757431078695960632) (lf 711652314142883974)) (node (lf 11215908654132547092496) (lf 1135001672419377196) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 8781650092566125297862) (lf 1022413881966198798) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1958091) (lf 7674584203072756809742) (lf 1958091) (lf 1958091))) (node (node (lf 12684796045) (lf 981879285692973100) (lf 12684796045) (lf 12684796045)) (node (lf 12416622745) (lf 927843783054671926) (lf 12416622745) (lf 12416622745)) (node (lf 65427317923927) (lf 1022435873407041568) (lf 65427317923927) (lf 65427317923927)) (node (lf 7852564533) (lf 8560181044298291658772) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 1384601) (lf 3326229) (lf 8117360110635189665818) (lf 1384601)) (node (lf 88253503491431971867082756) (lf 1144030862041055237) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 97322144410151951708749891) (lf 1144030862041055296) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 8523603999) (lf 1044959922079203408) (lf 8523603999) (lf 8523603999))) (node (node (lf 11879587985) (lf 3547567) (lf 6936768495413189017636) (lf 11879587985)) (node (lf 59926403915789) (lf 1134993975837982750) (lf 59926403915789) (lf 59926403915789)) (node (lf 15638012101) (lf 9371972926716181774420) (lf 15638012101) (lf 15638012101)) (node (lf 1062977070778040516) (lf 7674728317161321299980) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 12416393367) (lf 3285391) (lf 8560226102284798001212) (lf 12416393367)) (node (lf 12148170899) (lf 9371909854331165917228) (lf 12148170899) (lf 12148170899)) (node (lf 114912791167120) (lf 1022418280415428628) (lf 114912791167120) (lf 114912791167120)) (node (lf 8389500973) (lf 7231970431693979353102) (lf 8389500973) (lf 8389500973))) (node (node (lf 34636831121431) (lf 1144013270459334708) (lf 34636831121431) (lf 34636831121431)) (node (lf 9224227824150620029082) (lf 1144027563506122806) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 119311441649815) (lf 1022413883576811558) (lf 119311441649815) (lf 119311441649815)) (node (lf 1007707) (lf 6051252714582900473878) (lf 1007707) (lf 1007707)))))) (node (node (node (node (node (lf 90119) (lf 2056379) (lf 7231844335302459260950) (lf 90119)) (node (lf 34636696870935) (lf 8926396470) (lf 34636696870935) (lf 34636696870935)) (node (lf 35738222026805) (lf 1035947767908483126) (lf 35738222026805) (lf 35738222026805)) (node (lf 972895731106496662) (lf 1022425978204897318) (lf 972895731106496662) (lf 972895731106496662))) (node (node (lf 1006739467) (lf 3293463) (lf 7674692296060883664922) (lf 1006739467)) (node (lf 125905692565667) (lf 1026940570734198874) (lf 125905692565667) (lf 125905692565667)) (node (lf 14161600707) (lf 1144031961552699456) (lf 14161600707) (lf 14161600707)) (node (lf 52232909873183) (lf 1022439175968505948) (lf 52232909873183) (lf 52232909873183))) (node (node (lf 1543675923) (lf 3227973) (lf 7674692301558441803812) (lf 1543675923)) (node (lf 103915728511147) (lf 86868935409694) (lf 103915728511147) (lf 103915728511147)) (node (lf 5302231115) (lf 981902374027870294) (lf 5302231115) (lf 5302231115)) (node (lf 65428391796839) (lf 8191291194421656813580) (lf 65428391796839) (lf 65428391796839))) (node (node (lf 12416458905) (lf 3424627) (lf 7969930296323065118788) (lf 12416458905)) (node (lf 29140480991253) (lf 1135001672419770412) (lf 29140480991253) (lf 29140480991253)) (node (lf 5704933395) (lf 1022435872601735188) (lf 5704933395) (lf 5704933395)) (node (lf 138554371768492) (lf 7674728318260832927758) (lf 138554371768492) (lf 138554371768492)))) (node (node (node (lf 1204363) (lf 140203773386943) (lf 7231916392896497319958) (lf 1204363)) (node (lf 122606352326807) (lf 8926101568) (lf 122606352326807) (lf 122606352326807)) (node (lf 12685058221) (lf 1144016568389730362) (lf 12685058221) (lf 12685058221)) (node (lf 52232909840411) (lf 1022435874480783408) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 1155085) (lf 3457315) (lf 8560027928508030550048) (lf 1155085)) (node (lf 15503532199) (lf 1144040758250029158) (lf 15503532199) (lf 15503532199)) (node (lf 954873085387358340) (lf 963883575726948428) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1144036915530023070) (lf 7231790286609372577804) (lf 1144036915530023070) (lf 1144036915530023070))) (node (node (lf 1220629) (lf 3490127) (lf 8117504232420335550502) (lf 1220629)) (node (lf 8707709976289488486564) (lf 1035914783230836766) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 51132458639373) (lf 1144040757645934694) (lf 51132458639373) (lf 51132458639373)) (node (lf 57731273498665) (lf 7305586271203111387150) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 14698143899) (lf 3383707) (lf 14698143899) (lf 14698143899)) (node (lf 103916265447573) (lf 1035926877187342388) (lf 103916265447573) (lf 103916265447573)) (node (lf 46734814781461) (lf 972859989528608790) (lf 46734814781461) (lf 46734814781461)) (node (lf 7584194609) (lf 8559982885914686996500) (lf 7584194609) (lf 7584194609)))) (node (node (node (lf 122887) (lf 3293443) (lf 7969876227838769135638) (lf 122887)) (node (lf 8191210140627843104918) (lf 8926396480) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 11732417495893935570974) (lf 8486529196882861523002) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 9224371956382669815962) (lf 1022438074309378108) (lf 9224371956382669815962) (lf 9224371956382669815962))) (node (node (lf 9961593097067773902854) (lf 3211569) (lf 7674674284960909033504) (lf 9961593097067773902854)) (node (lf 12416524455) (lf 6862999530218191224862) (lf 12416524455) (lf 12416524455)) (node (lf 127008023060679) (lf 1135032458745249868) (lf 127008023060679) (lf 127008023060679)) (node (lf 6241787937) (lf 7674539165976971395084) (lf 6241787937) (lf 6241787937))) (node (node (lf 30238650327059) (lf 3359067) (lf 8560172052492199690288) (lf 30238650327059)) (node (lf 1071961176731369638) (lf 837764096207568940) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 114912858300559) (lf 1022431474018287628) (lf 114912858300559) (lf 114912858300559)) (node (lf 811083) (lf 6493974567954688507918) (lf 811083) (lf 811083))) (node (node (lf 12684845205) (lf 1026907585385365534) (lf 12684845205) (lf 12684845205)) (node (lf 1515577) (lf 963869283820683316) (lf 1515577) (lf 1515577)) (node (lf 121510599237781) (lf 1022407286104293408) (lf 121510599237781) (lf 121510599237781)) (node (lf 2056419) (lf 7674638249566820237332) (lf 2056419) (lf 2056419)))) (node (node (node (lf 1187975) (lf 3162383) (lf 8191075029336124031002) (lf 1187975)) (node (lf 11208532131) (lf 139646433067013) (lf 11208532131) (lf 11208532131)) (node (lf 35738221944865) (lf 954876376337989696) (lf 35738221944865) (lf 35738221944865)) (node (lf 138553297944788) (lf 1022431477910601798) (lf 138553297944788) (lf 138553297944788))) (node (node (lf 5435957261) (lf 3391803) (lf 8191246169420499304480) (lf 5435957261)) (node (lf 1400995) (lf 837756399626174494) (lf 1400995) (lf 1400995)) (node (lf 5973286981) (lf 1135020364117442638) (lf 5973286981) (lf 5973286981)) (node (lf 1876069) (lf 8560081960708442816524) (lf 1876069) (lf 1876069))) (node (node (lf 1253401) (lf 3424615) (lf 8117450199120411656248) (lf 1253401)) (node (lf 11879686289) (lf 94565516804140) (lf 11879686289) (lf 11879686289)) (node (lf 8781650092016033906830) (lf 1022431474152505358) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1663147) (lf 7010555459613533536270) (lf 1663147) (lf 1663147))) (node (node (lf 990879889287708812) (lf 1144008871808172039) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 94905178124558541550665770) (lf 5100798006) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 52232641372183) (lf 1022413883442593828) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986798679) (lf 8560262109091584475156) (lf 7986798679) (lf 7986798679))))) (node (node (node (node (lf 286731) (lf 8389369917) (lf 8191075027137100775446) (lf 286731)) (node (lf 34636696838159) (lf 139646903238710) (lf 34636696838159) (lf 34636696838159)) (node (lf 68723570860085) (lf 126451354222646) (lf 68723570860085) (lf 68723570860085)) (node (lf 5973401685) (lf 1022439172344627238) (lf 5973401685) (lf 5973401685))) (node (node (lf 2885804043) (lf 3244315) (lf 7674728324857902694426) (lf 2885804043)) (node (lf 6641602578041397330052) (lf 1135026961791287386) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 46734412128323) (lf 1135026961187029056) (lf 46734412128323) (lf 46734412128323)) (node (lf 140202699612375) (lf 5682236762817187397644) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 5570256915) (lf 3211591) (lf 7674737337554715590692) (lf 5570256915)) (node (lf 103915460059277) (lf 927828392173748254) (lf 103915460059277) (lf 103915460059277)) (node (lf 6107553867) (lf 1135024762163953750) (lf 6107553867) (lf 6107553867)) (node (lf 65427989127207) (lf 5534689832924518449166) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 1269787) (lf 3252619) (lf 8191345268403510935620) (lf 1269787)) (node (lf 33538661720085) (lf 98963563135028) (lf 33538661720085) (lf 33538661720085)) (node (lf 6107586579) (lf 1022401787874983958) (lf 6107586579) (lf 6107586579)) (node (lf 7584211023) (lf 8560262105793049591822) (lf 7584211023) (lf 7584211023)))) (node (node (node (lf 1597587) (lf 1148555359906676926) (lf 8191147084731138834454) (lf 1597587)) (node (lf 87421577519247) (lf 116553870213125) (lf 87421577519247) (lf 87421577519247)) (node (lf 1135011022429913260) (lf 1144016568389828666) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 104576584825608357357895706) (lf 1044959919931719728) (lf 104576584825608357357895706) (lf 104576584825608357357895706))) (node (node (lf 81000834017446539126980612) (lf 3260709) (lf 8560036935707285307424) (lf 81000834017446539126980612)) (node (lf 2751782949) (lf 1144052852743716988) (lf 2751782949) (lf 2751782949)) (node (lf 1026937276696404100) (lf 1144027563506122828) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 778333) (lf 6493929530858903093260) (lf 778333) (lf 778333))) (node (node (lf 10182981044251920580612) (lf 3473749) (lf 7010609521500759752752) (lf 10182981044251920580612)) (node (lf 8707709976289488437388) (lf 6862999537914772619308) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100344827939109294114947084) (lf 1022398488668962828) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15638257893) (lf 8559964868217642598414) (lf 15638257893) (lf 15638257893))) (node (node (lf 14698111115) (lf 3539327) (lf 14698111115) (lf 14698111115)) (node (lf 846777897163571348) (lf 927840484519936052) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 51132995510293) (lf 1022405086678351898) (lf 51132995510293) (lf 51132995510293)) (node (lf 7583965233) (lf 7231844334202947633172) (lf 7583965233) (lf 7583965233)))) (node (node (node (lf 1171591) (lf 3178761) (lf 7969930271034297679894) (lf 1171591)) (node (lf 1318945) (lf 138547391594560) (lf 1318945) (lf 1318945)) (node (lf 17114325151) (lf 1135009369001164858) (lf 17114325151) (lf 17114325151)) (node (lf 8389369947) (lf 1022425979815510078) (lf 8389369947) (lf 8389369947))) (node (node (lf 10671480971) (lf 3424565) (lf 7969840204539308245024) (lf 10671480971)) (node (lf 15637749925) (lf 810734801861902366) (lf 15637749925) (lf 15637749925)) (node (lf 127008023109831) (lf 138546787516492) (lf 127008023109831) (lf 127008023109831)) (node (lf 729121) (lf 7231844329804901122060) (lf 729121) (lf 729121))) (node (node (lf 84023517438318590189256710) (lf 3490139) (lf 7969930285327948841008) (lf 84023517438318590189256710)) (node (lf 1071961176328683662) (lf 927836086473326636) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 122609573945487) (lf 1044959917515800588) (lf 122609573945487) (lf 122609573945487)) (node (lf 1958125) (lf 7674566188674247294990) (lf 1958125) (lf 1958125))) (node (node (lf 14832607387) (lf 1144001175697211422) (lf 14832607387) (lf 14832607387)) (node (lf 35737953558569) (lf 9371972909123995729972) (lf 35737953558569) (lf 35737953558569)) (node (lf 990910679573217428) (lf 1022418281220735008) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1859763) (lf 7674674278363839266836) (lf 1859763) (lf 1859763)))) (node (node (node (lf 1187973) (lf 3326223) (lf 8560027925209495666714) (lf 1187973)) (node (lf 12013887651) (lf 113258758275150) (lf 12013887651) (lf 12013887651)) (node (lf 4362543153) (lf 1135020364117164096) (lf 4362543153) (lf 4362543153)) (node (lf 8523604059) (lf 972891875365814352) (lf 8523604059) (lf 8523604059))) (node (node (lf 9731956877) (lf 3522875) (lf 8191291205416773091360) (lf 9731956877)) (node (lf 12550758539) (lf 927828389891932190) (lf 12550758539) (lf 12550758539)) (node (lf 7047159881) (lf 963886876006727764) (lf 7047159881) (lf 7047159881)) (node (lf 107598678076773038304280644) (lf 8117396131735627300876) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 5972893719) (lf 3228009) (lf 8191291218610912624696) (lf 5972893719)) (node (lf 3959857203) (lf 9371873825534146887724) (lf 3959857203) (lf 3959857203)) (node (lf 7583965263) (lf 1044959917650018318) (lf 7583965263) (lf 7583965263)) (node (lf 8389533805) (lf 7969786151448175050766) (lf 8389533805) (lf 8389533805))) (node (node (lf 990895282853150860) (lf 98960341893125) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 94905178124557991190806554) (lf 7516717110) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 103367511432038939215052822) (lf 1022424878559035428) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1900760) (lf 7010456384819777716246) (lf 1900760) (lf 1900760))))) (node (node (node (node (lf 77978150488493595035746308) (lf 139105000063164) (lf 7674584207470803320854) (lf 77978150488493595035746308)) (node (lf 86441664369572614550798350) (lf 1026922978548154426) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 68723839311917) (lf 102259682181178) (lf 68723839311917) (lf 68723839311917)) (node (lf 14564384921) (lf 1022420481317765168) (lf 14564384921) (lf 14564384921))) (node (node (lf 11476770955) (lf 3490079) (lf 8191291202118238208026) (lf 11476770955)) (node (lf 8412526040113757855876) (lf 1035953267547095140) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 55530505183301) (lf 1135032458745249856) (lf 55530505183301) (lf 55530505183301)) (node (lf 140202699612319) (lf 6789041407241773760524) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 12013707411) (lf 3342663) (lf 8560226089090658467876) (lf 12013707411)) (node (lf 103915728511117) (lf 8412679154799943008286) (lf 103915728511117) (lf 103915728511117)) (node (lf 13893197963) (lf 1035947768579670106) (lf 13893197963) (lf 13893197963)) (node (lf 128108608413863) (lf 7674512145478718750734) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10404224882845061103626) (lf 3375485) (lf 8117540284307098763344) (lf 10404224882845061103626)) (node (lf 93091568025196665124454420) (lf 9297996781644673400884) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14295916691) (lf 1022413882503069718) (lf 14295916691) (lf 14295916691)) (node (lf 17114718439) (lf 7305586274501646270484) (lf 17114718439) (lf 17114718439)))) (node (node (node (lf 172037) (lf 1024113) (lf 8560117995003019984918) (lf 172037)) (node (lf 122606218076303) (lf 117656670355520) (lf 122606218076303) (lf 122606218076303)) (node (lf 69823350956091) (lf 9371873833230728282170) (lf 69823350956091) (lf 69823350956091)) (node (lf 122610379350219) (lf 1022431476971077688) (lf 122610379350219) (lf 122610379350219))) (node (node (lf 11611021453) (lf 3227943) (lf 7305703374689027883040) (lf 11611021453)) (node (lf 3288670245) (lf 774706000950558750) (lf 3288670245) (lf 3288670245)) (node (lf 56630687883331) (lf 1135023662652096588) (lf 56630687883331) (lf 56630687883331)) (node (lf 6376071201) (lf 8117243009348296425484) (lf 6376071201) (lf 6376071201))) (node (node (lf 10268876947) (lf 3408215) (lf 7969840213335401267248) (lf 10268876947)) (node (lf 11879637135) (lf 8043591158634331406380) (lf 11879637135) (lf 11879637135)) (node (lf 52232238784583) (lf 1022407284762116108) (lf 52232238784583) (lf 52232238784583)) (node (lf 15638241481) (lf 6789095451536813932558) (lf 15638241481) (lf 15638241481))) (node (node (lf 102815008776331) (lf 810734803271188510) (lf 102815008776331) (lf 102815008776331)) (node (lf 34638441930791) (lf 1144013269854945332) (lf 34638441930791) (lf 34638441930791)) (node (lf 102762974726248130400632852) (lf 1022418280818081818) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 958515) (lf 6789140490831622602772) (lf 958515) (lf 958515)))) (node (node (node (lf 139271) (lf 3293449) (lf 8560262110191096102934) (lf 139271)) (node (lf 4362346527) (lf 139646432968711) (lf 4362346527) (lf 4362346527)) (node (lf 35738356228129) (lf 116553870311488) (lf 35738356228129) (lf 35738356228129)) (node (lf 6241820749) (lf 1022439173955239998) (lf 6241820749) (lf 6241820749))) (node (node (lf 7600770206283894702214) (lf 3424567) (lf 7674701306558673305632) (lf 7600770206283894702214)) (node (lf 1400875) (lf 86865714003998) (lf 1400875) (lf 1400875)) (node (lf 8486466157489772093574) (lf 9371900865823608832078) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 827491) (lf 7674584201973245181964) (lf 827491) (lf 827491))) (node (node (lf 87421443301523) (lf 3514795) (lf 8191345257408394657840) (lf 87421443301523)) (node (lf 62125695672337) (lf 1026915279751872556) (lf 62125695672337) (lf 62125695672337)) (node (lf 131406606491847) (lf 1022405085873045518) (lf 131406606491847) (lf 131406606491847)) (node (lf 1941675) (lf 6493992582353198022670) (lf 1941675) (lf 1941675))) (node (node (lf 12684894349) (lf 94566925910060) (lf 12684894349) (lf 12684894349)) (node (lf 11511056563710617518104) (lf 1144013269855240244) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1761367) (lf 1022425977802244128) (lf 1761367) (lf 1761367)) (node (lf 8389566549) (lf 8560145015501272629268) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 1253521) (lf 3227925) (lf 7010555466210603302938) (lf 1253521)) (node (lf 55528894275619) (lf 116557158940756) (lf 55528894275619) (lf 55528894275619)) (node (lf 1597507) (lf 1026937269984591936) (lf 1597507) (lf 1597507)) (node (lf 6376054815) (lf 1130524466708447312) (lf 6376054815) (lf 6376054815))) (node (node (lf 10805715085) (lf 3309887) (lf 8191345248612301635616) (lf 10805715085)) (node (lf 26941055082509) (lf 1026907583170478110) (lf 26941055082509) (lf 26941055082509)) (node (lf 15638012103) (lf 9298140914424935563348) (lf 15638012103) (lf 15638012103)) (node (lf 130307766132933) (lf 7674701295563557027852) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 3825475609) (lf 3441003) (lf 7969930291925018607676) (lf 3825475609)) (node (lf 3691405331) (lf 9298113870836938735660) (lf 3691405331) (lf 3691405331)) (node (lf 14027440328) (lf 1022407285298987028) (lf 14027440328) (lf 14027440328)) (node (lf 7315693645) (lf 7231952417295469838350) (lf 7315693645) (lf 7315693645))) (node (node (lf 34636831121435) (lf 1035926877187244037) (lf 34636831121435) (lf 34636831121435)) (node (lf 105015911276699) (lf 7516815414) (lf 105015911276699) (lf 105015911276699)) (node (lf 119311441748119) (lf 1022438072698765348) (lf 119311441748119) (lf 119311441748119)) (node (lf 15571026104) (lf 8117261029244364079126) (lf 15571026104) (lf 15571026104))))) (node (node (node (node (lf 1138823) (lf 2089087) (lf 7674593214670058078230) (lf 1138823)) (node (lf 105014166282395) (lf 1144016568860000314) (lf 105014166282395) (lf 105014166282395)) (node (lf 139100906021045) (lf 1026922976333267002) (lf 139100906021045) (lf 139100906021045)) (node (lf 1794139) (lf 1022424879364341808) (lf 1794139) (lf 1794139))) (node (node (lf 13624270987) (lf 3244321) (lf 6493992592248802672672) (lf 13624270987)) (node (lf 10846928731713944436742) (lf 126452897808486) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 97926681115943859833552900) (lf 1144040757645852736) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 140202699514015) (lf 8559928838321111941132) (lf 140202699514015) (lf 140202699514015))) (node (node (lf 14161207443) (lf 3490125) (lf 8560280132286187012132) (lf 14161207443)) (node (lf 130304812884133) (lf 9298140884738121613342) (lf 130304812884133) (lf 130304812884133)) (node (lf 42336231399437) (lf 9298194966416557129828) (lf 42336231399437) (lf 42336231399437)) (node (lf 1071983720075411622) (lf 6124994650483552600078) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 10404369013426299748362) (lf 3473789) (lf 8560289163674697580624) (lf 10404369013426299748362)) (node (lf 103915996995749) (lf 954862082686713908) (lf 103915996995749) (lf 103915996995749)) (node (lf 14698569923) (lf 1022424877619511318) (lf 14698569923) (lf 14698569923)) (node (lf 2089199) (lf 5903651739295679725588) (lf 2089199) (lf 2089199)))) (node (node (node (lf 1220741) (lf 3162371) (lf 7674701301061115166742) (lf 1220741)) (node (lf 122608365592727) (lf 125351036977157) (lf 122608365592727) (lf 122608365592727)) (node (lf 34638576148511) (lf 8412679170193105797178) (lf 34638576148511) (lf 34638576148511)) (node (lf 9224371956933029675210) (lf 1022424880169648188) (lf 9224371956933029675210) (lf 9224371956933029675210))) (node (node (lf 9961376916589078724614) (lf 3440941) (lf 8191147090228696973344) (lf 9961376916589078724614)) (node (lf 7046832169) (lf 7822194193255813709854) (lf 7046832169) (lf 7046832169)) (node (lf 98531217821732469624815622) (lf 119854284357708) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6241853521) (lf 6125012663782550487052) (lf 6241853521) (lf 6241853521))) (node (node (lf 14295441557) (lf 3539287) (lf 7674701315354766327856) (lf 14295441557)) (node (lf 12819194023) (lf 94562295398444) (lf 12819194023) (lf 12819194023)) (node (lf 100949364644900102929465414) (lf 1022420478901846028) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 893003) (lf 8117261024846317568014) (lf 893003) (lf 893003))) (node (node (lf 10805797005) (lf 86870478815262) (lf 10805797005) (lf 10805797005)) (node (lf 34638307581975) (lf 8412670159695316156468) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311307530437) (lf 1022431474957811738) (lf 119311307530437) (lf 119311307530437)) (node (lf 811091) (lf 8560036929110215540756) (lf 811091) (lf 811091)))) (node (node (node (lf 335897) (lf 3244301) (lf 7231844337501482516506) (lf 335897)) (node (lf 10805829777) (lf 119855827861580) (lf 10805829777) (lf 10805829777)) (node (lf 4362592289) (lf 126450682921024) (lf 4362592289) (lf 4362592289)) (node (lf 139103053766869) (lf 1022435875822960708) (lf 139103053766869) (lf 139103053766869))) (node (node (lf 3288473615) (lf 3227961) (lf 7674728328156437577760) (lf 3288473615)) (node (lf 1417387) (lf 1144001175226859550) (lf 1417387) (lf 1417387)) (node (lf 5436416071) (lf 9371909873022863589454) (lf 5436416071) (lf 5436416071)) (node (lf 1876195) (lf 7231916387398939181068) (lf 1876195) (lf 1876195))) (node (node (lf 7895918115861830975622) (lf 3506533) (lf 7674692312553558081592) (lf 7895918115861830975622)) (node (lf 11216124826914660876304) (lf 1144008871808335916) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 8191291231262545068174) (lf 1022418280012775438) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1958059) (lf 8560027918612425900046) (lf 1958059) (lf 1958059))) (node (node (lf 14832279693) (lf 1035922479140667397) (lf 14832279693) (lf 14832279693)) (node (lf 101716906541208) (lf 963872580610506806) (lf 101716906541208) (lf 101716906541208)) (node (lf 52232775720983) (lf 1022438072430329888) (lf 52232775720983) (lf 52232775720983)) (node (lf 7852433461) (lf 8117504222524730900500) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 1646745) (lf 3162391) (lf 8191147086930162090010) (lf 1646745)) (node (lf 88255274378863047984037892) (lf 1144030862511161428) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13356277955) (lf 981902372551442496) (lf 13356277955) (lf 13356277955)) (node (lf 52232909938767) (lf 1130531063778312272) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 14027071633) (lf 3359043) (lf 7305703376888051138596) (lf 14027071633)) (node (lf 90673421238059478307651620) (lf 1144001175226941470) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14564335817) (lf 9371981933915436531796) (lf 14564335817) (lf 14564335817)) (node (lf 1062977070778040484) (lf 8191237151226128269324) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 14563877015) (lf 3408241) (lf 8191345264005464424508) (lf 14563877015)) (node (lf 12550824099) (lf 981879284283686956) (lf 12550824099) (lf 12550824099)) (node (lf 14027391120) (lf 1022420479438716948) (lf 14027391120) (lf 14027391120)) (node (lf 7315497005) (lf 7674692289463813898254) (lf 7315497005) (lf 7315497005))) (node (node (lf 52229017165847) (lf 102263507337270) (lf 52229017165847) (lf 52229017165847)) (node (lf 9224227824150619963546) (lf 1035944469373550646) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 122609976631495) (lf 1022418281623388198) (lf 122609976631495) (lf 122609976631495)) (node (lf 1007675) (lf 6125039690877872898070) (lf 1007675) (lf 1007675)))))) (node (node (node (node (node (lf 155655) (lf 2072701) (lf 7305631311597431685142) (lf 155655)) (node (lf 52228882915351) (lf 7516635143) (lf 52228882915351) (lf 52228882915351)) (node (lf 35738222026797) (lf 119854284357686) (lf 35738222026797) (lf 35738222026797)) (node (lf 999917878962077846) (lf 1022431475763118118) (lf 999917878962077846) (lf 999917878962077846))) (node (node (lf 1812045835) (lf 3326231) (lf 7674701303260138422298) (lf 1812045835)) (node (lf 125906229436579) (lf 1035947767908483077) (lf 125906229436579) (lf 125906229436579)) (node (lf 14161633475) (lf 1026940568519524416) (lf 14161633475) (lf 14161633475)) (node (lf 69825364451359) (lf 1044959922884509788) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 1812111379) (lf 3260741) (lf 7674701308757696561188) (lf 1812111379)) (node (lf 97318390292621) (lf 1134993975838081054) (lf 97318390292621) (lf 97318390292621)) (node (lf 5167996995) (lf 9371927891819419615318) (lf 5167996995) (lf 5167996995)) (node (lf 61029942616135) (lf 8560226075896518934540) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 14563942553) (lf 3473779) (lf 8117504248913009967172) (lf 14563942553)) (node (lf 33538930286629) (lf 1144008871808729132) (lf 33538930286629) (lf 33538930286629)) (node (lf 6107619411) (lf 1022438071625023508) (lf 6107619411) (lf 6107619411)) (node (lf 1957999) (lf 8117504219226196017166) (lf 1957999) (lf 1957999)))) (node (node (node (lf 1335435) (lf 140204511707358) (lf 7674638250666331865110) (lf 1335435)) (node (lf 105014166282383) (lf 9060319296) (lf 105014166282383) (lf 105014166282383)) (node (lf 139100905971885) (lf 927843783054819386) (lf 139100905971885) (lf 139100905971885)) (node (lf 50033349713947) (lf 1022438073504071728) (lf 50033349713947) (lf 50033349713947))) (node (node (lf 42334217707533) (lf 3178789) (lf 6494001599448057430048) (lf 42334217707533)) (node (lf 15503515811) (lf 138547525812336) (lf 15503515811) (lf 15503515811)) (node (lf 1026930679425286276) (lf 981897974504865868) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1144036915261587614) (lf 7674512144379207122956) (lf 1144036915261587614) (lf 1144036915261587614))) (node (node (lf 46732801122323) (lf 3375445) (lf 8191291208715307974694) (lf 46732801122323)) (node (lf 8707655931444491223180) (lf 1134993975838375966) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344827939109294114947140) (lf 9372081023002843512934) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129454227529) (lf 7674521152677973508110) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 12550627475) (lf 3408255) (lf 12550627475) (lf 12550627475)) (node (lf 101716973625493) (lf 98963563216948) (lf 101716973625493) (lf 101716973625493)) (node (lf 51133264076869) (lf 1022438071759241238) (lf 51133264076869) (lf 51133264076869)) (node (lf 7584161873) (lf 6125039689778361270292) (lf 7584161873) (lf 7584161873)))) (node (node (node (lf 188423) (lf 3416479) (lf 8117450180428713984022) (lf 188423)) (node (lf 8191210140627843104910) (lf 7516717063) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12819325087) (lf 1026922977138868282) (lf 12819325087) (lf 12819325087)) (node (lf 1810525) (lf 1022439173821022268) (lf 1810525) (lf 1810525))) (node (node (lf 10671497359) (lf 3244337) (lf 8117396142730743578656) (lf 10671497359)) (node (lf 15637749927) (lf 810734798640676894) (lf 15637749927) (lf 15637749927)) (node (lf 118211393151171) (lf 1144039658134208588) (lf 118211393151171) (lf 118211393151171)) (node (lf 761889) (lf 6125039685380314759180) (lf 761889) (lf 761889))) (node (node (lf 47830836371475) (lf 3391835) (lf 7674737344151785357360) (lf 47830836371475)) (node (lf 1071953479747289230) (lf 9297996777246626889772) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 122609573945543) (lf 1022435872064864268) (lf 122609573945543) (lf 122609573945543)) (node (lf 811051) (lf 6789122473134578204686) (lf 811051) (lf 811051))) (node (node (lf 14832328853) (lf 86870344990750) (lf 14832328853) (lf 14832328853)) (node (lf 35737953558581) (lf 981883682330198068) (lf 35737953558581) (lf 35737953558581)) (node (lf 119311307415701) (lf 1022408385615937568) (lf 119311307415701) (lf 119311307415701)) (node (lf 2056403) (lf 8117360107336654782484) (lf 2056403) (lf 2056403)))) (node (node (node (lf 1253511) (lf 3211535) (lf 8560009910810986151962) (lf 1253511)) (node (lf 11476967587) (lf 139646903238732) (lf 11476967587) (lf 11476967587)) (node (lf 4362575921) (lf 963883575726948416) (lf 4362575921) (lf 4362575921)) (node (lf 1826911) (lf 1022438074980466758) (lf 1826911) (lf 1826911))) (node (node (lf 3288604689) (lf 3440955) (lf 8560181050895361425440) (lf 3288604689)) (node (lf 1532075) (lf 9297996769550045495326) (lf 1532075) (lf 1532075)) (node (lf 7047028805) (lf 1144027563506401358) (lf 7047028805) (lf 7047028805)) (node (lf 59930430971973) (lf 7231952416195958210572) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 1677910037) (lf 3457383) (lf 7674737348549831868472) (lf 1677910037)) (node (lf 97318323159184) (lf 1135001672419475500) (lf 97318323159184) (lf 97318323159184)) (node (lf 1712209) (lf 1022435872199081998) (lf 1712209) (lf 1712209)) (node (lf 9224444023323630321834) (lf 7231916388498450808846) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 990895282853200020) (lf 1144008872412823596) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 94905178124558541550665754) (lf 116553870213174) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 65427317907479) (lf 1022418281489170468) (lf 65427317907479) (lf 65427317907479)) (node (lf 7986798647) (lf 8560289130689348747284) (lf 7986798647) (lf 7986798647))))) (node (node (node (node (lf 548875) (lf 114852565098911132447113276) (lf 8560009908611962896406) (lf 548875)) (node (lf 52228882882575) (lf 139647037456438) (lf 52228882882575) (lf 52228882882575)) (node (lf 68723570860077) (lf 138546787516470) (lf 68723570860077) (lf 68723570860077)) (node (lf 12691760790363645214744) (lf 1044959919260631078) (lf 12691760790363645214744) (lf 12691760790363645214744))) (node (node (lf 5033385995) (lf 3277083) (lf 7674737332057157451802) (lf 5033385995)) (node (lf 8412490009117514285188) (lf 1135026961925505114) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 55530505150531) (lf 1144034160575987776) (lf 55530505150531) (lf 55530505150531)) (node (lf 122610245099679) (lf 5903597691702104670220) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 82814444134824463330082835) (lf 3227975) (lf 8117459195324550135844) (lf 82814444134824463330082835)) (node (lf 103915728511141) (lf 9298086841542593069086) (lf 103915728511141) (lf 103915728511141)) (node (lf 6107521035) (lf 1144031961552912470) (lf 6107521035) (lf 6107521035)) (node (lf 57731273252903) (lf 5903624714399380570126) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 50031738740763) (lf 3449251) (lf 8117504250012521594950) (lf 50031738740763)) (node (lf 93089501971846011145191444) (lf 837768491032854580) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14430150867) (lf 1022405086409916438) (lf 14430150867) (lf 14430150867)) (node (lf 8523735143) (lf 5903633724897170210836) (lf 8523735143) (lf 8523735143)))) (node (node (node (lf 1597603) (lf 1040509) (lf 8560081966206000955414) (lf 1597603)) (node (lf 105014032031895) (lf 116557158711360) (lf 105014032031895) (lf 105014032031895)) (node (lf 1564735) (lf 8412643141396086767674) (lf 1564735) (lf 1564735)) (node (lf 104576584816600607743361050) (lf 1022420481854636088) (lf 104576584816600607743361050) (lf 104576584816600607743361050))) (node (node (lf 9887797121270329483268) (lf 3309861) (lf 6789194540624220913696) (lf 9887797121270329483268)) (node (lf 3288670247) (lf 1144052852273938439) (lf 3288670247) (lf 3288670247)) (node (lf 1630279) (lf 963886874261880908) (lf 1630279) (lf 1630279)) (node (lf 6376103969) (lf 6789077436038792790028) (lf 6376103969) (lf 6376103969))) (node (node (lf 83418980840614172431630340) (lf 3490133) (lf 7231970450385677025328) (lf 83418980840614172431630340)) (node (lf 12819243179) (lf 810742495222071340) (lf 12819243179) (lf 12819243179)) (node (lf 100344827939107644646129676) (lf 1022399588180606988) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 128108608659625) (lf 5903651735997144842254) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 14698373275) (lf 126452897726469) (lf 14698373275) (lf 14698373275)) (node (lf 828761849185206420) (lf 981883680853688372) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 64327135043605) (lf 1022407285701640218) (lf 64327135043605) (lf 64327135043605)) (node (lf 111225344864161882050265136) (lf 7305631310497920057364) (lf 111225344864161882050265136) (lf 111225344864161882050265136)))) (node (node (node (lf 1237127) (lf 3211529) (lf 8117504223624242528278) (lf 1237127)) (node (lf 2214846489) (lf 138547525812288) (lf 2214846489) (lf 2214846489)) (node (lf 139650796044446) (lf 1144016568390123578) (lf 139650796044446) (lf 139650796044446)) (node (lf 51133398294605) (lf 1022431477373730878) (lf 51133398294605) (lf 51133398294605))) (node (node (lf 113810124955787) (lf 3473717) (lf 8117414157129253093408) (lf 113810124955787)) (node (lf 12416589993) (lf 9297969747952281223198) (lf 12416589993) (lf 12416589993)) (node (lf 7896134315035445444742) (lf 139646433361996) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 663585) (lf 7674566187574735667212) (lf 663585) (lf 663585))) (node (node (lf 84023517546404981246148614) (lf 3539291) (lf 8117504237917893689392) (lf 84023517546404981246148614)) (node (lf 1450033) (lf 954857684640202796) (lf 1450033) (lf 1450033)) (node (lf 131405666967695) (lf 1022398488803180558) (lf 131405666967695) (lf 131405666967695)) (node (lf 1941731) (lf 8117288046444081840142) (lf 1941731) (lf 1941731))) (node (node (lf 10805747853) (lf 810742499852582956) (lf 10805747853) (lf 10805747853)) (node (lf 35737953542169) (lf 1035926877858742324) (lf 35737953542169) (lf 35737953542169)) (node (lf 972894631594852500) (lf 1022420480244023328) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1728691) (lf 7674692292762348781588) (lf 1728691) (lf 1728691)))) (node (node (node (lf 1253509) (lf 3424531) (lf 7674593216869081333786) (lf 1253509)) (node (lf 8338730055520019054755) (lf 981901276059746388) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4362543137) (lf 1144027563506122816) (lf 4362543137) (lf 4362543137)) (node (lf 6376087583) (lf 1022435876628267088) (lf 6376087583) (lf 6376087583))) (node (node (lf 10805715087) (lf 3244349) (lf 8560226086891635212320) (lf 10805715087)) (node (lf 1417261) (lf 954849988058808350) (lf 1417261) (lf 1417261)) (node (lf 13490512069) (lf 9298122900026426048596) (lf 13490512069) (lf 13490512069)) (node (lf 107598678076773038304280612) (lf 8560117989505461846028) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 2214797333) (lf 3309929) (lf 8191327247407931654200) (lf 2214797333)) (node (lf 3557187603) (lf 7896161321232462676012) (lf 3557187603) (lf 3557187603)) (node (lf 62127843418185) (lf 1022399588717477908) (lf 62127843418185) (lf 62127843418185)) (node (lf 7584194637) (lf 8117360104038119899150) (lf 7584194637) (lf 7584194637))) (node (node (lf 1302559) (lf 98965106720820) (lf 1302559) (lf 1302559)) (node (lf 105016045559987) (lf 138546787123254) (lf 105016045559987) (lf 105016045559987)) (node (lf 103367511432038389123694614) (lf 1022425978070679588) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1900728) (lf 7231817313704694988822) (lf 1900728) (lf 1900728))))) (node (node (node (node (lf 1138821) (lf 139104999932092) (lf 8117306065240637866006) (lf 1138821)) (node (lf 86441664369572614550765582) (lf 102263641997370) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 68723570810925) (lf 954865381221597242) (lf 68723570810925) (lf 68723570810925)) (node (lf 14564368585) (lf 846773495223779376) (lf 14564368585) (lf 14564368585))) (node (node (lf 13624254603) (lf 3522847) (lf 8560226083593100328986) (lf 13624254603)) (node (lf 1368103) (lf 1035953267681312868) (lf 1368103) (lf 1368103)) (node (lf 55531042086981) (lf 1144039658134208576) (lf 55531042086981) (lf 55531042086981)) (node (lf 140202699579599) (lf 6936615359831718608908) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 14161191059) (lf 3375437) (lf 8117540260117842952228) (lf 14161191059)) (node (lf 130304812916909) (lf 963857189192777758) (lf 130304812916909) (lf 130304812916909)) (node (lf 14698504387) (lf 1135026961187209306) (lf 14698504387) (lf 14698504387)) (node (lf 1071984270166999238) (lf 8559955861018387841038) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 10404368998033136959498) (lf 3391869) (lf 8191327260602071187536) (lf 10404368998033136959498)) (node (lf 103916265447603) (lf 9371783757939645825076) (lf 103916265447603) (lf 103916265447603)) (node (lf 14698602707) (lf 1022418280549646358) (lf 14698602707) (lf 14698602707)) (node (lf 16040911055) (lf 7674521155976508391444) (lf 16040911055) (lf 16040911055)))) (node (node (node (lf 303109) (lf 8389533761) (lf 7674692293861860409366) (lf 303109)) (node (lf 122608365592731) (lf 117656804573248) (lf 122608365592731) (lf 122608365592731)) (node (lf 35738356211743) (lf 8412670162993851039802) (lf 35738356211743) (lf 35738356211743)) (node (lf 122610379350171) (lf 1022438074040942648) (lf 122610379350171) (lf 122610379350171))) (node (node (lf 774698310208405636) (lf 3260711) (lf 7674638256163890004000) (lf 774698310208405636)) (node (lf 3825541157) (lf 6862963501421172195358) (lf 3825541157) (lf 3825541157)) (node (lf 56630687948871) (lf 1144030862041055308) (lf 56630687948871) (lf 56630687948871)) (node (lf 778321) (lf 8559964867118130970636) (lf 778321) (lf 778321))) (node (node (lf 12147925139) (lf 3424599) (lf 8117414165925346115632) (lf 12147925139)) (node (lf 12819243151) (lf 810742498443296812) (lf 12819243151) (lf 12819243151)) (node (lf 44535523106831) (lf 1022408384273760268) (lf 44535523106831) (lf 44535523106831)) (node (lf 15638241449) (lf 7010456380421731205134) (lf 15638241449) (lf 15638241449))) (node (node (lf 120407194820747) (lf 86870344515614) (lf 120407194820747) (lf 120407194820747)) (node (lf 34638441930775) (lf 927840486801653812) (lf 34638441930775) (lf 34638441930775)) (node (lf 102762974726246480931749908) (lf 1022420479841370138) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 974947) (lf 7231862348601457147924) (lf 974947) (lf 974947)))) (node (node (node (lf 204817) (lf 3326217) (lf 8560289131788860375062) (lf 204817)) (node (lf 4362346513) (lf 139647037456448) (lf 4362346513) (lf 4362346513)) (node (lf 4362592313) (lf 117653516156992) (lf 4362592313) (lf 4362592313)) (node (lf 8389369941) (lf 1044959920871243838) (lf 8389369941) (lf 8389369941))) (node (node (lf 1187857) (lf 3506487) (lf 8117423164328507850784) (lf 1187857)) (node (lf 3959791659) (lf 954849988058726430) (lf 3959791659) (lf 3959791659)) (node (lf 8486466157489704943750) (lf 8412679181188222074958) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 843875) (lf 8560036924712169029644) (lf 843875) (lf 843875))) (node (node (lf 118207768879251) (lf 3375461) (lf 8560280138883256778800) (lf 118207768879251)) (node (lf 62126769446953) (lf 1035922479140831276) (lf 62126769446953) (lf 62126769446953)) (node (lf 122609439662223) (lf 1022407284896333838) (lf 122609439662223) (lf 122609439662223)) (node (lf 1958115) (lf 6936714440123032567822) (lf 1958115) (lf 1958115))) (node (node (lf 14832377997) (lf 837764097616855084) (lf 14832377997) (lf 14832377997)) (node (lf 11511056563710483300376) (lf 9372080995515052818484) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 52232775721043) (lf 1022431475360464928) (lf 52232775721043) (lf 52232775721043)) (node (lf 8389566517) (lf 7674728321559367811092) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 1384593) (lf 3277077) (lf 7231916395095520575514) (lf 1384593)) (node (lf 55528894308389) (lf 116557293158484) (lf 55528894308389) (lf 55528894308389)) (node (lf 4765294659) (lf 116555749425216) (lf 4765294659) (lf 4765294659)) (node (lf 8523604047) (lf 999913473130086480) (lf 8523604047) (lf 8523604047))) (node (node (lf 11879456909) (lf 3350935) (lf 8560289137286418513952) (lf 11879456909)) (node (lf 33538393350157) (lf 1035914782559436830) (lf 33538393350157) (lf 33538393350157)) (node (lf 14027399365) (lf 1026937270790029396) (lf 14027399365) (lf 14027399365)) (node (lf 130307766132901) (lf 8560145011103226118156) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 10268893333) (lf 3457387) (lf 8117504244514963456060) (lf 10268893333)) (node (lf 12550840499) (lf 9371900847131911159852) (lf 12550840499) (lf 12550840499)) (node (lf 114912791167120) (lf 1022408384810631188) (lf 114912791167120) (lf 114912791167120)) (node (lf 7315693613) (lf 7674674275065304383502) (lf 7315693613) (lf 7315693613))) (node (node (lf 52229017165851) (lf 98963563118599) (lf 52229017165851) (lf 52229017165851)) (node (lf 105015911211163) (lf 139646433067062) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610110881991) (lf 1022439172210409508) (lf 122610110881991) (lf 122610110881991)) (node (lf 1024123) (lf 8191048005539336503318) (lf 1024123) (lf 1024123))))) (node (node (node (node (lf 1204359) (lf 8523604031) (lf 6789194535126662774806) (lf 1204359)) (node (lf 122606352326811) (lf 1144016568389681159) (lf 122606352326811) (lf 122606352326811)) (node (lf 12685107373) (lf 1035930175722225722) (lf 12685107373) (lf 12685107373)) (node (lf 52233044189267) (lf 1022425978875985968) (lf 52233044189267) (lf 52233044189267))) (node (node (lf 11476885643) (lf 3277089) (lf 6789140497428692369440) (lf 11476885643)) (node (lf 10847144904496058220550) (lf 1135033558256893957) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 97926681115943860034904068) (lf 138546787516480) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1144036915530088654) (lf 5903624713299868942348) (lf 1144036915530088654) (lf 1144036915530088654))) (node (node (lf 12013756563) (lf 3359055) (lf 6936768496512700645414) (lf 12013756563)) (node (lf 130303739076749) (lf 8486529181489698734110) (lf 130303739076749) (lf 130303739076749)) (node (lf 51132727140421) (lf 1135032458745348196) (lf 51132727140421) (lf 51132727140421)) (node (lf 1908841) (lf 6493929531958414721038) (lf 1908841) (lf 1908841))) (node (node (lf 10671579283) (lf 3506557) (lf 8191345279398627213400) (lf 10671579283)) (node (lf 103915996995733) (lf 963869282075672628) (lf 103915996995733) (lf 103915996995733)) (node (lf 14698569875) (lf 1022425977131155478) (lf 14698569875) (lf 14698569875)) (node (lf 1958095) (lf 6493947549655459119124) (lf 1958095) (lf 1958095)))) (node (node (node (lf 1351813) (lf 3195139) (lf 8117423158830949711894) (lf 1351813)) (node (lf 122608365592719) (lf 126450682822661) (lf 122608365592719) (lf 122608365592719)) (node (lf 69823216705591) (lf 963872582355566650) (lf 69823216705591) (lf 69823216705591)) (node (lf 9224371956933029675162) (lf 1022425979681292348) (lf 9224371956933029675162) (lf 9224371956933029675162))) (node (node (lf 81605370651179753903570950) (lf 3457325) (lf 8560081971703559094304) (lf 81605370651179753903570950)) (node (lf 7046897705) (lf 8043555122140730982430) (lf 7046897705) (lf 7046897705)) (node (lf 98531217821735768226848774) (lf 1135026961187029068) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 761945) (lf 6493947545257412608012) (lf 761945) (lf 761945))) (node (node (lf 14295670933) (lf 3178841) (lf 7305793455477668479024) (lf 14295670933)) (node (lf 12819193999) (lf 94565516623916) (lf 12819193999) (lf 12819193999)) (node (lf 100949364644900102929465358) (lf 1022421578413490188) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 892971) (lf 8191048001141289992206) (lf 892971) (lf 892971))) (node (node (lf 12684894363) (lf 86870344695838) (lf 12684894363) (lf 12684894363)) (node (lf 65425170161703) (lf 954862084565925940) (lf 65425170161703) (lf 65425170161703)) (node (lf 119311307530389) (lf 1022438072027676698) (lf 119311307530389) (lf 119311307530389)) (node (lf 811059) (lf 6789194534027151147028) (lf 811059) (lf 811059)))) (node (node (node (lf 598041) (lf 3260685) (lf 7674566195271317061658) (lf 598041)) (node (lf 88521290481808) (lf 126450682920965) (lf 88521290481808) (lf 88521290481808)) (node (lf 35738222010417) (lf 7516815424) (lf 35738222010417) (lf 35738222010417)) (node (lf 14832853205) (lf 1022438074846249028) (lf 14832853205) (lf 14832853205))) (node (node (lf 5435957263) (lf 3277113) (lf 8560172043696106668064) (lf 5435957263)) (node (lf 11611234467) (lf 837756396404949022) (lf 11611234467) (lf 11611234467)) (node (lf 5973286983) (lf 981897975981359182) (lf 5973286983) (lf 5973286983)) (node (lf 1892579) (lf 7305703363693911605260) (lf 1892579) (lf 1892579))) (node (node (lf 963853893275631750) (lf 3539301) (lf 7674701319752812838968) (lf 963853893275631750)) (node (lf 11216124835161333628944) (lf 954857684640301100) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 8781587041621250719886) (lf 1022420479036063758) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1859787) (lf 7305658328797149446158) (lf 1859787) (lf 1859787))) (node (node (lf 14832607381) (lf 1135001673023848492) (lf 14832607381) (lf 14832607381)) (node (lf 1531963) (lf 1026922976333217846) (lf 1531963) (lf 1531963)) (node (lf 48934106488855) (lf 1022439171941974048) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523800679) (lf 8191291198819703324692) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1646761) (lf 3211543) (lf 8560081968405024210970) (lf 1646761)) (node (lf 88255274414891845003001860) (lf 1144030862041055239) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13624713411) (lf 1026938369496236096) (lf 13624713411) (lf 13624713411)) (node (lf 69825364451415) (lf 1022438076188426328) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 14027202705) (lf 3424579) (lf 7674638258362913259556) (lf 14027202705)) (node (lf 90673421238059478307651596) (lf 927828389892030494) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15638077641) (lf 1135023662652325972) (lf 15638077641) (lf 15638077641)) (node (lf 1044961022799544484) (lf 8560172032700990390284) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 10805780629) (lf 3482023) (lf 8560226103384309628990) (lf 10805780629)) (node (lf 12550824083) (lf 9298140892434703007788) (lf 12550824083) (lf 12550824083)) (node (lf 1728595) (lf 1022424877485293588) (lf 1728595) (lf 1728595)) (node (lf 16980484325) (lf 8117414147233648443406) (lf 16980484325) (lf 16980484325))) (node (node (lf 34636831121423) (lf 8926003254) (lf 34636831121423) (lf 34636831121423)) (node (lf 9224218816401005428890) (lf 116555749425206) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 122609976533143) (lf 1022420480646676518) (lf 122609976533143) (lf 122609976533143)) (node (lf 2072827) (lf 6493974572352735019030) (lf 2072827) (lf 2072827)))))) (node (node (node (node (node (lf 548871) (lf 8389566557) (lf 7674566193072293806102) (lf 548871)) (node (lf 34636696870927) (lf 9060614198) (lf 34636696870927) (lf 34636696870927)) (node (lf 68723839311931) (lf 1035953265466703926) (lf 68723839311931) (lf 68723839311931)) (node (lf 999917328870719638) (lf 1022435873809694758) (lf 999917328870719638) (lf 999917328870719638))) (node (node (lf 2885787659) (lf 3162395) (lf 8117423161029972967450) (lf 2885787659)) (node (lf 99517413531813) (lf 1035947770123173978) (lf 99517413531813) (lf 99517413531813)) (node (lf 8338874188302428700867) (lf 1035947767908483136) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 52232641437727) (lf 1044959923018727518) (lf 52232641437727) (lf 52232641437727))) (node (node (lf 5570207763) (lf 3342661) (lf 8117423166527531106340) (lf 5570207763)) (node (lf 103915460059301) (lf 1144001175227039774) (lf 103915460059301) (lf 103915460059301)) (node (lf 6107537483) (lf 8486529212276024311894) (lf 6107537483) (lf 6107537483)) (node (lf 61029942616103) (lf 8191345237617185357836) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 14564139161) (lf 3506547) (lf 8191291225207982391364) (lf 14564139161)) (node (lf 33538930286613) (lf 9372080991117006307372) (lf 33538930286613) (lf 33538930286613)) (node (lf 5839151171) (lf 1022439171136667668) (lf 5839151171) (lf 5839151171)) (node (lf 7584211047) (lf 8191291195521168441358) (lf 7584211047) (lf 7584211047)))) (node (node (node (lf 1597579) (lf 140204511707326) (lf 7969786155846221561878) (lf 1597579)) (node (lf 122606352326799) (lf 113254932676613) (lf 122606352326799) (lf 122606352326799)) (node (lf 16980091061) (lf 102262098198586) (lf 16980091061) (lf 16980091061)) (node (lf 104576584825608357357961290) (lf 1130524464560963632) (lf 104576584825608357357961290) (lf 104576584825608357357961290))) (node (node (lf 9887652990688889487364) (lf 3195173) (lf 7231871362397781671968) (lf 9887652990688889487364)) (node (lf 1035920284480454790) (lf 139646903238768) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8412670170696942895236) (lf 113257214492748) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6376104025) (lf 8559955859918876213260) (lf 6376104025) (lf 6376104025))) (node (node (lf 46732801155093) (lf 3391829) (lf 6936804530807277813808) (lf 46732801155093)) (node (lf 8707709976289488486540) (lf 1144001175227334686) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100344237589254090412032012) (lf 1144052852273938544) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13282160193960348811304) (lf 8117243010447808053262) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 14698111123) (lf 3441023) (lf 14698111123) (lf 14698111123)) (node (lf 103915996881045) (lf 1135006070465888308) (lf 103915996881045) (lf 103915996881045)) (node (lf 51133264076821) (lf 1022439171270885398) (lf 51133264076821) (lf 51133264076821)) (node (lf 7584161841) (lf 6493974571253223391252) (lf 7584161841) (lf 7584161841)))) (node (node (node (lf 319495) (lf 3514795) (lf 7674737329858134196246) (lf 319495)) (node (lf 8191210140627843072142) (lf 9060614208) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 17114325179) (lf 9371972912422530613306) (lf 17114325179) (lf 17114325179)) (node (lf 6241869909) (lf 1044959920737026108) (lf 6241869909) (lf 6241869909))) (node (node (lf 113810124972175) (lf 3309873) (lf 7231970441589584003104) (lf 113810124972175)) (node (lf 11879653541) (lf 810734799445983262) (lf 11879653541) (lf 11879653541)) (node (lf 127007486173379) (lf 126451354222668) (lf 127007486173379) (lf 127007486173379)) (node (lf 729169) (lf 6493974566855176880140) (lf 729169) (lf 729169))) (node (node (lf 47832447049751) (lf 3440987) (lf 8117459201921619902512) (lf 47832447049751)) (node (lf 1071961176731369614) (lf 9371783753541599313964) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 131405666967751) (lf 1022438071088152588) (lf 131405666967751) (lf 131405666967751)) (node (lf 614443) (lf 7010483402019495477262) (lf 614443) (lf 614443))) (node (node (lf 12684845197) (lf 86870479208478) (lf 12684845197) (lf 12684845197)) (node (lf 31339772813353) (lf 8486529193584326639668) (lf 31339772813353) (lf 31339772813353)) (node (lf 121510330671253) (lf 1022413883174158368) (lf 121510330671253) (lf 121510330671253)) (node (lf 2056371) (lf 8191147083631627206676) (lf 2056371) (lf 2056371)))) (node (node (node (lf 1384583) (lf 3244303) (lf 6493992588950267789338) (lf 1384583)) (node (lf 12013838499) (lf 139646433067015) (lf 12013838499) (lf 12013838499)) (node (lf 4362575905) (lf 981897974504865856) (lf 4362575905) (lf 4362575905)) (node (lf 6376087639) (lf 1022439174492110918) (lf 6376087639) (lf 6376087639))) (node (node (lf 5436088337) (lf 3473723) (lf 7969930276531855818784) (lf 5436088337)) (node (lf 1400971) (lf 9371783745845017919518) (lf 1400971) (lf 1400971)) (node (lf 5973352521) (lf 8043744303011894837332) (lf 5973352521) (lf 5973352521)) (node (lf 59930430971941) (lf 7305739392490930634764) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 2214797335) (lf 3506535) (lf 8560181064089500958776) (lf 2214797335)) (node (lf 1466419) (lf 1144008871808434220) (lf 1466419) (lf 1466419)) (node (lf 5436465229) (lf 1022438071222370318) (lf 5436465229) (lf 5436465229)) (node (lf 1941613) (lf 7305703364793423233038) (lf 1941613) (lf 1941613))) (node (node (lf 990895282853200012) (lf 98964972421172) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 94905178124558541550600218) (lf 117653516058678) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 103367511432038939215151174) (lf 1022420480512458788) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986667575) (lf 5903651740395191353366) (lf 7986667575) (lf 7986667575))))) (node (node (node (node (lf 286739) (lf 139104127525053) (lf 6493992586751244533782) (lf 286739)) (node (lf 52231030431767) (lf 102263507386426) (lf 52231030431767) (lf 52231030431767)) (node (lf 35738221977645) (lf 139646433361974) (lf 35738221977645) (lf 35738221977645)) (node (lf 14564384981) (lf 1022418282294476848) (lf 14564384981) (lf 14564384981))) (node (node (lf 9597722763) (lf 3293467) (lf 7969930273233320935450) (lf 9597722763)) (node (lf 8412526037914533249156) (lf 1144034161046044762) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 55531042021443) (lf 1035953265466703936) (lf 55531042021443) (lf 55531042021443)) (node (lf 140202699612367) (lf 6051171644292049518604) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 10134659219) (lf 3260743) (lf 8117504231320823922724) (lf 10134659219)) (node (lf 97318390243469) (lf 954849989938020382) (lf 97318390243469) (lf 97318390243469)) (node (lf 13893198019) (lf 8486529214475047567450) (lf 13893198019) (lf 13893198019)) (node (lf 108203214782563847118798918) (lf 6493920524759159963662) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 50031738707987) (lf 3187075) (lf 8191291226307494019142) (lf 50031738707987)) (node (lf 93091568025198314593337380) (lf 7822257255745224917044) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14698586323) (lf 1022407285433204758) (lf 14698586323) (lf 14698586323)) (node (lf 7449927759) (lf 6493929535256949604372) (lf 7449927759) (lf 7449927759)))) (node (node (node (lf 7158066364012550996100) (lf 1040497) (lf 6936804516513626652694) (lf 7158066364012550996100)) (node (lf 122606218076311) (lf 116557292929088) (lf 122606218076311) (lf 122606218076311)) (node (lf 35738356244535) (lf 927843785336537146) (lf 35738356244535) (lf 35738356244535)) (node (lf 104576584825607806998102042) (lf 1022421581366280248) (lf 104576584825607806998102042) (lf 104576584825607806998102042))) (node (node (lf 9731940491) (lf 3162407) (lf 6936768493214165762080) (lf 9731940491)) (node (lf 3825541159) (lf 1144052852877934716) (lf 3825541159) (lf 3825541159)) (node (lf 47834058006599) (lf 981901273039798348) (lf 47834058006599) (lf 47834058006599)) (node (lf 6376071249) (lf 7305586270103599759372) (lf 6376071249) (lf 6376071249))) (node (node (lf 10182981059645083369476) (lf 3539285) (lf 7305757426680649449520) (lf 10182981059645083369476)) (node (lf 11879669903) (lf 810742496027377708) (lf 11879669903) (lf 11879669903)) (node (lf 100344827939109294114897932) (lf 1022401787203895308) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15638257865) (lf 6125012664882062114830) (lf 15638257865) (lf 15638257865))) (node (node (lf 102815008776339) (lf 774706006252159006) (lf 102815008776339) (lf 102815008776339)) (node (lf 846776247694688404) (lf 98963563315252) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 102762974726248130400632900) (lf 1022408385213284378) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 974965) (lf 7674566191972782178324) (lf 974965) (lf 974965)))) (node (node (node (lf 1368199) (lf 3227913) (lf 8191291199919214952470) (lf 1368199)) (node (lf 35736342749201) (lf 139646432968709) (lf 35736342749201) (lf 35736342749201)) (node (lf 35738356260897) (lf 9372080998813587701818) (lf 35738356260897) (lf 35738356260897)) (node (lf 68725718605909) (lf 1022435875420307518) (lf 68725718605909) (lf 68725718605909))) (node (node (lf 13892706443) (lf 3522869) (lf 8191201133424225517600) (lf 13892706443)) (node (lf 15637815465) (lf 9371756724247253647390) (lf 15637815465) (lf 15637815465)) (node (lf 8486430125394151096454) (lf 1144052852273938508) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 12986931216839938277408) (lf 7969714092754625363980) (lf 12986931216839938277408) (lf 12986931216839938277408))) (node (node (lf 84023517546408279848181766) (lf 3318163) (lf 8191291214212866113584) (lf 84023517546408279848181766)) (node (lf 62125695672361) (lf 963864884029161516) (lf 62125695672361) (lf 62125695672361)) (node (lf 122609439695047) (lf 1022399588314824718) (lf 122609439695047) (lf 122609439695047)) (node (lf 2056429) (lf 8191075022739054264334) (lf 2056429) (lf 2056429))) (node (node (lf 12684894357) (lf 810742494416699399) (lf 12684894357) (lf 12684894357)) (node (lf 94298575369917379513745432) (lf 9371981916323250487348) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 990909030104334484) (lf 1022421579755667488) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 137454121795762) (lf 8560136008302017871892) (lf 137454121795762) (lf 137454121795762)))) (node (node (node (lf 1384581) (lf 3178773) (lf 6789194537325686030362) (lf 1384581)) (node (lf 1351717) (lf 1026937272333533268) (lf 1351717) (lf 1351717)) (node (lf 4362477601) (lf 963886874261880896) (lf 4362477601) (lf 4362477601)) (node (lf 6376054863) (lf 990906273875329104) (lf 6376054863) (lf 6376054863))) (node (node (lf 11879456911) (lf 3277117) (lf 8117540257918819696672) (lf 11879456911)) (node (lf 24741897609229) (lf 963857187447767070) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027399367) (lf 8412697198885266473044) (lf 14027399367) (lf 14027399367)) (node (lf 107598382910851810972958756) (lf 7231970430594467725324) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 3825410069) (lf 3359083) (lf 8560280143281303289912) (lf 3825410069)) (node (lf 3959873587) (lf 8043735273822407524396) (lf 3959873587) (lf 3959873587)) (node (lf 7583965261) (lf 1022401787740766228) (lf 7583965261) (lf 7583965261)) (node (lf 7584194605) (lf 8560081961807954444302) (lf 7584194605) (lf 7584194605))) (node (node (lf 18144022454295) (lf 954862086109429812) (lf 18144022454295) (lf 18144022454295)) (node (lf 105016045559963) (lf 139646432968758) (lf 105016045559963) (lf 105016045559963)) (node (lf 122610110882003) (lf 1022431475628900388) (lf 122610110882003) (lf 122610110882003)) (node (lf 1769656) (lf 7305604289999667413014) (lf 1769656) (lf 1769656))))) (node (node (node (node (lf 1204357) (lf 1139548160517701820) (lf 8560027923010472411158) (lf 1204357)) (node (lf 88521357615255) (lf 1135009369605242938) (lf 88521357615255) (lf 88521357615255)) (node (lf 11658900736126696718380) (lf 963872580610555962) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 14564368537) (lf 1130506872374657072) (lf 14564368537) (lf 14564368537))) (node (node (lf 10403045515) (lf 3178785) (lf 8560289133987883630618) (lf 10403045515)) (node (lf 56627600613411) (lf 125353386180708) (lf 56627600613411) (lf 56627600613411)) (node (lf 97926090784102505085681668) (lf 126451354222656) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 122609976598687) (lf 7305550241306580729868) (lf 122609976598687) (lf 122609976598687))) (node (node (lf 10403111059) (lf 3440973) (lf 8191327236412815376420) (lf 10403111059)) (node (lf 130304007577741) (lf 8412697169198452523038) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698504331) (lf 1144034160576168026) (lf 14698504331) (lf 14698504331)) (node (lf 1071984270166999206) (lf 5682272792713718054926) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 10404369013426501148690) (lf 3416479) (lf 8191345275000580702288) (lf 10404369013426501148690)) (node (lf 101716973740197) (lf 98961147297844) (lf 101716973740197) (lf 101716973740197)) (node (lf 14430134467) (lf 1022420479572934678) (lf 14430134467) (lf 14430134467)) (node (lf 1958119) (lf 7969669061156398088212) (lf 1958119) (lf 1958119)))) (node (node (node (lf 565253) (lf 1024065) (lf 8117414151631694954518) (lf 565253)) (node (lf 105014031999119) (lf 119852807749637) (lf 105014031999119) (lf 105014031999119)) (node (lf 69823350956087) (lf 954865383100809274) (lf 69823350956087) (lf 69823350956087)) (node (lf 122610245066907) (lf 1044959920468590648) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 1171471) (lf 3309863) (lf 7969786161343779700768) (lf 1171471)) (node (lf 7046766629) (lf 774706001621647390) (lf 7046766629) (lf 7046766629)) (node (lf 98530627489893313900199942) (lf 117655261069388) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6376005665) (lf 5903651734897633214476) (lf 6376005665) (lf 6376005665))) (node (node (lf 14295408787) (lf 3473751) (lf 8191201142220318539824) (lf 14295408787)) (node (lf 16040583345) (lf 9297969755648862617644) (lf 16040583345) (lf 16040583345)) (node (lf 52232238784527) (lf 1022413881831981068) (lf 52232238784527) (lf 52232238784527)) (node (lf 1049465172316979368) (lf 7231817309306648477710) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 8043618172539877081226) (lf 837756401035460638) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 65425170178103) (lf 9298086853637220974644) (lf 65425170178103) (lf 65425170178103)) (node (lf 102762974726248130400518164) (lf 1022424877887946778) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 974931) (lf 7674584206371291693076) (lf 974931) (lf 974931)))) (node (node (node (lf 335889) (lf 3178765) (lf 6493974574551758274586) (lf 335889)) (node (lf 10625612834976808763408) (lf 116557292929100) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 35738356162593) (lf 119852807848000) (lf 35738356162593) (lf 35738356162593)) (node (lf 8389369933) (lf 1022425980218163268) (lf 8389369933) (lf 8389369933))) (node (node (lf 1140973581) (lf 3522871) (lf 8560145022098342395936) (lf 1140973581)) (node (lf 3959775267) (lf 1026907583170396190) (lf 3959775267) (lf 3959775267)) (node (lf 1646665) (lf 963883577471844430) (lf 1646665) (lf 1646665)) (node (lf 811075) (lf 6789194529629104635916) (lf 811075) (lf 811075))) (node (node (lf 118208171532435) (lf 3424613) (lf 8560289146082511536176) (lf 118208171532435)) (node (lf 62126769446929) (lf 94565516705836) (lf 62126769446929) (lf 62126769446929)) (node (lf 131406606491791) (lf 1022408384407977998) (lf 131406606491791) (lf 131406606491791)) (node (lf 2056431) (lf 7305649321597894688782) (lf 2056431) (lf 2056431))) (node (node (lf 14832607393) (lf 94562295316485) (lf 14832607393) (lf 14832607393)) (node (lf 12416622761) (lf 102258876825654) (lf 12416622761) (lf 12416622761)) (node (lf 52232775721031) (lf 1130517866417356832) (lf 52232775721031) (lf 52232775721031)) (node (lf 7852564565) (lf 7674737328758622568468) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 1646737) (lf 3293461) (lf 7674638252865355120666) (lf 1646737)) (node (lf 55528894341157) (lf 1135023663390621780) (lf 55528894341157) (lf 55528894341157)) (node (lf 5570650179) (lf 1135023662652096576) (lf 5570650179) (lf 5570650179)) (node (lf 6375989279) (lf 1022439175163199568) (lf 6375989279) (lf 6375989279))) (node (node (lf 14026940557) (lf 3375425) (lf 7674593222366639472676) (lf 14026940557)) (node (lf 33538124849165) (lf 86868935311390) (lf 33538124849165) (lf 33538124849165)) (node (lf 14564270277) (lf 9298185950421209350228) (lf 14564270277) (lf 14564270277)) (node (lf 128108474179749) (lf 7305793435686459179020) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 10805780631) (lf 3506539) (lf 8191291220809935880252) (lf 10805780631)) (node (lf 12148170915) (lf 963864885774172204) (lf 12148170915) (lf 12148170915)) (node (lf 14027440272) (lf 1022413882368851988) (lf 14027440272) (lf 14027440272)) (node (lf 8389501005) (lf 8560117990604973473806) (lf 8389501005) (lf 8389501005))) (node (node (lf 18144022421519) (lf 1144013270325116980) (lf 18144022421519) (lf 18144022421519)) (node (lf 9224227824150620029098) (lf 113257214492726) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 122610110881943) (lf 1044959919126413348) (lf 122610110881943) (lf 122610110881943)) (node (lf 1040507) (lf 8559982887014198624278) (lf 1040507) (lf 1040507))))) (node (node (node (node (lf 1335431) (lf 69826975227967) (lf 6936768487716607623190) (lf 1335431)) (node (lf 88521357582479) (lf 1144016568994218042) (lf 88521357582479) (lf 88521357582479)) (node (lf 139100906021037) (lf 102262098100282) (lf 139100906021037) (lf 139100906021037)) (node (lf 52233044189211) (lf 1022431476434206768) (lf 52233044189211) (lf 52233044189211))) (node (node (lf 13624369291) (lf 3359011) (lf 7674584212968361459744) (lf 13624369291)) (node (lf 88859811120682653817520134) (lf 1135033558995271782) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 125908377182403) (lf 139646433361984) (lf 125908377182403) (lf 125908377182403)) (node (lf 1004422578034032798) (lf 6051198665889813790732) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 14161240211) (lf 3440975) (lf 7674674288259443916838) (lf 14161240211)) (node (lf 130304812884109) (lf 1026907583976079390) (lf 130304812884109) (lf 130304812884109)) (node (lf 44535388872717) (lf 1144039658134306916) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129454243941) (lf 7010438366023221690382) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 10671579275) (lf 3539325) (lf 10671579275) (lf 10671579275)) (node (lf 99517816152213) (lf 981883680853590068) (lf 99517816152213) (lf 99517816152213)) (node (lf 8043744303020015894674) (lf 1022431474689376278) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 62129856913489) (lf 7305604288900155785236) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 1613957) (lf 3227907) (lf 7305793441184017317910) (lf 1613957)) (node (lf 7010483411371519295630) (lf 126452897726528) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 69823216705567) (lf 981886980865081402) (lf 69823216705567) (lf 69823216705567)) (node (lf 9224371956933029609626) (lf 1022431477239513148) (lf 9224371956933029609626) (lf 9224371956933029609626))) (node (node (lf 9961593089371192508422) (lf 3522861) (lf 6936804522011184791584) (lf 9961593089371192508422)) (node (lf 11342766245) (lf 774706004842872862) (lf 11342766245) (lf 11342766245)) (node (lf 118211393167559) (lf 1144034160575987788) (lf 118211393167559) (lf 118211393167559)) (node (lf 6241853473) (lf 6789095450437302304780) (lf 6241853473) (lf 6241853473))) (node (node (lf 7822230218758660702340) (lf 3211609) (lf 7674728336952530599984) (lf 7822230218758660702340)) (node (lf 12819161231) (lf 837764092986343468) (lf 12819161231) (lf 12819161231)) (node (lf 100949364644899552838074382) (lf 1022424876948422668) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 909387) (lf 8559982882616152113166) (lf 909387) (lf 909387))) (node (node (lf 14832378011) (lf 963857190602063902) (lf 14832378011) (lf 14832378011)) (node (lf 93696104730989123407855638) (lf 9298113875234985246772) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510330785989) (lf 1022439171539320858) (lf 121510330785989) (lf 121510330785989)) (node (lf 679987) (lf 6936768486617095995412) (lf 679987) (lf 679987)))) (node (node (node (lf 598057) (lf 3293453) (lf 7969714100451206758426) (lf 598057)) (node (lf 2617548835) (lf 9060614220) (lf 2617548835) (lf 2617548835)) (node (lf 35738222010401) (lf 138546787221568) (lf 35738222010401) (lf 35738222010401)) (node (lf 16980353243) (lf 1022439174357893188) (lf 16980353243) (lf 16980353243))) (node (node (lf 2214731789) (lf 3309881) (lf 7674737335355692335136) (lf 2214731789)) (node (lf 12550774955) (lf 837756397210255390) (lf 12550774955) (lf 12550774955)) (node (lf 7047028807) (lf 9371927887421373104206) (lf 7047028807) (lf 7047028807)) (node (lf 1859779) (lf 7674638245168773726220) (lf 1859779) (lf 1859779))) (node (node (lf 963857191877664902) (lf 3359079) (lf 7305793459875714990136) (lf 963857191877664902)) (node (lf 91882494649641645356941328) (lf 981879282807177260) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 8781650092566125297806) (lf 1022424877082640398) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1859755) (lf 6789194530728616263694) (lf 1859755) (lf 1859755))) (node (node (lf 14832607373) (lf 1144008871808172037) (lf 14832607373) (lf 14832607373)) (node (lf 34638710399003) (lf 102262098051126) (lf 34638710399003) (lf 34638710399003)) (node (lf 47834326425623) (lf 1044959918857977888) (lf 47834326425623) (lf 47834326425623)) (node (lf 8523800663) (lf 8560226080294565445652) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 7379454317793767374980) (lf 3227927) (lf 7674674281662374150170) (lf 7379454317793767374980)) (node (lf 88255274414894044227608580) (lf 117656804786262) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 14161584323) (lf 117655261069376) (lf 14161584323) (lf 14161584323)) (node (lf 52232909938719) (lf 1022439175700070488) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 7674638256168252850316) (lf 3178821) (lf 7674674287159932289060) (lf 7674638256168252850316)) (node (lf 90673421238057828838834188) (lf 981871586225782814) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15638143177) (lf 1144030862041284692) (lf 15638143177) (lf 15638143177)) (node (lf 1062975421309026468) (lf 8117459182130410602508) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 12416393365) (lf 3359091) (lf 8117459212916736180292) (lf 12416393365)) (node (lf 837768498751226002) (lf 9371927868729675431980) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 5839167571) (lf 1022425976996937748) (lf 5839167571) (lf 5839167571)) (node (lf 15906676909) (lf 8560136005003482988558) (lf 15906676909) (lf 15906676909))) (node (node (lf 52229017165839) (lf 126450682740741) (lf 52229017165839) (lf 52229017165839)) (node (lf 9224227823600260169882) (lf 1144030862041055286) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 999917878962176198) (lf 1022421580158320678) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 2089211) (lf 6789122477532624715798) (lf 2089211) (lf 2089211)))))))
set_option maxRecDepth 524288 in
private def p37962 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b8a175c75f05d60ba43e791738b2e166401750cba2e6432436390caa2e71b343659172a5c71d7c3ae80a124614b8688e91270772407a85fd2e1217e11ac85752e188da11bc89352df8136034a96ec77504ee0bea96ad2d500a2181296dc6d30daa346a29ec5030ace14f296cc6170fdd1be68df86f8a5af183c3f752d58c0a180424184cea5a7144c06680a0a5a305ec0bc87eea59f1fac3f692cd830e0f6a965c5bf0f9d4b262c787cea0c3326425a8c809f5b3ebc78685351f594026033801f051d3d267a490030402416a7a6d061201208047a652c78c2a1faa7a2cf4308d63d12962c16f24294b0e369895511921bb41c792c18e3a4afe1e187eca57b1f443b886d30fea255446489930de20e4c2d5880ca577233445ec97d11794ae628591b0a56f00ec01e8d7b1bce0e2471652b584ee2782959c3030ec94ac632281e2924325f449052af807600e400b801503d6078431a81b6a55b17c43e752a984ee4aa2955c37f0f9d4aa63ba86d30fb2103c1b483c50dda4a9e1c7895992b225f446652a585aa101492952a392ae263445d51d7a3ae1f02950c38107b54a7e19a8e48a53b0aac7065281a5020182197c32f066a0ffa94dc061250202b2238c389071611c294cc58f0cba173a94bd21d0a49258e4b1898d123d4a5630785fea52725f44ac529188822f5a427c98b109e0182947c4ad0ab949b6030926d04f14a364ab898d13314a2e0bc807ea51317d42fc824690f7263c43d5273830649ca4c0c99713021f02943d285167e102c5965285881a10545c64871932221c2941c061014e4a0642c884c9a0b040c0a54cf38cce19a43358cda99bf34143378cde996733cc3238649196533ce65e865319e549fe0bd8158a4fb0d741e988db118949ee025804f0689234e4c688d2a4f31f644c1c98d13061f02431c98f10c549de3f185e7126e1c3a42cc99110b149d60c2927381f201fa938c4fb0fd549be07d807e99ab061c3f6468190b2264443e467d8cfa1a0466a526d914e2132468c8e311a122a64c588a8a3db1ffc8f6526b81e201fa934c18700fd20663fe86611031499e1f388eb0c5d499607d825d00f615e28d9c41d2365252e3ff879b1295498e3fc836f031a46f431488eb91d623e44a652618ffe1e4c41352458fce4912910c8012441497e3fe86611021497607c825c926b263449a51a38b1e468a491c9531245496e07e807ea4b323e447552258ff610f491252578ff60dbc21d83e2a4ab15dc4c952538ff610bc91252518b0a199c313524f8ff60634336862aa49b03f42bd807d06c9492e21891ae923b268c48e524981de034a923c75d0f921902922c1470781490e25a870ea46713e403f437d9006469c1fe91ab06f60df49194887931e221a920c89d10a3214403051a790061d8c17482eb234d236e4c588da91bf253c46f49958b0a17a24bac9750e9121164228994a47f0b943b2523d81a2157a4a1c9a3128520563308814a477182c2f452398b22164c017523790061124415496f8a26143c01747118daa1c424a5c447104d1eee295921f122a1eec424c84912de1d22423c847129548d64cb8944a467145c28a802ea4631b7c370802ea45f16543468642923325f448c522d8b021934313522b8db61df437d5229900606841ff4971931a258a4b2c9710e9124de4b2897d126d489e3a4894912fa25d2912c36f07c5488e2bf85e6a443196c408521f8c4e14ac90ec943134624528abc7ab0f4a455a90dc9431346264a90cc797054d485e087813ea42b0f4c03088dd10a325e4428521388f6133a908c03d057e098c147520f90e2264444c41998b2a18f20cbc1990012065a906c0df04ad482e08a81130f9d48261ba83f6a40f17bc3e75205807605fc03f51f78e2613cc8fb520384c60a32900c6db0dbe1292872c2c1057e0c8a86cd0d909b6136486d50d9a1be138486c50dda402439426c90dca403137c27290d8a3ff153c24084cca157200c16f8764a133426485582ab2145426615882b7213147f601c831d016947de02791f6a3f7013c161807ea3f31e6c22651f7854e00b426851f58bf61f3a8f9c05109e601fa8f8c72b051d43b63d387ab21d947be1898364a3db200c22651eb8dba47a63ff87cea3cf0ebc1ed51e587420f6a8f1c1cd03a60eba453c991114d477e15f91dea3c3060c12e51df809e098c1534019809e0b0c153801900fd24264c78908a3bb1fd4470862b07ca250c3d9884913262032470c7f511c223a442488471326252c314862b0f621cec40651db8ffa1df440951d989fa01fa39cc739101a264c42488e112fe0f8c3a287c08e731ce439e87c107c6475e4c1898d11c947560398618a3a7246c3a4884712ed47463ce85628aef268c47045738ae601dc2bb51cf8ace140c29551a5a34a190a8dac6d30fb21dd48da51cd86ea0eba8e5c9430b02125442489250b5d472612183350481471e3fe87810852204a8e2cd231062325a8e1c6db0df147063fe8814a37f13dc3f551bd831a0faa8ddc147042146e640085950d12144431d51b79002165434485110c85238e4cb88e2a36b09dc37851b385be0fea4b8c99712e146c63fc85810c9e189a8d7c7f9031a0f9a4d0c9a3134146b609e83aaa35719043e683fca353194c2d751a78c8246962cd859d005d468e32d863aa34319bc28184b50a75467e039807906c9) (ReplayFast.packedGroup 6 0x4c3c4108bf325ee269c3be892918121cdc3f986090c2e2ff42bf8653092a1f5c2d7408b8f3a14c460587e323ca01e45008a050d1e252c96c87ed0fde209c6028bdf17d62ff439b8609085a1614323818d04a6476c3148401128e25344a18935112a49644a885e7132a084c92586cf0966051406e808b017e0b5c98dc83d10c94c6698b8c01251e01cc6058ad917ee134c2bc84b517e61fbc5f58567030a094c86f5317a51e184c3f75315812e034a989c75110214c4616a8d04a61f10e45f5528fa51e46aa986c77d24bd25ce324850712e54c2e2c7863aa61347c497d53078c924b22982c83717d546ae8d58c0f26071e6c412528fa51e4bea980c6eb25ff16bc496895aa5ef197c408528f98164bdc97e8c010fc61a3c6008c050b0a1e7456c91e512962f7c4138beb031a10b41298837181a1fbc304861917e619242838973128e25344a18935112a254410986cf016e159492f85e70ea24a3a97ec69525f54bde97b92fba356303a97bcc0b17ee2b6497b8c010f1e1b543f6871d1312259c4918bf325f3159c4bf52f7a3ca1a2c4a58c0517d62f7c2858253031a4b5c5fe87ef0b02191c304862f1286254497ac6cf0ace2fca979c81308020f928f2c6650cf219dc8f252f192422522976c5850ca24b262838626a5871d64412529b8d2a1a2c5fb926718094a1615c9214a4ef0b1c1495273859e1cda933c58124c7142c31352518b5e24a44a3435f909a231c1af52438c0a17fc2cc8158a45b1254375521f8ee220328f2d1e5181d47c63cc88248ab71d642ad51ef88f613428f2c8250f322fda8dec71d0fd946ae4188bea92d7141c4b551a58fb24b0a3ddc7f90f754686018929a9a0b1fec93349a38ff2487a4cbc2c923e11ce63fa873893230b54976498f8daa49da4c6c43b24c5262e40091a48df31b6c37c49898fc6490a4c3c803235526163fd91bc92ff1e3c8d0497d88264a124bcc80125910cbe401832e92ef01146824975859a49ca4b9c7f924a125b60bc83da92d71fe4916495f859247924abc0f523dd0f9e3fd83e68dd71b4c3754129806604a2387c6d50e1d09ee01a827a84fb00d413e4279806a09e224dc0370935125e01b8496893300dc24c40ab806202aa053c031014d02a601880a8815b00c4056414d808a05320a5c045029505460228150829f01140a74149808a0522096c033025902ee02180ba817f010c05f40bd808602f2061c0430185030602180c0853b011c14e429f808e0a7a14dc047053504c60198130893b00dc24e427f806a09fa150c047054104be019812e825700cc09544b9809212e225dc049097512de02484b6897b012425e4927932e249a450c9a3114121b64d1886c90a7268c42949539346257a498c9a31261004e4bc8012920b25e448248b592f222d2455c979115521764bc885c90d325e4434490f92f2243a41fc98b107d24364c5896a9207262c48148b3931622ca43fc98b10fd21ce4c5887291f3262c48648d791f2235a467c8f9119d22fe47c88be912b23e444a493992a624e2496c9531259246e4a9891a9127254c449494f92fa25d2130c97d04c111e64c6847890ab263442a410d931a0432465c98d119524a64c68928920f26344ab48f591ea241a4a0c8f51281244e47a89129203253c4b648f3929e23ca478c94f11e1231e4a788c6916f253c45b48ad929e22b241ec991107923f64c8890091132644444483b931e20ea457c98f115d1f064c487c091f7261c3e048a3930a1f02450c97f0f811d264bb8748913f25cc3a4447991fa11e2436c8fb08f10986451826090ab22841304853913e0982086c86d0219018642a8060909b214c030484b909a0182420c84b00c1004e42080129087210c009483f907e004a41ec83d00254bbe24a87730fae14b4051832904de1bc24d2c9ab10412516342843f031a0f943df87f707ce1d1c3dc8741104226944cb89450c5d0f8e3fd83e287d71fec1f543e58ff60f921f4c7fb07d120363fa880c90431fdc410462b8ff218aa317c7f90c5d189e3fc86268c531fe4314462d8ff218b2376c6d30dd91bbe36986ee8de31b4c37852df80964b7a93fc04d24fd49260259248a367200c8d95219809e486240ac7fd1029485e01d9216a4270144909522f900248ba0ccc801033148264019208a3ff01448ff5203857e480a8fbc2c523ed47f607b91fc854f013c15344d180a2134226ac05109a9133e02884ce899b014426644d380a2134a414c7ff1051209e3ff8826904b1ffc412482b8ffe20aa146c03d051918fe400863e8c7b200431e43ff90060ffa321c8010c8518ee400863a8c83200432051a39002468a136c6e104d9121e36f84868e371b7438d415b809a056a0aec04d02b90586026816082bf01340af40d38096034a05ac039016904fe01d813e82b301340ac46fb8db61bea37ec6db0df91c6636e87188e2f1b7438b47158dba1c52145c03d05150a4e01e8292851f00f41474291807a0a42252c03f0949128e01f84a2895300fc25444a7807e129a255c03f09550fde40183f687f3200c1fc43fb90060fea1fec80307f91bfe36d86fe902f1ff440b48138ffa204a408c7fd1021402601e9008a48f20049235201807e4802976c40d031a23848d7483b9076004a975c82d181d026e04d8764a5d30184094887110994b9e26886df09061f3a972c7cf0242)) (q (ReplayFast.packedGroup 6 0xb542069256a69f21cc0945241a482095a9a6c84f10cd49161b79244a69724e42f453498e561c5a91dc1470fce15fc91d5347828e1f9c3058994a68b051c3f38994a6870dbc1f2534191c20f9299fc17b02bd4cf644a894c8f83233c3e0533b8e96209a99cc79b104d4cde09e85caa66b16342e5533380e615ea998c3750755259e20e8966a65f0c6c3b2532d85124cae3bf86fea6531e04993c429102d4bee20282d507cd05161ba87ce8117022c0a2931125f54c8e3639321892a149298fc7cf263311fc25153118f262092984c7db1305486e283818d2621247e38e87ea828b022c48f814524364bea982c02506fd486e9828c0d17e61a543478c01180a25cc4a193091812486c33091c1084e10845c5836b17bd486e5f98773102a109c214921aa6131df439588110fd617048e141458116247c97d8bfd260a303433286950d1e300460285850c162fcc4b98947126a05143d787d70bce302425692f38e5646a20a2cbf317fa301498b89a718121cac0a2529b908e18a248fc91f25f546a63cb87149817099c1454bf788f6133248fc91f0d163004045926117ee1b746058c09263210b45f985670a061dcc9218bfd2442196c4bc878123820d9c59e840107da2f7c16a83e30aee109c8d452438ee6182c3eb857f0ca647d624a85af0a4a479648c892a98171cac605918f0fd524e649c88faa31f1e4c27884ff0e29302e3c9872b0fda1c5438b82c3099a120c23d91eb0dfa0e5c9674ad98b1a1722503c4a50b91247e04586a30d3e1e4c48f84c314071cbc38a491f8d461a7c5fb808b24c210b43c987ff180a199436e8ad9123e4c1460687eb0e3a1cac6048a03099217ec8fa836712962f7c0c68c0b17fa191c94d8a07129a1d4492c92f29817129433085c8940f1ffc3328647253625244a6929324b2302c1f582d30ec9280e56c8665180a022c9309305181a247c3f78beb04a61fac3958c090e3a1e4c3ff850b0dba281c501871b12960a9419d8bdf031a263c2be85970b321634317802f17fa129c4a4929318161d944088813013e2fcc0eb849520b5302e3eb9320931f1f3c30181192355247e3c986650c12183c2fa8bfd0e2a191c2c0929b0e56251c60489290fae4c7c2d7453fa44e25ca045c08b123e4c22045c53f180a302c5fb8ad923ca247c0459243180212d44c78c0f105a303497b8bf30ae61d442b391a3231e2ff4278931d8c1646524c7c91f26051c3e24b88f500c114fe6058bf70f1e2b648f29243180212d43f1853f0e1e1c74045898f260a4b1c606931d17f9490e48f808b00f618449919242a64b1df4408532389e61faa990c7670dd64c7e24a8bf28df31ccc37c530f8c2201f403d80770b1a4b1c8f984f9261d247e48f92faa5fb197c8e052f5908e23ea48fd2fd18021994045807d00f601dc56c891f0f321a3c4138c05085a16149828c0d12fe4c745fe8615258e2fcc27e850717d60f6c12e894b17be063497a8401084a341416a8b3ca63b161403e807b0c16191c98e840117d60f6c20d842517be2cf40c682d50c5223ac925531da3b630243eb8bf3262f12544d3497f8fda25c627f87ee923f302c60087e30cca022c36a8bf70f1e12d45f9856712fe247c49a897113121c7496387eb17fa1824911498f98162fdc25a878f01164c5c5fe860b0afe46f44c75319a60a303298bc6150fdd4bf6045930525fa3032987c5cd0c06043c0ac52fd80f601dc03e86110fd613f43f7894b17d60f6c12e8bdf084e4bd640990cb0f02101459e528f822e46ae0bc81588117022c8d5525185a21cda4b3c2df07f9258620c83fc92470b341ed453f8a1616144b08967246a248c49c862f0a7e08042f6522d916e0a6a870c935128d2816158884e842712cc315408b81162b641098a05030e060c03c92fd17d630041298831106e303c606868f180a1fac39b91db0efa2044870930d17f94386305842103962f7c0c6905e940b022c109807315b215e45fb818702fe05e40c1807918160f645f58b8b04a620dc60687eb0e6e476c3be8401102219145028c0109a612d487090de940b28145fe858d0b9a484c3014a059062303c3458c050cca4a6c4a6894b24b22f7c218818d06d60f92109ca0518164bf460087e3260a3034109808b0fd60b4439b91db084e0f6a109cc01260a303430c92fb17e618243328ad90d1e1e6460288270b0a25cc324842d128e25344a18935112a25442f384ad17d6094c367856512962f7c0c68213016e15743a8925e940b1994502869f18162fdc60084b50fc6134c3c7808b0daa4c14606857317e6159c4bf8e63123e247449a897113121c743f586090c32179c910865b12f24c343df87670f0247041ca8c0924372cf420091a99716464613b91a4a1c31b3436390e0940b022c9828c0d140a1fac16887370db6476c3be919125ee30128c8c4010ffa2fdc3328ad90a162fac1ed841b072a10945ef87cf167a10c40c682d50afa3412502ca05180a1a2c97d4a058c1e2ff43048bf70cca2b643239267128625445f5825325e928063b9922c934f1934928896a8967486c406408ba62e2b648f2928f01164c2425947f3892a182c2bf87d7235112ce600807318162fdc2698579096a463c36686c721c606148c8414589121254604877d2385022e605931718021f8c56c91e5251e01e49828c0d2632022c60786a10f1a) (q (ReplayFast.packedGroup 6 0x4ac9fa80bca7ef1bcc25253b181d64ec29fac87310cd4fce37b84a6a7e304743e753ef820604aa9f6c267051d4fae02e805900be09e4456887710be4fa609493e78012029a9f0c05d00b2002c00793e0a7cb174c30c53e388d60f529f0c0a7273204aa9efc26505194f76082812aa7b725dc9ecc87d27af21c409553d58c3e4f229e9c00901514f464568876853f0ee412f829ea78f020c9e353cf90b22192990c1292642052a9e6c379005d4f2e04180bea78f02f49e38864a79304240ca814b10fe222a9e3c85901514f1604280a7032a221c42b53c3811e03ac06953c18a221a4432153bf858e0a3a9dec13d07560ebc9ddc2c905194ee61b483c5071d4ede07c91e0a76b07dc0b393a70212219c43f814aa46700fc91953b38dee12aa5c9cba716b210246104b379726101459b4b45881e100c5a253b1811e02d29d7c5950c014eb62cf87cea75748e42e653a981b6036485a53a7811202f29d2c0e701ba3d0a7dac033006e00d47da53a3855a0a82394c84d12021ca29d0d1730c014e76090802ea3df13b48f7528784be09e2595c30f051925f6943897d080e1044595410d821a197c9ce939f906220b464e539d821a197c4a5938aa737200c1ba83fd0ebe1f3a9c5d395193d4dee1538344a6d715fc2d9535582ee057a086c10d12960c061808c88a68304a4990c87110f93d1e1008f46a61f106c1ba88130ea60ff2767c435268125169b586ce8f730da49ad473f8ace32da2c1c2b710a10c064188d16821b191439f930f0cc24dec987810d0f7206349bf810d0e7e4c3c3dc818d04a6250c4a88949117a24649498c270a0e198461b85810c8a160c3be91db080210a421381d703ba077c5a18b910ef61f6c4a28695187a182c4d386cf0912147c37f91c31d9e09bc3f4830108d63b224a2cc270ae64e5c36785250b523eba3dcc94d24b21cfc330930f021a4c849bf894523b61ee24a2c4010852109c4a293548f73252494987b8a6ff20c46265321821a07b49bf873f0cc24c3c086864527164c829bbc77326ed4e6642e8874a717250c4a8894d24b21cfc330930f021a19140e58429084e075c0ef938b25f64e4459a538b986e309c5c882530b021f6c75b938b0d2a30f430589a70a3e1b3a990c94d24b2252448c929323b6160c97d932110254e461b5840307c94c863c08b7116c62e042c085070fae4c5c990860b0d2a2dda990c7670f022dc45b18b691702159c9904583986e309c62285810b054e2e2b9939720b94dfe21a808aa6a7141c296530f92961cfc086866126a620c4987535392924a4c210866123b61ee641887b8a683051c3f393528b071dcc2c1441f8f02107c409533d831a4d023dfc11702b51cfe0868645267a4dfc9c58c4b031a10c492786290e8e1cfc28587b70f7e16141f58ce31a16496434a89ab1042349a9c5c10d26fe252c4188d26a6d724c44a8533d821a20c499e5353878a0da41df5347886a06349b5533d821a4e549c5810d12964d4c9c8894d0c8a07b40459259112a10d49a3836f26d60fac685874704a6051c99e5347886a4d1c61e5353821a07b434a858d27224d4c0455341880e10c49a05397985e159c6135353886a250c4a8894d24b2252448c8645106e338c62582530a164d4c1b783e508062f4466585670a4a1b3c244860926b14e5641b8d26a723063441b8c4aa6ff20dc086536b880e4daa991c43f183d04369bf810d193e198463a932312d63172991cc750b0219144a4894d123249649c88c1f128a10048ed881319221d9c3eb8c5d0a0e4c8c98b53938d8e14929c8c949252631d42c0842118ba476c4098c910ece160a9c7c609123d4e3613784890dfd4dfe64e810d105a327a9bdd37b186e4dc4658537b8b0225ac9bf8628932b1f6c4ca47b9999a347c3b987b8a6ab31345e98b8506d60b549c04995932a2ef2987ccff12d633328f5c79509961c528e7c2770fb21bb24cac7d717911ee667f8ccd1a3e16042c1c7d7262e1254304891f0dd514f63a383ea82871ee4410410d8c8a252c60f818d26aa26549bd894b183e06341b7843b1292251c4a68919124224d492c898507ca1cf43a0874705b20b5416b810d0cc231a434a930e821b201460f836f148229143228c5d0ace473c29e85250a76035c053885b10be23c43308475107e105c63a8143024a160c08649959296307c0c6864526aa4dec4a58c1f08760dbc0c681ed1292251c4a68921126a225492c89850e821d1c8f58695132947ae634861b0d3e290c3ff938b18ba159c29d84ad23d54e2e30d8662a7131e044095387a676204a9c2c2db064d4e0e06f80aca70306341f4537f831a309a9bec277071d4dee0f6808aa6f31604314533da67a18aa9bbc4950de14dd614483aea6af2ebc2b38bb4a6ab4d5c315869526a90fe620c83f8a6e70dd41759208a3d7163430791eb25ae1f2c4c7499598fe051c3f382110d9626529a3c14704a60842987cc75268e31fa1f8c3f10f9d47ae2c6930f25ae183c3e791eb0fd61b6c92853718a0e493a99ed33d04214dbe462936d91b60f529b5c36f26814da617583fca6cf023c017536585120ec29b1c77709654d860a384b50bd94d7e0ba8158a6bb0a2437d535b8daa1f944c143f986ea0fe29acc13d0b994d5e31586290a0e161465b53558a16141c65353538e761cf421d836f031a0fac475924ea6a3) (ReplayFast.packedGroup 6 0x55ce24b847308ea44bcab8c4f1099955be2988549225e11d42f184b6aadb0b2c8f9552f83da07d40fd952eaad705b40b38fbf203e55a6087815caa5f407ca979070aacf163c31e556590e604c2a00c0492801558e00b801d00fd5586133837eaabf005400d807eaa7b0e5c3e7422f845e54f29f4c85927d1557629180a8aab701cc03a839507b5556602281ef2481555e08d9516aaab13ec07d8574aaa715040da555188fa1292aa7c4fb0af1553627d85450bea1332aa5c5c10945552602484750e1d551e1cb828eaa8b04fc1cc87ceaa8707eca60554188f647bc266953f8f2a1c5a04ac16d27b9024e04980950ec954f62fb952eaa7713ec0bd85f70c3154e637b84a4a7e713e49f943f7857e0fdaa9bc535017954d610080baaa6708049d3541f8066507aa98c03302e2139ca0f44b988ea1c3425c40ab8106147c055552f82f61efa2a6c03901e601fa2a1c5430a9a1d92a96c1090a4602149e4819500aa223442e80a8aa57136423a84b7092e23f448555298f3220aaa93c69523e132ce23f84a8995f549c65986550cae32baa93c64b1965549633181cb23b5548e08295218b565012a8fc5a910de04aaa8ec22f0f7d546e2ee814aaa3304141c48128a9e30abca78551782f617dc0ad52df8aa24b7a93fc11724fd54562aa84cca3ab01dc8ea55138556097c13e55118aaa4c52a87c58d0c1e1732a86c165020608149ed51d981fa4762a85c03709c621422e3c4f50b8e128aa84c0890175541e2148812aa0b541470984691c59541622f84631c1d540e04b9230a9f71d7ca7d550181960282a7fc43b15f535e6a6e8de51c5a0e2c6bc54fd81b2358aa7dc329277e0c9aa7cc7a91ba9439687282a6a9ef147c07180aca9eb0594a79c103029153c61d983cea9df13eca0854dba9b239842708e78a53b536c94e8df6a9db0e2c94354eb90ea04aaa74c03d00720ca2a73c0df29cb021405353bf8db61b849df54e381d2036c6b154e1844e0d2aa6fc38b17752e261dc8b88a9bb53746bd83851ae553761c383891bcd536e15b82b11bc1536627484e51cb149b612f926ca9af037c0738d42a7d321c49f443a5874a524a706c0470086355a1adc7a906b537e66fc8e2b055a38326fcc2bb056237e2a52c4f129495356a6a8e6d0d6639daa6ac6c90d6e39faa69cd7f0bba35b2a68c94f11ce0fa2a67cb9b174212545cb54cd90c602eaa65c89710f60522a64c4db1095524e36d86e12925531e2bb88c89b6736cc6d683891add53162a484cea9871ba46e854c182ce052aa5fc905110152f602480451b3952ee3e486dd0dbe180c3008545099d52e62d58bbaa94f529c36486c31cf9529e73886bf1cd9528ea5194a6a96f1d1c31654b58db61b84165828ea9670b2c19253018ee6125498054ada95a3742a58c54b278552be33385850c5152b63668e58a9571b3473c54a98d9a37baa53cdd50d8e3762480c6db0dba4944939948e909b240442654a58dba1b7c2fa84d0a9471b2c3668e6ca9430ee46c6548b8076522aa4fcdf71b120e2471b549d89ea525aa4dc6db0dba01a40338736a93337943748e30a92f03dc2bd54959cf21eac71541b581ee15d20d8c1b5036248c2a49c2c9051d52466e58dc3071235c2a47d48f1b9611ac6e3548f88da11bc707548d85a20f6aa45c111012248c2a44c6db0dba521e03d80790e6d52164a6925907c9520e27e80fd0af152060d581a7005d51fe3a58753068d51f6134837ea8f71dfc8e1547988f6129aa3bc2c3054d51d638987eaa42f05d490b43f784c60a2a174c37b05d20fdaa39c6ff0596470aa38c4950dd551be1648292a5531c7495453638836204a976d2ed0ca24d8aa36c2770f81262636a8988a8d705dc0ad54698f0a209aa33d0b521a61144861546582f2057aa31c5950bfd5186281853aa79b0b7417093cca8bf03841ac80a710b2230a98fc35105f54b564a788a28f834ee41b487c0a5a31fac39587330fde0b4436d91f125aa4b444b6895f072a4c7c37f545da5262522375c6eb0a4a516e48d895aa8b312ac27c91bea8af0b2c149545589f212aaa29c5910fd6514627c84a48f6706349c847af8f661ebc3d888d3126a0efc2f483c30c121fba9c6c919117a14949c682faa89f09bc37f544d85aa0f8aa25c5150949512637b85cca88f03ec12e544586f204d41d554438b1e197499b535d8efe4d729b9c80326e52dce08d927e96df510c5b7864b16e5510e323865516f951062b9857b01e2158aa1fc201278d4e86014802302aa4e82a1ec05d00be0f44a15812ca877036422f81f104ad50e61c48278a86f057408dc11b02321f3a435c91310d550d62d48103025950ce38d8736a8630ddc1ed542f825250b61e7942b91be21daa02c4d908ea04aca028496a8531c3414e4283804a00b425280b505061dfc37d54278a9215d2a12c0030151508e457829aa84300c40718840a83f4f5c425541d830603b4919541b89fa15eaa0cc3a5027d505e13a8498a82b244c442456182460e242d485cd075a2eea2adc55b0ac10d6e42688c706b5504e24b886191ea2182938c4fd24e1504607e857aa81f0524007829aa81b163c32e81a30c79502e27984d2a8131e6ca03c44b1055501647a8878a80701f403a8578a803137c42753ff856a00d4022816910a14ff60b881030bba05329fdc5bb0f9d4fe60b28103041a)))) (q (q (ReplayFast.packedGroup 6 0x44e415b90f9003a005c01182992472384c70b953c80bf007400b802900460a6491c82a91c26385c09b8fbf00be44bcae6911d055643e4a9e87e928920a3a02fd5b1203e1fa489985dd0fd244cc14c85a100be016c080893e8c1b17743064299ab62407c015893d225e0a641c083792432505c7df83af27e644b49a787e92265505e14c83791c26385c08a87cea69f177402f805b286a16a443c89410c19486649e802924310a6649e82a9005256f449e912f2b62407c02f82a9005200ac7098e170fd244cc2ee934f0dc64bcc153911d055643e49f9912d08ea482c7df85a9093223fc484887b09760a649fe534fab62407c15480290056384c70b828f21f20aac88e82a70e02482c7df95c508ea017c2ee84bb121621c447e9416a4330aa489c82b1223a265e15392190e2924f61548029127a44e415b90f91c26385c90589972b4a56fa4cbcfbf127a44e415b90f92b6e384c70b83812a7a166408f9071132e44cc2788618932f56c480f805b00ae265c03b84ed09de44b4898943510de218c36486af215e44dc12e822703da54247b04997ab62407c02d8057055204040159563099a14c40648f61269e54ca49ed5b1203e017c02d82a9002e00a40158e131c2e13cc3f495cd241644cc88e8fbf055643e49f9912d0b5224f439589972a8e0e04a1a886f10f2218c4a095cb0c1924f689995b1203e017c02d80570046007400b80290056384c70b84cf09a214c42e991730c0218343e78555127a04747b088632b9156de0c381832b6d573638982a6ab9756c480f80570056384c70b85d30bb6133489b85312a2a1f3c7b0811f2b9354cc83855b5830656d2ae3c6c92261505e02f805b286a16a4a0b55c5a25a570e27c84a6ab83155406955bf851651ec14754cba996095aaded139056e0ac487c911d051e56ee97982a6a7af007400b84f524dd24fe30693d7127d56e62e985d702be088c89b55b7a26656d636590aeab6704a4907825687970f2c7b0534fa69e219aad8ce131c2e046aad7c0d31ec156b6153911cab5707dc0f8901f022e41c2ad4c5a10b52569e251912cab4b11ec27684a2ab470614ad1405d80ba1862ad1c0ed2b43089c12e559f8a625552acec4f70c31566e04180891db256660dd9070ab2f1e6c9309477068556460e8959122695656071851f0151564e29080a8ab2307340dc8ed920e2038c290952f810a02a2a96c6bb226950de34a95288a6f136c25b41638d9a42ba02ec163030a54bc8389437203e017429b82012a5a3d82ac7c65d2b1b163c320558b830a54b6076825c8a6f0174a979071286e407c08481632a5a035407d80ed01e644c47b08ed9011255cc05493c710ae14c429b8887226e065430d869eaae7148428f91350b8244b2a96c05d02c654360c2825ca9e7237c441405da86e407ca97907102c607b412d950d226e089c1148f610112017430a912b076a449c1dd911d058604240c285a12a5a064c3f491fb111600ec96788731f7e0e04097405daa5e41c40b1950d226e089c7b0808903da50dc80f81090b424f647df81cd0b86171476c9135225a035c291955d278e216c298887f120655cc02e8148a7b305949ec94f2aa5b44ac1da83bb085e10f4893911d23f600649308a50aa1b058c0f6952f20e250dc80f81090b4254340e881d51f7e3b640b28085025621bc43d888712ee199c0ca550d82c6096c0f6952f20e250dc80f8109030a168489a861f2a5a00e40e68fbf02ca543409585e310de44bc43d888709e253cc0ca80891ec2089489583b50776449c8fd911caa5b54bc83891350c3e50dc80f81090b423b640f480850b8a0654896888b111a148ca96890310ba178caae912f00b2038c06b95732262560e2a48f60a86f058c0c28e131c2e50daab5c0d70a3e14dc9e3552f82c606140dd81bf03723b64a97901f0f7f085c3df552f9f7e44d40c285a1008a040c0b2812b10ea2174a97913101c6148405480831ec2012c07682192ad6544489784db280a507c89682a9007e13dc03f556ba2621aa489b552f9f7e059408191350b4213eca979583225a173c2918591280a44bcaa684cd2ad644daac1c1650b42040c095886f10f625dc07d818509f6560c89b9589843a0972ac3c5310a963d84ac2c08301ae02f2ac1c5e3225e2fdcab5c5310a923d8404180d727f154be0c280fb2a2f07b412e43cb867e44aa0b1d0af079607b4a97913702c63efc2e181372a2e407c0fb8f612ad644c4ac0c4fb2aff152cabec0f10ae955ae361913482c742bc1e5952f226e07b40918163226a07ac0f2822f203e07dc7b093c30a961b0c8984163a15e0f2ca97913703da058c2d085c10cba44b434f957d20e208bcab5901f226207dc2a58f60aafb07b47098e1703de407c0bd95798236056aab5c1c9045e3b6480f851f03ee040ca028f610aaa44ba1e5d0af07961b3489843cba15e55acabc85c31f7e170489685b902c616841e5957d203e0114081812b10e2226412b8e131c2e42fc3f4913909ca507c15482b721f254f4967557d82f605721e5d0af2ad655e42e0912d0b863efc2dc81630b42384c70b802b020204ac437887110f6226412b86b9226e5534897804909b2507c1e594f32ae90f2e1548e131c2e0f2c893818707b655ee1bc87ceaaf3035407391312aef13ec2bd55758236407aab5d1350d8a42ba0b1c1632ad5) (ReplayFast.packedGroup 6 0x3b6406a80ed284221444258f6110c621ec443887510b24eac04182012a664f7409480a92b2a052c0ca867b0fb615fc4d34587810a038c940959486573efc0b28298831313ec0c4419b8a3a4fc2055cfbf003a066c055816d02e242bc195913289c705dc0c192e085f30754a9640ab833602ac87c8fbf00560be42d0942700be040400e832b0fd242fc8938389094304a41ead42b07a90be60cd80ab21f23efc02f8101003a04ac43b88df05f244cc19587e9217e449c23cc38907a90be623c912d033648647df805f02020be4a98949d22610be623c912d0156066c00e80d524661af489a95b505f111e67df80ab020204ac43a819b2432017c00e8e131c2e542c35e913505f2046c80f86cb094242bc0c1854c85f304047df812b10ee237c87c805f224e0e241ea825503aa42ba0cdcfbf1c26385c0cd81652ae9066e76c93ff1f7e040400e80170256066c06a805901be038c06b90af22623d8427e818900fe44cc0bb847905f244ba23cd01f10f2250430642f98046007400b802b0a92133406982272741066e76c93ff02023efc095887510ba21bc443887b243202ac87c803300be008c00e8017005200ac7088e131c2e507c26b9435264e1824a9884e309ba44b489784a3094a48e42e586f30c8a046c3e7901f023a41c4ae68085223a029c12f82f905de004c2828525271a245c47384790b0e16240a5814d24ae066a993cfbf1db24ffca1a92190202017ca0f84d7025621bc43d802b22664c9c89684a32ae61704898818903d54c9e26b8e131c2e1364270912f2262062408d90af203e1fa49935435820204ac43a885d1c26385c054808527554ffe7df802b0b424ffca13d1330b5244b4a0bc4f909454ffe05590f91f7e384c70b957509fe017c0808029028205943f49127071204a443a887711be0f441ea83cb25c242fcae693ff031244bc26d9130865713fc49e432186421d4c19544a189fe44cc0b884f9225a13cc897847509fa44c403b810100461774250890910f614dca8d85310a6a505a9f9c51d1db24fc60ea9134a43300a490c53858092507a90cc049008e44bcae6911c89233d84ae09136815702ac14cd5b1203d02e67098e170f9d02ae7df805f0202005c0158e131c2e05040b280b9225e13cc90c912d0156138c27091332262553489b8189215e0a648f98187270a220c45b84911ec2152426787010e26447497082a0892305942719133002e040401584e12262553489b84f3031242bc14c91f3270a220443480591c26385c24885312a664eae838863d823e4fc2248c4f30ae90a660fd84e1226201640b280f101ee3d8476c80830532219443e80bd0cde550a14cc05910b221c40548491025506260c280fb2ac502ae70b8e13017244bc90c912d09e63efc0b280450066017c00e8029031218f403980d51082213c43d885b0fd24c9c857854d01f603b476c91311ec202ac1768299051518f60b280450066017c00b91f3270a220431e8850a70b06148578187264f13cc0a0810100564c9c89b85f509a254543898f6125c256ac0a45327828207ecaa181490ba647dc970463d830a42bc27994268313385c70980b9225e486489684f31f7e05940a08101002e00a489985a927561b8c37a93f3051650d4aa391f3031204ac43a9385120a06ec0ea849d226a17449938caf0a3a167489886412aa618f2aa3c5a902ca011402f810101aa507aa1ac165008a017c080941f09e6005c06a91f3030642bca13c0e701b244c4a138f60a7e74eac7df8e171c2602e48979219225a0594022803300be008c00b838106f20a24a1a83ab10ea214406a91f3016a060c76c80df215d4eae70b8e13017244bc90c912d1f7e0594022803300be00a4147838106f250d443a88510756005c06a91f300520f64147534f8046007400b802927554866011801d002e00a401593f30dee48e4abd828e81733efc015934f243244cc05c912d2a7313e4a9c544981c644c205cc5dd02ca0114019805f0202008c01484750b525124a1a8381051e1b8c24c88ff11fa242443d80b9109551262ee804500be0404011886f10ea242443d8851017312dca8d80d50a6202e4a0bc1ed2b5d48669a7921900525124a0b43cb8282007400b80d500fe061c0c2912725c242bc1da80d9079551260a080290e560a9c3f492e0a69f137426c9133289244b290ccfbf02ca0114019805f243244cc27f9449225a11d43f491272a8e56dc2f191372b7a018447a934f0dc612642d08619030a42fc90a534f80524d3c14755bd803a005c06a807f030a42bc06f80e701b23b648988f610a9606d2adbd5470fd213fc022805f0202007400b814d1102214406a807f030a42fc5f3554789fe011402f8101003a005c2e9814d1102214406a861300fd4d3e1bc8fbf24324d3c89954bfa82a12eaa24c0290dee505e1478379269f1fa41d5521982ca0404014802b27fa21f44389219225a4fcc37b85a1051e0e040965219a7fa21f44388165243250d43718381051d12860b2810109f2547c896405f9c26385c905805f224e0abc88e82a90052128415352198b5211d49fe94bf0931128602f9127056a43e415e913900520aa4250872b051d24f60c2854c8943017c14cc3790755017e02f87eb0052017c89c82b721f20aa449e828f053256fc250828b0efe0b6c19381870166558a49ec02900be)) (q (ReplayFast.packedGroup 6 0x5c0c084fb00fd06d6278807e83130224a9b40ab8156058e08a8113017105560a5887d10b256420a9c1ed040a080424840ab80be040400e80171f7e02ac89c832b02c644cc27584e302aa054c0bb8189226203ec9eb807f225a13bc2d49385225d0626271815302ee058c8998fbf031216a489681b50092010c8978f6109da03b4ab141b59f7e058c8998189005606d403b95a8836b3efc08084e3022e41c40a98163226606242d4912d0b4e44d419580ab227213ac02f81550066214443a81290702212c42c8841115e16840bb801d002e00a4015807f03aa13b476c912f010a029c17684a9051643e413894292b7644720c4c4e302a605dc0aa80ab2272058c89984eb06563efc02f8101003a005ca0f812b0092010c001800710ea44bc7b0885d120a03b403f84ed225a56549f9849682a7058c89990af2b8e138c08b81e11f7e138c0aa80ab2272058c89984eb0656017c0808023003a005c07b8189225a16a4a0f8049008644bc7b084ef0a9201fc0a980d283133efc02f8101005613d4ad4941f0092010c0da9583225d0556271816322663efc01581550b52169c8969135031242bc0738542831305dc9eb81d50c1905560aa912f01aa138c055913902c644cc275832b1f7e040400e8017031201fc0bb90af01ce036406f893f22623d8476c85d7097e44da0c4c1632266062489880e701c642bc17c8ed8831301ec0aa912f015644e40b1913309d60cac7df8101005213d489684752a3e24240c4867b097506260118fbf0656058c89980ab227213ac271811720e20554897847503123b642eb9137097e3d8406c95b9215d12fe11c94b08313035406f80d727ba42bc7b0886f043e034c48485310a9612dc2eb913682ab035427180230bfa05540ab956309de12fc89880d303111836a248ed88bfb058c899802b0bfa42bc36480d922623d842778549099917f601584e30bfa44dc06a8163226605dcab184ef0d5e44c22fec5fd0335138e055913902c644cc275832b1f7e017c080802b203e0114271912d0b52507c30685d30bb6177489b912f0337066c277913101ce038c06e90af1db23d842aa822727851836275893e89c7407c055913902c644cc275832b1f7e040449c84e3215e384409586c910de44c443d860d12ed38464cb84f52b8d265e01595a89273011402f81010056174c2ed85dd226e44bc276819b0c16507a271c4e3015644e40b1913306563efc89784ed09d6040401595a9127d138e80f8045015644e40b1913309d60cac7df805f020200ac27193fd10fa21ec438812b0b4e44d40ea8ed92842150e89884f52b51138e7df80ab22720cac0b19133203e0114275803300be00a433d85431db2138c7b08939226214d406e84bd1283244c03049398046007400b8029005613d40ea84a32472172a271c029015644e433d901f02c644cc275832b1f7e040449c911d25c2138c1dd912b07b608941c093c3025214c44378909097924e605584ad0052265a2a1c029015644e433d901f02c644cc1958fbf1272150c07180d722623d849eb833f0306179e89583b5224d150e022854309d600cc02f810100462104a0f890910f6169c25e8977226a14c40f685e72b5d24e680f8045015644e40b1913309d60cac7df803300be040497084e327ae0f6c898838101c64ba233dc7010e1a56b22f3c201037e41c22a1c4eb00be0404015807701aa56a4a0f43cb86761d920cdc4cd0a8a5454898818981ba3d820b1c0ab2272066c89884e9031242bc0738163225e13c4304832b1f7e00cc02f802b0796133429885e7203e045c83885431ec2010cad5934d274d179e073912f0066017c080802b1c2a3844022884110a2507c43d887502521f6c35b91372a2a3d84ad5814b029215fc3f385e706d224e21e5c5f50795150e857855507971adc89b419b82c644bc27881890156008c00e8017005655340cd80f10a9201fc26780d302f61e5c38b833f033a090a0cdcfbf031242bc0b1912f005613c419580ab227200cc02f8101003a005c7b080432b5603640cd807f02f6061c80f91270c2e128c89684e524822104428887b10ea05241e281288337385c709811b203e03dc76c808301b256ac015954d226e066c2988572833702f49fc88670b4221fc8ea85d312ed058e0c490af065602ac89c8fbf0066017c080804909be058c89884fb0336407c08b817b20e2558c06a80f12802507c7b088670b4256ac9d385392a7644da0cdc0231f7e06248578163226213ec1958101003a005c0148e131c2e18340cd80d501be0f2c06c807f1db205247b0818710fa449c438812907020e2487c91fd05160c242a1954e833706248578163226218347df80ab2272137c024832b0066017c0cd460d83da008c0fd95ab226e3d842a580f101a5058e0c481628337210443d81010292012402f80ab2272137c1958fbf0066214443a8189215e0404094924107020f14966912683130cac05591391f7e017c00e8017030a062489884e92b62407c022860d225e066c2a6807f1db2035407694211ec2218c29a93ca8337040427b912d1282038c76c819b0cf52506274803300be0404a00941f10b616ac89a81d5037e3b6483880852b2919ee0ea94050b5644d2306d5b1203e01140559139031244c427481850c120cac7df803300be040400e80171c26385c278854d00fe) (q (ReplayFast.packedGroup 6 0x1b6636c885484c31b6413048538db2214a8ecc0f523b14d3e27e93f6827304e49a7528785564a1a9c6c74d29f54e161199510a69b05fca0c49898f1e2622993c0d727952cae1638b2aa5d303749d452e181d24e924bbc16512ed255e16689569183036c1ae94cd11814b36276947897ef13b45fb521389da484a901c03d240549be3ce80d1069549a616a843d07c5495e31e809f036d17f61bc85fc84b3096c12c807ea45b23ac1f45219859a49a28fec4a5004e02d28ecc2c7061e0d92430c0e30a3e127443080aca26f470c146513580ee0d92899c2b10dd2097c13d512f81e2152c895c233262944763ce855c920713e49d94007806e240c4278007092d432e3ad87630ac542ae9f093ea9c2f11bc12b4e1583e25422708c021094933a60c280fb2465265e39586fa928303dc05a4939859e4762468c09f013a1d92396c0fb0af519ee1c495128c1b0cf43b245fd86ee00ba2f3c0fb03d5171e016828c8b4f1ddc28386510a49150e0bb926e87830dbc1e088d107c50516401814488971e6c22588268a6f0ddc1bc896e89c7259c85581a58352069491844918a0614921a4c4ef099d0d061a4875b06810f463be881686131b7c36d84a685f303b498a42bf8b2a1a2c31d429982064f620cdc16527dd058e3748ce881574fec30c405f909e219c05d40198532384c70b8163003101761e894f30291006600c85d3015601f403c805f00ba44ca05cc4cd2a7e134202fc0190ba60114055807d00be00ac30485dd0bb644bc89b84cd0336545429885451ec244c427380b920e204447df8033109e216c43382bf017a020c76c81bb21950afead582f9215d04b6290811f81060c2205cc0190bb644dc2ee912f005602ac03e85d3099a151489884e72a2a3d84298819b008a050402f810104024e9c433887f109e052401a90f905920afc9704019817244cc0b58019023e42bc055807500fa04042488fbf022207440e69071226a3b64042812d02964f24440861f10d244dcac38574825b0804102812d1ec2152c89b4491817244cc0b5810109c604ac437887b0921138e055807d132d124605c913302d6047c85780ab00f201d408095170295092616287ec82ab152430340b98172449c0b4811f215e00640a080ab00f201d403e81010046007400b802904ba067402e81ed20e245cc0a5888110d2055412482270c0e1524aa7424984921a5caaa430981ae02a20aac1ed044a08a47b0913701124f2430f913503aa3b6406b959f017902e608f90af003202ac03a81011c26385c05c912b23c2086c11281ed04523d840aa814b02c705949058fbe82ab02ac03a9071011244dc080887d1102222443481950c3e44d40ea8ed901ae02f4298954e817302ac161911d059243e412f805f077602e40a8d22d110502e6080814d02a205941018fbf022241c200cd131003205940b18fbe8033047c857810100323efc088907101720554096c0ab00ea008c0f682012b5d02e600c8fbf0a6202e4096912c82a70c243b2412d815601f40158137094502e605c80191f7e0444838804500be040401b832b1102052c248814c817300647df811f215e038c0e68ed88033047c85780ab00fa017c080802b003202e407180dd1db23d849e181ed0432089c112814b20e244dc895888310fa220445b8871121e138c88e83bb05420a6c3808011099e44bc29985368173006401980450156017c08080b9025a0b0c15f82c5224e43e489c838909d24ba205cc87d110221c405c412d806601140a080ab00be04040a6812d25c2216c168884f09d244e205cc03300be0cac42880b9225904b600c811f215e02ac03a802312ee07b40698f610402566c83881bb037e3b64ac99134817302ac03e8101005613a426d9139225e0b2c16884cf21f2449c39683892b861684096401980660114055805f020200ac2a188ab003202e4195885110fa44b4274887122720b1416582d1223a43e4893825f071209f409686e30b42570a00cc11f215e038c76c959901c63b642a1890f116a14c400c815289c702ac16182bf224e546487c41538202052c43e8871023e42bc055807d0056138a00cc0dd1ec20164055807500be008c1018153225644bc19f80190a6e4474008829a8a87047c85780ab00fa04040158875110202e40718ed909c7075409591350b4216acad340b9820205344bb8531006602e4248c045015601d402f80230402054c7b0912f09b6250400c42f9837e44d40dd8ed90a42020c0544019828212f43808019223a4b8438682d12271006603c807500fa006419f85e6823f0be405cd071023a047c05c42f982ce04040f794c110fa2204438890f05f23d8424891310a8601642d385310a9615242e39137225e44b425b84e3001a4f5489a45d784be0a6a2e3c54b2ade44da2d3d4030155150e2489131008a059c08081ef2982220417c8f6110fa21c4055805f0a8644b401b885109b244bc2a494028a8702ac03a807d09c644d435691370a9615d2271c0ab00fa00ac2e384a31f7e168404a4491808a059c08081ef29822204055807d00be00ac07386c90d8644cc89a832b2a9644b2195c03709c2214217cc0d9276a14c408081ef2982220443480ab00ea01f401582f9226e124489784cd0bea44cc364832a892301d403e8189065715d489842f9811203640b381ef276a19a49e44271803a) (ReplayFast.packedGroup 6 0x15861e18560ac831dfc211813d265a0a241949375093e02c42fe52a78eea473c13b92a6ac7f1984994563d82da507ab1dc773092158e63a58824a6a34d6c44f47798ef24d42b1bc82523f220a2b1ac571248147968f2852c87d710ec1f556338caa317aa0bc77d282d124624a8490ac6303448e851d38a06474a248c567092158be47283e8a45b0b54916562d82360562a5bc43b296d58aeafe88a2a643040c99056298cd63222b13c66b18cd58963a88816ac47197caee56218cd63452b0fc403071d4d9609e9364ac3b11ec252453d91c648d429e54e184525382b0dc56b199551862b3946096bf192c32b8b5eac331974ab34843806a210ca89453d8a7a18bab0bc4a50b9d58563fd82d50ede253a5d5c56f1755584e27b85ceac2312242e7560dac1a2e9ab07c65d2bb958362118b58a60f19ac98353c98ba64f22b05d325192158262138ba48c7f4c4c31f560785b60d1247dc6d3092a23eaae9d5d32b89581636e956e8a03140444f560386de0faab00c01d2c01552603180b4a96f0dbc3fc818d2a8a5524a5b5255a4aa0f8a9a8c40d26a2495692a880cabf719fcafd523788f644721fdc3fb0eb648dab00c065027d57fe8e195a52351058608d81608d23068c34854638d16518aa5bd4b707d50b96172842103420feaafec7fb05aa54662819518abf710ec1b787fb0b020634aa2862f130b1d1c3a191d71309551621d836f031a55129b9c41b26e557e63ba8748abef4a8c96e55f592b20e4aa63c36b05aa09dc1f494c7072557ce21f93f6a5fb108497e55f1884e205aaf7c65f264957b63fb86d50f1a4b52af5c57712a957a632f95e5884e47028d7c4271025267e0c6864f235e23a492c8847133e5792af3c82710521e6434f55e5901a1ceca2447118f1a1c42af1c769129d57862bb9380abbf07940f58091036d24ee225893aabbb068c34644258f02109440955d38eb2574aaedc693281124eeae691f92b891a4628886910c7d1a363468198877f0efc46b893aabb3197c15f5209a82e4822aebc39b0f9d575631d81cb0c85574e2ca868b0c850afe15f87592b8957462bb93f6a84f05d4a13434181a20d02ac9c4312b25573e423896a8e8b1fec4718744a47f1ffc3cd923eab9b1a2c41455cb8d1e47c2ae4c6991051571e0d0869ea34f06b48d355c58d1620923a2c7451301570e21883e2a46f1a6491b55c191d64de2682c50b031a10c43418d04a683040c0b293408b2f106c2cb55b98c8e56e2adec7930e2956ee27b84aaa3a7474c24854ed8f36501e34c9406a82f00fc01e86fe83531b6c0d45209a9da505a2cbc44724110fe622483f8835305141ba859726d2505c0d4828522e556e63349266ab6f1c748f553178b024c5aadac0b303d555d62819574997f018c01743f983420fe232cc6590c9e32faad8c75d0f9d1ce61b787d30e710bae1ba82eb12c122b62fe87ce8f7b15fc45647458e8a1ef41f155af8a2218fa39cc57f0e7117662ec8982ab5b00e401d81e2a893193ca24496186ea2582ad5c6f50f051ce63f38738ab53013c028871aab4f1d8c19255358b0254d2acfc037006214ba9a0d3410291566e01980370b69566636a87e3114122b636a88acab270634a8588eb27215646015802d2555561e3fd836f254a1f9c8eb479f892a1f5c36985070c9a1db49498919129e28043cf8524818b031407f5583885e4d0aabdd45b26a523ee2d7892d11f555d636a878f129d55ce47583e6aadf16543e753538c9a4d4aaacc74707cd3b96774851d1dc9554e07a9452aa9748b4a85554991ca18b43a18982915b1f8c4c14843915a210aa0cc3772831551e3c98716aa8b1fec4a3894d130649643a283eaaa8713dc251550b8c9a542aaa0c18d1a0954d6285862ca8330b74a0c50378db61dfc99690372a6954fe17182a504d950d6a1a81b6a82f1bfca0b86faaa6f11fca0b5535a65a505c9ae4cc38eda1da46615531805606daa96c63d036d3bae8b4851f1dd5433632690ccaa3f03d405a551ba176415c1028ffcaa331dec4a75511888e0b941fd50cd8fae1254866950b8b02542a977d29312324bbaa85c5070c5953ee4508954a19b5174378503788fa1d927becf7d219a07dc81b54ed850a00ba145d4290516128aa68c47d094553360f790b8a9631cac97995a50df951e60c0813ea8e70144264802ea8a70b3c1b2544d8f2e0a9413694570e2d51262c0862ca87f01340258246a87703f41b24485890a167aa1cc02701a50a2ea14807d09f20a2c37d5435804e167aa17c0ef06c950a637f9473051548f63ce923ca4130b949045427821e056aa10c36f031a16148eb9342a83b166c28a863aa8330a0413653ff8ff6534298fc27705aa4c7a9fec4f30999084e283865104254fe63b9877516b94fde1b5840928994fce0b39558a7e31b743e7536990064da23ddc5070f75495e3b09256927f05c449f53ef89b2552202ec16900b94f860bf9544a7bb16eca2953d982de50ba175c80305d54b9e02892e69347141c4d1486189c221829ebc0892a694f2e06b943ea78f05cca1d49a78b02269a98bc7d7262d49a61b792688a8701342a153b582de54620c4c0dd031112e627284b8a76713b4aa053ab82d6546a9d4c2ab29d94e9606b93c6a7430b44a0e539f856250a24cac2b5287121b62d0899490ab20bc9cf410d8cca043236bc6d710d9))))) (q (q (q (ReplayFast.packedGroup 6 0x5ba627284eb1cb55b5e36e86e128ed5b1e2678e56ad3f395c3748deca98734fc6a285a91a554e5637086db272a0b2414691c727174e2cb4f96c6a72b5ba49ca94c3059a337c3a688372dae349ab74d3951072530ab6bd1af259d530e1668cdf193e4b3c3a68833235e32829caccdf0db61b749ca8c951936327c38f8df7292a38ac93888331942471c5ad94972dad4e5666f94c308de1b6c41c8d1f03664e543a696e390265b360eb8810a9871b6c71596e32d4106cea618dde835f06bc0d9923093cb1d7c3e5874d07fa07044f256b7ad9a388ab3fcd1f2d6e2f4aa41c75f0f965ba2937c42f143539fe36d86dd2df5337e3f486dd0dc20b4415387550ebe1b6c73f8343069603bc66f91e12df9337e3aa875f06960d0c3e487cb24de59fca4194a329c20864ad885ff19bd46ae0bc956323555be611291e09cff1fa436e86e105a20a9c3aa875d0f921d7c3e586db24a25b1493894a323c2538491e96f9043656c466fccdf1cee1b1c73f56f98fd21b6c36e96f92dfb528cb7dc4fd24a15be63e4822904421802b4fc8372d3d5bde36d86dd24a157ae8e795eb27ed5ae636d86e12d715bd66f78d330a3e37aab79cd3f0a423962b78cdc705e23732b77ca5500761d7c3e586e10dbe522c1fe8c23081a2d6c09a80b1005d138e3aa875d0f961d345ca89f909c62ce2b76cd3b1c76147c71f56eb9a62371c1798dc2997f1b8436f806b197d279619489e513c206926a8cd8b1aa207dc6d5539d8f921d7c3e5874d0dc21b7c19281d90162071c9ce5625975229443aa875d0f961d34b1284151846138c5ad56e9834a0ff2b73c07500f20972b5ac1772d695b967128df305e6351ab71cde30dd2386ab70c6dd0dbe17e42684de19bc21ba470056df834a0ffab6ec83714a9530ea618dc2adb707340dc92e2adb31f8c97a56d785e6352ab6ac74d102555b6165956d2da713fca1956c38dc21b7cb6156d19a5a367c28f8d9aad9f0dac205838ead9b35dc2d48e1aad971d340e981d5102d5b2613b8b5aad8f20cc65056c58db61b74b55c0772d5559fe36e86df2cfd5b0ea409246ad8313dc18456bf8db61b7464a871f19355af60e1813703b24b8aa82d5051b9a372c22e8dc6ad771b6c370830d2d730b1c14654f99bbe53e46e356b784ee2e12b5ac22104b95ace1b587d905aa09dc96e92bb071d5ac66f986e91cb94a066e88d3f1b6e037c0b69280ad5f1fbc27f9272aa07045ca8156ad89fe1cda4b8c9710e6d5aae03a8736ad535aa436686cb23255aa687786c721d15a9e0b682569fa73f9440e8fd2ad4b141c2858c50a4d713ec93556a398ea31a4648849118b95a8641c8d1ead3f20e4693569d906a2a9a4cbc77f132d5a6e30787eaad330dac4a3894d11964964b0f845507c55a5e41c8b8492c74be44b18988ad2b1654b484a11942a20e450856938f2656a2ab6c03d2ad95a4602680510c0d5a3e41b8c1ead1b19948f8560595ee20dc5924a2f80a2165440087cf2c0a1b7c9188071099d28b65168a2f00fd5a2e2fb815ca6bf043c9af41b580a206d2b1dc6532c7523ee3eb865311f55566298866f0ace15cc8ca527d857249f2222d55923b90b9622282e4a48b10ec92256899ffa11ac7ff55f98b1e1974b3155e389de134292ac36b0faa4952456c8010eba145c45655b1900256c432148218fba208231fc65f0c7d4c262c09308819b144c06685628a5f1b4caf145278a5e1cec29353fd8da61fec16a95f889031c6c38b848127f940be165828c9ee33dc40fb902ead0f127c2e75685812200baab7c8012add5a0e01e803b0759337e6798cdead031a64988526d808e49b2317c585031a18bab3fc4f3099d12463b98a010ca6124217cc21905f159f617f80e105f559ee9498a008923516c248536b8c164daab3cc66d27250bbe3a382eeacef12548e952b9a572193c25955fb8fce57eab3ac07700f609724d4c57f135155ee2c084950c9a16d24d4c60b0b5d050e3fb87910a06253c47389a902860f8a426c5070c9a16043b984950fee1b4cb34896b262e25244a392931232253c4948a010a5a14943c685b5056e13a407181711099489624a957b1985475e3fb836f23ae489294bc7690c8e1254283896b0ade4a5a9a5c57f0c161fec1b781470fce4d2ab39c36f26b559c60b695b2acdf125450087a50b4d1c4602480470e2159b642888dd079d0bbe177852cacd7159c2819242a72725ac4a489190a0e12543b99393262d21364268726acd325aca2e8cc2accf1e642ac566589e21342b31c5110d1e18ea8d1c65d2ace468c0e18751103159862e481d10b99597e307869eaa5b2344a96565d81f20d92b2dd3990335596604b81b6acaf1a6c8f856558ace19bc29885a10c16194c8ce919723aa553a9e0c1a32781594e135837ea81f0da43ed8980989316343078600983b312441c8c1ca4db0aac936487f90fe22cca075651810602eab27c5f30f9d593607a8364a8db103ca3652f58ff225cc2c292f4a34f476c64a4987930e197c8d3564b883204f499856498912048c2e75281a502539a907d20f026159062138814a79b108c09e932d2c824dd424f93ccac8f040ca0f5645a4560fdc38b56438cc20f42b12c40b080e2ea29bbc0db27ad330e3eb93768e231f743884a018fae28023b5c76b1985473e3ba91cea743012c9d049878cbe10840d69625130d) (ReplayFast.packedGroup 6 0x1fa472b8e6129b61c3415887a50e4d49c60bc82cd1cfe49c407e87eb2ac65a2ab41c7cb0db61b8407380e31ba234fc59591e2a8a70ac47308e7f28a549be0f6926f04ba357c0fb8dd0a4df07b412e8dd101ca07bc4258db7225e39649c2926eac4b174c36e86df0bb6178c72d96651cad5416900950183da07dc9db8dd0a9ff0b3436e86e1054d537602382b11095514e72c87e928a5528636d82c90dba135ca5094d9a4a23982a50d6e929b2137c07e81b51cad52661e194990fd9527e0c287f0a9331b6c36e927309fa13fc72c94538d8e396a9cec1d710254e560718e58a6db0f0c71c52b78db61b74939526f89b6395a914c0d924030cd46af51bd89ae5ba426f90e5adc2395a6cac7cb2d760eac9df48d983a638ea000c00107720abc1e9400187720abc02387cb0f861b7446c88dd10f622bc62382a10002003c0a681490ba607ec0fb81ef1cbe357c6db912f1cb2039c42884d71b2938de0b681289c1f5ae46f2c2ed014d372e36e86e1054e477cb6b8db5055237ac7188e1b05e611a41ac4d958962337e9738e56988f0abc1dc829a9823067c9184bcf90562e5640e81ae96732d4c38f872106bd2b3e06c80e51ab12a8601d96da93975b5c5ea4249967207bc0f88d4e835f2a840d7842d049228345e7875f0f96272c5288afb08765b7c61149cb835e10b43aa875f04920d2c5068c11179e337c3e5843515ce272c56783ff078a540c6ca83bb1bf528363aa875f168d092660881af085a1d543af8a0d04922d1e025804f069528363aa875f0dba477c9df8342849328346088b4729422f3c0d7875f0db61d3436e86e1172a0ecc6238de71bfa43941244c4798222ea462381af085a283466f87550ebe1d3421591bd06860c9427181d92402527a5cacb470db632540d7842d19be38e43aa875f0db61b7437086df06860a9c271807d1c6e1294a4c4b47835e2f3c6238de5085a30445068cdf0eaa1d7c36e842f172a313c20883c51c5a2d1c8de8343068e383c8ef8457273a087c6e54de5a4de2942623c1af085a1d7c3e59228982306bc21687550ebe1b7460891df237a0d0a608caa119be1f2c1d69683179e06bc21687550ebe0d0c1a5804b13ca0cbc09a923101962b9ca7f8c2295cf10d42178ae6968f2d1c36d8c4719be1b841488de517292f3e50692b7182128365e781af085a337c3aa875f17aa0d0a0d7ccdf0e9a06bc5f78a0d28a6523c9b696cd035e4e54608536d9c5a11ac7094a0d835e2fbc5058a0d0e9a1004409936d1821514e0d7939518222f3e5e791c712c14e560d792b6a6db101ca418be0a56f20cc60751bd99be38e636d86dd2d5e1fb26dac6dd0dc20b041534aa39546372a5eac4e30fd92ce66c682011aa52a862718bce93cb00ec37086df012e044401741af835e4e2a460c577234906be0d7842711812586b62945291831d3440881af084206bc66f88c112fe1fb40eb89009183471c66f86db1752308c64a8b5b237a57aa271c6dd0dc20f1e16282a6835f258427181af1c7109265d496c9192906be66f8e2d13ca09240d792b7290506be66f81af1c5a27944fb9482835f1f2c3af83fd1c5a279436e968307520eac0d791df2e01092666f8e2d13ca1f2c1248d9711820f1cb4183ab26be043c0f68221046e48c46e68d5d010205cc06c89f901750f1e1e382491b2e23045d44a1f82de4db2460ccdf1c5a1134110846d1b99092666f8e2d0dba1b841dc8dfd04920a9a1e3ccdf1c5a279436e86e1078a0f1c1e48aa11bfa0a9c19f833123be01e41628d5d1c26379c6bc8e47143e365c4608db5291634ec179808328bd230604482012d7e230250fc10f143d2a8666f8e2d07920f141c086db0dc20ee46cb8aa1143e01e40ba828f29b92a861c08cdf1c5a1b6c370810f29ba52d41478e4700fa1c3471e96e10fe1287e0ac81ed045a088411b8db51b9a357406c950913f3218c44b825693cb0134027939489c7337c36d874d1542138c00e8065201227e46bc813f10322abc20a840b13ca287a271caa109c6471c59c8a5117522d6c204948318452ce65ea89f716721014a418b9497ab103c20189e129062d1a271d4a109c62aac5ea84032906313a271c4110826101c4fb84e2a94358946504aa199be1d7c3e586db0e9a1b7437083a907562a845e7902f238e3284b7796af064d36666c88da90e1a36725e7ccdf0fd92a8636e8cdf0f960ea48ef87550ebe1b6c550806900960d1493987ec95431f2c3af8aa107fa2f3c203883518992f3e3e5875f15420ff436e8cdf0752477c3aa8bcf189e471cb5c9505068a0d0c112844c979f2a8466f87cb07560ea43a68405179e471c40b96b903a254125e7ccdf0f965a0ca2292310dba0ea48ef83ab0eba1d7c3a68b8701624b8c1939501066a4d7c7178dff07723662551d4a11b892a8666f87cb2d060eac08892310dba0ea48ef80970eaa1d7c0d2819f089a0d2a4b0c75f0dba2a8c55096d51a4a326c5e784072dfe104460e84e3034a25825e7c6dd19362a845518cdf0f961b6c3708e2d1c720f145e783a90756477c6fe83b91b2e4d7c087822d044208dca828b2b25c55c069af9394adff1b745508aa3080a520c60e4de584ee37929cacd97077237f2900ccdf237946fe03d807d07b5337e9ca9201272a337c8df56fdadfa398ab7dd6fb1ba55bf673c870d1c095bee6e2870d1bbd)) (q (ReplayFast.packedGroup 6 0x6f40dd81bf1c7634fc72e85cf102e0bd407080a70106357c897863b195d12c6155801110e21b6c37084b11a7e00e40488b2b038e37ac71d838b037637440b681290202040c918804d1b3512c6155801110b223644618d5f0106029c17696b91bd60bdc71d854311b2004442c88c31abe020c05382ed00be5ae46f58e7f1cc20adc25884af10e200cc3aa875f02da04a40818d9b237a213c433965129fe25b41a548c389620aac00888710096025c4618dd102da04a408081032462366c115c06d0456056246cc2ab01be035c6e88d5f1187060c10c925c8a8706f46e844b187022c2402f42ab8a8612c46e8801110b236dc1558d3f1186386c0c1810500be21c43aa875d025204bc0b881650b42396c6cd953b09f65554b70856301a249722a1c01110b236dc1558d3f1186150c70d48c381c20a6ca724543896237441c08183124512c66db82ab1a7e041402f801110e221640b694e702520a6c1c08e0e855736dc08284af00be004443885431ba205b40948381292637ac25882ab056e39fc73044b180be1b7436f84d700b212c43f48e61237a137c6cd88c31cae220426788690a621524a998d5e896303dc01c8e5b2dd212c426e8e6102f2395c16891f2895f011c25745439c6e386c2a188d9020a0044438812907020e2ca498dea8a87060c02f80f700720044453817102ca396c6cd84fb23f6150c70082c91bd6074c71d82f1275138de02f8039020a004443882cd1c6e04a40b881651cb6366c27d85429c6f1b8436d8b2b1bd60e2c46c42ab80be36dc082801110e237440b6812907020aac707ce1b16130b3473f92ce855737440b68db7006603944278867055638546af44afadae3802155c0331ba205b40728db70072017c09187c90f961b8436f804b011e00bc09084bf1cbe07d4237924080bf52b402f8e1b0022229cb6b8e0112d2396442c82ab1a7e5b2c0e981d51c76397423287ab10163272155c0a3053653940568db72de606fc72e429b8db61b8417682f3277637aa02fc011114e5b5c700896910b20a6c6af805f1a7e020c1558dd1014e0bb4b5c8b091bd50aae14d8d5f00be34fc0418011114e5b5c7008969008e12bc72c8859006605b47078deb023e0aac42788671c6e07f44b68e489c6f159c05e496d83da54140f88d9b251e36da02fc29b1abe004445396d71c0225a402384af00661b6c3708b2b1bd60aac4b681c71b6e02240e98dd102da07c402f496d8dc21b6c5958deb059a5b5c7008011114e21c409187cb1c760ebc1c593a905da547c0488db7020a04a40b2896d1b35337e0828e368537004445396d71c0225a4438804b235637ac14d8dd102da337c01c808f246204049008e3b25030e2c094520186264ec266fc0332dae380400888a712d246ac6f582ab095e011c14d8dd110b234fc66f8e3b24020bb4940938324df5bcc914c1cb1cb9480607782cd06c946ae02582cd0022216436d86e1007a524c1468b2b07020bb469f93e929ca05946db95031b350a6e00888a72dae38046f5829b1a7e2c265848e3b19bf0bdc9d44b099a7e004445396d71c0225a442c81bd03ae36dc72e96f32a5d0a6e0e993b1053638ea4b4ce590db61b8407480dd01c6039c70d8d5f1a7e37440e98b2b276238ec6f5829b85da4ea2008d6d71c0225a46cd816528a600cc023887d1186212c091829b1a7e2c240088e5896131f2c36d86e101d2039c70d8dd1059a2cac0e9818323cd004614d8d3f10fa25a44618d9b1c0222c4485949709f613bc27e8e5b1cae39842ee939f0e1a004425d48c39b361b7436f84d7095e12c43f48e6109be395c26784d10a8a15242e98e5f1abe08344bb44b189ae1f2c3e186dd1186396a14dce0112d2366c0b29453008e00cc3e587c30dba12c414d807b030e060c72d8dd101be212c25788c389ba52ec66f44b190ca035442584af01e203ec6af8dd103ee5942257d68b1cb10a6e70089691b360594a298103008e00cc3aa875f0536386c1a191ab1abe038442584d710fa1f2c3e186dd1186052c2e9962525ce397c72b823d09b612c42578e590a962c22461c0e1118649bc72f820503f636dc6e881bd1c760bd42328358a35703844329651041a49bc72f429b92d2366c432829b1abe035ca80965085374a7c70089691b360594a298047116221f401983bb053653d412f8203041e37ac6db8e5f007a52848979395109525a64b48e492992386c9148d3f23564802914d4c91c360b340bc81230f961b6c3708b2b12ae479a8d5c86512d23924a648e1b2356135c0bc8e01008e00cc06b965103da057c3088e5b02e25aba8d5d4d9059a05e402691ab00fe07b41108237007237446af8d3f24525942a6cc6dd0dbe01dc07780fd01ea357c72c8d3f264e14c429a96c6a99325a472481791c02011c01987550ebe1b7436f834d055a0d1411b96bf29b201dc06480ed01e2133c6e88e591cae05b4a6454d982f225a4724875f0eaa0d341a282372d7e3804156804700665b246e8816d29b2212ab64c17912d239243af8755069a0d1411b825cad7f0354072825d1ba1536636d86dd09ae46f4a6c568b89ce536c3f48e5aad071d54412496992d21d543af842d068549c610f825c92d310b43aa8969104e06ba4b4c81d1cbe0b340bc8e01008e25a401983db24e23964b41968b1cb605c427396afa8a6212ab45ce59294a) (q (ReplayFast.packedGroup 6 0x39743a686dd116a226c40888c30e1a526c73048c3950e192c54f48b58e9a2044657489b800235f409b80011afa12c4a138d9b09ce397411586c51ba2568c55047f1800235f425894271b36139c72e87c90e9a17243f88dd110bf073c40b8cae8fe300046be84b1284e366c27387f11cb5139e0008d7d038a139a2a1c0011afa00ec37086df2d865204273c1d11b6e374425084e6896300046be84b102ea55a2258cd9b0a8612c46db47f18d7e39722a1c22b000235f401d8111033e08d45069230896312c411580011afa00ec3af87cb0e9a062c2a181d1039a073c11382291cba38ec1fe88171c9232bc1ef813714224b8a375c04b26cd150e6e881ed12da139e0b38109000235f40ee81db1c7634fc04280df000a539c42d885f10ae216445488c7110e22640c982570806117c6e58e311c020e949438dea896307b40008d7d0c36068c6db9247021207740e881db1c76374469f80df000a4f12250c0011afa07bc0fb8db70022357a1e7c10f24610aae0b483b9188e0f4c45a88dc84f31d34408422b9cbe08ac72e80011afa1d341558279102d0aae3ae822b079e34fc72f8e5d055636dc30f87c90c7600046be86db0dc232bc09e84a1052237ac3568dd1039e38ec17b8b5f16f9128611580011afa04f472e83cf1cbe4e3413cc1cf04f10f3e72f822b1cba00046be81cd04f10aae0008d7d0456397472f81b904f31ab46e8422b9cbe00046be81d10d723742008c04b13c9003e36e86df2bc5001617682f705ea37acb5c8e1a800300040088e3102460ae415a8e1b1b2a37aa000c0011cb20044718816f000a366c081822b1a7e09e40948875001e22ac2504279802238c436d86e107020e241c38deb1c760c64148422b800a366c0818045000239640088e3102de048c01986db0dc2038c007812907020e246f58d95296a0a4470d8e6129b60bb43d4846b06bd003e08180451cb20044718816f00661b7436f886f10ea21ec42884d729b6136c72b84d10ba605341dc84e31c0100160008e59002238c40b78033009a0aac1e78875096200146af804310962164453822b1bd60e249da81291b6e0404007827906b634fc08f82f72de648a471d435b8dc21b7c01c96848457000472c84b100660aac0088e3102de00146af8043109621641e78875009a048c3e586e10dbe00f41158381075604a40808105005e36dc0488d3f24de047a115c0110246365470d80431c6205bc01986db0dc252d41488e6105da0d6a002c0011cb212c41e78875055601340088e3102de00cc36d86e10456386c0028deb007a540c6db810502520e041c39211296a0a4471d8e011cc20bb418c94dd1a7e216423c4005879e21d41158e1b0002396425882ab009a0044718816f00660e249da81291b6e00140079503109600e44538d3f05e609e2115c04d002238c40b781231b2a37ac1c493b5025236dc080822b2a0512c60088e3101d2526470d43cf8002396445583cf094303a406e89691c36357c1998e00879f000472c82ab002238c40b7803310a2012472b83cf09e213cc3f843cf8066000472c82ab002238c40b788510086357c0248e570dba1b7c26796e10aaa396c3578e5e8557135c27384db21ca396a000c01102461f2c15583ad1b2a386c718846b000236dc08280111c620aac1c083cf02de1282155c0111c62526415544af85e611e2155ce1b000236dc08280111c6205bc155812910ee237c1e780111c6205bc9f14479810a038405342ab800236dc0088e31079e05bc09180330f921f2c3e186db0dba1b8436f8389070e37ac71d803d1b2a0a3ca5a90090522484418c8e1b00fa39841768e011a7e038402394e510b6213ca0091bd1cae53149724001802238c40008dd105560e1c0de8e3a855700046e8801102461f243e586e10dbe0aac69f84af1bd60eb423c8e3b271a0bdc4e889cd037e520472e85cf16662cc43268b2e895f00046e882ab0022048c3af86db0e9a1b846ca84af052206f419344af80221f2c09183ab08f300042a142ab800206ec6e84001802238c40b781230002039406f80d91c3634fc6af8d950072071c025912f2a0635e472f8d9b2c4a07ec9904001802238c423680111c620f3c0b786db0dc20aac1c08389070e37ac71d803d20120a44908831905da380469f8479014e020491881170002366a23cc85f118e11e21e7c6db0dba0aa415e8e6109fa1cda155c0111c6212bc42d88ed118a0aac9b6801102461f2c1d68deb1c6205bc3e48e1b079e12c469f81c9038e39742e78e3b05e2105c32a8b30896300cc17980a727d2273c00593eb10950f3e3af874d064a071c19142ab8022048c36d86e11b2a386c155801102463654718816f00661f2c36d86e1075612c41e793d911ba0014004810310a2071c6cd91bd1a7e398405382ed205d12c601e87550ebe1b748ef8e010772366c0269503068912be0088a1f1c6111e60088e310246365470d82b90db61b84155c29105da0d6214dc89b11b605bc02fc2b508f100462588e1b11863744072816d0556017c2b2801110b200cc3af86db0e9a11bc4b686450392072c2578d3f064e0a6c5a980ad014e4fa43ec85090ee61baa4b6c6c51cb912be70d82bb01ca12bc3af86db0e9a1b740e481cb1a7e38ec193829b08c62ce45aa48d98a6212da461c4b11c360aac02f801110b2048c3ae87c90e9a) (ReplayFast.packedGroup 6 0x2a5445b9219053e356a0cbc05500b2065a197c001047a0a7406c81491ad61b8436d8b2b1aaa1ba406a8051001e13bc1a48545065e03640a484ef069215146b496e10d663592197cd690072092c3e486db1a9e18040fd92191ab636d46ab83b915ae09040ce835a82930524138c549069105263a6823d0292071c0e4881700021224025948b0f92173c3ae912f0c7612840c58039011e48c40808333053a1b8436d8b2b01b2015436e860704e214c419784bf088635b46c38d731aea35fc374870d0bc6341a25fcda51d0607ec273444380aa016400086db0b5604ac4378875121224142218cef19ee194424e444380021224b4f84b91bc10cbe6d48df71b3636247238e6903f6178c13ec38b264109c611e804b0072023c918819d249105260258039011e48c411e8333053a1b8436d8b2b00a61f2c0a4827124920cd419785d70692110c25f827d281237d45ca8de888870404000875d0f921f2c36e8d8b0242363c6c88d9d1b32076c12f8475273e3074320844311610d2636e86df069109f600085d70dd2023c138823d2492012c01c923106661f243e586db0dba0f3c25f81572b62502400781af04fa361c6ba867d1afd09f60479249281206bc3e587c92b62000437481ed009600e4918810106661b6c36e827d071620f47228dfd1c7a19f633e870d1a1d20f604780d5062602d213ec05500ae1b6c094886f10ea221c455951304fa36bc705800b0cfa06522ebc23d011e09c419a924902920a746d48e55097e50245ca8e8684e305240258039011e48c4080823d053a1b8436d8b2b0eaa14c42a5854904e2175c19a882b172a39522ebc6e1047a1b6c595829d011e012c01c923102020524298854b0a9209c441e81f50bad20f619980011b5e36b46dc84b904be244445b939e8baf1b8411e86db16560a74047804b007248c408081490a62152c2a482710f961f24ad8833300ae000424487550ebe1b7419a882b07fe03440d785d71bc21ba4b4f84b91bd21c344888c1d116e10f415045d78db619ac58b4443800200dc36d86dd04be1ba441e81911a1d09c63e587c92b6208f41998053000200dc3af86db0dba382c6fa8dbf1b4e399c743825f04e211d4374870d09722c74687890b046e20f41ff819118850a7627e92b684e307cc19a8e52829305240f681ef03f64f0c2a58dbe832f2b3c0a5417f88ea12da0a4c6e1047a1b6c595808f009600e491881010f921f2c0a0812103b62c241998057066a05244418197116e36bc6d6829d0bad0526080823d0666012c02a80d5298205242e9800f04e20eec1dc8e4b1c5e4eac166817f24d6393a138c1011bfe380c1da93ab1bf6381c1668270832f08f419a808f03b2012c01c923102020ccc37086db1656016402b8001110621f445b888911fa110c14e8dff1bfa0f7c0cb81930c92191c24bc00d092d0a7637086db165600e402b80d507760ee46f48e2f04be0b3473f817f053a01fc72a84ef0e1a392a221c8f3116e2d042218de90bae37fa5a0cdfd0bae379a221c44f07be110a584c23d0666015402b8df31c1236f412f81ef066a39441dd815182a20522273c14100aa016400085310a9615242738e65029611d4567c881121e12da11ec0e501ce1f243e58acf1612387c025808f007248c46db8141047a38940e481db024108f60728acf01ce387c11e854b0d5a38a211ec0e501ce387c000823d0b4a388c27d825581aa15e211ecb09159e012c3228039011e48c400084890f9208f409b85ce847b03945848acf01ce387c6db8b4104aa08f25a0c1ed03f64f0c2a58e28847b36dc0a0804b0072023c91887550f921d7c3e58aed0d5a38a4897823d1b6204841ff8e1906861d7c36d874d03b204d4709921107be378c1918b8f186a09dc5a04db79b2612fc35c8e289b3737046b5912f1d0d35f606f8095273254ba6afc4db10a134fe26f8850997b0cd47264c1181de44aa550d6d715412ce6082941e966714c405f4b3185a248ca1e7c04d079d2c2607280df1a6d2a8602480471c052a7e07394fc950f373c6e183331b8a097c0808d710f921f2c6c681210776071ca118dcd10de4a0250fc2d124090e9e1d394b494231e94a4a48c3a5a648c2000c001118600043df87ea941b0bcca2f49e5a4321fb24e8c43d035d273e0b29320939b040c1dc93d89397237412e49b19a8214e46a4496d8452209a4b4c60f0b9523760ce8c1091871b6c36f84f7094922d60b29646913703ec10382011a7a5ad469647bf8db61b7ca28454390163732273ce831cca178c6d244b182ee1efa250c04d022e0d6a115d35f0c0505d69e780a6800b32f4614818d160900060008d7d0456396c00281d10d963742002c0011afa12840878175000a08ac44d803b0f9239742e496c3096112866cd822b1cb6139c72e80011afa001444d85430f9217243f884a091371f2402680510c0508ae44d8dd1000a08ac2fb8d9b09ce25b244dc005045617dc6cd84e71cba00046be875d0f9206e4320860f0fe1217e5af8b648fe31d3442f44b18e9a04fcaf88cae800b12c40008d7d03020012258c0011afa12c4a138d9b09ce397472d87f1248e06e4250c6bf1ba100160008d7d0962509c6cd84e70076226cb61924700d2070c0e081b90c3238ec69f8dd1027a0014250938d1361226e11594a51cae272c70080011afa12c4a138d9b09ce)))) (q (q (ReplayFast.packedGroup 6 0x5342788d2b099e25dc298888110d2083c6948197043634bc04480c2832f35243aa8196841f35240658d310eaa08940cbcbcf1a7905f66a487cb0f861b7400792e71a8613c43578d44829b032c69887c90f9605340dc95b103a21fc46a3414d8dba04cc6a086df0f92180427884cf019634c40a4805100761d7c0dc8137118505260998d4100a234b40658d3100aa0004244875d0f921b7436f8149007607440dc8d470c8234bc3f885c9026e529427892311a921344040861f040a4f220a4c1331a821b7436f81491a920534007817d09a905363e48001091204cc6a081491a9252942e694c31a560534696417d8aaa350c06e8d28829b174c08180cb1a6201543e5874d033621bc43d814b029a34bc0df81bd1a8e205c65781a7035646e4517414d8406080469e8d2904e2350c07483351a6d05260998d411a5a032c698805901aa1f2433281492a1a18020a4cd2b0206000424487cb0f861b7497384f1298635142ed893e826734b400087c9095a11d40998d2b0206052433285e30c0e05f411c814d1a52083429c8196829b178c0008475019634c402a805901aa4c542988197096e083c4898d3d110a0cfc0a68d350772478469c423982fa178c332800108ea1f243e58d2f2b6208140cb8669162105f62f18665000211d425680cb1a621d540f68197136234a4112882b0cea06ba0a4c133019634c46a481491a52089c0be8d4301d234dc1998d35047234ac696800109121f243e58183030a365469c94c30b9a34cc1d68389171108e60658d3101aa09720becd49019634c40a48d29026601642a58d2d1a56040c00084892aaa530c6a285dd127d05260998d2b000211d469680cb1a62016406a84890f92037406d8d431a6e0a746a58149047205f42e78d47047a1ba469996b92d76471c12e8caf034607a211ec0010b56126447a8879033508e614e8183293d05f60658d3101ba350c06d8d371a5601540df81d71a5e34ec44d932107020e2c9df8d32829303746a180db1a6e0a746a580cb1a6234ac081800108ea015402c84890f92174c2ee85df1a8a061427d86190b42173c32281bf1a5e226c044819b280a21bc43a8887120a065424c86e5134504ce69680d50266178c2ee8d491a8a052469480dd2aee350a0a4c0cb1a6205f406a95a0826704cc6a180cb1a6207443608d468267032c698800108ea34b402a8059026634a406d8d37053a352c0dc8d2f0212226c0a58881121e12ec3868db51a6904ce0658d31000211d42568d2d01aa1f243e580111a5e042409981970a6205246a486072b62074400084890f92351caaa861f1a8a17242d28ce68293012c01d87c9044e07442ba96c309f6180c34f413382fa545a065c05901aa000406f80d9047a04cca6b8d29053a0ccc6a58d3504e2350423a870d019634b40a48d2f021207bc11c84bb282a530211cc2711a82178c2ee8d491a8a152caa74149800209c46a08475002244bc6958d4903f6178ca5f89768197037c099823d29ae0a746a580d91a520ccc69a82711a821c340a4804b2a06032a0a4c0010db61b7401e81491525032e09980df047a036469483331a6a535c14e8d4b04e23504386875f0f961b7469780cb1a760ff460e83df066a34f20a4c6e91a65032e0a4803b079e04cc06f823d01b234a41998d3529ae0a746a582711a821c3400086db0dba5aec69986e9019608dc58e824f191d032e69786db0dba34f40f980cb1639052606f81331a5e08f406c8d29066634d4a6b829d1a9609c46a0870d00021d543af87cb0db61b740a496bb1a661ba419a8d3d07fe07cc60e8b1d047220ac4e88c068293092c0f04133847a039c02a80d500021d7c3e586db0dc200e45958149153e48046f7804b011e0ccc71f92311c0a040412a86e91cf20b0414f8dbb07fa04cc1e7833504f60ebc6c08e4d10ee0e2c22783df03e6237c56194f1047238cc3f494d4853f1b8436d8b2b1bde522c6c0829f275104ce0738149047a000437086db165637bc12a86e91cf20b3c54f804b0072023c91880d50f921f2c090813303b601fc27f94a68583039c0a486e1047a1b6c5958def153e0ccc702825f009600e404792310202480402a88a5115621d413d8d9f058232f213dce3f00720cba12ac0e70dc208f436d8b2b029237bc54f83331c0a097c0258039011e48c408092011c7e015412a8e4d04f6229445588750582367c197c3cf25023602160c0570776508a13dc25f00ae035413d829f85da02d212ac23d02920cd454f4149829208f4128c29d0fd5052627d8255000203640a4832f1ac211d411e829d1ad61b8436d8b2b1aaa1ba401c805901aa1d543ae85310ac60944026829f09f654ec0bd85a100fe126416088ff1aae242425c429f80720524370823d0db62cac06c8d55065e094425085311ac2000414e8d6b0dd21d7c3e586dd053e5b5c4ab8d571aba0ff425c870d121630744539513081244ca14fc0d902923594000823d053a35ac37086db1656355437484890f921f2c6ad85610d7e35340ed8d6684a314c406c8d61000208f414e8d6b0dd2092c3e486db0dba353c14f806909f6359430185dd1a0e1c341288d5716260cc446e823e853f03646a78001047a0a746b586e90db61b7414f8d6529761774683870d1b6a355a14fc0d91a9e0004374823d00ae035436d86dd1b6a355c25c870d1222) (q (ReplayFast.packedGroup 6 0x19cc3058da31f2e410c2d6934a8533417c2d48f9a84fb020c06b81752ca109ee369884911724b72138c7d7260109561798f0884a3473c20495f6849f12548da424b885208f616d878129d108e6b4e8aaa841f013c02587630eb20d2a030c47500c24fbc48985a127ca12da0cbc2c509e61c4c39b417d89da58720b1c35d118a2434393414d932a4f449da4149840e5422099c1e303ca0c7c05a40c383de059ca6540a58ee651c202cc0cb000212243e487cb0db61b8405280591b1a07540e681bb03a636946b685cf0242365c2d581491a9e036c0618d931b522cac6c791e30dd2537a061c05901ba036c6cf829d1b25016605280cb00021d7c3e5874d00b207340e081db03b236ac6ed88171b9a0ff406181331baa037428e8d530a8630a41ef83351b9d04ce06580a500b2073437086db01862cac0e08dab03b237343a681db102e376c0008489053a06cc0998d53049202240a6880b1b56092436d86dd1642346c11f83312df505360658055001e0d242a285d327aa3772099c6e10db62cac0008489039a0a740d987cb03821d7c0ec83fd1b9a1d340ed88170dba0ccc0a482712df604d460e8bc70816346a061c0a500b2070406581cd03b21f243ae81db0c82371c06d8d53029204dc09a80c3074a52d43f640c38e9a205c6ed875f0646370cb788b6e80b3029401c80cb00aa016400084890f92030c0dd81c7039235c46ed85cf020616ac095886f121204cc6e380db01d2354c6ea804b04e244bc46e8dd31bba4f0c23a85e311b104ce0658dcd1ae2029400084890f961b6c3708b2b02fa370c1d781971aa5030e06180a50196015400084890f921f2c36d86e1024205240998d711aa636ac08180dd01b609246ea8dc709f62cac14e8db51b8606cc6e2814d03be37341c5812927a2544a0a6c0d5014a00e46da80cb1ae2000424487c90db6376c2e785ab14de0a6490c8aa282671f243e581210186029402a800109121d7436d86e1030a07540e996cb0b9e190409980dd01b6053427d86190ba6058c595820f1b0a36f47218df3040209f2107c00109121f242e78cae82c700046d88e251aee042410085ab27b504ce3e4875d03aa190400084890b9e5b2c0a48caf1acd030e0528039000212243ae87c90ebe1f2c36d86e10dbe17340618b2b02fa083c090823903aa074cb6591e30c820ff40998d651a9a359c6ae8d550b520e2c4f78b8f17722efc017840d0ca202c45ae41338f960294061817d041e08e40e987c903aa1b8436d8b2b23c65b2c00084890b9a03740a6829d02663a046c18df11c8239f4374838b297105363e4875d0c8232bc73841338dc2029436d8b2b0f92000424485cd029a003c14e81331b0a35cca698d890b4a058a099c00109121b6c2d481331cd238f46f6969f29bd04ce08181328473032c02a80011bb235c46a98dab0b52040c06e824902563754437814d001e21ec9d58dd2841f1b8436d8b2b0f92000424485cd01961f2c0dd81c71bb235c46e18d531b9a0ebc2d48197871603745dd8dd5053a06ca0bec6e1014a1b6c59580cb00aa015c3e487cb029204840dd8335150d030e06580c31b8e37646b880db01d2040c6a98dd504e2374c099c5dd0265030e052875d0f921f2c0ea81bb2d96190409081490186065c6b285dd02f9065e2e980dd01b6387c711800f0bba3872061c19702fa037406d8e1f029a030a0becd591ac205f4a7141978f9212b430180c301b6353408181331ac9052601c86e10dbe1baa099c059000216a449f40c38f92000424485cd2d6e3894676864b19cd02960658055000212243e4875f0e9a030c0708149032e0534007820f1c3a371c6c98e230bba598409981d103ae35dcb5b8327020650140528b6c826700040998e24841f065c0a48250829b1f240a68602832f052406180e101ae038c06580d51baa358c70f87ef066638147368d9f0eaa1f243af87cb03065be412e8e4d044e08641dd8e770c0220ac1ff85db17ce2f6c21981ae8293030c07180cb01aa1d740a48dd5030a065c10794a5247a0972107c1970186035c07181491ac6032c6ea818501c2387c3aa875d0ab2089c92e41978292030c07180e11c3e035c6b183331c0a012c0658dd5030a367c06a87550f921f2c36e819700e213fc2788e792dfa083cb7c825d1396393411395b1077639dc303882519e6300a107c0c301c6038470f80d71ac60ccc7028d9f0002122436d86dd1c660ee46038bf10dd21254b7a8bfb277e04f46ca41978666381402581851b3e000436d86dd0dbe133c0cb921900fe38cc16382cf077237bc73c96fd0dd2301a0cbce631b3e1d543e4875f002a034ca7094091cee181c0d785e30cea29a20a4c1492aaa00040cb80c301c2035c6ac82711c3a11d46c98149030a13ec02c87c90a62152c3038e290c32178c2d084b72a56242c29188711c4a066c2e18d76832f052427d80c301ae035414e819700a2003c1388d4f0fda174c0c2805501aa0b34902825d1a9a07b49509320832f36d40c2825d09f61d543ae875f0af25384b18414989f6030c07080d70196035400084890db61b746a98dc7009609c414e83332df61fb490c803d03662a4a099c5230b4a32b2061c1331a82032c6988149018652941138d2901ba350c0bec00f029b13bca5d40c3829207b40998d411a5a032c69887c90dba1b7c0be85d30c02) (ReplayFast.packedGroup 6 0x54a41814487f71f4490f41a1834211241fd49d9802a13ec92d49d58ce64d2a46cc04911b1274e3fc93088187042406142ab855e0aaa4e8c40b24a9272e01a926c85df1cf417749c98c8e59e24e2c5d32ca9270e323939293831f4c95c4843808e210a26fc04909bd033634b80cc8a7715a429d425185aa09424dfc4092d6526f63ea96ce9373159450849b7886e2b9a4dac0ed2df112063ac848093671f5cabd49b18ee648924d7c67f268923d620488f493471dcc8664513a7ba32ca094c165025105fe26c817e819f144c067499f8d164eba4cac0d91c2925a606b965092af1a2cb4a49398ffe4b42489c7fb2841210e12f884292231f74af6490f8fa6267a485c2e3289923fe1b5961e91fb1f6495348f58fb2531a3cfc7f90f3d23ce3ae92568977005427f82cf24e904a608181288007147c003885b0152000c00684ba91b3039c6af48c38a3e176a460c8c115f619dc63648c18cf219d457548b785aa2d5c41691c7193922d60f88f268fe316343f848b19162192c3238a76916329b432a8a8c914f16344b448a590662aba44dc063003610a405a48838e961d442ae487980c6019c43c8883155e20443c08365009e012c444c74b110b1d4c1a24883adba21e6417884d9062291a41ec653092a4612415c77d2be11fc6028804d0c1e180a3f0cf8503ee4132375cf8703ee413a35dc051009643ac7a7853521c519f635d90ea8c3f25aca2e8a008bd325cc97892f886370c1c18d8556829b097c0a645578aae15443b245e3811203640fa886f10c6221c9d38669032915d617a847889bf137c2ba45df83de052a14dc16f05364832152c58d2529033600a879d09961c6cb1880cd054a25bc8b981570c0d176e06f952e8baf138427491808b6f00cc0188e9c8a77140c3c5853a829f0abc1dc83d329e6053a2d8c40919f209dc3ba8c790b62233445e931f19fd16c663c8cf90fb24ee45ff45ad8fb2102416a8251254e1144af545a585aa1014ae1459f82f258b22c1c22d251d15d601a85828ac30de41d740cf85ce033c0504549883647322a1c5b70f6216c229cc01500fe486416787ec89df005407e893913c9139e3cb934907ee52c226ac015009a4a2a25fc3b529e912ce3e9864f0966512225dc0370a3e138438744b983ee3a2a25bc389213512869fb82771181113e1b5818d0b0a110e3248332884b1f649be43dfa71e16ba1e7d63b243a56e213dc71d2cf5092e3ba827a8473142c91395b880e3148489f406f86d2005a036c64f0fa61ddc259896a80d714e49d2403d8fae213200ac015105e00f201fc7d906d24bd201ec831148500ee02288b480731f848eb401580e200ec01f929900e200545328071002a2a3c0388015007227dc3248a0b00da00f40378a5107b620dc1e28aab282e19841258a99256a440201cc071002a294441b96411555005e3699278802b112c00b8015138200fc01d950f137e26e441b89c9282e270c4a586d3136a26dc4de836f0fce25cc97a894d0fb249644d992a5084a26ba00bc015007600fc2c795db0b9e26e432d88371391005601d803f047207b4036806b0072005c00a825d03c6252c0db858f0b9d08e60f6879b007600e400b80150cba0f3c11c840103c206dc2238826847308e4322865d07be252c51c8443031a283a221c66d14461ddc283879b104e283c21691dc87ff0dac0c6922d249d0f7e330823914950f3e036806b2a2d084e3bb821284130824100900a86b73d3c1028f18853f147c08f42998f9a173a11cc94b047108f682c8f47200108e601f803b0f364c0c413842d253201b403581ed04ba005c00a81b7047a08e441b835b255d08f6036806b03da097441b95ad0cc22a2a11cc03f0076543c0f68017002a06dc332823d047219841e74239831a005c00a81ed036e1994036806b04ba0a7c14c8239129a49649c892af084610049a189e6879f01b403581ed04ba56b214fc9dd16be27749a389d2847b063400b801503da06dc036806b04ba4bec474884704790a6601d8039256108f601f803b2a1e00e495882398c5218ac2c2850714b101c611c823d14e608f4038806d00de01ac41c8a2c847b112c036806b0532097411e894b2606283c14f883706b50a7e01d8039255e06b40f0423d87ba01b4035844b0f360a6412e80712606571441392af0c3210b4200823d079e01b400b8159053e27244da89bf0caa1ce214fc837053d0f3e036806f084e0f6c3f7429f94120a7c540429988961e6c036806b002e00544a59303104e06dc332842d04ba4abcad684010c8a0a644dc8a3913fa283c2c0836f069306341994299906e112c4a5930300da01ac12e92af08021e6c413842d002e00540db806f06b60a6454594170496109c54189d913e24b3c38e95ea853356b432286650ffe0a641a4435b80de285c4fd94170496109c50989d5259e4aa44f4434993922714a0b89c3252e26f214cc5810cca01b401d803f00e2094c0c6905b1b560ccc14c8367240e1862199d4850c510cbe2cf92aa847b01b400b815d141e27f4519829f137108e611c9417153208f44fb8a7b0496278413b8aa7282e2a64035803d007e01c4532857b092a15bc884423d94f608f411cc23914a108f6553941715322944035803b007a00fc0378427239a08f45328a1b13c20d9424a840506a244b2160d3410bd10a7e0a3803b007e))) (q (ReplayFast.packedGroup 6 0x38c0748ea097b7185cabc4bcf80460dfa5e5c277092a44225e3c79515392efe336818d2b824e025dcc04f058a01fa551ca930516128c5514b95904a199494b4b8f8fae472ca854b8984ce0a42250c36b081212825c0d305036d2dbe5bd8d112bd630fa5b6c1b7004e0cbe012832e94f758ec24a8a7a96bb0b54b014ad793ce2b5a5a9c7d70fb62f2a5a3c6cd0d9646525a0c82f23891bb63eb86ec963b1f9c97a4b17972210f45c54959884a25648da4b1385ee2c463748a8496134e5c2b7856b18492b9e57387ab0f4e4252573d0770f4a41f256bd10305e63bc24f4c9e91eaa0bcc74a4acf8f4e453a557cbc116ea16c461c4aab8ea61d2c5a34aa7954e45dc35c90c8954f1ad436690ce9547099c37f4a9f8eea464254ec72b2c892a6600f837e952b1704add4a93805600b41bf4a919fea07dc79e407980fa01e430c47298dd213943944a8f8a2a145c0174a8b86ee0a324e9c9d3128d2a1e1358764950b2d4c41c8b80950706f48e04a8183165632539c36b08060f8a538c7cf0b9229be244800094db01cc1ed4a658e3e473a52eceab03ee3a4252ccb850ade2d9a524c5810a0e125466196691492256c3578a4f92361492524c49525fe330a4b8d26112e21fb203dc07b2665290616582d1075928f651e8661271528f63308854802f0dac00b4a37946e28ec504819f016207a251dd6130b9528de12c95b500fd28c621083d094570bc422e83851659129e17994e688ff13e423f84a6944f08ec9af4a21859a0b241904a1f81ae539243fc65f26510ab6aca851f2825054636d87ce817722dc335929a801722dc33595ce80130ab443f886701760024005815093ff06042e2959c93e708a492e48b790aa20c441788b711d220448e0878116ae27cc9fb960893e7108460f49eb8e561fb245bc855116e198441789d7906231d2397c72f258d22de41688b70cd620bc4eb883123b626b24ebc831105e327245bc831116e20bc4eb8c1e916f20c441788e910aa22dc1b59608916f100445b83e293b70a8c96749d78c3616844d8c4210cc520863c68820935b32444e18c5c92bb05f465995bb0bfd2476ab99534917f04f445346ef8dde34323d8c09301691bbe41c8c828a53012c0758a1e8a4f0ee4061438d8f6224745188529148222fc51b89b114921ff4377891d146225744078a210a4e245c465838d145646bc4d687db13d50e362008037000200d4019858d25ae1f3c1e1839506ce0e344f5495da3b628ec4ed8a20917f26c4524865f0ddf1bbc4d88a488ddf290451089db0ddd14a63d886450a5229243258655146e28ac2ca91b90c1e229cb0785c9242608aa294c6450a521bbe9928a3a8a5319145208031006a00dc3b486ef12b6257448d88bf102247043c0840113ae288417f856f0e8e14a248ec91d147627cc51086450c92194c51b8a2b0b1e290438f8963144e20bcb318a4e93e728ec5108a4113b71bbca2d8526923b26c4524877d13b6293c4088645148228842938915128624744b992f9146e572c5134527806200dc29349db905e29024d8c83314810fee3b88a5907f526b601880370c9a141c3b691e514d91bbe3b486ee930f482ca3c46ef806a00dc38f86ee8f631ec451e45278ade149a3d8ca65153a1ec4542865f238226b43d88a8514ca2a744c38c1d0cbe00d401b80330802109c21489f313b60dac4d8838d119a4a4c8da8a5c93630f144ff47b18f6219145328a9d2382299454e89b1084e27ca4d8c7b10c8a299454e89b10fb229724d8c40114ca2a7401a803313620e4c1b58421183926c63d8864514ca2a744669293136229769928a909363299454e8037236a10a44ed47b18f62297240cd5f523691ec64d88c1d14de27cc1b58a65153a00c401b850714e614b448b89071252232c3d88a8115221df440c87db24be29c240cca65153a00d4019959b072629c42008818950300d401b87d90de11ec601880370a0e29cc29689171196241c4d88c1d14de27cc1b58a65153a00d401987b10b021bc41c98a7115221004b214a7394ca2a743b3877b2a0e276a537ca65153a109c53749b194ba299454e8a732c7e29c42108031006a26c48ed8a9094e7299454e8421006200dc4ed8a7313e62a0453885810fb6566c495891914ba141c3bd852c9503299454e8031006e198440c83d10ece297454885070a5a29eea2d91b494e7299454e842114df299454e8a5d006200d48ed9641152226c45384a6d8b02566a534c39325760bfa52cd28d14b1299641b8a3c94b300d401b87d10de1294601684a494970ee49a0417982f20884b164a43a31a147c77f4015802a5af246ec01511b928e600a926a834b00540d24a33802a520a517c0152d8522b600a88ac84b3005412c41b5802a06d24c3c015130d28b600a93cc944700549b941a9802a06a2175c01505d5286e00a94728a6f005429b45fd802a17f250bc0152431284e00a9480836300540d84a11802a4da2507c01525c9282e00a92e292eb00544ba437d802a0df24b7c01512dd282600a923894030054918498b802a262a4fec01523f527ee00a91f2805f0054017407f802a01fa038c9fb00e2453428f914080e3148c03849fb9dc23b7c28e8eda93ef147c75949f1830a1fba4f7c2ad0572447a4f4c2f505e23a3a4f3c2f505e23b4a030c4d900c1279604f851893c31f24b08800093bb) (q (ReplayFast.packedGroup 6 0x643fe925d13e201dc03a806301e603b433081d71966204c8ed874b0e9a1d443a98781104a02842f79207090e17f4656829313d23d8474882f71ea501ce541822909a2061400c84af0aca1ff4408932523821d2c3a687510ea61e042008825104e25b4aab89f3085a074c4f8807700ea03b46a095e51aca108444180a105262c246b082d5196634d415f92070fda0d9ca1983e304d223a41bf8847020201cc05b80711eda3c3c78e8ced1ec902de3d58d5f05fa3dcc28f8e9280e73d5c7b382f31d2d006625785650ffa02dc0398d2f030a134454182290032204499291c10e961d343a887530ece220c2008825104e25b44f9842d03a627c4050807708422c2416a8d611966174c15f920706ce0f8c47388e9117a211c69a87ed2d561c046a984e1017e290c17e87ab0d82451a17ecca7196256e465d40bf81ba14d425e88f910ce4c9c05f82fd0112357c75f401983ae35143f6897f1a5e08a454184d1030a01cc17684af01ba02dc2b287fd1026476c3a5874d0ea21d4c4418825104e25b44f989f100ea018c07996ab0cc250cc05087011966480c2e985ef240e121c134802f1aa6138400c8535097a23e44339327017e022475f8d5f1d7900666ab801921f60bdc76e4d579abe456417a8ee69aa7354c89e8d5f22bd354e06e84db0a6a12f447c8867264e02fc0448ec09a8b34bc1148a83030a02dc3fe81d710261d2c3a687510ea620944b689f101e619840508d34845335141144a438aca354c521917e9aa7148428e8ef69a5f1fbc6978d570fd535160eb91db0cc25162697cd450fde02dc6a9807700c634ba6a5d06705ee3af2039c0b71a9601cc6568d6589a212bc2b288112652220c6b1cd6316d2159c5b1407393e203cc039806300ea01dc3f783db1a5e57926a6cd4d12d927c68f089f104b932b6257865f03ae204c3a58781104a358c6568b7a9ac720e42b78b489ac35634b2f4d5f8f5611ac6aecc5d0ace31a2257c4af23b6075c9924d5bacb6029a515c16f283d12be2578a2b104a35363a5939c945734f42578a83152a13440c287fd03ae204c3a5874d0ea21d4c3c0882712da555c4f9825d00ee01d403180f301f603b433080a1110632cc69a92070bde1fb4243871d286617f49018269005e35348129013206228ac81a4d4d9ab641dc76f90fd00323da417b8d4c9ab72b5c5428d5508d62d245a68491169535567748f7520fe3536100827c99cf3f2c7e68fb714563f0a257cd3d09a206143fe881123821d2c3a687510f022094413896d2aae27cc12e8a8300ee01d407d80ed1a8257944418293045212bc9038cb32b1a1a7a257c18504ba03b407d80d500ee074c3e6955b0b9e32cc2e98ce7095e3f2c7ed8fb71faa3f0c752846b05e6148c5a444af9a9a12bc8a6910f1e0242447c2916907120bcc1008ab09a9b458489f908b1f064424235820107122b12257c5ab033621bc43a887b10ba25dc25790691d8641dc1798523015912be1008f691eb212bc74c4ce7a08e40c47ca90411d623fc4826816f0a46548a114c8110e9620940c2896d04ba1d348e087fd0452556c05544d199ce4c940be84d099cf13c433081d71966204c2fa963889a313c40288185102247043a587510ea61e04412896d0bea074c541825d1966339c05080751a8257942e7859114120a4c3e6953f09a134f63f787eb03060b446a68d451a7a27ec0768d5510224c940cb88889aab1fac02884f30fde060c16889fb01da34ba69ecd3d1a8b07540e991c09a7b35146ad8d5501da01dc0278d2f8fde1fac0c18d4d05a2075c40991db0ea21d4c9288a83014235043308d2f1a79356e3f587ef1aaf060c8e08427291935563f787eb05a2060c6a995e507b5354e0eb91e110261d2c4b64d4d8fde1fac16880f91a9e35349ce4d4f902235363c083649a8b35146a5c96d0e965b8a6a4c7cf259654da6a2c7ef0fd60b448f080771a92075c40991db1a8935263f787eb05a220449928d458e9650ca6a0c1d1039e47024b6c96d104934f640987810ea61d443a591db291a0d14901947523ce1f3469cc4870bf934d6031807523aa481c2f785f5090e17f41ed4d2f83ae476ca2c42298fde06145418811264a1d2c3a8817d2b762094413958d25ae08a412e869f01f603b44414a83837e2a0a696c5210a6a4f2a5dfc647177d34a632493709a1f13d42bd47338fda1ccc39a807e9a0f121c0174cf99072334267bc2db19e71b6c3bf87649473012c51c40ab89ee061c90380aa86731a9419c8335104d33be3ae87550ab9171e37b85c72a7133b60b2952099cf03b411395150aaa50e265ec11b28d524fe2ee8103127d32ce0c28618995b1994659869b0d2a1e6455f8b77104e32b42c2842d238257942008421166a2d8c5a1864906d60d22659c66516d232b440891c10e9606f4210882716c615cc5a182290c92159c55f818d212132b633081d716e22d8c8ed89c3150908260f8820884cf1b6c37f94290052099c9d64c8f9e62415c0fb8fe894cb1b4c1b587fb0fc653ec5324c4384ee4b749518cc2986b15fc3f39360930312d44c0893324452f3e0128bce984b09a41534c1d82823d340f781f71e75301e0b781731f19300e812904720823e54072804909b22ce25fdc65b24421d44ac6405d87720172121c23f0486034434e4bf1a11e1b3482f4be797ce3a940708fc297cf) (ReplayFast.packedGroup 6 0x4f41c085a119da0414097886f10ea21dc43188f102921eac019919922f24144405846502ca105c1a9815a82931eac1c085a1027a05ac6768583069a2b9c082812f10ee23c413f81d303aa46648bc880b08ca105c1a98148843f58fc1e880b5004a0a320bcc05109da01fa0adc04503060d3c17888512226135c164854d00964ddc7c44149809a05ac13f81d322f20e042d0813d1fbe160c84a8105025e21bc4318e7b1cf21fb40c182f122260b240bc893d22fa164c2c6814902b6087c7c4458384fe05ac09e81bf037a06ec3d383810b4234f467687ab01c245e48cc880b08ca0bd420b88ed11de21cc42e93e7025d09fe0b587ed069a04f41c090ed15062b9c13f858303c109fe0b58a830fda04f43d390ed19da09fc0ef8a6e84ff43b41a68ae70702337c4388899292a03946c096a703da1eac07283811cf6167c13f4a8382d604f42d08a830f4e43b41c08d3d1a6a072c5374d3599da43b40b6813110ee23c46c087ab1b3245e2541c16b21da07243d38a6f8f561b148cc4a399e72287e0fb8ff093f30b241d749cb9066105a435ceb12026129c7f8458387421e9c69e8ced19be21d442e84a709bb1eac889411b827229bc08d427f82da42548bc9051020a118c6a2425584665962027c04f1b0d05ae12a816b04fb13ec396416b84fa09540de81d301f6075c3f68183074204f42d093370ba216442c9858d09ea05744fe93b30f4e03ec0c184f513fa0e040b5827f01f6060c0258d0e84ff160c43a88ab10de218c26e84a505661b8c13f951305e63b522c1c131025205c482944dd9eb6405c9bb906a82d73e647f18ea71f723eec7ec816b01c20bcc26e89ca84ab1fb413e83a1027a0e042d082551b1e21ac4fc886b027a1fb413e84270ae61fac12a8d8f07420e042d08d950f4e287c2c1822f2a52435c87a881d271521ae09e87ed04fa1fac0c384fb04aa0e842d081df01ee527469a89fd0b9e42642c8858d01720f5c86e8a390f4e21aa12ac7ed04fa109c3f5818709f609540788d9c84ab16846b283811b46362c13e84270ae6106412a865d03961e9c0b6813110e2226407284011506385c216846f10aa4e2c35c88332a4e58346408c2118be322c16a8585095d09561c08da30fda09f421383a10f4e11bc41986c52c1a095488d4d659b46362c3f6827d0ae61fac0c38531074204f46c88d649b471fb413e84270fd6061c27d80f71b3b0f5c03f846f1b3720cc5264d8b8fda09f421385730fd60e8409e83810b4234d46ca8d8b02da04c4438889901ca385c0f688552716549c99f4d95830e36461eb8a389b1703942988d8b0b0608bca948d909a6b01340c384fb01ee343e1eb807e950705b4098887510ba343c1a884571a69287e83290a31da23d4408282f31506287a6c5c7a71f463a9c7dc8f15094e07c49e793a69b0b010c7914b1185e62c424fcc7a71da203844fc4d8381b603847464d658f4e03947cc8ea71f723c546c282f303ee05d60ba958493f3428c8068ed105660bcc855803a8af309b4504448397ee133424185ce84fb1fb42bc857304fa03ec51e879912da478213ec5790ae601ec33087ed027a0e042d08d8303c2359427d857b01aa03c413e89f91b2a366c6c54d959b2a363a6c8c7a71fa64e2a13ec381045e364413e8d9b8f4e05b40988871113221dc4788d8104ae366c0fb8f7f1b323a6a6cdd0391d6a366641982f5082d09f63d38f991f9e3c5475381f705ea09f26b2c5790ae635946cbd1f1147936563d386b91fc927e64fc8d8d90aa4e2a6b2c13d1b0615cc1c085a10a9636346b28d919b1e362e3d3900d21a23d4476880db1b15363e3d38fb09acb16840728d6502da04c443887a71132360412b8d8f03ee1b2c7c54d8f8d96414a6b2c7a71ac9363609e81e100f65a6ca8e4d8b85ea36260418d5a9b0f17f40178263075d27e62c194371ad102f64fc80bc9b0b3c540418ea69b074b1ca4b4d7fa83202c4504486b9ea2036c4354d0f81ca05b409888711132095c104822903fa3cfa2bcc7ed027a35fc6c18d0f01f613ec2bc81e9069a478410d818313fa0d02687c13d01f6343c2e84d8381f6060cabb813d266e17443e6859109ea0ebc25282c926ba2506aaf89409aff04f40f580f72aee35fa6c0c46508de43426bfc13d03d6079404893370ba21f342c884f512824dd42524d759d923a4c75681f71d923ab40b681032b6534fe0248d3e9ae3036c0708e929adb163cb3185729ad703c46874d69822e05726abc0fb0af6343c6ab4d658d963f8a6afd497293a355e27d85cc9aa7209411a81b7012e353604e83449a8b07bcad94d4188f617f269ec7ab1e0924f609e81d5147624f269acef508f2422249ec93d266d34be07d807b04b933b63d58fde995b05dc076927087ab05bc1ea81309507216c439812e948705bca16813090d73ec401d900c8b0f1ffc3fe938b0ffa215229ac4e10b0d062629a818910d605fa4f4c04700863d024bfc22123da05e233dcec5055e3b22156c083055915963b286392a5902ee2c080ba89a300b4a1444af8a0e55021adc7a71fed0bf63d38f3e84533fac82c81f71e690826104820703e6080c78c4209847a07c40f78f1e829f02fc10481ef03ea3ca205fc0bf04120d6a05fcf2d1fce083483140b79f1a3fe47ff867b1ff501ce0b4814e803334f40398d4d00e62a0c11484d1030a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13fc39b879312e21ffc4f08358893f20e461043cb89fe1cdc3c993110ffe592c09e88a713c21f3c4bc83ad0b22164c8179203004a1c6c24195152cae09940db91d903c50d663c1955102fa0f2a131c72b0292109cb25813d13c2098c2e787c50f9a16442c9858f075a1bd46c6844b0f36477ca9681e323b20a142ba42638e560524213964b027a229c38e89e1093e1bcc37b83ad0f8e0de46c6844b0f3613740f188d1036e17f4ae5883905cd052609e83b1235a1f341bb85cf0dee40ba02dc34d0292016c3f4826306b2108c28981d506420e5c14081bf03aa0b6c193874b0e9a1d3c3a8927b0f9e282451e80a1136a565a289c42308fb04f499b85d10f9a1644a9c83ae86b3098c28981d700b605243f482d1069a04f41ac85cd02721f143e687c90b2228f41d7844b0f36209c4f889b500c609921acc2630a2606fc0ea81d700b605243f4944305a2590409e87bf09f216fc9d085c71aae0ebc2b087c706b21fc412c859f0c0611ec23e80cf0bf90d661bb8d8d08964c0c4f8869f00c6033c4b783588a27016c0a487e9266e04f445382630ba24e842c887cd288659041a685132a721cac1d791ef08323634225879b260627c434f80fb0aba1d8c476c34511af0a544198839115b322c62f864911ad098e02d81490fd2510cb20813d04c61f3447688ad0c8a250421183af0502164c2c6834d1296112c3cd930305b6209c34f927b141202c40678d53052a20cc41c88d799022be46458bed18be3084283924f248a235c4a6494184c622b432288ed00b6164c2c887c90f9a1f142be81490fd2510c1689641069a04f41c0894b08964c0c33289411066263441c960c931b0d4457c8c8b17da308416a898c92831e6c413894b075e15346a981e12762099400d9548915b098c3e6805b02921fa409e85d1115a23b40a4805b0896098c3f49443027a0b441ec87c50f9216442e8894108321e6c2ff9641146b20cc41c8c8b18be1924b5445ff89f24d3c2ff952d03c5250602d81490fd204f42e882630f9a1eea456c42326ea144a3ddc4f9027a0ebc37b8a51277917fe07b894084c7016c0a487e907b24d6499b87bf11da1ffc6a4837904c6549c23e85ff0c061a640ac447d89f211ec0be872b099d098e0a4805b11da0d340a2c7e9266e4d643df813d0ffe35241ca953d028a510c1ec964108961e6c981869f04c6078419085832a59098e3df813d1abe098c16d80b324f62cc2131c5832762137423d847d0ab9016eb208149027a016c3e287cd0f9216442c983ad235a29042118263069a1e844f8806301da3634132c79b0a9a0d142ba93de84c71fbc30b805b0f9a46b42118149027a29041d685b90b1e164c3e487c509fe592cb20834d0f7609940f18263067701fc142c8391b3509960e381b7012e0094aaf80ff205e1bd42b9879d11a1098e03180af01d62824132828504c60d143cb96aa80b71fbc96b813d00b60cec0eb85cf13c206f40e996411b1a1ffc22593030f9e27c4697806301da0d5c067853706b348dc2fe43579ac21a7c23e88ac8677016c0a487ef09fe59041a6813d070216843dd861725ae23bc3d887cb07362f6c4769303067619742e081df03961a7c067833d14362ee43d589ef06ae012c96f85551a710cf62bd85450a82018c69c433b91da4c0c3cd805b027a05243f7964111de1ec41cd87cb0f76108c2e785830676078ca4e84dd276211ec23e911d1ac10cee3f7879b104e4c0c2d08381027a590447792d717b6592c0e385652a5a0cec19e8d6d0f5627bc1abc35906a20d5c2358a3486b31eac512835914860f5487f8ee905e628d2521cfaf1f2a07dc7894a3f868a03fc5dc4a1b819203fa477c7ff1b19131e1bb83790bfa121c2638a1b0d3d1eeeb2087a08f6313fc52093f102a21cda3d0c44b1b190f2e1e5943289bb1ec404980630bf90d661a6805717ce0f546b8405ba5ae51148d687ef0c2e05740a4813d07620b2c27f964b069a0e042d088ed08961e6c413805b184a1cdc37b85cf0cba354c1ac8d2f03aa27c407680d50f5627bc26e84ed08d60f52276d15b1dd20bd451a44dd9f9a3a9417a84dc86b346b447681490fde04f41d8879b104a13fc165805b0e6e1bdc2e7865d069a592c6128827288a354c32293650cca59040f080a327620d1416988ef0f561e8c3d0883318be1eec645405ba35a1e6c412844b25ae51143f7861702ba052409e83b105960ddc27f83810b421cac428828d00fe0bb406a80b300b634bc07687ab146a11ac15c835909da05bc7e64a359f963ba47ba8d89206113b615c835909da05a47ca405b81aa5114b259641069a04f41c085a103d6078432e81b704aa020402d88ef88ca42fa02dca2511de28d46ba945f014e016cab2885a946b3e447d481f71e2128964198af891df0ae41ac8169180d13b615c816f09d923b6b208d8c90a31e5cad445838de61e0a2bac6f5050a026c017454da4061cac8ef42e7947e289451a89631451026e173809b068913b622e8359a6de0d6226ecfcb1f423f3475282b9010a1174a2f44799fe211e4758441781b63d2a1e8c03b200e3fc40b68c0284ff02bc2fe416ba06211a4803415b8772290a0a4c34d027a16843f6816b0b062b9c0a487a7070234f467680e1020a04bc43a885d29ca15d417984dd07421eac8bc41498f4e09fc0e981d502d6160c1a68ae70fda) (ReplayFast.packedGroup 6 0x72c05b809d0cc20e540e585b9027a363422580f79b1a183c3ff933f141d02de1b280d500c601dca17964d233e17042dc87ed12c202dc07b8d8d0c1e1ffc2258bdb015604b40f881ef1e1504b67c682011e1903de7d086cd1f3502de1c085a1016e05b43a7813103da21bc43a8863115e21744828d8d0c1e1ffc981879b17b6209caeb87cf0d3e0cc41bc83770a62033c4b785fd098e11cc93986e301ee07bc4ca8e891e42230c79240f781ee4c9c78b8f371e663cbc0818499077250f207bcebb1d523afc75c825f188d02de1c085a11b1a183c3ff930308961e6c41395d70f9e58b434f80ab06620de41bb8f490a62033c4b785fd098e11cc93986e301ee219c0968105025e21d44558905016e126c24c82010ada3d2a096cf2d264e3ada094c209045207f40fc8f16822f0b3c0bd40e79f4223647cf409d85ee045c17b814900d64d74211813d013a4cdc2e887cd0b220d5c1d791ad03060a04211813d094a01a403b8a3704b9027617b8185029201ac211813d13c2016c04e847d01ce07a43dd812d04ba0354076856124fe04a2096c05b0292027407387bb027a01ac21181e908fa0bdc4f08219042e12fc09640e78ed60bdc035963f01e6039a04ec76b05ee06140a4806b26ba108cb1f813d01f2497404e81e9043a0f96a048d8c813b108c09e830f01390bde0a4806b26ba108c09e81eb05ee02c4211813d266e17442c88593009e12940348d7e85ef01ac211813d03d602cc0a4963f02f615840c38285043d02761d783b10f9a061c2e78a3b1c2201fa035c1490fd6027403580ed009606143b5821f8c2a01fa10dd1f90c1901ae04e806b022f09f41f2406b87ca027409e821f13f207a403588a7096101ae02d809d0ed6597409e8149043e27e40f487bb097e06144f083810b420bdc0f6825b043a086c0da806b0252045a25fc0d701c63da208bc941022e21bc78e8f5f1ec621ec25f4117928224f408b9151057a44a217bc13d00b6052404e821f0ed659744fc87bb030a278412e80d508fa04b62b0812990a20e042d08083025a409489881291ab621d417b885d21fa047c1cb80711c424fea096c12d10b621cc0cd8a358f4a40b24fcc09d0ed6597410f89f907c928960cd813102e2409a4fcc9f904b6109c07349f9837a052402d813d0f7627e4453935493f3109c0a4805b027a0e042d08ae708fa0414097887510ba02ac428812d131b0804812406b9f863f14290806a822f21d401880d7127a045a4a0c19b026205bc80e493d90de21d4431885d2b0a22a62b4811e90a33da43d28f6e822f40940b28116825b1e9409691548f773b8c3d28ede843f027407981d3027a1dac3dd821f016a0ebc00d87cd12791eee04e876b01e605243f580e7830a0974142861504b1037e3dd80df01ce3b7a3ddcec701c642d2131c96f23a103761318f4301ae3b1a06cc0d901ba1eea3f8c56f0ad62bf206ec0e301ba3a323ddcecd01ae3d2a06cc0df01ce036474c4453a252114c89d476b829205ea04ec149013a05ee1eb87ec81ef21cc454819b016d02760a4813d13c203dc0f581e3084e106404e80971b1a1ffc3f6863d072a25e412a81b7046220a208bd1511a7e451204ec13d01ee07ac20c842703c60f940a4809d0c2e185408b80ff0675045eb4d89e11b1a1ffc981879b08961fb44138395066225e4aa388f30d3e4b9c2ae40ab9072289204ec13d01ee07ac21383e5287602746c691f10ae502761c0813d00b605240f181eb022e05ec4f0809d1e8642e47638dc91ffa035c041812910ea1fb442e83952aba02ac858409d8c2e0524b4d84fb0832109c09e89e1070216846c682850ffe35b403f863d0fda03541ca87cf0b225534ade874f03da06dc34f8025013a1e649bd474f907213e20bdc13d00b63f143628fa6822f05ec08b969b02b90836803820d21d51bde766900712d24fd409445ff82e6059c7c840f780b60f94b20964d0ac2061c2ba80f709f60cea2bac8331072317c2b7914d0d8a42d22b0c1490fd9144e97492e11ed113e60b6920f04ad137685a87a5217911f67e487a51f850f960a487ea87972b7421e8afa86af04f44fc91ac84c7037c06c8e9080d73f1c7508f0f00d63f020a4c05b027a229c0a4963f0846098c0f581e90962144c3f484ff0c2e592c9b283b1235a511416582810f9a1cdc2e78851146e12ec6749451004e363441981b72b9620e462f8a2518d62fb46408569028e4092131c423027a02cc23e87e909fe185c9b283b1235a0b2c3e6807f0b9e0084a284149827a229c02d814905a20f643f49641266e17442c984f902ba098cb2e828504b220cc41c8bed190228940a390270d7a40a2131c13d02920f643f493370b221f343e285d12886590416889e10f7610646c6844b0f3617fc51a41498292109c3f7826303a606f41e58d8d050a04f43e685cf114e4c0c225879b06ae27c469785370192033c6a0855c8797052413187ef0c2e13fc213813d13c229041d6965d1b1a0a143ff807f0f9e03b42c8859304c90d66419883918d6317c64089631931098e09e835914821f342e7837906ce1cc416782c500ea052421387ef1b1a1ffc13184ff0802592c4f0879b104e10b48fe87830ed655440f187650316354c16995cb1066127c3fd83e511ce20e46358c5f2aea32621acc13d0fde098c0a484271b1a0a141e587cd0b9e)) (q (ReplayFast.packedGroup 6 0x4f4437887510c62174096811f05da05ec2e681390f9a164413283ae82f70bb42e3817b04024c9c2b4902482f7352c8384179813a198422580aa82bf08047c74149a046147c81241459d223aac1008ebc825b539405380831e61013e096809d009e15cc03d86611b1a549cb2b815e825b02743308d8d00be04f404e8103009e05ec0a285cd0f9a08a41d7817903c215cc3cc88272cae1f2409c95270ffe016c06e865d0cc20e042d087eb015604b44a58d5302920a5451288331f4e3efc23388ac8453013c04e805f027a040c0bd81450b9a05e432e86610832072c1d085732cae1f34a9387eb2836033c0318a0905c6235c13641458ae6549c2df81450fd505e6027805f292e13f43f5404f813a017c09e81790b9a163409c805b020619842d082850fde1fac1eb83d902ba013c07f89fb00fe135c1148fa71ffa42dc49f90b2809f017c09e81790b9a02743f585910f9a04e40ef83af050e013c058854c850f04f404e810300be05e42e687c90cc20a143e681df075e04e43f783d70fd628f42c887c51afe0992114c6cd0d96452a0bcc09d0cc2363404e866100be040c2df848900021fbc3ff83d707b21f3c3f5822902f2112c4c78144845303fc114427f9a9a06da0bcc05102f211ec13f421d8d722d1a081c17b020602749db844b1479040e1468287043a05ec166805f013a1974330813d11de0a7c2e687c90b1a28f44a5844b2c6e579c34f8331065a0ac41d0810303fa0782158c13d075e09b421181cb06ca033c0318a08853f16fc3df87ce851b017c3f54287843a05ec02f809d0cba198409e87cd072a4d640f087eb06ea0de43e587c71b1a112c0fe81b70de6009ca28421d82f60b3402f809d0cc204f407a821d0f9a4d643f583d904530a14919421f80863c6210ec1df23b20eba10bc2b7056243da0bdc05f0fdd059682e8f4b27ae401a0adc097046206da098cec721620a7c7a14103862256aa07bc0d90b6e27a407b8f8d1f5e3ea47d58fa502d20ee427082af2cd903de05b813110ea040c07b90a9200e430c157815a8207400c86090a702060ee415793d881ef241442e84e106560a3433d40b782de05b40b28ffe80bf02dc3f4809d0cc202dc02f84fb0af603c406a85730a62504409e85b91aae01ec6af805b0b42183c07b81e11ad236343ff965723e202ac2a2812d02f63e9c7c781f71e1d05ee1c0817b10de21d443193271ab23d0c7b78f672a7a05b426f8f5282f7066c098816d1ff904b652e8ec681ef027433080b700be13ec2bd80f100c615cc09e85b91abe072c1ca8d8d2cae03da05bc09d00be13ec2bd85730b420e0409e805b0cc217042dc8d572822035407887ed2d8a592c03d8d5f0cba183c09681cb235a51141d887c702ba02dc0a489411f4e3e3c7878d8d03ee595c05541498ae621d442e8d8d2cae1e64a9681b70dea02046f28782825b04b46c6412f820a178c66f412d89f615ec2b996c50ffe47c43e780cf067902de7638ed71d423b647558e9108be07dc27c405f825a1fa405b809d0cc204b402f81bf03aa075c0c285b90cba016c09e83810b4211f43dd8ae7020a0214097886f10c60a146c6817b01aa03b4428860f07ae18549cd82592c6e2ccc34f412d813a017c0df81d503ae06142e085b90cba198402d813d07021684b2591ad288a0ec43e387cb06ee02dc3f684ff05960a146c6825900fe183c0558cbd2c6e03b434f8531019e25bc2fe84c708e65aac371812d12823e3c7ce82011e1d04b64378863025a3b7c9938f68825b21d448281491db604b47b2414989c21262001c169000502de04e866100be06143d0925c80bf02742dc805b00be108c05b87e90292085c190821d072e387c71087ce842f027402f80b70fd219840c380b302f70a140bd821e8293017c04e80b70cc218541428363142d02de04e85c100be108c176865d0cc2016c09e83810b42592c8d6944507621f1c3e582870fda183c96c815d016e085c0a482290d9a3f0a114c94110ee23c43669129226211b44e54149a16a42c47d38ec729ee4e640a4421789fe02cc19d40b786220c3c10b81e080bf017c3f4809d00be02dc2e085b900b604f41c082290f76087470f8e2122a244fca9e87cf0dfa43f41ca8b1322610a3628f84972b2908a626e847d03be07249d88ae70a26041410e91311ed2119c0f89670843b1b3426e405f816e016c09e82f7016e016c04e85c10fda1984114964b0b72197409e83810b420d5c0b6813110ee237c02f81e1235a0ec43e387cb06ee0b2c10e828c80bf05b43668e1f1c4244a4236805f2bae43f21abc0df0702168485a90b1215a372476384e10a3e05bc00181310f620ad443a83772136241481786e3093908a604e805b027a0e042d081df03924ec48d683b106ee0b2c817822905ef3f0c3668fa6845308a40b6813110e2226436691311ed244a49e39076845342b485784610e560f5461282af2149045e8a884e5227d02de11487e90452045cb26813d016e07841b28063013a198447785c10b72197409e89dd05ee0ebcb5c87ce85ef1f2c1cb86fd0f06085a140cecd0f4a3b42114c1172c9a04f405b81e1013a1974330964b235a0ec43e387cb06ee0a343f6821d8dea085e6c681fd88961e6ca964149833604c46038ffe825b21bc43a886310ba22a499340b7822e0d94031942f2c9a027432e8661027a) (q (ReplayFast.packedGroup 6 0x38ca186c303061a1d94995854f12460d8419894330fd9292e2b78ae8918702ac45ac8c3183a22d47a644a7840202aa1e8d0d91f5e129c1e84a418d8a453251ec07f2ac61cdc00f837f02a116464198590946f20cc2c949b9a92a26e43d38e1e89bb43b426e439b8736302a512cbe318be2d2460987d30ef1280684881ef209927ee32a8647191527e68699007040641724f4c3d502d30bcc84f4009a09a45a48918f8502d200224eecf6d1dc24504ab5915293970d1413f875f0c7926561bf8c2505c60d12234c091016904be83b8fc31ed204bc8a7416b82d60d442348d54927b28bc31c893c931f06b4ae34457a8ce114e22b8452931b2ee419f80fe92ff28ec45443b187620eaa4b7c2e30f750ec654583b088bb1f2c3e4845c840b403487a820520c925864b0963318a52586329865718ed250603480650c3124fe1d583b10f96054a004c3b9001124f60d586371a721f3a482c8f10c6a1a4ca8681e091e307ac0f488ef830a5622073c04501cd237e27b94d0861f00dc018830e918730747f9432b865607ec0f7907a915b0c549594357a94a33ba10fc21f06ad22ae012828e86531d343af83289153163ca0e96168f8f1d343af8326863328243e340b7863202da278c86b200d134e27884d2860f0c1c997445788d2115c8ae487785aa4ffa43acba918462d6c1288c9490e726dc568843315b5217621f929090a309a43e747c7ad0e00ba3e2d5632abe06da3dfc56f08271efc5cb8b2f08262ec23dfc7bf0b26103c5b247bf882210545a447bb8f360d123d8c97d080610245ac47a1a1f2449c1c48fbe8ed715bc5d8474f8c92322a387cbb10c962eb218ed077131a3da20a9c31d02a51bee8b3916f1eee40cc8408d2d1dd919ee3a895a68b7716ec20b84a48c1b2ad42058ac08167078c0f280b3085517360b681731f9516468308c6a822f045c7e191450b2241da289c5cd0a263f341c491028bff443c2f1c38922d1175e0f1831303c917462df8fae829b415c7d390ad2136053485244b79f4e12dc85645cd8a260e1c1c28fb68b8f3f0c894838921f916fe8618389213d164e2b78c5e87ab0f547d74591809215b60b68b388a2743fc7e5838b22b5010e024804700863d72163d3bf058e0c3460587ce89b700cc01b80311d450a36adf93ed051903a628980e8800f436c8748ecd2186401c00384a7a1860ad484f445f8ffe035406c837b2cc644aa1bdc0d500b203643e7863d009608cc04b938504aa0dec96f8d0681cf01246c2409588be13e444c889d10b221c404a856d01ce3a942538fb68567136c270903e83370c6427c8257113a066c2c882b9056640422c8c31909f223642b78fef1f2635f4757419b8632095c44c8871008a066cb1a856d85720acc7d940b7816e3e340b48fa88ad315a486c90df21b643a476690c3200e11d429182b902d21c3a06fc0df03e607bc81040dfa0e607e47f4400381be42b484d8ec71ffa42c486c82b5000515a60248045208d15862b58baa817b02f474c8f5905363c4a2a6c6990d1606da187c30f1db5001e0b48523000d144e07280de815b02b47d58f8d1d3a3ea42708002815b02dc095887510ba144c270856d015a3b2a289c03b283e011c7fd40e981be03a40708ecc89fb137c28c44f9806600d40188e9e89bf009ca9844c7898e07bc0fa9054898f3fdc0fd9096897f41748758205200d12e60d996eb150912c600083211a6e384c7158b131bc5127631e8b80893715ac2b78c508777136c2eb43b59f5e436c874905d21be02dca9142098412457481d83b92241082610490310766406a104c3b50776447a094c129041108361068f4a893301d414944978b26163caef447b8c92195c58d4473aac21f3ca5a94f888c7105c267445f82ce05cc818445d8242280220bc6df2b21025604a819b1fe10cf619e81ef03ea413a081c04502050f5e79b81f71fd90f5685490c320ba053484f437983fe3c5a10fc21f22b6118c894437784d200ba1abd0b521861174864433da12607ec7f8412d808a04b219dd04703de423211ec0e50a25082611e82091e5a082c7f3400d801a144a195cfe903ea40aa18cc16d0bfd0c46244800106320c7c18586fb2aa21d9217bc2b305724272006c0e9082d001e00382f700190c3e77e87a91df10a1e7d785c321d1003601b884f10b6148caae800d0e1d045e143811685ef216ca1242b181aa15ec06f429f97120a44146c6e10f9d0a1e27084e9228509b62b78b0084cb0bc45424229856a0e241ea421f88be11a4898417b870e0f520bcc0f506c2544454c807e82ef0e24525415f8ffe1f3c91f96530ec904b602480472031040e02380431e3502760f784b880b7011410f404f813a19846c6809d00be013c081812d00b504e62c294b6825b03b43f789f1136a089c41441038ae6152c6cb405b8206016c02f812d22961b2c85a412d80be040c02d86cd0d8e42da08fcfa71f3a07bc7c7411ba16a41dc0f79024809f02743308d8d023e027402781bf03aa017c3ff8177009a1fbc08d8a0b02b205744bf95c8823f013c04e811f00f615cc07d8a3d2cae097208fc09d0cc23634081805f00b6047c7b586c71ed1047e0bc809d009e06fc081805f00b604f41c085a1023e28940af8f9c823f0274330805b0206013c0df817900be1fac0f687ef23c25b141eb828503aa051425f87ff03ae) (ReplayFast.packedGroup 6 0xcbc09e81cf03b20d5419c808124be4c94b1f84210e9a0a7c3e783670d86137438e87e904da276c2aa800284db2b1c525826d157216b456f43398d9a0c0a040c0230b8a0cbcae581d9039e04dc09e85bd0b42112ca13847b13b61b0c04087ff06721f3a1aac7ab00e10ce6af383ed0aaa13743f4956100071eac001432f8046112c3ff869f1ac22fec923875912f2482c413839d03b20fb4ab0867b0855066e657811f8336047a18dc427130d00c607484dd216a3b343f480310ad10c363d5857486071eac85c416b9c4a1eac73841319e920f5c0f881ef1e41030607a889b0a7102f62b689db011102b626e90b50fd211ac86140898e261ccc51c40818f56371a02dc31b0f5628048744023889602b403c91d50102572caf38023066a0d94a86933f0852198c65788c2804702b48ea957708960204ae595e700f2175c01186631362075c407842903be4cfc098805b2b9646bc03c91d52aee175caf3842d0f3214c43ff92cf09fe1fa40608293061a0c0c05b80e9011205ac3d183d081133da483b9129011220e405e43039f5e03247a585bf0ded04c63ff85510435016e056844b010214c4ae591d52aee01e42eb80230cc626c40eb880f235e4cfc366805a81832a74060855d0eca5694973826b2851030628788df04cd016e0ef89db0ae2292c0748429101e1ffc26e805b0b6e13fc3f480b71e8a03042f1886710ca213c42c83550261008e056807923aa55dc2eb80812b961ffc18180191022109c2108133004e008c1974303815a0204ae58caf00f24754abb85d708961ffca8681e306061ffc5b988c283371eac0cd4303a7620c7c16d8556810302b48ea80791282112c34f83b50c66020419c81df0ffe0d9418a83030f36028499f809988ba1d92040c0ad08960ed40eb869f0c6618c4322857323aa01e43ff85d703be197c26d853501a6252c3cd80270102026499f88272ae2550c3b289eb067e02ac3d387a908de0eec27f87e90f9e50cc4f78bcf0dc640dc37a8381012a28942458fa11fe241fc4e6906c891707bc7ca90412036404c082848b10850eee1dd8ae68f53137427f87e928661bd4189453580f2175c3ff955713d61ea405544db88961fc405683b503ae15cc0ef869f00f2175c319863123aa1ffc99f89db01a61e6c0138099104e55c4aa18765067e04b448984ff0fd250cc37a86cd016e136c3d5909b1d8e415c85690b1056a14d2489c5d711db1f3c3f68395259d175e36e86db2d5a26e2186c0c9061a28e21dac44b015a475403c88ed076a175c1b24217a2a2409410b93f2876b02b4225869f11da15cc03c891310224c9499f874b0ea21d9c3c09459104e1904216859b2ae226340f1842708424f0c14989e90fd20ed4520846f07a21b1450043d1958a2bcc55b84a115b90ed6874800d076a194c1e849e989ba1b1408f498d8ae61fc40f193c30ada22d43618712922702b422588ed0ae6244c3f4933f03c64f0c4f4898d13d611bc4b088c293d7046c05549e98fe2276e3d5856c931b42d487490c308d62582489c0ad089623b42b984dd15ce078c9e18913131a07c4055498d9ed21e9c7c44913a78615cc3f8933f061b1ccc18648eda3aa5432157c2af0a69178ea2c8aa31a91066e3d29154823f45343d39198822f443c2f18fda815b185c22580ad023e572caf3805f022e27cc4a5842b124619843f6955303c5025605b80e9012a1eac4f7819b1f4241fc1149068833707bc601409584ae066c04a47a98e261ccc3d58a388e6707c40f787ab1e491c4e3d580c88adb323c186c30d03e207bc78e447b88f62c143258afe861b3d0c1008ffc822f017c22580ad022e4ec4ac581e30cc215b208bc05f0896047cae595e7015a18543ff830d0e2616e433081170f9d1c4e399861503c6525c02f87990ffe252c215925f264a1d4c441817d05324b9c1a2871313b51cce02f80190adb252c215454b9dc240a483c8f6d00e24f2a077c0ef0a710f5613b96f4863740a4a669078862727a4766431190722ada186c7cb0f920d5c2bd94972d8a018c3f69465141d047e056844b0d3e2fec02f865d1ac227843ac8979104e045e1f6842a8193401c7a5820120b902b622586170c2a1ffc02f83112b961e64af380ad062a0c4c92e941103c61704059c30d06ae38e402580ef142d02b622583112b96579c21687990852107402f82ed0c2e18542d084010ffe1ccc05985c103be23b4025854b0aaa03a41a4933f06364cac064833f00fe04b438d82a9015a523426e8ae7023e045c05587a7077707bc828411f877615b423e87a919d902b607480ad07aa02ac419811b093e4b6c2378c99192632046458bed174e1f943ec8912815b1eac0558833023e05342c980ad08da41ba1a4c74d0ebe26e4a5a8324856716141a440ad825a02dc08280ad283e07bc15948ed88960c44ae587990852107416d88ec861703fc4c689ea8167112c18887330f3210a420e805f0c2e18543ff89e10166078c18f830b0aae49ec1a2807f058a27ae4fe87ec8e67017c30b81d32a1a01d407d80ed0a9f1e6416d8345259e0f6c8fb911d0cf648444f591de8623017c22586170c2a1ffc34f858f0cba173c6b089e127f61454188925d0bad0c463ac9551085210743ff854f0166078c18887e9050a1cca2a7c1d32a1a19ecaad95390fd9149e02c8d9f17aa38146ea8dbb0a4e)))) (q (q (ReplayFast.packedGroup 6 0x1e499c88230896000c3ff869f12960922140c0b900060a0431b863500f225043ff8a2f11d90a0699c800307de02e48ea80791046112c3ff869f04931fb44798187036a157419a823d82b626e431e40b98336000c11e80b90c6a07aa05cc23d2672112c0cd80030d3e07ac2dc80b906ae0cd44dc40b98ffe18f43e783f3017108f63f686172672112c0cd80030ffe0fbc0e5805f13c218f405c868f12f2556ca3e892306fe4c544b740b98c2e4b1c411869f02b623cc26f855d01720cc4185421780ea0f6a0cdc00303364754477419b8006017c477817b80ea4b3a0bcc4b70f5617420a9cacd15621034561414d8302186427f87ec81eb1eac82b40e58f961f2450740db84923542064c0e51b0502c67ed87ab1f89003611e800c813320cc610405ba29a002406d8f848053032401481f1143d00a679c81ef1e49000e014800300f2475402d83652712112c014807923aa016c99f836505b61e6ca86894100061ffc04c81810c3213fc01487ff0006250422591d52a1a016c03c83650f360b6c99f8099030206d44138331066a55dcaa380b10d1e02ac07a83970192119c2c8833a81eb1e9436680c39ea24194100900c81671fb490593e08163198c059409983ca078433180b1062e18cc04c405b80524754abb844b2a1a000c332805b23b6470432f881327124cfc34f874b0ea603d427f8619030207849d880c3110503d640991c10cbe579c9c491db152a01e48ea95770bae54343ff84dd15ce0c0c3f681870c3206d426b888327620784074830f24164d3419f814d02a62b5c07a41538f4a1eac5258467227105365428abd15724a5c55d405b80524754abb844b2a1a016c0c094270c3213fc18180aa80b7000c014844b00b61a3c8ea95772a1a24149e1933f0501051627b8cd50c31016e8ea95772a1a198c65781e5284e016a07ac21708ce44c206ac663033500a630a80290b86000c06a81e1292e185c32e805f102a1ffc225869f2bce1e6414280ab067203d42a8808f067e4ec4176933f1066117418181530fd2051410f8513174d05163d585930ed61e84233814c81eb4cfc05e40ad88de02b206ac0290b8616e46ab81d50c2e19742e0805f000620542d087ff0896543434f958b24ba02ac03a80d506ae4cfc3e792cf0fd203d418e839709da119415c817b1e263e541008fa081eb1eac0a280f50a3e05e420982ed0642218437193ec82f33d848388201203d03d67b290750402408a014c44b01ea491c99f89790c2a563428b868f0c2e017c00188150052079c0f2813727860df40bc951e86fb15cc140402981ea491c4bc844b0052208c30b805f000627ccac687632b16543403180f306fa07a409b947d068903d622586170c2a017c001881507a211840f381e50b7a509ca4b87ff01ea016e02d80aa88c30f44225869f0a6200a430b800313e62054ac5950d01f603cc0f4933f0b8a1184848904d094e3e12230c7ab0a950f4622586170c2a017c001881507a2079c0f285bd0ffe118407ac0f50a72252c0339693147a4b3a230d427292e11ec05e83030a52118410f88330775118651b90bf0f56119c23090ac87a3000c22580290c2e27cc1e8448194c21924546447d96ca19245be43d1902a11ecac5950d01f64cfc36083d087af51f41bf826b84d60d121e8c397063a202c23283bb8e9e317a1dac0670a710e5e81a8f7b0402420a1aac3550f56424482682011f090d567b69029040241e2004c0092299044e0898150867303d429c430389ba2b9c0f78303060f1eac51a430389ba046c3d383ba854f4f0c140c0bd0155044ea3d86fd072e0b2460541038f4e414204ed261067e1c6a035c30321d100a641395e70eb25632011c47d0f4e33b2001c02303ba000c0c087ff13fe01ac4a0807923aa18644ec8d4f036a135c8c784ff0112073c0ec813f242e00a408a811302a20a3c225894b0f3610ac49182ed01660a9c41383350d1e02ac45a813112c2040c28e809d0191040e12980d90206426414080c923421e942b083cd0df502ce65795e7066a230a035c02313fe077400181810ffe18542de941101660064408932501821d2c3a687670f02209c90587cf00d610b40ae844b07da0cd449187ed0e3a0a1c09888b5060e0274129832e813b1474291809d1d610cbe5cb8c59182657ac5a443078d820322143c83907a102ce2de861513fe07740c087ff027a04dc16380b30d1e563492389790ea21d6437f882707da248ca3e87ed090249ca059c13d0c2a50444ff81810ffe112c34f95e70f32111c21583150165000e2258023000613ecabf85730a8215142b995cb2bce060427d86190b7a27fc3cc957700c601d43ff813d026e00543e783ed2ab61fb4143947d2da6221437f4287860e302a136ce710f9d000e00180230302186427f81cf010102261d187ec8103047c36284dc8007008c225942702461ffc2d086150b8a16f400180812b1a491c3ac91ff12f2482c413839d039e076407480310d8a0222040c003004616f42e285a10896509c09187ff0d3e579c3cc813d026e073c0ec80e90112020492f93250ea61b1426e80310aaa030e0cb83448113047c1438e71229a413484887e908de1f3c061916907da0ee41bf82692245020601181cf03b2112c34f80030b8a1684a13847b023602242aa86c50061000e01185bd0b8a168422594270ffe) (q (ReplayFast.packedGroup 6 0x57a0a2c1c50386470206cc0090b8a000c99c82350d3e18e42de84d3090e044c00386150e6e019c411815b038a1ffc3c18a2f14262a1c3e74007801204f408980090b8a056c3ff85bd02a205ec37a800326720fcc0e293250db6070c3958823046a1fa430a85a1045e06e40fe9411028a117c34784d3015608f4003827f01b2066e4be819b013109fe7bd81f72069001e86c8006847b1efc3608f7c83fb002400193390ffe16f40a883f3022251f408985c502b605ec3a987ba82f71cd437f839f1815044e004813d00121fb40c089230012000c0ad87ed0ffe17142de81132672208c11a81c5038647043c1817b0d1e07243af96d70f7507263e783f32a5905ee0048003104608d408887ff0ae61a7c4c789b912f2594c2b2415b80120604001815b0fd205ec41181c903fa1d343af96c51c722f54ab6832483fb000c004815b02f6072430a85bd03021ffc3e781fd03860c8493982cf2d260d8c03f41fd873e0b2c9f641c9800600242de85c502221ffc0a8932d26560fccab0417b82b61fa430a85bd0ffe4984413874b0eb61d543cc87cf02f625c493994b282f71714088932d2656263cab0415b8ffe1fb40e1815b074a0ca20adca210b7a06043e7839907b5040e081902481ef173c51d85ba81b311b42338f708173304411e40919d0a1e94738403fa59e248c16189ca8013002427d9497001200fc02fd1d52aed00fe00480b90392000c004815b01220364216871d02f6062c33287ff129603dc02f82e313c209fc0fe87cf08021d9c2be82e7050e20e41978305007e0b54af58280807f1b4c5eb8c17171a30643f3803e85cf20e41734305990a486c60d42e786fa0cba171c5b90f9e0a0eb62941a850312bc5cf427f8bce23c20e4c009017200240bd815b0e6a50ec00187ff0db618f4395809101b2208c897894b036e09fc01283c683371ec45d34091812200220bdc00909f6504400480b9000600240ad80910ffe1a7c3cc817b06421f1c165894b0c7a54b40db805f0efe22aa0bdc0090006056c048869f0a8a1e64af387ff07de072c4f093292a5a1dfca0d807511ae5b4a0adc00900be05ecabb40d9abce02e6347857281231a6c2b94009801202448ea800308d2112c004800301721ffc27f80910c32522431e87e92672208c0e380d90c6e1a3c31c81ad0f9e4f0c49f947d2c0e0c5c0af40d98ffe18f406c40918012000c0e487ff000602e4004844b2672071c411815b0376024427f89e1238218f44a581b700be125c347863912f251f42e784830e3620e44f0871d016a160c17396ab0eca0b8c18c415b800600240e480030012112c99c88230ffe27840ad8317060a0a020adc0b900061ffc4f0863d0012112c99c81c710461fa40ad868f0c7225e49e1893f07e651f4b03415b80061ffc4f0863d0012112c06cc091129606da01dc63728690026001803b001218d405c84ff196607ac00180b90ffe13fc01d86192912002431b87cf045e112c8ea8cb326720fcc34793150c6a18f406c948702b6467c0cd88110ea6109c114d47d0f75066e0558839032f258403586cd0fc1056e41187ff0c7a108c1f9947d0e362a4c26640d9800602e4004868f0c6a1c74992872b06b1002622580b900061ffc27f803b0c32522431e80790fd200240e586632a4a4e241d8894b16d9002622595e70d3e1e6405c80030ffe13fc01d8619291218f465987e9045e066c47982292a5a056caef855d0ea6065c004919f0689002606c9329062a32bc035830d0fc200220cdc3ef03d503de08e828280771ffc00180b92672066c185805f104610b42d0844b0fd21c7411780f70c6a072c2dc85c106f608a418e833502b618f4000948f0692175ca5a8d79065e0c3c67382a917425b44249803a863b1ffc00180b908964ce4411819b061603dc31a82290b721a7c33081cb00be1fa41ab81450f9e1cc49f68839146e144c147c833174d08a636d872b0c7a056c0a240f78ffe000c05c933903360c2c02f84ff01ee18dc2e785bb017203dc99c882300061ffc4f0819b0616017c31b85cf03d6112c99296870de610ac2b282dd050a284a07bc19b03d602e400187ff13c218f499c830b00be208c21686170b42112c3f484ff0e3a08bc34f815b028a137ca9681b70e561cc43b38883004a51443e2828f032e03fc18a8287063a290c41c8229072e1b1407b43978d8a1742114d1690452443a1becb3f16a22cec1b78442863b20e4187c56f065d0c2e1f983ef03d616e43e7949b03490a0e02f8b8083374ce400181bf13c2185c4f98019089602e427f87ff03365a4c395873100fe03b402f894b0b760a644bc869f03fa153c3c1419b80061ffc99c81bf13c218f430b89f31046112c4a5958b11de01d402f8145132a25e20a2c69f09be54b4b328882801311ec00440b9800602e43ff819b128201e48ea814503920a0c3f692cf030e06d449e4283889602e40cd93391046000c8ea8469038e07248e087ff0d3e035419a832d062e0d5c140c94b0ac9066e05c800303924b1c001844b0172071c048819b0ffe278431e8281061606dc02f849712f24b3c14185ce86171ffc3f683f307ea1f3c02f92cf00ce0b2416185788503000c3ff89e10c7a112c05c92c72bce18dc34789790b9e263c02f8281050701d4141837e8503017c9674249872a10aa05cc0b923aa0a0448280b923aa) (ReplayFast.packedGroup 6 0x1a2c6c64097823a46e42ca88010162184c307861104520afc13c88110fda0bdc992834910f218f43a587510c7617d42438097037a08ca04bd12b012e01d40178269286508ce40887530e9628fa114c11d0b2a4c4c320411d8452031c114811d032f4c0c6c6411d8162183c1148caf001a17bc2fb8233037a0a1408e81a50629047665780ab04fa20e40cb849b04aa0474136423383c6562c1aa80aa845302c400687fd04f220443a58751045208cc1ad85592b160c362f881e30c7a0c54b2c42338452204413c87fd016217bc2fa888304660ad631e831504a908ce0068811045202c42fa88832b16078a114c7ed10221d4c3a580b104f21ff43098611001a08a4119863d084206f40db8097147d08ce408874b104a003421081e32b161134a3f422990221d4c3a582790ffa003435192070032209c1f681e30c7a109c12a822882cb156c18e855f00a214da0aac7f1022b115c5628ae9156e2bcc5e58aec816302c407340eb857e3632058c00d0c26511c30887fd04f22044a4b857b0ae61d2c3a980f123720d6c90380b1084e12740f140b187da0d1a047c6132c590036047800d03861a343f4860f016226e408f8361195d02c6047800d0746183ca3c8115242e02c40ad869702a9023e047800d02ca03b44da81870c2227f4ae48d8d05022042047c60f02ca00343f495dd056a047c119808f01d60c3405a423389ba047c0f18233065f1ab418242b582ca08c6078957682cb183c0068231030e18443f482b5023e577412d89fd02ca32ba15ac6110e5908c611880b1001a1fa44dc81c72bba035410c87fd1022109c210874b026609040ab83452c9d04ce903955b179e04ca118c1e3016203fc0d1800d0fd2035400681870c2227f40b2c889102102c60b2800d01620f920b2c6970ae5039e2b980c7aa4e3632058c7e909f61ff413c88110e961d442bd857300ea1a5c2b185f111d90036307800c807713640249240801b53b46c6803b03b200ec0e988110e9600ec11080c70432003412085f302ae0d242138344801b031c01d8611292e088410c805b10220c7c3a593252b7609e43fe85d30bde17d42fb920707da109c14f8fb501ce02dc00681ed07ae040405890d9056a2104431887b02ca052cb44849a81631b1405886cd0bfe08c2110c429276100ee307803b039e088213ec32f1ce50886063868d06fa32bc1a1827d04410df601d837b84f20d863fe831a868700ec06384fb0e5a55dc2b9806301e21a5c120810f1416183c1a143598eae1d842b14343a42e109c1a1434587da0f5a1a1d2170be60e748f48d8c84fb1a646c642258f9e0e744c3403b8c1e00ea02dc6970ab617e4120403b8076034402d422180d61ae4171405b80761a5ca9383608077016c01d80c703c608941be405b8076031c308861310221fb40f1822501da2ee4140403b868a09f4063868d03da1844309803b195e078c12d8bb91b1a0a1434c95c900fe08841a1805b0f5627721a2c0c703c6061430888110fda1d2c3a9825b17720d1213ec0c704fa078a1a1c7ed0e6a11fc1bd4117822e08c211fd3192b4a181a118cfdb139e413210cc23f0bee0912063c1c706b20864118839f018e0e5cabb8342873f0d6410c823102b60e5c1a1c6110c2620443f6874b0ea603145dc8342872f0d64118837dab9236321acd4ed06b10dee966860686b30d6434b83619b1a0d6e3f6932510221d2c3a8855f0ac6506c26596aa86b306f40e385730c26184407f8d8d0fda20445dc888886931ff4408874d0f9d0cbe3d58e26863b156c18b92ac86333f44779915d0536441218bc75d0eaa157a18ac80307e10c3e18786690cea3232187d62718d90c369948cae861720bc4524305a2ae2b3c8cd42f9906620bc59442f7a64a56ea173c6a10d4a1444ac642e3a2a61eac8cb42af855e465c783851f23150ad617b909b056a42b20bbd16b224a3f748888177209d0b3e77285210a464582157c2af1df6147478142af8a42148c8c342818e961d4c1a1427f9f4e041482b423d86c60d8403f422f8f3a432c13182690689087e20a840918510816547958c83fb54244b48ec2839300cc962419b8ed21dbc542417b95ba2adc56295eb15e5057e4be8b92829b0534635415b89f655f20a6cc3108062eda0a2c5c101b1044e263820482230d6c7f440f58b020cca06ec1870c31032606480dc81b313dc98c84172a8502ce28384b2807715cc06a4031801203d2008c7ab1f4d00263d590a5215a3b1c15790b0800f0caca8d4003a606000c00481c100060024088800700760044347894b04a900460088233006100ee00480030222060400387ff00761e64347807923aa1864abb81b509fe0d5c2ae8485016500ee004800302220604003813f038a1ffc01d96c1294a03644a0893c81b3000c99c82350d3d00ee0019339046a002400380318ffe04440a6898f00764f82003c003001204443ff85bd000e00443e780310f321a3c41383f304a900c63ff80030012001c00881c30b7a1f3c89786150b8a16840a281c50222060411782f92256304403a894b027a0f6c20b95612a2a0c8406c8031043e066c362917481b30c843df90bf146d001e00485bd0ffe000c0a2815b02264ce4003823510461e0c06c868f03925b14abb835681b3056c0018009028a001c3c19339104608d42de81110d3e036431c86dd027a))) (q (ReplayFast.packedGroup 6 0x515400487ab062500262db9057215a3e9c85a816f001100c6003801102ae17e400681dd0be6008c309860f00e608dcae48231013a11bc07481ed0fd213fc3d58d8d0b9a1ff440784210852109c3e7803101b22a8c03084f913de02dca67803b22ca3f5c1c4910a816f3be48b0910905363f5204ec0730462001c0088237001a00440ee80230fd205b427f82b1000e57240ab85f90bee17cc02681ed0c26183c38e8d8d04da1ff440784210852109c44e87cf00622a8c27c809d0266236415480c500fd02762298319229e207443a407380461fa400381ed002217dc00681dd009a17cc2fc8157012a15cc27f861301fe01fc165807301921eac2e687ab04da225c43186b903fa3e1a039c6cd00e502561ac822f0f9d01ce2e3812e8063575cab04011801a072c00381ed00461fa4309860f001a174c0ee81df016e040c008803100e642d47fe8ec71f4e147c4e790b1120605e2039c1ed0fd213fc0398061818a2ee2018c5d30fd202dc00880e90c1e09b444b889910f621c401880951fd23e3c80e8061276a240c807409592ee052c0848f9c80c30524755403181d21fa405b826d1132216444b887b0ba61eac11080611b4221ac23c82cb05da0e6c903803080c325dc06a8fa080631eac35c904e802303a4008826d1132216411287ab02223fa42ed8eaa802303a4008900720ba09547d740118f5600447fe905704663b1a003c00d0396001c00686130c1e00c433187fd2c59017641c849a80632004b1640078c1e003400395770ae603c4a9391b7136209f42268128800f00340ef80230c26183c27f803100ba02f4003804b0bea01fc03087fd101e197c2108429084e481c50d86a315460272030c05d000e003430780ea80bb00c400681df01d2008c3f481dd016e183c2e980bf0ffa10a4188827d2a4e1fc49819207073605541368897113221ec42c822100ba171c0ff405d89e20bcc4bb8fb6806300340ef81dd00461fa4309860f09fe01d4154873505960b14a2a805d017a001c07587fd0842109c9038031179e034a018c0070bea04b401885312a4e113441c8060806313e405b80310235018627c80e9016e037c3d5809502260184104849517d103ae114866280bb00340ee860f0ba6017405f84210852109c0cd8287085a116c5258114817f198cae982f8815b03ac05f8a9103f60de202ec17900e63ff413f90ad00ba4292039c7ab015a401c86180732151027639b87930139046e189811a80c30cec0308113a11607bc8204007829e001c3d584be81eb063407a4023801a075c01185f30bee17e408981f109b9044e01185f90bee17cc08981f1aaee15cc03a80f106b223b20b6c16d02e63ef2099c6b92291018602480608227008c2fb86b9060904460b3826d112e04cc43d89771d41008e00681cb001a077430885d30046137408881f102261e9c2b69581000d044e0899581018507c626e949703e2415c7d38977110221a415895770ae603c429895331e8507c63d38ed11f6225dc44088692aee25a40788f50822340343d38ffc804700340ee861100460904155811103de07dc12b4111855604440f887a7054d0aae2b6958106550a9e08995811e55090600681dd0046040c1534133912e226443d885927a6052a081d5770ae603c434b824080470034011810303be03a2081c1030ba604cc4bb887b112e059c136425785fa03c42bd40d582ce042406a887d10f6216444b94e706a2095a153c5732a4e09f641c882f15f5040e183810284db20e412b42559d9a08ce4bb86812a5d089644b889910f6216411085db1fe225dc7d042219d863ac408480d483ff40944e78fc283eb4a242ad41a9945e32ba0b4d04d22d20aac89141559d9a05a485a414f800e1eac19e413389ba2b9c18181f50bee0c1208fc7ff16e5047621c885c8177191c05d40eb8316053a073c64d171d03560b385de81730d5c18b40b1883206a204bc4fb09dd0206201969880d728b481b403f905e06ba006c00d01d600fc03587e90c1e003406a403f81ce003603587e910221d440068595237219042b981bd01010036307806b10220dec13c87fd0fd2025c00681d3038e08cc9038395084204ca006c06b0fd2025c08f88110e96183c1bd87fd0c26003408e80b1084e108400c8825104e078c05c803e823b025c40887510e96003408e958b110617d42af411d90221d443a5860f06f609e43fe800d023a1564186855e823b183c1bd881104f21ff42f785f511060ad40f140b18d461aac182409780d620443a8874b04f21ff43f486110af601d447685ef0be25102035c60f00d60dec075811d0c1e01ac1bd81cf012e1ffca9380b10f961f24a47849b195e09b208ec60f00d60dec05887ed2d8a031caa740b1812e4c0c035860f0ffe17bc11240978c1e01ac1bd8d8c80d7025c0e3811d001a025c0e980b10c1e06640aa8caf00d6031c9e180ab05c607d40ff8f3a82ab003404b81d30162184c3fe827904420554b1680bc82ab0474408874b104a025c110835b0c1e4c94a2c831f0fda02c400681d3084e1084a2b844d02a908ce08f832f09b9047604b85ef023a1a2c0e386410ea220446c6411d812e071c00680b1012e17bc2fa85f7023a074c1199527054d08ce6c6811d83a62044992834904421d2c3b3831f110602f43518827085a0fb42138286812f047404b80ea8453) (q (ReplayFast.packedGroup 6 0x21fc21391b91062037a04ec367069a31345938c9f0802197c43f8427170a2f4c16a85a511ce22f496e93251a3d02066c68009000e03bc2008c4d164e327c68b866d086206342c0864706660dac2138bd28013183c0038009007f275c67f40099b1a0024b11803e80b710f45f5403f8076184c30880ad084e10a404e941100b60362004cd8d0076588c0038c4d0c222aa4309853901f208f45c282d50012327c05684011a2e191c040803f043233940c5891d018710bc6074081800e345c3088aa90c2608f45c28009193e313405687fd0c1e182419b8c0f254a23a442395b919ca1a5c0b2808080db01b406a8b0c8077030c4a5803a81eb03d4336867719b903d658c86691615030e061803b0222183c0038c752bb2183c61b840119e253b4587818d0116560c47488471a5232c2061c03b0222576401d81110032183c3ff831b2a4e184c30880070c1253b408f96370cca17bc2fa920706ce04843fd80f51912337458c825308621e6c045812d1a261b543f28427018604be3298cba8187022c58c8cdd191210045e28bcf082e1f6c1e2812f0fda4b3caad895f28060b0c06984a324563eb44e581311a22030c2d186e90f8104be5e2871d0fd24314407842915462dba096c71525e61c746888491197503d620086470f36209c21680f5161656e42138429129a2b2c55f925927ed04a621693388243307c61f8ae3185e191c93382531286254458486ce8223183c003812102220452090c0c900750446088803b000e100408dc117106e100400387ff164a312c68a866d0862191c07a8367240e4c0a08bcc1f15ee27ec64e8c89031a19b43e985810c52211c4ce880d0f361cf4413842d121d045667e8113906e31d2088d4ed007504269fb8b508207304c98b8c1a81ff10cc25040f18e5651ea01dc03b0842363206fcc1f15ee23045ab8ba518ba31a421f80c48077183c6c680cd0b2a588c32f956f10224c943a895bb10f200ec32085f5034e06ac243802f04d2113414040cd884e183c00380cd01be275c077c831183e322457b8c5d087e002a06fcc9f19fe313468b8b27199a564c5e940cd8852109c30780070c1202044eb8609000e183c2138429010203644188a47183e32245ab8ba518ba16043bd82d506d61f6c2838911019a471206cc60f000e20c460f8c892c525a945ab8ba518ba16044e1877b05aa0dac3ed8c911222139c8e24081993e33fc6268d17199a2f4c5c285810fb60b5404080ef0ff6037c47240818fb6141c2c0864901b2189c4e189a71a3e1224040877d289d03be9528c0e81d720dc64440df955203348e29673181d0366335866919c901b60368afd16021dc44e040d5960a0f3c59040c9857e072cae940c79606159c58540c58f221dec16a93f7028649643da89a481831dd425040bfa52646d205ecaa9105a2a92030c6471a2900463258cf0800f01840038011084e02de8e3919f124638e2008c00700c200446c686db0dba1844939860f0eaa571465786630121023eb1c881080c3183c003806108521ff4308919f084e1084008809d015a023c3ce952700b602dc2f785f70bea1a2416388830aba54b446f86ff014204a413e40b78f3a1844056855b063a157c02884cb0ec614e42268075184a0d2a02dc697247a016c3a881cb102102b602580ee811f001c03084290c22023c04ed19f01f20ed4b2e408f800e0184214919f0c2203043fe831b013a023c2f785f5240e0034992881105ee078c3a587510ea6121c0508aab0696209c1348a130d4502863fe807324e61fb416688ec801b109c21087fd101e197c351879b001a209a047c00700c210a48cf87fd00224c0c02e827d011e18f40ac820d0d721baa047c08f0159027600380610852467c30880c10ffa0c6c04e85ef0bea481c05081cb033e067411a881105ee2aac3a587510ea60d2c24383768143588c21384210ffa08640f1880f0019027603080070852467c30880c10ffa0c6c2138421002202740e5819f033a4c9440892770e961d4c0508247287e0d2c2f9841710a200ba050c05d03da174c198822d124605dc3558116813b588c21384210ffa09148e481e30be6203c3e7800d882e00345e7851880c3031c03040958cba0812030c60f00c208a4030803b0eb257146c64061800e018400881970bde17dc35187ff195e198c04a80ab0f36252c4138335065a0cc445a84df13ca22b43b2842b0f06575c0a882491072126c0b4910f04be448a04ac18524b901fe2b7856b195501ce19b83310e350186a768d8c808746dc331403f8d2e07d201dc5952ba90046a778006801b0cb419b87648013184c04b4007801a001c00889b909f6525c0ee800903961f243e5812109f61d743af857b046200c60508cbe8047018c0724011801a072c0038011001a183ca4484ff2d8a2ee436d87552ada1fa4004805929125b14a4d807f0552000401b86db03ba075c21389010af6533c2938db329221eac2b893f31b25004600681cb001a183c33195d31b19002600387550bee209401f4007801a075c00681df001a072c003801102ae00340ee85f70be6008c3f48031001208dc11895c900761eac6c684571bae434c8758421084e20742398179175100ee85d86b521690026006801103ba00c400381570bf217dc2f9804d00461fa4309860f09fe02542b980ff177201fc02187350596) (ReplayFast.packedGroup 6 0x32c3f68187012e28bc65782b0819707744f0812f001225043a68811002a0a745178caf0139005609782ab09f6077400480cb0fda03744f0823104ae0052065c173074e07743a6881101961d7c0ec8325035205a436296ea835307740e1924682e704bc00481dd13c225043a688110352032e0ee8e250dba1b7c09780092cca39946ed800109121b6c15480cb1d0a1fb43d396d7051a3824b5882248197000436e86df2cca399426c8049019600dc3f48e3502e64a1415c924109c607b4704933f07723692158c1dd01390aae0ee809d0d8a1b046ea42a99bb611bc71241df80021b6c53a8a5f092a2a5a0eec1dd03bd09e627d96c50af5077e13c87ed025e077c12ac6db0dba099a0efc2791c7209e43e583ad025e13fc3af874d291e5224004861903be19841928254854f000424486db105a20bc6658b8317a20f5468e425580121d546c6842b104a000c413844904a909e60e582788367000424481b329521ba4a554279825e1fa414686dd0dbe09e427d96d700120374b3285a11542008c0ef941102034a7400084890ebe1b6c3a6829b064a12e412b823114160404b1e8d2b1ae635bc6bb808508de283213cc12f0fd20a343a686dd0dbe0024b3281df054e0b34b6b826d04f2471c92f91d506c90a9e09787e90e9a0004244875f0db61b7419289b9097252a4a5586e91a325b5c136425f8652000436d825e851b000424487c90f861b6c16483a105190a8e00086db1a76379c5888e46825f1b7436d94a3025e1faa14dc0cb1b8e03846984289800212243a686e1059244da0afc15f12fa2d1459b428792da3632140c00109121b6c36e8ddb1b9a5bec0d9880b1a3509fe13682799b1a000c64b88371a4109b6b7e86cd2df5099e16596ac84bf370c6e68d311626377a12bc06900c615ea12ac10d15ed06160c28bf084934c945034007800e000a123c247102509063028051048102f618580bc848f00243f742358bf608d2122c60302fa1722120c6010f9a284211ec58d0c0508de39591c2846b13cc23142338ac24d5a117c07514d908a665d856719b908963868d18844317542ec421d84ee1dd417f421990722f4a10bc217194615bc66b42178ad61cfa109c57322ed08364e99266841715cc08a42098ace586a103d48d0fd501be3f3806e8407125460d41ff8da659da0fec7950982280a0fdc2a30e621c5a0fcc7df0fc6326a0fbc289132d07d63ea821283e71f5c052414f8afe1f6c0a741f18fce0dbc4c141b18f921f2c0d895b0801f1d54007856283df194c3248c7080c3126c6ae40118022195403041e3827604f41ed41d38f961f2453841aba37e01ec10b857a833b1f2cb5c83ae82f305e44fc4011802233f2040c0811f0240f410090868103020479d82031e4d05de6408c1708162e7208fc177023e101c2088ac2818f1fc40634197832e06720cfc4d104cd06163658184832f08740cb419d843a43c435a90e682eb13d498c415382ea054a0cdc19b14ee066c3298a608337195432b8a56832f1b1c35890ea830b1b1c82e417982f207cc0f7903a82f342140fc8ff0825b04b4641866f18d905de5628af908162b720bac60d08121054572416d810605d20b4cb5f08f903be2c785ca80ff01fc07741658882022a0add49703d5046e3e987d10faa2eea08bc117023505664178c7e82ab2d3454284951691053e1b584030e89005e3fd8016829720bc6444149905e307a0a1c82f174904ce5cf8973172d04c641c8d0c825f5aaca0d411f95ca100c5664115823e5aa2088c111022904861ec8d0e8237046c09086b30d6e464a08dd0ef21e61abc87441178236045a08ac1150d621ae4877412d8cea19c4632402f85ba00ba090d1970d92467208fc6c10d8a1af487341118d56044208bc1170cfa43c208dc6a70d5a1aa487341178d7e1b0c8ca4115a33a1b2c87941118d7a1b148784103a5ea318207fc0ff0caa195c65840ff9996194c67e40ef999a159c67240e987120bcc59740df8002148c28e8d4281b3239446588e7252609dc06ad1b52c920e4a064c3bb0c96195c62b4081840e082c7f940238002139426c8e688013002401180c90102255c32f80d48193002401180c9010103363ae81b1245d032632f8a2e8103008c004808104f102de323812e810307740eb81cb03be033400487c90046471c36d87c3084e0a7c2108001006e184430783090eaa1f2c36e86df000e182404081af2a4e209405b80c9099e17dc07494bd01b21fa425c94a929560adc39486e9049a2c7a06cc6db0fda523c38e96a2810303bc0408c7516e22ef467a93f901fd033601180090eaa501c21080cc81ab21e4517409d9ce21b346ed4023804600244a5809c8193549c412954f02b617dc0318a0e814318d4b4a40238012008c3aa95c5013901b61298b0e8047183c00487c30db6001c20080a1022a363408b80c90cca17dc34a8663195e01b41298ddb2a1a074c0e7958b037a008a036c06d163103266c69683001102860048755280e027642a81ae8077012c028855a801b29ec630400980121084004894b1b190026004809d2a4e1ffc01d861129da1e6c98188270bde17d490380a1001a4c9204ec00901920274004860f000e100408d8114813b53b40044081810220c460c866b020502064188c148013183c003803f007636340048007010255bc04e84010cbe))))) (q (q (q (ReplayFast.packedGroup 6 0x30d2000c03704ae00c400a874d102200dc007804300b206e492380230b420004240864b01be296a000c03700a205cc00a804b000239946b38e711a8e11d41564023802a491c020803700a2012c0268069001e000465988b10045016600a8041006e018c034800f0f9227840f48cb311de5a42021c0150002010401b805100960134034800f039a06ec4f09247195e32cc011cdbd1cca36946b38e710ba608040c44015806e0054a4d87ec802b00543a68813006e018c011800e808300dca4d87ea806f0104021803704f21fb2021c7ef0083003c01b80fb00621d340c1881300b100de0078041008612ec3f6800f008603e401b80310e9a205c0114043806e28bc0188a330082010c3a68817001e1d7c3e5810107520c8c03b81cd0112037c387885f043e1b0471f40898ebe1d3419187cb0752390c71a816b1be65b941c28b3480ef1d7c3a683230f960ea44f08d79195e390c712816b1be60bc459a40598eaa0a1c12e4043806e28bc0188a3300821fa43a68817001e1d7c36d8043074a0734191809d0962032423282a280871d3440b800f00b203cc0114037806228cc0078041037e07440ea804309761fb400780310e9a25d49db88130c2a00dc0d886628087003c0e881d500b21b843af874d064e1b6c3e583ab0522010c409815e80b31d7c3a683270f961b6c3f48289102612c41d7815f0545010602087ee80871f2c1d5938d000212247098d7b1bce34ecb7680e91c59010602080310e9a205c3e181d3145e32bc73e86c71ce101063f5800f2dee01dc018874d1026000424487c90f9606fc0e8966103aa198cad8803723c100c602080310fd900de3e18036806300c4004800f002a073c4f0874d1022003c8ea8022808300c4004800f09fe00540e789e1196500de113822301c900c63f587ef001e1d34b6280151022008e3aa828723c100560eb800f801e38e40078015025e000401b874d030e1fa4166881301120e94018804309f603f4b6b8097036a135494e804100460a0402c809102ce21044848155027a553c29880011282174c0cd817f1cc902463628da48087010c044813d0e9a00c400a8813019620e40574043825e1fa43a6803101120e9400a88130086183c04880bd0006028441b8aa4812304bc0c3800f0fd200543a68813011200c40218615015a02e43078755074a28bc19c832903ce237434f8825054e06ba021c0cb2c0228bc65780908063022400a874d025e204c00785c3038a00c427d80fd01ba010caa74031811207141d28015001e0b343ae875f03b60ca40638135285e00c41b240c7802a02241d2812f0b861d3440981db0652198c3af87cb038a0ff40c3800f242e580407f80ad01ba02e406d80cd02a6031c71f40ff811200541d281db0652003c16691348113005400787cb0db61b840aa83af165607ac007812f29de1b840aa8015001e06743a688130db61f2c1d78b2b01fe02241b1812f0fd21b743709477001e0b340c381b50242013c1368a9a811300543a6812f1026003c36d86e10f9605541d78b2b01fe022406e40ff802a04bc034861501fd0556007812f030e248a080c6db0dba099c3f640a18db606cc648409d8ebe1d34191800109121b6c7218e251d0a37ccb5882648113198c00a80ff01420782007c015025e1d7c36d874d001e02243f683a50646040404e84fb292e097c25882a30d8a000436d8e851be62c4c6a3409d82021d7c3a68015001e02243f683a50646204c0aa9247013a1b140b496f11b8505561d281c1013a1b1412f41018ebe1d3400a800f01121fb41d28323102604bc36d85c3038a076c331825f09620a8c366810109f615cc8db80dc8203000436d8d4329522c4ca554089850604bc00a874d1026003c3f4948f0112526c04e8a2f019102be4b0809c811300043af87cb0db61d3437085c3038a0ff40ed8327205e0ea40af8de71c2634ec1798154801f0054097808909f6056c057812f0fda022427d96d71bf21d3400a8813000200dc244875d0ebe1f2c36d86dd0dbe15cc1188257292e383414d832705120ebc12f84b10546119407f85a12a1e59940078023020218d446e81a50d42054c001824d06be0bc417a8d3281ff1b8436f866314260782057c0150e9a204c097800109121d7c3e586db0fd2523c1d594b51af20c8ca678b9713da2e9c5d089e12a1e1974519897d0fa22e745cf8dcd0d724bb2044c0150e9a204c04489b9015e2784065c0ff013902be04487ed0e9a005400084890ebe1b6c0578327051212e425886cd0546279c0d98a84815f04bc04487ed030e26e43aa874d002a204c3e487cb0dba1b8436f80cb0c1e18440ef8663142646dcad895c5099e17dc8e2845d04da02bc4fe40cb825e02243a6801510261b7436f96650302032c36e812f011226e43a680150ebe1b6c19193b1017219740d98ce11a12346466085e91a21032e36e86df025e5994044874d002a204c4a08a33019606068ef827e819726e43a688130ebe1f2c36886db0dba0c8c1d793b1017206cc67a8ce11a12346468e8cc1188a2f24542886d0afe1e3c3f187f506d658aa044c74d002a204c097800109121f2c36d87e909fe24041d582551af2533c5d2950f0006363200ac015019604bc0c082ab053a1fb4044892282e7000426c84e11cc501e603c8364819707744f08015025e00243a688111282) (ReplayFast.packedGroup 6 0x47c04b8029045e0cfc04d404988961e6c0248099033a209c99291db03961df400c87ff0ba6000404195cb030e2c242b980cb0051020e3be85d302fe1fac92f877d0df24c943ff91c7235e0332024c1a70f36209407785310d1e01245eb883917bd01263cd88250cca209c0db8049183220e461f40498ee61b4c0a387e7085a1fe4283858512e619244a48947129a246449a87af130622544d785ed06e60dc436386cb0092567c2958525042a1234041931b264d06de60d81ad90723112077c1a70f36209433280ef0ca6182c0d68c1b185a2f741298567128a010a0d6c7f32cd624945ec8931008503be2e9879b104a112c34f80ef01ee30520d3c44b033b06ec56e417f8c12000c5ef8c3d187e26bc870897281a705fc2c692d70c1e047c069860302fa543c09e81d08337163496b969b0c1e056c08f8603046a484c1cc950e81ef20e461b40ef8b1e19743ff8099238259045fd9325038603dc077409983b22014b478835013105de2bf86d50fc626020bad3790c56141c09b416793861ac400e415f8da61254527874882bb14c43348212829b10e499141458cbe1a4209fc16d18c104ee0b68ccc826f314c41c8cb0818f0b6c02640b199e220e4638401b8036031a057c01b02cd025600d809480d7006c131406980360962033c01b2411019600d8a2280c7006c058405180360baa026c01b00d5012e00d8a108077006c5044021836a1a8200fc1b505cd00763b981c08037095c00d801d107220bc52a401d909a2aa200dc04d003600745358021138d007600e883914521a6c4dd401d80a2012c2ad88391451006e00f806500c607b412e80af00a2007400d804b142a29ac523888300761a3c34a81b71512063441b8185154a497c4a0404d815e5a4c028801d0036012c026813b026e007c54d8a470cee094c35d8a5f0ace00a486f854d096a29fa00fc2852d2601940338069027e497c8d7801f07b61cdc3f6413f8f36018c03387530f020d9493d413b827620e422589ba8277112c4e34137826e291c41b8019154904de00c8284815f111c1078aab015d008634d803a803f46bc00f802123b610a4145411f8476022207ec1ad2c3103c63349262818f17f404f40918e3e07ca017c7db0f79009e6c680c700f6024428880fd03b607740f38c5f174e0dac52687fb02be2004afc868f0f3231dca93800302ee15fc30580f1004e190c2ce817502ba00bc6798c93092a23ec8c485e5208503c607e81e703b60244afc8c7703ba2e9c063952702ee182c001868f00f6068c0d3811f027e19cc0d5819a818f02446c6952701fa076c0488d8d2bf2144434796672b4a079c63b879903ba077c62f8a4d02be2004001817703d6182c3399183023e12540d193c11926009c2ce802f19e5024607e81db03ba077c0f385731b1a0244063868b000605dc0788c7712c2182c8c940f18d2629340778137027602b407781150fde5b9c0dc94310409031e0488d8d01fa079c0638c7725864c2a063c0910ae603f40a681db03ba077c0f38c5f0ca627148cb81770cee577408f40918ae6363407e81db03ba05340ef81e718be057c400865d18ee07a408f867701e207ac048814518ee2e9c8c38495192651ec06387e903390246a319195133e569490b809083d7000c98e817681e303f40ed81dd03ce077c2b98d8d0cba31dc0a686450f16317c3b687fb0d1618d400181770c1659ac735908f19260f84078848923a507a6aed8d8c81e3057c6c680fd029a079c62f947b01e21c7464c89632ba605da0f3c0fd03b620e40ee41df8b26100c3b541dd97a2100c64e41db81fa076624f8c4a81fb20dc07e41358cba04d207ec0fd0816076460f41358d2604d20ecc0fd081602620e9c65d150103f61478bd101fa2e920e8c5c30276081c3f741cd89a6502c3f541c590722f120e0c5810a0e47d209cc18d0b0a0dbc21d813910120cca0dfc18d1a5223ac5ae408f8cc2023a0ddc83915c506d633081b48127024c06741b590221df430787fd035e022496b41b383ca07a4079825c81a74cd451381ae8137026c06941b1a67620420d7c58d048906a6307800281671ddc05941a58aa62fda023c047140906767ee838722d5066e8b683871fc1059e5118a11085a059a08dc7770236203204ac1ad012906261e584410876308a0c3c7590c66209209cc7e702710606ad2823f0c221812066c19f154603320bfc72b25e617d43f541798efa46ba0b9d1db27122a120b6c83102d720bc62e41698842476a0b3c18b0175058662a8839196d056e2c6809e82ab0b541b58409177d054e114856f0ad632920a8d1a3115104d60d19566825f2dec0018b7e805f0b840174121a6320542080c6d526a1031620480c481ff106499840fd880e10445c840e9831a1f4c1b5840b101a12cc4c987472bc1039639595fe81bf1ff43be819e81bb1ebc4a340db821a2c0a06bc14717d900060008160819b00046a440cb8002086a04dc0010135031e0008986817b0004b1640b980022342057c001247d024e0008092815b00044bc40a18002482a04fc0010f9d003e00789371311009e013802d0a2a262a04ec4352375025e014833502f102467ee85a9230d0226000859e8047191c011407786de0faa02cc0d702d9010e339923a80831e5c0fd4037801224e2018c7d914c9008e3eb8a48802b027c27e400f8d0e)) (q (ReplayFast.packedGroup 6 0x33243ca87152b4a008a01ad1c7199e1dc440689931286266420e85810dc61b4c3fc861b0c4e19941108cb912ba008e3319170803b005c052811f0fb2186c00e86e70046264c01a8cb5238e333c32c840b101900d60118993124a2454052801d0dd2047c13a86e7006a0dac00b82ed0fb21b8c283811b015216043269353136605c42d7852501c60e2c275805910962164a7280a7010e552a02cd1c71559008e052801d0dd2047c13986e7006a005c17686e31286008c283805914fa034c05486510816046c0fa92c91336063c0c8858902cd034e02c8a7d023e029400b801d004615dc37482730dce00d41b582ed0fb21b8c36987f9024e034c45085890b16188430e80a90a0e0dac205811b07d2266c16c8167923220fc292852d10b6038c05340d394fa141c4a187b70152194408d862d1336063c0c889190a4a14b427480e301a65392093c05914fa047c0528017003a008c28389430dd209cc373803506d60bb43ec86e30da61fe42c280a91142194408d85e10c5a266c36b818f0322246441f85250a5a216c07194e481a7216c47c883f0dae14cc38484bc80b3047c052801d002e008c3ec864d02cd008e8e3836b0fb21b4c65a85810aee1ba437386e30c36333c32c840b01d220345838999125216bc01187470a160fa46558623135232d4667865919721a5c4ae86632315008e1b587f90b02186c32c840b101a26644a1871d2362088465c87f917ea1ee466491eb0cd232aa00ec11f002e1f6430d801d0e7a008c65a91c7199e1964205880d1332232c02c8c608047034c4a1801d05ae0b643a3873d023e0dac3ec86e3004629f453c80a90ca2102c08d899b13324a4c46586f107260e3c246816f024e041c082862c824f004ca75401d823e1b8c00e8581026e061c4c98126830f00742c081370ee6141c53c8a7d0b16162408f836b014a1f6437186d30ff215dc42480a90ca2102c4e8880d07d226640c888cb137a0e4c15e816f025621bc457883b10a61c1c1d982a0803b047c1b587d90da61fe4069801d1141034e00b811f0dc625544c980d31986049e054811b8ca2102c08d40d3996a034c092d1c7199d034e1b5840b2579007608f836b002e1f6430d8577003a32d48e38ccf08161dc432c83e3101a2fd44cc83b7119626f200ec0a50dc61b4c3fc85070ee62124381801d004602a60c38d00803b1dcc3fc86d30a0e21243c2811f12860dac052871d0fb21b8c328840b023618b41fd899b1332063c0c892931196330c3788393071e29f467d848d02de04ac38b886f052a098441d4017814a047c3ec86e30da61fe400e8aaf0b02064c5338a6316ce30ac3ba827706d6102416a81b7024a4b74b3e82ff0576005c06980a9024e216c1c988f511662334464818f252615dc45086f127ee123c41f8853077a0702092c40906d609dc38e87d91176232c95f838e802f0b54204836b04ee1dd42c087d9109e210442d88af037204940dd82ff117622e448388cb002e15dc1c783e927ee06441db81c10de21b64247883a83831c2c15041bb81a602a20dcc2d508120dac13b87750fb223d45348191015106de3928ccc81a71024042850d01a5064e371801d155e047c3ec81a70325007600e8174834f09dc0cec7730045064e3248b7502cf059c35a89c282eb318441c8ccc81cf26644658059a7722fd200ec03f0ee6047c00e817516b500763b980a5023e067402c801d0046193424a87730a0e0e2c4d9892b12322964292405993c6277c32684950ee6141c3ec86e32a16268c0738949128e09d42758919125214b4292817101c6212c42c80a7010e1e7cb3f401d833a047c05287730046277c4f180b3170e108432684950b021dcc28387d90dc61b4c3fc801d0a5a245c48a8929128626cc2d7896b070619941108b7912ba45c477781d50d66431a00ec18b13be278c0598b870842193424a87730a0e1f6437186d30ff2028c0c9801d0a4a182448b89151252250c4d9896b02460e0c33281e104422de4120895d079e19b465680591ef1064e042827504e6062c24a85810ee6141c1ee87d90da61fe427480e3014e216c42b88f9109e221c1e6812702e224944978943119e25ac1c8836706da0ff441f819305a61b5c33f868310921c1425e40b38c9a12543b985070fb2104440680b31336266494989191252330c29685a702e209d404284e901c64a0a0cec773023e05d613b8022814b02940ba883918c1066e33f862e814b05d408f87d90a0e066c326856f0149066e0ba86e3030e20cc680417582ea33fa0c3c03f238e2aba0bac175199905fe2088c6082eb160408f87d90a0e193430f82710d5e02920b8c5810c9a12544d981710b5d047e5e0811f17661b8c5a9864d262e1ad400e411f8d622f044e18bb281df0b541b58495049e310c4ac895508a25742069c58105aa0dac47a83e911ce23a49498847236a16ac31640cd83521fba065c421102a00fa04dc41b23824c3c322818b02e9020e20d91c126c60434b1c403f8106252c01f4083905e20e44a58c788093026406588390092020c3cd88250cca209c3ff8c3d188a24eca938c3f1386026c61b40cb8092020c3cd88250cca209c3ff8c17183624eca938c191386305404dc0d30335020e225877d264a476c0e5819d0106305c04bc8391879020e00c879b104e112c41287ff2a4e091c5848573235e) (q (ReplayFast.packedGroup 6 0x40c2bb884907d214242838505017e04140ca888b11b6004c12888fd057200ca009c36b08120b542bb83e903da04140ca888b11b609dc00989bf057a00ce0b783d2802707b40828195111622cc446803305764e8c092885300a6004a05fc2770eea1f641c98a69119a146c05f412583da04140ca888f118e20bc1ae410384ee1dd43ec88b911924b74b3e8425072605bc417927c8063008401880a382d20522018c381238e00c430d80a30d3a2f1c0108b4102b21e3436a80b305aa1fdc0b685070ef614fa067c3dd105e016c00540a38042028c059d1c700d1028e018877d00420034051881300121fac3958b4081471df492f878d0daa0b5434b882f18ba31a463a877b0069027e395871907ee48aa034c82f16ad00c6010882f2bde3222010c021261a0084018804182d2308a018cc7900623234010800d238e0e041b5803b18da1a5c6418bc70fb6326c0fc86d5020500ee8e38c790b021fe43ed83812b72251c2738c9b0f722fba018c7db00421df40068665238e0e0497e9623028a308c6418c6d0ff60dac305817719362a743958237034a46a2010c00d070232540108c7903863234b118145190631b4b358c60804316840658c9f238e2d6c64a82770eea1f64369800d0702308c1b58409004201042be858d19061a740188c9b007602cc5f7403b8f9a0b5445d88e505fe0fa4051818b1216033c01d4041801a471c5ad8661193e308c0108c8d08120b541b587fb04ee1dd43ec86d307021ff406a88bb11ca0bec9fb83e9069a10b40c580d90d2e0d0464185850062326c0fe8041013e01a4054824281b331b40dc81d68043102416a836b0ff619843ba87d90da605140d1858f0372563c06a8500801b471c1c0818900422d6c64a87d9024a308c1b582d508120034350865f01b20b9c2c780d5031658ba06cc00d0042320c1c08189024a308c64a87d90da6471c5ad811f0b6227545f7400da38e00845ad8381031204946118c95023e0364646868918da06d400685b081b3471c5ad840905aa0dac64a87d90702070c9c086610b1a0362092d2fd0d4232340e186610c1e04940d74021905e00820c4c021105e1df497b8189238e2d6c0b48c2327ee23a4423811f191a34a46304189804205a4417818917dd05363c28787153a326a010c11f004205340868a30829b00848e38381023e2d5c64f8665183e0534af992591356059641091c5153a1e5402c8c5c8043471c1c0811f16ae291464f8c910da61f643ba82770042059460f814d06d6102416a95f32bd6239c47281c9252622f44658039236a4b74b3e84250726041c2d184e505760f24a0f4165823e471c97e8421021a0ba46448c5d052219240b291068043327c216844d25fa322462e800b004200fa0e4c2770eea1f6416a840906d6239c4729293117a232c8da92dd2cfa10941c984e5057207220edc66d0cf232320ecc82f18e9075e285889e81ab09dc48388cb01a904260848c1883ab068c5fd40578ff2015a0e8cbaf184e33040608b62839f2ef45b88cf5018230da0e1c017192907065878abf163e03bc5714059823e2d5c60f805918d106fe1678eeb22c506eea3794570fd906e63c5878918d902d605a82ae836f20e45d74193907234420c8c1cf03ae172a0c3c693034618fa09cc67f0fce1fd409c880700ad05fe1b784350b0a19fc0c6853d1122027202bc36f087616144c2819b0b0a551202ac05500ae11541e9417b986e2ef45b88b0f07fe30dc5de840916e1034e28380d282e346d428d821c82cf31043348c3281271e740494127981220e45f440d781ae3202070c0e106b9047e57b8121023e06a413e411f823e02aa092d35f2669047e8e381210cc2013c4178afb23821fac0d88421264a1c7408f401f8cb6007cab34121824a05c457d81210efa2ba48e38ab70ef62bb499291db235e2bdc32f8421000e2b145788add0fd61f6c1b587f90b02141c16a872b15ea1b543c392d5006a1f8c093412182ce04820b8c82f15ed059e57991c7156e2ba4576816712b6093c56295e5235e197c57b874b172a2bc20b3cae915da246c496963b0fe6049e575952715dd04960558af6824309f457b411f885a05ea08dcd17002e347a08cc121095503a600b8cc481cf02944398ad281c732546468c79262e3182069d24f11d64e0202dcc1f00b6327a062c8290d36579a05cc42d018102ce3fd81f0815f10ec0df40938172024a054c11928f9029e80a91150bba4432052c9b70311021e00c91c1000e0452042c375015d016621f80c4806b1fe411c40238f72303a00ec64f01d1005e00b801d007e30e200bc11f0fb2008c3268581092a029400b803507be107416f91c70c9a12543b985070b020bb438e87d90da61fe4495892525262464977894319864d4c292874b2a1609bc13a80a3010a038c0c58321014e259c8d9885b06ce243445083310e2e016438f87e5181d01663b985070c9a125429284e91a4a59bc3934035802e471c011801d05da029408f8a19143a313c0598c228047005c052811f006a008c37486e5238e333c01a87d918c21044073880c806b193c0924023803a30ac00b80a5023e1f640118929133201648e38035199d01663b8841f199d008e3ec91c7199e1dc401186f1120e266401ac17f1019008e8e3841d0b021f642da85af0e3a186c1c58383006a142c6558ccd0e3e) (ReplayFast.packedGroup 6 0xc400991c7036215cc216808701822d5a018cc850cbe572c018960a804b004c003800d238e00945428c7302aa0082012c01306d61fec00691c70da60094b52803905aa10243ba8277018246942169469109100e65a48b4d079e2d2a012c61b002600348e3952723e20314332842d01822d244e18b4c8027001c00691c7002600945428b49169a0f3c4e1968d1695004e009800c806315cc04340138026252c60c4013a5fa004a012c00d004a252c6094025800e00344a58c1b034e3052003c00d23b6108400380138092304a003c00d23b61004992865f0c8a0e048e3804106d6004c5a68b5516a2001ca9391f12cae03145a78665023e10b41594007a38e2d5c36a800d23b6001c5a493250cbe2d441b581cb0c8a00645a585730cd217a41068185032e2d3c3f2818d0d322aca009c00d264a197c1c091c700820b54009813718ae317462d81550ede1b543c3811f006a595c628401385aa0dac00691db08024c94322801301a60086225811e80270dac3fd800d23b6108420093250cbe19141c091c70082321c0588c890daa1e1c3ed856f000e1fbc3f583c30e3a004c2818c672a4e031463d842d005e239408440138ef60b541b587fb2c2a25943a488cd12f6246c1c787ad05e614aa006c00d00760094009865f0b1e468c51d81508027004c08f80210cf2003401d80250cbe507497e80450952011c018813f0072194c8bd918b0812080a01cc03918e9011e009811f004219e400680250cbe4bf48e395af027e20bc02c4031823e19e432f81bd038e00c4157816c806315cc8dc805f0221009601c8c89008a00ec0108013023e00348e383810d0a324462e82770c9259a463a8661006244641488293005a009403a84a50af602d2022c0b3004100ee01091c700d200ec010804500a901063be8040808b004c08f80210cf20e048e383dd087e57cc92c89ab105e059201dc77d24be00ea020c09f2b4a08da01dc013023e008401c8c7502aa028a01cc82f0043004c08f91c707022d6c0108c8d007231e40e18155008100e633093250cc2327c009811f0042076c64691c716b600341c08c9504ee00c463086490ade465c88c84990af500c603e86152cea0a4c88b90a10d7e4462010c00d0cbe00842c791a32bde25fa010d1c716b64bf4611840905aa0dac3fd865f193e004c0068c790042062c1f488e70062320c8dc8c6d118201fc2b981b918c239d4a8c4031a5fa308c1b591c716b60b54204800d0cbe31e4010818b07d2239449a88e72526327c3b787fb14a6004c08f8381005e010c64d84e7192a09dc0e486ec80430664ad78c61190627146364013801a004c0108c8d0cbe588c0a281a318c2320c6369619138a31e2010c00d00425034009814a8043004c0109623029500860068013004231ec637865f028a04fc10b812d0ae6194c8cb40218026008432f814a804300340098671027e00840188145029500c60308573232e194c6314021938a0762009c021238e01a4010803b0cc2004c1ee800d0702011402391c500720a943078ad9006205f201cc6d508120b5463f85850072582a023c0450026102416a80210076198400691c70702011c63f85850f2e2a7464886d300731f6401c8bea808f0a94307858d098613241244045905e008201dc02103b20084009882f019e3172010d1c716b6004c1ee800d07021ff464f80210b42198401d8c95008a2fbc023834d0f3a03440298c831892056c0ab83d680a732543ec86d306d62c7463040478fb2102416a836b0ff6094496e871d0e3e22ec64d80d523d615f40378c82808b09dc3ec86d30ede102416a8a5306d61fec63681b901b2142c48388cb049621dc8e7842507260d3c1a9818f0e4a28aa01dd30d004100c6b218661238e1ff400482a5189216340ad88a715b2064408780a9022e0dfc2b9924d1ad6151c1354021993e31841c091c70386004c01d8c6d178e326c0a68c790b021f6c5ad876f05aa0dac3fd850702022fba009c01305ca308a009c01301460112009c0550cd60524009827700a6032a009d1c7008e2cfa006d1c70cca00340188013008a008459f92fd16a2011e0658b49252e2d5a010c00d004200c4009804700ab052497e814a808f199402282770fb21b4c1c0804706d2014c02a8649163a032c8e387fd182a305c33086970b1a0a7c0308573221d01561728c1280a759a40b5404797ae032cb348be2808b0b9460d40138042471c03480210062004c019c82f1921004e20482d506d6003401081ed0cca1f643ba827700261c043ee838d105e00cc4aa88b91192473c10e92dd2cfa10941c987210e4603840b788c5017e213c023843d008a0f02019c7dd0f1a09dc3ba87d90da6102416a836b0fee26844a9857710922284410871124d20fa423b810b0c4a02340ca888b111e236c41f88c710a60a5c01988bb120e232c8e7842507261c840b78055242900ce10e80e125b9004e006802102d609dc3ec86d308120b541b587f700261e24029843d103e00cc46688a3084a0e4c083816f017e22ec48391cf19860af4095942b07a502fe13b877525ba59f493e403384ee1dd494988bd0066473a029c2770eea102416a95eb27ee239c94988bd006746d496e967d09260aec0b140138eea1b4c20482d50fee004c9fb88e7252622f40b8894e80271dd4369840905aa0dac3fb81ed087a)))) (q (q (ReplayFast.packedGroup 6 0x49644d792a5163e0fe40d64081884e01ec305802100820034333883923b6347c98b8ccc80f7010401080810c12026cb20866110722f4c00c87ef0fd6045403d948c81370084020800d238e04dc4b9894d24b2026c0528839010e2dc2052c03f01ed026e0108041001a04dc4b9894d24b200fc8e3809b15c22aec9528ad4813f20e45b8409b8042010441c844b19fd02060068081013604dc4b98947126a26bc04f4087880a021a04fc83917f9026e0068661238e59040db91c112e620e42008421129a2cd45c89259010f0b549254081801a020432286492bca06da040c00d010e25cc4a189510101021e09b80872c822eca043c661013502060408661010e026eaf2883908962b2a043d6410431020600691c7026e00fc4b9894d24b2020461c8b75080a0b549298bfe8103199c41c80870d9e159c0408b0e810f20e4225806c8103595c668400d801a007c0c9801f00fe020404381c51072007c61f83f901062c62043c01f00fe020404d80b1010e20e465d409b803e59040e240878da6174c8e3801f0c1615fc32987d704e21c743f58003025e561c6024081803e471c03f8087003e004c017894b187e04a4060407f803e20e468b400da38e007c371807f07ba0204006804716fd003600f807f01021b8c8e3800d010f20e45bd40818efa007c8d781c480ff007c41c91db084230fa020c831004100ce8e28025a38e0102010c01f000e00845cf8667004a2e6c30585d3172e04cc98b89491742246400391c7165a2e5c3bd801f173e141c5cd8647174a15bc292848901bd008621391db004a01fc3fc91c7004231d401f8b4d18e604dc60a89730a0e0b544a4852f0f121e2c63c8c632cae04840578be48043109c8ed802500fe199c00f860b004204fc071931700650086305842723b6009403f8667010231644b9894717d224d44d780208103270c3eb8be3004226bcafd8933182648d404d407f884e174c00f80b118ae182c2bf81ef191220bc646800323b6321448f8270804b198403f964100be001c0128ba480ff1984af2808680f31f64a364045800e2e9200fc01f105e197c00f88312382001cb04401f808a075402296230cbe471c052809f003e02a46698cdb1956182c329857300fe02048c9914d23aa01e2054c0452c46029404f8131014a027c00f80a92bde01fc05980b5907204ea059c50324865a82054d5e90cbe4bf48e3809f264a2aba052c0a5013f061c022408196d60d446724045808a020404f80a598c2327c3b6801f037231b402f8061238e4bf432f882b009e2d6c6118c9518f21fec16a865303fd027eaf48045010f001c0a14081803e011432f807d800e57942b980871749011641c80a52bd201140408253003e01f4af492fd013e02942b9844d0116434c1e2915d014f08bc8f040a5813e007c2b9865f25fa471caf4808100fa1ff415f8001010e4c942b981d1009200640528b7704a6401c0a38b3c814b00640518bc304a6401c0a38b8a81470304009409fa5fa471caf4807d003e08cc5848d63013e0dac9fb857701462a7c00940a3803e20c403f409f961210146b14081abd2020403e801f0ae64bf48e3865f010e4c9455f8ae31596030458f4081906209f4593407da5fa020403e408d90723132040c42d0cbe06c203ec0a501ce04745f0843117dd017e0038ba8803f197cae5805f003e57940a18ba880bf572c41c801f2bca01164188bd2803f197cae591b925fa05140178007003e062c022805f10622c9a02fc43127222394469808b1d9e20c4686401f8cbe00bcae591b902764bf40a280070ffa007c000937f000e4c948e391c1080207041c08431039e094c329844d21aa020407689f080b320c40034055a5ae5a6c16881e280a7094c0bf40478026011c029877d264a497c32f93250c8a0b5400382ed107220c41808ccd19fe160402a80c30b021f6c3bd82d5081e29cc47388e511d215dc45e8929108e23dc17d896b0d621ae423885b280ab33fc3ed87fb0702116453984e711ca008c8e240538026001c41c88311a3d011e0098007107201169bf800680270034009802f0092309a017c839000d004e003842123b647049c3881308921d2c41c8b1f021a2092006c0071072003432282d506d6001c20782ed002600bc3bd80d30cc2141c1ee8381008a112c0bd404586d60e043ed844b163e010459186d500762c2ca9396d9162900ee36a878f006900be00680130cc232c40aa844b1605004e32f8cbb0ef60b541b587fb05da001c1c086610cbe344405880411a26004c2d2844b1631004e47388e5005e340ca93957519b9003616a8019000e470499281b1085a29cc47288e911a6211c41c8cc1001a15cc08a80091a1225cc6888187163e3b3c045400d800e549cae58d0912e6064a003c381001a001c33080132c16009606681ab010d004e00680070cc206c421688150842471c0098573010e2d5c0608c1e80270034003925f0e9620943328661036210b440a84210802471ca9396572bf2047c0098b4916a22cfc2278b4e802700343fe91c72cae549c00080072bf2497c3a588250cc206c42168381264a06ec40a842104ee030460f8c13182e306400180870c9215140534007801a471c0038013004a00c401d95272b96031405c8b508077003400380250062471c01d865f16a2315c0588a7b18cd00ee0068007004a) (q (ReplayFast.packedGroup 6 0x20e48e3801f00722d42005c00d000e471c5a7883916ed00260048007238e01a44188009a38e001cb4b8b5a800f002c01080070012004cb20883919fd004e006800b0042001c004801b07ba007c00980b1002e011c5e04013803604c4330840507ba1ff430788a702b62b640918367091220e45e98013008d006e065808c8013001c004801b001a002c01186610032183ca93820a8047032c04b401b8012001c0068661102259043a5801b280e06d200dc1b1085a20e40518bc28013001c005800d001220e467540098016001ca93803f0012012409b400999f2007c058850b080a006c0118009003e02c409b8649003200fc8e38573022a065c0e58699030a05ec0c6802f1591008e01f91c7270e476c41c842d039d006e09b85670032007c058842702ba15cc41c869900da4322003c0070042002c006801b004a19840278b9d00be008c03e4025800e007c5cd80b1007e30546378c79026e46bc3a58be5280e02bc08f40238d2a023a010c00b001a20bc418801b98ea198402288bf18fd004e13b87d91031002e010800b001a007c00d8d03187e004ca9383008027007c6448405016e32ec0a985730026007c18080191912471c3fe844b26722c6412990e9216a43248cf8335039602f40144013803e3224202830108de00648648427178a03bc009401b8016003400f8023107231eca93801a8047002c010801f004a008c41c8c56804b007c3c580248047007c01180259072319a011c01f00460b5441c8c188047007c0a980231072007c00d40238a06194c3b7801f009200bc3fd815f10722e7c0bc80308043252c005801f0042002c418807e8043322400dc82f1919002e0198021004a002c3248507006a006c64d8c9f084e15bc04891a680370084012800b006600d402c85a11072303c691801b189a0144011805a80371dec3fc85810b421ff416a80af06de4a9401d8b2711ca33949ad869701a21f5c68f877d0126006c015802d098a01aa00dc01b0b32019a01ac0250b42008432485070b0200348d7874b0efa20943328627138625340939259006a31f441c8d08806b46bc3a594070b2e00d2019c0250066165c012803306ea106c010800b0b420164020804b007a016e0c5950b128e24a4b50819d136609bc091854880b30034377403380420094005800d00661bbc0068021004a00cc00585a10c92007c020803d2d420f3c02c8c4d181e339495291eb04f6239a02cc495079e1dec283856f252e07cc292871d122a47ac2bb8167254a2fe201ecc9f007a3252020c77d01c900f62b786490a0e007c94b81f32b6e0c3a019c5a10c92141c2c091af26221df4332862713862534093925900665a0401ac049015e4a94090403398fa4a9461d400b801a20bc005842d103600cc032883100b500ce63f8437180100960128059004a00840058035006620bc0b48b16806b160498389471252252448c866b0c921f5c94b8495033a566c17789f5007900ce5d08437024d00960128045004a008400680330c922f4c5c58bc32a4e2ed433483cf24ce2f244a691db24b2108495280488067009401085a1003e069c009811b02d2011a012c021001a009441c8007173a017c5d083cf2a4e2e62012c0210ef600340198839000e2e74003877d0b420094a938ba310262e64210803b05aa2e32019c83900bd008e3be8062804300840ba8831027e00863238033004600340b0952700422e5c6098c512d4a109c334926723b631744238c590f164ff2010c0330046160401082d5080a006400681612a4e15cc41c8baf194e109c6828aa70d322c0a019c00d02c2008c2108033172e02144a58c60806710840068161004600cc41c8baf010a3332019c42123820684409874b104a20e406d4023804600340b085a10702001c210803323b600d2019c421000e103c01791c10342549c00c8b030ae604345534023801a05840198022806b20c40744033800e00bc4188ccd2a4e004c003877502aa0b541c088390da616845818ca729da005c3c880348047001c010c839184d003603d8021008201e401196a100420104019807900f600343fc8973128e16140378839181d00ce01080790169008e01186e3238e476c5b38421008d008e0068973128e0e042c287f9107202042d087db004600ca040c8390efa497c67f407980f60084020800d238e01e404086e30efa004c92f809e81030084020800d00f601e406583810b0a1fe40418081013625cc4a489472526232c03791c7014a1c743f683c3167a1f6413b88ff009102968e78b3c813720e40104081a38e04dc330881503621084216883903a101e63058667238e0204041931700f220e45b140798cce182c0408083262e0e048e3802f00f2331c9889261085a0744210844901b6470203cc6d30b0a1fe43f1807917e5020e8e38013150902063ed86470c1616841c085850cce1fe42e991c7003e1ff4371877d0df200940cf8013091204644d389a906ce2d84acc892480f70084020807b01020034323860b0b42161433385d3238e007c3fe821910722ebc59a8973262e251c4a68bc9125224d492c877d23b600940cf8421179a122402487e30a86021c95282c081030084020800d00f6020441c842723b6182c2c28667238e026c8e38b6317e6330436987d72b0e309c1fc80831605026e4b99317128e25345428127126a) (ReplayFast.packedGroup 5 0xfa44759448801b00cc00d800f005200e40158053007a0634040842d0046003400b801101764de4017894d005a1ffc44a925904a6021c3d98211003201140a0932d0302208c063401b801e00a4029803d006a006c01989c9002d00ce040842d0046014c01e800f005200e4015818d003634a44a68895005a094c10881410c92003442388b7005e250c4a892591292248401b80770e824c0c34a803300d2518436784ad0c1208f2029c079001900e64a580088047003c0148023007a018c334802f2cae00ca011c00f005200343418685004600ba007c00f0011008ea938032801f00343459302801b0024006844b007900360f6805f005e252c01c803d0056022c00695cb0052014c016400d807a00e4339802b011610ec03787ff001a4c0c007869e801b00cc01e80390ce6022c3f3802b08761ffc3c993110d3e00b4129800d002e010c49988e3029e4a940228019018e00d4b35801a801b1e4c0a393390ffe02b432e872f00020034ade871b25e601cc14a807b0fd24914b4488d500e2224c14c809d2896074a006c65d099a120c09e800c801f00b401e82530066022c01c8147004612d400780170cba00040e69005209249943609046801f12d4305800f258201f2020c0411066325a01fc839007d020e01288390051012e41c804a81034ce4004401f8ade15ac00f407f98fe20dc01c407d828e1f9c1df85ea80cb019401e405580aa229a03dc2690b1e172ca2180a1012a51f203ac0f52a4e0022038c07d0b8601ec07980fb0b8a03e403a825b284e0024001807f010201c423581e3037d020641b801a80ff047c62e8c7f005a195c03f814717d501fe82689f7208901f68ea807b8012112ca864079a9da0022037c02b06de00da003c00701ad01b6003960480d7001c04c4027800e009a034c00704110046003801080cf001c0644065800e02aa002c0070009018e003962080bf001c42a405b800e324a02cc00716b101460038c5e8097001c5f64047800e3362022c00717a101060038c98807f001c635403d800e2c9201dc007190100e60038d0a806f001c6064035800e3472019c00719c500c60038ca0805f001c693402d800e3272015c007189500a60038d14804b001c6454023800e3482010c0070cc5007e0038ca88037001c6654019800e2e0a00bc00719f9004e0038c76801b20042cd8416801707940c181b280133634003c00b00120064a938573000e19843078114800f471c0068007003e2dec004800b2a4e2da43348b6316ae2dc44e18a8502e61df401b842708421a6459a8b432b262afa006c02f001a001c8e3883916590036004800b2a4e001c213804f02e6))) (q (ReplayFast.packedGroup 4 0x2a00bd6570019004641c800a801f012c0054005801a06340248004801b047c41b80648017003400581130012252c0358009267210b43ff800f03da005c30d800d07ba006c2c6860f25ae056c03a808906ce01548fc823d0c8a264400c933d0022102c16d8ba526b201340be401b801e07b40068017011604e403f4019831a23841f3873d0889005e005800d022600640068017106e31fa00bc01b001a005c41b811e802f002400c801d1002006c00b8001001a051c41b95f90cba15cc0308c5d0cae413200dc00b001a044c00d801c8033007400c80090d1603f4004868b0032312434595cd2c6e08b4ae94017802e301200ec0eb0019006e09a80088033002c089800c802f022c005800d17fa04d4975400b8016003e036844b0011002e0049339088e003441b800b00fe0024a938c690cee161c0f686550fa6307c3cd893b011632243bc800f00222e9406389ac801707b400686550fa620dc0049339085a002c6448039183e022c4ea87790e721b4c36a8011004e32440fb80408017002400688370ce615fc0f686550fa61fd400b806b0116010c3f38933246a249c42280f1295e189c9b58c6903161cec3a1812323e22034a07810d08022e9400580fe802f07b400687d32bf6022a008c00d106e2d5a007c18d003a102c1b5873d0e76) (q (ReplayFast.packedGroup 3 0x4d400388390025001e00a80112ab200fa000c00d001e006400280031072572c2b98017000e1ffc0004007800e004c8254017809e19743f780a70229004e01d860b0025003e0418005001e199c334866d002e011a007c005001e005641c803a801f003c008801d0a0e012421d87e7028e015c06e819a800b549c41c801129da0034981868b007e1e2c28186650ae6007c3cd80490ffe1db40338025249e00144a489191242149429d8489095a00542c681a90456543a00ac0110a0600340128067249e252401080131cde424441e95fd002a016c67b80588023006c0088050803b112c006401b9066002a00cd5cb00ba) (ReplayFast.packedGroup 0 0x588391066000441780308003252c004800f000a000c00096570d26)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37962 : (runProg 6 (evenMask 217) (s37962,get4 s37962 0) p37962).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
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
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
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
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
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
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h48 h64 h78 h87 h91 h96 h102 h112 h120 h122 h123 h124
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s37962 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R u121 (R u117 Z3148 117) 121),Z7193,(R u1 Z6 1)⟩,⟨Z716,(R (R Z4353 u91 91) u120 120),Z716,Z716⟩,⟨Z1500,(R (R Z5477 u91 91) u120 120),Z1500,Z1500⟩,⟨(R Z2238 u123 123),Z6418,(R Z2238 u123 123),(R Z2238 u123 123)⟩⟩,⟨⟨Z175,Z3427,Z7351,Z175⟩,⟨Z895,Z4614,Z895,Z895⟩,⟨(R u65 Z1698 65),(R Z5623 u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2415,Z6682,Z2415,Z2415⟩⟩,⟨⟨Z387,Z3633,Z7518,Z387⟩,⟨Z1102,(R Z4996 u102 102),Z1102,Z1102⟩,⟨Z1871,Z5788,Z1871,Z1871⟩,⟨Z2613,Z6870,Z2613,Z2613⟩⟩,⟨⟨(R u68 Z587 68),Z3835,Z7801,(R u68 Z587 68)⟩,⟨Z1288,(R Z5179 u120 120),Z1288,Z1288⟩,⟨(R u57 Z2089 57),Z6146,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2788 117),Z7005,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3237,Z7229,(R u65 Z27 65)⟩,⟨Z737,(R (R Z4421 u96 96) u102 102),Z737,Z737⟩,⟨(R u78 Z1536 78),(R Z5519 u96 96),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2308,Z6472,Z2308,Z2308⟩⟩,⟨⟨Z225,Z3481,Z7408,Z225⟩,⟨(R Z942 u23 23),Z4706,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z1752,(R Z5652 u96 96),Z1752,Z1752⟩,⟨(R Z2450 u112 112),Z6736,(R Z2450 u112 112),(R Z2450 u112 112)⟩⟩,⟨⟨Z436,Z3684,Z7599,Z436⟩,⟨Z1123,Z5045,Z1123,Z1123⟩,⟨Z1939,(R Z5864 u120 120),Z1939,Z1939⟩,⟨Z2669,Z6909,Z2669,Z2669⟩⟩,⟨⟨(R u78 Z628 78),Z3880,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1325,(R Z5346 u96 96),Z1325,Z1325⟩,⟨Z2136,Z6212,Z2136,Z2136⟩,⟨(R u64 Z2868 64),Z7062,(R u64 Z2868 64),(R u64 Z2868 64)⟩⟩⟩,⟨⟨⟨Z88,Z3323,Z7266,Z88⟩,⟨Z753,(R (R Z4453 u96 96) u120 120),Z753,Z753⟩,⟨Z1572,Z5565,Z1572,Z1572⟩,⟨Z2346,Z6550,Z2346,Z2346⟩⟩,⟨⟨(R Z306 u23 23),Z3545,Z7436,(R Z306 u23 23)⟩,⟨(R u68 Z1002 68),Z4919,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1797,(R (R Z5694 u102 102) u120 120),Z1797,Z1797⟩,⟨(R u64 (R u48 Z2468 48) 64),Z6771,(R u64 (R u48 Z2468 48) 64),(R u64 (R u48 Z2468 48) 64)⟩⟩,⟨⟨Z493,Z3732,Z7663,Z493⟩,⟨(R u87 Z1176 87),Z5105,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2005,Z6002,Z2005,Z2005⟩,⟨(R u53 Z2729 53),Z6933,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u78 Z683 78),Z4090,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1367,Z5381,Z1367,Z1367⟩,⟨Z2173,Z6286,Z2173,Z2173⟩,⟨(R u57 Z2929 57),Z7111,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3380,Z7303,(R u4 Z158 4)⟩,⟨Z833,(R Z4508 u102 102),Z833,Z833⟩,⟨(R u64 Z1619 64),(R (R Z5597 u96 96) u102 102),(R u64 Z1619 64),(R u64 Z1619 64)⟩,⟨(R u78 Z2393 78),Z6622,(R u78 Z2393 78),(R u78 Z2393 78)⟩⟩,⟨⟨(R u4 Z346 4),Z3589,Z7469,(R u4 Z346 4)⟩,⟨(R u117 Z1059 117),Z4969,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1831 4),(R Z5739 u120 120),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6825,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R Z545 u91 91),Z3786,Z7706,(R Z545 u91 91)⟩,⟨(R u87 Z1209 87),(R Z5133 u102 102),(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨Z2028,Z6074,Z2028,Z2028⟩,⟨(R u117 Z2749 117),Z6972,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u78 Z699 78),Z4186,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1455,(R Z5430 u91 91),Z1455,Z1455⟩,⟨Z2206,Z6350,Z2206,Z2206⟩,⟨(R u57 Z3012 57),Z7164,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u64 Z3171 64),Z7198,(R u1 Z12 1)⟩,⟨Z720,(R Z4362 u91 91),Z720,Z720⟩,⟨Z1505,(R (R Z5495 u91 91) u120 120),Z1505,Z1505⟩,⟨Z2242,Z6434,Z2242,Z2242⟩⟩,⟨⟨(R u1 Z186 1),Z3443,Z7368,(R u1 Z186 1)⟩,⟨Z908,(R Z4636 u120 120),Z908,Z908⟩,⟨Z1712,(R (R Z5628 u96 96) u120 120),Z1712,Z1712⟩,⟨Z2438,Z6714,Z2438,Z2438⟩⟩,⟨⟨(R u1 Z398 1),Z3642,Z7540,(R u1 Z398 1)⟩,⟨Z1108,Z5007,Z1108,Z1108⟩,⟨(R u53 Z1881 53),(R Z5803 u120 120),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2621,Z6879,Z2621,Z2621⟩⟩,⟨⟨Z595,Z3841,Z7809,Z595⟩,⟨Z1302,(R Z5317 u91 91),Z1302,Z1302⟩,⟨(R u57 Z2100 57),Z6162,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u53 Z2808 53),Z7025,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z3260 u123 123) u128 128),Z7234,(R u65 Z31 65)⟩,⟨Z741,(R Z4428 u96 96),Z741,Z741⟩,⟨(R u78 Z1546 78),(R Z5530 u102 102),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2318,Z6482,Z2318,Z2318⟩⟩,⟨⟨(R Z250 u14 14),Z3491,Z7417,(R Z250 u14 14)⟩,⟨Z970,(R Z4720 u120 120),Z970,Z970⟩,⟨(R Z1763 u102 102),(R Z5661 u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u48 Z2456 48),Z6748,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨(R Z461 u14 14),Z3710,Z7637,(R Z461 u14 14)⟩,⟨Z1127,Z5056,Z1127,Z1127⟩,⟨Z1947,Z5954,Z1947,Z1947⟩,⟨(R Z2692 u60 60),Z6914,(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨(R u78 Z633 78),Z3884,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R Z1336 u122 122),(R Z5351 u96 96),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2151,Z6226,Z2151,Z2151⟩,⟨Z2878,Z7071,Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3341,Z7274,(R u4 (R u1 Z92 1) 4)⟩,⟨Z757,(R Z4461 u96 96),Z757,Z757⟩,⟨Z1595,(R Z5577 u120 120),Z1595,Z1595⟩,⟨(R u48 Z2350 48),Z6570,(R u48 Z2350 48),(R u48 Z2350 48)⟩⟩,⟨⟨(R u87 Z317 87),Z3563,Z7447,(R u87 Z317 87)⟩,⟨(R u68 Z1010 68),Z4942,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1805,(R Z5701 u102 102),Z1805,Z1805⟩,⟨(R u48 Z2472 48),Z6782,(R u48 Z2472 48),(R u48 Z2472 48)⟩⟩,⟨⟨Z514,Z3738,Z7670,Z514⟩,⟨(R u87 Z1180 87),(R (R Z5115 u96 96) u102 102),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2010,Z6018,Z2010,Z2010⟩,⟨(R u53 Z2736 53),Z6938,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u78 Z687 78),Z4114,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1397,(R Z5404 u120 120),Z1397,Z1397⟩,⟨(R Z2183 u122 122),Z6304,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u121 Z2942 121),Z7116,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3386,Z7314,(R u68 Z163 68)⟩,⟨(R u65 Z851 65),Z4518,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1623,(R (R Z5604 u96 96) u120 120),Z1623,Z1623⟩,⟨(R u48 Z2403 48),Z6646,(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨(R u4 Z353 4),Z3595,Z7475,(R u4 Z353 4)⟩,⟨(R u117 Z1067 117),(R (R Z4979 u96 96) u102 102),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u4 Z1837 4),Z5755,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2576,Z6833,Z2576,Z2576⟩⟩,⟨⟨(R u4 Z554 4),Z3794,Z7719,(R u4 Z554 4)⟩,⟨(R u57 Z1239 57),(R Z5144 u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2033,Z6090,Z2033,Z2033⟩,⟨(R u53 Z2754 53),Z6976,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u78 Z703 78),Z4258,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1472,(R (R Z5437 u91 91) u96 96),Z1472,Z1472⟩,⟨Z2212,Z6366,Z2212,Z2212⟩,⟨(R u124 Z3098 124),Z7176,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3205 u122 122) u128 128),Z7204,(R u1 Z17 1)⟩,⟨Z728,(R Z4372 u96 96),Z728,Z728⟩,⟨Z1513,(R Z5508 u91 91),Z1513,Z1513⟩,⟨(R u124 Z2276 124),Z6453,(R u124 Z2276 124),(R u124 Z2276 124)⟩⟩,⟨⟨(R u65 Z206 65),Z3462,Z7384,(R u65 Z206 65)⟩,⟨Z915,Z4673,Z915,Z915⟩,⟨Z1723,(R (R Z5639 u96 96) u120 120),Z1723,Z1723⟩,⟨Z2442,Z6719,Z2442,Z2442⟩⟩,⟨⟨(R u65 Z418 65),Z3649,Z7554,(R u65 Z418 65)⟩,⟨Z1115,Z5021,Z1115,Z1115⟩,⟨(R u117 Z1911 117),(R Z5824 u120 120),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2639,Z6890,Z2639,Z2639⟩⟩,⟨⟨Z619,Z3868,Z7824,Z619⟩,⟨Z1311,(R Z5336 u120 120),Z1311,Z1311⟩,⟨(R u121 Z2117 121),Z6182,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u53 Z2820 53),Z7042,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R u64 (R u48 Z3274 48) 64),Z7242,(R u4 (R u1 Z36 1) 4)⟩,⟨Z745,(R Z4433 u96 96),Z745,Z745⟩,⟨Z1556,Z5540,Z1556,Z1556⟩,⟨Z2322,Z6502,Z2322,Z2322⟩⟩,⟨⟨(R u78 Z262 78),Z3500,Z7426,(R u78 Z262 78)⟩,⟨(R u4 Z980 4),Z4905,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1773,(R (R Z5668 u102 102) u120 120),Z1773,Z1773⟩,⟨(R u64 (R u48 Z2460 48) 64),Z6758,(R u64 (R u48 Z2460 48) 64),(R u64 (R u48 Z2460 48) 64)⟩⟩,⟨⟨(R Z466 u14 14),Z3716,Z7646,(R Z466 u14 14)⟩,⟨(R u87 Z1160 87),Z5078,(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z1977,Z5970,Z1977,Z1977⟩,⟨(R u124 Z2701 124),Z6920,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨Z638,Z4052,Z638,Z638⟩,⟨(R Z1340 u122 122),(R Z5361 u102 102),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2158,Z6246,Z2158,Z2158⟩,⟨(R u57 Z2917 57),Z7080,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3355,Z7281,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u48 Z767 48),(R Z4466 u96 96),(R u48 Z767 48),(R u48 Z767 48)⟩,⟨Z1611,(R (R Z5587 u96 96) u102 102),Z1611,Z1611⟩,⟨Z2356,Z6586,Z2356,Z2356⟩⟩,⟨⟨(R u87 Z327 87),Z3574,Z7451,(R u87 Z327 87)⟩,⟨(R u68 Z1016 68),(R Z4952 u91 91),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1815,(R Z5713 u120 120),Z1815,Z1815⟩,⟨Z2507,Z6791,Z2507,Z2507⟩⟩,⟨⟨Z519,Z3758,Z7676,Z519⟩,⟨Z1197,(R Z5119 u96 96),Z1197,Z1197⟩,⟨Z2018,Z6038,Z2018,Z2018⟩,⟨(R u117 Z2740 117),Z6944,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u78 Z691 78),Z4128,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R Z1418 u60 60),(R Z5413 u120 120),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R Z2188 u122 122),Z6318,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u57 Z2951 57),Z7139,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3413,Z7333,(R u68 Z167 68)⟩,⟨Z869,Z4569,Z869,Z869⟩,⟨Z1627,(R Z5609 u96 96),Z1627,Z1627⟩,⟨(R u48 Z2407 48),Z6658,(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨(R u68 Z367 68),Z3603,Z7480,(R u68 Z367 68)⟩,⟨Z1087,(R Z4983 u96 96),Z1087,Z1087⟩,⟨(R u68 Z1853 68),(R Z5764 u120 120),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2585,Z6842,Z2585,Z2585⟩⟩,⟨⟨(R u4 Z561 4),Z3803,Z7744,(R u4 Z561 4)⟩,⟨(R u57 Z1250 57),(R Z5153 u120 120),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u48 Z2047 48),Z6110,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u53 Z2758 53),Z6982,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z707,Z4282,Z707,Z707⟩,⟨Z1479,(R (R Z5449 u91 91) u102 102),Z1479,Z1479⟩,⟨Z2217,Z6382,Z2217,Z2217⟩,⟨(R u124 (R (R Z3102 u122 122) u123 123) 124),Z7182,(R u124 (R (R Z3102 u122 122) u123 123) 124),(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3209 u122 122),Z7220,(R u65 Z22 65)⟩,⟨Z733,Z4417,Z733,Z733⟩,⟨(R u78 Z1532 78),(R Z5513 u96 96),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R Z2290 u112 112),Z6458,(R Z2290 u112 112),(R Z2290 u112 112)⟩⟩,⟨⟨(R u65 Z213 65),Z3470,Z7398,(R u65 Z213 65)⟩,⟨Z926,Z4690,Z926,Z926⟩,⟨Z1736,(R Z5645 u96 96),Z1736,Z1736⟩,⟨Z2446,Z6725,Z2446,Z2446⟩⟩,⟨⟨(R u65 Z427 65),Z3675,Z7561,(R u65 Z427 65)⟩,⟨Z1119,(R Z5032 u120 120),Z1119,Z1119⟩,⟨(R Z1919 u102 102),(R Z5853 u120 120),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2663 u123 123),Z6902,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R Z623 u14 14),Z3876,Z7838,(R Z623 u14 14)⟩,⟨Z1317,(R Z5341 u96 96),Z1317,Z1317⟩,⟨(R u121 Z2125 121),Z6198,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u117 Z2846 117),Z7051,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R u64 (R u48 Z3284 48) 64),Z7255,(R u68 (R u65 Z62 65) 68)⟩,⟨Z749,(R Z4438 u96 96),Z749,Z749⟩,⟨Z1563,Z5550,Z1563,Z1563⟩,⟨Z2336,Z6534,Z2336,Z2336⟩⟩,⟨⟨Z290,Z3527,Z7430,Z290⟩,⟨(R u4 Z987 4),(R Z4909 u102 102),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1788,(R Z5679 u102 102),Z1788,Z1788⟩,⟨(R u64 (R u48 Z2464 48) 64),Z6765,(R u64 (R u48 Z2464 48) 64),(R u64 (R u48 Z2464 48) 64)⟩⟩,⟨⟨Z476,Z3722,Z7650,Z476⟩,⟨(R u87 Z1165 87),Z5087,(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z1995,Z5986,Z1995,Z1995⟩,⟨(R u53 Z2722 53),Z6926,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4070 u96 96),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1349,Z5374,Z1349,Z1349⟩,⟨Z2163,Z6266,Z2163,Z2163⟩,⟨(R u57 Z2922 57),Z7093,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3373,Z7298,(R u4 Z154 4)⟩,⟨(R u78 Z785 78),(R Z4478 u102 102),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u64 Z1615 64),(R (R Z5592 u96 96) u102 102),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2365,Z6606,Z2365,Z2365⟩⟩,⟨⟨(R u4 Z339 4),Z3581,Z7461,(R u4 Z339 4)⟩,⟨(R u53 Z1043 53),(R (R Z4962 u91 91) u120 120),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u4 Z1822 4),Z5723,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6819,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R Z540 u91 91),Z3780,Z7690,(R Z540 u91 91)⟩,⟨(R Z1203 u23 23),(R Z5125 u96 96),(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨Z2024,Z6054,Z2024,Z2024⟩,⟨(R u117 Z2744 117),Z6953,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u78 Z695 78),Z4158,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u124 Z1436 124),(R Z5420 u91 91),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2195,Z6330,Z2195,Z2195⟩,⟨(R u57 Z2955 57),Z7156,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3420,Z7339,(R u68 Z171 68)⟩,⟨Z885,Z4585,Z885,Z885⟩,⟨Z1680,(R Z5616 u96 96),Z1680,Z1680⟩,⟨(R u48 Z2411 48),Z6666,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨(R u68 Z377 68),Z3620,Z7502,(R u68 Z377 68)⟩,⟨Z1095,(R Z4989 u96 96),Z1095,Z1095⟩,⟨(R u68 Z1860 68),Z5778,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2607 u122 122),Z6857,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R u68 Z580 68),Z3823,Z7757,(R u68 Z580 68)⟩,⟨(R u121 Z1271 121),Z5164,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2081 u112 112) u120 120),Z6126,(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨(R u53 Z2762 53),Z6993,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z711,Z4312,Z711,Z711⟩,⟨Z1496,(R Z5463 u91 91),Z1496,Z1496⟩,⟨Z2224,Z6402,Z2224,Z2224⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7188,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u121 (R u117 Z3149 117) 121),Z7194,(R u1 Z8 1)⟩,⟨Z717,(R (R Z4354 u91 91) u120 120),Z717,Z717⟩,⟨Z1501,(R Z5483 u91 91),Z1501,Z1501⟩,⟨(R Z2239 u123 123),Z6422,(R Z2239 u123 123),(R Z2239 u123 123)⟩⟩,⟨⟨(R u1 Z176 1),Z3428,Z7356,(R u1 Z176 1)⟩,⟨Z897,Z4626,Z897,Z897⟩,⟨(R u65 Z1700 65),(R Z5624 u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2416,Z6690,Z2416,Z2416⟩⟩,⟨⟨(R u1 Z389 1),Z3635,Z7525,(R u1 Z389 1)⟩,⟨Z1104,(R (R Z4998 u102 102) u120 120),Z1104,Z1104⟩,⟨(R u53 Z1874 53),(R Z5792 u120 120),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2618,Z6871,Z2618,Z2618⟩⟩,⟨⟨(R u68 Z589 68),Z3837,Z7803,(R u68 Z589 68)⟩,⟨Z1296,(R Z5188 u120 120),Z1296,Z1296⟩,⟨(R u57 Z2093 57),Z6150,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R Z2805 u102 102) u120 120),Z7010,(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3257,Z7230,(R u65 Z28 65)⟩,⟨Z738,(R (R Z4422 u96 96) u102 102),Z738,Z738⟩,⟨(R u78 Z1543 78),(R Z5520 u96 96),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2310,Z6474,Z2310,Z2310⟩⟩,⟨⟨Z228,Z3483,Z7409,Z228⟩,⟨(R u87 Z950 87),Z4708,(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R Z1760 u102 102),(R Z5654 u102 102),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R Z2451 u112 112),Z6740,(R Z2451 u112 112),(R Z2451 u112 112)⟩⟩,⟨⟨Z440,Z3686,Z7619,Z440⟩,⟨Z1124,(R Z5047 u120 120),Z1124,Z1124⟩,⟨Z1942,(R Z5865 u120 120),Z1942,Z1942⟩,⟨Z2670,Z6910,Z2670,Z2670⟩⟩,⟨⟨(R u78 Z629 78),Z3881,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1326,(R Z5347 u96 96),Z1326,Z1326⟩,⟨Z2145,Z6213,Z2145,Z2145⟩,⟨(R u64 Z2874 64),Z7066,(R u64 Z2874 64),(R u64 Z2874 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3325,Z7267,(R u4 (R u1 Z89 1) 4)⟩,⟨Z754,(R (R Z4454 u96 96) u120 120),Z754,Z754⟩,⟨(R Z1574 u23 23),Z5572,(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨Z2347,Z6554,Z2347,Z2347⟩⟩,⟨⟨(R Z307 u23 23),Z3546,Z7438,(R Z307 u23 23)⟩,⟨(R u68 Z1004 68),Z4938,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1799,(R Z5696 u102 102),Z1799,Z1799⟩,⟨(R u48 Z2469 48),Z6773,(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨Z505,Z3733,Z7665,Z505⟩,⟨(R u87 Z1177 87),(R Z5111 u120 120),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2007,Z6006,Z2007,Z2007⟩,⟨(R u53 Z2731 53),Z6934,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u78 Z684 78),Z4098,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1394,(R Z5386 u120 120),Z1394,Z1394⟩,⟨Z2175,Z6294,Z2175,Z2175⟩,⟨(R u121 Z2939 121),Z7112,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3382,Z7304,(R u68 Z160 68)⟩,⟨(R u65 Z840 65),(R Z4509 u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1620,(R Z5598 u96 96),Z1620,Z1620⟩,⟨(R (R Z2395 u102 102) u112 112),Z6630,(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩⟩,⟨⟨(R u4 Z347 4),Z3591,Z7471,(R u4 Z347 4)⟩,⟨(R u117 (R u87 Z1062 87) 117),(R Z4975 u120 120),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R u4 Z1833 4),(R Z5748 u120 120),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2560,Z6827,Z2560,Z2560⟩⟩,⟨⟨Z546,Z3787,Z7708,Z546⟩,⟨(R u87 Z1211 87),(R (R Z5134 u102 102) u120 120),(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨Z2029,Z6078,Z2029,Z2029⟩,⟨(R u117 Z2751 117),Z6973,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u78 Z700 78),Z4187,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1469,(R (R (R Z5431 u91 91) u96 96) u102 102),Z1469,Z1469⟩,⟨Z2207,Z6354,Z2207,Z2207⟩,⟨(R u57 Z3013 57),Z7165,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u64 Z3174 64),Z7199,(R u1 Z13 1)⟩,⟨Z722,(R Z4366 u91 91),Z722,Z722⟩,⟨Z1507,(R (R Z5499 u91 91) u120 120),Z1507,Z1507⟩,⟨(R u48 Z2243 48),Z6438,(R u48 Z2243 48),(R u48 Z2243 48)⟩⟩,⟨⟨(R u1 Z187 1),Z3445,Z7371,(R u1 Z187 1)⟩,⟨Z911,Z4642,Z911,Z911⟩,⟨Z1717,(R Z5630 u96 96),Z1717,Z1717⟩,⟨Z2439,Z6715,Z2439,Z2439⟩⟩,⟨⟨(R u1 Z405 1),Z3644,Z7546,(R u1 Z405 1)⟩,⟨Z1110,(R Z5008 u120 120),Z1110,Z1110⟩,⟨(R u53 Z1885 53),(R Z5812 u120 120),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2622,Z6884,Z2622,Z2622⟩⟩,⟨⟨Z599,Z3854,Z7812,Z599⟩,⟨Z1305,(R (R Z5323 u91 91) u120 120),Z1305,Z1305⟩,⟨(R u57 Z2102 57),Z6170,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u53 Z2809 53),Z7029,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3263 u123 123),Z7235,(R u65 Z32 65)⟩,⟨Z742,(R Z4429 u96 96),Z742,Z742⟩,⟨(R Z1548 u96 96),(R Z5531 u102 102),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2319,Z6486,Z2319,Z2319⟩⟩,⟨⟨Z251,Z3493,Z7421,Z251⟩,⟨(R u4 Z973 4),Z4730,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1764 u102 102),(R Z5662 u102 102),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u64 (R u48 Z2457 48) 64),Z6752,(R u64 (R u48 Z2457 48) 64),(R u64 (R u48 Z2457 48) 64)⟩⟩,⟨⟨(R Z462 u14 14),Z3712,Z7643,(R Z462 u14 14)⟩,⟨Z1128,Z5074,Z1128,Z1128⟩,⟨Z1948,Z5958,Z1948,Z1948⟩,⟨(R u124 Z2694 124),Z6915,(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R u78 Z634 78),Z3886,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R Z1337 u122 122),(R Z5352 u102 102),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2154,Z6234,Z2154,Z2154⟩,⟨(R u64 Z2879 64),Z7074,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3351,Z7278,(R u68 (R u65 Z115 65) 68)⟩,⟨Z758,(R Z4462 u96 96),Z758,Z758⟩,⟨(R u87 Z1599 87),(R Z5582 u120 120),(R u87 Z1599 87),(R u87 Z1599 87)⟩,⟨(R u48 Z2351 48),Z6574,(R u48 Z2351 48),(R u48 Z2351 48)⟩⟩,⟨⟨(R u87 Z321 87),Z3566,Z7448,(R u87 Z321 87)⟩,⟨(R u68 Z1012 68),(R Z4948 u120 120),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1808,(R (R Z5703 u102 102) u120 120),Z1808,Z1808⟩,⟨(R u64 (R u48 Z2473 48) 64),Z6785,(R u64 (R u48 Z2473 48) 64),(R u64 (R u48 Z2473 48) 64)⟩⟩,⟨⟨Z515,Z3739,Z7673,Z515⟩,⟨(R u87 Z1181 87),(R Z5116 u96 96),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2012,Z6022,Z2012,Z2012⟩,⟨(R u117 Z2737 117),Z6940,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u78 Z688 78),Z4118,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1399,Z5407,Z1399,Z1399⟩,⟨(R Z2185 u122 122),Z6306,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u121 Z2943 121),Z7122,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3390,Z7318,(R u68 Z164 68)⟩,⟨(R u65 Z854 65),(R Z4540 u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u64 Z1624 64),(R Z5606 u96 96),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u48 Z2404 48),Z6653,(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨(R u68 Z361 68),Z3596,Z7476,(R u68 Z361 68)⟩,⟨(R u117 Z1069 117),(R Z4980 u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u4 Z1838 4),(R Z5757 u120 120),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2581,Z6835,Z2581,Z2581⟩⟩,⟨⟨(R u4 Z555 4),Z3795,Z7720,(R u4 Z555 4)⟩,⟨(R u57 Z1242 57),Z5147,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u48 Z2038 48),Z6094,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u53 Z2755 53),Z6977,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u78 Z704 78),(R Z4261 u96 96),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1473,(R (R (R Z5439 u91 91) u96 96) u120 120),Z1473,Z1473⟩,⟨Z2214,Z6370,Z2214,Z2214⟩,⟨(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128),Z7179,(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128),(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3206 u122 122) u128 128),Z7209,(R u1 Z18 1)⟩,⟨Z729,Z4398,Z729,Z729⟩,⟨Z1515,(R (R Z5509 u96 96) u102 102),Z1515,Z1515⟩,⟨(R u124 Z2278 124),Z6454,(R u124 Z2278 124),(R u124 Z2278 124)⟩⟩,⟨⟨(R u65 Z207 65),Z3465,Z7385,(R u65 Z207 65)⟩,⟨Z916,Z4674,Z916,Z916⟩,⟨Z1724,(R Z5641 u96 96),Z1724,Z1724⟩,⟨Z2443,Z6720,Z2443,Z2443⟩⟩,⟨⟨(R u65 Z421 65),Z3651,Z7555,(R u65 Z421 65)⟩,⟨Z1116,Z5023,Z1116,Z1116⟩,⟨(R u117 Z1913 117),(R Z5828 u120 120),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2649,Z6895,Z2649,Z2649⟩⟩,⟨⟨(R Z620 u14 14),Z3873,Z7833,(R Z620 u14 14)⟩,⟨Z1313,Z5338,Z1313,Z1313⟩,⟨(R u121 Z2119 121),Z6186,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u117 Z2843 117),Z7046,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R u64 (R u48 Z3278 48) 64),Z7246,(R u4 (R u1 Z37 1) 4)⟩,⟨Z746,(R Z4434 u96 96),Z746,Z746⟩,⟨Z1557,Z5541,Z1557,Z1557⟩,⟨Z2323,Z6510,Z2323,Z2323⟩⟩,⟨⟨(R u78 Z268 78),Z3501,Z7427,(R u78 Z268 78)⟩,⟨(R u4 Z982 4),(R Z4906 u91 91),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1779,(R Z5670 u102 102),Z1779,Z1779⟩,⟨(R u48 Z2461 48),Z6760,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨(R u78 Z467 78),Z3718,Z7647,(R u78 Z467 78)⟩,⟨(R u87 Z1161 87),Z5080,(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z1982,Z5974,Z1982,Z1982⟩,⟨(R u124 Z2706 124),Z6921,(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨Z639,Z4058,Z639,Z639⟩,⟨Z1346,(R Z5362 u102 102),Z1346,Z1346⟩,⟨Z2159,Z6250,Z2159,Z2159⟩,⟨(R u57 Z2918 57),Z7084,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3357,Z7285,(R u4 Z144 4)⟩,⟨(R u48 Z768 48),(R Z4467 u96 96),(R u48 Z768 48),(R u48 Z768 48)⟩,⟨Z1612,(R (R Z5588 u96 96) u102 102),Z1612,Z1612⟩,⟨(R u48 Z2359 48),Z6590,(R u48 Z2359 48),(R u48 Z2359 48)⟩⟩,⟨⟨Z329,Z3575,Z7455,Z329⟩,⟨Z1023,(R (R Z4953 u91 91) u96 96),Z1023,Z1023⟩,⟨Z1816,Z5716,Z1816,Z1816⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6800,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨Z520,Z3763,Z7682,Z520⟩,⟨Z1198,(R Z5121 u96 96),Z1198,Z1198⟩,⟨Z2020,Z6042,Z2020,Z2020⟩,⟨(R u117 Z2741 117),Z6947,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u78 Z692 78),(R Z4130 u91 91),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R Z1419 u60 60),(R Z5414 u120 120),(R Z1419 u60 60),(R Z1419 u60 60)⟩,⟨Z2189,Z6322,Z2189,Z2189⟩,⟨(R u57 Z2952 57),Z7143,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3415,Z7334,(R u68 Z168 68)⟩,⟨Z873,(R Z4574 u120 120),Z873,Z873⟩,⟨Z1659,(R Z5611 u96 96),Z1659,Z1659⟩,⟨(R u48 Z2408 48),Z6660,(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨(R u68 Z371 68),Z3611,Z7483,(R u68 Z371 68)⟩,⟨Z1088,(R Z4985 u96 96),Z1088,Z1088⟩,⟨(R u68 Z1854 68),Z5766,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2598,Z6850,Z2598,Z2598⟩⟩,⟨⟨(R u4 Z563 4),Z3805,Z7754,(R u4 Z563 4)⟩,⟨(R u57 Z1251 57),Z5155,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R (R (R Z2077 u102 102) u112 112) u120 120),Z6114,(R (R (R Z2077 u102 102) u112 112) u120 120),(R (R (R Z2077 u102 102) u112 112) u120 120)⟩,⟨(R u53 Z2759 53),Z6984,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z708,Z4293,Z708,Z708⟩,⟨Z1485,(R (R (R Z5450 u91 91) u102 102) u120 120),Z1485,Z1485⟩,⟨Z2219,Z6386,Z2219,Z2219⟩,⟨(R (R u124 (R Z3103 u123 123) 124) u128 128),Z7184,(R (R u124 (R Z3103 u123 123) 124) u128 128),(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3211,Z7221,(R u65 Z24 65)⟩,⟨Z734,Z4418,Z734,Z734⟩,⟨Z1533,(R Z5515 u96 96),Z1533,Z1533⟩,⟨Z2295,Z6462,Z2295,Z2295⟩⟩,⟨⟨(R u65 Z214 65),Z3471,Z7399,(R u65 Z214 65)⟩,⟨(R Z938 u23 23),(R Z4696 u120 120),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1737,(R Z5646 u96 96),Z1737,Z1737⟩,⟨Z2447,Z6729,Z2447,Z2447⟩⟩,⟨⟨(R u65 Z428 65),Z3677,Z7562,(R u65 Z428 65)⟩,⟨Z1120,Z5034,Z1120,Z1120⟩,⟨Z1931,Z5855,Z1931,Z1931⟩,⟨(R Z2665 u123 123),Z6904,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R Z624 u14 14),Z3877,Z7840,(R Z624 u14 14)⟩,⟨Z1319,(R Z5342 u96 96),Z1319,Z1319⟩,⟨(R u121 Z2126 121),Z6202,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u117 (R u87 Z2847 87) 117),Z7053,(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3317,Z7259,(R u68 (R u65 Z63 65) 68)⟩,⟨Z750,(R Z4445 u96 96),Z750,Z750⟩,⟨Z1565,Z5553,Z1565,Z1565⟩,⟨Z2342,Z6538,Z2342,Z2342⟩⟩,⟨⟨(R Z302 u23 23),Z3530,Z7431,(R Z302 u23 23)⟩,⟨(R u4 Z989 4),Z4911,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1789,(R (R Z5683 u102 102) u120 120),Z1789,Z1789⟩,⟨(R u48 Z2465 48),Z6766,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨(R u78 Z479 78),Z3724,Z7654,(R u78 Z479 78)⟩,⟨(R u87 Z1166 87),(R (R Z5089 u91 91) u96 96),(R u87 Z1166 87),(R u87 Z1166 87)⟩,⟨Z1998,Z5990,Z1998,Z1998⟩,⟨(R u53 Z2724 53),Z6928,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4072 u96 96),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1358,Z5376,Z1358,Z1358⟩,⟨Z2164,Z6270,Z2164,Z2164⟩,⟨(R u57 Z2926 57),Z7105,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3375,Z7299,(R u4 Z155 4)⟩,⟨(R u78 Z786 78),(R Z4484 u102 102),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u64 Z1616 64),(R (R Z5593 u96 96) u102 102),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2380,Z6610,Z2380,Z2380⟩⟩,⟨⟨(R u4 Z340 4),Z3583,Z7462,(R u4 Z340 4)⟩,⟨(R u117 (R u87 Z1053 87) 117),(R Z4965 u91 91),(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨(R u4 Z1825 4),Z5724,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6821,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z541,Z3782,Z7691,Z541⟩,⟨(R Z1205 u23 23),(R Z5126 u96 96),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2025,Z6058,Z2025,Z2025⟩,⟨(R u117 Z2745 117),Z6957,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u78 Z696 78),Z4169,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5422 u91 91),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2196,Z6334,Z2196,Z2196⟩,⟨(R u57 Z2956 57),Z7159,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3422,Z7340,(R u68 Z172 68)⟩,⟨Z887,Z4586,Z887,Z887⟩,⟨(R u65 Z1689 65),(R Z5617 u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2412,Z6668,Z2412,Z2412⟩⟩,⟨⟨(R u68 Z378 68),Z3621,Z7505,(R u68 Z378 68)⟩,⟨Z1098,(R Z4990 u96 96),Z1098,Z1098⟩,⟨(R u68 Z1862 68),Z5782,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R Z2608 u122 122),Z6860,(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R u68 Z581 68),Z3827,Z7763,(R u68 Z581 68)⟩,⟨(R u121 Z1279 121),(R Z5168 u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z2082 u102 102) u112 112) u120 120),Z6130,(R (R (R Z2082 u102 102) u112 112) u120 120),(R (R (R Z2082 u102 102) u112 112) u120 120)⟩,⟨(R u53 Z2763 53),Z6995,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z712,(R Z4314 u91 91),Z712,Z712⟩,⟨Z1497,(R Z5468 u91 91),Z1497,Z1497⟩,⟨Z2226,Z6406,Z2226,Z2226⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7189,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3158,Z7195,(R u1 Z9 1)⟩,⟨Z718,(R (R Z4355 u91 91) u120 120),Z718,Z718⟩,⟨Z1502,(R (R Z5484 u91 91) u120 120),Z1502,Z1502⟩,⟨(R Z2240 u123 123),Z6426,(R Z2240 u123 123),(R Z2240 u123 123)⟩⟩,⟨⟨(R u1 Z180 1),Z3430,Z7364,(R u1 Z180 1)⟩,⟨Z899,Z4629,Z899,Z899⟩,⟨(R u65 Z1703 65),(R Z5626 u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2417,Z6694,Z2417,Z2417⟩⟩,⟨⟨(R u1 Z392 1),Z3637,Z7533,(R u1 Z392 1)⟩,⟨Z1105,(R Z5000 u102 102),Z1105,Z1105⟩,⟨(R u53 Z1877 53),Z5795,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2619,Z6872,Z2619,Z2619⟩⟩,⟨⟨(R u68 Z590 68),Z3839,Z7804,(R u68 Z590 68)⟩,⟨Z1299,(R Z5189 u120 120),Z1299,Z1299⟩,⟨(R u57 Z2095 57),Z6154,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2806,Z7023,Z2806,Z2806⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z3258 u123 123) u128 128),Z7232,(R u65 Z29 65)⟩,⟨Z739,(R (R Z4424 u96 96) u102 102),Z739,Z739⟩,⟨Z1544,(R Z5521 u102 102),Z1544,Z1544⟩,⟨Z2313,Z6478,Z2313,Z2313⟩⟩,⟨⟨Z244,Z3488,Z7411,Z244⟩,⟨(R u87 Z956 87),(R Z4716 u120 120),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R Z1761 u102 102),(R Z5655 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2452 u112 112),Z6742,(R Z2452 u112 112),(R Z2452 u112 112)⟩⟩,⟨⟨Z450,Z3707,Z7620,Z450⟩,⟨Z1125,(R Z5052 u120 120),Z1125,Z1125⟩,⟨Z1945,Z5868,Z1945,Z1945⟩,⟨Z2678,Z6911,Z2678,Z2678⟩⟩,⟨⟨(R u78 Z631 78),Z3882,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1328,(R (R Z5348 u96 96) u120 120),Z1328,Z1328⟩,⟨Z2147,Z6218,Z2147,Z2147⟩,⟨(R u64 Z2876 64),Z7069,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3331,Z7268,(R u4 (R u1 Z90 1) 4)⟩,⟨Z755,(R (R Z4455 u96 96) u120 120),Z755,Z755⟩,⟨(R u87 Z1593 87),(R Z5573 u120 120),(R u87 Z1593 87),(R u87 Z1593 87)⟩,⟨Z2348,Z6558,Z2348,Z2348⟩⟩,⟨⟨(R u87 Z315 87),Z3547,Z7440,(R u87 Z315 87)⟩,⟨(R u68 Z1006 68),(R Z4939 u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1802,(R Z5697 u102 102),Z1802,Z1802⟩,⟨(R u64 (R u48 Z2470 48) 64),Z6780,(R u64 (R u48 Z2470 48) 64),(R u64 (R u48 Z2470 48) 64)⟩⟩,⟨⟨Z506,Z3735,Z7667,Z506⟩,⟨(R u87 Z1178 87),Z5113,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2008,Z6010,Z2008,Z2008⟩,⟨(R u53 Z2732 53),Z6935,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u78 Z685 78),(R Z4106 u120 120),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1395,(R Z5393 u120 120),Z1395,Z1395⟩,⟨Z2177,Z6298,Z2177,Z2177⟩,⟨(R u121 Z2940 121),Z7114,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3384,Z7305,(R u68 Z161 68)⟩,⟨(R u65 Z843 65),(R Z4510 u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u64 Z1621 64),(R Z5599 u96 96),(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨Z2401,Z6638,Z2401,Z2401⟩⟩,⟨⟨(R u4 Z351 4),Z3593,Z7472,(R u4 Z351 4)⟩,⟨(R u117 (R u87 Z1064 87) 117),Z4977,(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨(R u4 Z1834 4),(R Z5749 u120 120),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2572,Z6831,Z2572,Z2572⟩⟩,⟨⟨(R u4 Z548 4),Z3789,Z7712,(R u4 Z548 4)⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z5136 u102 102),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2030,Z6082,Z2030,Z2030⟩,⟨(R u117 Z2752 117),Z6974,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u78 Z701 78),Z4188,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1470,(R (R Z5433 u91 91) u96 96),Z1470,Z1470⟩,⟨Z2208,Z6358,Z2208,Z2208⟩,⟨(R u57 Z3014 57),Z7170,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3183,Z7200,(R u1 Z14 1)⟩,⟨Z723,(R Z4368 u91 91),Z723,Z723⟩,⟨Z1509,(R (R Z5504 u91 91) u120 120),Z1509,Z1509⟩,⟨(R Z2266 u60 60),Z6442,(R Z2266 u60 60),(R Z2266 u60 60)⟩⟩,⟨⟨(R u1 Z193 1),Z3446,Z7377,(R u1 Z193 1)⟩,⟨Z913,Z4644,Z913,Z913⟩,⟨Z1718,(R Z5631 u96 96),Z1718,Z1718⟩,⟨Z2440,Z6716,Z2440,Z2440⟩⟩,⟨⟨Z410,Z3645,Z7548,Z410⟩,⟨Z1113,Z5010,Z1113,Z1113⟩,⟨(R u53 Z1891 53),(R Z5813 u120 120),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2623,Z6886,Z2623,Z2623⟩⟩,⟨⟨Z615,Z3861,Z7819,Z615⟩,⟨Z1309,(R Z5327 u96 96),Z1309,Z1309⟩,⟨(R u121 Z2112 121),Z6174,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u53 Z2817 53),Z7038,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u64 (R u48 Z3267 48) 64),Z7236,(R u65 Z33 65)⟩,⟨Z743,(R Z4430 u96 96),Z743,Z743⟩,⟨Z1553,Z5536,Z1553,Z1553⟩,⟨Z2320,Z6494,Z2320,Z2320⟩⟩,⟨⟨(R Z254 u14 14),Z3495,Z7423,(R Z254 u14 14)⟩,⟨(R u4 Z976 4),Z4731,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1765,(R Z5663 u102 102),Z1765,Z1765⟩,⟨(R u48 Z2458 48),Z6753,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z464,Z3713,Z7644,Z464⟩,⟨(R u87 Z1157 87),(R Z5075 u96 96),(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨Z1949,Z5962,Z1949,Z1949⟩,⟨Z2696,Z6917,Z2696,Z2696⟩⟩,⟨⟨(R u78 Z635 78),Z3954,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R Z1338 u122 122),(R Z5355 u102 102),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2156,Z6238,Z2156,Z2156⟩,⟨Z2882,Z7075,Z2882,Z2882⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3352,Z7279,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u48 Z765 48),(R Z4464 u96 96),(R u48 Z765 48),(R u48 Z765 48)⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z5583 u120 120),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2353,Z6578,Z2353,Z2353⟩⟩,⟨⟨Z322,Z3568,Z7449,Z322⟩,⟨(R u68 Z1013 68),Z4950,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1813,(R (R Z5704 u102 102) u120 120),Z1813,Z1813⟩,⟨(R u64 (R u48 Z2474 48) 64),Z6787,(R u64 (R u48 Z2474 48) 64),(R u64 (R u48 Z2474 48) 64)⟩⟩,⟨⟨Z517,Z3741,Z7674,Z517⟩,⟨Z1182,(R Z5117 u96 96),Z1182,Z1182⟩,⟨Z2013,Z6030,Z2013,Z2013⟩,⟨(R u117 Z2738 117),Z6942,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u78 Z689 78),Z4126,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1406,(R Z5408 u120 120),Z1406,Z1406⟩,⟨(R Z2186 u122 122),Z6310,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u121 Z2944 121),Z7131,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3405,Z7326,(R u68 Z165 68)⟩,⟨Z859,Z4560,Z859,Z859⟩,⟨(R u64 Z1625 64),(R Z5607 u96 96),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u48 Z2405 48),Z6654,(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨(R u68 Z365 68),Z3601,Z7477,(R u68 Z365 68)⟩,⟨Z1076,(R Z4981 u96 96),Z1076,Z1076⟩,⟨(R u68 Z1848 68),Z5759,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2582,Z6837,Z2582,Z2582⟩⟩,⟨⟨(R u4 Z557 4),Z3799,Z7724,(R u4 Z557 4)⟩,⟨(R u57 Z1245 57),Z5148,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2042,Z6102,Z2042,Z2042⟩,⟨(R u53 Z2756 53),Z6978,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z705,(R Z4264 u96 96),Z705,Z705⟩,⟨Z1474,(R (R Z5441 u91 91) u96 96),Z1474,Z1474⟩,⟨Z2215,Z6374,Z2215,Z2215⟩,⟨(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128),Z7180,(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128),(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3207 u122 122) u128 128),Z7211,(R u65 Z20 65)⟩,⟨Z730,(R Z4408 u120 120),Z730,Z730⟩,⟨Z1518,(R Z5511 u96 96),Z1518,Z1518⟩,⟨(R u124 Z2282 124),Z6455,(R u124 Z2282 124),(R u124 Z2282 124)⟩⟩,⟨⟨(R u65 Z208 65),Z3467,Z7386,(R u65 Z208 65)⟩,⟨Z917,Z4676,Z917,Z917⟩,⟨Z1729,(R Z5642 u96 96),Z1729,Z1729⟩,⟨Z2444,Z6721,Z2444,Z2444⟩⟩,⟨⟨(R u65 Z422 65),Z3671,Z7557,(R u65 Z422 65)⟩,⟨Z1117,(R Z5025 u120 120),Z1117,Z1117⟩,⟨(R u117 Z1914 117),(R Z5833 u120 120),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R Z2660 u123 123),Z6899,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R Z621 u14 14),Z3874,Z7834,(R Z621 u14 14)⟩,⟨Z1315,Z5339,Z1315,Z1315⟩,⟨(R u121 Z2121 121),Z6190,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2844 117),Z7047,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R u64 Z3279 64),Z7251,(R u4 (R u1 Z38 1) 4)⟩,⟨Z747,(R Z4436 u96 96),Z747,Z747⟩,⟨Z1559,Z5545,Z1559,Z1559⟩,⟨Z2325,Z6518,Z2325,Z2325⟩⟩,⟨⟨(R Z277 u102 102),Z3503,Z7428,(R Z277 u102 102)⟩,⟨(R u4 Z984 4),Z4907,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1782,(R Z5671 u102 102),Z1782,Z1782⟩,⟨(R u64 (R u48 Z2462 48) 64),Z6762,(R u64 (R u48 Z2462 48) 64),(R u64 (R u48 Z2462 48) 64)⟩⟩,⟨⟨(R u78 Z472 78),Z3719,Z7648,(R u78 Z472 78)⟩,⟨(R u87 Z1163 87),(R Z5084 u120 120),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z1984,Z5978,Z1984,Z1984⟩,⟨(R u124 Z2707 124),Z6923,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨Z640,(R Z4062 u91 91),Z640,Z640⟩,⟨Z1347,(R Z5369 u120 120),Z1347,Z1347⟩,⟨Z2161,Z6254,Z2161,Z2161⟩,⟨(R u57 Z2920 57),Z7087,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3359,Z7290,(R u4 Z152 4)⟩,⟨(R u48 Z778 48),(R Z4468 u96 96),(R u48 Z778 48),(R u48 Z778 48)⟩,⟨(R u64 Z1613 64),(R (R Z5589 u96 96) u102 102),(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R u48 Z2360 48),Z6594,(R u48 Z2360 48),(R u48 Z2360 48)⟩⟩,⟨⟨Z334,Z3578,Z7457,Z334⟩,⟨(R u53 Z1032 53),(R Z4956 u91 91),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1817,Z5719,Z1817,Z1817⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6816,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z523,Z3775,Z7683,Z523⟩,⟨Z1200,(R Z5122 u96 96),Z1200,Z1200⟩,⟨Z2021,Z6046,Z2021,Z2021⟩,⟨(R u117 Z2742 117),Z6949,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u78 Z693 78),Z4134,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R Z1420 u60 60),Z5417,(R Z1420 u60 60),(R Z1420 u60 60)⟩,⟨Z2190,Z6326,Z2190,Z2190⟩,⟨(R u57 Z2953 57),Z7146,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3417,Z7335,(R u68 Z169 68)⟩,⟨Z879,(R Z4576 u120 120),Z879,Z879⟩,⟨(R u1 Z1663 1),(R (R Z5613 u96 96) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u48 Z2409 48),Z6661,(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨(R u68 Z372 68),Z3613,Z7486,(R u68 Z372 68)⟩,⟨Z1090,(R Z4986 u96 96),Z1090,Z1090⟩,⟨(R u68 Z1857 68),(R Z5775 u120 120),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2599,Z6854,Z2599,Z2599⟩⟩,⟨⟨(R u68 Z574 68),Z3806,Z7755,(R u68 Z574 68)⟩,⟨(R u121 Z1268 121),Z5156,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2078 u102 102) u112 112),Z6118,(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,⟨(R u53 Z2760 53),Z6986,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z709,(R Z4299 u120 120),Z709,Z709⟩,⟨Z1487,(R (R Z5453 u91 91) u102 102),Z1487,Z1487⟩,⟨Z2220,Z6390,Z2220,Z2220⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7185,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u64 Z3221 64),Z7227,(R u65 Z25 65)⟩,⟨Z735,Z4419,Z735,Z735⟩,⟨(R u78 Z1534 78),(R Z5516 u96 96),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2296,Z6466,Z2296,Z2296⟩⟩,⟨⟨(R u65 Z218 65),Z3472,Z7400,(R u65 Z218 65)⟩,⟨(R Z940 u23 23),Z4701,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1738,(R (R Z5648 u96 96) u120 120),Z1738,Z1738⟩,⟨(R Z2448 u112 112),Z6733,(R Z2448 u112 112),(R Z2448 u112 112)⟩⟩,⟨⟨(R u65 Z430 65),Z3680,Z7568,(R u65 Z430 65)⟩,⟨Z1121,Z5042,Z1121,Z1121⟩,⟨Z1935,(R Z5858 u120 120),Z1935,Z1935⟩,⟨Z2666,Z6905,Z2666,Z2666⟩⟩,⟨⟨(R u78 Z626 78),Z3878,Z7843,(R u78 Z626 78)⟩,⟨Z1320,(R Z5343 u96 96),Z1320,Z1320⟩,⟨(R u121 Z2128 121),Z6206,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u117 (R u87 Z2848 87) 117),Z7056,(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3319,Z7261,(R u68 (R u65 Z64 65) 68)⟩,⟨Z751,(R Z4449 u96 96),Z751,Z751⟩,⟨Z1566,(R Z5555 u120 120),Z1566,Z1566⟩,⟨Z2344,Z6542,Z2344,Z2344⟩⟩,⟨⟨Z303,Z3531,Z7432,Z303⟩,⟨(R u4 Z990 4),Z4913,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1790,(R Z5685 u102 102),Z1790,Z1790⟩,⟨(R u64 (R u48 Z2466 48) 64),Z6767,(R u64 (R u48 Z2466 48) 64),(R u64 (R u48 Z2466 48) 64)⟩⟩,⟨⟨(R u78 Z485 78),Z3725,Z7660,(R u78 Z485 78)⟩,⟨(R u87 Z1169 87),(R (R Z5098 u91 91) u120 120),(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z2001,Z5994,Z2001,Z2001⟩,⟨(R u53 Z2725 53),Z6929,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u78 Z681 78),(R Z4074 u102 102),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1359,(R Z5378 u120 120),Z1359,Z1359⟩,⟨Z2166,Z6278,Z2166,Z2166⟩,⟨(R u57 Z2927 57),Z7107,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3376,Z7301,(R u4 Z156 4)⟩,⟨(R (R Z809 u96 96) u112 112),(R Z4493 u102 102),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1617,(R (R (R Z5594 u96 96) u102 102) u120 120),Z1617,Z1617⟩,⟨(R u78 Z2381 78),Z6614,(R u78 Z2381 78),(R u78 Z2381 78)⟩⟩,⟨⟨(R u4 Z341 4),Z3585,Z7466,(R u4 Z341 4)⟩,⟨(R u117 Z1056 117),(R Z4966 u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1827 4),(R Z5728 u120 120),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6822,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R Z543 u91 91),Z3783,Z7699,(R Z543 u91 91)⟩,⟨(R Z1207 u23 23),(R Z5128 u102 102),(R Z1207 u23 23),(R Z1207 u23 23)⟩,⟨Z2026,Z6062,Z2026,Z2026⟩,⟨(R u117 Z2747 117),Z6964,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u78 Z697 78),Z4182,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1447,(R Z5425 u91 91),Z1447,Z1447⟩,⟨Z2198,Z6338,Z2198,Z2198⟩,⟨(R u57 Z3010 57),Z7160,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3424,Z7341,(R u68 Z173 68)⟩,⟨Z888,Z4587,Z888,Z888⟩,⟨(R u65 Z1692 65),(R Z5619 u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2413,Z6674,Z2413,Z2413⟩⟩,⟨⟨(R u68 Z379 68),Z3625,Z7506,(R u68 Z379 68)⟩,⟨Z1100,(R Z4991 u102 102),Z1100,Z1100⟩,⟨(R u68 Z1863 68),(R Z5784 u120 120),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R Z2610 u122 122),Z6861,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u68 Z583 68),Z3830,Z7785,(R u68 Z583 68)⟩,⟨(R u121 Z1280 121),Z5170,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2083,Z6138,Z2083,Z2083⟩,⟨(R u117 Z2784 117),Z6997,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z713,(R (R Z4318 u91 91) u96 96),Z713,Z713⟩,⟨Z1498,(R (R Z5469 u91 91) u120 120),Z1498,Z1498⟩,⟨Z2233,Z6410,Z2233,Z2233⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7190,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u64 Z3170 64),Z7196,(R u1 Z11 1)⟩,⟨Z719,(R (R Z4356 u91 91) u120 120),Z719,Z719⟩,⟨Z1504,(R Z5494 u91 91),Z1504,Z1504⟩,⟨(R Z2241 u123 123),Z6430,(R Z2241 u123 123),(R Z2241 u123 123)⟩⟩,⟨⟨(R u1 Z181 1),Z3441,Z7366,(R u1 Z181 1)⟩,⟨Z901,Z4632,Z901,Z901⟩,⟨Z1706,(R Z5627 u96 96),Z1706,Z1706⟩,⟨Z2419,Z6702,Z2419,Z2419⟩⟩,⟨⟨(R u1 Z396 1),Z3641,Z7535,(R u1 Z396 1)⟩,⟨Z1107,(R Z5001 u102 102),Z1107,Z1107⟩,⟨(R u53 Z1879 53),Z5802,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2620,Z6878,Z2620,Z2620⟩⟩,⟨⟨(R u68 Z592 68),Z3840,Z7805,(R u68 Z592 68)⟩,⟨Z1300,Z5192,Z1300,Z1300⟩,⟨(R u57 Z2097 57),Z6158,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u53 Z2807 53),Z7024,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z3259 u123 123) u128 128),Z7233,(R u65 Z30 65)⟩,⟨Z740,(R Z4425 u96 96),Z740,Z740⟩,⟨(R u78 Z1545 78),(R (R Z5528 u102 102) u120 120),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2316,Z6480,Z2316,Z2316⟩⟩,⟨⟨(R Z249 u14 14),Z3489,Z7415,(R Z249 u14 14)⟩,⟨(R Z967 u91 91),(R Z4718 u120 120),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1762,(R (R Z5659 u102 102) u120 120),Z1762,Z1762⟩,⟨(R u48 Z2455 48),Z6746,(R u48 Z2455 48),(R u48 Z2455 48)⟩⟩,⟨⟨Z456,Z3708,Z7633,Z456⟩,⟨Z1126,(R Z5053 u120 120),Z1126,Z1126⟩,⟨Z1946,(R Z5871 u120 120),Z1946,Z1946⟩,⟨(R Z2691 u60 60),Z6913,(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨(R u78 Z632 78),Z3883,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1331,(R Z5350 u96 96),Z1331,Z1331⟩,⟨Z2149,Z6222,Z2149,Z2149⟩,⟨(R u64 Z2877 64),Z7070,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3337,Z7272,(R u4 (R u1 Z91 1) 4)⟩,⟨Z756,(R (R Z4456 u96 96) u120 120),Z756,Z756⟩,⟨(R u87 Z1594 87),Z5576,(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨(R u48 Z2349 48),Z6562,(R u48 Z2349 48),(R u48 Z2349 48)⟩⟩,⟨⟨Z316,Z3550,Z7445,Z316⟩,⟨(R u68 Z1008 68),(R Z4940 u102 102),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1803,(R (R Z5698 u102 102) u120 120),Z1803,Z1803⟩,⟨(R u64 (R u48 Z2471 48) 64),Z6781,(R u64 (R u48 Z2471 48) 64),(R u64 (R u48 Z2471 48) 64)⟩⟩,⟨⟨Z512,Z3737,Z7669,Z512⟩,⟨(R u87 Z1179 87),Z5114,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2009,Z6014,Z2009,Z2009⟩,⟨(R u53 Z2735 53),Z6937,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u78 Z686 78),(R Z4108 u120 120),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1396,Z5403,Z1396,Z1396⟩,⟨Z2180,Z6302,Z2180,Z2180⟩,⟨(R u121 Z2941 121),Z7115,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3385,Z7308,(R u68 Z162 68)⟩,⟨(R u65 Z845 65),(R Z4511 u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u64 Z1622 64),(R Z5600 u96 96),(R u64 Z1622 64),(R u64 Z1622 64)⟩,⟨(R u48 Z2402 48),Z6642,(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨(R u4 Z352 4),Z3594,Z7474,(R u4 Z352 4)⟩,⟨(R u117 (R u87 Z1065 87) 117),Z4978,(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨(R u4 Z1836 4),Z5753,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2573,Z6832,Z2573,Z2573⟩⟩,⟨⟨(R u4 Z551 4),Z3791,Z7716,(R u4 Z551 4)⟩,⟨Z1235,(R Z5137 u102 102),Z1235,Z1235⟩,⟨(R u48 Z2032 48),Z6086,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2753,Z6975,Z2753,Z2753⟩⟩,⟨⟨(R u78 Z702 78),(R Z4254 u91 91),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1471,(R (R Z5434 u91 91) u96 96),Z1471,Z1471⟩,⟨Z2210,Z6362,Z2210,Z2210⟩,⟨(R u57 Z3015 57),Z7173,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3204,Z7203,(R u1 Z15 1)⟩,⟨Z724,(R Z4370 u96 96),Z724,Z724⟩,⟨Z1511,(R (R Z5505 u91 91) u120 120),Z1511,Z1511⟩,⟨(R u124 Z2271 124),Z6450,(R u124 Z2271 124),(R u124 Z2271 124)⟩⟩,⟨⟨(R u65 Z202 65),Z3447,Z7383,(R u65 Z202 65)⟩,⟨Z914,Z4646,Z914,Z914⟩,⟨Z1720,(R Z5638 u96 96),Z1720,Z1720⟩,⟨Z2441,Z6717,Z2441,Z2441⟩⟩,⟨⟨(R u65 Z415 65),Z3647,Z7553,(R u65 Z415 65)⟩,⟨Z1114,(R Z5017 u120 120),Z1114,Z1114⟩,⟨(R u117 Z1909 117),Z5823,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2634,Z6889,Z2634,Z2634⟩⟩,⟨⟨Z618,Z3866,Z7820,Z618⟩,⟨Z1310,Z5330,Z1310,Z1310⟩,⟨(R u121 Z2115 121),Z6178,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u53 Z2818 53),Z7041,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u64 (R u48 Z3272 48) 64),Z7238,(R u65 Z34 65)⟩,⟨Z744,(R Z4432 u96 96),Z744,Z744⟩,⟨Z1554,(R Z5538 u120 120),Z1554,Z1554⟩,⟨Z2321,Z6498,Z2321,Z2321⟩⟩,⟨⟨(R u78 Z256 78),Z3498,Z7424,(R u78 Z256 78)⟩,⟨(R u4 Z978 4),Z4732,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1770,(R Z5664 u102 102),Z1770,Z1770⟩,⟨(R u48 Z2459 48),Z6757,(R u48 Z2459 48),(R u48 Z2459 48)⟩⟩,⟨⟨(R Z465 u14 14),Z3715,Z7645,(R Z465 u14 14)⟩,⟨(R u87 Z1158 87),(R Z5076 u102 102),(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z1950,Z5966,Z1950,Z1950⟩,⟨(R u124 Z2700 124),Z6919,(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨Z637,Z4050,Z637,Z637⟩,⟨(R Z1339 u122 122),(R (R Z5359 u102 102) u120 120),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2157,Z6242,Z2157,Z2157⟩,⟨(R u57 Z2914 57),Z7076,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3353,Z7280,(R u68 (R u65 Z117 65) 68)⟩,⟨Z766,(R Z4465 u96 96),Z766,Z766⟩,⟨Z1609,Z5586,Z1609,Z1609⟩,⟨Z2354,Z6582,Z2354,Z2354⟩⟩,⟨⟨(R u87 Z323 87),Z3570,Z7450,(R u87 Z323 87)⟩,⟨(R u68 Z1015 68),Z4951,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1814,(R Z5707 u102 102),Z1814,Z1814⟩,⟨(R u48 Z2476 48),Z6788,(R u48 Z2476 48),(R u48 Z2476 48)⟩⟩,⟨⟨Z518,Z3756,Z7675,Z518⟩,⟨Z1195,(R Z5118 u96 96),Z1195,Z1195⟩,⟨Z2014,Z6034,Z2014,Z2014⟩,⟨(R u117 Z2739 117),Z6943,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u78 Z690 78),Z4127,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1415,Z5411,Z1415,Z1415⟩,⟨(R Z2187 u122 122),Z6314,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R (R (R u121 Z2945 121) u122 122) u123 123),Z7135,(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3412,Z7332,(R u68 Z166 68)⟩,⟨Z864,Z4568,Z864,Z864⟩,⟨(R u64 Z1626 64),(R Z5608 u96 96),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u48 Z2406 48),Z6657,(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨(R u68 Z366 68),Z3602,Z7479,(R u68 Z366 68)⟩,⟨Z1082,(R Z4982 u96 96),Z1082,Z1082⟩,⟨(R u68 Z1851 68),Z5762,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2583,Z6840,Z2583,Z2583⟩⟩,⟨⟨(R u4 Z560 4),Z3801,Z7728,(R u4 Z560 4)⟩,⟨(R u57 Z1248 57),Z5149,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u48 Z2044 48),Z6106,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u53 Z2757 53),Z6980,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z706,Z4276,Z706,Z706⟩,⟨Z1476,(R (R Z5442 u91 91) u96 96),Z1476,Z1476⟩,⟨Z2216,Z6378,Z2216,Z2216⟩,⟨(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128),Z7181,(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128),(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3208 u128 128),Z7213,(R u65 Z21 65)⟩,⟨Z732,Z4414,Z732,Z732⟩,⟨(R Z1526 u14 14),(R Z5512 u96 96),(R Z1526 u14 14),(R Z1526 u14 14)⟩,⟨(R u124 Z2284 124),Z6456,(R u124 Z2284 124),(R u124 Z2284 124)⟩⟩,⟨⟨(R u65 Z212 65),Z3469,Z7395,(R u65 Z212 65)⟩,⟨Z921,(R Z4680 u120 120),Z921,Z921⟩,⟨Z1734,(R (R Z5643 u96 96) u120 120),Z1734,Z1734⟩,⟨Z2445,Z6724,Z2445,Z2445⟩⟩,⟨⟨(R u65 Z424 65),Z3674,Z7558,(R u65 Z424 65)⟩,⟨Z1118,Z5030,Z1118,Z1118⟩,⟨(R u117 Z1917 117),(R Z5834 u120 120),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R Z2661 u123 123),Z6901,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R Z622 u14 14),Z3875,Z7837,(R Z622 u14 14)⟩,⟨Z1316,(R (R Z5340 u96 96) u102 102),Z1316,Z1316⟩,⟨(R u121 Z2123 121),Z6194,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 (R u87 Z2845 87) 117),Z7048,(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R u64 (R u48 Z3280 48) 64),Z7253,(R u4 (R u1 Z39 1) 4)⟩,⟨Z748,(R Z4437 u96 96),Z748,Z748⟩,⟨Z1560,(R Z5547 u120 120),Z1560,Z1560⟩,⟨Z2334,Z6526,Z2334,Z2334⟩⟩,⟨⟨Z281,Z3505,Z7429,Z281⟩,⟨(R u4 Z986 4),(R Z4908 u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1787,(R (R Z5676 u102 102) u120 120),Z1787,Z1787⟩,⟨(R u48 Z2463 48),Z6764,(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨(R u78 Z473 78),Z3721,Z7649,(R u78 Z473 78)⟩,⟨(R u87 Z1164 87),Z5086,(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z1986,Z5982,Z1986,Z1986⟩,⟨(R Z2715 u120 120),Z6924,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨Z651,Z4066,Z651,Z651⟩,⟨Z1348,Z5371,Z1348,Z1348⟩,⟨Z2162,Z6262,Z2162,Z2162⟩,⟨(R u57 Z2921 57),Z7089,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3372,Z7295,(R u4 Z153 4)⟩,⟨(R Z779 u14 14),(R Z4476 u102 102),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1614,(R (R Z5590 u96 96) u102 102),Z1614,Z1614⟩,⟨(R u48 Z2362 48),Z6602,(R u48 Z2362 48),(R u48 Z2362 48)⟩⟩,⟨⟨(R u4 Z335 4),Z3579,Z7459,(R u4 Z335 4)⟩,⟨(R u53 Z1041 53),(R Z4960 u91 91),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1818,(R Z5721 u120 120),Z1818,Z1818⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6818,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨Z532,Z3778,Z7685,Z532⟩,⟨Z1202,(R (R Z5123 u96 96) u120 120),Z1202,Z1202⟩,⟨Z2023,Z6050,Z2023,Z2023⟩,⟨(R u117 Z2743 117),Z6952,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u78 Z694 78),(R Z4137 u96 96),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u124 Z1435 124),(R (R Z5418 u91 91) u96 96),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2194,Z6328,Z2194,Z2194⟩,⟨(R u57 Z2954 57),Z7152,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3418,Z7337,(R u68 Z170 68)⟩,⟨Z882,Z4584,Z882,Z882⟩,⟨(R u1 Z1677 1),(R Z5615 u96 96),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u48 Z2410 48),Z6662,(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨(R u68 Z373 68),Z3614,Z7495,(R u68 Z373 68)⟩,⟨Z1093,(R (R Z4987 u96 96) u120 120),Z1093,Z1093⟩,⟨(R u68 Z1859 68),Z5777,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2602,Z6856,Z2602,Z2602⟩⟩,⟨⟨(R u68 Z577 68),Z3808,Z7756,(R u68 Z577 68)⟩,⟨(R u121 Z1270 121),(R Z5161 u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R Z2080 u102 102) u112 112) u120 120),Z6122,(R (R (R Z2080 u102 102) u112 112) u120 120),(R (R (R Z2080 u102 102) u112 112) u120 120)⟩,⟨(R u53 Z2761 53),Z6990,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z710,Z4310,Z710,Z710⟩,⟨Z1495,(R (R Z5460 u91 91) u120 120),Z1495,Z1495⟩,⟨Z2222,Z6394,Z2222,Z2222⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7186,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3229,Z7228,(R u65 Z26 65)⟩,⟨Z736,Z4420,Z736,Z736⟩,⟨Z1535,(R (R Z5517 u96 96) u120 120),Z1535,Z1535⟩,⟨Z2299,Z6470,Z2299,Z2299⟩⟩,⟨⟨(R u65 Z219 65),Z3477,Z7405,(R u65 Z219 65)⟩,⟨Z941,Z4704,Z941,Z941⟩,⟨Z1746,(R (R Z5649 u96 96) u120 120),Z1746,Z1746⟩,⟨(R Z2449 u112 112),Z6734,(R Z2449 u112 112),(R Z2449 u112 112)⟩⟩,⟨⟨(R u65 Z431 65),Z3683,Z7582,(R u65 Z431 65)⟩,⟨Z1122,(R Z5043 u120 120),Z1122,Z1122⟩,⟨Z1937,(R Z5859 u120 120),Z1937,Z1937⟩,⟨Z2667,Z6908,Z2667,Z2667⟩⟩,⟨⟨(R u78 Z627 78),Z3879,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1322,(R Z5344 u96 96),Z1322,Z1322⟩,⟨Z2131,Z6210,Z2131,Z2131⟩,⟨Z2865,Z7061,Z2865,Z2865⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3321,Z7265,(R u68 (R u65 Z65 65) 68)⟩,⟨Z752,(R Z4452 u96 96),Z752,Z752⟩,⟨Z1569,(R Z5562 u120 120),Z1569,Z1569⟩,⟨Z2345,Z6546,Z2345,Z2345⟩⟩,⟨⟨(R Z304 u23 23),Z3534,Z7434,(R Z304 u23 23)⟩,⟨(R u68 Z999 68),(R Z4917 u120 120),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1796,(R Z5686 u102 102),Z1796,Z1796⟩,⟨(R u48 Z2467 48),Z6768,(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨Z490,Z3726,Z7661,Z490⟩,⟨(R u87 Z1172 87),(R Z5102 u96 96),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2003,Z5998,Z2003,Z2003⟩,⟨(R u53 Z2728 53),Z6930,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u78 Z682 78),Z4086,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1364,Z5380,Z1364,Z1364⟩,⟨Z2167,Z6282,Z2167,Z2167⟩,⟨(R u57 Z2928 57),Z7108,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3378,Z7302,(R u4 Z157 4)⟩,⟨(R u1 Z814 1),(R (R Z4500 u102 102) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1618,(R (R Z5596 u96 96) u102 102),Z1618,Z1618⟩,⟨(R u78 Z2384 78),Z6618,(R u78 Z2384 78),(R u78 Z2384 78)⟩⟩,⟨⟨(R u4 Z345 4),Z3586,Z7468,(R u4 Z345 4)⟩,⟨(R u117 Z1058 117),(R Z4967 u102 102),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1828 4),Z5731,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6823,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R Z544 u91 91),Z3784,Z7705,(R Z544 u91 91)⟩,⟨Z1208,(R Z5130 u102 102),Z1208,Z1208⟩,⟨Z2027,Z6070,Z2027,Z2027⟩,⟨(R u117 Z2748 117),Z6971,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u78 Z698 78),Z4185,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1450,(R (R Z5427 u91 91) u120 120),Z1450,Z1450⟩,⟨Z2204,Z6342,Z2204,Z2204⟩,⟨(R u57 Z3011 57),Z7161,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3425,Z7347,(R u68 Z174 68)⟩,⟨Z890,(R Z4608 u120 120),Z890,Z890⟩,⟨(R u65 Z1694 65),(R (R Z5621 u96 96) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2414,Z6678,Z2414,Z2414⟩⟩,⟨⟨Z384,Z3632,Z7516,Z384⟩,⟨Z1101,(R Z4994 u102 102),Z1101,Z1101⟩,⟨(R u68 Z1864 68),(R Z5785 u120 120),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R Z2611 u122 122),Z6865,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u68 Z586 68),Z3833,Z7799,(R u68 Z586 68)⟩,⟨(R Z1282 u91 91),Z5171,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u57 Z2086 57),Z6142,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2786 117),Z6999,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z714,(R Z4349 u91 91),Z714,Z714⟩,⟨Z1499,(R Z5472 u91 91),Z1499,Z1499⟩,⟨(R Z2236 u123 123),Z6414,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7191,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37962 ok37962)
