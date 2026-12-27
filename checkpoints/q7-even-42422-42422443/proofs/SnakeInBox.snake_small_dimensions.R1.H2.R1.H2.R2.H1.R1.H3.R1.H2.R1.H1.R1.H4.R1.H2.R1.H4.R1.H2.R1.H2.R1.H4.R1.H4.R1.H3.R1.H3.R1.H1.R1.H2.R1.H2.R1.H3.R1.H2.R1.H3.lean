import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s31509 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3408225) (lf 155655) (lf 155655)) (node (lf 11879653541) (lf 112162668904506) (lf 11879653541) (lf 11879653541)) (node (lf 8486466154191170060422) (lf 7010555462912068419604) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16712016073)) (node (node (lf 1812062219) (lf 11543814188) (lf 1812062219) (lf 1812062219)) (node (lf 97318524510351) (lf 9298167914032467279916) (lf 97318524510351) (lf 97318524510351)) (node (lf 16040714383) (lf 103364428267546) (lf 16040714383) (lf 16040714383)) (lf 13577312605488510992432)) (node (node (lf 12013756563) (lf 138547391594550) (lf 12013756563) (lf 12013756563)) (node (lf 101716973625493) (lf 1144052852273938486) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332287348809) (lf 122057602613296) (lf 53332287348809) (lf 53332287348809)) (lf 14020088513050675347548)) (node (node (lf 51131384602653) (lf 126450682740764) (lf 51131384602653) (lf 51131384602653)) (node (lf 16980091067) (lf 96766418878476) (lf 16980091067) (lf 16980091067)) (lf 53332690051161) (lf 3178785))) (node (node (node (lf 1597579) (lf 3375473) (lf 1597579) (lf 1597579)) (node (lf 11745452195) (lf 139651667968076) (lf 11745452195) (lf 11745452195)) (node (lf 15638012101) (lf 122055723565076) (lf 15638012101) (lf 15638012101)) (lf 1958125)) (node (node (lf 80999653353768227677749252) (lf 14362001413) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1450033) (lf 918829986595913774) (lf 1450033) (lf 1450033)) (node (lf 16174915729) (lf 8117414157129253093408) (lf 16174915729) (lf 16174915729)) (lf 811091)) (node (node (lf 84023517546404981246148614) (lf 1144031962022789206) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1515577) (lf 846777891659677752) (lf 1515577) (lf 1515577)) (node (lf 16711950553) (lf 7969885255928744820796) (lf 16711950553) (lf 16711950553)) (lf 115457101795695841518534718)) (node (node (lf 123156108083344) (lf 1135043453861691420) (lf 123156108083344) (lf 123156108083344)) (node (lf 139650796044462) (lf 7010429358823966933006) (lf 139650796044462) (lf 139650796044462)) (lf 123709890961569) (lf 3440943))) (node (node (node (lf 581639) (lf 3506553) (lf 581639) (lf 581639)) (node (lf 90673421238057828838834188) (lf 136354475212896) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1679437) (lf 96767089967126) (lf 1679437) (lf 1679437)) (lf 16175177933)) (node (node (lf 113811198697611) (lf 16912539772) (lf 113811198697611) (lf 113811198697611)) (node (lf 132503030833321) (lf 9298077843139431333934) (lf 132503030833321) (lf 132503030833321)) (node (lf 120960776175764) (lf 120957285662756) (lf 120960776175764) (lf 120960776175764)) (lf 7986798679)) (node (node (lf 5973155865) (lf 14362001436) (lf 5973155865) (lf 5973155865)) (node (lf 34638710399003) (lf 8117234002149041668108) (lf 34638710399003) (lf 34638710399003)) (node (lf 1810525) (lf 118760544075846) (lf 1810525) (lf 1810525)) (lf 3211529)) (node (node (lf 12148056227) (lf 11677384750) (lf 12148056227) (lf 12148056227)) (node (lf 103366442483872) (lf 7969786151448175050766) (lf 103366442483872) (lf 103366442483872)) (lf 108203214782563847118798886) (lf 3391803))) (node (node (node (lf 1384583) (lf 3539327) (lf 1384583) (lf 1384583)) (node (lf 6936768500368374268044) (lf 8264925065921484406828) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15906480269) (lf 8191345243114743496726) (lf 15906480269) (lf 15906480269)) (lf 8523735119)) (node (node (lf 1187983) (lf 837765197128482862) (lf 1187983) (lf 1187983)) (node (lf 1482805) (lf 1144013269854765108) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215151174) (lf 108862791794726) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 13872496543862660726840)) (node (node (lf 102264984453258) (lf 95661135872028) (lf 102264984453258) (lf 102264984453258)) (node (lf 855787295844155546) (lf 6493974566855176880140) (lf 855787295844155546) (lf 855787295844155546)) (lf 1826911) (lf 3326223)) (node (node (lf 1035923583015338118) (lf 123157382692916) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1679557) (lf 6789077440436839301140) (lf 1679557) (lf 1679557)) (lf 62129454243913) (lf 3342667)))) (node (node (node (node (lf 286739) (lf 3359079) (lf 286739) (lf 286739)) (node (lf 15637815465) (lf 126456320278586) (lf 15637815465) (lf 15637815465)) (node (lf 4899528773) (lf 7010591491709087449108) (lf 4899528773) (lf 4899528773)) (lf 9150666052579047833768)) (node (node (lf 10403029131) (lf 11678048302) (lf 10403029131) (lf 10403029131)) (node (lf 105015240155279) (lf 9372080991117006307372) (lf 105015240155279) (lf 105015240155279)) (node (lf 13893214409) (lf 122056126218266) (lf 13893214409) (lf 13893214409)) (lf 16175194289)) (node (node (lf 83417800140907063963435012) (lf 1135009369605242938) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 828761849185206420) (lf 9372080998813587701818) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 12691900403601495359512) (lf 103366441533496) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 114852565098911132447113276)) (node (node (lf 51131384569869) (lf 1135009369000722460) (lf 51131384569869) (lf 51131384569869)) (node (lf 16980091053) (lf 7010609501709550452748) (lf 16980091053) (lf 16980091053)) (lf 1585320401457348696) (lf 3178789))) (node (node (node (lf 7158066364012550996100) (lf 3482023) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12550758539) (lf 131955220676686) (lf 12550758539) (lf 12550758539)) (node (lf 1663051) (lf 84672461881366) (lf 1663051) (lf 1663051)) (lf 1958059)) (node (node (lf 774698310208405636) (lf 15033171973) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 62125695672337) (lf 1144009971319881774) (lf 62125695672337) (lf 62125695672337)) (node (lf 1008919579920498832) (lf 118757993938976) (lf 1008919579920498832) (lf 1008919579920498832)) (lf 2015410)) (node (node (lf 117657945956486) (lf 1135039056419192944) (lf 117657945956486) (lf 117657945956486)) (node (lf 66524279119913) (lf 12751495230) (lf 66524279119913) (lf 66524279119913)) (node (lf 136904298930377) (lf 8117540273311982485564) (lf 136904298930377) (lf 136904298930377)) (lf 140204243271902)) (node (node (lf 11476967587) (lf 11543167020) (lf 11476967587) (lf 11476967587)) (node (lf 12819308721) (lf 82472901722126) (lf 12819308721) (lf 12819308721)) (lf 843875) (lf 3244337))) (node (node (node (lf 1630343) (lf 3391869) (lf 1630343) (lf 1630343)) (node (lf 103915460059301) (lf 136354877866086) (lf 103915460059301) (lf 103915460059301)) (node (lf 12249124504285601153092) (lf 8191183113528157863958) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 1941677)) (node (node (lf 927837190414786694) (lf 17046757502) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 16174686353) (lf 9298086850338686091310) (lf 16174686353) (lf 16174686353)) (node (lf 1761367) (lf 8191147093527231856678) (lf 1761367) (lf 1761367)) (lf 16712130791)) (node (node (lf 14563877015) (lf 16643981340) (lf 14563877015) (lf 14563877015)) (node (lf 94905178115550791936065562) (lf 6051207673089068548108) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 68725718491165) (lf 122060286967896) (lf 68725718491165) (lf 68725718491165)) (lf 3326217)) (node (node (lf 1368103) (lf 117659421818926) (lf 1368103) (lf 1368103)) (node (lf 5033746499) (lf 101164599672846) (lf 5033746499) (lf 5033746499)) (lf 135805324288199) (lf 3162431))) (node (node (node (lf 1384581) (lf 1105948) (lf 1384581) (lf 1384581)) (node (lf 8707709974640019669132) (lf 7896017206044386557996) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 43435743043599) (lf 6493974574551758274586) (lf 43435743043599) (lf 43435743043599)) (lf 17114734831)) (node (node (lf 11879587985) (lf 1116988374025961518) (lf 11879587985) (lf 11879587985)) (node (lf 33538661720085) (lf 9298122882434240004148) (lf 33538661720085) (lf 33538661720085)) (node (lf 122610110881943) (lf 122056931524646) (lf 122610110881943) (lf 122610110881943)) (lf 136904835801273)) (node (node (lf 51129505521691) (lf 1135002771930857500) (lf 51129505521691) (lf 51129505521691)) (node (lf 33539064504365) (lf 87970325725196) (lf 33539064504365) (lf 33539064504365)) (lf 69825364418639) (lf 3293461)) (node (node (lf 3825541159) (lf 138550545711156) (lf 3825541159) (lf 3825541159)) (node (lf 47834057990211) (lf 6936669407425293664276) (lf 47834057990211) (lf 47834057990211)) (lf 66528037642281) (lf 3457359)))) (node (node (node (node (lf 1204357) (lf 3539303) (lf 1204357) (lf 1204357)) (node (lf 3959791659) (lf 139650460008506) (lf 3959791659) (lf 3959791659)) (node (lf 7047028805) (lf 7010609506107596963860) (lf 7047028805) (lf 7047028805)) (lf 892971)) (node (node (lf 11476787339) (lf 442375) (lf 11476787339) (lf 11476787339)) (node (lf 105015105904783) (lf 7600869301964008489006) (lf 105015105904783) (lf 105015105904783)) (node (lf 16174932169) (lf 91270202834976) (lf 16174932169) (lf 16174932169)) (lf 16175145137)) (node (node (lf 99516071190675) (lf 1117004866700378188) (lf 99516071190675) (lf 99516071190675)) (node (lf 34638441930791) (lf 8855473095452583051340) (lf 34638441930791) (lf 34638441930791)) (node (lf 14564384969) (lf 8191246182614638837816) (lf 14564384969) (lf 14564384969)) (lf 139104060407996)) (node (node (lf 53328528777241) (lf 1135019264605519900) (lf 53328528777241) (lf 53328528777241)) (node (lf 69823216705591) (lf 104463000387596) (lf 69823216705591) (lf 69823216705591)) (lf 1585320401323098144) (lf 3162407))) (node (node (node (lf 565253) (lf 3473779) (lf 565253) (lf 565253)) (node (lf 33538393350181) (lf 123159664394326) (lf 33538393350181) (lf 33538393350181)) (node (lf 13758980291) (lf 7969714098252183502870) (lf 13758980291) (lf 13758980291)) (lf 8389533805)) (node (node (lf 918828891648401540) (lf 15436128358) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11216124826914660876304) (lf 8486340039101441851438) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1080987069563076752) (lf 127554087092256) (lf 1080987069563076752) (lf 1080987069563076752)) (lf 2023543)) (node (node (lf 2214797335) (lf 1144052852743716988) (lf 2214797335) (lf 2214797335)) (node (lf 12416622761) (lf 6493893502061884063756) (lf 12416622761) (lf 12416622761)) (node (lf 14967087259) (lf 122058407919676) (lf 14967087259) (lf 14967087259)) (lf 1148553160883421374)) (node (node (lf 801734203301724323) (lf 117659287601196) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 12685090977) (lf 6493974567954688507918) (lf 12685090977) (lf 12685090977)) (lf 15637979301) (lf 3424567))) (node (node (node (lf 598023) (lf 3506557) (lf 598023) (lf 598023)) (node (lf 97318390243469) (lf 138554572243056) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827939107644646129676) (lf 7969840199041750106134) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 1957999)) (node (node (lf 2214731791) (lf 837764097616855084) (lf 2214731791) (lf 2214731791)) (node (lf 3959857203) (lf 9298167915131978907694) (lf 3959857203) (lf 3959857203)) (node (lf 52232775721031) (lf 8560118003799113007142) (lf 52232775721031) (lf 52232775721031)) (lf 16577781975)) (node (node (lf 12416458905) (lf 94561624227868) (lf 12416458905) (lf 12416458905)) (node (lf 105016045559963) (lf 7969669056758351577100) (lf 105016045559963) (lf 105016045559963)) (lf 16980386013) (lf 3244301)) (node (node (lf 88859811084653856798556166) (lf 136351119769646) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1613893) (lf 8191210130727875624974) (lf 1613893) (lf 1613893)) (lf 135805189808295) (lf 3178821))) (node (node (node (lf 1646737) (lf 95666571690012) (lf 1646737) (lf 1646737)) (node (lf 26941189316623) (lf 837764092583657516) (lf 26941189316623) (lf 26941189316623)) (node (lf 13893198023) (lf 7010510430214329516058) (lf 13893198023) (lf 13893198023)) (lf 16040911055)) (node (node (lf 1543675923) (lf 1116991671687872519) (lf 1543675923) (lf 1543675923)) (node (lf 93091568025196665124454420) (lf 9372080995515052818484) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 135804653068439) (lf 103365904662576) (lf 135804653068439) (lf 135804653068439)) (lf 1121531562716496056)) (node (node (lf 33537051025421) (lf 927840484519739420) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723570860077) (lf 90169349013516) (lf 68723570860077) (lf 68723570860077)) (lf 17114603743) (lf 3227927)) (node (node (lf 7046766629) (lf 13825065014) (lf 7046766629) (lf 7046766629)) (node (lf 127007486189767) (lf 6936696429023057936404) (lf 127007486189767) (lf 127007486189767)) (lf 136905372803303) (lf 3211609)))) (node (node (node (node (lf 1204359) (lf 3391851) (lf 1204359) (lf 1204359)) (node (lf 11745468587) (lf 126457528238156) (lf 11745468587) (lf 11745468587)) (node (lf 14564270279) (lf 108861583835156) (lf 14564270279) (lf 14564270279)) (lf 811083)) (node (node (lf 7453250302387237781643) (lf 12482723847) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8781442908838841073806) (lf 9150395804158429397038) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 15101173961) (lf 96767761055776) (lf 15101173961) (lf 15101173961)) (lf 958547)) (node (node (lf 810731505810817156) (lf 1008923973201428566) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 93696104730989123407855654) (lf 9298240003512342544486) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 136904298930391) (lf 120958627840056) (lf 136904298930391) (lf 136904298930391)) (lf 14093884496544902529118)) (node (node (lf 1297089471455625232) (lf 1135030259721961500) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 12819325103) (lf 120955675049996) (lf 12819325103) (lf 12819325103)) (lf 15101321433) (lf 3391789))) (node (node (node (lf 1613957) (lf 3408249) (lf 1613957) (lf 1613957)) (node (lf 33538124849165) (lf 138552827412566) (lf 33538124849165) (lf 33538124849165)) (node (lf 1695947) (lf 6936723451720333836310) (lf 1695947) (lf 1695947)) (lf 8389500973)) (node (node (lf 9961593089371192508422) (lf 16644104312) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 11879702697) (lf 7896125293534955274286) (lf 11879702697) (lf 11879702697)) (node (lf 14832836757) (lf 101166076067876) (lf 14832836757) (lf 14832836757)) (lf 8121147447)) (node (node (lf 3825410069) (lf 442396) (lf 3825410069) (lf 3825410069)) (node (lf 16711622825) (lf 5903624713299868942348) (lf 16711622825) (lf 16711622825)) (node (lf 14899970202) (lf 120959030493246) (lf 14899970202) (lf 14899970202)) (lf 3514795)) (node (node (lf 10773132748219717271556) (lf 136350985551916) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 104466222612656) (lf 6936723447322287325198) (lf 104466222612656) (lf 104466222612656)) (lf 15839297700) (lf 3227961))) (node (node (node (lf 598057) (lf 3408255) (lf 598057) (lf 598057)) (node (lf 103915460010125) (lf 139654889193596) (lf 103915460010125) (lf 103915460010125)) (node (lf 15906480325) (lf 8191210135125922136086) (lf 15906480325) (lf 15906480325)) (lf 7584210991)) (node (node (lf 3288604689) (lf 1035922481221517356) (lf 3288604689) (lf 3288604689)) (node (lf 12148170899) (lf 9298276001523035996206) (lf 12148170899) (lf 12148170899)) (node (lf 52232641470535) (lf 103365233573926) (lf 52232641470535) (lf 52232641470535)) (lf 66527500640313)) (node (node (lf 1269787) (lf 1008900880973791260) (lf 1269787) (lf 1269787)) (node (lf 105015911276699) (lf 6789095450437302304780) (lf 105015911276699) (lf 105015911276699)) (lf 15101305037) (lf 3211535)) (node (node (lf 783718705347707014) (lf 102266661453876) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 13758931139) (lf 120955809267726) (lf 13758931139) (lf 13758931139)) (lf 1108013067185733798) (lf 3342661))) (node (node (node (lf 7379454317793767374980) (lf 102263507337244) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 91277957943850287122169894) (lf 9371783753541599313964) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16040714439) (lf 96767358402586) (lf 16040714439) (lf 16040714439)) (lf 16040714415)) (node (node (lf 10403094675) (lf 117656670355510) (lf 10403094675) (lf 10403094675)) (node (lf 103915996995733) (lf 1144016568389681206) (lf 103915996995733) (lf 103915996995733)) (node (lf 1108007568621101206) (lf 107763951239216) (lf 1108007568621101206) (lf 1108007568621101206)) (lf 1007675)) (node (node (lf 33537319477269) (lf 1135006070465789980) (lf 33537319477269) (lf 33537319477269)) (node (lf 68723570810909) (lf 91268860657676) (lf 68723570810909) (lf 68723570810909)) (lf 17114587343) (lf 3162395)) (node (node (lf 11342766245) (lf 16107044918) (lf 11342766245) (lf 11342766245)) (node (lf 127008023044291) (lf 87970862596116) (lf 127008023044291) (lf 127008023044291)) (lf 136904835915945) (lf 3178845))))) (node (node (node (node (node (lf 155659) (lf 3473761) (lf 155659) (lf 155659)) (node (lf 12416524453) (lf 113262180548666) (lf 12416524453) (lf 12416524453)) (node (lf 8486466157489772093574) (lf 8191147083631627206676) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 16712016041)) (node (node (lf 5033385995) (lf 11543830572) (lf 5033385995) (lf 5033385995)) (node (lf 105015240155303) (lf 9298194935630231552044) (lf 105015240155303) (lf 105015240155303)) (node (lf 122609439695047) (lf 104463939911706) (lf 122609439695047) (lf 122609439695047)) (lf 1657386792662171696)) (node (node (lf 801725406134829203) (lf 918836587491065914) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 103915996881045) (lf 9371954898024021098554) (lf 103915996881045) (lf 103915996881045)) (node (lf 66526963769431) (lf 127555160834096) (lf 66526963769431) (lf 66526963769431)) (lf 14020088513050675347516)) (node (node (lf 33537050976269) (lf 136347495350300) (lf 33537050976269) (lf 33537050976269)) (node (lf 103916399665325) (lf 6936804511016068513804) (lf 103916399665325) (lf 103916399665325)) (lf 53332690051105) (lf 3211553))) (node (node (node (lf 1335443) (lf 3408241) (lf 1335443) (lf 1335443)) (node (lf 12550791339) (lf 117661569302606) (lf 12550791339) (lf 12550791339)) (node (lf 1777865) (lf 127553281785876) (lf 1777865) (lf 1777865)) (lf 1941707)) (node (node (lf 81000833945388945089052676) (lf 14362386518) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 62125695688749) (lf 1008901980485500974) (lf 62125695688749) (lf 62125695688749)) (node (lf 16175079625) (lf 103364830920736) (lf 16175079625) (lf 16175079625)) (lf 811059)) (node (node (lf 10256777044238889312262) (lf 1080987064797626464) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 66524279136309) (lf 990895278759051324) (lf 66524279136309) (lf 66524279136309)) (node (lf 15101272217) (lf 8117459208518689669180) (lf 15101272217) (lf 15101272217)) (lf 140204310388959)) (node (node (lf 1335331) (lf 1144052852273938460) (lf 1335331) (lf 1335331)) (node (lf 12819341497) (lf 81373390077966) (lf 12819341497) (lf 12819341497)) (lf 15101304993) (lf 3457327))) (node (node (node (lf 1171591) (lf 3187075) (lf 1171591) (lf 1171591)) (node (lf 90673421238059478307602444) (lf 138553498501216) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 42336231399437) (lf 6936804516513626652694) (lf 42336231399437) (lf 42336231399437)) (lf 16175177901)) (node (node (lf 783705509597364358) (lf 17046683653) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 11879686289) (lf 7896134300734210031662) (lf 11879686289) (lf 11879686289)) (node (lf 14765719700) (lf 122056797306916) (lf 14765719700) (lf 14765719700)) (lf 7986798647)) (node (node (lf 10268893333) (lf 15033171996) (lf 10268893333) (lf 10268893333)) (node (lf 94905178124558541550665770) (lf 8191020978444014092300) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 68725987057741) (lf 120959567364166) (lf 68725987057741) (lf 68725987057741)) (lf 3227913)) (node (node (lf 11611218085) (lf 102266258800686) (lf 11611218085) (lf 11611218085)) (node (lf 1597507) (lf 8117360104038119899150) (lf 1597507) (lf 1597507)) (lf 108203214782563297027211302) (lf 3440955))) (node (node (node (lf 1646727) (lf 136348368306183) (lf 1646727) (lf 1646727)) (node (lf 8707709976289488486564) (lf 9150368781461153497132) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130306960629901) (lf 120956346138646) (lf 130306960629901) (lf 130306960629901)) (lf 8523735087)) (node (node (lf 10805715085) (lf 837765197262700590) (lf 10805715085) (lf 10805715085)) (node (lf 33538930286629) (lf 9297996781644673400884) (lf 33538930286629) (lf 33538930286629)) (node (lf 103367511432038939215151126) (lf 118758396592166) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 136905775456473)) (node (node (lf 18143888236565) (lf 918829986595848220) (lf 18143888236565) (lf 18143888236565)) (node (lf 846779546229620890) (lf 6936696424625011425292) (lf 846779546229620890) (lf 846779546229620890)) (lf 53332690001999) (lf 3178773)) (node (node (lf 1384489) (lf 126455917625396) (lf 1384489) (lf 1384489)) (node (lf 1630279) (lf 82473304375316) (lf 1630279) (lf 1630279)) (lf 66527500755017) (lf 3391821)))) (node (node (node (node (lf 548883) (lf 3408231) (lf 548883) (lf 548883)) (node (lf 15637881001) (lf 131953878499386) (lf 15637881001) (lf 15637881001)) (node (lf 5973286983) (lf 7969822183543728963604) (lf 5973286983) (lf 5973286983)) (lf 909421)) (node (node (lf 11476770955) (lf 12080685108) (lf 11476770955) (lf 11476770955)) (node (lf 131404458762415) (lf 810743594062610478) (lf 131404458762415) (lf 131404458762415)) (node (lf 15101190349) (lf 127553684439066) (lf 15101190349) (lf 15101190349)) (lf 16175177961)) (node (node (lf 10182728842672787832836) (lf 963882479369502796) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 846776247694688404) (lf 9298086866831360507980) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 103972048137830297584074776) (lf 8191210153817619808312) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 16980476124)) (node (node (lf 85837127663781805736280076) (lf 1144016568389681180) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1135011022429913260) (lf 8117414146134136815628) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 12986944728738600517664) (lf 3195173))) (node (node (node (lf 106501) (lf 3359091) (lf 106501) (lf 106501)) (node (lf 6862972516324592599178) (lf 136353267253326) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5302231115) (lf 6125039690877872898070) (lf 5302231115) (lf 5302231115)) (lf 1663147)) (node (node (lf 918813498284261508) (lf 15033475168) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11215841098488869093392) (lf 7527109347266800336942) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1080977173958426768) (lf 8191345248612301635616) (lf 1080977173958426768) (lf 1080977173958426768)) (lf 8389599349)) (node (node (lf 117657878806662) (lf 1144046255673950320) (lf 117657878806662) (lf 117657878806662)) (node (lf 11511025036863824265240) (lf 5534662810227242549260) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 136904298930329) (lf 8191327249606954909756) (lf 136904298930329) (lf 136904298930329)) (lf 140204243271870)) (node (node (lf 12013838499) (lf 102266124582956) (lf 12013838499) (lf 12013838499)) (node (lf 12819308705) (lf 6125012664882062114830) (lf 12819308705) (lf 12819308705)) (lf 811075) (lf 3309873))) (node (node (node (lf 139271) (lf 3416479) (lf 139271) (lf 139271)) (node (lf 95119232770189) (lf 138553901154406) (lf 95119232770189) (lf 95119232770189)) (node (lf 12249052438445024641036) (lf 101165136543766) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 16980484301)) (node (node (lf 927837190347636870) (lf 783720902088310828) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 8855234388183685070992) (lf 9298122879135705120814) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 52232775721043) (lf 8560081975002093977638) (lf 52232775721043) (lf 52232775721043)) (lf 16712130775)) (node (node (lf 10805780629) (lf 16912449564) (lf 10805780629) (lf 10805780629)) (node (lf 94905178124557991190806554) (lf 6124994649384040972300) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1567305453124812828) (lf 122060555403356) (lf 1567305453124812828) (lf 1567305453124812828)) (lf 3490059)) (node (node (lf 30239724199971) (lf 123156980039726) (lf 30239724199971) (lf 30239724199971)) (node (lf 13356277955) (lf 8117414147233648443406) (lf 13356277955) (lf 13356277955)) (lf 135805324288167) (lf 3244351))) (node (node (node (lf 1646725) (lf 94566925828124) (lf 1646725) (lf 1646725)) (node (lf 8707709976289488437388) (lf 8264952087519248678956) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 52232104501263) (lf 6936696432321592819738) (lf 52232104501263) (lf 52232104501263)) (lf 16175194319)) (node (node (lf 1319057) (lf 1135002772535476270) (lf 1319057) (lf 1319057)) (node (lf 93091568025198314593337380) (lf 9298167918430513791028) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804250415303) (lf 127554489745446) (lf 135804250415303) (lf 135804250415303)) (lf 136905708339416)) (node (node (lf 15944730714125) (lf 98959670804508) (lf 15944730714125) (lf 15944730714125)) (node (lf 33539064504349) (lf 7231862344203410636812) (lf 33539064504349) (lf 33539064504349)) (lf 1576312652513853518) (lf 3326229)) (node (node (lf 7046766631) (lf 139650057355316) (lf 7046766631) (lf 7046766631)) (node (lf 56630687948871) (lf 8117261028144852451348) (lf 56630687948871) (lf 56630687948871)) (lf 13282196222757367775272) (lf 3490127)))) (node (node (node (node (lf 1335429) (lf 3211625) (lf 1335429) (lf 1335429)) (node (lf 3959808043) (lf 113263388508236) (lf 3959808043) (lf 3959808043)) (node (lf 7047159881) (lf 8117414150532183326740) (lf 7047159881) (lf 7047159881)) (lf 909411)) (node (node (lf 13624270987) (lf 1105974) (lf 13624270987) (lf 13624270987)) (node (lf 105015105872015) (lf 7896017207143898185774) (lf 105015105872015) (lf 105015105872015)) (node (lf 16175079631) (lf 6936768493214165762080) (lf 16175079631) (lf 16175079631)) (lf 1085498367919587504)) (node (node (lf 10268876947) (lf 1135019265209892940) (lf 10268876947) (lf 10268876947)) (node (lf 34638441930775) (lf 9298167932724164952142) (lf 34638441930775) (lf 34638441930775)) (node (lf 16711885015) (lf 8191327247407931654200) (lf 16711885015) (lf 16711885015)) (lf 139104060407996)) (node (node (lf 53328528777233) (lf 1080977167783411740) (lf 53328528777233) (lf 53328528777233)) (node (lf 69823216705583) (lf 108861046964236) (lf 69823216705583) (lf 69823216705583)) (lf 123710025212121) (lf 3227943))) (node (node (node (lf 1155205) (lf 3539315) (lf 1155205) (lf 1155205)) (node (lf 26941055082509) (lf 126458199326806) (lf 26941055082509) (lf 26941055082509)) (node (lf 1679563) (lf 87970996813846) (lf 1679563) (lf 1679563)) (lf 7584194637)) (node (node (lf 1171471) (lf 15436144742) (lf 1171471) (lf 1171471)) (node (lf 11879702701) (lf 9150422825756193669166) (lf 11879702701) (lf 11879702701)) (node (lf 5839151171) (lf 91270471270436) (lf 5839151171) (lf 5839151171)) (lf 8523817079)) (node (node (lf 3825410071) (lf 11543085084) (lf 3825410071) (lf 3825410071)) (node (lf 12416622745) (lf 7010402336126691033100) (lf 12416622745) (lf 12416622745)) (node (lf 14832722075) (lf 127555966140476) (lf 14832722075) (lf 14832722075)) (lf 3162371)) (node (node (lf 1351717) (lf 123156845821996) (lf 1351717) (lf 1351717)) (node (lf 12685025441) (lf 7969714093854136991758) (lf 12685025441) (lf 12685025441)) (lf 15839592644) (lf 3473719))) (node (node (node (lf 335889) (lf 3539325) (lf 335889) (lf 335889)) (node (lf 103915728511117) (lf 139654083887216) (lf 103915728511117) (lf 103915728511117)) (node (lf 12249124504285601103884) (lf 8117414151631694954518) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 7584211047)) (node (node (lf 3288473615) (lf 918828890909671468) (lf 3288473615) (lf 3288473615)) (node (lf 3959873587) (lf 9371954891426951331886) (lf 3959873587) (lf 3959873587)) (node (lf 65427317923927) (lf 101166210285606) (lf 65427317923927) (lf 65427317923927)) (lf 1144050661371723990)) (node (node (lf 14563942553) (lf 837764092583575580) (lf 14563942553) (lf 14563942553)) (node (lf 103916399648939) (lf 82472767504396) (lf 103916399648939) (lf 103916399648939)) (lf 1810637) (lf 3260685)) (node (node (lf 127004935774371) (lf 138550143057966) (lf 127004935774371) (lf 127004935774371)) (node (lf 11953832472922519257092) (lf 104463134605326) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 1108016365787996358) (lf 3195205))) (node (node (node (lf 1384601) (lf 98959536390149) (lf 1384601) (lf 1384601)) (node (lf 34637904994319) (lf 1135001672419295276) (lf 34637904994319) (lf 34637904994319)) (node (lf 14966972619) (lf 91269800181786) (lf 14966972619) (lf 14966972619)) (lf 16040911023)) (node (node (lf 1812111379) (lf 1135006071070359604) (lf 1812111379) (lf 1812111379)) (node (lf 101716973740197) (lf 1008908577555300406) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804116066455) (lf 8117423173124600873008) (lf 135804116066455) (lf 135804116066455)) (lf 136904768684216)) (node (node (lf 51129237069837) (lf 963869282075574300) (lf 51129237069837) (lf 51129237069837)) (node (lf 68723570860061) (lf 6494001588452941152268) (lf 68723570860061) (lf 68723570860061)) (lf 140202833862871) (lf 3277079)) (node (node (lf 3825606697) (lf 14362001462) (lf 3825606697) (lf 3825606697)) (node (lf 127008023060679) (lf 7969714097152671875092) (lf 127008023060679) (lf 127008023060679)) (lf 132506789404873) (lf 3227993)))) (node (node (node (node (lf 1597575) (lf 3457387) (lf 1597575) (lf 1597575)) (node (lf 11611234467) (lf 131955086458956) (lf 11611234467) (lf 11611234467)) (node (lf 15638012103) (lf 118757188632596) (lf 15638012103) (lf 15638012103)) (lf 811051)) (node (node (lf 1155085) (lf 12483354682) (lf 1155085) (lf 1155085)) (node (lf 8781505959783715651726) (lf 9297969756748374245422) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16174915785) (lf 7969822190140798730272) (lf 16174915785) (lf 16174915785)) (lf 958515)) (node (node (lf 1237015) (lf 1080981567239487574) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407855638) (lf 9396051980) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 136903762043081) (lf 122058139484216) (lf 136903762043081) (lf 136903762043081)) (lf 14093884496544902529086)) (node (node (lf 10625756950164750401552) (lf 1135033558256893980) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 17114325179) (lf 122055186694156) (lf 17114325179) (lf 17114325179)) (lf 123710025179297) (lf 3457325))) (node (node (node (lf 122887) (lf 3424633) (lf 122887) (lf 122887)) (node (lf 90671650296583557193433100) (lf 139652339056726) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 13893197963) (lf 7305658333195195957270) (lf 13893197963) (lf 13893197963)) (lf 7315497005)) (node (node (lf 9961593105863934074886) (lf 16912449541) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 11879702673) (lf 8265060175009817395246) (lf 11879702673) (lf 11879702673)) (node (lf 14564237461) (lf 7010609514903689986084) (lf 14564237461) (lf 14564237461)) (lf 8523800679)) (node (node (lf 5972893717) (lf 12482723868) (lf 5972893717) (lf 5972893717)) (node (lf 16711622809) (lf 6051198665889813790732) (lf 16711622809) (lf 16711622809)) (node (lf 122060556288154) (lf 122058542137406) (lf 122060556288154) (lf 122060556288154)) (lf 3547567)) (node (node (lf 99517145063587) (lf 138550008840236) (lf 99517145063587) (lf 99517145063587)) (node (lf 104466222612640) (lf 8117315068041846112270) (lf 104466222612640) (lf 104466222612640)) (lf 1892455) (lf 3277113))) (node (node (node (lf 79791760605869320014184452) (lf 3441023) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 130304812884133) (lf 6862972516317008347180) (lf 130304812884133) (lf 130304812884133)) (node (lf 13758931085) (lf 104463671476246) (lf 13758931085) (lf 13758931085)) (lf 8523735143)) (node (node (lf 9731956877) (lf 1116987274514333740) (lf 9731956877) (lf 9731956877)) (node (lf 12550824099) (lf 9372062977818008420398) (lf 12550824099) (lf 12550824099)) (node (lf 52232641470487) (lf 8117423167627042734118) (lf 52232641470487) (lf 52232641470487)) (lf 13872496543863466164312)) (node (node (lf 1270030489893355530) (lf 1116987273641295900) (lf 1270030489893355530) (lf 1270030489893355530)) (node (lf 105015911211163) (lf 6936669403027247153164) (lf 105015911211163) (lf 105015911211163)) (lf 16980386013) (lf 3244303)) (node (node (lf 8486285992611741450374) (lf 112162266251316) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1614019) (lf 122055320911886) (lf 1614019) (lf 1614019)) (lf 1108016365720617126) (lf 3162439))) (node (node (node (lf 1138699) (lf 138547391594524) (lf 1138699) (lf 1138699)) (node (lf 91277957943849737030778894) (lf 9150503889449974857772) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 13893165199) (lf 6936804518712649908250) (lf 13893165199) (lf 13893165199)) (lf 9372026984762097385646)) (node (node (lf 12013707411) (lf 123154228576310) (lf 12013707411) (lf 12013707411)) (node (lf 99517816152213) (lf 1035945568885194806) (lf 99517816152213) (lf 99517816152213)) (node (lf 1108004270018969750) (lf 108863462883376) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 2072701)) (node (node (lf 51129505521685) (lf 1144013269854748700) (lf 51129505521685) (lf 51129505521685)) (node (lf 68723570745373) (lf 6936768482219049484300) (lf 68723570745373) (lf 68723570745373)) (lf 140202699579599) (lf 3244315)) (node (node (lf 11879653543) (lf 16643981366) (lf 11879653543) (lf 11879653543)) (node (lf 127008023109831) (lf 7010501419716539875348) (lf 127008023109831) (lf 127008023109831)) (lf 16712081641) (lf 3162463))))) (node (node (node (node (node (lf 286731) (lf 3490145) (lf 286731) (lf 286731)) (node (lf 15637749925) (lf 117660227125306) (lf 15637749925) (lf 15637749925)) (node (lf 8486466157489704943750) (lf 96766955749396) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 136905372803273)) (node (node (lf 80396297311661228071944203) (lf 11678031918) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 97318524477583) (lf 9298239971626505338924) (lf 97318524477583) (lf 97318524477583)) (node (lf 122609439662223) (lf 118757591285786) (lf 122609439662223) (lf 122609439662223)) (lf 16175194345)) (node (node (lf 1220629) (lf 1080966174076698682) (lf 1220629) (lf 1220629)) (node (lf 846777897163571364) (lf 9298276008120105762874) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 66526963769417) (lf 7010609525898806263864) (lf 66526963769417) (lf 66526963769417)) (lf 14020088513050675216444)) (node (node (lf 51129237020685) (lf 138546787041308) (lf 51129237020685) (lf 51129237020685)) (node (lf 12685058221) (lf 8191183108030599725068) (lf 12685058221) (lf 12685058221)) (lf 53332690018337) (lf 3244321))) (node (node (node (lf 1597587) (lf 3441009) (lf 1597587) (lf 1597587)) (node (lf 11745452171) (lf 123159127523406) (lf 11745452171) (lf 11745452171)) (node (lf 1908937) (lf 6125012669280108625942) (lf 1908937) (lf 1908937)) (lf 1941675)) (node (node (lf 81000834017453136398098436) (lf 14362001415) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 62125695688721) (lf 1116988373153005614) (lf 62125695688721) (lf 62125695688721)) (node (lf 16175079569) (lf 104464342564896) (lf 16175079569) (lf 16175079569)) (lf 111830139851395718072385586)) (node (node (lf 83573018345606) (lf 1080990363332509798) (lf 83573018345606) (lf 83573018345606)) (node (lf 66524279136297) (lf 12617277500) (lf 66524279136297) (lf 66524279136297)) (node (lf 16711885001) (lf 8191246184813662093372) (lf 16711885001) (lf 16711885001)) (lf 140204310257855)) (node (node (lf 2617548835) (lf 95669054717996) (lf 2617548835) (lf 2617548835)) (node (lf 12819341489) (lf 6051207674188580175886) (lf 12819341489) (lf 12819341489)) (lf 15101272225) (lf 3522863))) (node (node (node (lf 1237127) (lf 3219847) (lf 1237127) (lf 1237127)) (node (lf 97318390292645) (lf 139653010145376) (lf 97318390292645) (lf 97318390292645)) (node (lf 51132458639373) (lf 7305739397988488773654) (lf 51132458639373) (lf 51132458639373)) (lf 2072813)) (node (node (lf 927820697673220230) (lf 17046741118) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 16174686381) (lf 8265069182209072152622) (lf 16174686381) (lf 16174686381)) (node (lf 14497120404) (lf 6789194543922755797030) (lf 14497120404) (lf 14497120404)) (lf 7986667575)) (node (node (lf 10805780631) (lf 15435874332) (lf 10805780631) (lf 10805780631)) (node (lf 94905178124558541550665754) (lf 81373255860236) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332555702301) (lf 122059079008326) (lf 53332555702301) (lf 53332555702301)) (lf 3260681)) (node (node (lf 12148121765) (lf 112161863598126) (lf 12148121765) (lf 12148121765)) (node (lf 4765294659) (lf 8191147080333092323342) (lf 4765294659) (lf 4765294659)) (lf 131407277777095) (lf 3473723))) (node (node (node (lf 1187973) (lf 229381) (lf 1187973) (lf 1187973)) (node (lf 8707655931444491223180) (lf 6862999537914772619308) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707854107422429315212) (lf 122055857782806) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7449731119)) (node (node (lf 11879456909) (lf 918829990421299246) (lf 11879456909) (lf 11879456909)) (node (lf 33538930286613) (lf 9371783757939645825076) (lf 33538930286613) (lf 33538930286613)) (node (lf 122610110881991) (lf 8191345251910836518950) (lf 122610110881991) (lf 122610110881991)) (lf 136905775456441)) (node (node (lf 18143888236557) (lf 927837185984806940) (lf 18143888236557) (lf 18143888236557)) (node (lf 855786745484361882) (lf 8117288045344570212364) (lf 855786745484361882) (lf 855786745484361882)) (lf 69825498701911) (lf 3195157)) (node (node (lf 2751782949) (lf 131953475846196) (lf 2751782949) (lf 2751782949)) (node (lf 47834058006599) (lf 5903651739295679725588) (lf 47834058006599) (lf 47834058006599)) (lf 66527500754985) (lf 3457357)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424615) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 136351925076026) (lf 1400875) (lf 1400875)) (node (lf 7047028807) (lf 8191183112428646236180) (lf 7047028807) (lf 7047028807)) (lf 893027)) (node (node (lf 13624254603) (lf 12080701492) (lf 13624254603) (lf 13624254603)) (node (lf 131403519221903) (lf 6862999539014284247086) (lf 131403519221903) (lf 131403519221903)) (node (lf 16174932173) (lf 7010510433512864399392) (lf 16174932173) (lf 16174932173)) (lf 132507057856689)) (node (node (lf 10182836929063844724740) (lf 1008918475777507404) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 846777897163456660) (lf 8855446073854818779212) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 12691900407449987383320) (lf 104465953177656) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 16980476092)) (node (node (lf 85837127663780156267462668) (lf 1035940071326973980) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1564735) (lf 8191201122429109239820) (lf 1564735) (lf 1564735)) (lf 1585320401457348640) (lf 3260709))) (node (node (node (lf 172037) (lf 3391859) (lf 172037) (lf 172037)) (node (lf 1417261) (lf 138552290541646) (lf 1417261) (lf 1417261)) (node (lf 12175202411205714526218) (lf 6789122477532624715798) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 130857723052202)) (node (node (lf 7527046280383705464964) (lf 15033171975) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11216124826914795126800) (lf 7896044228741662457902) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1080987069697327248) (lf 120957017227296) (lf 1080987069697327248) (lf 1080987069697327248)) (lf 8121131061)) (node (node (lf 1253401) (lf 1135043454465704056) (lf 1253401) (lf 1253401)) (node (lf 11511308765289750265880) (lf 5903597691702104670220) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 9150593986187843141784) (lf 118759872987196) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 140204243140798)) (node (node (lf 11476983971) (lf 112161729380396) (lf 11476983971) (lf 11476983971)) (node (lf 12819243169) (lf 7010456380421731205134) (lf 12819243169) (lf 12819243169)) (lf 811043) (lf 3424565))) (node (node (node (lf 204807) (lf 3441021) (lf 204807) (lf 204807)) (node (lf 103915460059277) (lf 139653412798566) (lf 103915460059277) (lf 103915460059277)) (node (lf 12249124496039062568972) (lf 7010609507207108591638) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 16980484269)) (node (node (lf 1187857) (lf 810742499852582956) (lf 1187857) (lf 1187857)) (node (lf 1466419) (lf 8486511175887282241582) (lf 1466419) (lf 1466419)) (node (lf 48934106587207) (lf 96768163708966) (lf 48934106587207) (lf 48934106587207)) (lf 17114783975)) (node (node (lf 12416393365) (lf 17046683676) (lf 12416393365) (lf 12416393365)) (node (lf 105016045559987) (lf 6936651388628737638412) (lf 105016045559987) (lf 105016045559987)) (node (lf 1843421) (lf 127558113624156) (lf 1843421) (lf 1843421)) (lf 3178765)) (node (node (lf 56628540203047) (lf 126455514972206) (lf 56628540203047) (lf 56628540203047)) (node (lf 13624729795) (lf 103363622961166) (lf 13624729795) (lf 13624729795)) (lf 128108608413863) (lf 3350935))) (node (node (node (lf 1253521) (lf 95660598853637) (lf 1253521) (lf 1253521)) (node (lf 1433647) (lf 9297969755648862617644) (lf 1433647) (lf 1433647)) (node (lf 12322920488879339946054) (lf 87971265249306) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 16175194287)) (node (node (lf 1450129) (lf 918833288956182580) (lf 1450129) (lf 1450129)) (node (lf 93091568025198314593337364) (lf 8855473082258443518004) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311441649815) (lf 8560118009296671146032) (lf 119311441649815) (lf 119311441649815)) (lf 136905708339384)) (node (node (lf 33537051025429) (lf 837768490630152220) (lf 33537051025429) (lf 33537051025429)) (node (lf 68723570860085) (lf 7305649320498383061004) (lf 68723570860085) (lf 68723570860085)) (lf 15101321431) (lf 3162391)) (node (node (lf 3288670245) (lf 12482723894) (lf 3288670245) (lf 3288670245)) (node (lf 98530627489893313900199942) (lf 84672327663636) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16175145191) (lf 3424599)))) (node (node (node (node (lf 1597573) (lf 3260777) (lf 1597573) (lf 1597573)) (node (lf 3959775267) (lf 117661435084876) (lf 3959775267) (lf 3959775267)) (node (lf 13490512069) (lf 103364025614356) (lf 13490512069) (lf 13490512069)) (lf 909387)) (node (node (lf 11476885643) (lf 12482723845) (lf 11476885643) (lf 11476885643)) (node (lf 7010555477762724118670) (lf 8264952088618760306734) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 15101190289) (lf 7969786161343779700768) (lf 15101190289) (lf 15101190289)) (lf 974965)) (node (node (lf 12147925139) (lf 1135020364721520718) (lf 12147925139) (lf 12147925139)) (node (lf 31339772698647) (lf 9298194954321929224270) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564384921) (lf 118759604551736) (lf 14564384921) (lf 14564384921)) (lf 2089087)) (node (node (lf 1297054836503805968) (lf 1135020364117164060) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 69823216672815) (lf 118756651761676) (lf 69823216672815) (lf 69823216672815)) (lf 15101321437) (lf 3260711))) (node (node (node (lf 1220741) (lf 3252619) (lf 1220741) (lf 1220741)) (node (lf 33538393350157) (lf 131955757547606) (lf 33538393350157) (lf 33538393350157)) (node (lf 13758980235) (lf 8191093041535610290198) (lf 13758980235) (lf 13758980235)) (lf 7584194605)) (node (node (lf 43433863553039) (lf 16107217008) (lf 43433863553039) (lf 43433863553039)) (node (lf 97318524526737) (lf 9297996778346138517550) (lf 97318524526737) (lf 97318524526737)) (node (lf 5839151123) (lf 96768029491236) (lf 5839151123) (lf 5839151123)) (lf 8121147495)) (node (node (lf 5972893719) (lf 11677319196) (lf 5972893719) (lf 5972893719)) (node (lf 16711622837) (lf 78074720927756) (lf 16711622837) (lf 16711622837)) (node (lf 14966939803) (lf 108864402407486) (lf 14966939803) (lf 14966939803)) (lf 3195139)) (node (node (lf 88253503491431971867082756) (lf 126455380754476) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12416589985) (lf 87970459942926) (lf 12416589985) (lf 12416589985)) (lf 15839592612) (lf 3522871))) (node (node (node (lf 598033) (lf 3359103) (lf 598033) (lf 598033)) (node (lf 130304812916909) (lf 138555109113976) (lf 130304812916909) (lf 130304812916909)) (node (lf 13758980237) (lf 8191201127926667378710) (lf 13758980237) (lf 13758980237)) (lf 8523751535)) (node (node (lf 2214731789) (lf 963864887183458348) (lf 2214731789) (lf 2214731789)) (node (lf 12550840499) (lf 9298194936729743179822) (lf 12550840499) (lf 12550840499)) (node (lf 52232775720983) (lf 7010609516003201613862) (lf 52232775720983) (lf 52232775720983)) (lf 2039929)) (node (node (lf 14564139161) (lf 918828887084204060) (lf 14564139161) (lf 14564139161)) (node (lf 103916399648923) (lf 5903651734897633214476) (lf 103916399648923) (lf 103916399648923)) (lf 2072797) (lf 3293453)) (node (node (lf 127005338443943) (lf 139649654702126) (lf 127005338443943) (lf 127005338443943)) (node (lf 1459205866317692932) (lf 108861181181966) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 1108016365787996326) (lf 3260741))) (node (node (node (lf 1646745) (lf 98959536390151) (lf 1646745) (lf 1646745)) (node (lf 34637770743823) (lf 9150422824656682041388) (lf 34637770743823) (lf 34637770743823)) (node (lf 13893197967) (lf 6936768489915630878746) (lf 13893197967) (lf 13893197967)) (lf 17114718415)) (node (node (lf 1812127763) (lf 102263507337270) (lf 1812127763) (lf 1812127763)) (node (lf 101716973740181) (lf 1116994970222805046) (lf 101716973740181) (lf 101716973740181)) (node (lf 1108007568621101254) (lf 8191210149419573297200) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 1024123)) (node (node (lf 51131384569883) (lf 1008905279020367900) (lf 51131384569883) (lf 51131384569883)) (node (lf 33538661785629) (lf 6936723446222775697420) (lf 33538661785629) (lf 33538661785629)) (lf 14967038159) (lf 3293463)) (node (node (lf 7046832169) (lf 15033172022) (lf 7046832169) (lf 7046832169)) (node (lf 118211393151171) (lf 8117288049742616723476) (lf 118211393151171) (lf 118211393151171)) (lf 132506789404841) (lf 3277145)))) (node (node (node (node (lf 1204363) (lf 3506539) (lf 1204363) (lf 1204363)) (node (lf 12550774955) (lf 136353133035596) (lf 12550774955) (lf 12550774955)) (node (lf 1646789) (lf 8191345242015231868948) (lf 1646789) (lf 1646789)) (lf 614443)) (node (node (lf 24740957888523) (lf 13691314252) (lf 24740957888523) (lf 24740957888523)) (node (lf 8781505959783715618958) (lf 9371756733043346669614) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16175079629) (lf 8191183119025716002848) (lf 16175079629) (lf 16175079629)) (lf 974947)) (node (node (lf 10256632912558071889926) (lf 1135024762768031830) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 93696104703966975552176150) (lf 990874388038123542) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 136903762043033) (lf 104466221613116) (lf 136903762043033) (lf 136903762043033)) (lf 14093884496544902398014)) (node (node (lf 15100813465) (lf 1135039055815114780) (lf 15100813465) (lf 15100813465)) (node (lf 17114325167) (lf 127552744914956) (lf 17114325167) (lf 17114325167)) (lf 15101321377) (lf 3522861))) (node (node (node (lf 188423) (lf 3449251) (lf 188423) (lf 188423)) (node (lf 90673421238059478307651620) (lf 126458870415456) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1663171) (lf 91269531746326) (lf 1663171) (lf 1663171)) (lf 1974509)) (node (node (lf 96216999387275) (lf 16912523388) (lf 96216999387275) (lf 96216999387275)) (node (lf 16174686383) (lf 8486421103894734667822) (lf 16174686383) (lf 16174686383)) (node (lf 14832672917) (lf 103365099356196) (lf 14832672917) (lf 14832672917)) (lf 8523800663)) (node (node (lf 3825475609) (lf 13690830876) (lf 3825475609) (lf 3825475609)) (node (lf 1116994424494424216) (lf 6789068428839538032652) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 14765605018) (lf 127556100358206) (lf 14765605018) (lf 14765605018)) (lf 3383707)) (node (node (lf 99517413499043) (lf 139649520484396) (lf 99517413499043) (lf 99517413499043)) (node (lf 104466222547104) (lf 8191102044336818536462) (lf 104466222547104) (lf 104466222547104)) (lf 57731273252903) (lf 3309881))) (node (node (node (lf 1187975) (lf 3473791) (lf 1187975) (lf 1187975)) (node (lf 130303739076749) (lf 7527055302971760164908) (lf 130303739076749) (lf 130303739076749)) (node (lf 15906611405) (lf 108861718052886) (lf 15906611405) (lf 15906611405)) (lf 7449927759)) (node (node (lf 10805715087) (lf 1135001673023848492) (lf 10805715087) (lf 10805715087)) (node (lf 12550824083) (lf 9372080992216517935150) (lf 12550824083) (lf 12550824083)) (node (lf 47834326425623) (lf 8191210143922015158310) (lf 47834326425623) (lf 47834326425623)) (lf 13872496543863466164280)) (node (node (lf 12550627475) (lf 1144008871808172060) (lf 12550627475) (lf 12550627475)) (node (lf 855787295844221098) (lf 8117261023746805940236) (lf 855787295844221098) (lf 855787295844221098)) (lf 139103322218701) (lf 3260687)) (node (node (lf 1035920284480454790) (lf 113261777895476) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13758963909) (lf 127552879132686) (lf 13758963909) (lf 13758963909)) (lf 1908841) (lf 3260743))) (node (node (node (lf 1006739467) (lf 138547525812252) (lf 1006739467) (lf 1006739467)) (node (lf 97318524510375) (lf 9298086849239174463532) (lf 97318524510375) (lf 97318524510375)) (node (lf 16040845519) (lf 101165404979226) (lf 16040845519) (lf 16040845519)) (lf 1974385)) (node (node (lf 10403111059) (lf 131950321729590) (lf 10403111059) (lf 10403111059)) (node (lf 103916265447589) (lf 1144037459110920246) (lf 103916265447589) (lf 103916265447589)) (node (lf 1108007568553853078) (lf 118759067680816) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 68727329235005)) (node (node (lf 33537319477261) (lf 102258474139676) (lf 33537319477261) (lf 33537319477261)) (node (lf 12685107381) (lf 7010555458514021908492) (lf 12685107381) (lf 12685107381)) (lf 1144037465621446862) (lf 3277083)) (node (node (lf 12416524455) (lf 16912449590) (lf 12416524455) (lf 12416524455)) (node (lf 7896134315035445444742) (lf 7010510426915794632724) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 16175145161) (lf 3318163))))) (node (node (node (node (node (lf 548875) (lf 3514795) (lf 548875) (lf 548875)) (node (lf 12416589993) (lf 123157785346106) (lf 12416589993) (lf 12416589993)) (node (lf 1646665) (lf 6936804515414115024916) (lf 1646665) (lf 1646665)) (lf 136905372803241)) (node (node (lf 9597722763) (lf 11677319175) (lf 9597722763) (lf 9597722763)) (node (lf 131403519221927) (lf 9298276000423524368428) (lf 131403519221927) (lf 131403519221927)) (node (lf 8781650092016033906830) (lf 120956614574106) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 132507192074417)) (node (node (lf 29139004465171) (lf 1116994971095728186) (lf 29139004465171) (lf 29139004465171)) (node (lf 846777897163571348) (lf 9372062984415078187066) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 12691792317210438467608) (lf 7305757431078695960632) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 14020088513050138345532)) (node (node (lf 51131384569877) (lf 1116994970222805020) (lf 51131384569877) (lf 51131384569877)) (node (lf 16980091061) (lf 101164465455116) (lf 16980091061) (lf 16980091061)) (lf 53332555800609) (lf 3277089))) (node (node (node (lf 1597603) (lf 3457393) (lf 1597603) (lf 1597603)) (node (lf 12550758563) (lf 126457662455886) (lf 12550758563) (lf 12550758563)) (node (lf 15638143177) (lf 7010456384819777716246) (lf 15638143177) (lf 15638143177)) (lf 1958091)) (node (node (lf 112711552868493) (lf 14362402902) (lf 112711552868493) (lf 112711552868493)) (node (lf 62125695672361) (lf 1135002771930923054) (lf 62125695672361) (lf 62125695672361)) (node (lf 1080987069697327304) (lf 108862389141536) (lf 1080987069697327304) (lf 1080987069697327304)) (lf 2023603)) (node (node (lf 963853893275631750) (lf 1135033558861054054) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 66524279136281) (lf 12617474108) (lf 66524279136281) (lf 66524279136281)) (node (lf 16711884953) (lf 108864268189756) (lf 16711884953) (lf 16711884953)) (lf 140203773386943)) (node (node (lf 11208532131) (lf 98967589650476) (lf 11208532131) (lf 11208532131)) (node (lf 12819341473) (lf 7305586271203111387150) (lf 12819341473) (lf 12819341473)) (lf 1013431976714764448) (lf 3178801))) (node (node (node (lf 1368199) (lf 3375485) (lf 1368199) (lf 1368199)) (node (lf 97318390292621) (lf 131956831289446) (lf 97318390292621) (lf 97318390292621)) (node (lf 59929625468941) (lf 7969822184643240591382) (lf 59929625468941) (lf 59929625468941)) (lf 1941709)) (node (node (lf 7600842263877932630150) (lf 17046683655) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16174686377) (lf 8486430111093989425198) (lf 16174686377) (lf 16174686377)) (node (lf 14765555860) (lf 8117360117232259432486) (lf 14765555860) (lf 14765555860)) (lf 17114800375)) (node (node (lf 12416393367) (lf 16107044892) (lf 12416393367) (lf 12416393367)) (node (lf 94905178124558541550600218) (lf 5682272791614206427148) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725987057693) (lf 120960775323736) (lf 68725987057693) (lf 68725987057693)) (lf 3293449)) (node (node (lf 6641602578041397330052) (lf 113261375242286) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5570601027) (lf 96766553096206) (lf 5570601027) (lf 5570601027)) (lf 131407277777063) (lf 3522875))) (node (node (node (lf 1253509) (lf 229383) (lf 1253509) (lf 1253509)) (node (lf 8707709976289488486540) (lf 7600869300864496861228) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1695823) (lf 127553416003606) (lf 1695823) (lf 1695823)) (lf 16175194343)) (node (node (lf 1187981) (lf 1080959577006932014) (lf 1187981) (lf 1187981)) (node (lf 31339638464533) (lf 9298086853637220974644) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804653084887) (lf 120957419880486) (lf 135804653084887) (lf 135804653084887)) (lf 136905775325369)) (node (node (lf 33537319477275) (lf 963865983540641820) (lf 33537319477275) (lf 33537319477275)) (node (lf 1548349) (lf 8191075021639542636556) (lf 1548349) (lf 1548349)) (lf 69825498701903) (lf 3277077)) (node (node (lf 3288670247) (lf 136351522422836) (lf 3288670247) (lf 3288670247)) (node (lf 56630151028807) (lf 6789095454835348815892) (lf 56630151028807) (lf 56630151028807)) (lf 66528037642313) (lf 3440975)))) (node (node (node (node (lf 1138821) (lf 3457383) (lf 1138821) (lf 1138821)) (node (lf 3154485291) (lf 138550948364346) (lf 3154485291) (lf 3154485291)) (node (lf 5973286981) (lf 101165002326036) (lf 5973286981) (lf 5973286981)) (lf 893003)) (node (node (lf 10403045515) (lf 1089590) (lf 10403045515) (lf 10403045515)) (node (lf 105015105904807) (lf 7527082325669036064814) (lf 105015105904807) (lf 105015105904807)) (node (lf 15101190345) (lf 7969741125347505913888) (lf 15101190345) (lf 15101190345)) (lf 16175177905)) (node (node (lf 10182836931263069331460) (lf 1080976069681348684) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 31339772796967) (lf 9298167931624653324364) (lf 31339772796967) (lf 31339772796967)) (node (lf 15101272279) (lf 7969885253729721565240) (lf 15101272279) (lf 15101272279)) (lf 16980345020)) (node (node (lf 1318945) (lf 1080976068271767580) (lf 1318945) (lf 1318945)) (node (lf 34638576148527) (lf 103363488743436) (lf 34638576148527) (lf 34638576148527)) (lf 1585320401457315872) (lf 3309861))) (node (node (node (lf 303109) (lf 3424627) (lf 303109) (lf 303109)) (node (lf 26941055131661) (lf 139651802185806) (lf 26941055131661) (lf 26941055131661)) (node (lf 13893214411) (lf 7010483406417541988374) (lf 13893214411) (lf 13893214411)) (lf 1941613)) (node (node (lf 918828891447050372) (lf 15033491552) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11216124826914795094032) (lf 8264979110216524578862) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1080987069697294480) (lf 122056528871456) (lf 1080987069697294480) (lf 1080987069697294480)) (lf 8389566517)) (node (node (lf 1677910037) (lf 1144050653720461432) (lf 1677910037) (lf 1677910037)) (node (lf 11511308765289616048152) (lf 6124958620587021942796) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 14967087307) (lf 120958896275516) (lf 14967087307) (lf 14967087307)) (lf 140203706269886)) (node (node (lf 12013854883) (lf 113261241024556) (lf 12013854883) (lf 12013854883)) (node (lf 12685090993) (lf 84671925010446) (lf 12685090993) (lf 12685090993)) (lf 15906709701) (lf 3408183))) (node (node (node (lf 335879) (lf 3473789) (lf 335879) (lf 335879)) (node (lf 103915728511141) (lf 136355548954736) (lf 103915728511141) (lf 103915728511141)) (node (lf 12249124504285601153036) (lf 7305757412386998288406) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 15906480301)) (node (node (lf 1140973581) (lf 94566925910060) (lf 1140973581) (lf 1140973581)) (node (lf 3691421747) (lf 9150593962542034059310) (lf 3691421747) (lf 3691421747)) (node (lf 48934106587159) (lf 6936804525309719674918) (lf 48934106587159) (lf 48934106587159)) (lf 17114783959)) (node (node (lf 14563877013) (lf 783720896249823260) (lf 14563877013) (lf 14563877013)) (node (lf 105016045559979) (lf 7010438364923710062604) (lf 105016045559979) (lf 105016045559979)) (node (lf 15101305037) (lf 127558247841886) (lf 15101305037) (lf 15101305037)) (lf 3195149)) (node (node (lf 88858040197222780681601030) (lf 131953073193006) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 111063963566275) (lf 8117423154432903200782) (lf 111063963566275) (lf 111063963566275)) (lf 131407143297191) (lf 3547567))) (node (node (node (lf 1384593) (lf 95666437472284) (lf 1384593) (lf 1384593)) (node (lf 34637904994343) (lf 9371756731943835041836) (lf 34637904994343) (lf 34637904994343)) (node (lf 12322920488879339945998) (lf 90170288537626) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 17114718439)) (node (node (lf 1204243) (lf 1080962875541815348) (lf 1204243) (lf 1204243)) (node (lf 93091568007182266614972436) (lf 9298239976024551850036) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 122609976533143) (lf 101166881374256) (lf 122609976533143) (lf 122609976533143)) (lf 136905708208312)) (node (node (lf 51129237069845) (lf 918833285130780700) (lf 51129237069845) (lf 51129237069845)) (node (lf 33539064438813) (lf 8191093036038052151308) (lf 33539064438813) (lf 33539064438813)) (lf 15101321423) (lf 3211543)) (node (node (lf 3825541157) (lf 13690830902) (lf 3825541157) (lf 3825541157)) (node (lf 98531217821732469624815622) (lf 6789122476433113088020) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16712016103) (lf 3178841)))) (node (node (node (node (lf 1138823) (lf 3359083) (lf 1138823) (lf 1138823)) (node (lf 3959775243) (lf 123158993305676) (lf 3959775243) (lf 3959775243)) (node (lf 1646791) (lf 104463537258516) (lf 1646791) (lf 1646791)) (lf 909355)) (node (node (lf 13624369291) (lf 12483338298) (lf 13624369291) (lf 13624369291)) (node (lf 8781505959783715651750) (lf 8486313017503677579310) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16174932113) (lf 8191147090228696973344) (lf 16174932113) (lf 16174932113)) (lf 958563)) (node (node (lf 12147957909) (lf 1135020364855738446) (lf 12147957909) (lf 12147957909)) (node (lf 34638307581975) (lf 9298239990318203011150) (lf 34638307581975) (lf 34638307581975)) (node (lf 123709622509769) (lf 8191345261806441168952) (lf 123709622509769) (lf 123709622509769)) (lf 69826438225983)) (node (node (lf 10625756950164750401552) (lf 1135024762163740700) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1432179320012849198) (lf 8191345237617185357836) (lf 1432179320012849198) (lf 1432179320012849198)) (lf 123710025212065) (lf 3375405))) (node (node (node (lf 1351813) (lf 3375481) (lf 1351813) (lf 1351813)) (node (lf 59926672416781) (lf 136353804124246) (lf 59926672416781) (lf 59926672416781)) (node (lf 13893198019) (lf 90170020102166) (lf 13893198019) (lf 13893198019)) (lf 8389501005)) (node (node (lf 9961448974183116652550) (lf 16107233392) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 132503030849709) (lf 7600977388355065577518) (lf 132503030849709) (lf 132503030849709)) (node (lf 14832836805) (lf 7010591500505180471332) (lf 14832836805) (lf 14832836805)) (lf 8121147479)) (node (node (lf 2214797333) (lf 12080021532) (lf 2214797333) (lf 2214797333)) (node (lf 136901614280857) (lf 5682263784414951669772) (lf 136901614280857) (lf 136901614280857)) (node (lf 14899970250) (lf 118760007204926) (lf 14899970250) (lf 14899970250)) (lf 3416479)) (node (node (lf 10773096719422698307588) (lf 131952938975276) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 855787295642878112) (lf 90169483231246) (lf 855787295642878112) (lf 855787295642878112)) (lf 15570862244) (lf 3211577))) (node (node (node (lf 598041) (lf 3383707) (lf 598041) (lf 598041)) (node (lf 130304007577741) (lf 139654620758136) (lf 130304007577741) (lf 130304007577741)) (node (lf 121509793849485) (lf 103364159832086) (lf 121509793849485) (lf 121509793849485)) (lf 7584211023)) (node (node (lf 3288473613) (lf 1008900883457245228) (lf 3288473613) (lf 3288473613)) (node (lf 12148170915) (lf 9298239972726016966702) (lf 12148170915) (lf 12148170915)) (node (lf 48934106488855) (lf 8191201136722760400934) (lf 48934106488855) (lf 48934106488855)) (lf 66528305946681)) (node (node (lf 7969822190145161576596) (lf 927836086473162780) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 103916399583387) (lf 6493947545257412608012) (lf 103916399583387) (lf 103916399583387)) (lf 16980353229) (lf 3162383)) (node (node (lf 127005338427555) (lf 12080037940) (lf 127005338427555) (lf 127005338427555)) (node (lf 13758931139) (lf 118756785979406) (lf 13758931139) (lf 13758931139)) (lf 1071984270166769830) (lf 3293509))) (node (node (node (lf 1646761) (lf 8925921308) (lf 1646761) (lf 1646761)) (node (lf 34637770711055) (lf 9297996777246626889772) (lf 34637770711055) (lf 34637770711055)) (node (lf 14966972615) (lf 7010555466210603302938) (lf 14966972615) (lf 14966972615)) (lf 17114718383)) (node (node (lf 10134659219) (lf 112159112134710) (lf 10134659219) (lf 10134659219)) (node (lf 103915996995749) (lf 1135009369000722486) (lf 103915996995749) (lf 103915996995749)) (node (lf 999917878962077846) (lf 104465416306736) (lf 999917878962077846) (lf 999917878962077846)) (lf 1040507)) (node (node (lf 18143888187405) (lf 1080962874132037660) (lf 18143888187405) (lf 18143888187405)) (node (lf 68723570810925) (lf 7010510422517748121612) (lf 68723570810925) (lf 68723570810925)) (lf 17114587351) (lf 3326231)) (node (node (lf 7046897705) (lf 15435874358) (lf 7046897705) (lf 7046897705)) (node (lf 127007486173379) (lf 8191075026037589147668) (lf 127007486173379) (lf 127007486173379)) (lf 136904835915977) (lf 3342681)))) (node (node (node (node (lf 1335435) (lf 3285391) (lf 1335435) (lf 1335435)) (node (lf 11611234443) (lf 138552156323916) (lf 11611234443) (lf 11611234443)) (node (lf 14564270277) (lf 120956211920916) (lf 14564270277) (lf 14564270277)) (lf 109412288176133264657432618)) (node (node (lf 42334217805837) (lf 13825531982) (lf 42334217805837) (lf 42334217805837)) (node (lf 8781505959233624260750) (lf 837765192095285294) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15101173905) (lf 101165807632416) (lf 15101173905) (lf 15101173905)) (lf 974899)) (node (node (lf 10256777027746147745798) (lf 1135024762902249558) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 93696104730988573316399126) (lf 11811971120) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 15101272265) (lf 107764756545596) (lf 15101272265) (lf 15101272265)) (lf 14093884496544365527102)) (node (node (lf 15100813457) (lf 1144046255204073500) (lf 15100813457) (lf 15100813457)) (node (lf 140200551866543) (lf 6124985643284297842702) (lf 140200551866543) (lf 140200551866543)) (lf 15101305049) (lf 3408175))) (node (node (node (lf 319495) (lf 3473785) (lf 319495) (lf 319495)) (node (lf 90673421238059478307651596) (lf 131956428636256) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1663115) (lf 8191147084731138834454) (lf 1663115) (lf 1663115)) (lf 16980517101)) (node (node (lf 113811198713999) (lf 16912449543) (lf 113811198713999) (lf 113811198713999)) (node (lf 11879686313) (lf 9150503890549486485550) (lf 11879686313) (lf 11879686313)) (node (lf 14765719748) (lf 104464611000356) (lf 14765719748) (lf 14765719748)) (lf 8523800631)) (node (node (lf 5972959257) (lf 13825064988) (lf 5972959257) (lf 5972959257)) (node (lf 1531963) (lf 6936642381429482881036) (lf 1531963) (lf 1531963)) (node (lf 14899822746) (lf 8191327255104513048646) (lf 14899822746) (lf 14899822746)) (lf 3178761)) (node (node (lf 11611185315) (lf 98967723868206) (lf 11611185315) (lf 11611185315)) (node (lf 104465954111648) (lf 91268994875406) (lf 104465954111648) (lf 104465954111648)) (lf 108203214782563847118798918) (lf 3359035))) (node (node (node (lf 1253511) (lf 3506559) (lf 1253511) (lf 1253511)) (node (lf 130304812884109) (lf 7895990184446622285868) (lf 130304812884109) (lf 130304812884109)) (node (lf 14832738445) (lf 118757322850326) (lf 14832738445) (lf 14832738445)) (lf 7449927727)) (node (node (lf 11879456911) (lf 1144008872278605868) (lf 11879456911) (lf 11879456911)) (node (lf 837768498751226002) (lf 837768490630168628) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 52232641372183) (lf 104464745218086) (lf 52232641372183) (lf 52232641372183)) (lf 13872496543863466033208)) (node (node (lf 12550627467) (lf 810743593928343580) (lf 12550627467) (lf 12550627467)) (node (lf 855787295844221082) (lf 84671790792716) (lf 855787295844221082) (lf 855787295844221082)) (lf 16980353229) (lf 3293455)) (node (node (lf 1035923583082487942) (lf 117659824472116) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1646789) (lf 5903633724897170210836) (lf 1646789) (lf 1646789)) (lf 66528037642343) (lf 3342663))) (node (node (node (lf 1812045835) (lf 139646903238684) (lf 1812045835) (lf 1812045835)) (node (lf 105015240155307) (lf 9298122878036193493036) (lf 105015240155307) (lf 105015240155307)) (node (lf 14966972559) (lf 8117414153830718210074) (lf 14966972559) (lf 14966972559)) (lf 1657386792662171752)) (node (node (lf 12013723795) (lf 136348368306230) (lf 12013723795) (lf 12013723795)) (node (lf 103916265447573) (lf 1144050653250650166) (lf 103916265447573) (lf 103916265447573)) (node (lf 1777753) (lf 120958090969136) (lf 1777753) (lf 1777753)) (lf 68726792364093)) (node (node (lf 51129505521677) (lf 117653515976732) (lf 51129505521677) (lf 51129505521677)) (node (lf 12685107373) (lf 8191147079233580695564) (lf 12685107373) (lf 12685107373)) (lf 1843297) (lf 3490077)) (node (node (lf 15637749927) (lf 17046683702) (lf 15637749927) (lf 15637749927)) (node (lf 8486430125394151096454) (lf 91269397528596) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16175145129) (lf 3375457))))))
set_option maxRecDepth 524288 in
private def p31509 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd0a781c5c11d9a0d0a780c7a30f893bfe334872a9dfb199c2ea4efb806a00e426284c709fe15042c4480d8cda0af434947e7901a20f43f34ef98bf616ca77bc33506113bd628984f49de7148426240b9807602e2778c65b0b7d1d0e41a874300b53b4e0a380788a170664769850a9ddf1fbc3b6c8430ed920b6425882d0d493bb60cb8ed19da21dc2775c7f10ecb21143b24ee994de0db453c4ee7881e14323f9c7f3106a3b963c2819a9dc70abc05b8ee18f561ff43af4edf81e2047a76ec7b90f5137d60ca874f9bea1d3a76dc401090d14ae2958ed9894a01e2761caf71d862c023d8c83d0f6120be41e882f0d493b5e41a87f29dab1e043abc8430ead3b4e3f98ed1906a1e12767c6bb0cb613ec27c856107c61c8471985be9d9b203c3e24ecb871e2c02764c8450e9d3b1e0a980e900f13b161c88ec387262a9a466c37106da2332760c4230dd53afe07580789d7b063c1e047af9ad21eba3a2c05b0e8a1fd275dc0e100f13ae60aa80789d6f0b2416380789d6b0adc759c66d05353ac61e584be9c6f0b7416d8e369d5f19dc7214ead8d9a19bc3954eab8df20e444024e799cf21caa3f6c83d0fd93aa640387ea9d4f05541038ea581da01e23e3c7cf0f8d3a8e15982969d430acc14d4e9f8f66203e414880e9d3b15c429b4e0d8df20e44706485590aa1efc38dc6f70e361a7c1a14e9b9b26211a74cc3810e1d383e2d48e0e9d2f1aec32d87189d2b037c0624e9387d616fa748c3e10b3212fa747c2db1aee12fa746c63f0e193a2e2a28e2b8c7638aa744c42100f13a1e21985530a7938fe74083630a7a0b6c71f477990861de2742c7871d071d1402d4e818c5614f273fc7850f7320d43dc47bd8ffa1ef273ec50f09f139ee1cf872e8e7b1cf43cb4e798d4e0d7273bc6550e3139d60a8833c9037206c30f4e738cd21ca2703c5511c0e188c3884e718c8639be21c8e4a9cdb19b414b4e6b8d9e1ca2734c3eb1a8938e616d82dd1c7214fa424c4330a6d1cde39b88489ccf1cf442387029ccb088c1cc83609cc7088c3164e6184460e7c33b835d1cbf1a9c3984e5d89fe130a72dc15f087e14fa38fc6f70e3d3966114815f06c5395e038807503413956330871e9ca719a43974de18cd63782402c6bf0e391ce639c88049ca303f40954e4f8caa1afc38c4e458c72391438c4e4d8cc61bdc35f83950e35392e335862c886f10ec21b80289c931bdc38087a51c8f1bdc35d865b0e35170e2d485c29c8b1e943834e43873e1caa40cc1ff03f216d240bc73d102e187a3cfc61f04f22064425879e9c831c2430f884710ae205a71fc2dd1c7b10fc71c4e3b812e057471cc43d005138de21a8431005138d62a685389c67385442d4e318d7a15a438c4e2f9c5a213c3f2c8290fc915762ae864b0e2138b631a8e2b885638a604f844e9c4f1a04712c8491096208a711cd57104138863278de09c3f195470ec6f70e35386e0d781e09c3319246f04e1785461a0a3d2ce0110a91cee39d87a49c2b20f44064e13842609e2708c20f054609e26aecd5d0c3d383e1f585c29bff1c846ff82789c1b0b4c1a14e0b84260b4c1a54e0982920492703c5510a6d38162aa870a8e331bdc38c4e038ab61c2a700c857108d1e8e41487a29bff1e8c414885c9bfb076433981dc9bf7011c0ec86731b651d1640f87448b8f0f2c1ff4287808e171c14381da9bf3011c0fd828303b102a60198253015137de3b28df5908a1e0a6f9c0d5032937c607d86a89bdf0b541ae4ded8cda02c40548641011a08943164deb882e11e42554de98d4e13d26f3c4e70d51379601a814d00f1120e24183cd07f9378e20b84770805378610e862c9b8f08646e34dcb808e372a6efc04703fa01e26eec0f90231376e0f9832a9bb305846ebc35b1bab14d43164dd381f2053408c4dd19b6e02ac6e7c2190c9e3736219862c9b97077401384009b93105c23b84ae9b8f19cc14c4dc58092106c03c4dc3806636f26e0c6cd0d5136fe12c8db69b7b03e418081189b7736dc055864f04c536e61a881609b6f00cc0544db587560ed467b478b908a1e2a6d7c0471b5d36ce0fc8047034e07726d8c2831b5936be0ee801300f136b602381fb03bd1f6e42187da9b571b1c6d44499893201e26d4c677073a1caa6d3c6450e19369619c833b00f1368e21280788c1b183438488470e7a1efc41583430c361a92306c60d0c221a941a1882f107a1f0a6d0c54d0a42169a6cfc54d1b3b15bc6b94d9b848218742284d998cf2121a6cbcd5f0a7e365621e83fe9b27215c3df4d918dee0b4c35f834b1ad61c6a256cd790b11129e25380710959363e2ab8d669b1b10ac2274d8b8c5614fa6c4c3f50051361e04f8b909b0b08741bf8360848318ec1204d838c9a0e243864d8185aa0c2a6bfc771106a1d6a6bec335060d35ee20f86ea9af3355c3ff4d7787b200a26bac5751ae710e429b4d718aea357a6b7c1c51adb0f842dc4d67886614f23e0c6af0c720ddc38143478dee359c39e8847068e1f0439b88590e3a1c7c34a860b0e050d1e1a2869b068d35ae42c8d6990961f026b3c6f70f7e21541a2869f0e39090604f82409acb0b441a14347868e18443814d63884218226b0c26307520c126afc4390a7d357642588189ab71aac31b87029ab30b4c1a44d5790ae21526aac73910bd354e2aa85369aa3158c21583eb08d9) (ReplayFast.packedGroup 6 0x17741f185d29f4717bc40cc5d30bb2188433988191f4607627d5c5dd1f5313fc36d4fa78a421baa7d2c7a50e0506ae0d581c69f47069c2da4fa187960ff27cfc5531ed63b8c1f084270a5a053c2634f9d8a863d5c7a3cf4710a13e6e3818e9b068902f611280bd05353e660ff81d89f2f37c417a81189f2b1aa427d80ff1f013e4e1bc87089f230f4c3ec805a8e1719143854f8f90961b6c7c6c7fd106d3e1e1ee8553097d35ee3008d7a8a371b2c28d807700ea01c47608dc508423e1a7c5c08f01853e2629286ee9f0f131427d80f702493e1639b88389c8310ac7204f8381fa3e060a381249eff1b2c7908147024a13d401283fe9efb0a6c14e822103b91d063d587409ef7053408c4f7984460d727bbc08f01953dd66f881189ee732c465486d9193d3dc63a087ab055d3dbe0e283049bff37fc6a74f6d98b6135c69b4f6b8aa63da61f084be9ecf1b2c28e86ee9ecb15641f0850f097d3d8e04780c49ec31b1c3944f5f8a421bca270c6c110ba138442d42b985760ae403c44e1901e1fb441384e10bba13fc3794f5d8866154c29b4f5b8cee39aa7acc39d0cee1cba7abc5431eab18dc3804ee38c8e3b8a7a9c6cf1b513d461c08da69e9f03840644f4d8cea39aa7a5c64b0abe1c2a7a4c0eb03413d1e39c85889e8b153c29b4f3f8a9a14da720c6f504260dcc7204f39831e0efa78fc2c3057e01e278ac02502493c2627c8ef181fa0492771c3e10b653b7e3a087ab05613b6e2b685369d9f140c36d4e9384260d2a747c2090c11391636386750e51384606f80c89c17083c3fd4dff9a361b646a44ded879610026f1cd5d1015236633a85790e51232e46588d89ba31bdc7674dbd85ba3a3a6ddc0d31dc536e637b8dfe9b2f1bd4722460d8dea18326c8c0431e7d359615a8f389ab3005c76d452b894614aa6aac0331bd935460198dd090af00cc6dd484b8d823a4a422c0491bc5210e0248d96907b0e446c8483b8cba354241ac5a91aa920ce0bd8f1e906305e4784482b8df23592414c03d1dbd209e2d48ef0903f190c78a481d8cb2384240dc38f1c15201637b8804902b05346de4809811236e2084c02d021116fe2d485be836f00bc0db41b9805e06e20dac02f03690f4e01883d287ab00c41ea40a180560282051c02b0145029601580a4824300f4090411f807a047a091c03d0245047601e811c821b00b408640b7807602da05dc03b0175074601f81d0839f00fc0e7410f805a043a085c02d0215201e37c8d5887df01041f743ed80820fb238ec6f70e3917062d485c08f33212c3cc47e390961f8a3a3c8570e8d1ff642b88088fab207c3ea4795903e1e523c6c81f0f191d4e40f87528fbb207c40a475d903e1d723e7c81f0fb91e4e41a87928ee320d43b847b58f9e1ed23cec7cf0f39021640380848eff201c3bf47fb9052206a3fbc829104d1f3641e883a8f5b20f43d6442d8f9a10b23ecc7cd0fb11f863e687f68fbf1f343ef47ab8ffa1eaa3c7c7fd0f1d0036422800c8fa721143e9473390861cca3e4c8430ff51e4642187c88e97210c3c846a590661a923a4c8310d491d1e41586a48c3f207430f442d8fc210b2042c74b0109016e3a4805a8e831d1c02d473f8e82016a39ac73f00b5003639a800c9cab1bdc72a43438df20d0a1a5c6f906950d1637c834486931be41a447018dea1c02384c6f50e111c1e37a87069ab71bd46ad47218dee1c826cac0491b293cde0218f369c1301147044e9580863a5275ac2191d693d0e2bc8d729cf719dc73d4e1b808e386a143c1fb050d37ee0fc8dfa9bfb011c6fe40a981ca02a22e3c0490b8d39460228e509c63198471844838092120a6e9c0351ba5377601a8ddc9b8705346e141d9808e07620edc04703b5077602381dc83c3011c0f0440180921002202c04908090ffe02483fe87fb01241fe44038092100a0efc04703bd02be01980ae815700cc0554119806a0462063c043018d032e02180ca824f0114093412b808a04aa094c0450251032602180c88187010c06140c580860312056c033015902c601980b0824b011409241c7806e071a3e0c6f50f813cee0218f3a9df318f477c4b71846a08c45b84f41887218b2399c73300193cfe06180910127024c3164f3d9a0633f436c8cee9aab196c2e047eb9aaa1faa79dc0e108ea3cda79cc21901c2039c14c8db304c936562388d949e6f024c0624f358086011c14c4f33945a15a451c4f318bf61baa797c04909ed11be215846e9e5b149c3774f2b97a609c466f4d7b9af616ca794cc7902ca2e02793cc0f02c631f2792c6cb0a261bba791c6630cb62b5276dc02108763b6a790c6cb09f13c7e0b1817716b930760a481470ddd2e5e5cb817b02fe2d0a5cbcc1d02ee2e5a78dc3350619399e37a8e669197233c465838f11a13c0e2d4865f0d863c6a46cc8d9119e232c46885a90cbe1b0c0e682131e053c762a087be9e3707342e04f15858a09aa42ac6f510a91efe01a80391e291cf639e87be8e071bd43814f198d8e3bfa3cdc8290f353c5e65e8c1505ce342278ac52109813c4e33586928e0b1bd43824d6584263592788c5f10d923bf2787c2a104f13c365fc8b6902d631b2785c5f11c03199c34948558e06380442a47e990521fa2635cf0916c605ac6354f0982c605dc5ad4e679cce1efa77bc035006e3bda783c5a503413c1637c8213071e)) (q (ReplayFast.packedGroup 6 0x138e2718f570c62150c38383670d5e24d44b3837b14be23844718a8d14b60cd40e28649061a16e41828117022a0f6c1ef82d700523c7c10f826294bf26fc1b382d5066a0c141bd81c51349258632384650b66039c301860100f1138e4b084e30c623dac555896312cf151c1b9870692c3138c318896112ce1c043578f6b151d259e271896692c3138c31889610e0e259e2a38f6b12c525862718367126a0dec16a8335060a3dac3f6c1c514b9138e4b3851309fe18c432a8a9314be2a846bc86990d2a138c1c887ed0e0e151c4b047ed8d321a5427183731269138e27f8aad0aca3ee477187191562177442e885b101e1fb441a84e3062e2a7a6bcc6310e02151c49a4aa195560e445504ac38d5e0db43814a5f8c62150c7ab87070d2a439c32a8a5e9527149c4b3838d0a2613fc31890eb15862a4c16a8d790a861c1c1b38def0c4a0cd486e8307097616ca6bccd790e0e151c4b14d79871a0d9c49a8def06f6087452e4a938caa2a4c54786bd0aca297e52f8d790e312b0e28984ff0c62195449a85470e021a542a98ac3095b12b438c50f19c461c62875c63105c21abc3e087011eae15042a3896321e63a1c263815f02ba00e41eb8871129e00a416d8fe892cf144c27f865512ce2b0c38f885f0e72297c875854721e2258a879cddd1d0d43c632a851312ce2b0c38f885d0fee18c4877cee321db177433f50eb89fe144c4b38ac321d31954256871e94bf150c2c449678a2613fc31886550a8212dc38387010d2a1abc70e885d10be1fdc39c896706f619fc2c485dd0aca2a4c52f81c50b6d259e2a084ff0b1215944b350e78aca2ab41b98966958715842b285671ae62b0a872c3e1098d4036324900ca1c7388c33f50e1894e12c40708486a1bf12bc2f884029e0f03ac78350dd8dc61aa20dac2e70369436e0a386e721b3049c86bc0ff0d51435604380db1b6e02ac84480c321a710bc33c90308ec31f7c3b050d188f60312867c22103ae19cc14b509582924252231c0f10219115e23184570c59433616d822706c5432e3de876883a316f40e850c98c9216d2863c14703fa0cf2342c68b0d0a18b2862c0f302c6042a3f9c7f30a0d430e3ef8776a1830f141e950bf8cde1cc285ec0730a5942ee07684b0a17301b429650b788be12c285ac0e7095d002608e8009039d42ce20d8402a063193c81850b18fb21daa857c1530a5942b603b806f095d42ae3748608a15303f47044e278c62389a853c6230c56098a852c331076d428e22a84610c59428614f82ca8e93203c3a4509f82021aa284ec0f10215426e085905f1051426617d81188eab07e40ec405780ae015402c81b50f1e1da43aa90978212000c050509589da049a849c6e90679424623b84ef07f91e2604480aa8e971d2c3c4508f80fa02e405187599d921d62846c10920be047a845c6cf0e551dee07a815b023e1dc43bd474d82b61de43a65089810e036c062471b9aae364c38d50878d3a1a8c842ce1d210735ac1a150818116039c0554e279c4e1c0283fc43720b941f6098907901ea1d6c3b8811e9d1300e4744507b8f9a1b7283cc081017141de35a86ab0dba20fc41c880f0e6e16fc30587029bdb10546f65075843618b2839c7cd10b541c638f906f9af21632836c37b20d718e43835069843a0d82833c7a50e0d419607180b0a0c7051409450618212417e3b2876ea0bb19c4316505b81b602c282cc6630e41415e3d682eca0ab07c4741439f873e088c75786a706c9414e3558704a0a30d7c1b086a70c521caa827ce83209d3f961cf8fe4a09f1fd4284504d8c6e1c1a825c0fd024d4126167831aa08f18a41b2504583660f442dc50438d6640a26dcc6631b71410633886d107f6174a81fc36d105540f6331871e9fd30dfc7e4470d87360e047f4870ca0771ad4417503981d2068281bc3870e1925de1b9836d12ed40d610c8266a067086414d5031843218b2817c1c5061540b621b862ca0571ea43dc832ea0531c043d2871ca04f146480e4fe78e5a1cbc3538fe6a0131b443544f7f8d5e18e4804451b9e4a144c28d8f7ea04b1b1c3964fd58cee3f52811c6390e0140861cd837d0e5e18a46f7501f8d92404a7ffc3991ffd407636590129f271abc7c9501b838a35841ae5019859e1abc8035017838a0c3280ac6c720270cd437750118c523eea807c143024940360e285b4a01738cc7814e9f8d8607347818e9f063140261bb8708a00f16a4361882ea00b0b541af451b80d6146a705c6651c15400e1148360a00307142dc4fff84463eea7fec3790d5e1c127fdc12b1ca203fc1af47478e8e211a742ce8503293fe61e584c49fef1aac7ab4ff58c56099a7f9c2d306893fc60a481289fdf07f40ef4fed80de01cc0d04feb8bba16d27f4c6210c4a39e27f3c62906b93f9633b82231cf13f8e0a881a100de0cf27f0c35b0c593f7e1eb84be9fbb01b42584fdb85aa0c1a7ecc25b0c593f5e0a281249fab0e743984fd3838a3f4632485b89f9f0e6c7e04fcd8cf218b27e5c37b1b2d36f6743855302be36f27e4c21d06b93f1e16a86a89f8b216439b87009f8702440654fc1843a3eea7dfc08b1b6d3d162198f449f471b247d14fbd90a21dfc0c54fbb86fa37ba7dcc5ef1dc53ede6a986231c093ed6366866f0e513de61cc8f789f670cd43764fb18bba1baa7d7c6c907f63c942898f949f5b) (ReplayFast.packedGroup 6 0x1f72416c82d1016170a8b6c42308ee13941fe516b8006028a8b4c6cb0d9210028b3c6710ba9459617f8f7aa18b04dc862516385fe374a8b0c08b011a18b28aec4e922b9457e13b80b6a24f07e48935137805a44da2adc55b0e1d45760a4904aa2b7036c6db51598066038c03c515788ea120431647318cea1cc27a6c6ab0e050a362bd8f4c85030a04146862ca2ab135c08f424380da01d42578641095108ee11d86110485454e2c3817b0fe5165e2cb81a0a0ab00bc09a803d082641528a8c13101ea3bb408e514f81e605bc8a6c13b02163bac28341e583de0c4c19541b983ca06940dc514b8416080c2da51498a2613128a3c12f01e205bc84d5145a0be042a3fac0d90fe9450e0bd9141832e37dc0854da3882a12147d041db81da368a063c28503b6007c0634b378062103c741483190622cdc0b38b3ea27f253449d8393126941f6068907ca27b0b9409c8108a27704bc89cc0f1023944de7418767021544d606d808701851eee74186d90f760cba898c0d500fe028284bc45f01551d463a1873f0ea21d9484b512f802e0174055512d810e031a86dc773023d431e3fd87c506913bbe08f8eef0a0d42de0678e82809b050c0264dcb8eae02da6ddc74f032d2f5e3c0876d02392ede01f82711b752ea6098811e90e311fc844486f90de21c403c4ba38582082c34948f1883a039c22d84b090c7039c85b47f58e8644b23a0c74105551f7607384a88e8b15a451245d1884a1a442e7c0ed095d13ce32a86b31c39012e01e804b175101463a28506809f1884312829a8097010401f8bd5177e13cc2e685d100961bac37684ed21b5012e01f8bbf00822f5427985d121ae012c84a8bd68097012c01f8bbf218e2f240208bd509e6174486b85cd17ba16ec028804f0db217ac3ee87f5225e173c093450b8c9216ca279c03f177e01045ea84f303ba008c0d7850b1b96049a279c03f177e36cc5db804117aa01dc03984f317ae13b42008025024d13ce01f8bbf03fa2f240ff8bdd00e6012c27f86d90de623c41738ba3009b03dc08c404b80822f5402684f321ae049401f8bbf00822f54026850b035e13b4039814503ba012c5da404d807e2efc0208bd5009a218c0a381491b962f245eb85cd0db22f72026c2e10002013443181170b9e2e8c3f887650219218e431803f177e01048988bd48b9f0134028814502922ed45eb85cf0a1944be0208bd5009a014426484ed0a122f5a431c86300822f5420c84150989218e03a804117aa03dc4318bc905ea44ba431c04117aa106403b807500e2218a899c7d50fe944c6093802521ae17442004863807e2efc0208bd510c6077401181af225f142c093486397ae00fc5df804117aa01142e685d117b62f7486b86d9024e218c1f980788a1713cc354404b80822f5427990d709922f5c2e7803f177e17345ee804b0db23e045e4404b80960134028850aa25b1e140cc4dcb80ea01cc6e5512b83fa0772894c0f70286049a5edc5cd0ba21baa2e7c03f177e01045ea857f0b0a2f6c20b8477212213bc2418403004a009c2e685cf024e01cc03681d91b9212a4320869304fa4462893c1a7038d2d365ba83171699449616d822706b9448e2ed8f990ba544862dc82050b650f5e743855307ad447e0af900287af005416a8dbd07ae131c88ec14f1bb935863638d60a23703ac07683bca2331a3c344862ca22f271c2b389caa22b0e6c72951139b4a01e430386f2a2231afc70e510f8a264072886c3811d19442e3ae877ca21319a46b051079f4a1c62882c4a50b32128c6d286f2a20719844b2484b8b52212a880c63f1c0943fe0a28126a1fb1c047c2cf850db543ee367872ca1f316fc36d83e309fe13d287bc6cd073642fa7c7c6570b52177c7c750f5828e04a2879c7fd108d43ae42787f70cfd439e7ae84a6a1bb0e6c8124e398a7e10fc71c507b87f61b4427a4ee58e863b92813c64904cd406e3118536a00302241b04d798aaa1c4a6b7c6751ac30e6c3954acf8f8e218470e4abf8ada14e255ece1d0c2e0d0a55dc6dd0f9a209255cc6d10ba52ade3348e6a8e5315c43944ab18bde1bc2556c3eb1c6215a442e87e908d92aae36388d895430e1c3874a958caa18cc33f4a8f84220d0a530c5dd05421a0252ec3e11df1296e0e288e384c609a416180aa8fdb193c6b744e38c5614da270c7ed09c618c4270836706f60de41b98a8d155e296c0e286490b720f8455585490e021aac5598521066a404c34cc6a70609138627186310e0e1c0c2a085490d321aac3578a8f11c62aec55f8d9f0a420cd455b9027203e2ae455e8e3107d615a427048e387c23b8c32384331ed616e4263853705f63a4486e8ace8fdb138c31887ed06ce1c1c38185410a921abc1be8a8e8fdb138c31888e30a8215243f687030d5e2a3c4e282d507c2191c80084331cb211940738db68fdb15242a0837b06f22a3c3f6864707c22a848008a608fdb0b5452e87ed1fd208743248d60951f2a545478aa19d223d12471c4e30c621c1c3808ffd06f61aac47189be952716c426248e385aa238c5498a610a420cd418286f30b62153425f4a9385aa2a4a54fc5dd0d020a8454cc1c50c92098a549c1c514c70cd418248e385aa2a4c53144e38c62138c49a854712ce1c1c380836706f61aac4718a6315660b54549c21d0c92406a52fd07b10b5238e35586af1531))) (q (q (ReplayFast.packedGroup 6 0x466a941c6c90ba54a0635386f0a4ff191c2da4e418c6e1994720527d808e01242ed47958c5609920e7c1cf0f2a1dca927c653249d49ee1f185c2903b073440e52798ca6177c35a85c0a4ef1b3c27a527581aa1a0c939c615089d49c676a81969b7701fc06a81651b754186830811ca4df177c35a86dca4db10e42b7853aa4d7427c0b05269907e203c42552678b5219743fd52658cae19fa7a0c6791e81498e33786cd0ba9498601b803304c1497e0e485d4a4bb008401281609b9b19046e64c77813e18ec11f4c0181ca02b25becc0118ee05ac5be4c1398262e2c0bb8ca0a4b718ec3fd5259830606146505257843a0b541c18362a4ab26744d085df1335494e32b8682a4a307347c6524f8bbe1a026c5cd8b1c720d8a926ca4b13fa07344e9524b83660bba924d161015509a6471808904d1491e07280b09aef19643404c938d92175263ac6470b6635dc2da4b7b96f6324a634cc6902e22d825bdcb7b02ca31d2922c5dd036616d21fcc04907f200a2921c6270a7d34fe07391b49a270fac69f47fd8ffa2082687c297052a19e47b14c479a26311c26f8d0ea4830d5429e4e95852e3a5414f4e099bd2382427e523fa24218242d94f8d8d6a194c2ef85c11f1a1b7291ec5b51ac616e291dcd8b1c720d926bbc1c11aed48e62dc9121038d48de04480ae8f67084c16981cd063209e43d187b2a46b32fc11c8b9094c319cc14b8a610ba948ce2ee8680a46343d40948143060d38f616c8e3d0a7d48be21f8028a45b10f429b522b8c9e119224fc4331c41126624f8498a453190c10e826294bf297c27950c78426197c37c90c6a44f1b1c3955215908e185c90a52258432190c316522388360ff26f0c6430872378255dcabb0d01488600f821b11c54006057808b200141ce1ca920720e613ca3cec79d10a53e967d28e1c9db3128c76c521b95863a6c81f4a8f85a20da4547520786461ae436e52038412481a416c5a9105937462d48dd09f8b18c47e251eb8c62486a272c59909c9467e207919ea28304dc8a05153827e454a775c13b1dd5450e09b91429f1f1b047c74acf8d7e2b3a899c40b226546c60a09202a2f7105c8f5508f819e423a776c0f51dd9079609881e4a10f1acc8d8500f81aa45ea07bc0f7201d2ab63308aac8c27184c8434e918ab23a4290fc2d3243d4876337921ca223195488851f9882647e275fc0451d7d455609a9154a37310f48dc516f88aa45ba063c0df018d2e8e3218ba29e0f052c78350c188164302902c13508c507460f581d0836b07bc0da50ab841642aa2e2c41b0b8945f60a9917ca127082c849519d83fe46728b8c5a522e144c60b29130909719744255091882e424241ac6bb106920a60978828904f1aec413481b8df2206a40ac0351029372e06982af1b961e9a06dc0db2409456e043915a809700ec025512d81b644b285fc6cd217d3e8620a8fa09b2b105c6ca4dfb834e37ea2e3c4150b8d2b3e1c88acf1c19487e10883910685487636691229f8b3f1488851e985b247a290dcfa5222140d615b9034a4331f1c4298704a42f1b1c73952159b260d0a909c21d06fe48461cd8e78a41f15dc55b520d8c1618448424eb9840e3ae2905c201038d44ce09a83c509ae0f548998508a413039c05848138fa6204a903ceb70c11481604390890cf2030a901c6d90659176636885d8a40300f409a8742a3ff07ac0d281b6a3fb038423f8f62a3f703cc09d816f021547e60a086d90a1947de07291b4a3eb18a43158486a3d717441fd91eaa1bf039c22f8788a11f111484744e588ee139486f852ca3e71884314826283b708240ed51f1812e025431651ef81da082434882caa3db03ac25845c58b8a11e41ff51eb8d223a3a8d1c0e7234547a616b8028a3cf03b41654755834e1d528f2c47f23c7038425451e18c8218b28efc53f23bb05740144ebf828a3afa3d7c2d3063e1ebc1a1519fa33e0f4a8edc6cf1dfd476614091d781be36428eac42b0891474e7128682a3a33e4c1678746a39f105c1ff51cd8c7e380a85cc7570eda02e4001811c853b01c485c4295853a18a414a51cb8b52194c40b51c98c8a1c4a7f9c8591ad23fca8e3c2d506fa35f28e2c3cb0d520b6c01451c3828a3bc28e0c0dd1ec546fe825853ca37b15dc29b51bb857a3aca8dcc021004a058429e51b781c646d60448db6a36718c456151b18d56441a41ec213107946be0ad87790ec544e60789138a13b04bc84e51ad8c7a16d2051c07d014535b63238d6c8147033c05151ab849618b28d4d0a3015536ee6dd80a2a34f106403c51a5882e11ec1fe4eeb82163bac28451a388b602aa84bc0e7212d09ae23f80e101890986130862504d54686170810ca33f44cc283509382aa424a8cec5cd03b9466e28581c697af2f5c0ca519981c602aa8cbc109232b37dc0ca519381c636da8c8c45b0951463e03f80a28af71b3c2bd87309ddb04c4776811ea31b082c03c518b826607dc08e832d228b1ef43ba5139825e451489c518980fa033c05c51878bf6461631e8692a30710641fe419b8f06066a8c0c08701b602aa6e2c2051b8945ee76487d322f5232646488c500f145fe33a872ea2fb108c2d2852ca2f711140bf83d3000e028a8bcc08910ad45de008801900f145d6007801700f10bce17986a8a197432c0875173888a028a8b8c42301d612a28b7c59d08e6) (ReplayFast.packedGroup 6 0x79c9004b0f9c3a4c24881494f87221c5419f894f0a9a084c984907b10ba10cc4aa863707422ca49ba487b90f64cec528487ba67621ec52189150e2a1b5419f854d161e4204748ce911eb9420616292d10c7a245c84081bf038a3b6c29e86d30d52427c16f4b0fa67626ea43dd33b0d7221ec4cc836f161d21ee43d821126760e44169937710b235a4982834b13220564743487ba67624549bb885d10b235a49828d9f0a9a21ec4ca5377a6760e4435c8e1d0cc2367c516537584261fec214907aa6e70dc49ae47fb8df2198c10987faa6e31ab4903536d8caa0e4416986330cfe17742d983d108a6112430e8acf02e20d2a9b5c8591ad24c1442d87b10f5a0e4435c82d306461ab41b5936d05da0c6418d936b05d5185610f8a9888a30844982836f0c76027c56787c50c2a1f943cd8451208b4114120536f8df2084431a87faa6db0e4435c82d306461ab41b586df0f9a1a929afc5671ca94cee48a8da6883f107c26352e5883a12fa43ec11700f121ee330887d10f60e4438a82d3067e08444bc92e5069616a40ac899b0a724b44163859d1db20ccc99d50818c860b14315843f26be099a48bc2c5122e0982589c21904c5245e8408262922b2c4c48a836726ba4d6448b491586ce0e4416986b9122a1a943e687b10f5a0c8c356920705da0bac18d83190dbe07ac9b5c5030f1e4da63ba8828a6cf19e4819478f834a1e3a9abc5030b112c4e9ac891506ce1ae41698391241a4d741088acf0c2a196c330921f0f8a1f943e388611d562c4c2b285611c5310e429f8a3907f6292a589c5611eba2c2c4ca85451c5124569ac83670d724d5c9ae891515d60d9c1c28a8113322c3e90f87c710c23aac2b08211159e198458987c50fca18541698391241a4d6c7ae85411c522c3a48acd9f0d720d9c9ac935726ba153448a8916a6c7086433682b7052d245e9b189e8922b084490f8acf20f61f1c32d8661087e10f44308b1515ce245448b91e91d564024799536589f21b442e35363870a26ea9b0c5c709894d7e25280aaa6bb1ae4355932ca6af1ab49ab535b887241ea3c7c78f036d397636f81051cb94d662aa870aa6af0d9c35c839105a6184c35287cd0f621eb4191920705da1b7c18d80f1025e104c2678eeea6ab056429c53538c8620329a8c5670b114d1e1089346a69f19842b48720a683198c9a0532d85a60e449068703265a4cba9a6c569127d4d2e9a283c0a693086414c53478caa2b3a92ac6230c4e1a4a54dc36b1535297e36a899d24aa297a9a2c06f00da0cf29a1c17116d14d063308ac8a67f027c1b78b8ea67b0e841dc4df9878237e41dd45d78cce175a3a4c5a90e923c0a99dc3c107760af41d053398caa1984514497987224c145478978a66f1ea4155483d8cc620f299aca0320822822813c21d204d4cce36884f8a663083c1518c76a0930c8c82452bba5764a42997d20d1f494cb642386171b263832995c2c515314ca6109931e957319cc55c53278cce1b442f685d2a64b15e46af532381fe04aa990c6430d254c7e1a18e9b0e114b4633392d08c9b193438851eb8caa47aa92fc66f0d9a497a98dc62126353a8633b8ea0a63b18c4380531b88ca10742574f8d86463e3298cc2071bc94c5e69c8c63062e339a98ac06d05954c4e1998331094201e2988c3f5079d4c3e16e815d06bd4c360a881a0a61700e40198464a0af415c4265309872a4a92974c2b325d14c1e3269036a5a74b4c279530586de487a83dc39105a614dc29e856102b241ec38e530384222b3a5d1c20323e62e8a980c1cd0f861ec418c52ff8046058297ec5df0d7238543e6927906221b727d6c42b0cfe3eb423652fb8aea0fec6b84d659aca4bb297ccf550f4a38c2920c22124814bde2ef92f590363b3478152f3901a4bc614a81ff1ef94bbe1bb8fa4a5a318f496852ed884a12a27e2c6551f894bae6d98296a5d3086454c52e78aee49da972c6f90422496e215925aa0f735ac1a543fb8da20fec83d92e3a15213f2970c61706954b7e0ff81dea5bb073493c52db8bbe16fa96cc6b31ced46660449198a5af0b4417850858726198c1099084a5ab47c40b051bd85461a02845d08b0c4e46f2969c8591ad22a3a968c5ed0d25205e332842b102d4b3e16283bca59b18a413352cb8c7a16ca964c64304c90f661ec83cea45f48b49178536a58f190c13352c58cb6170a961c39325494b0621991bca4330db490c474785a21d1c56140c783f6031a863c5a9218d4afe0fd82caa57b46f43139290a577189c95852b9815e48dc046853ca56f1b3c354526b8d9e15dc8de8539087e49aa95ac2f70d514ace2b09028a56315dc29f52af806e00d418552ad845618b2398c5790e614aae3318fa48f3f16a432f81cd0f3d4aa62f69040a54f07342e146138dee184a952c6631c391d163a28a30a54719543188fa4a54319b46e746a58f864a82309c6130d4a20bc3e392a190b62af2309c61b0c254a7e059827aa53b19548435219a43220aa94dc66d1cc548963369224a53347c493552978d9e15dc3965295995a4a4e60f817717314a462bb8e6aa51f0d5c316506181e204bc8304b5583062d52946c039006e16e2945c1a704c940ee2d4903aa5131aa471ec2d71c794a1e93f8a2089a7134c417524183ae298274ac22306ca0d8416d82dd2482189c21f843d1d2a011c014528587a2)) (q (ReplayFast.packedGroup 6 0x32ac5fb818516cd25c616993010c2925be2b8901a92cb19a46d4839d057a203436692f1084a47924b1c39d057a0ee24afc6270a6d0fce31e85ed0da2199c82086930ba60b241f984a892af108c25449558ae23d124a7c369151121d603a8874923f06b40f049178d9a236248ac2010781238e06c927490fb0e3c4e746458c8a4a3240fcfd3038a2a6440f821f234521ee03684a890eb01b4255487386e63e6a437ce9b0c2920f6329867e8ff70e3c54e47f98c8a40da0a4c6cf0d5213f46f481490dc3435c09246a59496177c528461585a63c12309c573156d152e078908c88a3084c1a1434b8c66494a18dc6330d0508563098eab0ac23d7499d834b06360e4430984f31c8e1ae470e8661042a3aac2b286150ac2152c4a58e291616151431e84508c2b2a145418a7d255229fa309d33b10b235a418d834b13764c144a545d98cc2496a2a5c4f314a114163398dce863f195433f431b8c920c6c282831f10be1ce442c8d6910b61f3442e87f70fca0d2c10a933b122a1ae494689e9201a07147e987ed0bba0f441ed85d90d2e184c30a8213107a4d6c0ac84bd1ae240bc186832106661b842a58503123d18563248969158215149b6891715ad184e2ee87f7101e1f941c882d30c26421441e8f030c2a05d40b386a50f522c2a352d36d0d4a1ea62b3858c8d4b2c542f68b168c2b26444ca899b085617b43fd86331339184e4b48ac1159215142b3842b23aa112c2c6817d241917667e983db201a17740e28649251a1b7436d832109fe140c7b7830d0d32045c2a58045009213ec48f454b9fa6403421091e91e3e1852282c34b042a4cec1c886b909e63874755930915ae4d0479185650bda4104565431f8d5a0c8c1a5821526760e4435c82d310ba216c3f487b10f9a0c6490386df039207ac2ee850326d6265c4b48ee30cc620f40e6899102b2266c6b885d9132a0f8c2b3842b08d90c6e48a92e906964cec4f4864904323d041a5933b07221ae4169831b10b61a9470e836b0cc2265218dc6ad0646245410c82b304c606cc133834b042a15fc99d83910d720b4c3d687b10f9a152c17582ef063e0c6c18c92070dbe154c1b5802d026a42740e481eb0a0a46043b38e831b8e03343d48a5e8a971eb43e68e5d05dd0d2e10a83910d720b4c355935d26e60dcc1a5854b12aa18dc2a190290c26159c21c89568a971aac35c84330ff2154c2a547f98d561ae42a08f5d0ac23aac42d860b8f9a21b22a5c39110e50d2e9ae836d06e61aac10a891507221ae4169854b069615043fc886f10f621f430586371c3a4034974885d0bba17b44b1880f10e921f62a090290c26159c21c893e90f725bc31b90290c26159c21c897090df263c31b90290c26159c21c89928ff3154c1a54613a0521c042b088470a7e355c6c987f886971aac10a83910d720b4c30986370a863d5c81488470ac2355c6c98e1d0c2e4d541a5461390de152c9ae8373122a1ae443d898f058a071454c90a70c2521ee3f6886e90eb3c0c4c6486f8a964d74437897690e741ec29b8611256521be9ae837306da25bc21986b920f6084c950895e90db3b8c1f085dd1f5212fa3fcce1d02b24b82399c66b2059184e106907a8a971ae41c882150d563f14279885b0f9a21743fb85430a8218c432a935d06da0dcc48a854b12de0ab67b58fab1dc5085699d83910d720b4c156867d09e6216c42c87ad0f621f3439b831f042a1ccc19186ad25a6481c18d83190dbe17742f485e7026a184c8d98a810c923b8c2da85b303660f7c17780f1226e03342584733842a0e4415684f310b235a499d87330ff22a0498289988ff31ccc156821507221aac8f5937306e62562399d33b042a290c10a86b907220ab4279885d0fee195448a86ab23d618c47e283730a8225d42a5c3dd041a18ac83d44b5826a3bba18fc03f007a0c7a1eeca9f2019085e25f84c307ba21f210ac2ad10da21ec35583911f8a15048f583730c6213cc42c87371586245410a81591d0e14f4311862b087e238c0e28936842b0ab4436887b0d560e447e291eb06e618c427988590e6e2b0c6b4885d0fee216c32a89150d720b4c37c883d0696083430d8217042a20bc25a8d9f25d2253c4b244b590e621d44af82b310de152c4b787f91eca25cc25a84b30e6521be30e820d0fee1f94324826304ce06fc0e1809b10dd21ee355839123d60dcc9b9893290db21ec156886d122a25e40ac854d1d0e14f4311862b087e296a4bcc87b055a21b4169839109e621646b4834b0c22083441e885d0fee4cec48a8d9f25d22b244a7ca990542494a43dc2ad2676252c1c884f310b235a499d9305137521b699d886d10f61ab41c884f310b60b4c35c83230f9a1eb490386df0bba13fc2a6878f8c92130c2da81052495184e42d87cd0dbe1eb41b582eb0c260bb43c784cf26d121ee99d89e890df19fc22685dd250921b61c884f310b235a44bc89ba855b0ab443d935d06e6251a3d4c2190cda190c84482991b6617b42d986ff87be12a2156c87b055a4d741b98942855b4d741b99373122a0ab433682bd1266190c10c849304c6099c844829925a236ca156d35d06e64dcc355891507221c5435c82d3067e253c162933d09260c845d1854d074234e45948cf7077a1bfc0ce819f01922f4c0698b0f10ba216c9ba87b10f9a21b443782ad06320c6c36f84070f52) (q (ReplayFast.packedGroup 6 0x91c7df53cb8af23d729e4c5771eb91d263618748a78f15342b8895f0e514f162a685a68b43054c2d081a0a78713549df53c1878a0fb20e7c1cf0239066e09b819b2139463e2068e8283371d940cd4d7f9afe44ea144c0df05111d3e0b2918e814b1d3c05253bf81ea12d29dec20b1bc94eee1bf8f78a77316949d753b788f6171a2a5c12f0a954ed62ce93a0a7671d4c0504a9f825e2a7a9d8c599275f03ac9d6c15303414eae07181a0a75303dc27d53a7829606823acc75901414e96022804909f5372e1398dcaa747053c211852ca743052c7a4539f88be48229cec58302fe04c40cb539b80fa0282144c2891f154e6601f81eb0e7d4e5e2ee86ec9dd31a047128f009317262c1bc836b1611262e4d1836d1315253e7748b09129e2bc24aed39712b91fee3fd8ae495f32c04570836d15f129e69cb8a8912ba0dcc53c5397a72e2c241bd898aa72f0dc41b789a2a2eb45d46db4ee99dd20ddc1b88ae4a72b01c424d80aaa7271f6c1f65391870a0f029c7c6370a861c1a9c6c4ff09894e2e36085c0a71318943148692a70f035409b817703294e169c28c6d02e62da29c2c16902fe2d7a9c1d38317f205fc5a2538382f64e0a52dc4f909f615841f18a5a9d77108c75d4cc3998634041198b9a94b73a5c7198a5aa70706145b453818c723d329bfcca302fe2e3a82bc6490bde16d2384d0570e114df628986eaa6f720ec3f3884aa6f318dc35585df21d63d529bbc6050c0e01e29bac161003e48ba9b4c3eb1a853ea63558fa8a5e310e4978535d8cea10bc24352b180be018c90b852d24fb1b3c6c44aad88562ab2655c6611955488633786cd24f9381e2f892829b8b0de478044e3806e37121fdd2b114160fec2718a5314a215849b58d538702381a271ca5309c6158491084391aa62942910ca3f0ace28a20dfc649037e48821fdca0b25624d7427183fa9b13011402484fc87f7294c2b08a3f0ace28a46b88d8907f6291a6c4ca530d7622dc51f8567145235c40af88b502ba251c6ba854102b215844fc8d8926e6293c355936913ca4dd442c87371eaa408c50d87ed136d4dd67268fff139d4da652786ab147e15841bc8ffd059e0c8c42688510f5a1f343bf82eb26e21b7c7ae81b30bba161450d85b50c924da40c553738d961aa26c4c2db1b1238229aed2b114a64d749b5ca350aca28fa9aed2b114a6367c997ca350ad228a2271cd9f09c538263538e0889c715842a6850f08e2130c25f82d5201203dc99744719c6a153479f850f09c6188c23884c2a5c70acc13244718a1e3d940268ddd09ee01b423852b1a6ba282a784c6cf1f6a39ac31392b124ba4b8c1ff807508323c229aec39b252e4d749b58561147e4db679f86270e5d4dae2b18a34a6d3027c4db535d945215848bf535b89fe16429a7c4d109ae31926f5c0ab0162190c8b04471882e37ac25584710c594d0617a9008a34f01248d3530b8c56189498552e793f60e544e852e38d9e4b8c973533d828e412a99dc3870ab54cbe2e384f6a65b3b5c28642798cbe09e2984c66310a94bbe31c92eea6030de4883434786e60d1a801c0c31f16400a978c675090d4ba62b38a2a906b391c7198834a5c3105c200529f85420a52944c69b0e05383e3608e0ea3a315dc36792889ccf1aec39049718d8625c2351d29f090d1a86151834a8d2f211c383460d9cce0d22229c6a10d2e1a74351860c8897114c307844aa1074744423485590aa4b8434d9082a5c3387434a8854a5a70dc490f52c787224442780c6310e052af635f8abc879b176c2ea83cd244509e61c78615039a3c0413c52c58c62486a751c2191d454ace105833ca55f0b6c11383649f7b15d47ae4f7f9f7a3dfa707c65d1c1d4a1621e83cea42319a490852758a9218dc7c94ea38cee3a8a326c3890c994856906932f242a1c0a0dec2d5255e06f2939ce9b08a1496e3379290a4b315047a141bd837a495a767c6b71d9d40d63219034a49706a411550f98d6a43e20dec1bd1f81481e3d18e12a40332a40be8b94a3a3355c72651c58b1a036406a823ea36316946575197872a24e28c6ca031ffe271a891c0f902c129ce1b78a72a20708544c250f3842a27f2559ca0f1ffe274a38fc7a50e3d2a965528391156542ae0728788854b0a94341508d93723f3c5064e418a923902840c0ed095541ee09b9196a06f0fdc891502d8d7e4cb280dc66d1b9906f61ad8fe104d206f471d468d8d1a18b27e6c6690e513eae33b872a9f531ad431885df21f93e7e318927921e61c02782c9d3054626ea777c5210ddd38a633486c71c513aae07c808f02c13a9e23e862c9cbb0b149634e298c7a17ec8c38f311af63a9c3764df7884a46326f4c5651b8f1af473b4cab8d661c623c9c6cb0a263cc23b8c51309f109f60fd81ad04fa0762004c7710f2600225fbc07d016d2e8e12991f6972f04a409286cb21ad2ca60a58ddc962f0b741b24b159eba2a146f38f6a962702bc91b822906c52c3e00e806d02312c2e2818f9c95af088c7e64acba4e619fa3d5c7ab05552b066fb810e953f03c489b4a9d8bba4dc2160c2c117452a660bb925887af07dc8d8401b80360f5a542ce911f3d2a0e1c292e894bf1af49a74a5b8d764b124cec4272155266e31f9036932b1abc8e84991809247124c6c2b3162525e6320869292ef17b477149659eb215c44b24973972e) (ReplayFast.packedGroup 6 0x1cf400a806711c200e40078fd311a200dc2dc863d120a0a8c32c85b70bba4ffc35587bf1c4d019e00780391fa600dc01c85b900ce4ffc0b98235119e234c34d88db0f320dcc43547998c2a3a6c6ad469b919e0b4c01b80390b6e177439e93ff0dea005445885ef119505ce9f5806704264ffc007837110fe3bdc166869b0cb20a8c44088231ad21cdc3cc861506921c1c11f817310ed22060078ef70d4e0cd49cb86808d374ffc1b8869b00cd21fe9ff837100ce21fc41188810d3722141c786150f8e214c34d8702910b18f447e48818cb20a8c47d487fa7fe35a439b86150e061aac47f47bf8a824f923d9c5410e0d1a6e01b80390b6e17742dc863d27fe1a6c3558451149e1f142f7880f11fa3c0c492473d9146003a322c79b0887213c3834127841e0dbc63b873d0c2901ae3228bdc801f003c01b80390b6d003e00784431d5a4f9c009803900d201ac3048127244e188491c46459a7a09dc67544438c8a22f4007839b112e22d43188067111e239c4454067802a221201ac6af06da4ca2007c00f27ce019403584af1116019c42687cd0c8a110c49886af0a9a110c01a80390f7e4f5c260892f124213fc9f686b70db5019e22193e712561914498888b0d5e371443f40118d5e4c72007c44300ce005444288b5001e1ecc15082a3110200cc01b88d4801f00440078161264923a631888e7871e486a45ad3e711691ece44593e7002a1ecc47588e911ce0e6c47e890506da09e448b892491d32aac3d9863111d6222c00a88e9110a18c41c686af2436196400a801300d20e6c0ec88f506461ae49288abb1412177493148e9871a0054474921b0736241a475c03700721cc4363806b27ce01a436686090b6d1ece3d9864515564f723d9c64527ce24a42bc8645002a23ac32c86750e5e0e341cd890112121ecc7da89268f671b0c3d9406780ce0194034806b119123ce1918d0891db33c45c08239196909e6109827891cb073470748dd8c7e19a434944438c8a110a455c85d0fee1a0a221c8ab27ce24a447280350072110c15082a311ba49841b3837f070a242447988ed11ee24b435e91491239242e0b58c78888722ac221812711b9110e45593e71252239433186f7002a0194019803900d208b41078635059633e45c08b1f11f608d441189130886357247dc03700724a342db862f246523de168908491db1acc1b388e511564214168838511e5239600a88ab0c8a23aa46bc39311ad23561bf82609157005447d88ab108e355c11a88e51c9a23da455c8fb27ca150446a86310caa00dc98e86af115621743fb8d6d002a00dc01c88e511da16dc7e985dd237a234a455c039006a23ec46a93e50a824c74355890f22921a5473b85611eba22ac6f4890a921f00dc6b6891091f74fe446a867d00ca01ac47d48aba7f2246435e88d5115639da47dc4410961233635e88cc91ab4fe49f388fb149e235401b803912464f649f748fb802a4f9c47380350072452447e891b1c9a217c39c93f91246159477d48f98cce381a46bc2132611235601b93e71ada243a42ac37110a923362b28718916300d401b83671e362332451c035006e0df46c048219cee164e3d2931c846b00dc01c86470b7108c632a8680824f00dc01c8fd0802b049c3228014824f4c2c01c80352292164c01b88f90b6e3be42ee88fd27d6195487188fa802b019c0088039261600d48a481270b26019400a803700d201ac41085b71df216e42ee85ef12521884312862f0c9236bc200865511ba08c44848399052e0a8411a42318caa4b1c981885d06de1fdc1188680904320842c9930b007200d48a48715006e16dc2dc85ef0c924fe445188d511ae217c39c8efa90432084458885900724c2c01a9149006e3bcc45185ef0b6d22c69858593007235a439b92d31df222c2410c63900ce004401c930b006a45240938593002a00dc03586551e3a0dec2db85ef0bba100411882358d0220846ab93f9114508c601a8033006e00e415382a9046208d45b58b4916762db4204803d153d3c762c986550c724c2c01b80390b6e17bc2ee867f00724c2c01a91491046208439b8d570e0e3c7445150ed8caa43b2a00c6c90be21baa9ffc645117923be0b28163168922c648289291ffe1f0447748a38b2622c445588a29163164c74b88b09157159445548fb9bd24fe447d53fd8caa18c488353fb8a9a14f2985d30b27f315349f253f786460b3c17553f5a7e61e947fb530ba616019403593e709614fbe359803500721aac7fb884d0f9a4fba9f9c56719554fc62b38661220d4c2e9f8866d26154fc6035806700ca00d401c8553098214b46ba84aea7df4e3436d53ed806e00e49ec53e7806e00e49f1c63d0b714c2e2a9930b1b9923169f184648b2723142c993e6a7d718bc94653e98c621c1a2c9c03500723d649f2859309894f9e6d58067006a00e40358da90d9e14b426253e5806a00e426353e3885e12ba9f0cb3f17e205945f44c0b827a302a689c5631a254f7e36784f8a7bb240447983231259237e1ce857a8eb301f4067875917ed235646f88d4a7b70ffc27e48df91be159446b53d98bba16da9ebc0350072143c26053d5808e010c3158627053d4f4e4538569113d4afe06f92bea7a303849e84c35846630d29e8c41708f612aa85bc02b007642da9e7cdfd206607625ebc13117ad3b467688194a79b))))) (q (q (q (ReplayFast.packedGroup 6 0x480e20e90baa3e706a40e3413b827604fc0a08bee8ea300b43a8519181ce10748c847f3827e1fca8f4c0ed0d22109425551e381e22ea287fd0d721fd1d1e37a8746a3c31d540ff9044a3bf27e41918a4ea3bb01cc98a4d1b835e0772632cc65062e33a261fcc650626346a61acc35187d474603b84b09c0b155470286230a792dbe011811896d71afc35d86bd15f52d0e5a18b8505ce2dba581c0dd01be0efa57ec04703fe01e23a4c2cf0e911fd632a86bf0d06388c70f4495827a1fd2247c495091e01e2579c6230c42010c0248486824f0a8c093429f8c4a188414c83a9053d01c6038807705951dc6365877095a7275c1ca89be955f00c4017802b16d52a8e5518b0315fa0e3c5694aa395462abc1ca8af295470e4c1c88aa2a37b0e444ea51a987260e3c4ff51a78d7e0c6289ec21324cd1d163a285670aca288a013c021004e08aa16fc025004e0b7a889c2911e7618b265dc6af06da40b2608ccbb1a0a0b9c60851058726248a871c43d087e00a26ecc5a5033e06742518dd8a1b7129425188db0de61a441df4ff39fe64b1a81dc6b71c2a1f3481d85bf099a1b6a868c65f254d420e19186b90dbd41fe0ec81fd03fe1bb2839c8db1e491ebe3d784df0b853f7603a8fdca0cf08141058308907b18cc41e42b5817e0ad49a445938b2637a2830c5ed2595107e20f84c285fb0bf40e347fb8ff60e441ca8a8c978703540b28bc2a0b3081c1018260a08b0c1416b81d8a02303c489e424b81ce092c487d1612351073e1b6890e816f03d40ad4009805a04dc06c87348007079c004875b016e000c00281ce9fa3033c93889308dc71a9c58a8ee30dc63daa7d6d0df1ae93e7e1c990589eff0ee410083049e3f088c1cc829a9e3b1b242f786ec9e37105c23d91e287e725dc1f94e678cb6399a056d16101593bee21284b09def172c6d946458c6e0dec2a486450481366e04f87e50f364114225463b8c761e6c3f2809f1b3535de1518d769deb0f6c08a80289de710c41e74ed98232008c0e34ed3873640446b04ecd8c62419c6f443838d5e0e0a763c5211d7f1b1c3774ebb8bf6403275cc0e709553ade5a98b9509ae2e4a752c08902c13a8e20e84aa916314844588da09d431b1c7e6444d885618cc2264e33909638cc7184a5f81ca0b2a3f6c39514bd0e0e017802d06da4b5a134c649043a0e0c92b81c50fda09a26edc133062604748a28dda9d370c54830400f801e3aea74ac00f26ed398e00791d09c7f003c8d34e3d801e48ea71dc00f26e938a60078e28842f003c10b4733801e1cca6c5c00f1b1538e600793129c6f003c9174e27801e3a521fcc00f07f131d60078c748933003c24c4e0f801e38f2703c00f1d7d380600791e89bef003c8ef4ddf801e480a4c8c00f1321076e00781da9bb3003c8894dc5801e44124b0c00f12c136f60078e389b5f003c83f4da5801e36f215cc00f057136260078f1e9b03003c763452b801e14aa6aec00f1d6d33ae0078e3e886f003c21b4cdb801e38ea63bc00f1bbd00a6007802880f3003c03c4a5f839a297a57acb8f046632f2552caa5072a0e4c57a4a5f9c1e38cc52f4bf783be3fbc0ff86f28e3f1c7c7804bd7801e108c752411d826604725e7c3791efd238e31988e28f9f054c3e74bc381ea2f5a01ac2d100692eee06a939c88e315b423848fb812a23ea5b9c14503410f3631383cc96db1abc6e24b498d563e7a4b8c38f12e10426097810891ef03cc47b4b1f81c2434239ec409278110ee16a873c80d310ec0344abb850a4afa54fc57727bd26562bc92f092f70e747514931819e2fda48ec39d123924be2bb927c925b0b141bf922892571bd44ca4929a3e23762493c6272635249635690728bb31bdc2ec49238d5e4862272c42509c9248631991d4923b0864750491b801e109c1048ec68feb07cc3fa410981e2042248cc25123ed244e09780f109be001c86d491186f60ddc4bd490f8e6e35a41688ac30c220d0a484d0831ea91c4e1c08712920f144c261490580be01740d048fd8092011447e4903842a226a480c5491ea923fe02480450a2623f636584fa91f7003c11391dc91eb036413788f5266d23de0b6913c91eb09bc0f3800891d713a47f848e1828e049409484f121ad17d62fa8e0091b7003c6d240919e76032406284af0952024433691e091ab003c6fb47cf9cae14b21f6cb87173a1b645ca40078eba1f3c05c800707d9234e09c82e7065523461e2840907a9233e8d190970981014609a858100a1232e3658ef4917b0b5480448b580e201bc30447e78b7e1f9c23648b19c6a228e59484c28e9f03543a748978cae1fdc3f48fac911f1f343d886b906464dc418c85dd24bd222e215865708d922160478d58865b07a418a8123865a4514091488184e609c466d487f97862eec1378bce90f31b2c9be4877856640cc14a8dfb23e521ae31a820f054608f23dfc00f1c6e398a3cccc1502ee2e3a39ec38306091a6e20783d2846b003c3538d89262200a20b9ca4513ea0e4450340c1826a047a034c22501820262033c223052d01960078ed88073003c0ed8eb90dd900de31e85fb0b6900ce00780451da50056189913a80273c0c7668614801f1cf4007801500ca00cc0098037007201a403388e10b7208d42db8fd30c7a076447a890311a20b2c48282a302e6241c2f788791412027c0e68b7282e7) (ReplayFast.packedGroup 6 0xfde024916707ee432a878d0f10d05490e1b9923f86de26ea8bec01f035a215a889cd851f7e0d8271dc0e11f1531fe9c28cad17320594643459f98fe167c25c814f0a7203e46ee902116cb2d9471d4f61884e48fa6acc335078123a62138e8e8b3f3d84474867d1ab2117c2cf4d5998fe3ed45fa842318fe23a40738fb51eb244d488986751ab1444e2118c7f11d2039c33e84ab08aa14da6acd35d1ab202aa7b0cc7f11d21b1c8128f61213e50643544fb79f6e507c5fc4fb782f650725b1c39b06fe3f9a474c8e918fe3d72560d383252923a67f8924311d219f42cf8f4291d319f48898c7f1f6a490c33e88e9084e22d425548e9a48619f42cf917d18fe3ed47ac92430cfa4f9c1cd842309563d3c03780cd03be3edc94988e916c60b84560529395320e8c59d93832526000a9f3cc7f12bd45f6921917c92bf257c397511388464202823d1131b213c36823872c8f331e64651459f8846167c9f348ef9e1a23bc9ff8beca08f1cbc353904696632d4c0bb8be2965b2cb4598542382fa05e45a253eb8b3e129a85ed0bd02ca058c59e524398fe3d742908c7f1c8a2faa7b0cc7f24863d8263fcc7f27d616649d153eb8af231fc290867d0a4a173c3638c13276a053c9f583c0a3e747cc31654218e461aa263fc57118fd507e0c08c14a83b061c651541b81a2035459a4c7f98fe19f42bc8531098e0f84253541986b23a92a09d4130775505e0bb8b80800732645da94071866000c648541585b600a2a09cba3077d501e64f8c33062a324291dd4072476307c0b48beca82306b40ec540f82c605e4640540d825e04e4625540b93d2269c1b889d8a7db194c32c89cc98ff3a1c63f48e9926e24ec49c894b11d224d2596c0d916592dc691d8b7127d950264768932a80f48ec0b1817b190d48ee91d8c6ca80b05ac0b68b8ea807193c13353ff82ee2d7a659ccb317fe337c6698c3d05ce00529fcc317062a34329f7cc5b187a0c446254b5b96b6494465153ed9a5e059c64353eb9eea0bd4354403981ca00e263fcc7f0cfa108c2cc93e79fba14b29f2c253248d33ce21184b090674e0c4194c7fa64a14845f5c67d094d2fa65c58c98906720cc65648818bf201e243fc88110fe2fac6794b8b980a058c63c4b7182f606040b48be896bb04cc5b84b5b96ba2d6c5c5816518fd2d760b3818116b94b366d98d1b06113fd67fa8b549b83176c90e81af835e3702663c9a905462702635c22900512fae13b8cc697cb38041834afb8d6e1ae435a8afa96e30c54001403b807a00ea5a0c2d7061120ce4198beb02ca2d025aac155067920c64188b7118d62d545f250bd96b205dc5f3509986d60de457b4ff580ee42f25adc17f02d22d6a609cc130d5137c6324923e98270be49ef4bf59bda131a5aec17d16b902960528df29103220443f4be189762f842dc4bf1848e095c3164be1829e37c484c86a896cb005c0b04b63928a177c4a44b3f8c463fd259cc62125992a6659f8b6315322ce40c48bf4967f2cfc0be817903022d0259fcc1302f605fc59f4a99830e2a645b24b6396c62a645f84b3b97c22cea9f0c41908053f661248fd8a7bf053c7ba51aba17e19dc9754d0585ba00a2667cc431a0a0c5c667425d84ba46aa3cac6230f294f764d5836d137539fe1e7802897df18c48758bdf8d5e3c02020c1fd1a3500ee020803a967739fc5ef813317dd00be016802f00562cea9ebc50b224d432e0d78028807f00f401f4be1826e2f8261dc1ef05ce432a01fc041007e30ea903c04703f601e2825c659240d308e8258c7895832e746118ac119614f060fb87ba981704ec6054e7f827204dc0978c2c976339fc1974aa9a37a2aa25b0c201040e0c32598cb311762033c5b04fd182623f425f0c13d02622f82598c0d501a22cc29cec4270a593ba631886ab1dd12dae5b58720a72f10841e585ef07fd231646284b0a19704e4865832ea05740ac15544158092105403c4ba7826e065201dc03b174d2cb606980d716594df67d084c6958304dc5609386a31f01048c7527d81c249f23ddc4130f752e7e1378273173d4dde43188f1084613126edc0f51bb54dd609b8163232a431299bc52d09923e464148f7fa0be4272676c0311f2133461988f7e99970be435442fb85f61aa2600c251180133166658cc503ea079c6684cc5999633140f58cec999707a40fb81f3199532de17282e9196d4ca685888d0a637491c98acdb70c8e4582989c59508ba3f728a2c1fb03b100560978313002a4514195531185ba3822985c9ef072a2712984c949013e26e2418cb7102fa20c2978c6d109f54b5e19181cd234d31ae0b6817116712dc663593e0800709c4001491388d6244a196c13306592bd60f781f3196923b64768b7115e9242e4858b80a57f0f4422552a7866a3bba946c1cd16914a264129264a4fb107425852718ace198431b83710422365c383869d0bb2213a4bfc6bd12fd499e9309267129a0e4449c5267a4c2499c1c686a71f55499e49a838f1271498616a893aa4bf0bd46e95251995a06245b4523b995a05bc5fc50db86e2084431c9289068514ae86d84a3094a14ac46d82c7077d48ce2d3922f82a203ac46a52298432192431648558422215255ecd931aae0b4c1c88abca43715547a14acf84220dc4567500ba016393274ec62b1d39003e021800ea43304cc07882e50219)) (q (ReplayFast.packedGroup 6 0x37c2572caff15ca092c8cbc9431fc24dfa89fc17f194543ce5218549142d3a9e8ee83b69c3311647534aeb96723862540c399283125d61b988d692b325d41bb895893332a044cc837515d52b9629a90f315ca15f2891c06d1bba130a879c0891d4a03e44674c958d5e0b443064bc1826a2f02647c25d185b039c98a9208978305046164bb3978232545d98c9b18622d746474c6ba4ce0c1a57ccd4718c6135c6a14ae588fa34fc7109440814b03540524953866601e213fce872571092e13f824b15be14f213fc70f04fe2b9469f8c6b12a650f47ff848915f20ea42618815281131ae6358fe1a4a205f40c08b9892a72b9413f8fe11a7e31ac4ae84c31ba6205425f8331083a254c6f280ed11d92b96572824b15be392c9018e1895cb09fc5728c6b213203e46e98815097e0cc4879841d22363792879c3a91d4a098284ccfb7195a05e460f4fe1866a50f2572c24b15ca0ef4159913f15f343cc69c4ae595be392c90192290741122649a919712990a2e86a808f22462a6213fc27f07750a0e9f58a5284ff092c56f8489078203b47258dc9240615f4572828b04fe0a0c3239327097d2b960768adf1bae0b2c1d09383040207ec0af815d06b63f840d8802908b23bca56fc4330872129a244c48907752a2e57c909915be0e4c545498b93162b941b98af095bf426456f520388fa15f28bbc67924511226901864f1c960f042be847d125203b415f848901fa03e40ab9176a883039c3c4520384960f0490184bea7d727e41c88a0aa7834fac52950b9a1721e025e0d3c101b203445e053c1992a034c5d94aa99552270a9dec141278147467ee934523a20cf26ebc0712175092e1258e4b0afa11dca208497092219ac6eb51bb84460e648dd4dd78c7a33ac0ae8dd707764ef42614d7da0261a9c6be5443883a105c1e75441892e1244a20524b8c5a4584925544191b62eac379543f83ae0a625d5c691078129961bd8a6495370dc44a949a18c7a2a6a125c24b13420af472591030d121a3c29a89a3a3e24464115802325a926868818bab1c9526264c489a313412eaea1f84bf0986107408b857d092e2eac1e0543f878250f66e984c2a14f3b1450750438d56410a125d43d0c860b142be85370c4e092c853543d8c8619ac8818a9ba5aa03e4261496992d22a6c55a4bfd97fa2952993c47f24060a62635cc6b1a5d392e7259326a87735a439b90daa77b3dec6f293bd1f8e07f42eb86d2a83f128424d807890f701d443d421b843600a2993ccad1a8e16146a5510395fe14e2125c24b167d43ce69b858719493b2e07c92d49c97392c65785871a91392e2c08583195131ae6968587194530865178e8b1379300e3218e4a97fb43cc5074b0995ba3b2c5844bad98422e6c0bb8cae97570cc403c4b7f980605dc5bf4ba1849a1f7422a862c973f46749938db29347440c4d14b33842a27d2597cb9f166609bc1398b2e9667507c5994b9f973e05ac5d0826f04e62eaa5d0cbad04e231c25cfcb9f17fa09c45d0410382064abc6358364812303840484ce99a8a353c2de8ce8a5e719b497954398c7250de108860ca86b19ac243542b81b203545bf541788a20d0c10889a4a7d7282c1c989cea7b7151c7fe52ffa4ba42a49ed51d387364a5a6b5cd6b1f3d419e04f844a9ec3007c97f4b31966230ca79bd417181d3cae79b82809be318c446b4c678626303a145c27f051618b25eecc6719622f746454c198c62474c9f441ab835619f421185cf1aea06ac211867d0aa642ea4cec6550ca62932485cfad072a270a0d5d3af035522d6795826f04e62efa3afc7bd0ebd212660b8b9102d6320a2aac90b180906ae42494350356109c28984b90cfa145425b8c190aaa4fac4ce88b50c123d846f883bf15fa0184310862506a24a4492e838b20ce50ac047829927054fae424867d25f64faaa1ac67d1092154c6b893ea87df0f1420483eea82f05dc5c35387a82e30120d5c8490a2619f460c84a7096e108c2d985b70356188431192b50aea4e1a0d5c4a7208233cc03784230b6616dc6f886210c4606ac6f386a9270f13ac87051e3a3c645ae3b68781270d30662a988488d4b1a9452a40079052001c3b94b93983205dc5c9411f8f021e0c3b68ec922d6047aa19c0f5175150c64f8856713fd212633e884909ce304c87294309013458c07c8809077d41f62c1894297bb41f45ee54318cfa35d4253542f9292253449d8215127146f606881968e3f195438f4c0b826e302a7d6c38f2379398e7d68d709aef18d46bb492f8c624992469c1ef11a5118e09784628863052c9d543d988620f6217ec20305f9180e4978e628387180c0e14051807a0142971c21925c52b2e3198aca8fcf19743f347098d5e1c229bcc65326f131be5af823318dd50b61a883bea85701e47009066a8534d148da48499aea2124253495b8c9618b24a9c95b12a608544a8542781d612baa12ccf718820c4c677441988320ffa001cc99176a034c00140b7810202daa0fc27116ed45a69368f370a752c1e71a8d9f23812bfe2be84390a792b6e8b483cb098d2a965528adb160e0e3c57f4adb954a2b6aa0ece1f1c47388c11854198c42189414b53ff826e042a9f3c94b129a252494ec63125394e0e1ac83a0a52b47dc54c5293938646f44e050e3a1c614f2865ce87094d3416700838b255e34120e1c1c32191) (ReplayFast.packedGroup 6 0x34ba440c04f110101ce0ef81e100e62dba0bdcc05193205ec67f4bb7976a2edc6484c8588f219ea61cc6930cd612a2606c8b519ee333413b8bc6981714c45604bf3a7f2337a5f3c06d01192e960b28f72968f17e49444b2b80ee12a22fac5f503b10276595809d0466372c5d24b2b9656352c5a345f58bea07825e0cc6319ce346467f8b5d17b12ece614816516a52e16642816517292d667a58c68954b03945524b3d967a05c40c18be6967b2cf40b68b5895bb333c189831118712a969e69248954706b494541238db2048a546c1fd279d2a2e5468adc921f039c487484389ee13e4368884294db2e1460647ff95461ffc2c647fb954a1fec5454801852a4d8c8ad47ff8ffe20045528d570d5629b23fdc3230ff52c260a692b2956b3e643aa917c83232f040c88bb2900320043ff87371aae1c14536cec314da2c247268ab494ef093412f862c91030864440826482470c4c09144eb89d61aa2532c0e117e522068198dfb052904ee605813b110117e62fc8a7714c92f0609f8bc0993701d408c4bf388f634aa440cc9b027204f45f945f7992617dc4404c0980c2017c19e4bfb9df642b419e41038716341408142e3996e2fec1718c089f7f069c8be4d6b852a038c8c98fbf1ad532769b09276970b32740bb8b849a57105c2574c559a56135c62a53cd81ca4f3422b5463981e31f40b58b86a5134a2464051f3840a191c8f95289a80a3052269d161119d132e26584d28c1f38543079288a0df15948378de89837351c6a48c1b172a14c40b58c84a8c3158c9ab50838a06420aa2fc5df263a389449752698bba49a476747a98f5205f46c6545d8bba24baa2dc159085214faa2cc2a31831385e32b8e16a59f151c69052bf8bba3b3a5c4d3e117112b8e3569082954f1acc355882094cb0dcc5324a8d954e2ad2544c6631b2d25a64b4837906e62a3253fd06518d248ea534ca6914fd17e653b85f915c529de1ba836b06f229da537d2bf0b652446544891106f229ba628c4d109be31427b4c60107be142a634c0af161e02c25abcc6902ce05f45ab45ab8bbe16aa5c4ceb108092d36355931c94d30de41bd8a6895e30dfc9674ae98ab214847b44ae7969a2e2253dd06b20a6413453d4a8995e20dd45444a7d95ce0dd453e4a7f95d20dd453f54578ce60a6aa1fc79b26614ae631a82a3041e08fa69cd2b91a714a0e6518b8f02ca3202110c221287d459e5cc8d2f0306307a762cb911a72061460b4a6d9d8a2c222fcc36b06de29b21f8c67107e217dc94141d38d9217e40e9916683ab07542fc8c92a8ab1aac36d5453870a36246ac527b828e436283bc1c924f52b661f59076954f2a9c10a8ad89a4b1aac4844d2199561e94829445386e615242294c4f9a4a348426a8c4ea0af071482b52a78d924a9aa28c3730c62387c46b944f90b21cdc27047d78bba142a3d5c7ab0fad20ae1b5882aa49f1ff4927488f859e223a2d5d2dd0ffa35da187d26f061e40ea259c5ab096620baa26c7fd0cfd512e3388c92a8931a9c3775447a24e330aa22c43f087a4f54014543d9a5a315c26a8d30912f18cc44b47e787d61f9a817cfd3097a40ba413c5dd104d502e33682bd230d3ba62ef8ee8a7d70f4449053dda17647b41df537f8bba402a3a3c6af0e8d2ac63648ab0a64f19545f753158cee019a956d1f125592e863218ba09c833d2c9f2445388a639027c2c6ab1f0a414a95ccca51a3a05a40bd817f1906305c5c891632825058e60a8ca302c63202928c27f18fd35ae00f8dfd053520ae1c98d6b10553ca67948c98a05707cc815496187c2258289fcb8f227e34ba84cc7c710a64fa25bfcb7f192d3ede7db90991a5d480e6408ca3281e05a460a84b91a5d342e293852505713166685920318b102367ae87890156023429f4b83972233dc06b8b82a4070c5466e4b5d81a62d72664c27304ee33228e4cdfd0179465e1838c7b8d4e1bb2603ce8723d92e0e67b8c5b17a634345ae8cde886f10dc73f4b7d9706301c0b58c7a961b15245864b2f965e2df268ac6230c4e10cc924499998be32a46428d371a2a0c4c4cc512383d207cc666510b858a4c8285cc203038d3bee03a806d095d17f62ff85fd00f13b5603f8081166935ce79d868f0d124762644cc6d0b0a32226a5c0811b9534a6125940a9a4719ac8c2442188422bf2010cb1f004246925e1c0ed0d223bea572c6e50d51268605b910b20f1266662f8bc31729256688c84a685170c4c08e424ba7ba0da41bb8a0e837b0a2c0de824b1ae62b920dec9a119d60a2c6a581bd05163d720dec9a10516092c0de9196868f26641a38958837b14dc3138623246e1e240de91229943087472e4c5385662f2e59f8b39245126864d0828b0a71268614589a116472b7c29b49a1851614dc31389a095d7130c07c8b6495cb1d14522428ba3920a2a535ced520f10a2e8818e510afa0a2c572824b1486250c51889b306f634a462984d708ee348a1a3c99906f20dec535428b868e435429a824b0516250c54c8aeb1f820a24130881507812bae047912315d60acc061428b8516250a1a3ce5104962b942b0834704d215f46f08467194234a45918c531796291452189431462278451f86bf099e18c44954ca19486250c1bc89e0868f05641258173148a290c4a18347140d2f2e6948ca1027e32846298bcb01a242e40cc4df186e6))) (q (q (ReplayFast.packedGroup 6 0xecc2698c7f097a095412785b889a714c4269870b0715134e045825309a603e40b080950a62377403680750a6a459c1d283af04aa4f742578e191189134e16291de84c73a1c92342538116098c26982530f120ecc72b886302dd134e129808b01d21e2413182c509a5098e3c4825301160ecc1318e05168d098e4c582531cae232c4c5826304a6395c3fd855723d91fee045825307660acc1da8789167a0eb442487fb2511262e045825307661e241628e8d168d232e2bc94268f13022c3c491f704a60b1429a8e5722de2fc23c4c53104c7022c12983b31689094e129826302c7058c65b8c8717f1098e129825f8a623eda129c08b04a60e2c72081a884a7094c0d4cc0b11dd022e04581a91e6e097c6e98e871195097e0d4808b04c64d1412f84d39d0e02c212fc08b09a606a42bc88f504c6097c5d08b7089a7022c47a82630352097c1de8b71074214bc912886284bf098c0d4825f0f12134c91d478983520e2404588f51812098c3c4852f220123d603a80770679134e073845f11ba33cc23e84d28f13464c29e4263835214c429a808b04c615e45fd8669268a46d453b8fb684c706a404582630a622fec47885751fea1302131c1a90a6a022c47a83bd268a0e843c491b50cda0864320825d04c523d60d48ea501fa02247b0853101160d9c1d18d3f045a0e247939089151a3ad4844919109822d540f18d3902f623d40b988b50a8e2a2a0d4c1a90af2022c9a2898b1ba605347438b2b0679262e04581a9268a15dc7fa857913161bfe74386ff0989262e9868c0a8457262c5da8968835306a4045822b1d0e4742115c08b1fc606a40458c07045605347438e0507160ef41d08b0f067a01dc0fe91e5053d301e0d4808b0c8608ac7438b0f829a4d14584833d00ee30e2115c8ef0353022c6e9853103520ec45a241a98116374c605408b811608ac0d485791e923a1c43d48dd88be129a0d4c1a90456022c370c579219503260658b0f019106a60458669078206a446e9321071506a604583c1077e1c94334822b0af21094370852f03522e8622f87dc8dc310943708ba1185906a634581a900de3a1c97641a991de12f43168c07035216e2603c8ef097a34141e08fd90b71256e0ff94108dc320cc29e843310f63dd2115c08b0aee08ac594863f8a62395c85784c284570f047b08535011618fc04483bf0e4e0e7453b838b015e08ac4ad463f8c7e14c404585791df63774560463f9ec214d40458669077e0e7431f838b14ee1b8231fc63f07124ab2370c08b077e19a41c58643181603e4494408b8dc2022c85a8e57180d45be23e942684934ec4261408b8dc242d4045824895470de41b989d88117038c0d0805f1cae45bc29e939f212e117c321801f003a022c55151018716190c126853d212e117c00f801d15471ccc3ee45f5835a17d23ffcaa30aa9092688082488557007c0e342498ffe092485a82ab168d1ffe12487ff07712ed61c990a706f227623ffd0350741092685a86e105560d9c1d3838b049214bc5da8541031e15843ff8848849349dc1248e711ace4a0e43d8f48a4ef1e5429e48cf8112233a8efd101071542d637093b10a620aac26146e18dc2477c29882ab15811b868ef85310dc215d415590b5236a0a7426151df855623bc85a83c122c338141c550b58dc20f041df824d04be3d041d046e185561b842988ac10dc20aac0449161216a108c46751618dc20efca208d3f25420e82370c2ab11de458456f84a708be14f2278c4f10dc14586155916111dd464e0738d14a2c30efc1e08e050716190c743824d22c12ed6321866d26c62df49714baf8eca48625cfc31113812e0e28a81568557477c1558b291bba14d429880f902c202541e0870b071621ec6018fdc85574e841554aa3874222d49498b82855738141e0838b045a0efc8ef91931546333c79481f3074209b415587a788fe129a155cf29165a0aac3d384a70eae119c05d8bb5166b2ebc0b28b3495470f041c591df2326190c93b93530cda0864971842523ca39c49a4857d15462e7a93bc3a1077d477e743911d1ed5417621c905ca32745f421891df232631a41e0825f049a0efc1d08f41094d477e8be8c6908620f0412f824d077e464c8b0c3a10cda45849ca8e710fb9464e8be8e8698d33a1c634517d81f23a92658c1ab0b3d322e07493a6973b2e7465881651915459e1298b59071545268198eb7146d2f7636c850317b92d7e5af9282a0674c2450e4f99935626f44d4821513713cde071930c9e4f125c24680aa96fb48a48934b3d967a2df2761ca21143a38fe500821513dd0a4614883a09b97293c4fc8a53042a282a465cf7b003a232a673d1df13c9232e9a280aa80671dc443c88cb083600ca60fc4fd1c7e13e247acd39183e318c656817b19ce04bc18b88f49a9745249cb88ca9a573d942554d05838e16e266ac31719a52d7e5af934318d92d7e0b3817d16bd333e64f8c7d02ca2e1a607c0d71dbd05e60bc8ccf181e2e8c6844bed993e34240c08d1896df2ca45a2d16719aa05d60c48187168905be0b78b6f02ea061c5f64cd5971e061460a416f990230540b78d2e981f3cdc64f4179993e05e46074ccf9e4e327a626d0df0f312b7656e8ccf189a0c5466a4cb7a81e05b463647998f32508c5b4818317f1321e0b38bec97ff31cc5ff816b16f12dbe60f8c8702da) (ReplayFast.packedGroup 6 0x1c340ba8cce8e1b27d403989988daf00bc0d4843105fe0efa2fac6290c4a3b2a218c003005e06a417c839f8e4a1aa2160ca4f0a0628d2148c9f910fa282a124c6250be9000e001802f04920b0417c84b9070e1aa417f837d02e20d9c14842af83e60abc76e832a8703242c7d68a10852303dc29886b10a8215841df8999199e0a4413e834f82ea1b5c6e54291999e0efc35885410ac20af41a74003805e092416082ff06fa0e94148853101ee3ca425c83a1051e333c1a98b3500050d4e09e8b4e8583092429888ee849331fc017837d0c5218948f8816101f22b020b8c385005d040e081909f0e463752081d42125a9022e076847d124e2562017c2490206022c0b8802f05820d4c634821d06c61a9c7ba807510c50d4e6348431043a0b141b182dd1ef60f02160c171005e117c124802f05824194058924726950bf61ba89e8858305c401793770492040c045821d02e214bc0178c03125a0b1432182c10782395c07193ad152630e2160c2c1268a2d5437f42498492040c7434249805e022c1bf920882e305c40818d6682e300bc0818171011644bc67541918cd2428a0b8c08b005e0dfc0818d6714fd05ae69f9441043a428a081c02f02064eac0a98b29119d040e017808b02060e6c0b54103805e022c081816ba826374c9a291b506fe097a081c10301160d442988fb71bba447403a805f00da06f42ba84ae820700bc045810315e250a4a094103811600bc1a8853102d624b416281031b860f020b5d1f7269646d2081c08b06a23eda064cf29199e2cd40c88002805f00bc124808b02e236140648fed02d639947f1810282d703249d0802f01160e0406483b107660d9c1248171255e36147f685611092518c2aa8ce705fa088c1cf836515120b747eb83530a821b5c1898b53185205ac5f146d793fe26a44fe86551b2d0d4ea22853c85fb0764663831117fd0326124808b02e2361401780c91cca20c41af86a705ba3dd47bd8ea682eb05d41898311169630940b28c2a82eb2cac18a8b77191a059463840c9805e022c1c08367049205c49578d850ac223bc63f9385009a12e40ba83af2416333c4cc8ce705fa477403880c902323ab425e80191bbe16da17ec8ef18fe088c1b286a71eea01d42e7847d00be01d49ee93130f7d03265448a7d01920c8c36b89eb104227a20bac08b049205c463f88ef255e36141df82fd161212f42db41718492022c0ba8fed074e0eac1d690cd204e071c47689a9134e26e41918b8718fa05c46844175811600bc124856102ea2d7a1a3cb5716f505d61cd8a8907320e341b3837f07020e8c1d28ccf1e524e146738a7d01923c141918631208627aa081c3b9007703a4165402f805e0924045870d22120e6c35386cf20a23fa495783650c4a08a401d906327423d2402f923907b6040a01dc08b005e09241cf839b22121a9c1b286250d9a41443678669151600ec1d78b090d2500ee026824901164abc0f08c7f199e12e44cc803b00e64fbc1898bf280e727ec28189f2807727d4520832313c100be5ae93a1005e022c1248073219a2d7401d835f06c2232c35382dd04520b245b993ad034213ec02f8ff9005100ee0458f510492022c6508561071a063c6b88347251205d44888a670cc241c2017cb5d274201cc124808b16ba395c8578ca11cca15840b78541005e3a341a392891836212453489110a064b9a017c08b1ea215f4017863d06a500be1248073011632845ae8fe31cca43347f681d91cae42bc8318347075a15f40b78541038e00bc59e866b0cfa158431284971b223d2423b803b025a4a24534912311da306c2aa8eb70a02303a1a3c34725112d76124807316bd2d3e099814118612d1e737857c965730bc5a78165184d2a2654486b90d7e295a544c9fb0d6627fa53ec9c113fe27f454489a888e71b6406443538cd611cc31640738492022c1bf8073255e0d4c72b8fed07660ec40e38e0727422124a31855515ea29f4587c47f012129f695791bb03b232cc45a8b9e86a701cc045824906a60ebc4778f7b05ba3a1c1b28625161d0d4e1b3808b06fe0e040398a7d0a8209241df82bd11de013425c89990a5e2cac354835322312cae66785610d620d3e06486d90d222e721a6ca43148a348451240c993a2295c4dc8a8914a901ce045837f0cfa09241cc834d069e0e8c1d383a514fa2a2c0268ccf1e5207cc595857d01921aa43688073166a31b476a8bb6966b2ecc59a8b5d18e605945bc4b2b849212e4026852f1ae219ac316848d199e1a2c5ce847722923dcc36c8b84951709244774a7d98fe0926298824894cf29f41bc837b14cd29de0758dc893170de41bd89a691973fb473a83b8849309245b78249118b3f8489f47338db23532124c5310e662ca41244789a1e615142a38a1e8e67022c3998351181637746e9911d0f120efa3fdca41147e290c94e8a448f1301d47b590ba8e6714d46058dd301160d441ab84d3a2320efa12ac01f002e007410f873284a7105c5d0424f8c8619a40739248812b337c9fc8c5a8117094c12a824f012a31a40458c8b16bd095604a824f04a62ca48be85310e1617e489f409584a6022c1618255012a0b1474380ab003a3f7408c425584a6093c04582c3274e2d7c04ac25301160b0c16280f91bba45f4298853502c201d404a84af09623864915424f89a64584045825322ce)) (q (ReplayFast.packedGroup 6 0x3bc47c08f6694ff03847b1435d87520ebc1ae4a7da85a0f02019c8791e4a082c0194a758c620c7a3ebc0f71a950ede1db87d694cf0cc4199806493330cc4199848e931727c416789dc92ff07049f14959939e39344fc44d3a09a134a496c37306f629d2493ca05042a27ca488c39513e50bf64c582fd1375233e21e853e91970df47ed480186f62002458c213041e26aa43ece31127d215615e84888f4b1e94480480186e626aa3ffcb0506de2a1a22cc45914b11fee5b58e670cc627323ebc11702ad1efe4f9839513910c3e355931d109a1f3437a86530bbe0c3c5a447238d6a1c8a1a3c2a3068d1eee3eb89bc8f5f05347cb8ae48ebf3abc49a40df9c22037c79547418d7e27ca391c65325b51bfe51b8e3114551a3696392fd14110fe6368924107f22ae2297c0b1248e01bc297468783ea1d0231fc9eb14ae0c8c4ff452fa30202bc0588295003e4722295ca0d072227ea278c6b30d7a28da273c6631c3a39344bf42358872396c16d823489a74fa44c7447384ae491a22cca2d1472274c4fe87ed149500ce0198f24886f0db464a434d859e0d321fbcdd90a550ede9919230849309f4124439f86fe314a1a9c37f1941075633981d4869f1b143d7405189aa01421a6c39525ad0c2694a8b7085ff1a9c1fb42f78a8649c216bc63910a90a662a688b08527054c13fc54d1e910976031805d0951090e25c88c4844b081418241e580c60174258416b84ba492a04ec0fd1d49012e0258669013a039c6f58e87005e000c334816b011219a40b0917d0a6a0b64647830a82e328ac39189f08097012c04e8003005e05c416a92571d0e2c4a0b8c17100960274162826282e3000c1de802f03ca000c04e817100960e8412183a11aaa01bc86a866d1d0e02bc00f8225053207741e0934102c5090e297922483cb0274025857d1d0e19ac0738dea82e3012c04e8171058a09fa0b8c003005e3a340258aff16e2027486a81e507420edc852934103be05c46b3878883cb19b40738d671bd5012e017804b05aa02740f28de70a6202248d184be83cb15f4335816a809702740448003005e14c40b0925d22fa006416c804b17c905c640081708097130c20f81550095075e1b7837b141d0276001809d16bd05c643f89c11386275410a89d0813b14c446280038006027472b8b0e813b07942bb800303ca0a4c0018fed1cae090c01783a703ca0ecc17f809d02e245bc7be4171852a1b44a2b81d7044a4bc435482d907f1027600183b3005e0e9c1d881e502e23fb417f8d6b052a013c1be82e11bce06ac2738c1305ae0b6417b809d1bfa4b5217fc003005e0ec41d9837d02e20c249d08fed005e0bfc3aa8b4103b10c26121802f00060e9c1d881e507660df40b882e1275a379c0d584e71826038c17b93c1013a14c4762424383ca000c1d391db03ca000c1218293828a13c2121c02f02e2000c1be83a707660ec41218fed0442077c149830885ff130c29882ff0ffd0c2607593a7098614c49cf87fe85274ebc001424383ca05c4001802f06fa0e9c1d983b10aea0b8436886670d524ad416c82f91fae19f47a48243185a4b5404e4221809e4bca0f2c003044207949d0857905250bfe743906485271f3c07586fe8443088423f857c8443000c9d08003005e0e9c1d983b103ca0df40b882210d4e0bdc87f8e871cae4194149867d23d90a4e01782e1013b518c42485551f322bd46378ddb013908863e7857d1cae00bc1848e87098a16c469191ec83cb000c9da863e835303dc47740c9a40a42c4860408ba0be118a01fc6ab28bd000e001808b1d0d000e045802f03520be417f800306fa0e1c0b88367007e0e949f280f718fe12e429786a9019215e44ac40c98d6214bc2a085610192333c4cc87fb1bae0aec0f28abb069d07962538bc31b92119c6b88bdd229103262a08561057a0264667899908e62e7204cc6870d1900fe045802f03520c0c17c82ff00060df41c3817106ce0efc1cf803e8097379c296403f81ee00bc9288541097214bc3548115097a00fc3d383bf0ac21fec90484a7013203246b8847d08ee011c369843704420e8201fc04b21aa2abc33e83bf0ac23c6c8f2847f1e9e1a14203826d052600fc66281e5199e3ca41a98f7101ae064c5b441e5869a2902025c02f05c248243428ccf165a3ca455781f306a6012c5ce87bb0dad05d6163941e82074fbc1898cd4811706a4017837d05f20bfc00185310a6a1aa404581030aee15e439281752746116425f417592b20efa045c02f03520be41be80f70a6a3d84298917d1d560bfc001838702e20d9c2b081e502ea40242ba90ad09a607741d280ed01164282269cf61215a07745e087fb0a8e10c65fe8a5882eb06a40ba85350a62000c2be93a31c3212fa0bac1750aea129c0f2c02f06fa06a407c853505fe000c0f283a509a507961df83a10cda18f44944175835203dc017837d0a6245f4755830305f20bfc1c3836705c215f42338175074a34e43c48b991a32318c6568bd9198246243af81e482eb14c48be8b2d077e012c2be80f9005e0b8423e8431125212fc2d78789173234646a381751a9906a60b881a9273e34fc91d472394060854517470d859235742fe841d25951b5e5c28ca88863379c9d1417580564ef2001c62902e230b4314802f06fa000c0d482ff01ee10c42fa86d704fa1cac3678c7f0972) (q (ReplayFast.packedGroup 6 0x252c1c587c115862f7c31b894725a224f405289451702391c12681911299060679c838d19de05640bf818f14fa0f041b3813d126e24ec49c8385070e0b4c1a2893312961f1431c82110c1a1e6c355823f047a37cc0f78bb082ff33fc0c7817b030205a40bf8cf118f220245c046f981aa03445c08871178d1a0e23f8595083a0242303c40f081633e467d83cb21210316066847f0189173e0988137188215ce07b8c048a3343545e3451598f2437c67f42ab81ce116c6f540ad8c7a02b212ad097273e218c5d0864304a90966231921905c233c46df8259055513760d0859d0a71100e2c191bc87ff2d3c62343b797360edc5b443f397360ede2c28b9486d319642ef944d25b90a264fd81cd13a106be0cf819d00f105ae28c86cb02d64e9437984a3094a236a0b5c56d0a9a146430286070b4e381c79041498d8e009c77f40998cf219cc2e34071862e35fc8af402782d602641d483a5073a0e6c1d682a1071a0a240138fb5029206bc1db80711e4a39ac3108d7906d10ede7da82a1242e3a341b4cd290d0501c67da82a123ba01c40948403076e3b1c2ad93c506d234a42cf8279139d06be013828917e60eb416290e7278a148c28f8d888293009c7da8289073a0e6c0d783f30d9e1aa40a482d907fe0b0c15f84dd024a307a26ec515022e32721ffc071119e0ffa1f9c1af004e3ed4144816b01322fcc1d2839d075a0a84873855b278a167c291851f139e291c5288d8904f20dc44db43b780e2173a0d7c0271f6a05ac04c83a5073a0e6c150838d058a485c7468683112a200491f40278e52483c1ce83a5075206bc5b187291d1a1c945f98bf1058a0a241cd83ad004e0edc0258a8515fd0ede16383a9074a0eb445883b700c906be1d287291d1a1c945f983a917e20b14144816b01320e741cd83ad05420e34694868305420b145f883f3004e06bc6fc43f39d1a34a42b983f30d050da616986f9146629244da89e30d8a0c8c3568a8f06d2310c5908d070f86137441747298e4a1c9c144809902d62fcc1d483a5073a226447989a5139e0a843948aa51b4e3e245288d89136e0dc413c8ab99e3a291a552ca4f0ac228fc6d382c114a21aac7ce8a85143526962cf89a50e523e1c25349a58e52173a479c727252123a61b9837112652266392872705121ca477d489592660dc44a5468385a6505c3e388530d0609e45248a4b270226d2341c9d113a64e044d24517939609e451e4289851215e428b45e38a822bd2144c39d05124c947084517912a26520b5c3a9075a05ac28b92171c8a27e42f186830be73c942cf451782d63ed45f983a9074a0e6c1d685f3113223a436792bb13ea0eb49e2851725fd23a64fa93c50b3e27e4458c4a30a4635722f9c16b07520e941d685f3113319d49928439167a121c44ac0ed082e2ae22f9c57f02d63ed42f988950d9e483c77d8b2a912b15fc2e883a913f637fc4f9856313e117ce2bf816b0be605ac7da920f2522052447486210b8e16ca3cfc9f1007e27da2f9c29d1eba255a0b5c16b075215842b885770af217cc4fc859f0d0627d44fd80730d563e7454289ee8d07174437945f38e4a2fcc1d48bf10ae20eb40258938879b4d644fe416b874a369c4fe4099873627b41d4839b02d602645058f250d8e0f322f1c571278a14642cf43cd8b3e1bba04ccbf302d60ea43638bf0804f1b3433492630bb60f342f983fd004e02620b5c39b141a05ac5048683058a2fe437d83a9074a0e742f18b630bda498a2f1c9d91a5223ca0b5c683058a19a45fc86f507520e941ce839b075a0a841c685bb1b6228344e18895113222c44d581cd0cbe2f0431c8cd91922334c3d0879f100204f41928e1508523c0c2ee85e30c7a46b474291d702d6506a341cbf907520e941ce839b075a0e341508a0d1386282c3558631154a282434188251046223c39b89d91e021c042a08b6317f63edc49d4bfb81ee501c0c0893a96c707ec5b146838542270c31886590d052a9692792dc88e72a949e6847297f30e941cd8da7141d2fce1cd889b074a2fcc5fc837310d12fe66d388c097e70e7415088931112488413c88b297e33cb47c48d5c97c3307486c408b811620a25eed3fb000614fa3cec63916ba1e7411e4bc187760f041c68f0e976f011479747d7a1ae1f5c5dacf812501133626e84cd18bd133e6a084cf18b904ae86b812a976749f42434b9f8b3e40525cec66d0c86442c91292a1087235925ccc63324c92e163298ee896f71aac35992a296f346ec79d929a81970e5435f92aa81273f0c04980ca8d2f483455e869696ef3a5c5234b6f9ed62f8487242f98d96144c48386a909f60be4026492d8ae238d42a68aea8fff24b43ff4b638eaa41125aec6390e05086e10f821a96af04d4078909a969f135c26a8d1096971aac87e4b4183fa343a59ec3bb05120f02554caa92352284259ac37113792cb69128f3b1d692cae27a91cf1e2a13e2589c6b920912c2632c9458849f093c9044b05989a058a57fc94b128a24ec4a0893f127a24e449a86f50b52197410986370856378c4724af59296251449c894712924a3449a4af1989e314462a4ae587363c3255dcf5920422d8c88a8abb095642049a28a7c957701c447a8a7c95734c948bf828d1f6a3d641cd8f8b119e10044ca4aafa44a0e823f3c6c10fcd233e92e88ce95170b149c84a8781fa) (ReplayFast.packedGroup 6 0x6543c18ec9226208b447683c1217243346d38d28818b0004201809d1286161c2818cff018a301437c937509d9031620180011286161c04e85cf01ee310426e94330eda1e046f98b81018a065226ec4ed19fd0086201809d0002008426e8b8101aa138c11e894301ee25242818c410a3250cc27645198b9e3b42271cc050806027400089430b0e33fc27190c509db14c463c44e389ba2e0406a84030b9e465226ec4dd0042100c27f8001128625242c38cff212e095400e842522ca3cf226ec4ff02b61312062c0d1178e021c062402189ba082c63c842121aa008226ecb81041631e403f84218806027427f8421128221e43658f2511c21ebc26284fb08ee4e5a210c00118f2027427f84c9082a301407b8c4109ae33ec23b88452802432a20ac40301e646bc862420b813a13fc298820a880702740c7817f080614c4794440382fe027427f8001080631e45c5816719e2000c84b8255003a10948b286f2880714c40bf409d831e340420184c909aa3104894841517d24e1c99e8a7d0139105668085850002250a201cd010b0a00044a18d010b0a173c0bf84151882100c25e8cf9081e141c25a87f100161f4c1ea440382fe063c201441582fe063c07b840397d20aae86f9386837311041e1869a830b1d943c18ba682f7069c8ce415b800204b68c888f10cd60aaa087c14500a33d24000c54d021e2afc000812d00a204a4620410f800204b40288ef1188100062a6810f19320d140008cfd0afe043c64c854d02fe056c0c08bc702b205ea0c0c0d114d646f20adc54d000233f42cc8d0102b2043c64c817f00a231042bf817b178e02048de846b0f0233ec3bc909501de056a0bdc59901c245a2087c00119fa0144620810f215231e2087c1810a9a056455f400180a231042b984ff0a9a33fc0288c410afe04140008147021e32642d3817b0df2181c8a0915301e6100a087c0010a9a33fc27f8051188201142bf859d2466340c209810f0992453c7c18c78821f014487a8c40804302045e340018a9a33fc01091fb18f2000402891c3188100060108cef0a9a041401684ff00a231042bf8c990b4e05ec9ff86f90c0e043c00081971dca1e14194932c8043041427f854d0afe1d943c180211932169c0bd86f9032d00866778021170215fc3b587e123f2340c3b3878d00a231040a280e3084a06e2010c57f0ed61f848fc87650f061d9c3c6818500aa0354067850719322f1c264859d004234042688cfa830b340c212854d19fe06140288c410afe065c64c814501d606e67038afd040a333465a82e70371100e2648c22830301448318c4080a301442a6818088030c049eb407780ee078c1fe83c319d90936233907880a315fc2ce85a50b46340467e8cff026a13540288cf9081e4f0c63c84b50016467c220844523322e02028c59d1a02169467e84d50b4633fc0288c05228e31e42018b81030a2d5a028c24d0796167408d8051276e46943688e7c80a303ac0a585a3178e137412680eb029610540f183cb009210742d18cff0b4a33f42ce8d0101f22ca42018b810056033c02884131a0616bc27184210b8a47c40148e010d5206c42e4862b1db61002201c45b233109362ce8d010b4a33f426a81350afe33ec2058b07178e12d4283846b00164e4c3f74181993213b42cc818119fa33e42b68402830300c42768c99026205fc01e8cff0afe166467e840f049a2f1c068819b032e1fcc7728c050f061e1426b81e303023b5c67d8b811dce012420b80e7014a379463c8cef064a4542126c4ed0b3233f464c857f23fa11fc63c824d277e2e0426484d7225a33ec42284170ce6120c8c0903122b513b664c85a7014a166429c440399fe161c0528c79047e33ec20584d7277d0d160528c78849b33fc09f858702fe03540cb8783030233e43b287810eda47ec60280f7188203d47769155099233ec11fc4771f4108f667f858702fe250a0c0c40f201d02960bf8cff014a0604105823d0b0634048ae91fd18822f1c068823f1ba63014078907a847f082c67f823d0b0634048ae8c41026247f45e38423014a05540bf886901a233fc1988aa1032a01e44a5878301ce150c76480a3170108f60c0817f126e02941058155047a30148b1925f1286148419886a90d620c846788cff0e1e252c37e84ff12921b7c41b8d570a1e250407c8869031e16644cc849916ca21f455d894c847b05fc10589430b32340409b8105014a06040bf8cff047a4cf4620854b0212137c3b28cfb0f06100c5e3847b26f908f6264854b1f063102105c20b188233fc67e8587027e0604052817f031e21a44a185a723fa2f1c06881970f061e1c7648765021230140a69163102a32d482a8d0311aa039c5c088ed2735082e67f8cfd0b0e02940bf818f128623842d34181814a0b846e984c30302064606a80d10a322e020c0c181099202941708dd3180a04dc016817f032a1e043c3876d105231042768cfb0a2606440f1820b231e340a0c8cb5501490606052815505c2374c602813702fe4cf46208181074633c41748cb504060644068800f178d0606052815505c2374c6028cf7030244ec18b8ccd047a03342118c76847b301409b817f0323065409ec13d0f050606602817f1efd04f63b2909c814b063c53e818f02fe33bc79c818107820d9c170838d027a056449d82d1068a1f1c42988610e16)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x202042c00d13ea0dfc9ac8a430026250c1cd8e61204a42fc4e58a41147a07340628b48801b4d645218013128626cc1bd800d148a0e6c81290bf148228f406286531dd22d2415082a303924c544e5400da6b2290c4a189b306f6004c0798a41001a272c05d89e116da0214427943f142d02ee00982a3041e4d64521894306f604940d9886b0f3a1e5c34a89f51aae0e5470f408580260a8c107894306f61abc5b6879d109e06cc3fb86471fd635da006cf5d12864d644d98a170f124824009894326b2290c7ff89e116da213c3f28e2d013e21443bf87f7109a1abc1cc826d0caa0dec31886f5115a22a44578e3d02b227d45e7818d0d7e0b3c0c7813711c60414083910703321e043c187570f9202ec2b584c909663944006892b09b62cc2006c61b0c3216b4042800c81e7004c9ac8a430caa250c4d9837b067e18c437a88af0d56421c5bd8703071a0314427884d10a21f943fb87cd0efe04744e58fff13c23d7450b809f1c5a482458d8e3d02b22f3c0c6813711c606643c087910f920e5c2b582cf09962b8a040c26913c1004e0528a45147e250c0098081140e03cc4e58dab00063d62040c6691ac244541be802e802728fc0528a4513ea250c00989b3010219a4457810f139603cc503839b1ac2445473c905123b63fec017804b0492395c8db8add1c722b9c04f8a16821f36ac4b18f59005e012c1998f4881e728fc0528a4513ea250c00989b3010209b407985dd021e0a840138ead0a2d043e0528a45147e19a48c240f3947e029452289f51286004c4d980810c2a1f144078f03147a3ab401392d0802728fc0528a450cd2250c32182c50d2627d49098a0700260b4c77f8da9071a272c07987c508a20dcc1b58a43260e2782079c5dd101e3c0c2f68a3c802702945228a3f1b06290c3668a3d0cd2190c16286930bba27d44a18a0706e62e7400989ca814b28fc052810f01e5056e36581c31e621474a0f410f8c861e4c518810f1bc228941628f0b13ea28f45ce87ed1395043e503894326b2290c1b987930c860b147858b9d13960e4c1098a3d0cb628c44fa8615039a1f143e3880f10c20d3c3fd40f3814a28fc52080f31666281a079ca41128609a44f0802f0d5a443452180c506f21c144238d5702d2043a052ca3f01e6029208ec9b312860dec355811d16b902964d9894302b6290c1bd8a410d562d744238d57014a043e08789ca814b029450381698c7a2de20adc0a5221a281a079d359147e26cc521863912860dec07980c50886250c77c803714ba0f440d9863b142d04f625d86f2824b0df416a8a62823b211c6ab810f9c9a27d2079c5611366250c0408037281606cc4fa89cb0d7e083c1ca86630e4221743cd824114ba285a052c0f30ac202944a189b306de084419f8715006e06cc4fa8173243e1f143e3879b10c209047338a171f7228f2079c9b326b2290c4a1836f13ea487c3e3885320d603167ae8788814b2ccc520409d93ea05cc8f58a4481030dd41bd89e11336290a03dc14501ee049416c830680e30ee488d895280db05a47764051a652042a010c8f10cd61f72000c0211932000402893a1180901460108c99000201ec67e810f18820144678806d1702060c4a184dd01020b841728cef261a36d41d580cd01ba2f1c03e8071199a069c54691268103041449b854b1afa140c4a4406d80a233c40108c9900023fb403d810f1882038c79b8cef077201b418a8ccd1f7e02040ec86f307320e74a17818702da1452040c0211932000479b8cef021e31040288cf100da0c5466682e50772038c0828081156a0c34147893722f205b463c4081804232640008f3719de043c620807b00a233c40368315199a0ee43aa8dfb1dee0e641ce828f0dde50bc0c3816d19fe31e422b919880db03c408e8baf0edd01460108c99021e310407880011fda0ec41d38cef19ee509414587750ede1ef43b288d3196a014403682590042326400083b1074e043ca12807b19fa31040788cef19ee0a2c3ba87bd11a632d40828e57170202745e3809108fe11ec0408d0109ee155426a8940813b008464c810f188203c46778cf705161dcc3ae807d019e01c44988ccd04da1d52040c021193200041d8810f074e509472b807b19fa310404891fd08f6340427b84d513e501460108051193101ee0108c9902a60142010c07b18f2008467e808121523102040c02119fa029425c8c05013a2e0406a8081016f04f45d340a580f60d1204ec07b18f2029403d90df18f1020603d8c79004233f40bf84b9055501ee0c88001018a05fc4a1802119fa108c0108cfd00f6056406284bb19f205fc67f809d178e020400080f3225231044d080b708ce1df43a98d6722e61f745c040f3818a33fc2c18d01004233f40bf809d178e02042e784c909d21dec62040c5804233f425c807a813b01ec0108cfd02b200042118f3b161e12e429d407ba6ea3012010c09d0df20654602820b18f203cc0108cff0b0e450a010c20b18f2031404e84030042056c3418ed508422522010c20b18f2065460280f3004203142018cf9081e3bac26490f5082a310403d808109ae2f1c58f8cfa8043008475e4195813a065463c853101490656000823d013a1be40108cf10806173c00084e309da06545c044eda12e095400e8c9a89c7031420189490042063c6ac44dd84c250220cac159031e) (ReplayFast.packedGroup 6 0x16742d18421074e1c4212ec9050069011601a805f00ba068401a8049008a16742d285a309ee23044538519082900d61a3886900be017400c801704ba0464446834f113600d41c48516806b21a41b580a5116e0e3402f805d00c2018c46085190d5e18c401a8889073a2324816889284bb0dd412e80a5267619342af81e484bb0d1c44d886906ea0e1446083730a3221a45af825d1a5d0dd6434805d002e36dc477886900ba005c6db8c7f06ea0e1c1b38049008a150425c88c1080613dc4538e35014a22dc02f805d0092010c0308063002612bc0f28ecd26ba2322201c0a50b2a3a1c0f2437590d2017400b8db716bd0d1e052886900be017400c801700c222dc1cc888906ea046492b837d1b6e220c165834686eb21a402e8017069e0dfc28b434f90d220c45b8825d88be44ba052c25d014a0d3c02f805d0092011403080630b4a124c2ce84f7114e23249e9845684bb2414052c0a508060dd42a08537014a100c1ba843304b9100e02480430cd610e4243437586ea152c28e8403088613a44348019002e058444f8555117234841bd8353110515560528da086eb100c9e9854b014a0dd22a5c05d00c602947ae84a88a3b029402e808c814b110c29880a5092615b428e854b009223e444f88a726d222ca2a5c8690032110c00b81610ac2100c274889f117234841bd8379110609a4446451d814a127412e43dd8da63f1a12ec86909d2152444e40a5869e13a4434804b014a151c2a4890d091a23fc2be40a590d2012c201825d014a012447c8561069e19f445983dd0d76196c2be84ad09fe23f2052c4030cfa029212ec4410886100c274804910d2012c47c85610032005c0b0825d1166378435d865b1f96220a201c34f0805110e1a7805f00ba018403188c909d2224c221851990d21524743889c888713a443480430886220c1bd906d108e355c55e8e4d113646ec444444389d221a411684431112393442c87371ffa223428c9257120622e228cc88d1d76220a229c62b17b90d3e28c8453069e21a402f805d0342012a28cc6691e322fcc8c344538ae20d3e88a88690a32124c729838d242e13a444f88b911360d3c3558889093a114c44e4519a5622edc90b92210092010c4538013116622e42818d13132a227a28bcdb711dd1456299911889db177497a44e9a6b22302271c5510a79137632a90f0899f30f467084d719c512ce2b28de916ed115e02480451a924d3c6a24451899a133a221c219056e19b479a442180ba018c579864b09551056024804515f1100e02f805d00c2018c464406b8bbe01aa1eec8b7091a22721bac50f176d0dbe7268934869f19a4910804300c20af41ce8f7c868b3d1c383430f8aee1b3c28986a90fae1dc217dc6c321a10ac66b884390aea19ac31e862d15ae23ec1fa8e3b28690aae080941502c10a3e7828a5085171b346e042759bda2eca12cc86f0e09090632f86c3039a20b480383e30f421a8a11ec6c30cbe0e3c10982d30b86202c4088d690e6e1cec3da881b21b609ec709831901a607cc1588ee120f1082e327907483870dcc4378966833308441b890990685065617f86a883234984354418d86e225c20bfc385201a3f4c7b783311ac505ce1bd8b0882db15c429c41378cd23732093c8a30379047632b846e821f18dc33086f50a86159c7ab884f108e1f943f48d571b1a11bc72a87190eb209d434e8816820f4f8485986ea81e713dc9b284be818b19e478f409da51e4b52040c5130b3d004e4fa800d0ac2004c4a18081148200bc001809d148a085496c8a0710ba0b547ff880f13964b7451e90090afa10e433880c51b0638845218a170f123492062c11d1b4e290a04ec943001a02040178a4113ea004c04e8a071f9e3ffc7e389b313961b342d58a3c813b250c0068081000602744e58677073a03140798a431e96360c50b89b30a5e4cfa079c943001a27d45208561002618c435583730e06213c42692fd0aee15e451e8a250d9a225c5428a16818b02744e589f505a600344a180811482004c33e80c5148618c435583731f36056437040c5873a250c7a58d83142e14bc6c389b2813b27d4169894301022904009838f013a290c7a58d83142e049c4d9409d8c621aac1b992730e0502064fa800d00264d645218631013a36ac04089cb140e239c4f09015017715dc2cf409da6b2290c4fa800d0ac2004c4a18a450caa1afc38c88591ad21cdc5b689e1013a281c0b98373243e514454189b2813b4d644fa8a450d7e250c52180130caa00342b0871910b21cdc5b689e110ba1fdc3d186311ffe0df48e3812513960bec1ca86c9147a20744d9821d07b9020636380130c621bec4a188af07363b4c4f0808110161cdc7c985410f12422c2cf8da50d5102061cd8ead147a358433a8a251b56272c00688e50aee28c2006c01312864d64521800d140e0dcc04089cb13ea18543e38853018a4fa2040c94326b2290c0068a0706e6004c04089b3013a291432a930313e902769ac8a430026250c6d58fd5073a42fc52089f50d9e28f4062830f14610206541894326b2290c0068a0706e6004c4f086af01020e7404e408193c24d6452186af128600345038373002627d404e8dab12f642fc52081c91f1a28f2006c00d06fe02044e58085873221dc86a839e8103004c9ac8a43010a291400689f51286393442c873716da)) (q (ReplayFast.packedGroup 6 0x2f0211ecd5b209a25242a185fb0712004a0adc561008e25344bb89450d763a5c0ad885b0f9a29744a486ab20a61504436415b92ee25142b08047129a3a5c42d87b1048224dc1bb823d126619ac336893f126a24e41a687ed1292056c4a0424186ce25dc4a282410c5219b449a834306e24cac49943438c52011c4a6893b24c239641b1893902ba402c2ee8442848310cc120893306e2498437186a88483011c7108ebb285d08f61b683771276127c499421f8c86243c72e401b9d0e057c00d82aa839f0b4c1a14047847a15e49ac894b056209043418947008e24ec0e789370bc60d9c1b88933086610943428e870aa646e422f821f0bea15aa2f1c1cf126e24e4023893b05a64d644a585e312921aac32f89410562177449f86f50d362514859865d07d640ec693884d070a2d74499469b8d06251c4bb8240839f011c49d89390bc6252432f89410562177449f935912964dc441f8839101e073c425838d1d5a2512023c9390d06251c33485e31292197c4a082410562177449f93591296442402392130d9a24dc499894506460ddc56c468392720ac42ee893f0cbe250434188251c2a212c4a2866f0d9a4d644a585e312921aac31888230e6e1c0c1b3931d0a821adc3e686dd0642167c1209371126e36a48f08fdf2446176a341c93f26b2252ca2e82b08bc7090411e85710aa610cc24c8efb0b91090611e893d0bc608f449f82b10bba09044a4857100264dec2f78944856308f41588ee3127a197c4a0824112921bac2cf8499128d09062b0935912961aac120465f8aee08f22f1c57712810ac611e82b11dc624f226cc54d00250ac69ac894b0d8e252435586cf12821584120c5711616004a11ecfb5128a08f4120894105621b1c72281071cd224fa158c241128208f47da894509b2251c2f1893f07d60ac46a28ded2595178e9ac894b09b2251c246893d0c6e25247da894504822504360823d1b3e3d0c00985410a0635245a584b70bba4b2a26cc9490482250411e8fb5128a167c2ef8d491a9e140c0098d9f056325044a2893f216639a2120cfb5128a4d644a5828d156e3d6c4a389350c6224e428d8369129108f67da9359047a25041468ab71eb64af418785e2847b3ed49ac865f128e19a490b8e5312920e347ac82b1222a24d449d8213128a24e40e6894b0d56132437a8f5d15fe119c21c824109b208f232fc65f002613242cf93c50a9a3a740b6892d09860e6c7dd8b288cbf19f47da93590ac624fc7ac8e450bc63d0a158c939059e0b4c49b90211275005e00b82b08557005c1554127802e049a0adc01702b5193600b88b0835f005c0d74071802e01c210dc017043518ee00b8a668c37005c8394619802e1c320bac01702e9181e00b922e8bef005c2fb45fd802e514a2e7c0171a15172600b89608b5b005c2fe4595802e4c620dec017037915ce00b90e28ad7005c5f24039802e00e22afc0171cfd123e00b848e87ef005c1fb4555802e37622a5c0171de9147600b88fa8a33005c5eb4517802e246a274c01711a9138e00b8e948957005c71e4499802e38a210bc017042d121e00b8d8a88bf005c71c4457802e38da221c01718e9108600b8498882b005c7074065802e0192201c0171c010f6600b8df6874f005c8ac41db802e076a1c4c0171b890e1e00b8dbc869f005c7444347802e36ba15cc0170571097600b8d8883cb005c6c040a5802e357203cc01719d5018e00b8cda80c3005c6f24029802e00a202fc01700f1017600b88da808f0df402340499e32000c7294047808e0b5495b80170cd21234320869307363ab48288e7921660f6447d4047804e394c00b82c9008e0ccc0ba404785aa0c1c1dd859d274d006600c921b13f9010e35586310e02213c3fb80358ca6177c33f40198c6215e41468e45264a3d0c7da89f31ca227ec2a089f70d563ea4380934f109e203c3914017808e00d400c801700863a640b04043808e010c01a80a500ba018c93684ab0866138a023c0430aa200d2021c0a5006a07942ab80a503ca00d43258713014a00d40f28019002e05846c7403584ba01242b8825d009215b40308889006a011c02188b500bd018601a804700860a54150804904ba15c42b6805e8093097401a80a500ba0124021806300c222249ea83871b3234aa030c05d00c6097405280611b3e12aa030c8c100c20d3c12e8035008e010c2a78f6510fe0a8402f406190d215247ae889c80bf017c030805d00c6232445386bd068e2304318825d09ba367c9e9438780be018402e8063069e232445386bd068e230431880350092011c02193d5052a366415093d309b90dd68758f4c869f097401a80a500ba018c8bf89550955097612e8347814a22da12ec0a500ba018c257825d068e00d4434805f008e006400b804300c2058446088c911361464318865506e6235c60c929f11110d1e024804313290976052805d00c612bc0248043132a017403180a5095e09741b380a510d2017c02e804300c2018c1bf88b70026230446488830caa151c0b98c1911120a84062425d814a017403184af120a21a40228035014a017c02e80490032010c03081191f823eec7ff82cb23ea4ed41de4045960a3eda01ac0a5008a07947ae80a5008a017403184af006a006400b816106b6079423e86471ba9011602e8063014a367c74884aa806b029401a804504ba) (ReplayFast.packedGroup 6 0x69682d822d010e30041238257197a455c89691e904da0adc1428d3327a2336469381a523fe1d2c0e842f381b203446788bcd2302456c3278455048e455c140912c83ff34240fb85b11a6503be6998ef7034e07fc07790d718ae0bcc3548d1b212646742dd8d2d069e349a179cef705e50f161988915060907961e2840907a5007e2a9864707c24484771842f08ca12340738db7084a45d400f86090a4e48e408b84c0815b08040f2402188b610740738021015a23c21a7d1552186135c1f741ad879617142d7919d0b9a06b46ca862c841308241a745d991c23c922dac81b126913e60ac93248037006c35442ab82be0aaa27ac5f110f111f636485f10dd90b9e29086c9203e13d2084cf3f00c638d202bc47308fa2372002c03d03de0b9c3a8810900ae1d9c00293b289eb3bbc290854d06763dd4261404d81e6013426144e7856e08649644191832225b2269c49709c5110e3558503088512b68948ff10985110e2b18f9c8287143c2b68d9f1c6a153407984c302863bc21ecd44f1bd10e264b4893486df057c1ec434793b208544eb431da13e3a9215ac6790569086e18e821b068d0c7633890368547038482341c78c0e4e220dfc37b16b9056e35686b325dd051ea158c9701ae2d9a09ed3591296025c4238d57008e25340df82a30bba06c427f8147128a011c4a6813d128e19549ac894b02b624cc31c8097108e364c6ab884d0f9a213c3fb89390d7e4b4c8888e7712760e347ff893715c6252436481d52482071c2b085b50b6e188c25b85368547011c4a6813d128e19549ac894b02b624cc31c90eb012d06c60a38945036217bc0a3894503621b2437541b1a6b2252c023894d027a251c04b88471aae252496c8561036225042b2887d08723cfc00941b1808e253409e894726b2252c04b88471aae2524279838d25b215843598147128a19540ad89330c7221343d8884f0fee1b440d88935127250bc7e38223126e2984167832303920c7408d84f88363051c4a2856126b2252c023894d027a251c0ad8933012e213c3fb82a31aee1774820893f0ace0d2c0098f451279051e023894d027a251c9ac894b012e211c6ab884d1c8e051c4a486ab25fa24e20a3c1b10a2606c43658047129a4d644a58097108e355c74b8561109e203c27a84f90d520f8c5cb8147104e4a020d8d3591296250404b8047129a211c6ab8e970aca004c6cf887c827b011c4a6813d126a4d644a58097108e355c0d843438aca09066cf8012843f17c43648fa6827b24e49ac894b008e253409e815b0cda30b44998097108e364c6ab86bf25a6201438c893b071a19841118fff057a46ec49f8e6d08fe511a09ec13d128a4d644a58097108e355c023894d0ac2087c49f86610ace15a4009894102d625243598e1d071a50bc117d1bb14fe12aa10fc047129a4bec24989410aca004a09ec047043e4d644a5894d012e211c6ab80131d2e15944a08567127e124424b861b027a088ca17413d808e25349ac894b012e211c6ab821f1d2e18f409e421f857a16a49ac894b02b624cc31c8097108e355c42787e5008e253424e893d1d2e391c0008561071a124c49f85d908560834117844f1d66150479d853682b74d644a58097108e355c023894d12720dbc9ac894b1272011c4a68097108e355c10f893b072244444a38643285e056c10c813d02d62504249934c843f4d644a58097108e355c023894d06fe24e472680851269056e9ac894b008e253404b88471aae056c0dfc9350363393449c415ba6b2252c023894d012e211c6ab89391c9e20144a3838d165904f60098047129a159c7a0893e812f056c7ae8097002604f44a38047129a056c4328867127a3fdc7ab854312921abc269893706ce0cd40d8894126e61dc493080f7202e23a20d8c565048104f604b8013036224f431b8ff71eae150c38389490d5e0d9c2fd8ef9126e0cd409e91968363056c7ae4097837e251c31e815b1eba38d479f854d068624f4916862b0c4e025c4a482ab1ab60d9c10f893306ee0dc449b893b16f2018c0e085b5036217b496f43438aaa36820dfc67d02b606fc29093c5033e14847ae8d9f0a9a3a8c25f41bf82b62524355931d0a8206fc4a285df008e25346cf893f1c66250428784c301ee03ca0dfc631008e25344a486ab0e060d9c98e85410d66056c7ae85390a6e367c11e893f0d4e1b44a17894100c63de42b481bf126a13741518932847b48b429c85370d52025c155415b8df6011c4a6856102b6251c318823d0a9a15b44a08dc710ba1fa43fb8343127a15bc49f888b24ca2ab41f185dd128a3e8c9f38367127a011ca17881900f21a9c0ae815f1ef224d435089330a1606fc1ed80288687056c4a38e91047b011c4a68561002608f44a486ab0d664b647fb8aa710b624f42a0860a847b004c023894d0caa18c42b0886510ce08f44a08de910ba1fdc12090ef127909066f4885d0fee1af432a854320de2a5418d84ad01b204fc0fa84131d0908f600985131ed624f48878f570d5e24da0adc15b127a08f41b3824112921aac7fb8f5500261504249856d127e250431e8047129a24e4a178b7900f224d43f689450cce41846ea83db0a39090631e8047129a00dc2fd940b1df21e4c3aa893507be24e424489411e22198c273894510ba1fb40e687a3127e337c6cf84971a462d1c02e83ad041a))) (q (q (ReplayFast.packedGroup 6 0x30540638c57008a3e42003c02b018e00c46968c5701a2349c26b8467179a002c60a80b9000d00b6016904f0daa02da068c46700562f3402c857f006234b40638c5700163054078841708ee34c4a1e8581018234bc3b9875d231209545c740b980b200c4696800b182a031c62b850101423e42015c0590afe00c4696802b080e102c1a78090805700c46968059005634c407085851946031ca1e8c5700163054078812f005a00f405c846708f6349c068873d1a3e028c39a876d0181034601880c7005650f46968c570016305407887df0eee030205cc00b182a031c62b91c121123204a028f9081471074051407f818e315c0058c1501e204bc050810a8057016403f802b1a4d028e0f181ff02a2017a015c0311a5a031c62b857f08fe42245878b8f083a00aa03fc059001630540638c5700fe3e4403f84850afe00c469680c718ae002c60a80f1025e13246d18d1f02161d9c3ea80e1082e46940dc84a880ff002c02291fd0b3a105c03f4059818e028c02c8031287a02e400584d91f6d02e62ce8012814701640188d2d018e315c0058c1501e212d4050c0311a5a031c62b800b182a03c4097840f0826102c68f8d331a4e01143038d09014204843b787650b623c5c23140a1818e315c18a81ad19b1016605180311a5a031c62b800b182a03c4097803d099250f426b8d2702161d9c02c8b37014101660638c5700163054078812f02161dac3f080311a5a135c69380590a1a02e46519139064a34241da80d48173031c62b800b03363052018c0c718ae002c60a80f1006215fc05c8ca301a2450401880b9001615347db40d58002079c0fa81ed19b234cc0bd8cbc8173169401840b7805a44dc741802f0ece4682018c0b7194600c400581a519024dd460a40b7884600c403f800b182a031c62b815301d64cdc02e8d09084603ac0a9805f006201fc0638c570016305407893370daa02dc66c8e9b062a3c5c8c582051a6502de36a8d0900be002c60a81f9187632f203fcc810016305415b816e8063002c03f80310992028e0058c15018e3e4462b4031801601fc9ac803080ff4ebc022403180624ec465181a5018e315c00580b7182901b60c2810a806300c414980311286437c5c78d31018e315c0058c1501e204bc036807f1a4e158c08587630eae46245e685531e3501fe65180c718ae002c8f18c1480db328c0638c570016305407884df22d62ea2018cd31018e315c69780311a4e137c4a189970a8601b2018cd2f001600c483e8ca28063108c0a990af01d6017c56d937d17ea11e40e985f703aa41fa015c4250055002e005814b1e92002c9da8031018e16942a6855b287a34bc0d88a390a9201b67ae8a148063002c0a5806d006209fc25f40318a1e00c2036c4bb097a031c036807d9aea03ca036d3b5001500c69d0800b804a00340368d2d029e12ec68f80e7001610442048d3309ca349a005c06d1a5a053c0128ca301ce108c02f81e30976347c018800d04be031c62b8131007a1d0c02d875b0fb2002c22081e507a6349c1e1916c801701b46968ca30846003412f802500164604a2087dd179a0934640406d9946002c0368d1f097a34bc2c3801280db328c006825f004a0f440368cf101ca01f403f8d09029a13a469981f103d632f42008cd880ff009407281f703de07a46998cbd19b209440d38287263501b665180d900fa07cc0368d0880fb009400580c718ae328c098803d166e1dcc00985871a5e437c640825501ea105c8aa8d2680db07d40f681e7197a336418080ef1ef500960128b5f02790096012853100190096651800b1a5e2314012800d0976347c6518d2f171e111446280c718ae01b464080f500fe1d343a7406d994603540638c57026247f45e68df50145002e006854d00162e3c46285991a5e328c068857f0ac2031c62b81311a5a01f48fe8c8100da36ec26484d7088a349c050c23f1a3d01f60638c57194604c45938b25179a3f4403e81970f021e0c3ab8ec90172028c050842b0cca111c107861f1d5211b420584d70fe5002e6978ca301a215fc00680c718ae04c42cc8d2d023e01b464080892882468c2208d1f233e103c00584b4823f00342cc8d2d018e315c26484d71a4e11dc20b8eb107f900966968587128500366518d3107960034140850f19460a040638c570262047c179802501f246948c18c8124062f34233818085e70a0408f84b90976347c28f814f023248b48d29183179a119c20182f3240604f2201cd2f171e2314847411f850212e469784bb1a3e147c65180d1029e34c40638c571a4e137c0368c81223a047ca208ef305e7022420182f2823f34bc0638c57194604c45c788c51776111408f42f381ce0f1402f4281a78a00320d2c0d505e62e3a068c0d901aa03441408cf1171e2f3424581a4818f03dc06383e1808a04f2140c0d901aa03446788b8f179a4604896845508c20a021e5c5830b0a34bc25c8d2c869f11ec69342b784aa5012063c0c701d62dca063c2b7018e168c9aa40c7818e05142ce8f48856f470c64041ff9a1207bc0ff8cbc818f031c09e425f81aa03445c788711799031e07b825f02c500ae09a84d71a3e34cc206802b007a0adc67888d122661f443ec87db07de1cf42dd85bd0bca119c66c805b018e033c5e642b7881a00ac06b81f50e7e1f4c46841d1982a15fc2d18b452299) (ReplayFast.packedGroup 6 0x2c041bc8ae0816f343460b82e513ad028e569837913f902861da80e900a64e9c1d98fdb01160bf4005403b87660eb47ff8fc105aa334430c803a812b0acc4be898506e2254203dc97d12d60db44c2407787be16b4965405780ae0dcc539405794e20dec57b4055987e34ea002c0050296014c81c402d82060252011c1fb076a0eb475693591b5a4b341598d28800b02dc1d983b5075a030c01188cb224a00b40058d0d281a316c04a827d228a0a1405c836105662f4c65f91b7172201dc91a80cf000900b68e180a08047008c15982bd018602dc02983b301d20ed41d681a11cae051403d808b005a1b547478ead0ce6002c686931b00aa0b9403b85cb00ae0642045c3b31b4d00b601182b3076600b4068807e805b01ec0298e5700460acc15e83ad1d1e3ab401687ff011501ee0748053034205149d680230566030c1d983b5075a1bcc0608da700f60c1c01686a70ffe3eac045c057130d01ee1d983b5075a279c694808b01722b72011c0530146030c1da83ad1a1a0ecc00380c3016e0ecc1da83ad004601ec17289d8804702dc17281390192030c1d682d301b203d407f81c90eaa451465f8023034607bc7eb8c5b01e21d9c3b4878d0f7a06d4197822d042a253a07fc2e50272337c02a81e92386320c47b87690f7a0cbc10a89ea81eb3ab46d68055252e418a078c2e5054223dc8088e930bf20dcc3e282c520962bba06cc0c307660ed41d6807a8193030c1d983b5075a032406c802d071201ee5b1807b00a9036602980a39fda028a068c3b3076a465c28b8d7c8193030c1da83ad1a19030e1d980e9076a0eb406480d101b2001c07891c31fae007407f80c306be334c63e8bc9068209dc4e140f1875a0ed41d980c901a2036407840d58d8e035475f40f199aa312a077d359141d03668a28dad224a3ab41c040d18766001c159826d07660ed41d680d1060e3f6c35387f91f560364559880124cd034615980c9016e0ed406882e9197202e49058cd300460c5c7eb8c4a81ab145c37640d185660ecc1da83ad01aa1c5406889a7224a399490591b7197208e45c340d587660acc4f58fe501a74d6469440c9816e0ecc1da83ad06260324159802d05ca034c06a88cb224a399490591b7134e30dc11c8b5281ab0ed41d980c900a603547ac8dab1b521a9c18380e1805e04f206ac0c9056600b405b82e501a20ed41d9830701a60c4c06a91b716a6060c93340d987222cd452c40d5876a0ecc05b802d05ca034406480d3062603541a08c2881ab1fe41598a0f100224ea069d1c320c601ec7328f5301a327641c889ea819302dc06482e500590326188831307660ed41d680c911964494569914513d641448e18c3c81930ecc1da83ad01a20e3c7d68ead137e36b406440d187660ed41d689d916c6032603d93ee816f02dc063c05301d22dca05cc7550566449a05bc3ad182e2f8c1da8c6681470ecc6c18e8d0075015602a8c5a80a706740ed8053016e067408c80a3004602e40d740c19a1a34dc36c8d3c81730f7c8cd85b6816f028c0d7851f0159028e1d9855b00a606741d682bf01462ca408c80fb06be01fa051c2bf0766156c02980e9075a01fc05685a1014646dc88940ad8a9a130a051cb45027902861af82dd1fad022e1718c1080ff34a400340779722060c60b406d861a2d840e282ca80a7153402940599552429c485837313d9014e02c8053097d01661da83b301d2147c2d0859b015a1a6411e4053833a014c20e825c80ab0c5466f405381d2067410483b30ab60ed41d68053097a12ec1ef81af19a20b5407b805900aa41948db8e8680b30ecc1d681af19a203a40ce9207076a1bcc9338d0d1a6e316c66f8d3d27f21b644c1405793122a6c4ae40558de6002c3ff83ed031234643998d4680a70ecc5b083df035d01462a692e4807b14a401e404583ae26ea01ec6010de500b61d9800680572a8c09e40158bba1d22003c00700160694651400b800e00c40058015179a033c0698b8f19e200ac2ce802d025a1302016c4730d12015a015c007002a2f340698cf1019e2e3c02a80311a5a031c62b800b182a03c40978d31287a03043bb87e1005634bc9cf8251076a3c5c045402b8b02141a00ad0d5000e2e3c06b8cf100aa00c4696800b018e315c60a80f1005650f40e883b51a12014c0978e571ae6024479d83ad14ca47b42408d1d22fe13dc8ec8123147628d43258015264e28e2015c47f0b3a395c048400780562f3402c857f006234b40638c5700163054078812f000e0144693802d1a6250f42c285810182328c697876f0ee61ddc07582530eca1f840458b8f00fe142485b8329261a3422016c0c718ae002c60a80f1025e00b4651804500d900b602c857f000e01446938417006234b40638c5700163054078812f007a03ac53b84a90c82110401684c90a023e841fe88450906347c1e1866700ee33b41e9862d00be1f640a8876b1a1204340f981f705c23c5c6788d33048a47ca016c0c718ae002c60a8f9100b215fc0288d2714ee03ac0188d2d018e315c0058c1501e204bc01e80a1005a4c3468481f303ee33c43488d3280a3001c0158bcd00b215fc0188d2d018e315c0058c1501e204bc01e840b09ae244c698802d016e03ac0518d1f00a24a0c22090c101921f4c17087f1005e1b542844051818e315c0058c1501e204bc02840b78016)) (q (ReplayFast.packedGroup 6 0x6163158229044e157a0c0c2d51e0e0f120bdcf07011505d636588790a264e5c3d784c482df03544fd41518a261b2c9d489068293151409e41398a8e04f208fd2f90237152409e401d82a20072071c37b02790376001813c810f03fc379401d803a021c9d5919902361082043c01d16520ec413f8b44803b021c08d83b1003a3cda06dc29501b60a5a00ec0e304fe1084055801d023205ba043c08726b20ec41d58005023e04e4694826117961d544b4814901ba3032043c14901ba046c19e83b1010e4d641d58005000e05d483482fc82eb34a44b4826116721d54913822b165d052608d833d0762021c9ac83ab000a017c0a481750272051459c9069244e08ac42441759ed23b620a4c3b1000a098409c8145a6b20bf208dc14526b2046a0a2c3b1000e2ca40fe8fed040601bc1d883ab028a41640a482fd1aa6165c3874145800a46dc8cc917921aa157410e821902e9046e19c81fd00de0ec41d58005028a444c08d9135000e05d66068968828b0cf41d8905905fa001a09cc3b1000d046e1d883ab000a080c7f681fd283226340038e031a51021e0a283ab000a021c111814d067a046c09c8294829b01bc5a040879ec200141d5814d261a3fb406e9345010e0a540ee8dfd0d924a620a6c00516522f2c00381499a5215445a2411b800a0eac5e5935901ba046c0a28d0f044601fa0a2c0051796052208dc33d000a2f2c9ac813900fd021e1d58005067a5064027813901ba017c0438f6123820fc40ee408784fe0cf40a48219056605141d5887701ba068402f8529010e098459c811b052d021e043908901b6215c1f892ea828b2dc45ad81451ef61b9c25f801d234505269ac8e6500fd05167ba8b70827300141d5912503b207741118e6528ae470406e83f100bd04ce4f189bf13d6402c4eb413198c2339418a8d16825f0de4003412d9cbe3f2208fcdd31ef603ec1af411b9b662f6c7d14113827a009603082c701fa044c01280051581044e16482c5248e36dc21a802500c247dc00580050a76193402540fd829e1462030c025058a0b1c164800b000a0184025868f093a128c904868900ca03f42ca81130222046c163800500160184025802500ca0b14347849d24121a2407e811302220df496a8c7e81fb00141848833075e055c07e85350139046e1dd892916b5044e002800b00c2012c01284a30592165416380650d12127416292090d1e4734089811b1252375496a83570045046e0028b5b0ae60e94957838a80c3009400285a71c96004a012c2bd023e14cc08d8025000a0b143cc868f0d124a3c030411f8236009400288ee82370b148fb826280c31a244d14025804a0b1415e812d0972153400991ef16b201842ab811a804b0014005811f025a0b1417e8061273e009403f83a5095504b603082bd058a153400984b9273e47bc08d811702e9048e0138e5282370014005811f058a0edc36b8b5f206632241d78ba480c3153400980f9058e0b24347868923e2046c030841d082e14cc88c83cf0abe14747b0411b800a12e4347868901f2046c1dd81218a66027208dc0050016047c347868902360d6c96a411f8a9a012a08dc5151c950436025813c8217002c1df4103a6d6294a07fc4a50946017207ac0f50a42150425284a30c7a452c03084c281eb17ec7af40f18a9a0edc00940e98dc6191c5b740d9842210da06ac39105a61afc34b40d19f72007a067c6c9003503262a78e9c818f10cc2e485271ed5030e36386ea8183176c91185d4816f0db4003407f871601fa050c335001602841e080230aaa126413683a12742232a050c26d066a0df42fd86f3001612641d083bf07ee4eba04accdd19ea09c45e8408b80160df46ac400b8292002a03dc66f051501ae08d83fe80b30e447f940578d5a4fda029c06306dd00ee334910a80470ee400283ba80170b24163800b001b1494293805e8017002c34886f280170b2402e860506760cd41d483af00160b1c1629359000a019428c8491083a008c262857d1a520032011cec1098a1a9c6e9835e80170b24792805d0c0a21e2002c3ad00b23ab41d9800b000a014c07483b51cae3fb402b93591302008c4c291251fca035401d893503ba400c4c1896b06ee254416289f91d1e01aa02bc05900a60ecc1da83ad00ae3f9c06a803b005d015e02b80e900a64e9c02c83b3076a0eb403d830d060e24643538b450a621cb203dc3b30016001403d405780b2014c1d680e9274e0ecc005800520a2008c02b807ba6b201b202bc3b3075a0164828800b000a0ed41868da7038a015a011c05900a60eb41da80e9034205149d383b3001600149ac802300f631ac05040598766369c045803b07660eb48928059018e002c0028053076a02541598d85228a2ca424480a19a1a02841728c16812b022c04a803b00b20ecc0058005016e030201dc3b50076052c46540c180b200144b540b786ee254204ac059000a2612045c059018e0ecc005800500a60ed41d6808b012a02da05cc9fd13da0dc44d440b785c2002c5b180a101472aa44f68393138102860748d0d18b6337c09981e906561edc3b29011274e305a045c0590766002c002807a80db27f44eb836d13d901661d9800b000a014c07483b5075a4e9c04580a100ae0acc162805900da02da050c08b01d2014c9d383b3001600141da83ad1fb6028415980b70146) (q (ReplayFast.packedGroup 6 0x288203ec8730279010e09e85471d22004a01ac043006901b61bc813c808715045448079008601b408d80e91d8501b62a0813d0a8e15240098143027a195435586311b3e03a49858a13142a3ffc2b4930113b5010e2a08655151201e435586311f4a010c09e854906f20dec07489db04d226b2021ca890caa387442d87cd0f5a21743fb863100f21aac7d2854121da01e402188010279010e35586fb201a0d1c036832315c60b3c27f878e806b010c03c86ab0c621c044238d5709e60e3496c8561109a1f3442787f70caa12ac0af815d006a01f40a1801327e650c405692fd1ffe289c4ee8a9d07f101f635586310e02211c6ab84f300fa02b471887be815b27c472689c680fb1aac3188701108e355c96c856109e60e342558e510e8a21343e686f51ffe01f42b489f11316277457184cb09aa153458e407d827a1f343d686ab13e6277c1918ae3059e0de417684ff020a02b201ac0790d5618c438088471aae4b64279813d109a1f343d6884f0fca10e401a807d1ffe0d0c4f989df06460b3c9b8837905d617740d98ee322ee16dc50a89b107a2419a03ec07d0686244203ec343139100d603c86ab0c621c044238d5725b21584279838d0956056442787f70caa050c97d803500fa177c18f407d93ee39344e64035802604f403c86ab0c621c04428877f109a1f343d6884f0fee3ffc01a89f713c62b8c1bc8585000e015c60c818b06fe08cc4da404380f21aac3188701108e355c96c84f3109a01f40b880af25f61a3402189f6815f01e41a1892680fb4b647188567124e01f40094079834e04f403c8003005e4d640da8a5480f3069c520935914aa04f42a3863100f202bc52b89fb1512393c41088590d5e1cdc4f3896720da06c2057d35914aa04f40d38a410a8e02bc4dc812d02e62742096c9fb26b2295409e81a71482151c05789b920da211c6c9884f06f63f543668a490b52194c09689e71ffe2834108936f28b6201a096cfd50d9a2924329839d26b2295409e81a71482151c05789b920da213c3fb87e506f601e431882e11eba2874819852f063620f4227844b171a0a842ee842907a214fc1c58357235616da057c079027a4d6452a8631034e290405780d98cee0e74159891d043246ac86a8795245102be4fd89d1038628347e7839b06fe3f244f390bf1c360de4524828919ad01e60d68a57027a4d6452a89fb035e279c1bc8b6d109e203c06c8a0d073642fc524807906fe3f246c28e61025a386c4e882890cea0bec5158f7708d62ee203cc1ad14ae04f44fd81af01b228341cd935914aa279c5b6884f0fee26e405786cf0af63f5403c40af93f64d6452a86f5035e279c167813d16da213435781ad14ae0364506839b217e292480385a9034e290451b859f0ac6132c26d8a2b1abe10e429b815f0aa63944057903316a103669ac8a550c62069c520867d038627447ea86770d9e28dc2b18a2b1abe10e40ac922901b106be4fd81ad14ae069c520935914aa04f42a381af27d2211c6c981b9070a0df44dc8a0d0422201c0ac8415256e28dc6af8563145506e69ac8a55027a06b452b8007035f0dec1b9908c835b04f49ac8a55034e290403792e91ae205644fd81ad13ce06bc0dac00706f60dcc0d8c9b904d228320d7c36706fa016450641ad93f64bec5248d7102b2069c9ac8a4114aa04f42a386310d5e0de465d8e49000e283497381ab06ae0dfc7a089b90c8e398c81983f3179d069e0d389e7035a4cec52a837d000e04f41bd8269137106b650681a713ce4cec52a813d06e6001c1c2819714ae19540d389e72676295450689b90a560b5a0d3d35914aa04f4170867d08e22db44238d57032e295c6cf86fe832f15c42a68197125a38d426185a720422ca20d2c25114bd068e01689f880fb068c287854d0ada01f20d1c67d0a9a3d946ba8abf10ea3bc20d0c0eb00bd066e2b88184832f143c2cf418595d638d20a5c6590549036652789e7137218c406c41118c620dd204ac185012901ae0358c4718921344622410982aa1ba49ce40f388721d12045cf59051a4c944678e3b25c2265203cc63513a2385c515406f8aca28da030c385000d014e16a8053060e0f8400283ab038e37ba029c2d500a60cc41e280f3060a16740dd810880a7014c0a580651e91014e02980610c764f142a6806500460f0403c81110d121a3c494406180c201bc0458053037a0f7425e906081e70b54079419186660cc402f40f39fda0f12037c2d507364844802802319a2446c315833300be510c28e406185aa014c045806100de064407584a5092e03b41b18a7d1de2043407983e1097a0c049f1419180c20b5403783631de2014c0c88331078a3f6c9da8f4904fe124c079419180c20b5403783631de2014c02f841d082e13dc29884be80df018430c82d50c521894030806f0322065c07583ab00be08949c4419785aa089c114805327120f040cb830b0a964f8a0cbc30115250646212869280df018403780651e920ef2037c06100de42940d0863b004506166648bbd04de2f12030c0530666232c0a583c100c204f20c0d1fd011e2c7c27b408b83020cdc7ed814b0115060619a818100a6138c379418181d6022a029c42305aa014c18381550616080c02f80eb07c105ee1ed83ce80a70b540a7817b0972060403293a3097604546f384eb030a0d8c916897f00a5) (ReplayFast.packedGroup 6 0x151c1bd8ecd1da628ba026ca030066004c0f989f1009a28bc06ac13d00c3151c1b980d4809b27c45018033002607cc0b489c7071e01344ee8139124501360b489c713e207cc02680610d5628ac24c8335202a17cc5144061940600cc00981f302720962026ca03051207ca019c171145200cc0cb8a2e806704f4019804d02e20182026ca230d7a05c499c871503e628a431889dd0d5e0de48838561053200d2019c1710e2a143c2b693c5033e00cc030804d0a8215640ad8a1280c30184514404d8ada143c0264171856e1274509415b945e07cc51586ab13e205c4484815b0732271a15bc1f305e628ac35582b7145e27c40b8815b027a0e642a48909138d0ade15b825485e705ac1798a2285ff05ac17942b793e205a4013839b138e280c2b88fb5144e38d479f815909da49520b4c39d0cee0122098c1f3204609a44d74061827a04c4030918c826307cc38a81310069018632a81f313e22b3c1b98061135d04c60f980a1145218c40988a0312ea04f2098c1f3014228a4318826d0e2a0cd416a837d024a471c4f8875501ee393442c873702d2004c9b9813d0afa1d142a382b7026240bc4d7416993e20cd49538f5f26fe289a0adc2c5145e0cfc0f989f114561aac0ad918d1f8239344d788590e6e06fc09e415b94560b1451781f313e227744c5832302d2271c7268663072a216c42c815b0f621f3439b89af234e0d349b88fe90392289c2ee86a71dfa0bfc5144169858a05a4514803503e50bfe5b6813c85fb51242138c7a85eb19bc02442f38a9a367c29080f5043e12fc2e384ad15f10bae74b88590e6e4f6c09e42e9862627fc172c56513e50b8e2ee82d6810708640414029805204542b542d7a1d63d5a165c1e10ebd0b260f08d6e858f0dcc00342c587360952160c3a500010ade1bd81ac855b084c1c986630e350aa60f09108854f009c12a4111841207dc0f581f326f62a140ec404984aa004c756872b0d4e1b3c36381c700920a2c088820903ee07ac0f9937b162a0762145c079149d04460868a33146a288c4f98a050cba00fc2ef82850a8604444e48a151b9e23a2086c503021a28a451381391f51043628186ab088604340748a18821b3e3c038c0e914350126397872b0d8e095408682550e561b1c3978005008e3fb472b804900e200ba144c373027909562a6857112bd09367c18b171f0107861cd81c726da15c40e3c013073609340e381e113521b3436389fb079a27dc09e854706f63ea44fc8049000d09360e386c70d9e01ca0f0c6a70511071e1cd824d038e394c59141c7849a0e6c0e3824d0d4e0e6c14586cd0d8e1b3c72880dd1ef244940f08139262d09361cd824d0a621b1c35380dd06bd0936572824d06fa0e6c1538f5904a90a9e72986c7268a23d48bf84ae84ab09343678e5104aa0e6c366828f851e29f212ac39b0d9a3fb41d88e7b04a90a960a2813c852f140c03c82c0851f36b4016428b851e1b1c145805301c10a2e35382890d9a1b1c14b8f7905150a5e14786c70527000c023428fa22a1a9c1448f590d9a1b1c145c1e703de07ac0eb85ab03e10a261cd8fe8850f0dec04f8ae6850b18c41b4427f8cda190c10c890f09cd09f6005918684e3151c8364263950640349bf89c284c3159c967425f838604f212ac1df0059094e2358d42849b0e6c7f340e781ce092e211805c82332f9c08c404590020112122c6a905ea130a11fc6f5203108f69ac8f3280ff4d6403f40b9a6b202e2022d359008908e69ac828e84674d6422c422ba6b2490a114d3590f11089e9ac8a68844b4d645fe4215a6b23c12104d3590d4908169ac824a84074d6455941ffa6b23c8a0fed359117d07ee9ac88ba83f34d6456a41f7a6b228e20f9d359145907c69ac89d283df4d6452a41eda6b229620f5d359149507a69ac8ad083cf4d6452841e5a6b22b220f1d359163107769ac838a83b74d644f441d9a6b2287a0ebd3591375074e35f908483a339344f641c79d024abc29e8365087a10fc16e8028838b03bc5028ecd141506ee5b8831d153104de291851f04b903260648136837327ac1bb89bc836b4d642184141a6b24932029c37d00a503a62a980e8810719b4851903480b71f343fb880f0c72084430686f50d6a177c5c291cb0e4649bc36d883d054e0aa41e4808308160504216805a836334dc69d85851949023e33a857902c2023c442841713290686011800b06720cec47c83bd082e0682063c553018d06be012866b230d06b62a38706834f0bfc2e9418b9726329a08dc143142902be35e856909b902b63e687ad26e2491402b4043a13e14fa01ac0790d5618c437d8a89006a27fc0218701109a21443e68739015a288408d8a1105a602bc0099379149a2fac21c92fb1476140c767935715c617742b089eb0a7e403453c8159286e3e62057ca110d5618c4380884f0fee1f946cf854d145e24845cc83d10bba142c2db85b311d2188c05784c70a7a00c4181911c8237288403c86ab0c621c0442787f70fca04f408d8d9f145e24847168b99025b0f443dd411b80f21aac318870110a21ce442687cd109e1f9433e801326f2293408d8a3b0a062b8c36f859113d60c840c782d506fa3ffc13483c1078a479a08dc13d25f622f461089eb06fe04ba057cd9f0a9a28bc9f584be815b01e4355863100861c0442687cd15120ab2021c0430236))))) (q (q (q (ReplayFast.packedGroup 6 0x3a7c0f8812d0262217440785bf07c63e52098c33b00f607b404781eb0cb61aec3908561172e3c82096c2b90bba01ec0f6808f03d6196c35d81f7025a2dac70f823d09a6079a096c07b03da196c42e8859101e35a4425938b009a072405f82b5025902ee19a81db059e017419d832100f607b404781eb0d761bac36581f70176079c70f885b10b21ec46b491a70392050405682b5057202fc096c0c50223075c060ca8f01dd02ee02e808f03d601ec0f680870026128424b856503b2013473387eb1075023e36485ef0dd502061e6807b03da0e341ca824d044607c203dc07b101e1e8c06081e7011e07c432c83cd010202ec0f581410d864b742e082fb03de17741f186c721ba409472286ed01de0e340268fef042609ec2358ce881773ed4040c081017615e417a40bb879a01ec40780c103ce023c0f88659017502061e6807b101e03040f3808f03e2196404080bb83d6050436192dd0b8207bc2ee80bb01850206060808f004e000411c839b0e4e1c942b0807b011e03040f385790aee02ec026889703b2193c219820b0c5a48747d08e870aa617d4260407b811e07c43e2807b00260b1407783cd103605642b88e3480f701ec2b087c5011e07c406081e7027a0204077811103ee158c026812d0d8e1b346af81ef079a07ac0ac92f6825b23640264111811e07c41e6861510360dac0ac860303b5020603d8561107e07847e381db1eba076406081e7011e07c432c839b21ba1cc485f81ef0222082402681eb0d5a43e43fe8b9880f715fc060807b01de07841cd87310036129a03dc57f10060304040858900f607bc9ab81f70aee3d7414684a680f713fc03d40c9950e4aea03dc6c7067e1aa416686eb0bba01ec20d901311b20b7c18783fc810303040f3854101921b1c92c86a901020c3c25f82cd0dd63e842ee807b8182079c04086c7011e07c437783cd00f60c841c78e9f03d503262a0814903b24b04542408f8cee023c0f08e42811f05a446f80c90cee03040f3859f073a09542bc84391abe42fc047827501f21312064c677073a4f2c02440c1855203247ae857703ee15e402686691d0e05642a98dcd01de05a41e68249009207c440d87250f8a203c47281eb23720302064c13d025a04c4334929103ee0324009849903de012c2818fb5119e07ac04584051a260132098c0c902621b347a4887b011715e4045413181922364941412d8cd24a44064812d09321f3a096c0c9025a39cc24c804a825b19a494880c90d8e1b34025808b053a255a064c61303ee04f40648fcd0ae238d46cf854d03c21b345b2804d030a07ac5c480f922e2093c057c3eb031502b6026867d00c615fc00881fd03f607b40fb823d0d7a04b40ec86330262076c0ad828b0d5a32ac057885d10b61f943f487cd11160f9409e854d015a13fc36f84950b3246c2056c633097e0f448ea844d0312027c0eb8649015a0f320adc04d002204b40ec81ed03ee056c031413183da04c40adc5211c622ab442e81eb0fee1b247d88b98826318cc0f6867d051632ac057885d0fee2e640da85dd201a3ffc11c412d9d22018a008c0631d220044510813d009a1524318865701c6213c3f287f71c564754096867e81c72db49f4906d13d60dcc4de8269142100460088063009a04f42a68e3110b21cdc5b680e313b604c47198a19006a14843648245156104c671888590e6e2db407189db0ad218c432b867d0bba40344d6837b210e0a2c29086eb13de1b245678a0114323ffc3f684e081c738c442c873710ba1fdc3f487e50ad218c4556888b06962e642a4890107ca0fa40fa91d50d560f5440985ea802318c4031804d0cae28ec50a80110ac204f42a480e313be04749f4906d06e626c41348a04823b10ac42788470fca1fa43fb8d5723aa113c08e888b0696395474b827312621d841f740e3827a18c435783790e82441a008c04d1c6a3cfc311862b027a28542a49441002226c4717906c802318c4008882314ea0d2c2ee82a104ce0d9c383884f0fca47541e8850a802318c43f1873723aa00441e88fd313bd018e33e857d21cd01360f980330026038c031813114460054517857d0b263d742a18a12802b04c4511806301c6013401981f30dea071c2cf815b073636ac7698ead138e27745f081070dd627c451384510029056e09e804d0066071c1cd8fc70262288c00980630cfa0a5c51581f30a8e00bc7d490bf144d04c6031804d0066004c0f98131061e15dc5158f5d1426150c9bc90f7144d04c60f98063145e195401a81f300c618c4071804d0066004c365851300361bac1718a1281970b549b992b70069018e03180cb0d9628a428984f51e4a146c2ec817509f5032e0318a2901c6013401981f3026227741548a2f027a00bc1bc8f5d142618dc4f880cb138e0e641174131809a0b5495b89f1145e038c026833f0066004c0f9918d027a39342a388590e6e04c2031ca291446038c026833f0066004c0f982a9145e15f43a286bd1eba04f45098547004a240431b9029108e0e346ab84ab1d2e233451386510cc6271c8c691bb219e019c844806316fa0d4c66189ae81c70134019801303e61a5435786ab13ba28ac13482d5135e4dcc0ad8a29093229742fd92cb145e284c7d087450a8623e4513865b01c6365a0adc04d03e61aac51586af13ba0b549b98a2304d226bc0198013027a) (ReplayFast.packedGroup 6 0xf40f78a0d027a15240b7403d806e001c0f7837f06fa26e44f3813d24ea152442787e5092638ac026403783de00dc506813d06f2014c4f34037851207ba018c1ef1f9a0784506828913f63f340f08a0d05a61b34524857103de18dc220854d0a723cfc4b7896502b210a486389d0804300c401081f100f607b41e68395001e06d40f786b31c3a216c3d8805303b60d3496881ea8063044c010c1f100f607b41e68395001e075c0f786b303ce08e470f86351155003e03d81ed007a003c1c6804105c2016403581d70042079c32a86350062034c1cc83cd03e208e435f9111041e0004a0e885d075200142ee87a30fee2f0492981c90282512c026402180d6075c02c8051001e0e3403d81ed079a1afca0581f10cc6083c01b872110ba00846dc81c91e22050201bc07b0742004c0f685610aca121c0fb938326e50086035804105c20a9440787a300d6075c0078041281607c4107807b03da198c1e6800b00b20b84028838d0dee2c942fd92d10c7a3be401b81eb02823c4c010912705f609ec0268b7508d208dc705406b807a144c035800b0c863c2c0f5805900a2004c007807b03ee02040ec848d010608ca040c07b03da0e342b28e6710ba1fa441d804d08723784557406b80a2004c007838d007a13fc03d81ed03ce01ac0fb8565010207640a490e8810300f402c805100620104293852504ba04f41b580ef043a500c053805d275a0f0202cc04100a2004c007838d007a13fc03d81ed06ce144c0fb86bd0aca02041bf813d01de20ac0f883cd2816079c02c81591d0e08a4874408183ee0b8404080950732077204ac07b074604f423e81af046502060eb8013071a01ec0f681e71bd20b0442c82391ad20e640604041801e076c02081f1014202041c282390581020609e81db008207c40508335007a00c40408d59012a011409288cb040206941214095857e0b0c006408180a24ebc01e4041801e0f341368203066a0144009838d007a01ec0f6813d0a26149c29281f70aca01047a485fc808301ec0f681d704560204982400f8082025400781da812b0cd41be8022801f01ec0f680bb03e2198c04c803d008201ac7f881f7079a1afc02880130aca1c8442e87f7001e0a84005800503ce0c6c0ec801b019e3a1c373828e801f01ac0fb807b03da0144009856500820f3416780bb03e2026401e800f000202fc11c80e706fe409a007c6bf0cc61c8442d87b10846149c05f8321067201748d3800f092e07242be8094817f4ebc1df40bb807a1484020809900d607dc03d81ed007a004c2b28d3b0afa023c9d6824b0b9e0efa04cc3cd00f607b41ca81f12816079c02083cd00f607b41ca81f1007a01ac04c808f0496173c29093ad077d026603d80ac811f0aec05f80c480d7144c01e4041807a144c028801300d607c401e80410dd20c8407783cd05a601ec0f683910d7e07dc2b28f9f10b61ec48d381c90282512c2be8d3a80d700f42908041066a03bc1e6808f03ae034c035408f811e00f402082b301ce2f2a047c041007a1ba4077807b079a0d9c1d7851300d6075c9a981e70846017403180bf26cd01ae03d81ed268e0342020c0ef00f607b41e68391007a008c1b3851303ee01040f880510026159403581d7243e02069a387c703ce2184733847d03d501ae15983bf275a054c72b8fed074e2c0c44040518a4200f2020c2d300f6074c0f6403d807a3c94028807b03da0f341c880ef01020e540f8803d0d960e3404781eb0082072452d4041844601041ae836503020a52020c2230676407436582db0dd613ec20d82b92832036c033839f013248e201ec051011e01ec0f681f7007a004c2b2806b066a43d41e68391072a03bc0f880bb1ef239940208c650a62049a05dc05100f607b41e6839503e202ec068d40b03cd02ee03583cd00f607b4047803d002607dc028839101de0dfc0eb83af072a07c42b2838d0cfa018c33c80c500ce456c0688db30f4e330a035c051071a008c08881db28921bcc0fb807b03da00f40098565011e0f341c8839501de07c411193bb06ca075c72880bb000a2ca48db84c3098a14c46f685b100d62d0c1898c3481771bcc2ee81f700f607b401e80130aca01441c6808f03d61aec08583bf03ce0a8473b86351c4500f6028838d00f602ec01e810b278a079c096c56f01590446028807b03da0df41e6839101dd00f61e6819d033e0014379944900a20e3403d81ed07220e5407781f104460d94687803d15f902ee19c833b01fe079c03d848f0159014605d8051011e04441e686f3066a076c167807b03da0c840f5813d003a04b40fb81311cce216c3d891a70282072405d80750252004c0ad857d083a11fc14f85b282b706c420b8399074603bc1b58af0826315842b28280825b21e4088c60101770f3403d81ed011e07ac32d80bb0de6177479281f7025a399c42e8859101e35a49c58f03028204440ed8203027a4c1454181d6822302ec79281f700f607b404781eb0de604b473385dd10ba203c425804d0cb64e2c0a086bb0b7e0f8c0e488591ad204c46cf843905c219e403d847f02b63a1c5e180c5269204420adc531097e130c09380f90b5e0272098cd9f087219e46af8f5d1b3239448708c590d160a8a096c1f700f607b42b28241047902ee03d81ed011e07ac32d86bb06420cd419d805d03b60b3c05d85dd0dca)) (q (ReplayFast.packedGroup 6 0x2464055917d0ade0acc21d849f0cf6033c0568ce6814b028c1d28005278a02941ac80a701fa0f1488e40a7800a0e9405193c50f3204dc8fb40a5800a0e9405193c5000e011415f80fd0f323edc2a790aa81470e9400280a30f323edc85585311eb9028e0128027074a0ea41c68005014602940538531118a06f48fb891908764472053c0070542029c46280e51a2a14da053c0f70972437c078920102fa30cc65784d5020628ec0fb89f30c621fd2052c0f7014603e401283a5000e009c0028ea51fc214c425c80f1240201140be82b3186632bc26a8103147607dc5028df11391028e00283a9074a028c0038fe10972009407b85311e4213dc078828b22f605f47b940a3875247dc48c808901f2058421d81191e4a00ba04bc3a5000e0ea40028c9f027a2fb40b3817d18fa437c5c3405f84020692023cf19252e017c023859f1469011e3638fab1d5a011c5fb805f252e1cac33a89c91e9e3032023c6c72026017c94b82550016001c04b8227008d025e12a800b00460cec363872b0c4235ec12e405f812e1b1c395867500be0fac026405f814a1b1c7d58ead17ee017c39586750c42028c69a8ce104de09dc00080df17a9029694b809700be1b1c7d58ead04aa4ee405386e906720cd40ef80a5181a44d4395867527723ab49f0872b0cea4f7c02680af0561029612a93b9014e0cd437481550016001c292825d028a0ac204bd29704aa02949dc80970212029e011800b077d025e94b80a50d8e3ab478c859f03c613fc04b90250ac23ecc57686af1f3a3b8c58840a58d8e1bac37780a300be4a5c39586751f563ab412a80a524f6029c13785d10001029693d8bf7099d028e94b90251d5a211204bc2550025017e94b805f0b3e1b1c12a80971f561cac0f48ead159a19d456280a310961944318944c812f4a5c02f859f0d8e1cac32890250ac23eac75680971386029405d80bf1f6202a205fc1f9152e0db47d88bee81774a5c5cf805e81531f9c307884a814b1b1c7d5809713864a5c02f872b0cea19447568ac7014a2e7c54840a79eda34d2052c59f01461b042d481e50c621b1c8d98747109e203c2df8be10999028e2ee80c2812f01ec04b805f0c621b1c8128fc7252e167c39586750c4e18a47d58f191d5a0954051853106c20d941b393230e0e041c228884d137e273411f89c081473bec42291bf15f1025e2a382ca80bf1b1c7d58f19139d01761f886c900ba3cb402f40878702028a03ec3f52621015650889eb137a1abc020402d877e4ee4a24400b8226002c02a856106ce004c03e828b001e025c04c8631014a00b44118737010d00b6005899d001e18c41d783a505421a0418d85dd14421bcc289927f1fe236cc01689fe814b01f4145800f06ce01542b0800b0026025c04c8631075e0a84052884f108e1fdc6ab823109663a5c2ee8a330a261bca052c00f0c62004c1b380868133291c5298e9710b21cdc063938f1435025e03e828b075e3c72043c1ad012d01f602a86d501b9002e02a800b0daa0a4a005c055001636ac06e400b874a3ab4150836700fa002c15489d113f6292413c8a0c80fb0a2c1d28ead00aa0ebc75f8cb111d636b40d14055874a0d9c02a81231d5a45fc81290fb0e2a0a84009828b007a043451a8b8514650156089807d00aa39440948d5f1df50156009807d075e0e9400282a1010e026402a83cd13f227fc4f986310d7a137204cc1030b06026401e856503ed02661508367006a306478e899c812b0f344ff8ecd13e5021e6528c33193e0ba4657408388ea14fa03ec083057a01f456f853e80fb020c159809900f9020e0418005014a004c04a80f9010e392c22b911d06fa3d82043c0a50106025407c84b909ee4ccc04380ed027a009464284b108ba048204ac5390972025442140a5814e020c04a825d0106029c04a80a51eba375a053c3af000a020c5c1409981060ebc00280a71706020c04c40a78106045c04cc2b9012b1444043c41709ed01f60418ba300fa077419f8087057a04f404a8ddd1eba3f7204ac2bd075e00145d683fb0356055c27b84170571021e0ee833f17460ebc002813d004a47746ee8bad02f20fec31f80350caa0082041c005010614fc21f80a9035204f2041c013074a3d7400290a9010206c4012885481033f74778407d875e3c92035c9d513920f640f8406585560e1a028cd9d265e294a01ec07b03d900c6018816b0daa3a842a6803101ea148410f80ff010e0fdc25682ff1a3217741c68c63147628cc1968834806300c401bcd9f009900c60a18037007a00c423386ab0a9a014409e85491202211c6ab8cab0ac23cfc9168f3b09462f641fe825280b31aac08f40518a9a18dc3558051147609547e6816d071a07844f98159140a0b4c03e40518a9a119c02884c3097e04f407b8fa10a922be2028c5230b3219340328f3f0bfe4952020c371287100f601b8d9f028600f40fb807b03da0134718885d0fd210ac11e807b03da198496885ed08da0f8c2eb91ad057a1d5201ec1f700f607b40268aad03d500de01b849d03b100de018849d006e288433482551f9a15c40f086cd13de280450c854d1c6a25bc0ac82a7073a1a4c27689c4806f367c24e804d006e211c6ab8e31023500de24e86ab006e2d744d6800706fe38fa01bc13d06e60de4500805313b500c6018849d143900c6018803714ae) (ReplayFast.packedGroup 6 0xd9425592af08520f4403480c505ba12142af4043807a00c41e6813d0d7e18cc26e801d1cca07c410a821d24ae010c0ed401d827a00740288039025209a40ed412983e20874021803081e3026c8134043879a0b3c01e83950d7e4a9442e87f70086216c3e687b10f5a203c3f2822d0c6607ec007800703de4b7458983230d5a249457181eb026a469c2f385e9273219240e5878b20ba06dc02682ef0856060c0c3844e80a3007409e803d0062195401080071ffe051200ec13d02ba11041bf837d06ae0d440eb9237013e003c0ed813d079a00f40f7832317220e540f88b8722ca00740288ac116aa14c40784031801e07bc081803d079a1afc03a80c3021607ac0ff81f100420e54952826910b6076c3d8834c800700c400141278cfa0a5a091c27f0005043633e810c8037006c0014121903e000a08fc67d0389046e0d08002823306bc001405380a6000a089c49900050016002800281430284001403b8076000a088c67d04e9005e00b800282172de40014109a816000a083ca8b0005040e089800281ff2d1c001404b8096000a07ece53000503ee13e800281f316b400140f7a376000a07ad01b000503be5d5800281db3acc00140e79ce2000a072cc030005037e110800281bb418400140db92f2000a069d2a90005034622f8002819f4a6c00140c9a542000a061d2d1000503069128002817f128400140bb956e000a05bcf0b000502c62468002815f203400140ad9ce6000a055c5f10005029e3368002814b19ac00140a38cd2000a04cc66700050216321800280ef190400140758c7a000a038c4970005017e24d800280bb1a4c00140378d561abc4f34033806600dc02e81f1222e24d497d84e1109e1fdc2b08f5d139a271441e85dd0bbe21e403c405d828600ca01bc02513a900ce01289d5139215942b48037002500960128033058a07841cd80e10e59016635381a680a3081c0a640438c66052a011c2250079006e0898f0a800b01d403b4003800a079c0218f5d0046293c3558003027a00bc00d81e10109000e505813d00863d7401181e7000a000c163404380a2008c0f38005149e1aac02189f900be01c409e80a500b21c0442687cd146a282c02e908305a60dcc0e193250af227944e781591faa50e435386cd02fe26da038c05f000a372a02fc05103ce001452786ab008627e402c805f027a151c380884d108e1f346ab8a3514a6420c4ac8fff13c9017e02c82c900bb001452780430146286a02cc023002501460f3863700e100ce0f08fc68047008c1628d9f03ce00145278043006628d4529805900e1008e0028dcb03ce01442b88f3f085215340b6815913f24f1c3668955054e3d6402e802306ce282c50d8a47139e0b4c31b90c68047079c59f8023136e282c52389cf0642063202ec54d2772066a028c54d02da25546cf917d083e3ae2002c005067e0fec02189f903ce28d40128a53027a01447ff8fc7139e1b241ca8a470ff61fb442c804d0e6e367c009854720da017a028c02514a62794028854d0a42367c01982e70986291c3f689cf0732389c6ee8ae910e901460f3813d06f21abc0128a53067e0fec00980990a8e4f6c06788471436355c97c8959009a00560ea808f00b9001602889f91b562aac0238005071a1b1c0218a351416273c00a86a90426029ca2493b907820d9c0e787c5101e239455c40a783ce0cd41d180b713c9014602189f903ce0a0c0538a3514a6282c2a68d9f0a42130c36282d300a24ce401981050e42217442d880f0f5a02b4190833501562792056ceef1ebe1b242ee884b148d02ae357836d05d9029e5058a53002627e406a81e68103098c82b8a08808727e405380e9010215d4021814303ce02ac52786ab015a021401740ad83ce263c4cf894327ea264a055c6cb1f8e02042ba85610086079c4a38a531436279499c86bf0c6e1abc98040a793f203a40f380a7027a0dcc50540a783ce010c0408561050602ac40288591ad2029c30886371c1a2802055c04314a5029e05385130d961bac2ee8043050602042b081e7100a216439b85ef148e374427787b302a1029e0218dca8103010c0408dcb02863d743b88fdd172d020604092fb1eba010c05380a98d96025c35440a7867e0fec52381e7149e1aac529813d14361e9474b40819eba050c2534043a57a050c2bb8f5d23a6029c6b8804301022a7a021d1d30286022452780a71ae2056433a84390a82079c00985770d561b3c7ea829109fe4adc02182cd25aa18bc380884710a2364c39c858907f63e6c1b985b4814f15dc78440a583ce151c58640a383ce28d4221804c812f0b7436585751c12396c4c882348113011c1cd8aab0d8e03242bb8a9f1f6a13f446784188047008c1e0408594a6079c7ff895910b21cdc0df805f84d226da01cc37f0109009e0638a84804b0e6c02340238046001609e805f074a00140448b5f004e025c15983a1074a00140448b5f02c6017c01c8097048e095c15982bf004a43341b186a701f648f48648d6d043647a204bc0e51ada02c202fc3a5000a02245af802500be001a01cc3a5000a02245af80e502c6009400383a9001e025c01c805f84a2017c7328044812f0e941d4814515460afc10e8363001a512201cc117060a1a64a2482fd007102260518025012e0e9401383a9000a02942a6856d118a3edc072808923ee))) (q (q (ReplayFast.packedGroup 6 0x1c544f6801d006a04f401588790bba04f40078715006a27b40638081140201149c78e25152900ae0078547023e0204022401d80120074050810913850076009800913da283401c813d003a28047ae855300963fb405f93ad042d007600786ab120224249fa884f1386013421c80c11356011403a8f41041a366a004c013005600240198039008600f4018800f0d5e1c1442687cd003a26ac31c89ed0d7e4fc402692fb140a15948419029141a0e340ee811a803b004c0158009006600e4021803d0062003c3578705108e355c65d801d009a159c33087190132040c38a800f13522a2417b80ab01b627ba00ec02b05a2003c0098cbb001200cc01c8043007a00c43578705108e364c6ab843925f627cc35e88cd242a185c1c6801d02b214fc09e81dd023600ba018c00f0e2a3b340188a0519760252018c00f0d5e1c144288739109e1fdc97d86d1009a159c9a8892f006213fc7d8403d801e00ac35780390026010c38288510e7221343d6884f0fee00cc38a822d007a32ec882838300a218c4766809525f6019402685050ace4d444979253027a221c209858d032604fc3434065801e18c497d804d0ace04744f740518026003c01c802b0d5e010c38288471aae00cc00480850036014497d804d0ace3484295935e80a3003c015803d197627cc04280330036004c0078039005600f416886af00861c144238d931aae38c4466804d0c2e0d240ac80e11abd00f6116800f00561abc01c801300861c144238d57006616ec0048051140200f4032808500362834130804d08724bec0608a051386198c4664065801e18dc42787f71d9a2a5450285dd266a159c08e40518012003c01586af0072010c38288471aae00cc28281d11385010e007806d005500f60078f57021e211c0268d5708724bec5028de9119a030433189c280670024019807e8073008c0094033801e004c09c8033001e00ac00982eb002615842b3804d1abe05640098567009a10e42b2856100660024007802b0e2a04f49ed884f108e1fdc6ab8e47007228146ba80430aa600f450040438182021a01ec00f152a4de42ee807926e6144c3b88101176900e6007802b002604f49ed88471b26355c426884f00122a8c2b3804d0872158435d85a90d5e1bd465d82d125860d24417820d0c2218740728f5d045a27bc3fb87e50cb60c6c54a844f089207d42f080d7078e1eac1ea40338012003c0158a09197627da018c00f154e01e200bc12f02790026007802b027a0de4004837f000d0026007802b002604f49ed884f0fee1e6c1bc80230e2a00242b28567009a00c400b89c9136200cc43593311aee06cc50a85dd24fd00ce4d8820f001e0de40588a1500ea366a00bc017001e02a401a4031802600ac09e8033001200c40078567009a0de40118715006a02a404a40318ace013421c8038801300cc007802b002604f49ed88510e72211c6ab884f0fee1fa43f283791d2e00c4111800901ee03d4059803d009a01d47a0403d9d2e1984655804308de2872004c26d00460cfc00786af0c623b349fe871f13e61a7c1cb87cb0f221ee44fb92fb112201349a8892f24a6104c1eb858d03ea00243844031801e00ac009813d27b6211c6ab8e9700660de4011803d1d9a0144026803102e626d497d89b080a3003c31893db109e1fdc6639252807b003c0158013027a4f6c4238d571d2e00cc42787e5007a01349af8cab25ce010e08189a913ee02dc745807713dd00f601e800f0056004c09e93db108e355c74b80330062198c81e87190d664b9c4fb8faf13e500f6007802b002604f49ed88471aae00cc4668663138100ce007802b002604f49ed88471aae21343e683790d5e1afc726803d00664ff438c86510cc2013421c807501f6005c06792e721062722019c013001e00ac09e93db108e355c72685650ace013402189c90066005a021c0130ace013421c8561001e00ac09e93db007a010c2dd808f071a12ac0af86791aa22b5c11187170aca1afc42787f7101e1c5403a8647006a01447bc9373001628540888d0f152a449c9ec4051887212ac0af815d001e0b6c1aa8065012e3fec1ed8a1513620a1c83b855e8087159c026838d0ac212ac0af843915ae05742b2800f0e2a01d401a8043015228ca021c6c91f4617bc0ca403d8026003c015813d27b6211c6ab8e4d0d7e008c357935f0e3a3f14723804d0aca10e4018803980ea2b5a018c9cd25f62722015c013001e04e4009800f005626fc018803913ae393442f873910ba1fdc3f2866306ce0a9410e8649027a03a44ed86370f520134073831b152a0a842ee80f114dd00e601e8030805700c4007802b006204f401c8144807b00ac0074031802600c44f3800f13ae00f406a89d8807b275c35f803d021219540078039134e04f42a38ecd1b2e277c2b0856726e6019403e804c807b003c4df803d13b64e3c4238d571c9a275a01ec7151f723b8c2ee813280630d1c009800f027a151c82988471aae1b5438a89d71c9a26fc01a80750215008e09c800e804347541e8938d0b21007616882050691003e00e800f0045007600e80e903b1007601e807b0062195400e80210ac2010c0a1812c804312ac243839906fe0082021c441027a08a4018801d0c6600f41e686bf1c9e137442e82a10fca010c1bf81d7042a027c71582230732113c225804d0a5e) (ReplayFast.packedGroup 6 0x5e6b890011cca3fec88f8361261e0d7c1438629123e256c02c400d800201fc004c009000200144f589ff059e003c357801306ce0dfc508813d0a8e4f6c12c884f109a21444ea87e50f5a1ce410c800d0366096c02b82f11e82295c082804d002e288431b8d8d02ee008200bc2191e820dfc0648e870a0a154c031925d239e0be2006c00f000200144f58013027a4f6c42787f70fca27fc1bf8a1106ce1abc2a3825913aa003431080a70cf24b8c318804d013624bc6c685dd250d003600289ff001e0dfc5088367000227ac3578013027a151c12c89d504324f6c4288739109e1f9400582cf1b9e288431b800d05360e341d18f9b263e048c30b861d006a0b5c22785dd02ca4d6c379400d800a27fc007837f14220d9c00089eb0d5e004c09e854704b2275410c800b21aa19241324009801e0014000801713d500060008009000a00340298a10801b001400089ff0012040c009800f027a151c1b98007070a26f431c821120da070c427884713aa1f946c981cf100e0e340ac800d0c4601dc0278a210a5e14fc610806904d5003609e8009020602bc212800d01be03b400d8452801b024423f80828003002400081030185000600480a32522003400480250026003c37a801d009a05a400f80010c6e3fdc2158443109e2814519913d139100060268169014601241c6801f0d72040c0008025001e008c50288a1114a28cc50a89c905a6197403b80db039a024c2ee90b325be17045df8e9f19c2202c05a8325064e0f9ca1d8ede8047003c35580a30206008c50c89c511ca203c03a883f257e0172011c5630a06003c355838d0146009408180db0bba017c76780d1107e20e4420880f0e72212c2c78a09031e50ec08389b4803f044c012800f141a28dc52489d111ca202c6b482890c290076012808a801b002405181130206004c00789f713f61aac00e801f13e60034767804d107202c439b8ff713dd007e00480a3252100762ee807500b90036007811313f61aac0518103088627bc93480da8013004c007800900f2003400f8023003a006408689f2803b007c004807900462bec006800f0026009c093801d02722d3200ec025001e01e4355884d0f9a51542ef801d14122a0c0b482d3136a13e4020402780f2009400786ab0c62281445088a514660b4c32982850bbe04f44e482d70a8e0dcc4b38169142a00fc427884d108e434c02d89b08047007c0068025001201e4009800f0c623ab41ce8023009a04f42a38b4d10a21ce4a308a0513e6070c4e44023922e003200fc00d0012004c92d802500f2003c00f804d02d2009c011801c804f009400789f7004749ac2a0803e803f009400780790d5618c446f801927da007414285df05ae4f244e2401d801e18c44e6825f141100360078035001300245cf8005003a28444ff83350026003c31882e1002204f40e1806b003e00345268a830026003c09e8547000a038c4288739108e364c42787f70f360dcc4ff82d31186231c31889bd04220664403838d02b23a1c6af8a210a5e158441e91c50b1a0d149de90bc801b007c0028009173e004c09e801d1422003c2a389ff05a60cd4364812b0d5200340058385137a06641c6802c801b00145cf8013027a284451d800f0a8e038c42386c90d520b6431881c300d607546c9884d0f62213c3fb80110cf20dcc16986c5066a1b5417085ef0de2324c02c85cf277200340e480bd03762cec066838d0aa606640e783191442185c815831a803f003c0048b9f000a04f400e8a1106e6007c3648ccb000d007e0028009173e004c09e801d1422003c2a380e3108e364c42787f706e627fc526801f070a0c0c4de8211100e05647439103144212f49ec883c803f00140048b9f027a007450882c7001d00760028009173e27fc51d86c5066a004c00782d51ffe0df409289d50cb2008c72c80110d5204f421c86c901c6293442781cd101e170c1f181c102f600a2004c013001e18c4002808910f204f42ee854701c6213c3fb9265009a35d497d8553149a20f45104005803a003c144800f000a18c400e80130e2a002401a8879027a17740308967109e1fdc54a926513de3ef402640098026003c00e80050012003c09e806113e5002609c8ecc800b00ac081801d00121c54009800f000a443c54489fb0d56009c03a833f001e02e44d4863904222d749f8884f009a034c6ba801f0a8227bc6cd813c800b040c0048005004f0e1409040058056002400280a102122702002c01d001201d419f8715000a045401384bd22062d942fa80fe804f002408b80750b6616e407c8301060603ac0774005804e004c007801d027a0dcc2a38a7b109a1f344238d57000a214439c802b098a0f7c018818f13e61594039858a80630024009800f003a04f41b9854714f6211c1568d5709e200ac025803100661c643308071009900ce0388744806304f408182e1011a064409d82e5028e29b41578b7e800b13c409e80750026003c27f87cf053a012c002808d0a5a053c01884b70b6603742ee945500de3a5c52440318a6e03cc4b9402b803a004c06a800e803b004c004801d00a604f40118715001e032c015809506f609a44d4402b827a1c547ff800f019601ac7e380350d9204948e3833506fa0b5472c8e4d10ba2164407873704e209a40e089b50052152c17d83e3250900760048013001e)) (q (ReplayFast.packedGroup 4 0x36400690bf071a223c4f692c51381003603c800f169a21343e687ad001a00643cf400d80f2015c9b881b30bba4322005c00f169a213c407802513ae276412c89bf073a25ec85f81c924f2278a004c00f006e009401d80fd017602b47ac85dd071a1ac4382884d108e1f346c980091f0a1b7476780730646277a004c00f13ce283481f89d0800f004c0078005022618c4023802500020224555859f009a04f455181ad000e213c1d187f728ba1bca002c001000a27ac4ff82cf001e004c00489bd03721f04427884d0fca1e6c3d6800d0366449c02b8a57002a288409e800b1842027c3228159003608ec106805513aa0a845408f40802b00144ff800113d6003c00481b9137a1f0442687ad001a06cc02b80c714ad00366b6813d001e000400289eb001226f43e0884f0fca06e44ff82cf0026288461084390016056402a815d001a0294003807501390036000800513d6003c004813d137a1f0442787e50026288404f85470fee2b2c22585dd07a216da005c13d001e000400289eb001226f43e0884f0fca004c5108c2108721e6c0dc853f005e003400d89d5073204f40078001000a27ac00489bd0f82213c3f28013144230840dc879b087214fc017801b13aa19e4006822313fe4abc00b800b002a019c895802d06c9006e04f92b90231) (q (ReplayFast.packedGroup 1 0xc0028143002100166cf80008007000c000c005000e0004012807e800f001401280010026003c0038037027a151c551802f001201e45a6884d0016) (ReplayFast.packedGroup 0 0x8005032e000a002c001001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31509 : (runProg 6 (evenMask 217) (s31509,get4 s31509 0) p31509).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z199 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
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
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3368 := (m.bitC 4 4 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4065 := (m.poolC true [14, 28] [1] 0 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z6025 := (m.poolC false [5, 63] [48] 0 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h64 h78 h79 h91 h96 h104 h106 h109 h114 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u45 := (R u109 Z2295 109)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u114 (R u106 Z2980 106) 114) 121)
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s31509 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3759,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u68 Z1008 68),(R (R Z4967 u15 15) u79 79),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1815,Z7109,Z1815,Z1815⟩,(R u114 Z2706 114)⟩,⟨⟨(R u1 Z186 1),(R (R Z4050 u15 15) u79 79),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1158,Z5176,Z1158,Z1158⟩,⟨(R u104 Z2013 104),(R (R Z7361 u64 64) u128 128),(R u104 Z2013 104),(R u104 Z2013 104)⟩,(R Z2881 u64 64)⟩,⟨⟨(R u65 Z430 65),(R Z4362 u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1328,(R Z5508 u91 91),Z1328,Z1328⟩,⟨Z2247,(R (R Z7686 u64 64) u128 128),Z2247,Z2247⟩,(R Z3179 u64 64)⟩,⟨⟨Z668,(R (R Z4808 u78 78) u91 91),Z668,Z668⟩,⟨(R u96 Z1530 96),(R (R Z6828 u64 64) u128 128),(R u96 Z1530 96),(R u96 Z1530 96)⟩,Z2455,Z3469⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3826,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1062 117),(R (R Z5001 u15 15) u79 79),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1860 68),(R (R Z7171 u64 64) u128 128),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u117 Z2737 117)⟩,⟨⟨Z249,(R (R Z4085 u15 15) u79 79),Z249,Z249⟩,⟨Z1182,(R Z5210 u91 91),Z1182,Z1182⟩,⟨(R u104 Z2072 104),Z7449,(R u104 Z2072 104),(R u104 Z2072 104)⟩,(R u57 Z2926 57)⟩,⟨⟨Z517,Z4618,Z517,Z517⟩,⟨Z1394,Z6493,Z1394,Z1394⟩,⟨(R u106 Z2280 106),Z7749,(R u106 Z2280 106),(R u106 Z2280 106)⟩,Z3237⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z4901 u78 78),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R (R Z1605 u79 79) u91 91),Z6892,(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,Z2493,Z3539⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3863,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1101,(R (R Z5039 u15 15) u79 79),Z1101,Z1101⟩,⟨Z1924,(R (R Z7237 u64 64) u128 128),Z1924,Z1924⟩,(R u117 Z2782 117)⟩,⟨⟨Z323,(R (R Z4116 u15 15) u79 79),Z323,Z323⟩,⟨Z1221,Z5256,Z1221,Z1221⟩,⟨(R u106 (R Z2184 u105 105) 106),(R (R Z7563 u64 64) u128 128),(R u106 (R Z2184 u105 105) 106),(R u106 (R Z2184 u105 105) 106)⟩,(R u57 Z3013 57)⟩,⟨⟨(R u4 Z566 4),(R (R (R Z4742 u15 15) u78 78) u79 79),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1450,Z6744,Z1450,Z1450⟩,⟨Z2348,(R (R Z7826 u64 64) u128 128),Z2348,Z2348⟩,Z3352⟩,⟨⟨(R u114 Z899 114),(R (R (R Z4922 u15 15) u79 79) u91 91),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R (R u96 Z1658 96) u128 128),Z6977,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,Z2635,Z3591⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3886,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1123,Z5066,Z1123,Z1123⟩,⟨(R u104 Z1966 104),Z7287,(R u104 Z1966 104),(R u104 Z1966 104)⟩,(R u53 Z2820 53)⟩,⟨⟨(R u104 (R u68 Z367 68) 104),Z4198,(R u104 (R u68 Z367 68) 104),(R u104 (R u68 Z367 68) 104)⟩,⟨Z1288,(R Z5326 u91 91),Z1288,Z1288⟩,⟨Z2210,(R (R Z7617 u64 64) u128 128),Z2210,Z2210⟩,(R Z3077 u64 64)⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z4769 u78 78) u91 91),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R Z1497 u125 125),Z6781,(R Z1497 u125 125),(R Z1497 u125 125)⟩,Z2401,Z3390⟩,⟨⟨(R Z969 u91 91),(R (R Z4945 u15 15) u79 79),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u114 (R u106 Z1755 106) 114),Z7042,(R u114 (R u106 Z1755 106) 114),(R u114 (R u106 Z1755 106) 114)⟩,Z2672,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3784,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1015 68),(R (R Z4974 u15 15) u79 79),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1822 4),Z7119,(R u4 Z1822 4),(R u4 Z1822 4)⟩,Z2717⟩,⟨⟨(R u65 Z206 65),(R (R Z4056 u15 15) u79 79),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1163,Z5192,Z1163,Z1163⟩,⟨(R u104 Z2057 104),(R (R Z7396 u64 64) u128 128),(R u104 Z2057 104),(R u104 Z2057 104)⟩,(R u104 Z2895 104)⟩,⟨⟨Z461,Z4414,Z461,Z461⟩,⟨(R Z1338 u122 122),Z5586,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R Z2266 u42 42),(R (R Z7696 u64 64) u128 128),(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z3183⟩,⟨⟨Z672,(R Z4824 u78 78),Z672,Z672⟩,⟨(R u96 Z1541 96),Z6839,(R u96 Z1541 96),(R u96 Z1541 96)⟩,(R (R Z2475 u40 40) u64 64),Z3488⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3830,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1069 117),(R (R Z5008 u15 15) u79 79),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1871,(R (R Z7187 u64 64) u128 128),Z1871,Z1871⟩,(R u117 Z2745 117)⟩,⟨⟨(R Z275 u78 78),(R (R Z4093 u15 15) u79 79),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1198,(R Z5221 u91 91),Z1198,Z1198⟩,⟨(R u104 Z2078 104),(R (R Z7482 u64 64) u128 128),(R u104 Z2078 104),(R u104 Z2078 104)⟩,(R (R (R u121 (R (R Z2945 u105 105) u113 113) 121) u122 122) u125 125)⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4714,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1409,(R (R Z6597 u64 64) u128 128),Z1409,Z1409⟩,⟨Z2285,Z7759,Z2285,Z2285⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4906 u15 15) u79 79) u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u96 Z1637 96),(R (R Z6916 u64 64) u128 128),(R u96 Z1637 96),(R u96 Z1637 96)⟩,(R u57 (R u53 Z2518 53) 57),Z3547⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3874,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1107,(R (R Z5048 u15 15) u79 79),Z1107,Z1107⟩,⟨(R Z1945 u40 40),Z7245,(R Z1945 u40 40),(R Z1945 u40 40)⟩,(R u117 (R u114 Z2786 114) 117)⟩,⟨⟨(R Z332 u79 79),(R (R Z4120 u15 15) u79 79),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R u96 Z1228 96),Z5266,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2189,Z7575,Z2189,Z2189⟩,(R u121 Z3027 121)⟩,⟨⟨(R u68 Z581 68),(R (R (R Z4748 u15 15) u78 78) u79 79),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1472,Z6750,Z1472,Z1472⟩,⟨Z2368,(R (R Z7847 u64 64) u128 128),Z2368,Z2368⟩,Z3359⟩,⟨⟨Z917,(R (R Z4928 u15 15) u79 79),Z917,Z917⟩,⟨(R u1 Z1672 1),(R (R Z6991 u64 64) u128 128),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2647,Z3606⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R (R Z3976 u15 15) u78 78) u79 79),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1127,Z5079,Z1127,Z1127⟩,⟨Z1990,Z7295,Z1990,Z1990⟩,(R u117 Z2834 117)⟩,⟨⟨(R u68 Z377 68),Z4242,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1305,Z5388,Z1305,Z1305⟩,⟨Z2222,(R (R Z7631 u64 64) u128 128),Z2222,Z2222⟩,Z3098⟩,⟨⟨Z656,(R Z4782 u78 78),Z656,Z656⟩,⟨Z1505,(R (R Z6792 u64 64) u128 128),Z1505,Z1505⟩,Z2418,Z3418⟩,⟨⟨(R u4 Z978 4),(R (R Z4950 u15 15) u79 79),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1776,Z7058,Z1776,Z1776⟩,Z2684,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3792,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u53 Z1032 53),(R (R Z4978 u15 15) u79 79),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1834 4),Z7128,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u53 Z2725 53)⟩,⟨⟨(R u65 Z213 65),(R (R (R Z4063 u15 15) u79 79) u91 91),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1169,Z5197,Z1169,Z1169⟩,⟨(R u104 Z2062 104),(R (R Z7422 u64 64) u128 128),(R u104 Z2062 104),(R u104 Z2062 104)⟩,(R u104 Z2904 104)⟩,⟨⟨Z469,Z4502,Z469,Z469⟩,⟨Z1346,Z5698,Z1346,Z1346⟩,⟨(R u106 Z2270 106),Z7715,(R u106 Z2270 106),(R u106 Z2270 106)⟩,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨Z771,(R Z4847 u78 78),Z771,Z771⟩,⟨Z1566,(R (R Z6855 u64 64) u128 128),Z1566,Z1566⟩,(R (R Z2480 u40 40) u64 64),Z3498⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3839,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1087,(R (R Z5022 u15 15) u79 79),Z1087,Z1087⟩,⟨(R u117 Z1903 117),Z7197,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u53 Z2755 53)⟩,⟨⟨(R Z280 u78 78),(R (R Z4102 u15 15) u79 79),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R Z1208 u32 32),Z5230,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u104 Z2082 104),(R (R Z7488 u64 64) u128 128),(R u104 Z2082 104),(R u104 Z2082 104)⟩,Z2999⟩,⟨⟨(R u4 Z551 4),Z4730,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u96 Z1431 96),Z6719,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u109 Z2325 109),(R (R Z7767 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3263 u125 125)⟩,⟨⟨(R Z859 u113 113),(R (R Z4912 u15 15) u79 79),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R u96 Z1644 96),Z6934,(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u114 Z2602 114),Z3575⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3878,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1114,(R (R Z5052 u15 15) u79 79),Z1114,Z1114⟩,⟨Z1949,Z7252,Z1949,Z1949⟩,Z2806⟩,⟨⟨(R u4 Z339 4),Z4134,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u57 Z1242 57),Z5296,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2194,Z7586,Z2194,Z2194⟩,(R u121 Z3039 121)⟩,⟨⟨(R u68 Z589 68),(R (R Z4753 u78 78) u91 91),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1476,Z6759,Z1476,Z1476⟩,(R u109 Z2377 109),Z3375⟩,⟨⟨Z940,(R (R Z4934 u15 15) u79 79),Z940,Z940⟩,⟨Z1712,Z7006,Z1712,Z1712⟩,Z2659,Z3632⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z3984 u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1135,(R Z5088 u91 91),Z1135,Z1135⟩,⟨(R u104 Z2004 104),Z7323,(R u104 Z2004 104),(R u104 Z2004 104)⟩,(R u117 Z2844 117)⟩,⟨⟨(R u1 Z389 1),Z4303,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1313,Z5417,Z1313,Z1313⟩,⟨Z2234,(R (R Z7651 u64 64) u128 128),Z2234,Z2234⟩,(R Z3102 u122 122)⟩,⟨⟨Z660,(R Z4788 u78 78),Z660,Z660⟩,⟨Z1509,(R (R Z6805 u64 64) u128 128),Z1509,Z1509⟩,(R u109 Z2430 109),Z3425⟩,⟨⟨(R u4 Z986 4),(R (R (R Z4955 u15 15) u79 79) u91 91),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1797,Z7072,Z1797,Z1797⟩,Z2697,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3803,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1053 117),(R (R Z4997 u15 15) u79 79),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1853 68),(R (R Z7157 u64 64) u128 128),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u53 Z2731 53)⟩,⟨⟨Z225,(R (R Z4067 u15 15) u79 79),Z225,Z225⟩,⟨Z1178,Z5205,Z1178,Z1178⟩,⟨(R u104 Z2067 104),(R (R Z7433 u64 64) u128 128),(R u104 Z2067 104),(R u104 Z2067 104)⟩,(R u57 Z2917 57)⟩,⟨⟨(R Z487 u78 78),Z4594,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1363,Z5864,Z1363,Z1363⟩,⟨Z2274,(R (R Z7729 u64 64) u128 128),Z2274,Z2274⟩,(R Z3232 u64 64)⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z4887 u78 78),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u96 Z1581 96),(R (R Z6880 u64 64) u128 128),(R u96 Z1581 96),(R u96 Z1581 96)⟩,(R u104 Z2485 104),Z3528⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3859,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1093,(R (R Z5027 u15 15) u79 79),Z1093,Z1093⟩,⟨(R u117 (R u109 Z1911 109) 117),Z7217,(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,(R u53 Z2762 53)⟩,⟨⟨(R Z303 u15 15),(R (R Z4112 u15 15) u79 79),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u96 Z1213 96),Z5249,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u106 Z2175 106),(R (R Z7521 u64 64) u128 128),(R u106 Z2175 106),(R u106 Z2175 106)⟩,(R u57 Z3003 57)⟩,⟨⟨(R u4 Z560 4),(R (R (R (R Z4736 u15 15) u78 78) u79 79) u91 91),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 Z1438 96),Z6733,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R (R u109 (R Z2344 u105 105) 109) u125 125),(R (R Z7793 u64 64) u128 128),(R (R u109 (R Z2344 u105 105) 109) u125 125),(R (R u109 (R Z2344 u105 105) 109) u125 125)⟩,Z3337⟩,⟨⟨(R Z888 u50 50),(R (R Z4918 u15 15) u79 79),(R Z888 u50 50),(R Z888 u50 50)⟩,⟨(R (R u96 Z1654 96) u128 128),Z6961,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,(R (R u114 (R Z2611 u113 113) 114) u122 122),Z3583⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3882,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1119,(R (R Z5056 u15 15) u79 79),Z1119,Z1119⟩,⟨(R u104 Z1962 104),Z7262,(R u104 Z1962 104),(R u104 Z1962 104)⟩,(R u53 Z2810 53)⟩,⟨⟨(R u4 Z351 4),Z4170,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 Z1271 121),Z5310,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2200,(R (R Z7596 u64 64) u128 128),Z2200,Z2200⟩,Z3072⟩,⟨⟨Z599,(R Z4761 u78 78),Z599,Z599⟩,⟨Z1485,Z6768,Z1485,Z1485⟩,(R u106 Z2385 106),Z3384⟩,⟨⟨(R Z964 u91 91),(R (R Z4938 u15 15) u79 79),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u114 Z1744 114),(R (R Z7033 u64 64) u128 128),(R u114 Z1744 114),(R u114 Z1744 114)⟩,(R Z2663 u113 113),Z3641⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z3994 u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1151,Z5114,Z1151,Z1151⟩,⟨(R u104 Z2009 104),(R (R Z7342 u64 64) u128 128),(R u104 Z2009 104),(R u104 Z2009 104)⟩,(R u117 Z2848 117)⟩,⟨⟨(R u65 Z418 65),(R Z4334 u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1320,(R Z5430 u91 91),Z1320,Z1320⟩,⟨(R Z2238 u105 105),(R (R Z7666 u64 64) u128 128),(R Z2238 u105 105),(R Z2238 u105 105)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z664,(R Z4797 u78 78),Z664,Z664⟩,⟨Z1519,(R (R Z6817 u64 64) u128 128),Z1519,Z1519⟩,(R u109 Z2441 109),Z3441⟩,⟨⟨(R u68 Z999 68),(R (R (R Z4962 u15 15) u79 79) u91 91),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1805,(R (R Z7081 u64 64) u128 128),Z1805,Z1805⟩,Z2701,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3761,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1010 68),(R (R Z4968 u15 15) u79 79),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1816,Z7115,Z1816,Z1816⟩,(R u114 Z2707 114)⟩,⟨⟨(R u1 Z193 1),(R (R Z4052 u15 15) u79 79),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1160,Z5185,Z1160,Z1160⟩,⟨Z2014,(R (R Z7369 u64 64) u128 128),Z2014,Z2014⟩,(R (R Z2883 u40 40) u64 64)⟩,⟨⟨(R Z436 u105 105),Z4374,(R Z436 u105 105),(R Z436 u105 105)⟩,⟨Z1331,Z5571,Z1331,Z1331⟩,⟨Z2248,(R (R Z7687 u64 64) u128 128),Z2248,Z2248⟩,(R Z3180 u64 64)⟩,⟨⟨Z669,(R (R Z4810 u78 78) u91 91),Z669,Z669⟩,⟨Z1531,Z6829,Z1531,Z1531⟩,Z2458,Z3470⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3827,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1064 117),(R (R Z5003 u15 15) u79 79),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u104 (R u68 Z1862 68) 104),(R (R Z7172 u64 64) u128 128),(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,(R u117 Z2740 117)⟩,⟨⟨Z250,(R (R Z4086 u15 15) u79 79),Z250,Z250⟩,⟨Z1186,(R Z5215 u91 91),Z1186,Z1186⟩,⟨(R u104 Z2073 104),(R (R Z7452 u64 64) u128 128),(R u104 Z2073 104),(R u104 Z2073 104)⟩,(R u57 Z2927 57)⟩,⟨⟨(R Z518 u15 15),Z4658,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1398,Z6553,Z1398,Z1398⟩,⟨(R u106 Z2281 106),Z7750,(R u106 Z2281 106),(R u106 Z2281 106)⟩,Z3254⟩,⟨⟨Z811,(R Z4903 u78 78),Z811,Z811⟩,⟨(R u96 Z1633 96),(R (R Z6900 u64 64) u128 128),(R u96 Z1633 96),(R u96 Z1633 96)⟩,(R u104 Z2495 104),Z3540⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3866,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1102,(R (R Z5040 u15 15) u79 79),Z1102,Z1102⟩,⟨Z1931,Z7238,Z1931,Z1931⟩,(R u117 Z2783 117)⟩,⟨⟨(R Z328 u79 79),(R (R Z4117 u15 15) u79 79),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u96 Z1222 96),Z5259,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R (R u106 (R Z2185 u105 105) 106) u122 122),(R (R Z7565 u64 64) u128 128),(R (R u106 (R Z2185 u105 105) 106) u122 122),(R (R u106 (R Z2185 u105 105) 106) u122 122)⟩,(R u57 Z3014 57)⟩,⟨⟨(R u68 Z574 68),(R (R (R Z4744 u15 15) u78 78) u79 79),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1469,Z6745,Z1469,Z1469⟩,⟨Z2362,(R (R Z7829 u64 64) u128 128),Z2362,Z2362⟩,Z3353⟩,⟨⟨(R u114 Z903 114),(R (R Z4923 u15 15) u79 79),(R u114 Z903 114),(R u114 Z903 114)⟩,⟨Z1659,Z6978,Z1659,Z1659⟩,Z2639,Z3593⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3963,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1124,Z5070,Z1124,Z1124⟩,⟨Z1970,(R (R Z7289 u64 64) u128 128),Z1970,Z1970⟩,(R u53 Z2821 53)⟩,⟨⟨(R u68 Z371 68),Z4200,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1299,Z5338,Z1299,Z1299⟩,⟨Z2212,(R (R Z7626 u64 64) u128 128),Z2212,Z2212⟩,Z3086⟩,⟨⟨Z653,(R Z4772 u78 78),Z653,Z653⟩,⟨(R Z1498 u125 125),Z6783,(R Z1498 u125 125),(R Z1498 u125 125)⟩,Z2406,Z3412⟩,⟨⟨Z970,(R (R Z4947 u15 15) u79 79),Z970,Z970⟩,⟨Z1765,(R (R Z7052 u64 64) u128 128),Z1765,Z1765⟩,Z2674,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3786,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u68 Z1016 68),(R (R Z4975 u15 15) u79 79),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1827 4),Z7123,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u53 Z2721 53)⟩,⟨⟨(R u65 Z207 65),(R (R Z4058 u15 15) u79 79),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1164,(R Z5193 u91 91),Z1164,Z1164⟩,⟨(R u104 Z2058 104),(R (R Z7397 u64 64) u128 128),(R u104 Z2058 104),(R u104 Z2058 104)⟩,(R u104 Z2897 104)⟩,⟨⟨(R Z462 u42 42),Z4478,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R Z1339 u122 122),Z5661,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2267,Z7702,Z2267,Z2267⟩,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨Z676,(R Z4825 u78 78),Z676,Z676⟩,⟨(R Z1551 u78 78),Z6844,(R Z1551 u78 78),(R Z1551 u78 78)⟩,(R Z2477 u64 64),Z3489⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3833,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1070,(R (R Z5009 u15 15) u79 79),Z1070,Z1070⟩,⟨(R u53 Z1874 53),Z7189,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u117 Z2751 117)⟩,⟨⟨(R Z276 u78 78),(R (R Z4094 u15 15) u79 79),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R Z1203 u32 32),Z5223,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u104 Z2079 104),Z7483,(R u104 Z2079 104),(R u104 Z2079 104)⟩,(R u57 Z2947 57)⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z4718,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R Z1415 u32 32),Z6714,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2287,Z7760,Z2287,Z2287⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u65 Z845 65),(R (R Z4907 u15 15) u79 79),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u96 Z1638 96),Z6919,(R u96 Z1638 96),(R u96 Z1638 96)⟩,(R u57 (R u53 Z2524 53) 57),Z3550⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3875,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1108,(R (R Z5049 u15 15) u79 79),Z1108,Z1108⟩,⟨(R Z1946 u40 40),(R (R Z7247 u64 64) u128 128),(R Z1946 u40 40),(R Z1946 u40 40)⟩,(R u117 Z2787 117)⟩,⟨⟨(R Z333 u79 79),Z4122,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1231,Z5283,Z1231,Z1231⟩,⟨Z2190,Z7576,Z2190,Z2190⟩,(R u121 Z3028 121)⟩,⟨⟨(R u68 Z583 68),(R (R (R Z4749 u15 15) u78 78) u79 79),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1473,Z6751,Z1473,Z1473⟩,⟨(R (R Z2370 u42 42) u45 45),(R (R Z7850 u64 64) u128 128),(R (R Z2370 u42 42) u45 45),(R (R Z2370 u42 42) u45 45)⟩,Z3368⟩,⟨⟨Z928,(R (R Z4930 u15 15) u79 79),Z928,Z928⟩,⟨(R u65 Z1689 65),Z6997,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2648,Z3609⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z3978 u78 78),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1128,Z5081,Z1128,Z1128⟩,⟨Z1995,Z7297,Z1995,Z1995⟩,(R u117 Z2835 117)⟩,⟨⟨(R u104 (R u68 Z378 68) 104),Z4246,(R u104 (R u68 Z378 68) 104),(R u104 (R u68 Z378 68) 104)⟩,⟨Z1310,Z5401,Z1310,Z1310⟩,⟨Z2223,(R (R Z7632 u64 64) u128 128),Z2223,Z2223⟩,(R (R Z3099 u122 122) u128 128)⟩,⟨⟨Z657,(R (R Z4784 u78 78) u91 91),Z657,Z657⟩,⟨Z1506,Z6798,Z1506,Z1506⟩,(R (R Z2423 u15 15) u45 45),Z3420⟩,⟨⟨(R u4 Z980 4),(R (R Z4951 u15 15) u79 79),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1782,Z7064,Z1782,Z1782⟩,(R Z2690 u50 50),Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3794,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u53 Z1038 53),(R (R Z4991 u15 15) u79 79),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1838 4),Z7133,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u53 Z2726 53)⟩,⟨⟨(R u65 Z214 65),(R (R (R Z4064 u15 15) u79 79) u91 91),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1172,Z5199,Z1172,Z1172⟩,⟨(R u104 Z2064 104),Z7424,(R u104 Z2064 104),(R u104 Z2064 104)⟩,(R Z2907 u128 128)⟩,⟨⟨(R u106 Z470 106),Z4506,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1347,Z5736,Z1347,Z1347⟩,⟨(R u106 Z2271 106),Z7724,(R u106 Z2271 106),(R u106 Z2271 106)⟩,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z773,(R Z4855 u78 78),Z773,Z773⟩,⟨Z1568,(R (R Z6868 u64 64) u128 128),Z1568,Z1568⟩,Z2481,Z3501⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3841,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1088,(R (R Z5024 u15 15) u79 79),Z1088,Z1088⟩,⟨(R u117 (R u109 Z1905 109) 117),(R (R Z7201 u64 64) u128 128),(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,(R u53 Z2756 53)⟩,⟨⟨Z281,(R (R Z4104 u15 15) u79 79),Z281,Z281⟩,⟨(R u96 Z1210 96),Z5232,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u57 Z2097 57),(R (R Z7500 u64 64) u128 128),(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u57 Z3000 57)⟩,⟨⟨(R u4 Z554 4),(R (R (R Z4733 u15 15) u78 78) u79 79),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 Z1432 96),Z6722,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u109 Z2330 109),(R (R Z7768 u64 64) u128 128),(R u109 Z2330 109),(R u109 Z2330 109)⟩,Z3317⟩,⟨⟨Z864,(R (R Z4914 u15 15) u79 79),Z864,Z864⟩,⟨(R u96 Z1646 96),Z6941,(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R (R u114 (R Z2607 u113 113) 114) u122 122),Z3577⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3879,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1116,(R (R Z5053 u15 15) u79 79),Z1116,Z1116⟩,⟨(R Z1950 u40 40),Z7253,(R Z1950 u40 40),(R Z1950 u40 40)⟩,(R u53 Z2807 53)⟩,⟨⟨(R u4 Z340 4),Z4142,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u57 Z1248 57),Z5297,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2195,(R (R Z7587 u64 64) u128 128),Z2195,Z2195⟩,(R Z3050 u91 91)⟩,⟨⟨(R u68 Z590 68),(R Z4754 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1478,(R (R Z6763 u64 64) u128 128),Z1478,Z1478⟩,(R u109 (R u106 Z2379 106) 109),Z3376⟩,⟨⟨Z947,(R (R Z4935 u15 15) u79 79),Z947,Z947⟩,⟨(R Z1734 u42 42),(R (R Z7008 u64 64) u128 128),(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R Z2660 u113 113),Z3633⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z3985 u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1137,(R Z5100 u91 91),Z1137,Z1137⟩,⟨(R u104 Z2005 104),(R (R Z7331 u64 64) u128 128),(R u104 Z2005 104),(R u104 Z2005 104)⟩,(R u117 Z2845 117)⟩,⟨⟨(R u1 Z392 1),Z4306,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1316,(R Z5424 u91 91),Z1316,Z1316⟩,⟨Z2235,Z7656,Z2235,Z2235⟩,(R (R Z3104 u122 122) u128 128)⟩,⟨⟨Z661,(R Z4790 u78 78),Z661,Z661⟩,⟨Z1510,Z6806,Z1510,Z1510⟩,Z2433,Z3427⟩,⟨⟨(R u4 Z987 4),(R (R (R Z4957 u15 15) u79 79) u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1799,Z7077,Z1799,Z1799⟩,Z2698,Z3727⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3806,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 Z1056 117),(R (R Z4998 u15 15) u79 79),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1854 68),(R (R Z7166 u64 64) u128 128),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u53 Z2732 53)⟩,⟨⟨Z228,(R (R Z4068 u15 15) u79 79),Z228,Z228⟩,⟨Z1179,Z5206,Z1179,Z1179⟩,⟨(R u104 Z2068 104),Z7439,(R u104 Z2068 104),(R u104 Z2068 104)⟩,(R u57 Z2918 57)⟩,⟨⟨Z493,Z4606,Z493,Z493⟩,⟨Z1364,(R (R Z6025 u64 64) u128 128),Z1364,Z1364⟩,⟨Z2276,(R (R Z7731 u64 64) u128 128),Z2276,Z2276⟩,(R Z3233 u64 64)⟩,⟨⟨(R Z784 u32 32),(R Z4896 u78 78),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u96 Z1583 96),(R (R Z6882 u64 64) u128 128),(R u96 Z1583 96),(R u96 Z1583 96)⟩,Z2487,Z3531⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3860,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1097,(R (R Z5028 u15 15) u79 79),Z1097,Z1097⟩,⟨(R u117 Z1913 117),Z7220,(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u53 Z2763 53)⟩,⟨⟨(R Z306 u15 15),(R (R Z4113 u15 15) u79 79),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R u96 Z1216 96),Z5251,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u106 Z2177 106),Z7522,(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R u57 Z3010 57)⟩,⟨⟨(R u4 Z561 4),(R (R (R Z4737 u15 15) u78 78) u79 79),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u96 Z1439 96),Z6734,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R (R u109 Z2345 109) u125 125),(R (R Z7795 u64 64) u128 128),(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,Z3339⟩,⟨⟨Z892,(R (R Z4919 u15 15) u79 79),Z892,Z892⟩,⟨(R (R u96 Z1655 96) u128 128),Z6967,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,Z2613,Z3585⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3883,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1120,Z5059,Z1120,Z1120⟩,⟨(R u104 Z1963 104),(R (R Z7264 u64 64) u128 128),(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R u53 Z2817 53)⟩,⟨⟨(R u68 Z361 68),Z4178,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1279 121),Z5311,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2202,Z7601,Z2202,Z2202⟩,(R Z3073 u64 64)⟩,⟨⟨(R (R Z621 u15 15) u45 45),(R Z4765 u78 78),(R (R Z621 u15 15) u45 45),(R (R Z621 u15 15) u45 45)⟩,⟨Z1487,Z6769,Z1487,Z1487⟩,(R u106 Z2386 106),Z3385⟩,⟨⟨Z966,(R (R Z4940 u15 15) u79 79),Z966,Z966⟩,⟨(R u114 (R u106 Z1746 106) 114),(R (R Z7035 u64 64) u128 128),(R u114 (R u106 Z1746 106) 114),(R u114 (R u106 Z1746 106) 114)⟩,(R Z2665 u113 113),Z3642⟩⟩,⟨⟨⟨Z175,(R Z4042 u78 78),Z175,Z175⟩,⟨Z1155,Z5135,Z1155,Z1155⟩,⟨(R u104 Z2010 104),Z7343,(R u104 Z2010 104),(R u104 Z2010 104)⟩,Z2857⟩,⟨⟨(R u65 Z421 65),(R Z4342 u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1322,(R Z5476 u91 91),Z1322,Z1322⟩,⟨(R Z2239 u105 105),(R (R Z7672 u64 64) u128 128),(R Z2239 u105 105),(R Z2239 u105 105)⟩,Z3158⟩,⟨⟨Z665,(R Z4798 u78 78),Z665,Z665⟩,⟨Z1520,Z6819,Z1520,Z1520⟩,Z2444,Z3445⟩,⟨⟨(R u68 Z1002 68),(R (R (R Z4963 u15 15) u79 79) u91 91),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1808,Z7086,Z1808,Z1808⟩,(R u114 Z2703 114),Z3750⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3762,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z1012 68),(R (R Z4970 u15 15) u79 79),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1817,(R (R Z7117 u64 64) u128 128),Z1817,Z1817⟩,Z2709⟩,⟨⟨Z199,(R (R Z4054 u15 15) u79 79),Z199,Z199⟩,⟨Z1161,Z5188,Z1161,Z1161⟩,⟨Z2021,(R (R Z7391 u64 64) u128 128),Z2021,Z2021⟩,(R u104 Z2891 104)⟩,⟨⟨Z440,Z4406,Z440,Z440⟩,⟨(R Z1336 u122 122),Z5584,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2259,Z7688,Z2259,Z2259⟩,(R Z3181 u64 64)⟩,⟨⟨Z670,(R (R Z4811 u78 78) u91 91),Z670,Z670⟩,⟨(R u96 Z1537 96),Z6836,(R u96 Z1537 96),(R u96 Z1537 96)⟩,Z2461,Z3471⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3828,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1065 117),(R (R Z5005 u15 15) u79 79),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u104 (R u68 Z1863 68) 104),Z7175,(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,(R u117 Z2741 117)⟩,⟨⟨Z254,(R (R Z4087 u15 15) u79 79),Z254,Z254⟩,⟨Z1192,(R Z5219 u91 91),Z1192,Z1192⟩,⟨(R u104 Z2076 104),(R (R Z7460 u64 64) u128 128),(R u104 Z2076 104),(R u104 Z2076 104)⟩,(R u57 Z2929 57)⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4694,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1403,(R (R Z6565 u64 64) u128 128),Z1403,Z1403⟩,⟨(R u106 Z2282 106),Z7751,(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3256⟩,⟨⟨(R u1 Z814 1),(R (R Z4904 u15 15) u79 79),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u96 Z1634 96),Z6903,(R u96 Z1634 96),(R u96 Z1634 96)⟩,(R u104 Z2498 104),Z3543⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3868,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1103,(R (R Z5041 u15 15) u79 79),Z1103,Z1103⟩,⟨Z1942,Z7241,Z1942,Z1942⟩,(R u117 (R u114 Z2784 114) 117)⟩,⟨⟨(R Z329 u79 79),(R (R Z4118 u15 15) u79 79),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u96 Z1223 96),Z5261,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R (R u106 (R Z2186 u105 105) 106) u122 122),Z7567,(R (R u106 (R Z2186 u105 105) 106) u122 122),(R (R u106 (R Z2186 u105 105) 106) u122 122)⟩,(R u57 Z3015 57)⟩,⟨⟨(R u68 Z577 68),(R (R (R Z4746 u15 15) u78 78) u79 79),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1470,(R (R Z6747 u64 64) u128 128),Z1470,Z1470⟩,⟨Z2363,(R (R Z7831 u64 64) u128 128),Z2363,Z2363⟩,Z3355⟩,⟨⟨(R u114 Z908 114),(R (R Z4925 u15 15) u79 79),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R u1 Z1663 1),Z6979,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2645,Z3594⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R (R Z3973 u15 15) u78 78) u79 79),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1125,Z5074,Z1125,Z1125⟩,⟨Z1975,(R (R Z7291 u64 64) u128 128),Z1975,Z1975⟩,(R u53 Z2822 53)⟩,⟨⟨(R u68 Z372 68),Z4206,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1300,Z5339,Z1300,Z1300⟩,⟨Z2220,Z7627,Z2220,Z2220⟩,Z3087⟩,⟨⟨Z654,(R Z4773 u78 78),Z654,Z654⟩,⟨(R Z1499 u125 125),Z6789,(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2407,Z3413⟩,⟨⟨(R u4 Z973 4),(R (R Z4948 u15 15) u79 79),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1770,Z7053,Z1770,Z1770⟩,Z2675,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3787,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1023,(R (R Z4976 u15 15) u79 79),Z1023,Z1023⟩,⟨(R u4 Z1828 4),Z7125,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u53 Z2722 53)⟩,⟨⟨(R u65 Z208 65),(R (R Z4060 u15 15) u79 79),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1165,Z5194,Z1165,Z1165⟩,⟨(R u104 Z2059 104),Z7414,(R u104 Z2059 104),(R u104 Z2059 104)⟩,Z2898⟩,⟨⟨(R Z464 u42 42),Z4488,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R Z1340 u122 122),Z5689,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R Z2268 u42 42),(R (R Z7704 u64 64) u128 128),(R Z2268 u42 42),(R Z2268 u42 42)⟩,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨Z677,(R Z4844 u78 78),Z677,Z677⟩,⟨Z1553,Z6845,Z1553,Z1553⟩,(R (R Z2478 u40 40) u64 64),Z3493⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3835,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1076,(R (R Z5010 u15 15) u79 79),Z1076,Z1076⟩,⟨(R Z1893 u45 45),Z7191,(R Z1893 u45 45),(R Z1893 u45 45)⟩,(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩,⟨⟨Z277,(R (R Z4095 u15 15) u79 79),Z277,Z277⟩,⟨(R Z1206 u32 32),Z5226,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u104 Z2080 104),(R (R Z7485 u64 64) u128 128),(R u104 Z2080 104),(R u104 Z2080 104)⟩,(R u57 Z2950 57)⟩,⟨⟨Z546,Z4722,Z546,Z546⟩,⟨(R Z1419 u32 32),Z6716,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2293,(R (R Z7762 u64 64) u128 128),Z2293,Z2293⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u65 Z849 65),(R (R Z4909 u15 15) u79 79),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u96 Z1640 96),Z6923,(R u96 Z1640 96),(R u96 Z1640 96)⟩,(R u57 (R u53 Z2525 53) 57),Z3566⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3876,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1110,(R (R Z5050 u15 15) u79 79),Z1110,Z1110⟩,⟨(R Z1947 u40 40),Z7248,(R Z1947 u40 40),(R Z1947 u40 40)⟩,(R u117 Z2788 117)⟩,⟨⟨Z334,Z4126,Z334,Z334⟩,⟨Z1235,Z5293,Z1235,Z1235⟩,⟨Z2191,(R (R Z7577 u64 64) u128 128),Z2191,Z2191⟩,(R u121 Z3036 121)⟩,⟨⟨(R u68 Z586 68),(R (R (R Z4750 u15 15) u78 78) u79 79),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1474,Z6754,Z1474,Z1474⟩,⟨(R u109 (R u106 Z2375 106) 109),(R (R Z7851 u64 64) u128 128),(R u109 (R u106 Z2375 106) 109),(R u109 (R u106 Z2375 106) 109)⟩,Z3372⟩,⟨⟨Z935,(R (R Z4932 u15 15) u79 79),Z935,Z935⟩,⟨(R u65 Z1698 65),(R (R Z7000 u64 64) u128 128),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2649,Z3613⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z3981 u78 78),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1129,Z5086,Z1129,Z1129⟩,⟨(R Z1998 u40 40),(R (R Z7306 u64 64) u128 128),(R Z1998 u40 40),(R Z1998 u40 40)⟩,(R u117 Z2836 117)⟩,⟨⟨(R u104 (R u68 Z379 68) 104),Z4266,(R u104 (R u68 Z379 68) 104),(R u104 (R u68 Z379 68) 104)⟩,⟨Z1311,Z5408,Z1311,Z1311⟩,⟨Z2224,Z7641,Z2224,Z2224⟩,(R (R Z3100 u122 122) u128 128)⟩,⟨⟨Z658,(R Z4785 u78 78),Z658,Z658⟩,⟨Z1507,Z6799,Z1507,Z1507⟩,(R u109 Z2428 109),Z3422⟩,⟨⟨(R u4 Z982 4),(R (R (R Z4952 u15 15) u79 79) u91 91),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1787,(R (R Z7067 u64 64) u128 128),Z1787,Z1787⟩,(R u114 Z2693 114),Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3797,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u53 Z1041 53),(R (R Z4993 u15 15) u79 79),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1848 68),(R (R Z7136 u64 64) u128 128),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u53 Z2728 53)⟩,⟨⟨(R u65 Z218 65),(R (R Z4065 u15 15) u79 79),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1176,Z5201,Z1176,Z1176⟩,⟨(R u104 Z2065 104),Z7429,(R u104 Z2065 104),(R u104 Z2065 104)⟩,(R u57 Z2914 57)⟩,⟨⟨(R u106 Z476 106),Z4546,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1349,Z5745,Z1349,Z1349⟩,⟨(R u106 Z2272 106),(R (R Z7726 u64 64) u128 128),(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3211⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R Z4857 u78 78),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨Z1571,(R (R Z6877 u64 64) u128 128),Z1571,Z1571⟩,(R u104 Z2482 104),Z3503⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3854,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1090,(R (R Z5025 u15 15) u79 79),Z1090,Z1090⟩,⟨(R u117 Z1907 117),Z7212,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u53 Z2757 53)⟩,⟨⟨Z291,(R (R Z4106 u15 15) u79 79),Z291,Z291⟩,⟨Z1211,Z5233,Z1211,Z1211⟩,⟨(R u57 Z2099 57),(R (R Z7511 u64 64) u128 128),(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u57 Z3001 57)⟩,⟨⟨(R u4 Z555 4),(R (R (R Z4734 u15 15) u78 78) u79 79),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u96 Z1433 96),(R (R Z6730 u64 64) u128 128),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u109 Z2336 109),(R (R Z7781 u64 64) u128 128),(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3319⟩,⟨⟨Z885,(R (R Z4916 u15 15) u79 79),Z885,Z885⟩,⟨(R u96 Z1649 96),(R (R Z6945 u64 64) u128 128),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R (R u114 (R Z2608 u113 113) 114) u122 122),Z3579⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3880,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1117,(R (R Z5054 u15 15) u79 79),Z1117,Z1117⟩,⟨(R u104 Z1954 104),Z7254,(R u104 Z1954 104),(R u104 Z1954 104)⟩,(R u53 Z2808 53)⟩,⟨⟨(R u4 Z345 4),Z4154,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 Z1268 121),Z5305,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2196,Z7588,Z2196,Z2196⟩,Z3052⟩,⟨⟨(R u68 Z592 68),(R Z4756 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1479,Z6764,Z1479,Z1479⟩,(R u109 (R u106 Z2380 106) 109),Z3378⟩,⟨⟨Z950,(R (R Z4936 u15 15) u79 79),Z950,Z950⟩,⟨(R (R Z1736 u42 42) u50 50),(R (R Z7021 u64 64) u128 128),(R (R Z1736 u42 42) u50 50),(R (R Z1736 u42 42) u50 50)⟩,(R Z2661 u113 113),Z3637⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z3987 u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1143,Z5112,Z1143,Z1143⟩,⟨(R u104 Z2007 104),Z7333,(R u104 Z2007 104),(R u104 Z2007 104)⟩,(R u117 Z2846 117)⟩,⟨⟨(R u1 Z398 1),(R Z4314 u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1317,(R Z5428 u91 91),Z1317,Z1317⟩,⟨(R Z2236 u105 105),Z7657,(R Z2236 u105 105),(R Z2236 u105 105)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z662,(R Z4792 u78 78),Z662,Z662⟩,⟨Z1517,Z6808,Z1517,Z1517⟩,(R u109 Z2438 109),Z3428⟩,⟨⟨(R u4 Z989 4),(R (R (R Z4959 u15 15) u79 79) u91 91),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1802,Z7078,Z1802,Z1802⟩,Z2699,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3808,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1058 117),(R (R Z4999 u15 15) u79 79),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u104 (R u68 Z1857 68) 104),Z7167,(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,(R u53 Z2735 53)⟩,⟨⟨Z236,(R (R Z4076 u15 15) u79 79),Z236,Z236⟩,⟨Z1180,Z5207,Z1180,Z1180⟩,⟨(R u104 Z2070 104),Z7441,(R u104 Z2070 104),(R u104 Z2070 104)⟩,(R u57 Z2920 57)⟩,⟨⟨(R Z514 u15 15),Z4614,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1365,Z6217,Z1365,Z1365⟩,⟨Z2278,(R (R Z7740 u64 64) u128 128),Z2278,Z2278⟩,(R Z3234 u64 64)⟩,⟨⟨(R u96 Z803 96),(R Z4899 u78 78),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u96 Z1588 96),(R (R Z6883 u64 64) u128 128),(R u96 Z1588 96),(R u96 Z1588 96)⟩,(R u104 Z2489 104),Z3534⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3861,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1098,(R (R Z5037 u15 15) u79 79),Z1098,Z1098⟩,⟨(R u117 (R u109 Z1914 109) 117),(R (R Z7226 u64 64) u128 128),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,(R u117 (R u114 Z2780 114) 117)⟩,⟨⟨Z310,(R (R Z4114 u15 15) u79 79),Z310,Z310⟩,⟨(R u96 Z1217 96),Z5253,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u106 Z2180 106),(R (R Z7530 u64 64) u128 128),(R u106 Z2180 106),(R u106 Z2180 106)⟩,(R u57 Z3011 57)⟩,⟨⟨(R u4 Z563 4),(R (R (R Z4739 u15 15) u78 78) u79 79),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1444 u91 91),Z6737,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R (R u109 (R Z2346 u105 105) 109) u125 125),(R (R Z7796 u64 64) u128 128),(R (R u109 (R Z2346 u105 105) 109) u125 125),(R (R u109 (R Z2346 u105 105) 109) u125 125)⟩,Z3341⟩,⟨⟨Z895,(R (R Z4920 u15 15) u79 79),Z895,Z895⟩,⟨(R (R u96 Z1656 96) u128 128),Z6968,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,Z2623,Z3586⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3884,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1121,Z5061,Z1121,Z1121⟩,⟨(R u104 Z1964 104),(R (R Z7277 u64 64) u128 128),(R u104 Z1964 104),(R u104 Z1964 104)⟩,(R u53 Z2818 53)⟩,⟨⟨(R u68 Z365 68),Z4182,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 Z1280 121),Z5312,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2204,Z7602,Z2204,Z2204⟩,(R Z3074 u64 64)⟩,⟨⟨(R u109 Z644 109),(R Z4767 u78 78),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R Z1495 u125 125),Z6775,(R Z1495 u125 125),(R Z1495 u125 125)⟩,Z2388,Z3386⟩,⟨⟨(R Z967 u91 91),(R (R Z4941 u15 15) u79 79),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u106 Z1749 106),(R (R Z7036 u64 64) u128 128),(R u106 Z1749 106),(R u106 Z1749 106)⟩,Z2666,Z3647⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4044 u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1156,Z5146,Z1156,Z1156⟩,⟨(R u104 Z2011 104),(R (R Z7352 u64 64) u128 128),(R u104 Z2011 104),(R u104 Z2011 104)⟩,Z2859⟩,⟨⟨(R u65 Z424 65),(R Z4354 u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1325,(R Z5493 u91 91),Z1325,Z1325⟩,⟨(R Z2241 u105 105),(R (R Z7681 u64 64) u128 128),(R Z2241 u105 105),(R Z2241 u105 105)⟩,Z3177⟩,⟨⟨Z666,(R (R Z4799 u78 78) u91 91),Z666,Z666⟩,⟨(R u96 Z1527 96),Z6820,(R u96 Z1527 96),(R u96 Z1527 96)⟩,(R Z2452 u79 79),Z3446⟩,⟨⟨(R u68 Z1004 68),(R (R (R Z4964 u15 15) u79 79) u91 91),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1813,Z7098,Z1813,Z1813⟩,(R u114 Z2704 114),Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3763,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1013 68),(R (R Z4972 u15 15) u79 79),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1818,Z7118,Z1818,Z1818⟩,Z2710⟩,⟨⟨(R u65 Z202 65),(R (R Z4055 u15 15) u79 79),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1162,Z5190,Z1162,Z1162⟩,⟨Z2029,(R (R Z7394 u64 64) u128 128),Z2029,Z2029⟩,Z2892⟩,⟨⟨Z446,Z4410,Z446,Z446⟩,⟨(R Z1337 u122 122),Z5585,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R Z2264 u42 42),Z7690,(R Z2264 u42 42),(R Z2264 u42 42)⟩,(R Z3182 u64 64)⟩,⟨⟨Z671,(R Z4823 u78 78),Z671,Z671⟩,⟨(R u96 Z1539 96),(R (R Z6838 u64 64) u128 128),(R u96 Z1539 96),(R u96 Z1539 96)⟩,Z2467,Z3472⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3829,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1067 117),(R (R Z5007 u15 15) u79 79),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1864 68),Z7179,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u117 Z2744 117)⟩,⟨⟨Z270,(R (R Z4088 u15 15) u79 79),Z270,Z270⟩,⟨Z1195,(R Z5220 u91 91),Z1195,Z1195⟩,⟨(R u104 Z2077 104),(R (R Z7473 u64 64) u128 128),(R u104 Z2077 104),(R u104 Z2077 104)⟩,(R u121 Z2938 121)⟩,⟨⟨(R Z543 u91 91),Z4702,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1404,(R (R Z6567 u64 64) u128 128),Z1404,Z1404⟩,⟨(R u106 Z2284 106),(R (R Z7753 u64 64) u128 128),(R u106 Z2284 106),(R u106 Z2284 106)⟩,Z3257⟩,⟨⟨(R u65 Z840 65),(R (R Z4905 u15 15) u79 79),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u96 Z1635 96),Z6910,(R u96 Z1635 96),(R u96 Z1635 96)⟩,(R Z2503 u128 128),Z3545⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3873,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1105,(R (R Z5047 u15 15) u79 79),Z1105,Z1105⟩,⟨Z1944,Z7243,Z1944,Z1944⟩,(R u117 (R u114 Z2785 114) 117)⟩,⟨⟨Z330,(R (R Z4119 u15 15) u79 79),Z330,Z330⟩,⟨(R u96 Z1226 96),Z5263,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R (R u106 (R Z2187 u105 105) 106) u122 122),Z7574,(R (R u106 (R Z2187 u105 105) 106) u122 122),(R (R u106 (R Z2187 u105 105) 106) u122 122)⟩,(R u121 Z3026 121)⟩,⟨⟨(R u68 Z580 68),(R (R (R Z4747 u15 15) u78 78) u79 79),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1471,Z6748,Z1471,Z1471⟩,⟨Z2364,(R (R Z7845 u64 64) u128 128),Z2364,Z2364⟩,Z3357⟩,⟨⟨Z911,(R (R Z4926 u15 15) u79 79),Z911,Z911⟩,⟨(R u1 Z1668 1),(R (R Z6981 u64 64) u128 128),(R u1 Z1668 1),(R u1 Z1668 1)⟩,Z2646,Z3596⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R (R Z3975 u15 15) u78 78) u79 79),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1126,Z5077,Z1126,Z1126⟩,⟨Z1977,(R (R Z7292 u64 64) u128 128),Z1977,Z1977⟩,(R u117 Z2833 117)⟩,⟨⟨(R u104 (R u68 Z373 68) 104),Z4238,(R u104 (R u68 Z373 68) 104),(R u104 (R u68 Z373 68) 104)⟩,⟨Z1302,Z5371,Z1302,Z1302⟩,⟨Z2221,(R (R Z7629 u64 64) u128 128),Z2221,Z2221⟩,Z3088⟩,⟨⟨Z655,(R Z4775 u78 78),Z655,Z655⟩,⟨Z1500,Z6790,Z1500,Z1500⟩,Z2409,Z3417⟩,⟨⟨(R u4 Z976 4),(R (R Z4949 u15 15) u79 79),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1771,Z7057,Z1771,Z1771⟩,Z2683,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3789,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u53 Z1027 53),(R (R Z4977 u15 15) u79 79),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1833 4),(R (R Z7127 u64 64) u128 128),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u53 Z2724 53)⟩,⟨⟨(R u65 Z212 65),(R (R (R Z4062 u15 15) u79 79) u91 91),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1166,Z5196,Z1166,Z1166⟩,⟨(R u104 Z2061 104),Z7418,(R u104 Z2061 104),(R u104 Z2061 104)⟩,(R u104 Z2901 104)⟩,⟨⟨(R Z466 u42 42),Z4498,(R Z466 u42 42),(R Z466 u42 42)⟩,⟨Z1343,Z5691,Z1343,Z1343⟩,⟨(R u106 Z2269 106),Z7713,(R u106 Z2269 106),(R u106 Z2269 106)⟩,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨Z758,(R Z4845 u78 78),Z758,Z758⟩,⟨Z1564,(R (R Z6847 u64 64) u128 128),Z1564,Z1564⟩,(R (R Z2479 u40 40) u64 64),Z3495⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3837,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1079,(R (R Z5011 u15 15) u79 79),Z1079,Z1079⟩,⟨(R u117 Z1900 117),Z7193,(R u117 Z1900 117),(R u117 Z1900 117)⟩,Z2753⟩,⟨⟨(R Z279 u78 78),(R (R Z4096 u15 15) u79 79),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R Z1207 u32 32),Z5228,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u104 Z2081 104),(R (R Z7487 u64 64) u128 128),(R u104 Z2081 104),(R u104 Z2081 104)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u4 Z548 4),Z4726,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1420 u32 32),Z6718,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u109 Z2323 109),(R (R Z7765 u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u65 Z851 65),(R (R Z4910 u15 15) u79 79),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u96 Z1643 96),(R (R Z6931 u64 64) u128 128),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u114 Z2598 114),Z3574⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3877,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1113,(R (R Z5051 u15 15) u79 79),Z1113,Z1113⟩,⟨(R Z1948 u40 40),Z7250,(R Z1948 u40 40),(R Z1948 u40 40)⟩,(R u117 Z2789 117)⟩,⟨⟨(R u4 Z335 4),(R Z4130 u91 91),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u57 Z1239 57),Z5295,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2193,Z7578,Z2193,Z2193⟩,(R u121 Z3037 121)⟩,⟨⟨(R u68 Z587 68),(R Z4751 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1475,Z6755,Z1475,Z1475⟩,⟨(R u109 Z2376 109),(R (R Z7852 u64 64) u128 128),(R u109 Z2376 109),(R u109 Z2376 109)⟩,Z3373⟩,⟨⟨Z938,(R (R Z4933 u15 15) u79 79),Z938,Z938⟩,⟨(R (R Z1706 u105 105) u113 113),Z7005,(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,Z2658,Z3620⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z3982 u78 78),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1134,Z5087,Z1134,Z1134⟩,⟨(R Z2001 u40 40),(R (R Z7319 u64 64) u128 128),(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R u117 Z2843 117)⟩,⟨⟨Z387,Z4298,Z387,Z387⟩,⟨Z1312,Z5413,Z1312,Z1312⟩,⟨Z2233,(R (R Z7642 u64 64) u128 128),Z2233,Z2233⟩,(R (R Z3101 u122 122) u128 128)⟩,⟨⟨Z659,(R Z4787 u78 78),Z659,Z659⟩,⟨Z1508,Z6803,Z1508,Z1508⟩,(R u109 Z2429 109),Z3424⟩,⟨⟨(R u4 Z984 4),(R (R (R Z4954 u15 15) u79 79) u91 91),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1789,Z7071,Z1789,Z1789⟩,(R u114 Z2694 114),Z3725⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3801,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u53 Z1043 53),(R (R Z4995 u15 15) u79 79),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u104 (R u68 Z1851 68) 104),(R (R Z7144 u64 64) u128 128),(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,(R u53 Z2729 53)⟩,⟨⟨(R u65 Z219 65),(R (R Z4066 u15 15) u79 79),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1177,Z5203,Z1177,Z1177⟩,⟨(R u104 Z2066 104),Z7431,(R u104 Z2066 104),(R u104 Z2066 104)⟩,(R u57 Z2916 57)⟩,⟨⟨(R u106 Z482 106),Z4548,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1358,Z5748,Z1358,Z1358⟩,⟨Z2273,Z7727,Z2273,Z2273⟩,Z3231⟩,⟨⟨(R Z780 u15 15),(R Z4874 u78 78),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R (R Z1574 u15 15) u32 32),Z6878,(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,Z2484,Z3527⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3858,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1092,(R (R Z5026 u15 15) u79 79),Z1092,Z1092⟩,⟨(R u117 Z1909 117),(R (R Z7214 u64 64) u128 128),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u53 Z2761 53)⟩,⟨⟨(R Z302 u15 15),(R (R Z4108 u15 15) u79 79),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1212,Z5247,Z1212,Z1212⟩,⟨(R u106 Z2173 106),Z7513,(R u106 Z2173 106),(R u106 Z2173 106)⟩,(R u57 Z3002 57)⟩,⟨⟨(R u4 Z557 4),(R (R (R Z4735 u15 15) u78 78) u79 79),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1436,Z6732,Z1436,Z1436⟩,⟨(R (R u109 (R Z2342 u105 105) 109) u125 125),(R (R Z7790 u64 64) u128 128),(R (R u109 (R Z2342 u105 105) 109) u125 125),(R (R u109 (R Z2342 u105 105) 109) u125 125)⟩,Z3331⟩,⟨⟨(R Z887 u50 50),(R (R Z4917 u15 15) u79 79),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R u96 Z1653 96),(R (R Z6958 u64 64) u128 128),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R (R u114 (R Z2610 u113 113) 114) u122 122),Z3582⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3881,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1118,(R (R Z5055 u15 15) u79 79),Z1118,Z1118⟩,⟨Z1959,(R (R Z7256 u64 64) u128 128),Z1959,Z1959⟩,(R u53 Z2809 53)⟩,⟨⟨(R u4 Z346 4),Z4162,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1270 121),Z5308,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2198,Z7594,Z2198,Z2198⟩,Z3068⟩,⟨⟨Z595,(R Z4757 u78 78),Z595,Z595⟩,⟨Z1481,Z6767,Z1481,Z1481⟩,(R u109 Z2382 109),Z3382⟩,⟨⟨Z956,(R (R (R Z4937 u15 15) u79 79) u91 91),Z956,Z956⟩,⟨(R u106 Z1743 106),(R (R Z7030 u64 64) u128 128),(R u106 Z1743 106),(R u106 Z1743 106)⟩,(R Z2662 u113 113),Z3639⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z3990 u78 78) u91 91),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1146,Z5113,Z1146,Z1146⟩,⟨(R u104 Z2008 104),Z7334,(R u104 Z2008 104),(R u104 Z2008 104)⟩,(R u117 Z2847 117)⟩,⟨⟨(R u65 Z415 65),(R Z4322 u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1319,(R Z5429 u91 91),Z1319,Z1319⟩,⟨(R Z2237 u105 105),(R (R Z7659 u64 64) u128 128),(R Z2237 u105 105),(R Z2237 u105 105)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z663,(R Z4795 u78 78),Z663,Z663⟩,⟨Z1518,Z6809,Z1518,Z1518⟩,(R u109 Z2439 109),Z3430⟩,⟨⟨(R u4 Z990 4),(R (R (R Z4961 u15 15) u79 79) u91 91),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1803,Z7079,Z1803,Z1803⟩,Z2700,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3823,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1059 117),(R (R Z5000 u15 15) u79 79),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1859 68),(R (R Z7169 u64 64) u128 128),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u53 Z2736 53)⟩,⟨⟨Z248,(R (R Z4080 u15 15) u79 79),Z248,Z248⟩,⟨Z1181,(R Z5208 u91 91),Z1181,Z1181⟩,⟨(R u104 Z2071 104),(R (R Z7443 u64 64) u128 128),(R u104 Z2071 104),(R u104 Z2071 104)⟩,(R u57 Z2922 57)⟩,⟨⟨(R Z515 u15 15),Z4616,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1367,(R (R Z6489 u64 64) u128 128),Z1367,Z1367⟩,⟨(R u106 Z2279 106),(R (R Z7747 u64 64) u128 128),(R u106 Z2279 106),(R u106 Z2279 106)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u96 Z804 96),(R Z4900 u78 78),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1594,Z6888,Z1594,Z1594⟩,(R u104 Z2491 104),Z3538⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3862,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1100,(R (R Z5038 u15 15) u79 79),Z1100,Z1100⟩,⟨(R u117 (R u109 Z1917 109) 117),Z7235,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,(R u117 Z2781 117)⟩,⟨⟨Z317,(R (R Z4115 u15 15) u79 79),Z317,Z317⟩,⟨(R u96 Z1219 96),Z5255,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R (R u106 (R Z2183 u105 105) 106) u122 122),(R (R Z7538 u64 64) u128 128),(R (R u106 (R Z2183 u105 105) 106) u122 122),(R (R u106 (R Z2183 u105 105) 106) u122 122)⟩,(R u57 Z3012 57)⟩,⟨⟨(R u4 Z564 4),(R (R (R Z4740 u15 15) u78 78) u79 79),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1447,Z6738,Z1447,Z1447⟩,⟨(R (R u109 (R Z2347 u105 105) 109) u125 125),Z7824,(R (R u109 (R Z2347 u105 105) 109) u125 125),(R (R u109 (R Z2347 u105 105) 109) u125 125)⟩,Z3351⟩,⟨⟨(R u114 Z897 114),(R (R Z4921 u15 15) u79 79),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R (R u96 Z1657 96) u128 128),(R (R Z6970 u64 64) u128 128),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,Z2634,Z3589⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3885,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1122,Z5064,Z1122,Z1122⟩,⟨(R u104 Z1965 104),(R (R Z7286 u64 64) u128 128),(R u104 Z1965 104),(R u104 Z1965 104)⟩,(R u53 Z2819 53)⟩,⟨⟨(R u68 Z366 68),Z4186,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1282 u91 91),(R Z5313 u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2207,(R (R Z7604 u64 64) u128 128),Z2207,Z2207⟩,(R Z3075 u64 64)⟩,⟨⟨(R u109 Z645 109),(R Z4768 u78 78),(R u109 Z645 109),(R u109 Z645 109)⟩,⟨(R Z1496 u125 125),(R (R Z6778 u64 64) u128 128),(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R u106 Z2391 106),Z3388⟩,⟨⟨(R Z968 u91 91),(R (R Z4943 u15 15) u79 79),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u114 (R u106 Z1752 106) 114),Z7038,(R u114 (R u106 Z1752 106) 114),(R u114 (R u106 Z1752 106) 114)⟩,Z2671,Z3651⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4046 u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1157,Z5163,Z1157,Z1157⟩,⟨(R u104 Z2012 104),Z7358,(R u104 Z2012 104),(R u104 Z2012 104)⟩,(R (R Z2880 u40 40) u64 64)⟩,⟨⟨(R u65 Z427 65),(R Z4358 u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1326,(R Z5507 u91 91),Z1326,Z1326⟩,⟨Z2242,(R (R Z7684 u64 64) u128 128),Z2242,Z2242⟩,Z3178⟩,⟨⟨Z667,(R (R Z4804 u78 78) u91 91),Z667,Z667⟩,⟨(R u96 Z1528 96),Z6826,(R u96 Z1528 96),(R u96 Z1528 96)⟩,Z2454,Z3456⟩,⟨⟨(R u68 Z1006 68),(R (R (R Z4965 u15 15) u79 79) u91 91),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1814,(R (R Z7106 u64 64) u128 128),Z1814,Z1814⟩,(R u114 Z2705 114),Z3758⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31509 ok31509)
