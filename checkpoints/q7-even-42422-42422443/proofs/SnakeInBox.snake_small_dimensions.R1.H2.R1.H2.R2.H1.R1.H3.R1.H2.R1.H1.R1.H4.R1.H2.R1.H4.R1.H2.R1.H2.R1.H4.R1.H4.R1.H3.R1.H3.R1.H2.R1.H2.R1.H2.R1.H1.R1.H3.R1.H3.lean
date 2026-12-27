import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s40891 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1007707) (lf 7674701301061115166742) (lf 90117)) (node (lf 3422871587) (lf 981884783385329718) (lf 3422871587) (lf 3422871587)) (node (lf 516151) (lf 963872582892437562) (lf 516151) (lf 516151)) (node (lf 140202833862875) (lf 1022421580024102948) (lf 140202833862875) (lf 140202833862875))) (node (node (lf 1384593) (lf 3326221) (lf 7010591498306157215776) (lf 1384593)) (node (lf 3959791659) (lf 17046683653) (lf 3959791659) (lf 3959791659)) (node (lf 7047028807) (lf 1035953265466703950) (lf 7047028807) (lf 7047028807)) (node (lf 65427989127239) (lf 1022435875420307518) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 5570207763) (lf 3195205) (lf 8191246172719034187814) (lf 5570207763)) (node (lf 11216124826914660876304) (lf 9298077842039919706156) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 62127843418185) (lf 1144034160576233562) (lf 62127843418185) (lf 62127843418185)) (node (lf 1859755) (lf 6493929531958414721038) (lf 1859755) (lf 1859755))) (node (node (lf 12550627467) (lf 3482023) (lf 140752388063326) (lf 12550627467)) (node (lf 105015777091751) (lf 9298194940028278063156) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526963769431) (lf 1022431474555158548) (lf 66526963769431) (lf 66526963769431)) (node (lf 9445818464107209818288) (lf 1153043559927758862) (lf 9445818464107209818288) (lf 9445818464107209818288)))) (node (node (node (lf 1335431) (lf 2089087) (lf 1153049058022850582) (lf 1335431)) (node (lf 99517145063587) (lf 112155421147143) (lf 99517145063587) (lf 99517145063587)) (node (lf 175926021652528) (lf 112158239735884) (lf 175926021652528) (lf 175926021652528)) (node (lf 1585320401054597152) (lf 1044959919260631078) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 11476787339) (lf 3522847) (lf 7969849211738563002400) (lf 11476787339)) (node (lf 11068532859376786292748) (lf 1080983766396960858) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 15638143177) (lf 138552827412566) (lf 15638143177) (lf 15638143177)) (node (lf 62129454243941) (lf 140754334302278) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1243022085866012676) (lf 3211601) (lf 7969849220534656024624) (lf 1243022085866012676)) (node (lf 12550840499) (lf 981879284820557868) (lf 12550840499) (lf 12550840499)) (node (lf 1008921229187940496) (lf 16845865059) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16980517101) (lf 8191048001141289992206) (lf 16980517101) (lf 16980517101))) (node (node (lf 12684894357) (lf 3219847) (lf 8560226107782356140102) (lf 12684894357)) (node (lf 9076653868811560468630) (lf 1008906378532208694) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1794139) (lf 1022435872735952918) (lf 1794139) (lf 1794139)) (node (lf 2007251) (lf 7010591491709087449108) (lf 2007251) (lf 2007251)))) (node (node (node (lf 1351813) (lf 9445881521099733975230) (lf 8191183115727181119514) (lf 1351813)) (node (lf 10847144912192706764806) (lf 126452897726542) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 55530505150531) (lf 9371954907919625748556) (lf 55530505150531) (lf 55530505150531)) (node (lf 141302345441489) (lf 103366441852984) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 13758734477) (lf 3457325) (lf 8191327234213792120864) (lf 13758734477)) (node (lf 8707655931444491223180) (lf 125353386246244) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12249124497688531386436) (lf 131956697071716) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 132506789404901) (lf 1152999579327774732) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 963870385950048390) (lf 3490139) (lf 7674701319752812838968) (lf 963870385950048390)) (node (lf 101716973740197) (lf 918833285265195060) (lf 101716973740197) (lf 101716973740197)) (node (lf 48934106587207) (lf 1022435872064864268) (lf 48934106587207) (lf 48934106587207)) (node (lf 16175194343) (lf 7674593210272011567118) (lf 16175194343) (lf 16175194343))) (node (node (lf 6375612439) (lf 1089543) (lf 6375612439) (lf 6375612439)) (node (lf 833265998702641304) (lf 9298167919530025418806) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 9224371956382669815962) (lf 1022424877887946778) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8389566565) (lf 6789095455934860443670) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 204817) (lf 3260675) (lf 1153043560733065242) (lf 204817)) (node (lf 7046766629) (lf 15301640197) (lf 7046766629) (lf 7046766629)) (node (lf 98530627489893313900199942) (lf 16912449614) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 107598678076773038304280644) (lf 108864268427334) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 5436088337) (lf 3326265) (lf 1153025969217847332) (lf 5436088337)) (node (lf 12819161231) (lf 8043591158634331406380) (lf 12819161231) (lf 12819161231)) (node (lf 15906480325) (lf 981902374564741206) (lf 15906480325) (lf 15906480325)) (node (lf 892971) (lf 8191147079233580695564) (lf 892971) (lf 892971))) (node (node (lf 10805780629) (lf 3424615) (lf 891817192441036862) (lf 10805780629)) (node (lf 9002857885867424759956) (lf 12080578612) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804250415303) (lf 1022425976594284558) (lf 135804250415303) (lf 135804250415303)) (node (lf 141303419363537) (lf 140750105985038) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10551960982613844475918) (lf 1144008871808172039) (lf 10551960982613844475918) (lf 10551960982613844475918)) (node (lf 9224227823600260169882) (lf 102262635085882) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 69825498701911) (lf 1022421579755667488) (lf 69825498701911) (lf 69825498701911)) (node (lf 7986798647) (lf 1153009475603660822) (lf 7986798647) (lf 7986798647))))) (node (node (node (node (lf 548871) (lf 2056411) (lf 8191237156723686408214) (lf 548871)) (node (lf 12013838499) (lf 1080963975053443126) (lf 12013838499) (lf 12013838499)) (node (lf 69823216705591) (lf 8855446063959214129210) (lf 69823216705591) (lf 69823216705591)) (node (lf 1144037465621479638) (lf 1022435873675477028) (lf 1144037465621479638) (lf 1144037465621479638))) (node (node (lf 1646761) (lf 3195157) (lf 8191183119025716002848) (lf 1646761)) (node (lf 11611234467) (lf 981902375571374166) (lf 11611234467) (lf 11611234467)) (node (lf 5973352521) (lf 1144040757645852750) (lf 5973352521) (lf 5973352521)) (node (lf 108203214782563297027211302) (lf 140752723623998) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 12013707411) (lf 3342661) (lf 1153040263003439142) (lf 12013707411)) (node (lf 16174686377) (lf 94566053691436) (lf 16174686377) (lf 16174686377)) (node (lf 62128917192777) (lf 8855473106447699329120) (lf 62128917192777) (lf 62128917192777)) (node (lf 1941613) (lf 7305586271203111387150) (lf 1941613) (lf 1941613))) (node (node (lf 981886983751221386) (lf 3424627) (lf 7969930293024530235454) (lf 981886983751221386)) (node (lf 135802102669479) (lf 9372080995515052818484) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526963769369) (lf 140752723279892) (lf 66526963769369) (lf 66526963769369)) (node (lf 958563) (lf 7969669061156398088212) (lf 958563) (lf 958563)))) (node (node (node (lf 1597579) (lf 14093884496544365527102) (lf 7010483408616565243930) (lf 1597579)) (node (lf 99517413531813) (lf 13691314252) (lf 99517413531813) (lf 99517413531813)) (node (lf 175925618933792) (lf 119860458373196) (lf 175925618933792) (lf 175925618933792)) (node (lf 15101321377) (lf 103365904982064) (lf 15101321377) (lf 15101321377))) (node (node (lf 7453250302387237781643) (lf 3195173) (lf 8191237162221244547104) (lf 7453250302387237781643)) (node (lf 95119232770189) (lf 1144034161180262490) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107537483) (lf 126458467762266) (lf 6107537483) (lf 6107537483)) (node (lf 66528037642343) (lf 140752723771472) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 810731505810817156) (lf 3408215) (lf 1153030368069730352) (lf 810731505810817156)) (node (lf 12282388643) (lf 9371972904725949218860) (lf 12282388643) (lf 12282388643)) (node (lf 8855446076609772716176) (lf 1022401787203895308) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 15906676941) (lf 6789122473134578204686) (lf 15906676941) (lf 15906676941))) (node (node (lf 1548449) (lf 3441021) (lf 1153040265150922822) (lf 1548449)) (node (lf 3825655833) (lf 117659958689846) (lf 3825655833) (lf 3825655833)) (node (lf 12765696389844702937114) (lf 140752723296278) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 2023603) (lf 140750106034196) (lf 2023603) (lf 2023603)))) (node (node (node (lf 188423) (lf 141304359002337) (lf 972880883940524058) (lf 188423)) (node (lf 12282290339) (lf 138547525812302) (lf 12282290339) (lf 12282290339)) (node (lf 11953940561512800755716) (lf 8855473095452583051340) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 9445746397715736690848) (lf 1022425979412856888) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 9961593089371192508422) (lf 3375413) (lf 1153043561135718432) (lf 9961593089371192508422)) (node (lf 11879669927) (lf 1080990363466727526) (lf 11879669927) (lf 11879669927)) (node (lf 114912724082885) (lf 131956831289446) (lf 114912724082885) (lf 114912724082885)) (node (lf 132506789388489) (lf 5903633720499123699724) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 3825410071) (lf 3408225) (lf 1153025970560024632) (lf 3825410071)) (node (lf 103916265447589) (lf 8412634130898297126964) (lf 103916265447589) (lf 103916265447589)) (node (lf 48934106488855) (lf 1022398488803180558) (lf 48934106488855) (lf 48934106488855)) (node (lf 1958119) (lf 8191147080333092323342) (lf 1958119) (lf 1958119))) (node (node (lf 1812127759) (lf 11543814188) (lf 1812127759) (lf 1812127759)) (node (lf 11585104751532957909034) (lf 1135007169977974838) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1794253) (lf 1022439171539320858) (lf 1794253) (lf 1794253)) (node (lf 16980549813) (lf 7969687076654419230742) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 598041) (lf 3547567) (lf 7674584212968361459744) (lf 598041)) (node (lf 89464347826477860678582308) (lf 15435874309) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 98531217821735768159698950) (lf 1080981565829988430) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 130307766132901) (lf 118759873077336) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 11879456911) (lf 3473723) (lf 1153043561404153892) (lf 11879456911)) (node (lf 1071961176731369638) (lf 100067101294636) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 44535523106831) (lf 9298167937122211463254) (lf 44535523106831) (lf 44535523106831)) (node (lf 811083) (lf 999902480765272076) (lf 811083) (lf 811083))) (node (node (lf 14563942553) (lf 3211625) (lf 1044939579771912254) (lf 14563942553)) (node (lf 1499191) (lf 8412697181293080428596) (lf 1499191) (lf 1499191)) (node (lf 122609976631447) (lf 1044959917650018318) (lf 122609976631447) (lf 122609976631447)) (node (lf 132507057856721) (lf 1153025967741452302) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 270353) (lf 12080685108) (lf 270353) (lf 270353)) (node (lf 12685107373) (lf 119859250413626) (lf 12685107373) (lf 12685107373)) (node (lf 8523620447) (lf 1022431475360464928) (lf 8523620447) (lf 8523620447)) (node (lf 17114783927) (lf 846773497035620374) (lf 17114783927) (lf 17114783927))))) (node (node (node (node (lf 286739) (lf 1711436586065756268) (lf 7969930271034297679894) (lf 286739)) (node (lf 1351717) (lf 12482723845) (lf 1351717) (lf 1351717)) (node (lf 140200551866551) (lf 1080966173204283450) (lf 140200551866551) (lf 140200551866551)) (node (lf 1843297) (lf 1022418281623388198) (lf 1843297) (lf 1843297))) (node (node (lf 1812045835) (lf 3326229) (lf 891816091050360864) (lf 1812045835)) (node (lf 1532075) (lf 1080981567373705302) (lf 1532075) (lf 1532075)) (node (lf 14027399367) (lf 139646433427534) (lf 14027399367) (lf 14027399367)) (node (lf 128108608413863) (lf 1022439174357893188) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 14161207443) (lf 3260743) (lf 8191183127821809025072) (lf 14161207443)) (node (lf 1080961228892078224) (lf 125355869110316) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 101553901350691461298454544) (lf 9371981942711529554020) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7584194605) (lf 8559964868217642598414) (lf 7584194605) (lf 7584194605))) (node (node (lf 1319067) (lf 3375481) (lf 1153040264614051902) (lf 1319067)) (node (lf 105015642742935) (lf 7896044233139708969014) (lf 105015642742935) (lf 105015642742935)) (node (lf 12691900407449987383320) (lf 1022408384944848918) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 974931) (lf 6789122476433113088020) (lf 974931) (lf 974931)))) (node (node (node (lf 7158066364012550996100) (lf 141304358953151) (lf 1153009475872096282) (lf 7158066364012550996100)) (node (lf 8412490009117514285188) (lf 1080976069815566412) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13356277955) (lf 131955086458956) (lf 13356277955) (lf 13356277955)) (node (lf 123710025113761) (lf 1022424879364341808) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 9887652990688889487364) (lf 3162407) (lf 7969885240535582031904) (lf 9887652990688889487364)) (node (lf 103915728511117) (lf 1080987064931844192) (lf 103915728511117) (lf 103915728511117)) (node (lf 14698520779) (lf 139652607492186) (lf 14698520779) (lf 14698520779)) (node (lf 66528037642341) (lf 1044959923018727518) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 84023517546404981246148614) (lf 3211609) (lf 1153043562209460272) (lf 84023517546404981246148614)) (node (lf 6863008549520194945170) (lf 1144008871808794668) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 6107586579) (lf 1022413881831981068) (lf 6107586579) (lf 6107586579)) (node (lf 15906480301) (lf 7674566188674247294990) (lf 15906480301) (lf 15906480301))) (node (node (lf 1548429) (lf 3359103) (lf 8191327260602071187536) (lf 1548429)) (node (lf 8120639529) (lf 126456051843126) (lf 8120639529) (lf 8120639529)) (node (lf 14967070923) (lf 1022407285701640218) (lf 14967070923) (lf 14967070923)) (node (lf 1859795) (lf 8191291198819703324692) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1237127) (lf 141304291885296) (lf 7969849208440028119066) (lf 1237127)) (node (lf 8486322021408760414342) (lf 14362402902) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 918844288368394372) (lf 1135019264605880396) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 811043) (lf 1044959920468590648) (lf 811043) (lf 811043))) (node (node (lf 1140973581) (lf 3522869) (lf 1153018272636338212) (lf 1140973581)) (node (lf 11879637135) (lf 1144046255204073479) (lf 11879637135) (lf 11879637135)) (node (lf 112713566560397) (lf 16107110512) (lf 112713566560397) (lf 112713566560397)) (node (lf 8855486620552901755048) (lf 8191048000041778364428) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 5972893717) (lf 3514795) (lf 8191291218610912624696) (lf 5972893717)) (node (lf 134702591025317) (lf 1026919677798498356) (lf 134702591025317) (lf 134702591025317)) (node (lf 103367511432038939215052822) (lf 1022407284896333838) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 13577312605488510992464) (lf 7305739393590442262542) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 6375563279) (lf 1035922479140667399) (lf 6375563279) (lf 6375563279)) (node (lf 94905178124557991190806554) (lf 112162668904506) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 2072781) (lf 140754333941786) (lf 2072781) (lf 2072781)) (node (lf 8523817079) (lf 6493974572352735019030) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1253511) (lf 3227913) (lf 846768000148488224) (lf 1253511)) (node (lf 15637749927) (lf 16107233392) (lf 15637749927) (lf 15637749927)) (node (lf 1035937878814244998) (lf 1008926169741606990) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9003074085041039229124) (lf 138003608993886) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 14026940557) (lf 3375425) (lf 1153018272770555942) (lf 14026940557)) (node (lf 1071961176328683662) (lf 7896044227642150830124) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 100949364644900102929465358) (lf 1144031961552978006) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1958125) (lf 1153040261258608652) (lf 1958125) (lf 1958125))) (node (node (lf 3959644171) (lf 3359083) (lf 140750777450566) (lf 3959644171)) (node (lf 34638307581975) (lf 8412724202890844700724) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804116066455) (lf 1022401787740766228) (lf 135804116066455) (lf 135804116066455)) (node (lf 132507057660081) (lf 8560181040999756775438) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 6509830161) (lf 1135006071204577332) (lf 6509830161) (lf 6509830161)) (node (lf 139100905971885) (lf 131953878499386) (lf 139100905971885) (lf 139100905971885)) (node (lf 69825364451407) (lf 1044959918857977888) (lf 69825364451407) (lf 69825364451407)) (node (lf 66528440164409) (lf 846777895082197014) (lf 66528440164409) (lf 66528440164409))))) (node (node (node (node (lf 1204357) (lf 17249050861) (lf 8560262110191096102934) (lf 1204357)) (node (lf 55528894341157) (lf 1080966174210916410) (lf 55528894341157) (lf 55528894341157)) (node (lf 4228325425) (lf 13690847308) (lf 4228325425) (lf 4228325425)) (node (lf 53332287299617) (lf 1022424878693253158) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 10403029131) (lf 3326231) (lf 1044938478381236256) (lf 10403029131)) (node (lf 1417261) (lf 1144031962157006934) (lf 1417261) (lf 1417261)) (node (lf 14564270277) (lf 125358687682646) (lf 14564270277) (lf 14564270277)) (node (lf 8781695141208057757862) (lf 1022435875957178438) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1220629) (lf 3457357) (lf 936852088397889584) (lf 1220629)) (node (lf 3959873587) (lf 139649520484396) (lf 3959873587) (lf 3959873587)) (node (lf 132505178579089) (lf 1135033558257041510) (lf 132505178579089) (lf 132505178579089)) (node (lf 8389501005) (lf 846761401870663694) (lf 8389501005) (lf 8389501005))) (node (node (lf 12684845197) (lf 3473785) (lf 1153035866970128452) (lf 12684845197)) (node (lf 9076653869361651925158) (lf 112162400469046) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123159866687640) (lf 124807187447830) (lf 123159866687640) (lf 123159866687640)) (node (lf 111830139851395718072385586) (lf 7969714097152671875092) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 303109) (lf 140204310257855) (lf 1153018271965249562) (lf 303109)) (node (lf 1368103) (lf 1105998) (lf 1368103) (lf 1368103)) (node (lf 14161600707) (lf 8855401037858544992332) (lf 14161600707) (lf 14161600707)) (node (lf 15101272225) (lf 1130525564072607792) (lf 15101272225) (lf 15101272225))) (node (node (lf 11610988683) (lf 3326247) (lf 7969930276531855818784) (lf 11610988683)) (node (lf 130303739076749) (lf 1035953267547095140) (lf 130303739076749) (lf 130303739076749)) (node (lf 981896882577490058) (lf 15033368672) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 66528037642281) (lf 140754334580840) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 819738705199775878) (lf 3359067) (lf 936852088934760504) (lf 819738705199775878)) (node (lf 11363716797751741530132) (lf 8043600170231632674868) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 14698569923) (lf 1022421578413490188) (lf 14698569923) (lf 14698569923)) (node (lf 7584211023) (lf 1153009475066789902) (lf 7584211023) (lf 7584211023))) (node (node (lf 4228128795) (lf 3473791) (lf 1153049061915164752) (lf 4228128795)) (node (lf 101717107974297) (lf 139650191573046) (lf 101717107974297) (lf 101717107974297)) (node (lf 14698504347) (lf 103364428587034) (lf 14698504347) (lf 14698504347)) (node (lf 2007157) (lf 1153049057888632852) (lf 2007157) (lf 2007157)))) (node (node (node (lf 204807) (lf 141304157569248) (lf 7969930273233320935450) (lf 204807)) (node (lf 3825541159) (lf 14630838362) (lf 3825541159) (lf 3825541159)) (node (lf 1026932878649892996) (lf 15301640270) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1859747) (lf 124807321976894) (lf 1859747) (lf 1859747))) (node (node (lf 2214731789) (lf 3473719) (lf 1153022670682914852) (lf 2214731789)) (node (lf 16040468623) (lf 7527082324569524437036) (lf 16040468623) (lf 16040468623)) (node (lf 114912724033677) (lf 17046683768) (lf 114912724033677) (lf 114912724033677)) (node (lf 909421) (lf 7010483400919983849484) (lf 909421) (lf 909421))) (node (node (lf 10268893333) (lf 3424613) (lf 1153040264211398712) (lf 10268893333)) (node (lf 134702859460757) (lf 119858847760436) (lf 134702859460757) (lf 134702859460757)) (node (lf 119311441748119) (lf 103363623280654) (lf 119311441748119) (lf 119311441748119)) (node (lf 13577312604388730732592) (lf 936852086116188174) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 6375858199) (lf 94566053412871) (lf 6375858199) (lf 6375858199)) (node (lf 9224227824150620029098) (lf 12482887738) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332690034767) (lf 1022418281220735008) (lf 53332690034767) (lf 53332690034767)) (node (lf 8523800679) (lf 7674566193072293806102) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1253509) (lf 3178765) (lf 846773497706709024) (lf 1253509)) (node (lf 12416589993) (lf 16912449541) (lf 12416589993) (lf 12416589993)) (node (lf 1646665) (lf 1144034160575987790) (lf 1646665) (lf 1646665)) (node (lf 9003074083391570215076) (lf 17181728956) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 7674638256168252850316) (lf 3522881) (lf 1044938478783889446) (lf 7674638256168252850316)) (node (lf 7583703085) (lf 7896125292435443646508) (lf 7583703085) (lf 7583703085)) (node (lf 62127843434573) (lf 1035947769116541018) (lf 62127843434573) (lf 62127843434573)) (node (lf 1958115) (lf 8191020979543525720078) (lf 1958115) (lf 1958115))) (node (node (lf 50031738707979) (lf 3375473) (lf 140751448539216) (lf 50031738707979)) (node (lf 93696104703966975552176150) (lf 1026919679140855860) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9076770979996205891734) (lf 103364025933844) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 141303419117745) (lf 1153035863346249742) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1335331) (lf 918834388602028086) (lf 1335331) (lf 1335331)) (node (lf 1564735) (lf 8043744288718243676218) (lf 1564735) (lf 1564735)) (node (lf 6376054863) (lf 1022413883442593828) (lf 6376054863) (lf 6376054863)) (node (lf 13872496543863466164280) (lf 1153022669743390742) (lf 13872496543863466164280) (lf 13872496543863466164280)))))) (node (node (node (node (node (lf 286725) (lf 1007675) (lf 7969849206241004863510) (lf 286725)) (node (lf 87650737709102135901454371) (lf 1008906381149601846) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 8523341879) (lf 8855419042361449857082) (lf 8523341879) (lf 8523341879)) (node (lf 140202833862871) (lf 1022424878559035428) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 1646737) (lf 3162383) (lf 7305739403486046912544) (lf 1646737)) (node (lf 3959775267) (lf 17046741118) (lf 3959775267) (lf 3959775267)) (node (lf 5436416069) (lf 125352379449422) (lf 5436416069) (lf 5436416069)) (node (lf 57731273252903) (lf 1022439173955239998) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1812127763) (lf 3227973) (lf 1153030367398641702) (lf 1812127763)) (node (lf 11879686313) (lf 11543363628) (lf 11879686313) (lf 11879686313)) (node (lf 62128917192781) (lf 9372081016405773746266) (lf 62128917192781) (lf 62128917192781)) (node (lf 2056395) (lf 6789077437138304417806) (lf 2056395) (lf 2056395))) (node (node (lf 14698111115) (lf 3506545) (lf 140753059151976) (lf 14698111115)) (node (lf 105015777091735) (lf 9371981916323250487348) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526426882121) (lf 1022435872601735188) (lf 66526426882121) (lf 66526426882121)) (node (lf 9445818464106941382832) (lf 1153049057485979662) (lf 9445818464106941382832) (lf 9445818464106941382832)))) (node (node (node (lf 1597575) (lf 14093884496544902529118) (lf 6493974574551758274586) (lf 1597575)) (node (lf 99517413499043) (lf 112159246368844) (lf 99517413499043) (lf 99517413499043)) (node (lf 175926021652512) (lf 1135019264605536332) (lf 175926021652512) (lf 175926021652512)) (node (lf 15101321433) (lf 140752723427366) (lf 15101321433) (lf 15101321433))) (node (node (lf 13624270987) (lf 3359011) (lf 8191210140623480274976) (lf 13624270987)) (node (lf 97318390292645) (lf 119855828107354) (lf 97318390292645) (lf 97318390292645)) (node (lf 8560262142083443769540) (lf 139652339056726) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 66527500755045) (lf 1022435876628267088) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1243022086067363844) (lf 3244369) (lf 8191210149419573297200) (lf 1243022086067363844)) (node (lf 12148170915) (lf 9298140892434703007788) (lf 12148170915) (lf 12148170915)) (node (lf 1080978823225868432) (lf 1022395190134030348) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 16175177933) (lf 1153006176531857422) (lf 16175177933) (lf 16175177933))) (node (node (lf 1319061) (lf 3375485) (lf 1153035867104346182) (lf 1319061)) (node (lf 1515577) (lf 1035927976699084854) (lf 1515577) (lf 1515577)) (node (lf 52232909905947) (lf 1022439171270885398) (lf 52232909905947) (lf 52232909905947)) (node (lf 2007219) (lf 7969822183543728963604) (lf 2007219) (lf 2007219)))) (node (node (node (lf 1613957) (lf 9445881521099197104318) (lf 1153022670011826202) (lf 1613957)) (node (lf 10847144912192639614982) (lf 131950321729614) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 11953832472922519257092) (lf 8486529206778466173004) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 123709622460577) (lf 124807187726392) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 7527046280383705464964) (lf 3211569) (lf 8560262115688654241824) (lf 7527046280383705464964)) (node (lf 8707709976289488486540) (lf 1135032459483644004) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12248998395249496195084) (lf 15301804132) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 128108608659657) (lf 5903624713299868942348) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1253401) (lf 3539291) (lf 7969849224932702535736) (lf 1253401)) (node (lf 101716973740181) (lf 112162266251316) (lf 101716973740181) (lf 101716973740181)) (node (lf 48934106587159) (lf 1022439170599796748) (lf 48934106587159) (lf 48934106587159)) (node (lf 17114734831) (lf 8191102044336818536462) (lf 17114734831) (lf 17114734831))) (node (node (lf 4228128783) (lf 126452763508743) (lf 4228128783) (lf 4228128783)) (node (lf 101717040758936) (lf 8486529194683838267446) (lf 101717040758936) (lf 101717040758936)) (node (lf 15101288653) (lf 1022425977399590938) (lf 15101288653) (lf 15101288653)) (node (lf 8389566517) (lf 846761402407534614) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 335889) (lf 3293443) (lf 1153049058291286042) (lf 335889)) (node (lf 3825606697) (lf 15301910628) (lf 3825606697) (lf 3825606697)) (node (lf 98531217785703672605851654) (lf 17046683726) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 107598678076773038304280612) (lf 124807858847814) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 5436219409) (lf 3359035) (lf 1153030367264423972) (lf 5436219409)) (node (lf 16040386703) (lf 8264952087519248678956) (lf 16040386703) (lf 16040386703)) (node (lf 13758931085) (lf 9298140915524447191126) (lf 13758931085) (lf 13758931085)) (node (lf 909411) (lf 1153018271025725452) (lf 909411) (lf 909411))) (node (node (lf 12416393365) (lf 3457383) (lf 936853188714823742) (lf 12416393365)) (node (lf 9002839869819446395028) (lf 138550545711156) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441649815) (lf 1022431474152505358) (lf 119311441649815) (lf 119311441649815)) (node (lf 141303419363505) (lf 7674701296663068655630) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10551960982613441822734) (lf 1144008872412823596) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 103916399665325) (lf 1135009369000886330) (lf 103916399665325) (lf 103916399665325)) (node (lf 6510338135) (lf 1130507970812559392) (lf 6510338135) (lf 6510338135)) (node (lf 7986667575) (lf 8191093041535610290198) (lf 7986667575) (lf 7986667575))))) (node (node (node (node (lf 155659) (lf 2056379) (lf 7674737329858134196246) (lf 155659)) (node (lf 11476983971) (lf 1080963975187660854) (lf 11476983971) (lf 11476983971)) (node (lf 8523341883) (lf 9298167921729048674362) (lf 8523341883) (lf 8523341883)) (node (lf 139653010940122) (lf 1044959919126413348) (lf 139653010940122) (lf 139653010940122))) (node (node (lf 7379454317793767374980) (lf 3227925) (lf 8560118000500578123808) (lf 7379454317793767374980)) (node (lf 12550774955) (lf 1008923973335646294) (lf 12550774955) (lf 12550774955)) (node (lf 7047094345) (lf 1135039055815114830) (lf 7047094345) (lf 7047094345)) (node (lf 131407277777095) (lf 1022425980218163268) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 14161191059) (lf 3162439) (lf 1153043561538371622) (lf 14161191059)) (node (lf 16174686353) (lf 117659287601196) (lf 16174686353) (lf 16174686353)) (node (lf 62128917192721) (lf 9298194964217533874272) (lf 62128917192721) (lf 62128917192721)) (node (lf 7584194661) (lf 7674521152677973508110) (lf 7584194661) (lf 7584194661))) (node (node (lf 10805797013) (lf 3506547) (lf 8191291221909447508030) (lf 10805797013)) (node (lf 135802102669463) (lf 7527109351664846848054) (lf 135802102669463) (lf 135802102669463)) (node (lf 12691792317210438467608) (lf 1022401787874983958) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 958547) (lf 8191029990041315360788) (lf 958547) (lf 958547)))) (node (node (node (lf 1335443) (lf 115457101795695841518534718) (lf 7674566195271317061658) (lf 1335443)) (node (lf 125905692598437) (lf 1008918475777507404) (lf 125905692598437) (lf 125905692598437)) (node (lf 1597507) (lf 123158993305676) (lf 1597507) (lf 1597507)) (node (lf 123710025179345) (lf 124807187660848) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 1155085) (lf 3227941) (lf 8560172043696106668064) (lf 1155085)) (node (lf 103915728511141) (lf 1026943869403299936) (lf 103915728511141) (lf 103915728511141)) (node (lf 5302214723) (lf 131956025983066) (lf 5302214723) (lf 5302214723)) (node (lf 62129454243913) (lf 1022439175700070488) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1237015) (lf 3424599) (lf 8191291214212866113584) (lf 1237015)) (node (lf 12282388627) (lf 9298194935630231552044) (lf 12282388627) (lf 12282388627)) (node (lf 1728595) (lf 1022405085738827788) (lf 1728595) (lf 1728595)) (node (lf 15906676909) (lf 846764700405596174) (lf 15906676909) (lf 15906676909))) (node (node (lf 12684796045) (lf 3473789) (lf 8560289158177139441734) (lf 12684796045)) (node (lf 8120639543) (lf 119858981978166) (lf 8120639543) (lf 8120639543)) (node (lf 12765696388194831515674) (lf 140754333909014) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 2056419) (lf 1153025968144105492) (lf 2056419) (lf 2056419)))) (node (node (node (lf 319495) (lf 141304358904033) (lf 999902481704796186) (lf 319495)) (node (lf 15503515811) (lf 139647037456462) (lf 15503515811) (lf 15503515811)) (node (lf 125907571876035) (lf 1035940072535146572) (lf 125907571876035) (lf 125907571876035)) (node (lf 827491) (lf 1022431476971077688) (lf 827491) (lf 827491))) (node (node (lf 9731956875) (lf 3391797) (lf 1153049058693939232) (lf 9731956875)) (node (lf 12819243179) (lf 126452897874022) (lf 12819243179) (lf 12819243179)) (node (lf 14027432139) (lf 15436021862) (lf 14027432139) (lf 14027432139)) (node (lf 132506789388457) (lf 8191029985643268849676) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 5972893719) (lf 3440993) (lf 1153029269094957112) (lf 5972893719)) (node (lf 103916265447573) (lf 8855355988668131672116) (lf 103916265447573) (lf 103916265447573)) (node (lf 65427317907527) (lf 1022399588314824718) (lf 65427317907527) (lf 65427317907527)) (node (lf 2089199) (lf 1153018271159943182) (lf 2089199) (lf 2089199))) (node (node (lf 4228079639) (lf 11543085063) (lf 4228079639) (lf 4228079639)) (node (lf 11585104751532957909018) (lf 1144014369366933558) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 2072795) (lf 1130525562596212762) (lf 2072795) (lf 2072795)) (node (lf 16443547829) (lf 8191048005539336503318) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 598057) (lf 3383707) (lf 8191093047033168429088) (lf 598057)) (node (lf 11342766245) (lf 15436128358) (lf 11342766245) (lf 11342766245)) (node (lf 127008023060679) (lf 117655797940302) (lf 127008023060679) (lf 127008023060679)) (node (lf 134705812644037) (lf 124809066807384) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 14026940559) (lf 3506491) (lf 1153049058962374692) (lf 14026940559)) (node (lf 1071953479747289230) (lf 7527109346167288709164) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 52232238784527) (lf 9371954913417183887446) (lf 52232238784527) (lf 52232238784527)) (node (lf 811051) (lf 140750105968652) (lf 811051) (lf 811051))) (node (node (lf 14564139161) (lf 3260777) (lf 140750240579646) (lf 14564139161)) (node (lf 31339772796967) (lf 8855419039062914973748) (lf 31339772796967) (lf 31339772796967)) (node (lf 118211661586583) (lf 140752723230734) (lf 118211661586583) (lf 118211661586583)) (node (lf 132507057856689) (lf 1153029266276384782) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 6509830161) (lf 12080021511) (lf 6509830161) (lf 6509830161)) (node (lf 139100906021037) (lf 123157785346106) (lf 139100906021037) (lf 139100906021037)) (node (lf 52232909938767) (lf 1022435873407041568) (lf 52232909938767) (lf 52232909938767)) (node (lf 16577781975) (lf 7969786155846221561878) (lf 16577781975) (lf 16577781975))))) (node (node (node (node (lf 548899) (lf 208915598884980) (lf 8191291199919214952470) (lf 548899)) (node (lf 55528357404707) (lf 12483338298) (lf 55528357404707) (lf 55528357404707)) (node (lf 17114325179) (lf 9372026955618059157562) (lf 17114325179) (lf 17114325179)) (node (lf 53332690018385) (lf 103365233893414) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 5033271307) (lf 3162391) (lf 936852087324147744) (lf 5033271307)) (node (lf 1400971) (lf 117655797940229) (lf 1400971) (lf 1400971)) (node (lf 14564270279) (lf 1144052852273938510) (lf 14564270279) (lf 14564270279)) (node (lf 135805189808295) (lf 1044959921273897028) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 12013756563) (lf 3293511) (lf 8560118009296671146032) (lf 12013756563)) (node (lf 1466419) (lf 131952938975276) (lf 1466419) (lf 1466419)) (node (lf 101553901350691461164236816) (lf 9372026978707803340900) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 8389501029) (lf 1153003977508569102) (lf 8389501029) (lf 8389501029))) (node (node (lf 10403094669) (lf 3408249) (lf 1153043563148984382) (lf 10403094669)) (node (lf 135802505322647) (lf 837769594302578742) (lf 135802505322647) (lf 135802505322647)) (node (lf 123709622509769) (lf 1022413882503069718) (lf 123709622509769) (lf 123709622509769)) (node (lf 974899) (lf 846764700808249364) (lf 974899) (lf 974899)))) (node (node (node (lf 1089541) (lf 141304358887647) (lf 846773497304055834) (lf 1089541)) (node (lf 8412526037914533249156) (lf 112159246712908) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13624713411) (lf 13691191372) (lf 13624713411) (lf 13624713411)) (node (lf 141302345490593) (lf 1022425978875985968) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 9887797105876965343236) (lf 3211559) (lf 8191246169420499304480) (lf 9887797105876965343236)) (node (lf 130304812916909) (lf 1135030259721961479) (lf 130304812916909) (lf 130304812916909)) (node (lf 13758980235) (lf 125359358771296) (lf 13758980235) (lf 13758980235)) (node (lf 62129454227529) (lf 140752723886174) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 118207768879251) (lf 3277145) (lf 1153049059767681072) (lf 118207768879251)) (node (lf 1482805) (lf 9372080991117006307372) (lf 1482805) (lf 1482805)) (node (lf 14698602707) (lf 1022418279878557708) (lf 14698602707) (lf 14698602707)) (node (lf 1957999) (lf 7969714093854136991758) (lf 1957999) (lf 1957999))) (node (node (lf 846764701211852940) (lf 3383707) (lf 1153040265822011472) (lf 846764701211852940)) (node (lf 8120639513) (lf 131953610063926) (lf 8120639513) (lf 8120639513)) (node (lf 14967070875) (lf 1022408385213284378) (lf 14967070875) (lf 14967070875)) (node (lf 1859763) (lf 1153035863748902932) (lf 1859763) (lf 1859763)))) (node (node (node (lf 1368199) (lf 141304291885280) (lf 8191210137324945391642) (lf 1368199)) (node (lf 1384489) (lf 14630469637) (lf 1384489) (lf 1384489)) (node (lf 8412634141899923931268) (lf 14362001486) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876195) (lf 140749837197368) (lf 1876195) (lf 1876195))) (node (node (lf 2214731791) (lf 3359031) (lf 846777896021721124) (lf 2214731791)) (node (lf 16040468647) (lf 138547525812344) (lf 16040468647) (lf 16040468647)) (node (lf 13758980237) (lf 138554572243056) (lf 13758980237) (lf 13758980237)) (node (lf 1049465172316979368) (lf 6051252709085342334988) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 3825475609) (lf 3539297) (lf 8560226100085774745656) (lf 3825475609)) (node (lf 134702591025301) (lf 1035926877187457076) (lf 134702591025301) (lf 134702591025301)) (node (lf 103367511432038389123694614) (lf 1022408384407977998) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 13577312605488510992432) (lf 8191183109130111352846) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 6375858203) (lf 1035922481355735084) (lf 6375858203) (lf 6375858203)) (node (lf 105016045559987) (lf 8265060181606887161914) (lf 105016045559987) (lf 105016045559987)) (node (lf 138553499271372) (lf 1022407286104293408) (lf 138553499271372) (lf 138553499271372)) (node (lf 8121147495) (lf 6789122477532624715798) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1384583) (lf 3260681) (lf 8191102054232423186464) (lf 1384583)) (node (lf 11879653541) (lf 1089656) (lf 11879653541) (lf 11879653541)) (node (lf 8486466154191170060422) (lf 1080983764853276750) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9003074085041039229092) (lf 127555966140515) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 11879587985) (lf 3408193) (lf 8560118003799113007142) (lf 11879587985)) (node (lf 1450033) (lf 8855274919476792344620) (lf 1450033) (lf 1450033)) (node (lf 100949364644899552838074382) (lf 9372081014206750490710) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1941731) (lf 5534689832924518449166) (lf 1941731) (lf 1941731))) (node (node (lf 6107127819) (lf 3391851) (lf 972891881338503248) (lf 6107127819)) (node (lf 93694038668630720082395158) (lf 8855446060660679245876) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9076798002144061571270) (lf 1022405086275698708) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141303419314385) (lf 1153030365788028942) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 15100813465) (lf 1144013270325116980) (lf 15100813465) (lf 15100813465)) (node (lf 16980091061) (lf 12483231802) (lf 16980091061) (lf 16980091061)) (node (lf 6376087631) (lf 140752723378208) (lf 6376087631) (lf 6376087631)) (node (lf 66528305946681) (lf 7010591492808599076886) (lf 66528305946681) (lf 66528305946681))))) (node (node (node (node (lf 1335429) (lf 17249050813) (lf 1153040261929697302) (lf 1335429)) (node (lf 88253503491431971867082756) (lf 1135009369739460666) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4228325409) (lf 981896874993238092) (lf 4228325409) (lf 4228325409)) (node (lf 1585320401457315920) (lf 1022425978204897318) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 11476770955) (lf 3162395) (lf 140750106132512) (lf 11476770955)) (node (lf 26941055131685) (lf 1008926172358901850) (lf 26941055131685) (lf 26941055131685)) (node (lf 15638012101) (lf 126458199326806) (lf 15638012101) (lf 15638012101)) (node (lf 9076843046387410583718) (lf 1022439174492110918) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 10182836929063844724740) (lf 3490125) (lf 999902483181191216) (lf 10182836929063844724740)) (node (lf 3691405347) (lf 8043744281021662281772) (lf 3691405347) (lf 3691405347)) (node (lf 132506252353737) (lf 1144040757646000230) (lf 132506252353737) (lf 132506252353737)) (node (lf 8389500973) (lf 7010456380421731205134) (lf 8389500973) (lf 8389500973))) (node (node (lf 1269901) (lf 3506553) (lf 1153040265016705092) (lf 1269901)) (node (lf 9076653869361651925142) (lf 918834387595395126) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311374549144) (lf 1022424877619511318) (lf 119311374549144) (lf 119311374549144)) (node (lf 2023669) (lf 8191075026037589147668) (lf 2023669) (lf 2023669)))) (node (node (node (lf 565253) (lf 140203773386943) (lf 846777895350632474) (lf 565253)) (node (lf 10846928731713944436742) (lf 117656804573262) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 14161633475) (lf 8855419052257054507084) (lf 14161633475) (lf 14161633475)) (node (lf 17248821457) (lf 1044959919931719728) (lf 17248821457) (lf 17248821457))) (node (node (lf 13758472331) (lf 3457321) (lf 8191291205416773091360) (lf 13758472331)) (node (lf 130304812884109) (lf 1035953267681312868) (lf 130304812884109) (lf 130304812884109)) (node (lf 1679437) (lf 138553498501216) (lf 1679437) (lf 1679437)) (node (lf 108807456308923179341512744) (lf 5903597691702104670220) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 963853893275631750) (lf 3391835) (lf 972880885953790008) (lf 963853893275631750)) (node (lf 93091568007182266614972436) (lf 9297978767246163886132) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14698569875) (lf 1022424876948422668) (lf 14698569875) (lf 14698569875)) (node (lf 8523735143) (lf 1153011674090078222) (lf 8523735143) (lf 8523735143))) (node (node (lf 6375612443) (lf 3506559) (lf 1153043564893814872) (lf 6375612443)) (node (lf 833265998702641304) (lf 8265123229802647207990) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 122610245066955) (lf 124807187480602) (lf 122610245066955) (lf 122610245066955)) (node (lf 8389599349) (lf 5903651740395191353366) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 335879) (lf 3162371) (lf 8191291202118238208026) (lf 335879)) (node (lf 7046766631) (lf 15033475168) (lf 7046766631) (lf 7046766631)) (node (lf 1630279) (lf 15435874382) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 138001461510206) (lf 1876069) (lf 1876069))) (node (node (lf 3288473613) (lf 3522871) (lf 855787294299766820) (lf 3288473613)) (node (lf 12819194023) (lf 810742496161595436) (lf 12819194023) (lf 12819194023)) (node (lf 15906513101) (lf 139654889193596) (lf 15906513101) (lf 15906513101)) (node (lf 893027) (lf 7674566187574735667212) (lf 893027) (lf 893027))) (node (node (lf 10805780631) (lf 3457381) (lf 1153043562746331192) (lf 10805780631)) (node (lf 134702322458773) (lf 123157382692916) (lf 134702322458773) (lf 134702322458773)) (node (lf 122610110881991) (lf 124807187382286) (lf 122610110881991) (lf 122610110881991)) (node (lf 141303419363561) (lf 972880883135217678) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 6375858191) (lf 1135001672419213319) (lf 6375858191) (lf 6375858191)) (node (lf 9224227824150620029082) (lf 981886979388588090) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825498701915) (lf 103364831240224) (lf 69825498701915) (lf 69825498701915)) (node (lf 8523800663) (lf 7969714098252183502870) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1384581) (lf 3195149) (lf 8191147090228696973344) (lf 1384581)) (node (lf 15637815465) (lf 16912523388) (lf 15637815465) (lf 15637815465)) (node (lf 4899528773) (lf 1080987063388209230) (lf 4899528773) (lf 4899528773)) (node (lf 1892455) (lf 17181925564) (lf 1892455) (lf 1892455))) (node (node (lf 1204243) (lf 3547567) (lf 140750106181670) (lf 1204243)) (node (lf 62125695672337) (lf 8043699245025388494892) (lf 62125695672337) (lf 62125695672337)) (node (lf 62127843434569) (lf 9298194960918998990938) (lf 62127843434569) (lf 62127843434569)) (node (lf 1958091) (lf 1153002877996924942) (lf 1958091) (lf 1958091))) (node (node (lf 10404369013426299748362) (lf 3408241) (lf 999917877149286488) (lf 10404369013426299748362)) (node (lf 93696104730989123407757334) (lf 9371972909123995729972) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076798002144061472918) (lf 124807187431444) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9445818464107210014928) (lf 8191327224318187470862) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 2617548835) (lf 100064618463286) (lf 2617548835) (lf 2617548835)) (node (lf 4228341815) (lf 8265105217603160948794) (lf 4228341815) (lf 4228341815)) (node (lf 8523604055) (lf 1022418281489170468) (lf 8523604055) (lf 8523604055)) (node (lf 13872496543863466033208) (lf 855787293360242710) (lf 13872496543863466033208) (lf 13872496543863466033208)))))) (node (node (node (node (node (lf 90119) (lf 2072827) (lf 8191210135125922136086) (lf 90119)) (node (lf 11208532131) (lf 1026920779524898870) (lf 11208532131) (lf 11208532131)) (node (lf 1040447) (lf 981886981401952314) (lf 1040447) (lf 1040447)) (node (lf 140202699612375) (lf 1022425978070679588) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 1384601) (lf 3260687) (lf 7674674284960909033504) (lf 1384601)) (node (lf 3959775243) (lf 17046683655) (lf 3959775243) (lf 3959775243)) (node (lf 5973286981) (lf 1144039658134208590) (lf 5973286981) (lf 5973286981)) (node (lf 108203214782563847118798918) (lf 1130525565012131902) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 10134659219) (lf 3260741) (lf 8191291208715307974694) (lf 10134659219)) (node (lf 11879686289) (lf 963864884029276204) (lf 11879686289) (lf 11879686289)) (node (lf 53331750395921) (lf 8486529217773582450784) (lf 53331750395921) (lf 53331750395921)) (node (lf 1663147) (lf 846759202847375374) (lf 1663147) (lf 1663147))) (node (node (lf 14698373275) (lf 3359091) (lf 1153029269497610302) (lf 14698373275)) (node (lf 135802505339063) (lf 1080962874669400116) (lf 135802505339063) (lf 135802505339063)) (node (lf 66526426882073) (lf 1022439171136667668) (lf 66526426882073) (lf 66526426882073)) (node (lf 9445818463007429755056) (lf 5903633724897170210836) (lf 9445818463007429755056) (lf 9445818463007429755056)))) (node (node (node (lf 1204363) (lf 14093884496544902529086) (lf 6789122479731647971354) (lf 1204363)) (node (lf 125905692565667) (lf 13690830853) (lf 125905692565667) (lf 125905692565667)) (node (lf 175926021586976) (lf 1144026463994495052) (lf 175926021586976) (lf 175926021586976)) (node (lf 15101321425) (lf 140754334040102) (lf 15101321425) (lf 15101321425))) (node (node (lf 11476885643) (lf 3457315) (lf 1153025968949411872) (lf 11476885643)) (node (lf 103915728511147) (lf 1135026961187028999) (lf 103915728511147) (lf 103915728511147)) (node (lf 1663051) (lf 123159932829786) (lf 1663051) (lf 1663051)) (node (lf 57731273498697) (lf 1022439175163199568) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 12147925139) (lf 3260753) (lf 1153025970023153712) (lf 12147925139)) (node (lf 12148170899) (lf 8855446056262632734764) (lf 12148170899) (lf 12148170899)) (node (lf 1080987069898653840) (lf 1022398488668962828) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 16175177901) (lf 6125039686479826386958) (lf 16175177901) (lf 16175177901))) (node (node (lf 12684894349) (lf 3391869) (lf 8191327255104513048646) (lf 12684894349)) (node (lf 3825655861) (lf 100063611830326) (lf 3825655861) (lf 3825655861)) (node (lf 12765696389844703002698) (lf 1130525562327777302) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 2023651) (lf 855787293226024980) (lf 2023651) (lf 2023651)))) (node (node (node (lf 1105927) (lf 9408965512754617893054) (lf 855787293628678170) (lf 1105927)) (node (lf 12282306727) (lf 131950455947342) (lf 12282306727) (lf 12282306727)) (node (lf 97926681079912863791333380) (lf 8855464088253328293964) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 141302345441441) (lf 1022421581366280248) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 1171471) (lf 3244337) (lf 1153040262600785952) (lf 1171471)) (node (lf 8707709974640019669132) (lf 1144039658738401380) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12249124497688531386380) (lf 138553766936676) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 132506789404873) (lf 7231790286609372577804) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1677910037) (lf 3318163) (lf 8191210153817619808312) (lf 1677910037)) (node (lf 103915996995749) (lf 8043699249423435006004) (lf 103915996995749) (lf 103915996995749)) (node (lf 52232775721031) (lf 1044959917515800588) (lf 52232775721031) (lf 52232775721031)) (node (lf 1974511) (lf 1153012773601722382) (lf 1974511) (lf 1974511))) (node (node (lf 6375612431) (lf 139646903238663) (lf 6375612431) (lf 6375612431)) (node (lf 101716906541208) (lf 8855473083357955145782) (lf 101716906541208) (lf 101716906541208)) (node (lf 16980386011) (lf 1022431474957811738) (lf 16980386011) (lf 16980386011)) (node (lf 7852564533) (lf 7010456384819777716246) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 598033) (lf 3416479) (lf 6789140497428692369440) (lf 598033)) (node (lf 7046832169) (lf 15301640199) (lf 7046832169) (lf 7046832169)) (node (lf 98531217821732469624815622) (lf 981902372551442510) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 107598678076771388835266596) (lf 114361826566224) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 9731956877) (lf 3391803) (lf 1153035864822644772) (lf 9731956877)) (node (lf 16040583311) (lf 8855247897879028072492) (lf 16040583311) (lf 16040583311)) (node (lf 8707800064226900869260) (lf 9371927891819419615318) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 909387) (lf 1153022669072302092) (lf 909387) (lf 909387))) (node (node (lf 14563877013) (lf 3506535) (lf 972881985733853246) (lf 14563877013)) (node (lf 9002857884217955877012) (lf 139650057355316) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804250415255) (lf 1022435872199081998) (lf 135804250415255) (lf 135804250415255)) (node (lf 132507191877809) (lf 7969849201842958352398) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1318945) (lf 819754097153851444) (lf 1318945) (lf 1318945)) (node (lf 12685107381) (lf 1144016568389845050) (lf 12685107381) (lf 12685107381)) (node (lf 69825498701903) (lf 1022424878290599968) (lf 69825498701903) (lf 69825498701903)) (node (lf 17114783975) (lf 8191102048734865047574) (lf 17114783975) (lf 17114783975))))) (node (node (node (node (lf 286731) (lf 2072701) (lf 8191246163922941165590) (lf 286731)) (node (lf 12013854883) (lf 1135007170716205110) (lf 12013854883) (lf 12013854883)) (node (lf 8523341879) (lf 9371954898024021098554) (lf 8523341879) (lf 8523341879)) (node (lf 139653010940118) (lf 140752723410980) (lf 139653010940118) (lf 139653010940118))) (node (node (lf 1138699) (lf 3277077) (lf 1153022670414479392) (lf 1138699)) (node (lf 11611234443) (lf 1026938371845161046) (lf 11611234443) (lf 11611234443)) (node (lf 7047159881) (lf 1144046255204073550) (lf 7047159881) (lf 7047159881)) (node (lf 131407277777063) (lf 1022431477776384068) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 10403111059) (lf 3211591) (lf 1153049059096592422) (lf 10403111059)) (node (lf 132503030833321) (lf 119858310889516) (lf 132503030833321) (lf 132503030833321)) (node (lf 101553310987325458780586000) (lf 9298240000213807661152) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8389533805) (lf 7969669057857863204878) (lf 8389533805) (lf 8389533805))) (node (node (lf 10805797005) (lf 3539315) (lf 1153035866567475262) (lf 10805797005)) (node (lf 105015642841239) (lf 837769591484006454) (lf 105015642841239) (lf 105015642841239)) (node (lf 12691900403601495359512) (lf 1022405086409916438) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 958515) (lf 7010456383720266088468) (lf 958515) (lf 958515)))) (node (node (node (lf 1597587) (lf 141304358953199) (lf 7969714100451206758426) (lf 1597587)) (node (lf 125906229502117) (lf 1026932871938015239) (lf 125906229502117) (lf 125906229502117)) (node (lf 4765294659) (lf 125358016593996) (lf 4765294659) (lf 4765294659)) (node (lf 123710025179297) (lf 138001327194160) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 42334217674763) (lf 3260709) (lf 1153029267484344352) (lf 42334217674763)) (node (lf 97318390243469) (lf 1035951068658057312) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107553867) (lf 14630715482) (lf 6107553867) (lf 6107553867)) (node (lf 66527500755017) (lf 1044959922616074328) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 3691175955) (lf 3490135) (lf 1153035865627951152) (lf 3691175955)) (node (lf 12550824099) (lf 9371981911925203976236) (lf 12550824099) (lf 12550824099)) (node (lf 6107619411) (lf 1022407284762116108) (lf 6107619411) (lf 6107619411)) (node (lf 16980484301) (lf 7010483402019495477262) (lf 16980484301) (lf 16980484301))) (node (node (lf 1220749) (lf 3506557) (lf 1153043563685855302) (lf 1220749)) (node (lf 3825639465) (lf 123157516910646) (lf 3825639465) (lf 3825639465)) (node (lf 104576584825607806998102042) (lf 1022405086678351898) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2056403) (lf 1153030366190682132) (lf 2056403) (lf 2056403)))) (node (node (node (lf 581639) (lf 141304224686305) (lf 140750106083354) (lf 581639)) (node (lf 127005875298467) (lf 14362001413) (lf 127005875298467) (lf 127005875298467)) (node (lf 125907840311491) (lf 9298239989218691383372) (lf 125907840311491) (lf 125907840311491)) (node (lf 843875) (lf 1022435875017654328) (lf 843875) (lf 843875))) (node (node (lf 79174434898054) (lf 3424565) (lf 6789194542823244169252) (lf 79174434898054)) (node (lf 11879669903) (lf 1135033558995271782) (lf 11879669903) (lf 11879669903)) (node (lf 114912724082829) (lf 138553901154406) (lf 114912724082829) (lf 114912724082829)) (node (lf 1080992019110461640) (lf 5903651734897633214476) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 2214797333) (lf 3473761) (lf 1153030368606601272) (lf 2214797333)) (node (lf 134702859493557) (lf 981883680853704756) (lf 134702859493557) (lf 134702859493557)) (node (lf 52232641372183) (lf 1022401787338113038) (lf 52232641372183) (lf 52232641372183)) (node (lf 1974385) (lf 846777894545326094) (lf 1974385) (lf 1974385))) (node (node (lf 6375563287) (lf 11543830572) (lf 6375563287) (lf 6375563287)) (node (lf 11585104751532957843482) (lf 9372080996614564446262) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1843405) (lf 1044959918455324698) (lf 1843405) (lf 1843405)) (node (lf 138554908639412) (lf 1153006177068728342) (lf 138554908639412) (lf 138554908639412)))) (node (node (node (lf 79791760605869320014184452) (lf 3178761) (lf 1153011675298037792) (lf 79791760605869320014184452)) (node (lf 11879653543) (lf 15436144742) (lf 11879653543) (lf 11879653543)) (node (lf 127008023044291) (lf 1135024762163740750) (lf 127008023044291) (lf 127008023044291)) (node (lf 134705812644005) (lf 122058407960670) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 10805715085) (lf 3522875) (lf 6789194543922755797030) (lf 10805715085)) (node (lf 1071961176731369614) (lf 837764093925867564) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 52232104501263) (lf 9371972927815693402198) (lf 52232104501263) (lf 52232104501263)) (node (lf 614443) (lf 1153025967607234572) (lf 614443) (lf 614443))) (node (node (lf 1269787) (lf 3309929) (lf 999906882033008708) (lf 1269787)) (node (lf 34638441930791) (lf 981883682867068980) (lf 34638441930791) (lf 34638441930791)) (node (lf 122609976533143) (lf 140754333843470) (lf 122609976533143) (lf 122609976533143)) (node (lf 141303419347153) (lf 7674737325460087685134) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 794657) (lf 981883683873701940) (lf 794657) (lf 794657)) (node (lf 16980091067) (lf 125356808634426) (lf 16980091067) (lf 16980091067)) (node (lf 69825364451415) (lf 1022439171941974048) (lf 69825364451415) (lf 69825364451415)) (node (lf 16577781943) (lf 8191147084731138834454) (lf 16577781943) (lf 16577781943))))) (node (node (node (node (lf 77978150488493595035746308) (lf 208915598884972) (lf 1153035863883120662) (lf 77978150488493595035746308)) (node (lf 55528894275619) (lf 12482723847) (lf 55528894275619) (lf 55528894275619)) (node (lf 17114325175) (lf 1135009369001230394) (lf 17114325175) (lf 17114325175)) (node (lf 53332690018337) (lf 124807187578918) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 1812062219) (lf 3211543) (lf 972880884343177248) (lf 1812062219)) (node (lf 12550758563) (lf 117656804851798) (lf 12550758563) (lf 12550758563)) (node (lf 15638012103) (lf 119861129461846) (lf 15638012103) (lf 15638012103)) (node (lf 9076870068535266394310) (lf 140752723673156) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 14161240211) (lf 3342663) (lf 1153022671488221232) (lf 14161240211)) (node (lf 3691421747) (lf 11543707692) (lf 3691421747) (lf 3691421747)) (node (lf 132505178579145) (lf 1144039658134372452) (lf 132505178579145) (lf 132505178579145)) (node (lf 7315693645) (lf 5903651735997144842254) (lf 7315693645) (lf 7315693645))) (node (node (lf 12684845205) (lf 3424633) (lf 1153049060707205182) (lf 12684845205)) (node (lf 135801968320663) (lf 9297996782744185028662) (lf 135801968320663) (lf 135801968320663)) (node (lf 123159866687688) (lf 1022418280549646358) (lf 123159866687688) (lf 123159866687688)) (node (lf 811059) (lf 7010483405318030360596) (lf 811059) (lf 811059)))) (node (node (node (lf 106501) (lf 141304358887615) (lf 7969786158045244817434) (lf 106501)) (node (lf 8412526040113556504708) (lf 1144026464598868044) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14161584323) (lf 138552156323916) (lf 14161584323) (lf 14161584323)) (node (lf 15101272273) (lf 1022431476434206768) (lf 15101272273) (lf 15101272273))) (node (node (lf 81000834017446539126980612) (lf 3227943) (lf 8560181050895361425440) (lf 81000834017446539126980612)) (node (lf 130304007577741) (lf 1135030260460388448) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698504387) (lf 126458870415456) (lf 14698504387) (lf 14698504387)) (node (lf 66527500738633) (lf 140754334498910) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 118209782161559) (lf 3293529) (lf 855787295641944120) (lf 118209782161559)) (node (lf 31339638464533) (lf 819754093462863924) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430134467) (lf 103363489062924) (lf 14430134467) (lf 14430134467)) (node (lf 7584211047) (lf 8191075022739054264334) (lf 7584211047) (lf 7584211047))) (node (node (lf 2214813719) (lf 3408255) (lf 8560289163674697580624) (lf 2214813719)) (node (lf 94300641405253634983526424) (lf 12214796342) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 14698569931) (lf 1022413882771505178) (lf 14698569931) (lf 14698569931)) (node (lf 1728691) (lf 8191327227616722354196) (lf 1728691) (lf 1728691)))) (node (node (node (lf 1630343) (lf 1157564759124345056) (lf 1153025968546758682) (lf 1630343)) (node (lf 2751782949) (lf 14630821978) (lf 2751782949) (lf 2751782949)) (node (lf 1026930679425286276) (lf 14630469710) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1892579) (lf 140752723574840) (lf 1892579) (lf 1892579))) (node (node (lf 3288473615) (lf 3408183) (lf 7010591500505180471332) (lf 3288473615)) (node (lf 12819243151) (lf 139647037456504) (lf 12819243151) (lf 12819243151)) (node (lf 14027432133) (lf 139654083887216) (lf 14027432133) (lf 14027432133)) (node (lf 1080992019110232232) (lf 6789122472035066576908) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 5972959257) (lf 3375461) (lf 1153035866164822072) (lf 5972959257)) (node (lf 103915996881045) (lf 98964100202548) (lf 103915996881045) (lf 103915996881045)) (node (lf 122610110882003) (lf 1022413881966198798) (lf 122610110882003) (lf 122610110882003)) (node (lf 13577312605488510795824) (lf 1153022669206519822) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 4228046863) (lf 1080958476085460999) (lf 4228046863) (lf 4228046863)) (node (lf 105016045559963) (lf 8855355991966666555450) (lf 105016045559963) (lf 105016045559963)) (node (lf 1826911) (lf 1022408385615937568) (lf 1826911) (lf 1826911)) (node (lf 8121147479) (lf 846764700942467094) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1646727) (lf 3293449) (lf 8560036935707285307424) (lf 1646727)) (node (lf 12416524453) (lf 983047) (lf 12416524453) (lf 12416524453)) (node (lf 1035945575462789254) (lf 119854821228622) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 8707908163813707907236) (lf 127558584074344) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 14027071633) (lf 3440961) (lf 1153022670817132582) (lf 14027071633)) (node (lf 3288703017) (lf 9297996777246626889772) (lf 3288703017) (lf 3288703017)) (node (lf 1712209) (lf 8855446081551400173658) (lf 1712209) (lf 1712209)) (node (lf 1941707) (lf 5903624714399380570126) (lf 1941707) (lf 1941707))) (node (node (lf 6107389979) (lf 3457387) (lf 999913479102775376) (lf 6107389979)) (node (lf 93696104730989123407855654) (lf 8486529193584326639668) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8191327264458147414166) (lf 1022413882368851988) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141303419314353) (lf 8191291195521168441358) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 15100813457) (lf 1144013269854748679) (lf 15100813457) (lf 15100813457)) (node (lf 16980091053) (lf 138550948364346) (lf 16980091053) (lf 16980091053)) (node (lf 8523604059) (lf 140754333990944) (lf 8523604059) (lf 8523604059)) (node (lf 66527500640313) (lf 7969822184643240591382) (lf 66527500640313) (lf 66527500640313))))) (node (node (node (node (lf 1138823) (lf 16980549821) (lf 8560289131788860375062) (lf 1138823)) (node (lf 88255274378863047984037892) (lf 1144016568994218042) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4228259873) (lf 1026932871938031692) (lf 4228259873) (lf 4228259873)) (node (lf 1585320401457315872) (lf 1022431475763118118) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 13624254603) (lf 3277083) (lf 7305766425083811184672) (lf 13624254603)) (node (lf 26941055082509) (lf 1035947770123173978) (lf 26941055082509) (lf 26941055082509)) (node (lf 14564335817) (lf 131955757547606) (lf 14564335817) (lf 14564335817)) (node (lf 9076870067985174806694) (lf 1044959921408114758) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1243006692703223812) (lf 3457359) (lf 1044938479454978096) (lf 1243006692703223812)) (node (lf 3959840803) (lf 9298122878036193493036) (lf 3959840803) (lf 3959840803)) (node (lf 132506252353681) (lf 9372081028500401651824) (lf 132506252353681) (lf 132506252353681)) (node (lf 7315497005) (lf 7674539167076483022862) (lf 7315497005) (lf 7315497005))) (node (node (lf 1548443) (lf 3539321) (lf 1153049061109858372) (lf 1548443)) (node (lf 9076626847213796245654) (lf 12214452278) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1008925627905540248) (lf 1022425977131155478) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2056437) (lf 1153009475469443092) (lf 2056437) (lf 2056437)))) (node (node (node (lf 1155205) (lf 9445881521099734106334) (lf 7010591495007622332442) (lf 1155205)) (node (lf 10847144904496058220550) (lf 119855827861582) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8338874188302428700867) (lf 981896877006602316) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101206689) (lf 140752723509296) (lf 15101206689) (lf 15101206689))) (node (node (lf 112711552835723) (lf 3375405) (lf 8560226086891635212320) (lf 112711552835723)) (node (lf 6936768500368374268044) (lf 1080989263955099748) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535388921869) (lf 139653010145376) (lf 44535388921869) (lf 44535388921869)) (node (lf 108807751456828358694338600) (lf 846754804666581004) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 7896026202252887867526) (lf 3440987) (lf 999902483718062136) (lf 7896026202252887867526)) (node (lf 11363716796102272647188) (lf 9371765743541136310324) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 981902380672499858) (lf 1022425976460066828) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7449927759) (lf 846767998940528654) (lf 7449927759) (lf 7449927759))) (node (node (lf 2214780943) (lf 3539327) (lf 1153049062452035672) (lf 2214780943)) (node (lf 101717040857256) (lf 981884782378696758) (lf 101717040857256) (lf 101717040857256)) (node (lf 122610245066907) (lf 1022421579353014298) (lf 122610245066907) (lf 122610245066907)) (node (lf 8121131109) (lf 6125012669280108625942) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 598023) (lf 3195139) (lf 1153035864151556122) (lf 598023)) (node (lf 3288670245) (lf 15033171975) (lf 3288670245) (lf 3288670245)) (node (lf 56630151028807) (lf 16107044942) (lf 56630151028807) (lf 56630151028807)) (node (lf 59930430971941) (lf 107764756799556) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 5435957261) (lf 3178809) (lf 999902482375884836) (lf 5435957261)) (node (lf 11476983951) (lf 98967589650476) (lf 11476983951) (lf 11476983951)) (node (lf 14027432077) (lf 8265123247394833252438) (lf 14027432077) (lf 14027432077)) (node (lf 1007725) (lf 8191075021639542636556) (lf 1007725) (lf 1007725))) (node (node (lf 12416393367) (lf 3359079) (lf 1153049060304551992) (lf 12416393367)) (node (lf 6936804533563976614036) (lf 125356405981236) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804653084887) (lf 1022421578547707918) (lf 135804653084887) (lf 135804653084887)) (node (lf 132507192074449) (lf 999902480899489806) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10551960982613844508694) (lf 1135001673158066220) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 9224227824150619963546) (lf 1008908577555464250) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6510338139) (lf 124807187529760) (lf 6510338139) (lf 6510338139)) (node (lf 8523800631) (lf 8191075027137100775446) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1646725) (lf 3244301) (lf 1153018272367902752) (lf 1646725)) (node (lf 15637881001) (lf 16912449543) (lf 15637881001) (lf 15637881001)) (node (lf 5436416071) (lf 1135030259721961550) (lf 5436416071) (lf 5436416071)) (node (lf 65428391796839) (lf 1022424880303865918) (lf 65428391796839) (lf 65428391796839))) (node (node (lf 1543675923) (lf 3359043) (lf 1153025969352065062) (lf 1543675923)) (node (lf 7583703081) (lf 8855355984270085161004) (lf 7583703081) (lf 7583703081)) (node (lf 62128917192783) (lf 9298239996915272777818) (lf 62128917192783) (lf 62128917192783)) (node (lf 1958059) (lf 5682272792713718054926) (lf 1958059) (lf 1958059))) (node (node (lf 12550627475) (lf 3441009) (lf 140751985410136) (lf 12550627475)) (node (lf 105015777091763) (lf 8855473082258443518004) (lf 105015777091763) (lf 105015777091763)) (node (lf 9076798001593970114710) (lf 1022424877485293588) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445818464107210014896) (lf 1153040261392826382) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 2885984291) (lf 12214902838) (lf 2885984291) (lf 2885984291)) (node (lf 516155) (lf 8412679170193105797178) (lf 516155) (lf 516155)) (node (lf 8523604047) (lf 103365099675684) (lf 8523604047) (lf 8523604047)) (node (lf 1024123) (lf 999902481436360726) (lf 1024123) (lf 1024123)))))) (node (node (node (node (node (lf 155655) (lf 2089211) (lf 1153025968278323222) (lf 155655)) (node (lf 11476967587) (lf 1035927978913873974) (lf 11476967587) (lf 11476967587)) (node (lf 4228341815) (lf 9298140900131284402234) (lf 4228341815) (lf 4228341815)) (node (lf 123160269373654) (lf 1022431475628900388) (lf 123160269373654) (lf 123160269373654))) (node (node (lf 1646745) (lf 3178773) (lf 7969822190140798730272) (lf 1646745)) (node (lf 1417387) (lf 17046757502) (lf 1417387) (lf 1417387)) (node (lf 7047028805) (lf 126451891093582) (lf 7047028805) (lf 7047028805)) (node (lf 108203214782563847118798886) (lf 1044959920871243838) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 10403094675) (lf 3293509) (lf 1153035864956862502) (lf 10403094675)) (node (lf 16174686381) (lf 1008900880974069804) (lf 16174686381) (lf 16174686381)) (node (lf 62127843418129) (lf 8855464099248444571744) (lf 62127843418129) (lf 62127843418129)) (node (lf 9224444023323630321834) (lf 7010438366023221690382) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 120409073868939) (lf 3391859) (lf 1153030369009254462) (lf 120409073868939)) (node (lf 101717107859607) (lf 1144013269855305780) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526963769417) (lf 1044959918052671508) (lf 66526963769417) (lf 66526963769417)) (node (lf 974965) (lf 6789077440436839301140) (lf 974965) (lf 974965)))) (node (node (node (lf 1335435) (lf 14093884496544902398014) (lf 846764701210902554) (lf 1335435)) (node (lf 125906229436579) (lf 13690830855) (lf 125906229436579) (lf 125906229436579)) (node (lf 1441185969377509408) (lf 117661435084876) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 17248821471) (lf 1022418282294476848) (lf 17248821471) (lf 17248821471))) (node (node (lf 13624369291) (lf 3178789) (lf 7305793446681575456800) (lf 13624369291)) (node (lf 97318390292621) (lf 1135026961925505114) (lf 97318390292621) (lf 97318390292621)) (node (lf 5302231115) (lf 125358956118106) (lf 5302231115) (lf 5302231115)) (node (lf 57731273498665) (lf 1044959922079203408) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 12147957909) (lf 3342673) (lf 1153029268558086192) (lf 12147957909)) (node (lf 12550856883) (lf 9298167914032467279916) (lf 12550856883) (lf 12550856883)) (node (lf 1080987069898621072) (lf 1022399588180606988) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 16980484325) (lf 6493974567954688507918) (lf 16980484325) (lf 16980484325))) (node (node (lf 1319053) (lf 3416479) (lf 8560262136579375169606) (lf 1319053)) (node (lf 66524279136309) (lf 1135007169977630774) (lf 66524279136309) (lf 66524279136309)) (node (lf 12765696389844703002650) (lf 1044959918186889238) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 2023635) (lf 999902481302142996) (lf 2023635) (lf 2023635)))) (node (node (node (lf 122887) (lf 141304359002353) (lf 936852086921494554) (lf 122887)) (node (lf 15503532199) (lf 9060679758) (lf 15503532199) (lf 15503532199)) (node (lf 11953940559313576148996) (lf 1026932873280389196) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 141302345375905) (lf 1022424879901212728) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 5301739535) (lf 3309873) (lf 8560289137286418513952) (lf 5301739535)) (node (lf 8707709976289488437388) (lf 1080990363332509798) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12249124496039062568972) (lf 139653278580836) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 132506789404841) (lf 5682272791614206427148) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 2214797335) (lf 3375457) (lf 8560145035292481929272) (lf 2214797335)) (node (lf 99517816152213) (lf 8265060178308352278580) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232775720983) (lf 140752723214348) (lf 52232775720983) (lf 52232775720983)) (node (lf 17114718439) (lf 846773496498749454) (lf 17114718439) (lf 17114718439))) (node (node (lf 6375858209) (lf 94567060324396) (lf 6375858209) (lf 6375858209)) (node (lf 1531963) (lf 1035927977907241014) (lf 1531963) (lf 1531963)) (node (lf 1843419) (lf 1022435873004388378) (lf 1843419) (lf 1843419)) (node (lf 16980549861) (lf 7674539171474529533974) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 335897) (lf 3514795) (lf 846766900636844064) (lf 335897)) (node (lf 7046897705) (lf 15301927012) (lf 7046897705) (lf 7046897705)) (node (lf 98531217821735768226848774) (lf 1008923970718318670) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 130307766132933) (lf 124808529936464) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 10805715087) (lf 3440955) (lf 1153040262869221412) (lf 10805715087)) (node (lf 855780697633505422) (lf 9371756731943835041836) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 52232238784583) (lf 8855446079352376918102) (lf 52232238784583) (lf 52232238784583)) (node (lf 909355) (lf 855787292689154060) (lf 909355) (lf 909355))) (node (node (lf 12416458905) (lf 3178857) (lf 999903583498125374) (lf 12416458905)) (node (lf 9002857885867424645268) (lf 963869284357554228) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122609976631495) (lf 1022439170734014478) (lf 122609976631495) (lf 122609976631495)) (node (lf 141303419347177) (lf 8191210130727875624974) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 270361) (lf 819754097288069172) (lf 270361) (lf 270361)) (node (lf 139100906021045) (lf 117660227125306) (lf 139100906021045) (lf 139100906021045)) (node (lf 6510338127) (lf 1022425977802244128) (lf 6510338127) (lf 6510338127)) (node (lf 17114783959) (lf 1153012774138593302) (lf 17114783959) (lf 17114783959))))) (node (node (node (node (lf 548875) (lf 1711436586065756268) (lf 1153030366324899862) (lf 548875)) (node (lf 8338730055520019054755) (lf 102263641718842) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12819325111) (lf 8855473085556978401338) (lf 12819325111) (lf 12819325111)) (node (lf 139652943790294) (lf 1022413883576811558) (lf 139652943790294) (lf 139652943790294))) (node (node (lf 1006739467) (lf 3293461) (lf 855787294031331360) (lf 1006739467)) (node (lf 1400995) (lf 1035945571099918422) (lf 1400995) (lf 1400995)) (node (lf 13490512069) (lf 138546787582030) (lf 13490512069) (lf 13490512069)) (node (lf 135805324288167) (lf 1022435875822960708) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 12013723795) (lf 3227975) (lf 846777896827027504) (lf 12013723795)) (node (lf 132503030833297) (lf 123156845821996) (lf 132503030833297) (lf 132503030833297)) (node (lf 101553901283135817486237712) (lf 1035953266674679908) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7584194637) (lf 8191029986742780477454) (lf 7584194637) (lf 7584194637))) (node (node (lf 12684894363) (lf 3252619) (lf 8191327250706466537534) (lf 12684894363)) (node (lf 100617327796375) (lf 102266795671606) (lf 100617327796375) (lf 100617327796375)) (node (lf 103972048137830297584074776) (lf 1022407285433204758) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 974947) (lf 6051252713483388846100) (lf 974947) (lf 974947)))) (node (node (node (lf 1597603) (lf 141304358953183) (lf 8191075029336124031002) (lf 1597603)) (node (lf 6641602578041397330052) (lf 1035940073541779532) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 97322144410151951708749891) (lf 126457528238156) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 141302345490641) (lf 1022421580829409328) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 42334217707533) (lf 3309861) (lf 7674737335355692335136) (lf 42334217707533)) (node (lf 130304007577765) (lf 1080987064797626464) (lf 130304007577765) (lf 130304007577765)) (node (lf 13758980291) (lf 138553095848026) (lf 13758980291) (lf 13758980291)) (node (lf 66527500754985) (lf 140752723837016) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 5838921751) (lf 3178841) (lf 1153040263674527792) (lf 5838921751)) (node (lf 12550824083) (lf 1135001672419835948) (lf 12550824083) (lf 12550824083)) (node (lf 6107586627) (lf 1022408384273760268) (lf 6107586627) (lf 6107586627)) (node (lf 16980484269) (lf 7305631307199385174030) (lf 16980484269) (lf 16980484269))) (node (node (lf 1548437) (lf 3539325) (lf 1153049061244076102) (lf 1548437)) (node (lf 8120639541) (lf 125356540198966) (lf 8120639541) (lf 8120639541)) (node (lf 14967070931) (lf 1130491477735243802) (lf 14967070931) (lf 14967070931)) (node (lf 2056371) (lf 7969930269934786052116) (lf 2056371) (lf 2056371)))) (node (node (node (lf 1171591) (lf 1157564759124345056) (lf 7674701303260138422298) (lf 1171591)) (node (lf 15503646887) (lf 14362386518) (lf 15503646887) (lf 15503646887)) (node (lf 125907840344261) (lf 9372026965513663807564) (lf 125907840344261) (lf 125907840344261)) (node (lf 811075) (lf 1130525564609478712) (lf 811075) (lf 811075))) (node (node (lf 1187857) (lf 3473717) (lf 8560081973902582349860) (lf 1187857)) (node (lf 12819243175) (lf 1135039056553410672) (lf 12819243175) (lf 12819243175)) (node (lf 13758980293) (lf 139653412798566) (lf 13758980293) (lf 13758980293)) (node (lf 1080992019110461608) (lf 7010456379322219577356) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 3825410069) (lf 3490145) (lf 7969930289725995352120) (lf 3825410069)) (node (lf 101716973625493) (lf 1008905279020580916) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511432038939215151126) (lf 1022405085873045518) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 62129454063665) (lf 7010591488410552565774) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 4228079631) (lf 1026915279751708679) (lf 4228079631) (lf 4228079631)) (node (lf 11585104749883086422042) (lf 918836583800078394) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 2072801) (lf 140752723329050) (lf 2072801) (lf 2072801)) (node (lf 2023543) (lf 6125039690877872898070) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1187975) (lf 3211529) (lf 6789149504627947126816) (lf 1187975)) (node (lf 12416524455) (lf 16107217008) (lf 12416524455) (lf 12416524455)) (node (lf 963880284776317062) (lf 1144031961552699470) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 128108474179749) (lf 124809469460574) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 11879456909) (lf 3350935) (lf 8560081975002093977638) (lf 11879456909)) (node (lf 1071961176731336846) (lf 102266124582956) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 100949364644900102929465414) (lf 9372026971011221946454) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 109412288176133264657432618) (lf 1153035863212032012) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 3959644179) (lf 3342697) (lf 140750643232836) (lf 3959644179)) (node (lf 31339772698647) (lf 9298140896832749518900) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804653068439) (lf 1022399588717477908) (lf 135804653068439) (lf 135804653068439)) (node (lf 141303419347121) (lf 8191246159524894654478) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 6509830169) (lf 1035926879402246196) (lf 6509830169) (lf 6509830169)) (node (lf 12685058221) (lf 126456320278586) (lf 12685058221) (lf 12685058221)) (node (lf 6376087639) (lf 1130525562998865952) (lf 6376087639) (lf 6376087639)) (node (lf 16577650871) (lf 1153018271696814102) (lf 16577650871) (lf 16577650871))))) (node (node (node (node (lf 1138821) (lf 1711436586065756268) (lf 8191327228716233981974) (lf 1138821)) (node (lf 55528894308389) (lf 12483354682) (lf 55528894308389) (lf 55528894308389)) (node (lf 139650796044470) (lf 9372080998813587701818) (lf 139650796044470) (lf 139650796044470)) (node (lf 53332689952801) (lf 1022421580158320678) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 9597722763) (lf 3277079) (lf 999902482107449376) (lf 9597722763)) (node (lf 12550758539) (lf 1135024762902249558) (lf 12550758539) (lf 12550758539)) (node (lf 14027399365) (lf 123159664394326) (lf 14027399365) (lf 14027399365)) (node (lf 9076870068535266394278) (lf 1022431477910601798) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 7748434236364146507923) (lf 3375437) (lf 855787295105073200) (lf 7748434236364146507923)) (node (lf 3959857203) (lf 138550008840236) (lf 3959857203) (lf 3959857203)) (node (lf 132506252353741) (lf 9372081021903331885156) (lf 132506252353741) (lf 132506252353741)) (node (lf 7315693613) (lf 6789095451536813932558) (lf 7315693613) (lf 7315693613))) (node (node (lf 1269909) (lf 3449251) (lf 1153030369411907652) (lf 1269909)) (node (lf 7010591510958326464662) (lf 9371783759039157452854) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1008925627905540248) (lf 103364160151574) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 679987) (lf 7674566191972782178324) (lf 679987) (lf 679987)))) (node (node (node (lf 172037) (lf 141304358756543) (lf 8191147086930162090010) (lf 172037)) (node (lf 8412526040113757855876) (lf 1089614) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 13624729795) (lf 139651667968076) (lf 13624729795) (lf 13624729795)) (node (lf 17248821465) (lf 1022435874480783408) (lf 17248821465) (lf 17248821465))) (node (node (lf 9887797121270329483268) (lf 3309863) (lf 1153030366995988512) (lf 9887797121270329483268)) (node (lf 103915460010125) (lf 1144037459715145824) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698504331) (lf 131956428636256) (lf 14698504331) (lf 14698504331)) (node (lf 66527500738601) (lf 140753059471464) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 118209782145171) (lf 3342681) (lf 891816092660973624) (lf 118209782145171)) (node (lf 11363716797751741530148) (lf 100067638165556) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 14430134419) (lf 124807187365900) (lf 14430134419) (lf 14430134419)) (node (lf 8523751535) (lf 8560009904213916385294) (lf 8523751535) (lf 8523751535))) (node (node (lf 2214813711) (lf 3441023) (lf 1153043564356943952) (lf 2214813711)) (node (lf 101717107974313) (lf 138550679928886) (lf 101717107974313) (lf 101717107974313)) (node (lf 14698569883) (lf 1022418280818081818) (lf 14698569883) (lf 14698569883)) (node (lf 9224480056518695862450) (lf 1153043560330412052) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 139271) (lf 141304291786976) (lf 1153030366593335322) (lf 139271)) (node (lf 3288670247) (lf 14630469639) (lf 3288670247) (lf 3288670247)) (node (lf 1026932878448541828) (lf 15033172046) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1859779) (lf 104466221916222) (lf 1859779) (lf 1859779))) (node (node (lf 5435957263) (lf 3424567) (lf 8560118002699601379364) (lf 5435957263)) (node (lf 16040583345) (lf 1144052852877934716) (lf 16040583345) (lf 16040583345)) (node (lf 130306155323589) (lf 16912449656) (lf 130306155323589) (lf 130306155323589)) (node (lf 1080992018976014504) (lf 846764700271378444) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 5973155865) (lf 3391845) (lf 8191327247407931654200) (lf 5973155865)) (node (lf 134702859460773) (lf 117659824472116) (lf 134702859460773) (lf 134702859460773)) (node (lf 119311441748167) (lf 1022418280012775438) (lf 119311441748167) (lf 119311441748167)) (node (lf 13577312605488242360368) (lf 855787292823371790) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 6375530511) (lf 1080958477629521964) (lf 6375530511) (lf 6375530511)) (node (lf 105015911276699) (lf 918836586618650682) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332690034775) (lf 1022413883174158368) (lf 53332690034775) (lf 53332690034775)) (node (lf 8121147447) (lf 7010483406417541988374) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1187973) (lf 3326217) (lf 1153012774809681952) (lf 1187973)) (node (lf 15637749925) (lf 1106040) (lf 15637749925) (lf 15637749925)) (node (lf 1035945575395639430) (lf 1135026961187029070) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9003056068993060733092) (lf 17181409379) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 14027202705) (lf 3473729) (lf 855787294433984550) (lf 14027202705)) (node (lf 3288702993) (lf 112161729380396) (lf 3288702993) (lf 3288702993)) (node (lf 53331750412365) (lf 9371954915616207143002) (lf 53331750412365) (lf 53331750412365)) (node (lf 1941675) (lf 846758103335731214) (lf 1941675) (lf 1941675))) (node (node (lf 50031738707987) (lf 3285391) (lf 1044949475376562256) (lf 50031738707987)) (node (lf 93696104730989123407855638) (lf 8855464075059188760628) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002144061571222) (lf 1022418280415428628) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 132506789224625) (lf 8560226076996030562318) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 123156108083344) (lf 837769595174993974) (lf 123156108083344) (lf 123156108083344)) (node (lf 1135011022429913260) (lf 139650460008506) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 69825364418639) (lf 1022408385884373028) (lf 69825364418639) (lf 69825364418639)) (node (lf 13872496543863466164312) (lf 8191183113528157863958) (lf 13872496543863466164312) (lf 13872496543863466164312))))) (node (node (node (node (lf 1204359) (lf 9445872513900345131196) (lf 1153043560464629782) (lf 1204359)) (node (lf 88255274414891845003001860) (lf 112155421147141) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 3825606689) (lf 1080976068271784012) (lf 3825606689) (lf 3825606689)) (node (lf 1585320401457250336) (lf 1022435873809694758) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 10403045515) (lf 3490079) (lf 7674701306558673305632) (lf 10403045515)) (node (lf 11068532859376786292772) (lf 1080983766262743130) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 15638077641) (lf 14362280022) (lf 15638077641) (lf 15638077641)) (node (lf 1908841) (lf 140752723689542) (lf 1908841) (lf 1908841))) (node (node (lf 10182836929063844724740) (lf 3490127) (lf 140750106263600) (lf 10182836929063844724740)) (node (lf 12282405043) (lf 8855419034664868462636) (lf 12282405043) (lf 12282405043)) (node (lf 1080987069898653896) (lf 1144052852273938552) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 16175177957) (lf 7969687072256372719630) (lf 16175177957) (lf 16175177957))) (node (node (lf 10805747853) (lf 3187075) (lf 8191291226307494019142) (lf 10805747853)) (node (lf 9076653869361651826838) (lf 981884780365332534) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123159866572952) (lf 1022431474689376278) (lf 123159866572952) (lf 123159866572952)) (node (lf 2007267) (lf 1153018271562596372) (lf 2007267) (lf 2007267)))) (node (node (node (lf 1220741) (lf 9445881521099734106302) (lf 7969822186842263846938) (lf 1220741)) (node (lf 88859811120682653817520134) (lf 123154362794062) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1613893) (lf 9298167931624653324364) (lf 1613893) (lf 1613893)) (node (lf 17248821409) (lf 140754334122032) (lf 17248821409) (lf 17248821409))) (node (node (lf 11611021453) (lf 3440941) (lf 1153035864554209312) (lf 11611021453)) (node (lf 8707709976289488486564) (lf 125352379449351) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535388872717) (lf 126459138850916) (lf 44535388872717) (lf 44535388872717)) (node (lf 108807751488355205353373736) (lf 7674485122781442850828) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 963870386017198214) (lf 3473755) (lf 140750106329144) (lf 963870386017198214)) (node (lf 103916265447603) (lf 102266661453876) (lf 103916265447603) (lf 103916265447603)) (node (lf 1761367) (lf 1022431474018287628) (lf 1761367) (lf 1761367)) (node (lf 8523735119) (lf 7305658328797149446158) (lf 8523735119) (lf 8523735119))) (node (node (lf 4228128791) (lf 1105925) (lf 1153049062854688862) (lf 4228128791)) (node (lf 101717040857240) (lf 9298140897932261146678) (lf 101717040857240) (lf 101717040857240)) (node (lf 122610245001371) (lf 1130507970409906202) (lf 122610245001371) (lf 122610245001371)) (node (lf 8121131061) (lf 6493947550754970746902) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 204805) (lf 3227907) (lf 1153040262198132762) (lf 204805)) (node (lf 3825541157) (lf 15033491552) (lf 3825541157) (lf 3825541157)) (node (lf 56630687948871) (lf 983118) (lf 56630687948871) (lf 56630687948871)) (node (lf 57731139018789) (lf 124807724630084) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 3288604689) (lf 3277113) (lf 140750106165284) (lf 3288604689)) (node (lf 12819193999) (lf 7896017206044386557996) (lf 12819193999) (lf 12819193999)) (node (lf 130306155323533) (lf 8855419057754612645974) (lf 130306155323533) (lf 130306155323533)) (node (lf 893003) (lf 1153009474932572172) (lf 893003) (lf 893003))) (node (node (lf 14563877015) (lf 3408231) (lf 882809993186279486) (lf 14563877015)) (node (lf 9002857885867424759972) (lf 131953475846196) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122610110881943) (lf 1022424877082640398) (lf 122610110881943) (lf 122610110881943)) (node (lf 132507192074417) (lf 1044938477173276686) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10551960982613844508686) (lf 1144008871808172037) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 9224218816401005428890) (lf 1080966172667134010) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 53332690001999) (lf 138001327063072) (lf 53332690001999) (lf 53332690001999)) (node (lf 7986798679) (lf 8560009908611962896406) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1253521) (lf 3260685) (lf 846777895753285664) (lf 1253521)) (node (lf 1400875) (lf 16912539772) (lf 1400875) (lf 1400875)) (node (lf 5973286983) (lf 1144037459110920270) (lf 5973286983) (lf 5973286983)) (node (lf 61029942616103) (lf 1022431477373730878) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1812111379) (lf 3178821) (lf 1153029267886997542) (lf 1812111379)) (node (lf 7583703057) (lf 918828890037256236) (lf 7583703057) (lf 7583703057)) (node (lf 53331750412305) (lf 1135026961187274842) (lf 53331750412305) (lf 53331750412305)) (node (lf 1859787) (lf 5903633721598635327502) (lf 1859787) (lf 1859787))) (node (node (lf 14698111123) (lf 3457393) (lf 1044957171957956702) (lf 14698111123)) (node (lf 101717107957911) (lf 1035926878395613236) (lf 101717107957911) (lf 101717107957911)) (node (lf 1777753) (lf 1022425976996937748) (lf 1777753) (lf 1777753)) (node (lf 8892402629997261095088) (lf 8560289127390813863950) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 3422855203) (lf 963870384875814966) (lf 3422855203) (lf 3422855203)) (node (lf 8523341883) (lf 8855401027962940342330) (lf 8523341883) (lf 8523341883)) (node (lf 123710025195735) (lf 124807187562532) (lf 123710025195735) (lf 123710025195735)) (node (lf 1040507) (lf 140750106050582) (lf 1040507) (lf 1040507)))))))
set_option maxRecDepth 524288 in
private def p40891 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c7e2f685f718ed21ee4d0887a9d7305a4750c0f30115389675c8e250d063a8298ec0f501154c6e05f82c29b5737440da8daaa63301b410e9317915221ba439c873023a25dc44653158b22492e036924b12654c4e438898f124522ae4c788aaa6234734210530f82d6022a636c5f118d94c3614083cca6170c1c984c74505d94c1e1e688ed0b594c1612e821aa60703d40fb80870a4d47661f491d8a6030cbc196928aa533201c3a5929891db23b447d8942a5ff201c3f28747107d4bf630f91fda3fa24e297dc2810506086a97cc0f303ed4b1e963883ea5ef24f42a9892b932e24aa48fc951123d4bd607b808aa4bb23ec47649639302258a4d8c80308124972471c9b111c620963ff88250f260f22979d20113454bc63a982f305d14bbe40183fb24b9484640183fd02ea4b8c1e586ed24214bb629685d70b494bae40181750bba16a2974c0f70a524b9e0448310a5cb26cc47192e387fa473a435c93903da21ac4a3861ea5c3202c40f87a307b14b7e4d38948a507202c209874b0e0e16fc25b84b525060f82930c64d24c14b763ec873b10454a0e1969282a4fb117c342494f929e49f296dc0e901994b6636792d784f20f1296ac56d07414b4e24d808a9137267c44d52d1a49601b2967c3bd22b54b36296854ea5971a4436952c98e461dea40bc737102d4b1e3d483d8a58b1cdc41149758e8a1e02377c9750ddd4b0e3a1883ca5831d1417452bf8fce20f295ec45f23594aee3fe87db104d4a3640587b5065a0cbc94685c090cb21944d252b989f21d52938c80109521c6493852b785221c1a95ac7b3065a0cbc959d28b0e0d205e400894f102e49f2958c80b0522104c3a583d90f522112957c29107d24ab639880c10585205e49c882310d61e1c40b52ab936624e293ec8010b52169c372927c90531ffc414418790160a5c0c383dea55307b430f52a78e7e20a2952c74310854a8e21292a1934a269c47952138fba209a4a7c7fd136226d44358865134624ec909486790ce253a94fc41310a5166608681408b2b165404385988af7202c20988448aeb15ec3d38574901f1ffc4079263253b1ffc3ec873b10491a263268688a537211c41f5299882620fa94bc415107d25c643589710ddd475632987a3064e475490e82710ce525064338940a52b17c43ff9293101e268c4358939136223e2949c5f1095a1cfc3ff87870f16208c29285a4a523269c49d528f896e4a3625a8030a51712cc25780308a4b149449d52898f6e4a1e053843b022a00c2942c3eb0e5e0afa941c32f00614a0617c8752a4ff25844db527d8f22208a93dc6570cb200c293cc7db0bee208a48cc981123149de4d289a712f549d68e58978a4e71cc491c5271936a219449d89b110d6268c407878b0b4949be39b926d8ffe2092935c2f90ea949a632987c70e4e19ca933c29105d9499606082c0a4c7494c4d84961932e25821dfc3bf0ddd498622f8688a4bf0304162525d86320f2292dc15f0271208e3ff8822a4b305ac1e252578a6615f292ac93924a726cc4d152518e920942927c105025149363a4921ca49725dc439524986561edc088839a86cf10c4238435d808209ac102823282170d743d183668213042c08487b6a48f0c841ec524582721fbc09d51c5863e0e6a861c7ed238942e63d487b50ae515762aa855d0f6d42c692290b108fa42e285ed0bd2186122c85c50bd891a122485e524588fe12248575243807e058c04552418d221254916523f840a08c411787cb06c148f61028230a477015491d50b5a4721c1c4048188a15709b413582bea14f429c85a847b2155429e2408487214d48ee21b846ea473202c1458706a4530a1c9144001801e0004221523784ae099483a522d80a648b291ac05304de022a919c74b082d48c61438731245f12c4383522d84a200bc239522b8922149a914c74905d5489e02a849501154896865874f217d488e1588310a4431dd41e180870da922a64d088a88037014c00d521d84d6487290fc16703ed4876029820504a1006e128801b0115486e007800500024866036846110da242e4cf890aa42f1ff490a85a9079624e43c6886b102f268c40b52158ffa238c475886b10ce268c4a092138b4e16a43c586df102d48463cb85aaa41f0a2c162819b07bd483640287270f8e207a905c7ff0fba10344155209893e022a903c9a310d6238c4c283c90dd61e62902c6db0dc21e641e492039312265c47352019366238a8ffc7ff06321f741e891e3104947f64d989468a4b21944da451f8a3e020c29251fb89ee129c26251c7a38e17028fcd15f1dce12fc8b151f789ee187a8fac3a5084547ce19083648ce3194c33851f18fde1eda47cc7ff0e7e12b441187910b4921a643488f8a3df05d41e851eda396251a8f5c12f03b947a640a86e10791479e3e1871b102147963ff882710521e1c36c8810a3bf0f2c3c691dea3c726d4472c9a711c947861d78422a3bf0f343708810a3bb126c36a51db8ffe24e449d886b10ca268c4da880f0db2208a8ecc28b07b925ce37789b5077f269c4b943bd877e02141de51d78f761c6440851d5864e0cb412851d38b021f548e8c7bf075e1fea8e7c80102ea0f328e6c8f1239726cc4d851c98e3620528e3c5390a7600c28e2c6550e92093c34e51c3886e11da8e0c7e910891b3e03f808506211b3636680890d9d) (q (ReplayFast.packedGroup 6 0x201c96351c984f2488247cc5f111f13a8640191ee936710248ff49a789964e124d0c64d2705267e4039296932f202c9a549958c9a4cda4c7c2791d4126363ff9252931700e497d498590064c324c0c80125d925fe01c930492ef1ff48e4496f80a647524b6c73124bd25ae403929a92bb1ffc9094001890a00024acc0ef2445198632586608d0b1934342421d8072087210fc039043d086e01c821a888b00ec22244438076110a223c03b088d02d601a80b4816300d405840b3806a02ca05bc035016d04c60248130823f00dc08f40c9808e032211ec04b047908fe025823e8477012c11d42438096090a091c0370245112601d84488483012c1204121806e048208ec0370239118e026846288cb01342324461809a1182234c04d08d1119e0268466904f1ffc41346878c9a1a1a4abc9a712ad21de4d98876885f26cc2174875936621d24a8c9b312b9234e4d988d2802b25dc00a490592ee2412456c977115921fe4bb887e924b25dc4b5488592ee2212488c9771249243e4bb891090bf263c42f4903931e240a45ac98f1169222e4c7888a91f7263c48748db91f6236a468c8fb11a1228647d88a0925b2544496491b92a2246a44fc951113d1bbe4c086ee84d3260413442039302080a4a2c98112fd24de4cb8994919b265c4664909932e2562477c8ef1211249e477896e922b23bc49b490191de249a47ec8ef1229231e4a2896c9177251446348b7928a22da457c945115d21764d0885c91632684480485b933e216a452c99f11611e664c687989147262c3cc4877930a1e62217c8fd085d09a645d82688407229410148759146080a036c87700d921be43a806c90db21bc036486190da01b200ac8610029218e431801490bf217c00a485d90ba00521e6c5f5081605d41e587970ffe0f3437687930dce20ac49dc9b5134e24ec2d652a78ffe4a9a1e4c80307910f4640183d08797200c1e543cf90060f3a40ac7fd1029475e3fe91d690571ffc41545a9900216a22d6c8010b59169640085a48b4f20042d345ab900216aa331c64b0cc519963258664a6fb01549be537b809e4dea92dc05124b54d164039344a5b7013c96d53438caa4d0a8ecc80b23b14c2e143930aa54b201c95252c3900e4b0a95fc807257d49160289244a4a3014c928524f807e493a1b3c05506cd4a1614592848b3301442cc52798e7e49e2923c80b248d48f6135923ca48309c4920425180a60942239c05508e511de02a847688e30154238446f80aa11ba23ac05508e9470e02a91c29083201c420483f900e20fa421c807108520f6403883c908b201c42251c1900e4702118c04104610f8640583e08b8320242e0420f8cb2083a21ec65708791a7632a869c8277014409d413d80a204f20a0c051028104fe028813e819b013c06640c3807a030a094c03f025104e602881388ce7194c33946778ca619da34dc6550d351a6632a86988d2f195434b46958caa1a52117c041045d08de0208236846701041194235808208d2229c04308a51146021845088af010c22b44558086115222cc04308b10f6640583d887b7202c1ed43dd90160f721efc80b07bd479e3fe91e68ceb194c33a46798ca619e240fc805103d4e060279380a6df01049b753558e4a4d529cec1ed21494e6e0f6907c90b7216c00a53998c5a165a9cbc0a30e0d046e036811b111221ba9cacf83036e418a9c9c4730cae10e43db53918f6e045c054538f8e020a5c14a87b7271b14d429b8030a717426c8bc861922f902a638080a8a65b054401d932c81531bfc054927aa713426c89f841f223d4e1e21d84b9004a14f29c2c6250a414e0e39d8686a70303ac9bd537f850e03ac07882eb243a0b029bec43708e14dee05180cca6f30b2c1648398a6ef0a4420782eca6eb013c02982eaa6e71c5c10c829ea33b01542ba50ffa1fe46729b8d06b1f360cd4844536f80e60084119509da13a3cb4274909ea5bf472c4aa49a5a5be2692471c7fd11c54db63e0871310231ff440848d7932e235c1bb536b8d3e0bcc3be48c1930223029b4cce313514d9e01f804126cb35ec6ff83351c854d8e8e6842290271ff440942a5854a1c1a929c52d0bda169a471c81124a6238a9b0d36122d124764c0891ca6c3197c8af535f880a203a9aec5ed10454d6e2d98188a6b326bc43484208aaf155c3db50ffa1fe1a0c8cb495b862e0cda467c33712b62604467535785024bba9aac03d00820c1c14382c0917f25644cb88bea6a70c541d28374a6a31bf43c05203a4061e629a7c2d51d0d4d3612a8e20a64b4c94036534b859a0b541f0534980da4c9405b53478e8a0a4420782f0a68b1d0c41f53438e821a5a9a0d20111e124e649c89b3128e186a99fc32707314cf61f482c4a67707b486453399302256a99bc73b0d0921c64c7887100d94cd62889313a62601b298bc06d262e086a999c7c10e26192c1b182110cc62044998c959132e26a2997c15d0115224e4cf88929d43059c7504987934e261c3cc487390e601b2996d329023a4cae498888993422222994c4850b214c9e03680b1264b21ec4375323a646175c2ec85db18dd4c8e9918c7f0bd633aa991c5ed0be2319a66ecc710bee3372632cce50bbe31e22f0c5e10bca3192990c51d01154c7e1bb89b719c7265c46b4989932e26243cc48cb934e232a441c99f110531b698f8c6d19c5) (ReplayFast.packedGroup 6 0x5302944c4132511304e5ef883b18265134a45549792661632609c83b182651360b683ed289a20dca46c29107b9304e5d9944d106620dca49894310d2228420081df018a0a44176949505e6304c213544d8b42523261cc72f07d6207a609c3a507562e12608cbb317bf0c9c207947a907720ec669494f8fca4a6241dc83b292e250c4a0925d135a253c5ff8c1317be1e34607c17528992ffe20294b897bf528c971494fa96220eca4b893d1256338c3138603129e267c5d9494f880252145ff8bdf0a5a04bc3f1855308b6117c60787e50e8e1a7411c837b0756304241dd4b1299620ec19385cd19aa1014a5c8941129e05b49e48c39252a3172a66c719102920eea5885a1176620ec20087dd104e49c42e68c30a99752c431385a1104251bc41d54c9821a04eaa63c29107c153163c886e50b49530e85281a907b552c62d094bb10b252c2a60c3a5297f0c541bb547b852251eaa42c40102ea5212a5ec28b07d20f62a5dc8210c1552e64dd89ad23c952de0ba83fd23bd52d60978376a89b0ff4a264bd597be13dc5ea54b38fd2104441f54b199aa52c4a3a899f17661004669948517e152c62d0946f1076334aa57c7d1290d529e4a1894124ba26eca5354ad84321f1433154ab881a2572a54c6ed07a1529e2058829104e1b9c3c983d0a8931f2440f51d5a892475440f499f8fd21d2c4cf54a58fa62622a51c6e11021528614382c2a93f0a1c176549d8f961edaa4dc2870e0d52660ba83cea92f51d4a45547d84320cdaa37c411064e1fa4a3e883e98731c64a37457b8e9615ea41dc83b19a92d2e116836495fb0f94451c321283d20ee5d9883b0c061734a288c1f0b4a25044d688a315fa516c40848a3935a1ff418a87c310221b6c38c8c3911452bf638c8b4b07ca0c8438487190e261c6c57e8c45045a483aa4ac3e5248d20ee5d9948d106620dc41d4f95832e06447ca483b8ba620eca49c1ed196d20ee200949302da51a441d89af10d247d45af483b92ee20eaa34c3e528d1524e200948b12860a44450886903be031417682f3084949ce9459272a56b0c849c7924698731f8c61c483b901629bc5388b1307d20a2c39891d907be20ec95a549185224a6494487a9033a0f82a47c3ab0ff5523630387e72531522e2d484ad18b9522685283d52061482e18c84072415236e46d8798a7771f2c9dd54879022498c413548586325132a41d38f07bd520632a87eb0f6d51fe3e58670a8fb1bf4a3dc3e1033a0f62a3cc097006151de3e18b5ea8eb05d45f853a18e324e82a39c1590271482e4a1894124ba26ec75086e7241551c61168672a8df1c6c57e546d8fd61a5aa35c19707bd51a619083da983f12b42548c1ea8cf1384383546582ea0f4437692eaa8c723b497554618f86204aa2fc9370ff551760da81b92005516e3dd8cd0a8b30bcc9575457811202142cf545582da16a2a29c705058551462968c9ca59b04bc3f192cca89f0c641e5544da42a0f2aa25c15f027d23464688798a3ab1bc437b91d4a8931e6c3d1883f0dfa0f62944c74b0522475241ac83510624a2491c544782d2167ca22c08303ed510e37685aca88349542d4543f82ce0f0aa1ec22d12d950ee03f8528a8730c841b054378bfa101495353c987d24f22a1ad017037a3deaa19c6470c824302a18c15b027150be3a58844a85b08b43958678a85724dc4735429904e47b430e542787aa105aa12c3210f6d508e1fe93f0a843204c4d2861ca83f0a441ef541d8916099c989d3130a1d506e4a089bb104d50664328810a82f1f0440854158516491aa09c223057d504621a8450a81f1f943a3883ca81b1c6c40851dba3b6169436f86e5281720449318822a813101441354078b021872a02c949128e21948e5940390221b6441154018d3e116c34a53ff9282169a9fed26310214fee3a48694a7f3082411753f78472116c34e53f5862e4fc29f9c43108dd4e169d484f7270a26b29f8c81127df4bcc1e553ed935a219c99b53eb8e8e1f9434e869527d309c436b53e7836a401a065c29301960bb29f2d0bf216e13a479c53e3821a49129f0d2910b494f7e22188ef00d94f761f68416a7b725444c853d9a18a42dc2a48fe0889f1ca42278670a7af0e8c1af53b58e4e4ed29eac86513254f4e08693d182ba04e29e7c16b0b3d4f3613e86d0a7971ef435187f8a7930a2c1ef53c784fa1b524b2c3e507bd24b613c83ba923f12b4296895f12ca4a4448f892d0b5a13cc0e48552a78b21bc45b823aa787096c43853c185220f629dfd3a10b514ef618b83caa77708b41af5283a50646fa9dcc26704b226829dbc131112621829dac7c70ce14ece04f92daa763027c0664981895226029d7c74b257d4eb63a58842a75713dc8cf53a98e3220429d3d25510254e963dd93a38e324dfc9d0d25510214e7e396881ea70b219c30d538384f6022a9bfc52d269712a42d253499e7206fc789533783da1872999c273046d4c3613d86d0a60f12b42d25305805a04e297dc10d02714bb625485a8a58f1c64407529b8aea15cc29b8138a52f16043fb51a984f61b52884d1090d0646a2941d15b0fea46ea93ec43108e5497e42d8860a4a700d49a4523f8ffa4cca911c291250548864019306a41f202c90751e98ffa47a2909c30526fd471e40491c6a40b010491f51ff8dba48128efc7fd23bd47be3ef927ca3ab))) (q (ReplayFast.packedGroup 6 0x568614083c8ab3f09f41e1559d8e6e1f44358957f24d94f5e4dc89b7267224dc33187f904224f5aacdc7a906bd561eac389b8ab3308b439582be92af255c4bd5597a9c626daacac6b12b27198cac787f8ab231ac4330558f92ae264aac6c1692b1703d40fb5589864a04941b05587928a1d4aac2c28b2879560e8e58822ab0349d441154718e5651c295ac80b256955fe93a8750aafb0cd410d557b827a55e6088810f0f6d55de3a482e8aa2b057ca8a557581fa047aab9c32d052a0f7aab8c47b085a0474aa18442aadf1a0c11e556d82ba09bc1c383c0aad700d406e88608ccf199c26b84528d171a2c2384001800202ca3b4c49f0a521d763b4875d0e0d55a61a78128aacf1c7c36955658c6e18d43c055638f9619e244cc8fd1131555e08c833506c62d72aa9c04d00924032a9fc747108922ee43788bb060142dea9f90b726751ace30c91ba8d57012c01c81fb0d5608f445288a710c21acc10e5535aa42229a9cdc443243323bc44050b7aa7e4ebca07874d0c224e6c85b81ed243242fc9128613218a555c36a5219a75e267ca9f81ed216e1d3490c807f01d604fcaa952198c22149a85bd39b2a7e42dc0f690bf244a184c25090c4a16f11e4044808727360bfc17e953f093a124424b85e7133e0f0ca9a841f218a42dc856956302ae0134216803b243154d6a9a908caac743142a290b6aac3022468e5553aaa63ce2aafc1ed218955760f690beaab703dc2945109a21246f2aabc0850b2d554e0eb8fe0a73754fc9d7939b108607b479c81d103ae40c47f0899f0b3154ce008823a916b22ac45a81fb2a65210e3a582d510854e6ea9f939aaa9f550c08e554b82d207daa9fd53f281e1844aa9955703520644aa581f702b6553c309905f039a406aaa7d05d039a4052aa5c74d0106020407986d52a9e552c3a79178aab31844aa25557a75e18442ca555590fa02caa22c169288a5502aa9c1a92301554624a8474aa9f46e430991bcaa9b1b3c0fb554ba26244bc309912caa932c542c08b0aaa8f1cc4a4d5545810e07daaa1c8ef112155060b4859caa7f1844a9ec74d260554ee900953991e2108a98cc74f237d1aae01c86ab0d424c62a9bc0890102149aa9ac61522b154ce10e821b0d420e9411f5531890221c2a97d1f5254254b6386952b8f862042a94c369025e513480d55278fda1d241278696aa4b1bd438282be873f133426f8706872f0e7c3d48396aa47054407e854902615486452823ca9cf0394a73411382261edaa8fc0fd0239231644588c4aa3b0824119551b8cda08caa8cc66f0dad545e08f800b016154562b1813aaa2722b410e551187160dfc3db550f8d221b52a86c38f0f6d542e3378454aa131354228550781fe0472a82c56d08dd540e444811caa03087ca7fc23f29fb229445354fb915e223aa7cc09701ca0332412d1cb24022092a7bc7b30f4a0e72474c8030f1e1bbc47489b910491e3e3c7879529eb49b4a79d1e3079153c61398232a9df09d411854ed862a0e9419b54eb81e6487a969c04325a553a63378458a9cf025c06154e58a6615daa71c9370ff145ce2968caea12b45ec8b986172129538636c926ca9bf21dc4c854dd8f260f22a6dc257048153662448ea6a9af058c1b254d3870604fa35fc86f118e1afaa68c08100fe0f12a67c52d196151de1c1947582ba0f0a93eccd90f7e2d928f6d38d0aed3b663ec929d24fe265268ec0870785322e247927c989f24dc4db4c4d83f6086a54fc2ad046120ee41d85c7196e20ec2e58a9f0b9216cc57e8c4f189a322c39f84f7080a07b44148c8da3da187a627d47717be2ecc206895d136a21944094a9f907617242e58a9f1a3a313c0f68ed910ce187c27b8c8c98730a2ca3a8c38a997202c19391f0a9230a2c1ee54758f460f7aa37c327299d4e76200939ca89b056c09f4f8d823e222444a4a9f953e172c41d4cfd83923cb267ac8cd0671337e3e483e70642207c37b83de98270fb49444a9f953e180441dc83b19552a7e42c8a9e96d71004a264a9f953e16cca378bb30802104c60981a9273a32da58fc3351da92a7e41d8cfd19ea07b454f8c11106e2f7c66f8bb3080204bc7c691d928d22c7c5b58977254247d27c6c1910b323f5a608c41329212a7e41d8cfd182220ec67a87e7253220dc41981ed28ea25dc58f8a9f23b252f44a981910f461ed44348f8ca8eb100441d8cf50fce4a6441b81ed135e21a48fa8b6b24e70a44a4a4f9584c24b427c6c80b080247d46f0942516d53b665ff8cd4953f20ec3028a9f154233d458f8c7303da187c8ec94bd09ee05f43d9832d24e630ea767c41305224a643d483e0983f1eec4094c1387b60f743d486fd107d20ee41d8c130ba23b3ca3a8c1e9d9f304ca3a883b0b9e532c6098ecf07fa2fc2767c94324ba228441d85cf18265344a69883717e226149de949303be0774767902903363e54a6b8ed89d9f068c0c881a71f1a3b3ca6bc0fd028a0344047811f0162535643f888ca9a3250c92e883b0ba2173c609819d07ea0fcc0d494d1130a4ef457254d1981207b4a6854d3928649745f8898529a6207c3e493bd16bd534e3978b12a9a3302428f8bd52055304e41d85cf1825533e20794c69827304ca65c5a10c15307e60f85a8a9630d941b0820507460bac1798426a92f4b44a4b548b8fa2209a609c83b0b9e304aa26c12f0fc6) (q (ReplayFast.packedGroup 6 0x196473a8e2b1c8636ec6bd8e5f04ca037c13a8d09029a03fc2438333023e2234968804b009238546cc968b870e0942b44d6630f66194c32c879f0746054c1b0823326de0d74129927b01f639d47158d7b1cbe385406f8487009621cab43c88d02395a16020803d05895a0e06c9681812202c2b3fc6530cb253c2b3ec1650b3d2e1607180d51ac52dfe5c28b7eacf70dbc59b56799cce186473554d7877a535c1e1567784c2096c6fb5675807600e470156738916121c746531783f64c5ab38cc4f253959beb34886cacdb03640708d3eacd721c4436887d2a2f2224a8b56699112048ab33c4e308ad5996b1f8c9eacc700dc01d8d7cacc30d3c684565f9d4e1864756565d8e9e22ea707ce0f1c76095c7104e0f84ca096c707565bacb237ac6f686131bd15966b2c8ea30c2a3a92b2cc6190c2e3aaab2bcd830c323602b2ac16b0926167ab29c77727994cb607f932caca3021c04483c4ab3b1c2cace564f8ca61954668964d99861a846654b858d422e12b25c47d10d9586e329865504fa1b4c04383c49a13194c32c961a9a0f341c68286b11a11341e35186a91a0d592690088c8ac8f392c72384bf1a65591632f8de4ac87241444b5641809a01246ce563f8ca6195464d86a3193158f63d287b10caa195c2388578ac773adc75787f51ca958e625086d2ac6f20dc42b4b49875e2d22b1ac6ed0b5558ce329865904ee08cab18c30f0f0158be329865708a958b67578ea90c3237cab15c36f1b1958a67058d87066a3942b13c6530caa331c66a96258d42333ab11ce51083e38eab10cdfb0cbe391ab0fc0f10a415876452886098cf17f4633561b84ea08cab0cc7c50cbe0cda66ec82126463372b0bcdd91ba60cd46b956159be6395420f8e3cac273a6c75585491b455846183877cac17211c96156098e964702b03c49f0eee55b607b852682ff060c0bf8030aa1b0fec9ab9341084951c639b87d124d94b2e3e59470a4971254965405d809201747894a75a496162a4e0c6f10dee0bb2335c90f126510e61ae960106b71cac338405d80963d140268f73087201741c38f550cd648b47be89c1092a0d6a4e0c7cb00963d140268f7325960d6a335c04d1ee619ac9168f7c8cd7493c77d804b1e8a01741c38f550872012c7a289eb066a3cec1ae866d06b754347c1405d887201347b98a750ac63df4b05805d1ed658343e5866b2c0e3e0a02ec35b1df6582c0268f7314ea158c7be856d1f0214fc0258f45138201744f596112c12196c1ae8f3b066a55b47aa561180a218543098f391ef2056c07a808b246a09ac7aa83351e7501767c0853f0012001c02c805d0666047c4468891120a2454221858b0976184430a86131e723de4b07c0f50a410d6eb05804d1ee629d42b18f7d0872012c7a2924f06b60d4c3e58f3b1eaa58347b58abf1f064b2e13892ca957f1fd432f8abeac1b10c422a560b809a3dcc53a85631efa15b47c0853f00963d1423584950922123c90e8f831ef23dac79d86130cbe5826004805900ba162c2238c8b920a24ca53ac04b1e8a01347b992411f06322c7be9609010e022453a87f507863d52b04cc8b1efa01347b9804b1e8a49047c18141087200b4b0387cb08aa3dac53a8a650fea197c7aa83511e75581e0258f452ada3d54a86c7f514e9322e0268f7302be322a916c15f0ac6322e249859a887310e479c815b00963d140268f731ada35ac645922d0d2651d6abc8138a45b012c7a2804d1ee635b46b59431005a00ac08782510ae202242394c8b88723ce40ad804b1e8a01347b98d6d1ad60e441ca838f070e49242b8813a8873012c7a2804d1ee635b46b58c8b0ae210e49168391070e3da420d8f54a45b01347b98d6b191635b40258f450d2655e40a085718ad615c43db4c8b80963d14645838f245a51d47aa522d883e106c7a582cf1ed1322e136826f1e96107c7aa443980963d140268f731ada35ac6458f6b087248749208f3b0cee3e0c32f8a64887310e41c88395070e492409d4439810e0214239922d08720e54a86560584de0942b01d2452a1a04e2927c159249d5806102822e865b08cc1ae82770d2d0a56196829507b157fe33c82770ce157f6394844d0cf157ee39882c4ab231ef4ac84ee99dd2437414e911aabf31dc43b28706a51b1ed494642978e0a0a5414b91c6abef05b4afac52d0b59517e201895d0756517c4db55f388224702af8c27d02ce0f12af7c7dd24d9560eac18990abdb1c841f394488f0b1f6c29691da8f071e143788782abd71c8c28b877aa3df19348f755e982b604eaaf3d2550b5557964089255260d578ea0692772501578640893d50fed1aae13086aaabbf181442255dd892211d2aedc12f1fb957660ae813e92a325444d155d7935625143a8528d8b8212dc946535d8fb64d72aeac6b10fed574e0ba8fccaba349744de926cab9f211c40f55938e2e0ebc10c9592ab9b100c93655cb8d421cd494055c98162230e180887b1185571e3fb93db0d094cde2ee9336ab8b49b437383c8ab871fe4ae0c93712f90a7e17c829eab7f0ebc4ad55bd8fd61a52addc32707b14a063889280ab731b043a0877aab6f1d0c95f48d1a9da0c5446855b58c0220f2ad9c49b08b156c639b83ff11d156be92a85a6ab5b0eac1fd93572b574d0421055a9900e1fa4ad3c31f0f6d569617c8420ab471cdc38785030ea1) (ReplayFast.packedGroup 6 0xfbcbe08cbb0e121f2440f85d118561c5465992cb045a1dd416381ad06c95f06bda83ef14be296c3898719196657f46155449af82512465257c1af825ef49de925d135e23ac4a083170dbe16ac3c5852d192e5eecadb8847102632eabddd7bb19795f061fc83fb07fe2eb4b048cbcaf7f48041e455fd8f9608b44b695fd051a0a240188325024a0d92bded44902ea3292a24c5c918561c642e58cba87e30fc4a24520f86421c24615920f0e2a08b465957bb87fe53d43e88cb8af735c7c34a43d987f2100c1ec832717595ede2f885a8af6b2c3c38d8cbb0e3a174461554f58db21b84a7a57b38fda1a72bd8c4a10b3d4b56861824f25a94c3e13c930eaf5f09cc1568310af5b09cc11757ab893e1ddcbd4c27b0dad322e0a5842d0a92111c645858caf4f159409e57a5930e23541ba57a38912038c43057a1893a166ab9bc49b2e6d486606e84bf0892486405b44618a8a184c230866b8cd6162a230c54509ce118234dc7eb0d355e7e024814b10e151fe117947f04615e7604480830e8a0c42bcdc1fb04394e5e14982e3272d5e6607593b0a9d3126ca7457978cde08cabcac0ff02a20472bc9c15710e15e46392877eaf1f00ec48188710012110abc6c33502455d6e078975aa41309ec90440a5814e029438351a98eee46a2bc5c4d92e3d5e261918030af0f00bc118578581d61482bc1c7230e0d5e0638c84a909814c760ad931caeff1f9c9a2542590165092bbec3af26da4f549e5577ba79248e4bbcc18102fa49eabbbc2f9281a5dd693b8754aee7195c32a87b10f4a15cc672c49108e10bbe1778c6f0be63392177c5f90bde31e2173c2ef0dfa0b9a68dcbcb2186346a7bdcf7b0a923dbabb8c9ab26721992bb7c32727815db607393b0a3631eeca0551a59ef646c427491a4aed71d0434a551f828a547abb4c56d02755d9e0ae838302715d9696897639266163abb0c87b2e2d5d7e38f8672aebb00b42374b678fea0cd45b3575b89b2030a08ac64303ed044e08a8112aeaf023cbab5759810a02040fb575781a202cabaac2a90e0d5c562739714aea707ec11d57518926022aba7c63303ed5d3647e806cae9712ec05957498e9a147a9ccc49302d2156c9cc574790fa02cc25d8450ae8b024406e93252e315d0e14382beae830094066573f81d60332b9ec63902d2167a15ec2bd0dee0b1ab9dc6230b292266098889908c95ce63f686d2ac8710b4a919643088d1a3634687450da9540e2c6950312615cde33786d2ae6b02fc9bd525184a2494434a57338d220942b98c49108dd5cbe0b583c2ae5b126c22a572b81ce03321adc22f06b608cab94c16b2e4f12842cd5725892a11bab91c25307895c8648584650a7e04faa4ec31f29395c7e218848f08a15c7626c8520ae3712642cb571981ba12fc0595717812202cab8ac47d08c15c4e13e808aae2305a407381f6ae1f09bc1dd570daaf204eab85c38d07261edab84c10502755c1e1c2837d0f6d5c1613b9226ae071fa4420570184fa0f12b7fc49d0c861672a98c04d2a610cc600c801f011508261048330adfb005c00e808aadf70d441a087b6adf311f4273850caa2f21eca8b56f780fe020c2cf560f893a583ab7ac43308a55bce2718450ade3013421693deaddf0a1c36756ed84fa1b4a1a9c12906860d4c3db56eb829a541a04dc09b013a1c1ab74c55f2dbd5b9e24e815f0abe165ab72c66f08a5542e24d950aac0309acb0056e381020224061802908a121ce01b8872adc300dc0a8848910e558c63929630adbf057ca6456dd8f762042412c3ff05022092988c7dd08060e94988926cadb710d422b56d9859a0b6438344cd81e2133404e80c2adaf03fc19a811eadab0a7405a550f810a021ca8756d3892a1a449be551989365462b68c66d06b95b3e0af855f02755b3602593c4ad9722dc11f56c981fe5b1e0a8932b823a4cac2c556c58ad2044409d56c3821a496ab60c25503f6087ab5fc27d04ea19ca9f9c48f27e5482607b9208ad7b00ec24292d0ad77106c72c56b98a92369ab5bc41d1c555ad685582cf07360942b59ce2b083e390ab58cd3f0c323502740ce810c3239fab57cead0c2a3ac2b56c09f24f55aae6e386191b895a8e38096a2ad53014402994f6ad4f013c17856a58c323932b51c2c52cfe0b0ab50c74f1bd15a7e6b981511bd55a763548cbead3701d4038859ead2f197c5ae5689ad121cbc1fa85cf0e025a6cb4e82c32d2e3772b4ec19b034e36b2b4dd68907ea5a6c0d38ddcad375a6cb44872f07ea173c38082c31a565a5ea759696ad3705b439783f50b9e1c0405582c5058659fcb4b834f29d606cab4bc72f0e020fd416182c52cfe1e7c3d9968906c2068c6ee56898e5e1e7c1fa881f2d2e5a220f7c87d03de21c2b4cc2d51abd5a5e32a86532d2239d418396958ca61954b27cb772c9e32fc3298b770d523302625c49d0b3d2dde32a8b772c9d2de63508c4a96ef1ac43518cc896eb194c32a8b7516f21aa45bb5693822e49eab3bd6731d26120c753534dacee4d3470556918eea1b32b44c6530e5e1e7c1fa85d10cae115c38096850df21ec43d9865505860afc0cd80b9035a5a3cb44963304ee0d843698075010e49ec1e1811707060ba2b46c155029a360ab44d6892d195a3e38096850f621ecc32986550cb21e7c02990ab04a20d7493d8361070e045ab46d6630caa)))) (q (q (ReplayFast.packedGroup 6 0x54eca27584d8e06044c38382930311612e3a584152381612611c8696897b12f43aa5843aac6610c3395847926e130aa4ed42d2596527421a9842b08b50b4965984389361142c20c02d031160fe0de842696971f2c5a5522f8e4648bac1ed71f0ce960ee3f59342b07303bc061583783260b12811d07b204607347e858358e3a1bbac19cfdb03ae3ccac18cf2b1faa075c84b4ff3821a5d9a219c43309713d3e7a781bd1fe54cae9958ffd038a3c12995c1c1037a3d72781cf0321123f4c0eb8f289e074cac7fb81c51e0560be8129089039a3f4a77acf851f36075c77a582d87c65052c15c1b51fe54ae639c92b89e0307147805829810201fc1e1548d8d521d4a946c41329190a5e14b928d07bd531e20994c6ab2b1c2caca582788661c1ac12c43308ad608e13c83c2844f089c0185813881e5dbaaffd5ff30261142c10c43308a12f2e34f82110ce52cf659e8b87074a2f2ac0fc165025111b602a846d0061572e139980c92af1c2c35095cb12ae52b2c0ec15f027555de1279576b03709ec1884d118d52344259ec3af07562cf2680c0f7062114f621d853c99e3340464885eb19e1606617492db05e1605e85c925b0af9605601480ccad4f014cb535813abfe022424d822f0ce54f6e3e987350d521a1c9ed87f885431c4415051dd8ce6477433c581187860d8ac07c2f1301b03a4188580b852e4a341f055ff8cf257fc11758098fa21f6c64f52bb880a17ec95d55ef880657bac03c4050bea209ac02c4050bea20a29f0d35d0a5a17b49f089b4b0071ef4bf2942b289d60063928780ab371e6cacd54138512504abffc24f2f7a0e841cc802d2ffb057409d57fb849e1fb4a9383990d3e0e8c3fc57f9aff20ffc1fd8bb8aff32fdc2018b8eafef0a4492357f5a1364134bf9c1b71ec15fc630193aeafdf1f748e5920124da1b9c97757ed851e092410757eb8fa21f745da57e98d3e0bcc3c157e78e261f0433157e58d62130a947c7b5064a4a3c2e057e38fa21eec47988f129c321948e594e11021130e3eb84c2afc312a4a20936cafbf535c1af57dd8446083abedc32127915f26be48810afb31c94bebc28b057d5f5635897d3ab2e51c2be8c7bd0f82335abe7c27d0dad561e39b870b28e21ac4ac3564984325684b2483d8af9b1cdc17c9310af970e941fd9134af934bcc97757c78e92549c127869f25e15f169fe97bf93461b9cbdf57c3850e1c9438357c18bea05d441488270dce1b943c89220af7b430cb929526abf7204493194aaa9e31cc4afd94f105854efe25493beaf771c543858c30ab87570c3a952e18e5e0a2c97053fda7fa49b2990c51b26415dde2fa8caaab430c5cad0569d8d625a72a41c3a70fae1fe2a2cc80b290525ce3ff89728e071c0ca2c49b38e1a26caa81c1512a055bc623d96f086a7058c1a9545f8fa2517ab47c6f32d1d22d613388b4ab271f14ac9491f8be6247a9c7c80b271d4e4e02a939293631f744d855fd87de57f2645c47f191548662419218ac871c34bbb51b188fe590a3c7c7d123611b8e371878ea40b09ac90255ef8e6e57babc6c14f2f194c76028931cadaf053cb6b56d581b65b52a4ec65329391a36138868caf6b053408e57af84b655baabec25f2af920ee2ea883aaf4f17a4a55520b8bea482aa19c62f28654f2e3e993ca885f193c21742038ca2080a43ac65110e95e5e24c859aaf1303bcbd7573782be5e9ab99c2772e6d5c2613b97968ccf127c333468b892a1a2a8d4c49f2351546e13b951aadff05a4b7f56f382b25c22b73c62b2dcd546613b9518adcb126cb7256e184e25ccab51c4992de5583e321960e989b095462655918e165642b06c6f32d4555a60b19568a3df1cf48f755b98e3e56e2a82c4912a0930e61f58c38953f09cc54f54d382ba534a9dcc7d9277126863ec89a0932b1f644ca496b8e8625aa4acc27912b10176023805caba3123cb0655bf893258baa9fc7e52a7d50b63e5942cab0b12449be4367891e0d9a91ec041247926c620495d1136125ce32689732539516608980a703114cae0de81c11ea5483e20895ba93674ff4af74709864a5e2236ed28b260205f41ef42c7858e32dc387870d1856174465d44c387561fe21ecc7bf2b7d0ceeaa384d105810b1ebda82c717d60fa41ec833b16b6561490743d9af6a0b1c5f58cb30e2a30ac18392ae86775ed41638beb07d20a2c405870914be296c329833b197a1d0c38383d919761c64615896d260208949e4817d25150f66423920c867732e43df83af2f6a0b1c5f583e905161b7c36c870914ba1f441ec926d137226dc4da89bd123224dc94888690ff21fec34f848d136632ec3e385d10b9619cc3388c2b194a084421f84c3084e055419d8797062616ac36dc16d27910cee46686dd0db6262419d852d0a624caa261c8cd07d20a2c36f86dd0db61c241798265058602ac0cd84c32792038c1898989067614c4b7049b38db25ed41638beb05160fa41ec8cb90fa249b44de8869075e1c64615945908410b1ebda89b307ea0b1aa24c307294126cea2482c799761c6461585c9194a26cc5ad8317058e1754607544993662d6c18b85d118561c54659920d108e5eea4d9d7b50e120fbcbe08cbb0ba21f24615881f0e2a32cc965822d0eea5d0a163d7b50db21c2437097bd28922d6c1f797c119761f2440f8847197a26cc5d6831f2f6a) (q (ReplayFast.packedGroup 6 0x89a909c78124261df2cbcd4f527f956f63a495bc96e708445b9596b8e821fac3608694b0c7007ccb543d1863220040ba985930c60f42cbbc10f028165cecb983c8b2eb4d5ccb9d2f31021655e3a09956b0931d1c3f29848b2e3233419b596f88da1a72cb6c70d102165ae0388128b2d309e49214cf599ea26a24d8c281136150064db882a89df129c3a8940109dd659e39087c72f71484e9099834b2cb55e40a0596391ca2194a5183c8b2af1c7ccab5835893e14824d9c737136558d6143959887a358d41e8520390060a0425398348dd31bb437492031d416166203831902ea6162cb0c7d125894dce32a86cd1d6d22fe45f9372b2bf14cca65595d818a0bc24aad20112a9656e3e483f3103d65660e28f56b2af1b043be59558dfa0b0a338c71f0ce1654e39282c0b2a309241cc594f8f6a4a3c25a85c0ab8b472c90095c4b29b0e6411c98728307060c25b85c0b2970924c0c59498e7e17f441158738d462682be2c7250585595639d86889a1b0c5ca7a97c52a5534162bb96550af931f63588d04987f115c2514b4f987e31f427c8d0c968f2d3c5a35375830a4f22947c32930e51b1639286050fce14cc1f78287060e4d541619375057e02fc1148223033606b4c9a928f26f6650c17581170266487419886c508d663a2ca3c725082a0a1c183930b29f20b0aca2d17d23061fd489f55b3ab66116424b877eb2871c1425a84b72d0a00c25b9c7c70ce52d3e5b984f9169d65063f386052c1564fe3f387b6b213642491992be917b209445e593d8e7e644ac9dc3fd080a3032113d8e1044d1e56c1495610a410d161a287b6877f23943ca83beb27306742e05931908264c442259378c0a612ac9ac5330c0a1702c99c041007e0d92aefc7e72bbd64c63a1885891470f9c451592f87ce604abdcc7412f7164b63f59458af731b04bdc8670b25705d42fa94a70b4d64a613c943eb24f182c89e5925926e6232c91c321030a507abbdc2d72ef51b8e3ff86e2a4d71c44935498d8bda506c4c65921830a51bac8fd0c5203606d482f4c678bf6319ac8ec7370e1a4ff2c8dc3f530c91e6640487452461149629293068dd7239c37546e38dc61e644c4925d0dd726dcae246e38dd61b8ac8cd91918e317f42fa8c70b23333dc2f98c7eb22f3d840e2909ab22b1d1495b59138e364ff2c88c49b2c5d5f0e3a297c2b21f15dc2ba853508e164360e88f60b217201c3a592b6a8d30614a3459098fce18144205907900e1d2c91859059efa06f480d59038c0e46eac80d2a108454afe30292beb1ff46047b081d71ffd63f61f79864b1f70c841f298ecb0cb0c1cc32577b87de0c84145977b12da088c36e58f9892e11624cec3ab07f6523c4ce88690845637e1f398deb1ef234c4785595875e5652c7ac3ed0516483ac79c3ed302563c610898ef850e25b2c34d7b1094261a2c76c4132781537e40183190fae537ca4758eb863e049c1dc8360b1d31d1c34a549b8e5e5a24a4d58e7928a2532c72c8f531b1638e4348952b1c3010c0208678b08707b42008426844f089cc2158df88265fdac6ec7e70ae5636e2099134b1b307b42008422b1af4aac4a39336a82b0fd42099414b1ab13e48a057ed857a06b4085548f8fae523a9e7d651279d3d3e7818401106e3d3c8404225844a5fb29ddc31f2775634e143949f303253e410282c090c7061457e44ab92c61cf437786870956218c11d58d1826e14dc08b58cf8d82549aa52c64d294963364d4940cb1971b0496558c982ba4b5ac63c3e9302563161f29812a4ab0eac26184210d3e0bcc3bf5207a4aa4db28ffc7fd07f60c643f191ff240e2042c61d28f31831bfc3db528f86464a3a9ddc3ef277562fe38487b68f2b1bac3ca83c8b17b1cc406094ed0842084417982c0b177189c31f9096b17304ac11c83a0b16f197c222496586422592c5ac48b10e152d63f194b4b1670e94ad258b196521a8459658af894e1bbac56c69f2a4d62ae02980550d3962a638282c0a91b1cd4a46587d87561f5c18c83fb30f9629e40898a5b0ee268ac51c3ab0fae0c64c3ed87f30fa108ac50c7e70c0615eac4fc0df1175627625484c4b1370614bed5899880244d2c4bc2050739625639a86a931271f4c34355a5a81a4a84ad258918e5619d218dc37706f60c6c025961d0479623e07f811eb11b1aa43e987f8b1171754c25588982ea0ff49de588785024b8ac42c3fd0791218e45b8862b1070ca4bf648ed91da4ef2c40c5cf10a150ae9ab942b098561fe1fd944eb0fb06d41bb57cb87ea105cbe5587b8c9a1cf437758798a661edac3bd2ab24024842b5fc3ef0f9650b4965822d16964eecb5f849b057a02fc9215875836a108ac39c32b006161c639c9866b0df093c1cc586d8fda093c1ce586b810e61a604286d6ab2b1c4410c86b12b2a198c3c988ceb0cf13e43a85865850e4ab2ad5d5ab2b41618e47385ab0dd226229edc6cf30454bc639a86b10e164f2c9ed899904722514978586184720e8c1cc57dd86465f72c2fc7470fca1a5ac2ec6013095616e0978ff6b0b3200c49e89431312497437583d0b0af05d4910491f88be247c8f74fdfabfa609a79bd0c71e6e075c7ef57dd85125f7219dc2870676609aa86c2f92a190cee39882870ca650b4116833ab04f194c395942d304e6112c2ac175095a4882c29c2f92b59614617c8424b09f) (ReplayFast.packedGroup 6 0x338c49b89af11e20eaca4784c32466664cb6e84230842052c24682650e1a627acf2c5a933c712b462c59e182da05d4a638becb3bf1c3438c871b198230b4c7e8b10b3bb103cc09834d30dd676e24a82770dad67664d694b6a84307b4a10586f8f461e6cc37476b8ed61c1acebc7432b6967563919654afc70eacbf18422a85317a4a1459d38abe1652af0c7d30e1a1aa4af049518e1a62544a88810aadb1274ab6569d8f961f2466255978fa2565ccb0564dad3a5932ce8ccd319ae1ac466259cf8a5a05d42d659cdb0b216b2a14c1ed080a50a2ce5c7370bf61f6c41159c9892611ca8fbc1ed0bce47daa5cd2712972209c4a087913319671e3e08811134a187a98dc7252635671620293632915670e0798310b37f5354a8f59bb821a66d604f8188b35717f4953599789d24052b89c49f2e2565c61d787bf0ff14ae617c92b8b16f1f44411583b880a51c2ae6c7dd2b995f2e2589934af7b1dfc3c1872110a54c5e12a9316af4b1264021804f01d24c3a5e5c7bf119a24dca768bcb29055e0619783e0ab3310748a454df82a203fc08d54cf875663629b5c6132271118623f8460a4fb65c44d44e538bde4e8a677c52d0bd64c1a4efd7e726624db24c4c5d5280d235e24284892f01234e39199b486f303f443942ff91a61eec17f874d08120c641e387d706d20fec1d594a32466235c97788d511e6264c1bb83750842130c11c8257091a0de4211814701be22eccd589de91af1eec91994a307560fec204831910061f5c58c98fd19da30dc66391d70c96235c4d48ca319c626242a1837699db0a1c18383ef2b31235e1d583fb0f76102418c87d726da26a4671893706ea130c9e582390d3e60ec66748d38812235c93e88d2922f12a437748d391a60da446b83bd07560bfc2048cdb19464dac4268cbd0b2a160489d948f07ea264c58c88e526ad235e17f8409122e33b417f840919b6328c9b5884d197a172c2c094cf29be192c46b4ced85fe102446989178f7a235e66d8cc7100a0fcc2e8920d067630dc4268b190b9632f49ab8cb111d612a448b42ffaf7a5f2c676880d078e21441d58369077a44fc1fb82991ca6528c1fd840906321f5c5408a8519aa2d94651952d05fe26a42a188d699db5f2c40688512f7a66eca5183ab07f61eec204831910061f5c1f78e7719de335438688111352338c49b898906ee1fe42a1869f259633b2677d4a307560fec3dd84090632200c3eb936d1352338c49b898906ee5f942a18cee91a349a4b00869685ff0fec3df831910061f5c4c394df11a25e9447989930b06161412a97c108420bfc43757cbaf96102493e8cdb33824daabe5c40919b66704be557bdb16e5ef2a51c7bb291e264c977c8e510ca528c9775915a7aa4db2c5bc7bb08120c643eb8cd507f60eac38688111352338c49b8375311a130c11c9997199d5ef620488d32f7a336c204927d2f970fc4cdd57bdb38221428f1c40b23c554d612a9534a6e7194c9b9565590166452ac7c487316d555ec9b97bca4632024918522f901248ba3c2c5db0f0952c63ec9654a9372014a4d54ad8e2e52b2970c3eb25c1518e14794b0a8570e8caab4835901620d29ebc7bd27ad234e20499bf19b6234c9b5c40906d20eaca318b19337656b4a1587450e424daaa31c3f507e20ef489f4b7381021b5a469c40906320eac1fd99c1109a1c8465e88d316ca518c58c942b26ae592434f88e7198e23345b954638812234c5b28369077a0f1cbe548d387f60eac204831907e6172c65884a911a62c64a319356922f250497548d38f921c843a28a87150620143eb9689050e0c1cbe1833b057e0b0ca09809d198e0844055938d0e2a563c66787eb0f6e0c94cb78c63047247ec1ba88d3122d563e351958f279567062e78856919f1c5ca568219119d66fe2048c370812174466d59bd829a21cacddc40919aa614c58c433b8e8a0c1c19d59b9860e634acdbc49d0a4163a63f298e8b36b145c3c059af8c061f9c42052338e3665d2420c83d24662102c70c087335d2dce5b983368e4f1c9cc7059b380fe1482cd8c70b0d625754ae095b6b35f01fc29159ad8e1a4fc2adbc73909fa1d42a3ac0c1057942e640387e70f6e15f485c815f28e927d642595b687a3101c1e843798fae012c02489f5074e0de2adbc6032b6d66ae20b9990a5731c3c95c59639026658c4d188d511e64804c3e53efa7de204aac7d58f331166a61839790b34f32942c08c9488a710c422954a991ca4a44a5459a5825e3282b08c7250e8a5842cd1cb1731fa334acd0d829243d667e27e8754b33b140c387875496031c3c580599b8bca47daa70c99329c22642cccc5db290d118e47e8462a95352a42d658af8e3262baccbc69f055d520e3df9482abab1ef4aea5995926e1baa60ec4fd0a0630725a0c50316811496cc385f10a4966263de87150cc5482e2fa920b0b510fc639783f0af8307eccc451e3879a478cbe0599387560ddacc8c2870e8a0c1c174598f8e8a0baacc6c5db2695662e35491eeaa6b07eca9a821eb31322dc457823d27960872204c4092fde0c643eb83ab0dd6338c1bb88f1084606d4c3f925d137a0704a4559878e7e17c4415598581c621b2cc1c28705d5660637a86fb0ef90abe3f587490d2d0a8e15182af0e0d1a663a08698b2ff1cfc901597d82b204f2a5fc3a7297d65ee38f82278f96))) (q (ReplayFast.packedGroup 6 0x2674b6e8b9910ca264cc5687f6b0cf1a24ae387130e8e1e64aef860507f207b4b6e89af10d2108c1d59671b0962e62b0ec5e71831571e3e48c34ab3b031cac3d8fb186d51a62099468a98726949b65401b1362bda9fec5f318314d0ea0485a8932b1a8c4ca52078d46571a901c4032ce2130a53ec7370fa226ac4d489a3128a24dc8e587530ff21064a384a79880664f24c5cbeb08122eb22ffc6b130cd031e20280c70bfe1e643e887c919760b1c3dc93fd0e7e315a063c5e9018d17fe06385c70bea17f462a45c38bea0d362fd8c94863b093ccc841e1a3ae3062063c79903c2031a0f1d2712955031e1a680c70f9232ec5fa81e30f921a243cc840b162e1f4432588271372478c65785c318c265fc61a41e38f920d345fa840b0f3229e453e87d10d121f2c19987b90532078c66999d132c21c2c0ee95872faa56744dc89b502ae122413180e3267223944378663115e262c4bf831d0791078e3e48799069a2fd42048bb708161f4434481e3049e480c66689610e7650020f1c2870f921e641a68bf508122edc183879d0f3e5f0c3a287250816031c65d87d10f721e8c3cd82eb018a4e043bf948b0d3e26dc4dd8937113e1fe41d1839d0256078c0ba85fea40708e41279873199917fe2e38cae869b1f249019207137226dc4da896319c624dc94885ff176e1e6434487c90f461e6cc0999dd081e0d34ca68ccc8bff1f242028799018e32ec3e886890f721e843cd97e528be0eac2618cd30afe4f2c34f8ccd268608e41ba837b0f2e04accd285770bfe31849838caea81312b460c40c7818e1e6430887d110421a243e587c90f721e8c9018853080a07b441394c3136e26ec4de840f126e219c4348bb70c3e0eac26197e509ea4f2cc21869f33a2502417997bca98742940c894c2a4071e640f0c7d10d121ee43898405290d07763e89961189e5752063c799018e1024a5589b510ca1f245fa91d717a2103434487d10f721c4cccc85c917d1031e3449207136a21949b692071376227c4db893713721f245fa840b0f9229e453e8bb712c64ce43cc87d10d12192c19987b90f461e6cb0e8ccd0d4661cc9e5873b1db21fdc11c83a302ae11fc1ce812b03da07840ee8175195e172461a8c61240666240639316ac3b1f2453c8a7d176e1e6430887d110421ee43d1867b2a4e430c127869f10a61fe43fb81ed07660e8c1d885870b0261b4650812b0ada07848858c61018e587412054098e921d1466452078f32299e3e894088f33299c34492070e261ee4c5395fb33c61e643448a67240e4db44d191cb286e2f82cf1c3e530262ed23ccc799240e17a45338689240e4db44d19201239662e2cf0c5e931730ffca6e58a7a40e17a43cc5861a4c620a23ccc68914ce61843cc8bf3240e629c2fa943725ba62e4a558ba4b173677464358a7995a1e644318bf28f331e6462c98a719b1537641488270dce5372c53d1e319595a76a1b8c74a40f33643ccc799240e32e2a20d8b90aa5481e9038cad14ce1a249b689ad10ce172461991f718bd481eb4e92070f321a2453387a3095a32e45f985d9298e4db40b69440ad3b299c34487130f72629a903ca670f321a24b4e8175240e32e42ee99df8b4e1e5c607569db1f62f823ccc7b90f32299c3cd8743109656d496185d5195a27d464f93a32d39675e42599d6b2eb020caa25361a6c2436a7c6c0fd028a3e32c4fc5f1254d61864da886526d91e66c30879919a21cdc34487c919ae4db44d191cb105217f462f5861880a1e629fbd3f70aa55a762e68c3294c31cdc414479998be1e6466c87c90f362984308885925322fca530c68914ce1c4c66c87c90f721e6c5f98cb90af62984c5085d5195a327c29695e48f335a743448a670e261e6466c87b90f3e2ed43a5840706326184656923132ea2c52c30c6890e261ee40ba93f0ad3b299c3cc8cd90d121c4c2e4984b195a1754256921782ea0ff490b564390ce4aa248fc7df123d299e3e48cd68f331f2466b8c330f3232b46198c5f0f72299c62cc5c71971299e9d489ad10ce47da530d2990af6180442c479999a21a243dc8c5f0be61ce427c96432fc22c540b681752fb62fca377c5ef26fd1a263e58cc32d3a1f2ccef87cb14c21e64663984b082a1e6cb4e87b90f461a2496a8c990faa5b749ea97fa8d131f2c65f86890e7a3162344c7cb0f32331c530969d309632fc3e987b9102226ac4d1896325561bbc11c868914ce326422f8c5894cf17543e587a30c0a329ccf099e48ddf26a449b89ab0f961e646638a61133e1e6cb4e84153096299c4258cb3197e1f4c32687fd0f721e8c1cc999107460d3458887fb31da16045f68c990502181437799e3194d5dee4d489371356258c3e987b90f461e6c34398610ff1299e3e4862710b11e663e887cb2d3a1ee43cf8a6717da0ffcbbd8ca70f324ff439f8c588f331c3438c871b198230b43cc8b10aef71f2c53391e317d9299e3e88a610f965a743dc99dd302632fc1f1873b16221014c894a618f962ebc5308ca714ce331c204886317d9299e3e58baf14c2329c1d58a670b8e32ca533c7cb2d3a1ee453298fb17d9299697788f331b129863e58a6714c65a743dc8a61198e10242fa8bed29560a444da927110ca30b4a068b11292a4abc398977a94c31f2c3eb8a6114ca5a743dc87a333c263ec5f68407063261fc473925d2402) (q (ReplayFast.packedGroup 6 0x1bb446941e18f960d443cc86890d621c4c3dc929703c2315458695b712fa25ec484886507de5f9c9d4821131de30a20f0c7cb015a1d2c1a887990d121ac4389879f03c248c458187c924ee56da0f0d2d50f9602b41a887990d121ac438987b903c24db44d589452b6e5f9493241e19332264c4a288652b6e078296ac7cb06a21e6434486b1015a1ee43cf87d50b0207f4cd8899316063154432990703c14a5e3e583510f321a243588713015a1ee4140936d2f9226ac4d48945126e56dc0fe926598aa2e74c9b8c528f970d44344835906ae2fac9b689a324021f2c587828125c6499465248d382ea52643cb85a68f971a241a8936d13464aac469835706b22fac056874b0e261ee43cf9231194a1f2c62b526591a60d641a887990d121ac405687b90f3e641c62b8b0f240f1ce4af148d386b230ac1a887990d121c4c9b689ab128a17fc62b47c986a24db434443598d120d441ab80ad0f360d644698be933ae2fc43e4936c91a70d643cc83510d121c4c056879b2dba26a44d189af19c6480443487c90e96234c30099d7309621145d983f9314547eec3a999291a732ac4fa884b07fa32544cf87d517560c6409799928f9326a449b89ab128a1e641a887c90d121c4c05687b90bfe5f9446985c90c0259c2469c79906a226ac4a286890d621c4c3e487390ea60bcc4d489370f725f949408359015a2eac5868415050e5decabb8ca886b31e641a887c90d121c4c1ab80ad0f720d64b6e89a325561f2e25683fd02ea17cc3e593f086b31d2c2f991fb17e227d44258be7133e1f549d28b8f17a20eacaf588d30d3e0c1c3fc835915dd47ee9b686b10e72578c57782870e961c4c4d589a92672251449b97e70bfe1d4cbf2821117a20bcc5c7873105821054a7c82eca3371cc493247c98f9202b43cd919b18aa675c62e519b8d120d4438987992dba26a449b87c9015a1ee4bf28c5530ba2e723e4c68906a21c4c3cc919b0bde14b43e481752b5e5b728cdc35717b21a241a88713015a1ee40ba8c5307fa180cc2593f106322e723e4c35717b11a1e4c292f326d90d461a887c9015a1e6434487b90f361a1c2e4860133ae30d4bdd984b19a62edcbf28999128a17fc63046878f9202b41a883570f321a243dc8c610d0e2edc88ec99f0c4e612a343c7d706d232bc2568bf502ea17cc34399af194245ccce6468787f6212cc018cd286a31f2463086870f9232ec1ab8bf5015a1e643cf879d0f36179cc258bb710820eac0f6885911362c5c1f797c321ce0c1ca9281a706a2422244dd357268263623e5c7970b591a1e3e48cbb06ae2fd405687990d121ee43d1879b0f9632bc44d8c61095a0ff40ba911d176e10544cf92d510b233343e986a30e7a4bac49f894312c6497434389850472664458b511d997632bc25692eb127a250c955893724ba251cbf2935723ee668c61a489b8c0e1f2e3cc87c919760d5c5fa80ad0d121ee43028c610b2a32841fe81ed0b02198466687cb106e4314a94899f176d1f2e3e487a30f364284bff8bb7289a669480146618faa117c39e920686af63ec05640c7b05a2bda056c0c7015a30dc34487c919b60d5c33083ef26da26ac99c98f12fcd19860638b19018e1f2466d866117ee1ee43cc83570f9602b461b889b0b9232c244dc689018e1f2466d936d25ca268a330c7b90f32031c1ab87c90cc2336a3e5c28117ee19861f298131772130c1acd3d5281902b60638c63094e02b4063835913464aac8cd855086b3031c3e48cdb0f724ea20ffc9a326d902b60638cbd015a13dc63141fd8faa4a5a090c21310b902b634487b9018e1f2466d8cbd275226ac48c8713015a47ec63140ad8d12031c3e48cdb0e260d5c3dc93a913564ce433084410f3266244d19201289212ec5428a810666530c2e985a103fa07fc1ac83ef033a2c6442980ad207204847cf41ffa232447c3b9911c83fb1f240638cbd10a61f2caae97ab06ae460c0d481ed2195048607f8121110e226c42d817b03fe07f4c42555da2f206a4aae54c381561e641ab86890f72031c3e48cdb275226ac99c998904220bcc14e8b1907de0af22ffc7390bfd512606387c919b61e6466a86890e261ee463187390bfe25ec43293a8a1cf1c94a24499d8362139234ad84713510d5e3cc86890d62031c66a80c70d121e64ace835729861a544ce84a926da268c95590e7233717cc2d4816d02ea2bf45fb50e7818e318a34ac6a3199d0d5e34487990d46031c6678357018e15462e38cb086af031c3e48cb110a60d5a235c12f0aa10d5e3cc959d298626740638cbd23ae268c90087cb0f361d0434f86952ba21a242358ca30b2a16048cd865f21ce0d5c8be446b8e821a7c23595c70e4a2c64a93886317724d5c5fb55c78ef61df407b8520a987031c2e48cb10b9a1a243cc80c70d3e5674ae3961d0d46333c3a098670e4657ac3bd8cbd18c613d42ec94c30c3d619e3e48852ac3b1a243cc86b1018e3352ae3c5cd018e07b465e559d818e1f2466d53fd8be6340a9a1c5e718f126760638c37133a30ac34495c70e261d1c3cc87b90f364d0c61486012b6a54fc4258c312dba26a449b97e5082a2e629a1d59d17a205d4b0e89a325564ff49a1561d8d124db4ae3499dab8e56743448bd12c3a2674614936d02ea268c9559342933b56745e887992b8e1a2438987b930ce309c3ea858103da) (ReplayFast.packedGroup 6 0x3a26329865510a23adc7068e891d2a197c688cd111a293a26b17849701060224754831116f71d3c71e48b5ad12346c38086f310a22dec45a82bf0342585245acd1b2d1221445bd98a32d5200fc082927b0e021bcc45a80b903420b1245ad68910a2335475b8d1b16f6628cb54803f020a49ec0468e551c1a0a6473c8df3056207a420d8d471d1202c41c8887d116a388ac51c7a50e021ecc379839b29ee0b3c15f81ab05812dee3d9879f06c6194c32a8eb71c1a39546c4833516f5346e32c8653314608d4b44835d046602241b486550cae21442388eb71caa388c74f8b7b075e1a0c68d58a38ca61964c5198b104e608c4b4488511cf162fe3d287b305aa0b441cc58b9820a02a2c58c7b30f3e628c1b087010ca61bcc32c98b1046262de161819f2d6562c63d9879f31465624c7587a501120204135839d31625aceb598ddcb163195432b81f7027611c473c87a50f6218cc3228572b14733543298655314662b41f78eb71c7a0be4c5858ad8ca6196415598a784e608c2b50cdf12d42375ac51c3f310a15ab608696ac9c5f3914717841f1bc161e618a8374970f5bdc24e85269707127c9714b7b970e2dec3518b82a56b02b4c9992b4a6ef1d149bb5875893a4c842cf54e3a9c626a2a58d2dd24fe52c2c39c977163161be38d96dcb0cf33d4408585d8bba16a28f8d28f23e1611e38c87bb0d52575c9d458179ef213b48d155e18f765782c08d1b7235a13a47c0580388be17e48d6519fa33e441434186d523695efe3f3853319cd5eee948886526961e2c9d457b780ea01c42cb577b8e7e62dab82c7470fca62aa9cac07100ea166a865d395219558768638683216529f638687bb14fa5b72af5c0412e0931ee3ee840326a52abe55785c718f5339e02880550af9290e5228a43006131ee66a85e90bfa31ea634c7a9302d2abe5f8841317e22abc0c295ea9563184c84f4aaf955e179c2fc85c719cd2abe55785e318d12abe2e385d5155e2ac4b0e57518a8a152480f56bf86de08faa39c10528e559c602a9750ac3b0614c0555ebb26a1becaef55e384726572ae3c15d299156de0f687f088c7118c03649738e760a0438e8972ab3b06dc7b349a1a53a49fc4d0555d919a1baaa61c49108e5526618b87c332e551d634f91eea8931e344084c658fbe3192a10c0ad10121bfc25b98bea8372024c6085c0a82f02b440485330c0a1f9cc619934849b0934bd942278a7214ec37a8226a68317cc2d452e38caa194c36948e385020ffc47192e30f1a53ca971d26d0f0e238a96ac715282d4b26390995aa4cb25044dd894324ba62e2930c27d0781495613b8230895f12bccea5211815a0d941b08275287d20ae7ff81bd1ec11b9695591cb0b52169c37287911055476e14e8d2a98cb1cf49304a158a5a17b43ed91da931312b4bdb497d8a3e63523f8c40123e9026604c80308f33506c2d446c5901261e2344c74d10ad1a1e3cb87910f1619861ff8589a9ea65e4bdf88108b0f02b4020803f06c513fe9918c6486b302b403d8041007e01e4c084227896e12c411343578c2e46221a8c72b2d7d084e42592c283c314fc30341739eaa3fe40de908c82e3012c98b416f90964d12090c743259102b60b781e106b21a241a8871306ae02b43dc879f0f3a04845f58cb702ea0ff49f8868726da1e5c18c8b0f13462eb4be192ab309612942ea85ac824305bc0f0868906a20d5c9b689a3255648040b883510d121e640b7936d135e21a44d6886713464aac4d4893713564ce438983570f721e8c2ee8213142a284499b81ed338e161c2c484f517b212b4af291f709fe16a43c8852f0a622f440b9866131fa2bbc0908401171e5fec9a08bee8243109421182f50fea21b409097e68cc30d5c05687990f720fe43918743082a49545c742138bba05d4cef4171a4222fc20b7c68906a225f40b7936d135a219c362821302e212ae62a91f71851084e5ce8b990bce084a0b8c6c50f3225f405689ad10ce05c40f6984b131249920b8c9ad10ce05c2109c1ed25a905c60b7879912fa02b434487b90f461e6c20a99372ffe47dc6138c2f0b0219820b7d2e30f320d444be86890f72172462a85e703da0ff49b689ab135e4ce44348423084a0bcca1087f50fe25f9c108816f161a0fbca3a416f8d121e641a8897d25c64db44d593392fce07b41fe89af10d2108c1d883a30d8a2eac62a8a5314ae1c4c3fe80ad0c960a04343821302de05c420a986f095632a29a0c6a30e7a5dea971c6c50f3225f40f08357015a1a243dc87a30f362fc45f48bd9171e1d0c20a95df17ce160433097ff17dd4b5638984f7338d1b164be868906a21c4c1ab87990f724b8c36292d517d14b8e34483510e260d5c3cc87b925aa2f62362c0ad0e960da43cc835103c20d5c3dc92e317e20eac9a086c515de503495098d8a6830d5c2f3879906a21ee45f38581270a17245e852e5906e406a971c79906a21a2438987b925ab0c6494bc3fb25de1f2e9f888d511e61f2a4bec35906a20d5c3cc868917d632949b689a9134626bc671920110d225f48fdd87d175925f63cc835106b21e6c0568c570d124db44d589630f461054c9b97ff192e32d435191ee8f970ff43eb8319075647ea0f0c1e10f960d443cc86890d621c4c1ab936d13562514adb8bd883c30d443e5868903c24db44d1920111a74aac3e4c5dd25d6))))) (q (q (q (ReplayFast.packedGroup 6 0x53408f53dd883e38c29acd3931d154d3e12c836f0475355606980df1aa949de38086f333c53a06b5d8e429c8b09c45c14d118d461a846684b2d965a06d40db8d4a982f1be438096a6916b1d4c93b996c8d2b1a5420088b517712ca66bb841f1ae91a5645a8695177128763ba981a93e73a046f04695943a22d434a8d1713e662b468887b30f3e39547118b3d06de0d8ca398da8943b1a544f982f327ba287460b842111e621944288d11315a37ec3298775060e394459483e516ca479cc6a4c1793e628741d28c169a2f195432c826d04a134560b492f8958b58ac6ec4a1d8d2a0bcc9ee8653143a2d9466d8d15198d28769ee885113e61a54c568d110f661e7c1b1858727ba194c3ba8307143a04940ca81ab015265e49a74a1d958a2b5c50e89e30f8248ca68ac3a526b11a5645a997933fe105c4f98695182f0f945b24b2d9b1a07246a74695a7ba27cc68886530cb20cccc6086951a2e305c1f4823534022cca34ac6950666344445a8b3d32f2394234ace4513e60fa419996330d3e1f0c6888653074a37ec5968219281a1a5468a5a03807e196432b809f020e00c2cffc6f90e020ba49b38e86b1830f1c722c3a51a2222d420b8e44a7bb27cc1f98d1133fe39144f988b527b9606ec60981ab3ff22d459e53678caa1964138825093e739646888e4333fe68144f993672b2527ce45a8d113406390ccff89f32b25680e3d98e430caa1e7cd015a05916a105ac5cc7b30ca619643cf858706be0d8454f98b8b3ff014402999feac5758ac6ea5a0386be0d8490e947333fd68061d282191bf567fe6cc836f1c2967f6cfe8e96b3f767ec6f34d119a2222d4ab0962ea9b35364246848b1d455366a6c8eacb3fb3a9c3418e1cb3f737543418df0b3f312ec22b4d1d9a3a3adabb8c7130f825dc49b659f7890e123474759f39c065b0470c59ef8caa1964b0259d18caa195c2384e059d16197c7024d11b2f2344268ece230d063a7a688cd111a3a22d437c86f31d6e67440b583c3304602243bf99ed8c82167ace8d9ed1a3a39d468e826f1c42012c13c8e3b04ea382c1298e931d5a121401d865333a206bc6c38cc71632086417b829d29be35140cc8dccb3a35a24ce859edb3a2347475b88b50f66194c32c879f2d1208c440d94d6b29b2fdcb13cbb905fe3362688c6590ca6344413a82312d123474b1388511d6d344668899c110a23442b29c2791a01591675b8e950cbe3832689d6451be1344668e86531d6e3a54706865f1a22344aac9c7010f666532717c6530caa127cb294d1d8caa22d413e86531a3a1b4a4aad4ad12aa568245ace2f116a1bcc3cf99ef2b26207c0d499eaab2722d471799ef33da65e4ac999f333eb1284bd8808525c567cecbc99ef2b26194c45a87731c5e67b465e96890cb2495440d99f3034663c2cf9c7b30f3e0d94b0d936516c9564e71799f319b238bc3298655199e1f4c73a8cc72b260fcc5b259f3ad122c62cf7d9791c5e5a2445a8b3133de1dd458c8e0b33e6194c663821916c967ce1f98e74b3df65e4cf759f1894262dacf7c6530de638bcb44865532b6331c66c8ccf16322d943e99592b3db213437c86f333d618f43c059eb8df21bcc3be87812c2a662613e8b82b16f09ec9714b298ca61954cc48b289663194c32c98a6965b194c32a8b31165262dc59659e99a6e397c25f8e66b3cf5a4473c59e58ca6195c2e684569c5f38bcce8c3a30ca6195466d8cc7199e3364c5bd8b726d9673616a83a0b16f4f549e5577d9a56375c14e8dd2ad5308c41a482c29b6f36d46db841f1b5938bece896a92d6606c471751db8fa65df2717d8b70f661e7cce896a933ca0d8cb5987010de60b041fb8b19339a476c6eb841b081e38bacf2c1af2d65476e20f91db1ba5362e6c58d4d037a36b2cefcdb11b6a0a7469456a9b2f222d4b5499deb3c702e41625779875e591ab54c8b5060e62dcb5487b30f3e5de41fb858706c6065409281ab317e02a2bbcd6a928de2a0cbbc59d1b16e22d4ce8830733c667940c7946eb3cb1ecc3cf83f703420d8acf1c8b533a265e4cefce750eea39e2ce8c8b50df21bcccef878133a218f43d286f90e021ecc1ce815b03ee039c17559df8c7e214aceec3e107ed674637c86530de619543c0877d093e09c436959cd9c4e37ec14e8d32b38f097c1318df8b16f65e445a98b72cfe58cc37c86f3338d62de45a86530cb262dc139830704614d062569340b16f1ecc3cf99cd06c265e438086530de6196473a98b724a96736cbc88b50df2194c3798659315a0fbc92a99c78efa214cb118df10df21bcc3be86470efd5636321958cb363195432b856308e566966fb865f1c31668e2d9860ab3335de41f0598996621a8c596597f892e58bacbcc653198e1954cb9cccf0d4633629acd35926d96576a3d83f6b29b5de41ef593d8f4a1ecc1cd82cf29ed5916b228dd2b1e359e46ee58ef8e021bcc18382c0b1ab345c10c8b32ac4b0cd47044e898e6a1ce46444d1b9d2e3a2c25f8d3c916b194c6638cd919aa589442896891d1222d41d186550e161ef468d8ccf0e6a1f4cae148b58ca6195436688b49c7b383471e829d1a8d630e7068e55066a3622c60c6530caa020c04086d0916b335445a9625a6e63a2632a96249a370be458c48b599aa22d468d99c11d1162c60c883deb147588c6f85625ac4a344632986551a21) (q (ReplayFast.packedGroup 6 0x45443d96830532237c718827901ee0c443bc8e94875363546f28dc129f24c5a158c03705623864025858f112a38c412b91c91bca0534746967f075222ec14c88df1cbe34ec37f86f3133a0664a738dc1262f06dc6af51c9912a38c408a858f10f6630446f96810322370246fc6530cb20a6414e94ef1c05225646f88951bc9237e46f8d5f038639f49e281b71b363fcc6e04a1d81fe58aa46fc2b11c32163c46f83a9112a37940a68e0304aa0b5473e8a1d06d20dc46cd8e9182ba608a46fc04f04f2045443d86530cb201046848231153e0ccc14c8d3b2a2e5a040a28dc12d5a366a44ac1a91cbd163e74680dd01c265e2158c3a91d1a0ac407180d71c620b446af43a988f20ea2158c2b133de0e1c6cd80fd028a0e0473e88df06d200dc37c870125a24edc44b94f7262e58c474882ed037e379474a80e72e9d0ac6cf783811cfa0e1c6cd82b11c620b448e442b18ca60974701954d06b9045637c8701022a67bc1c38381262e366c73e82ed037e072c6f2976d1b81045670c964b1b3605142c7803700964e0c43680cf2ce60ac408a8e8c8563038c0708e313252379208ac2b11a76592c9c18d9b1c3222cc4868115093a124424f8e8f1d163a4c2a48013af5e1a0c0098464822b00f470c964b1b3605142c78037009622549c1886d02321e943d887b30f5619543cf81151d1e58f49c98e8b2a460dc473e93c51c62037c06a8de51abe013c04b818d2d25045670c964b1b3605142c78037009622549c1886d02d6045429f94f71d2218ac2cb411582d603f40a2813106e239f49e28e3101be04546f253838caa195c23c83a933123a4c240847188e23a2a9acc4790f4a1ecc3d586550f3e4d6474742b19c32592c6cd81450b1e012c01b87a50f661eac32a879f27060ac4043816b02ce3a3c6f280d910da4d6623f963d26b14e0e04180cf10da0ea407580f52cc50ea632986552d310ac670c964b1b3605142c7804b006e0ac471893cd1d2207340e08dc11bca063c72f42b1ac96366c15893831abd0ac6b258d9b05624f1473e42b19c32592c6cd81450b1e59cc02588b3006e0dc411d81fb0396380c6e0804107525e64158886cac97592cb3a8e30ac970574b398e19009600dc37c87010caa195c179825705d604e401296bb2f56020c07380eb08e237947468e8b029a592abd5c15d2ce61c0437c82f305d65d0409c56bb819e0332b4cd6ed2ced59fe32986550e9a1d3c3668e92aceb0574c1196739c320da4459858f047607ec7018d092a9b0d2472f458f84ae096c718858f1d254f36aa693cd2cc7357c0de8de4ac63051407e81310a7e1e943d987ab0caa1e7c043816b27263a3ca918e8aaa9b4f346f281b5276237029e6d3cd03ed53de29f86550cae151c2a68e8f33923a2a9e6c62d0c623a3c746848933094f16b4c9383837a075c6f28e9102ce03cc0fb86331d294c5e13c86550cb20944167838705a239f46cd91c983aa357a717c04b04b621b246fc04b009238641c38d9a87531964329827504621be432a847911be3a4c8e48e2f279a58c474695eb0751237ecfb9673090203dcb388e8a8563037474640039d2a000c0a1815302ae3794747864525f1000e158800311be096402586530cb228745988a9f053234ec01a886d10c221ec452823b001a02c250ec04b1c0659d40fd93c48007000c1b4836f28e6366a46fc6530caa11e474a96bb08f23a4cb3b99f701ee1de43208526875311f47454003800637941d188dd07520dbc6cd8d7d1c060cd40fd814f2cc6096402582b107563a5446f886100da4c5c4528915053208f450e8e930d063a2c9c1849109263a3474786190b214e0e32a865708e666c429f856d1d1e3a4430a976491bf194c32a847911be5aec74948df88f267dc24086a5b3623a2a001c3a311ba0ea41b78d9b1afa380c19a81fb029e598c12c8239009603ccbd58019003e03ec0ad81f711be047c443888d114a22b411e99f30562000c96892090d4a3a4a46ec7b30f3e62b41b0967e875335f40a7966304b208e40258e0303f60cd411d88b3114a22a446e99f3076a0ac42c788610d6a3a4a08dc0fd0235000e07982b10752000a46fc58f1d261fd474786451d29163e32986552d223a52001ce8d04b2012c1da88dd11be229411d800303f64b44701967708fa010413992271d150ea6079825900960dbc1d497ab1b36006400f80fb020a35f4b31811f111a4b4423c93832ced0ac612c806500c2606c70181fb33c638c4cff82b11bca22949a7823b1b360da41b683ab2f56056c73e8105021a4be46be8dc10c2204fc29f96d7112224542c78e8f05aa190c6af80d71d190ac6a7b8d5f01a2035c69d8e8d05625532bd5c36906de50c46cd554db3fe37940678e950c8e1de4aa642b18562397aa7bd9ff1bca229ca7b88dd3036380c030825905aa39f41b683b51cbe0cd40d08d7ca9ef606c70183af29ee31346cd82f71c625eac6f299ff8836034cb4c8e7caf57033c1d1865302b667fc6af80d71d1a5eac74987f503ee190c74759ff82b6194c97c94f91a76037474697ab0c86191cb1d581bb03638c4cf1c0df01b665e6c608de4b1ab069472f581bb15a397aa7bc3a3047204aca7b83ab075e380ccf98c4d05ee38c40f48de530363a3406e98c1834e34eac0dc6530caa5eac74986a30d623a543bc8bc4ad7709ec3ba86d0ac57) (ReplayFast.packedGroup 6 0x196432b8e9b1a56025c01881051b1a052cb66836906de37640b198229d3737540258dad1be237a42458dd304c200e4329865701223a6c436887b261b5d2c22b4e9bab7e37ac0ab814b1bb23634927834b1bb93a366f88de9091635cc7478d2b01ba3a3474d814f02a23764bd28dea9d3738c46e982d11baa07ec0258df104c200e402186530cae21b443d8e9b1b5a67e4b8b4e9b85a2375402796ad1b1a5b346f0c37105aa3782746cde91d1e34ac06e8d731be2122c7188dd304c200e402780430df21c0437996a10efe5df416089d51d1a5ab46c681450ca6195ccfc92529d1b27546958d731b5a5a0443e887102a23a3274ac7b10f66045c749c1991bb93a3e32b86532ccd3a36adf8dea9cbf37646f887f51cbd38c66f88e311bb2099ccbf8de90916194c32c86572b7e37ac0ab87f51cbe2a7c5988d2b0532115cae880dd0976379c02692529cbf1be437996a10efe3342718cdf132fe37a432986590cae09d4684966104620ccc1a48d732b7e37ac0a89667006e0a6424587010de634ac16180dd2a2e38bc1688dd49a7721e469d8df29b3709f49214d3b800635accf28d3a96ff19545bf8b749a77039caa2962e970b1be432986f30caa1b34c5b878090f3000c32a887906ce2e14b1784971a76366c3148e190005316e1f78230970b19541b38de709d2397a43cc0030ca621e471895d11bcd2d4e43f80b096a3194cae88e9690f3000c43c8e5f03466444cbf8ea70902116c37c80c50e022e1473f8b5116a60bc468b838703aa367a5a9c0c50df21c041764b519cfe392c5a884191c692d467258d811d4e1ecc32986550f3e23747038363066a2d4c5a886a316a92e166c08b85059e67f432a8c5a970b3a9c02380c50df21bcc3bf8e35170a099474695bf1d4605441bc88731b3e03ecbb34e8dab7e392c75386530caa3a8c3fa8c871a22320a1bcc14506f13a2e0ad81f69c8f194c32a8e469cfb11fcbc94e5fb2fe37a2723c7772619220e1c399ee90f3000c71880d70ca6195c22b84bb09c634ac04780b3110621e2718c0030ca6195c22b85cd1c3365d4b174e038ca6195c22b4de5906e182a441c8830191370638987c1101d2dee75b8b7b1d51367632995d099bb0dbc4ff46338c663aa22f0c5e119b9366e75284e91d3535f6b098d7d0a8a151c6ce4d7d9d3215346d04d5f82b65322003c051021a001a69dc4eb09da3a5a001c0031afa06bc72f4d078f4a1ec402880550af1237e2388cb88da3013ca3c46a5893a59f22c7c49d0b3911ce5f78c0108be2f82238c6530caa341a1d4c10524f50ac608296ce82331dcc3664115809e680a04cc6550cae530a001c003022a391c08c826304be38c446e8e0280070ac408a8e47029e000c6cd80fd075234ec238811f0b1e0262238c1151c8e194c32c8333066a380c72f82b704690ea60018d9b01fa01241588e8d022a391c0a78119006e194c32c80dd0132047c19983351c062374b1982351c623a4cb3b86a4813303f40248e8d022a391c0a780370caa195c443888d11264b4423c967708fa3a2c239853f02620da41b793671c31000e08a8e4708e222340018e032dae237c6e040078cb2195c01e809880070ac4746800307520454723814f000e357c238888d02321ecc3cf86d106660d8408f80ff033a3702368c1150232237471880471c8e053c01b86530cb258cc11a8e930d4b0a64b2e400785623a340018471111a0ea402881151c8e053c01b86530cb21a9471880071c060104b568dc101fe047c199835d2c6608d472f8e191d260a6415b8e2f1a7621ec8e4400788e222343528e3105623a3400183a900a20454723814f006e0cd4b6b811f1b82001c00896ad10da00f44548d3b053a086a352c051022a391c0a7811911ba380c19a96d7023e370407d96ad00f262fc09c4003822a391c07180d71c62357c00186a488e30ac42c784708d4b0b4470c447185623a341d481151c8e053c01b86f90de64b44026804b008e3a2c70c8d5f08e2124c24a8e8f1d260b443fa8e310efe1d3c6684471806e0ac474683a9022a391c0a792d1009a674474543a988f2122423e86a51d1d0ac608a8e47029e046401b87b30f3e1b441588dc101fe0ea41998363023e23744468e3108e2357c02380d525a2107c6f28e9501ea191c0fb816902b64d62238c11502321ecc3cf83a906c6237471883611c8e194c32c80eb083e379474a864703ee0fbc04282308753045472383a91bca4f741d48de5022a391c73e84711abd39f620d82d51cf911c61d48de5056206dc6e043a9822a391c07a84710006386468b993d02b60ea40fb4471a62e380c1588dc101fe0454723814f08e2047c446887f1c62635469d829d23914c5e1588dc101fe0454723814f08e2047c446887f0232194c32c88dd046a38c414c91c91a760adc72f51c98122036c05844718562370408a8e470da2053c08c80370ca6195432c8657066a380c72f88dd046658cc11a82b71c62022474982991a76036cb40887d2a6211c2158ce5f05620454723841b083e39f471882cf00063862368c6530caa094c13382631d2638c43bb849f0da1045608a88df833a397a44ac2c107ed0ea63238e948563063c6f24115822a21ec6e083a91a7622541588e30912b036c46f9680856322546f282b102ce370408a888925f2190cbca8e8e912b37041d48d3b0562))) (q (ReplayFast.packedGroup 6 0x1e9432a805102be4c3c0458d5704da354c3418c811102241cac784bb2c3e148cb7382131226359c34a85f708c922060fd806500c622dc45788c7047e5b041d386bc90f3014c68b930f3279144e001843f1c0a1a0ccd24471812e4b6c0f844578caa195c67243a9893e391a0f8cd5529f23a3208cc6530caa04620f7c0d92dd60786a6a9716822b11f4968400b89024b42001c0032b7e000cc88800332fe21e40f286530cb2002c08a825303de3ab40f082651a1208c471b83492d122a7c1d490e70c222164b1641ef8006194c32b9667022a07bc12d800b10f207c443c811503de0984005825304ca11c4001997f03ca194c32c888308ae1844b1686191c0e08c4c56968921ce2162238c7010ca61bcc32c8df92d52342222bd9ef070221e400183a91c0206fc6c743a98ca6196411898ad21ce679446f41f183e2383c6c881bd037e354c16a8e1683e3220c7078883269a62b470a41ef822a002c0f78d09069239d20f7c879269a67bc1c083871d0e06fc6d341e19d5a098470441158016000ccbf94d910f2010c329865703c23a8c75680e1022a07bcb3396612c5e115c6a081970106022425d8dc7036a5c5c6d08881075224040d792770a261d343a783111c6d07be0f0930d1d3221e4001997f1d46038475686530cae5a346c180372a6221f422b84bb09c639246a041158006194cae8800b0746045471d81e11a8221e4001997f1d460384a6c8e191c0612ec0f88dc703de5c5a0f8c00332fe21e40ce967883c321e423881f110f211c4005800332fe53649868e1903c2055432986571a1600dc436887b08ae000ccbf930d10f21864b2c861102aa010c3d287b10976138c69f8b512eae16cc6b1804f2d5a15e43034d0b90f211c430c800b000665fca6c930d1c3205541d186530cae599c22b93171c7634fc25d850daec221b2238c0030ca6195ccfc800332fe21e432986571c16000ccbf94d900160784986850d1c3221e40aa83a31a16045471d847110da01b443d89012e2e35246bf81971b853526cbf8d492cc258bc98b81970106022428984e91b6235343a6874f1b6a0c4416882990d5636ca6a4cd811ae2144c274874f1a924ecc6ba44719c3221e40aa83a31c7601b44808915124e11c2685c00332fe536400581e1261a143470c887902aa194c32b803710da01b443d8901122a249c724966708e321e40aa800332fe195469f8d3d0a265be4274874d0e9e350c6918d471a62189c074827906220b442c5847105325a24697845f0d561af4bb88d0a9c93000cb8b80b32eae0234b178083019a35340ce8d5a8a1b386443c81550746000ccbf80430ca6195cb17845700ea138cb368e3b10da01b443d89010a1a3a5c69f97171b8a02ccbab921b1ac61524b568d9e9c7700dc01c803526b2349270cce1b11065902705d6672cd9078600186532ba221e4001997f1d4e03840aa94d90ca6195c74e804d022a351401a886d10f658bc22b8083097602ccbab808d019a35a208ace8f0005002e00186530cae045400581e12cce35126cec0ff10e507860018115001621e4cbf86530cae115c2718d411a7e34cc3fa86190b9a32e208ac7a50e021ecc32986f30caa196412981e104ca099c130825b1c4e37ec7088233046262b446e805305a20454b5a41e184a6194c32a86591ca2098c12c825f1c763884705805304a20b4411998ad11ba64f408ac1973171002e0f088791c32000ccbf94d900163ab47538e5110f2036401a80030ca6195cb1784572ba2020c04484bb1d3a013473e92531246588c14c85130e9a0c42005c00332fe002c72581e110f2036401a8e1929b23674724804d2a62248c32986572c5e115c04180890976494c289829905f21d341888e268017078443c80d9006a386400186530cae002c7268d8308ae574425d8e992a6221f408a53179b02065c6e24e4d8fea32e4cf280028017078443c8e19000665fca6c8d9d00161fd4cf28cb88017002c74c41e190f23864001997f29b2194cb2f93172cae0784726800b2ba23a62005c26710f2036401a8003009a54c443e803510da222432986590cae58bc22b8089097602cc929800b0532047c118962483c321e4001997f2cbe596430880d9006a3864a6c86191c961fd41338b510b664c3474b804d00da24540f0858ca61b36740014b5190f2000ccbf80d92d562d4404880350ca6195ca98887d26194c5e43c80d9006a3864001997f0ca6195c22b95d10976065cb558091016621f498b95311d32186474b5317a62e099cb52536784fa4b4a08ac0b32eae02446b281151b8d4d6669696611a654c5e13382611c9659847034e9b8ca6195435886a915750ea602883a89d1b037c06c8d309cbf152453a4e3195fa105a70dc04d0096386a701ce03000538660aa8dd382a6393269dccb50d4632ca626cead2d723a725bfc64716fb1de442c4b7590362162455c65516ea2dfc68886b116f921e643c8d3b000618fc70c487990f2000c32986571a9e5cb4cbf8df11c62374c1308039009e010c32a86591bd2122c74695bf1bd63a6c6eb8e5f01c64c5c455979f1b1a041493d80972efa3134137968a989b37546268333249d4c5e08a8dad10fa194c32b966708ae34ac25d80912da93a6e6f48e9b01ba34ac04b92da9d3738c46e982d11baa07ec74695bf1bd604546f88de90916098401c804f0086) (q (ReplayFast.packedGroup 6 0x6409c8401226a063c9d88f4e80374bfc00d98188a2722fca5644718fde02b418f86c48133026404585d530962a0c2fe8a3685771f1c393424587e607c205ac3f5016907c6056831f326502d6143872f2d0902662ea984b016a292c2ea984b016a02620d2c053009e1c1437d82f0816b02d42fd85fd147502d602a80510baa1fbc2be85330bea17f451e409980aa01442ea85f30bf22aa454c87ef24ad015e02b80991d95015e02b82991ffa011c787804b1fca0b8480282d11fda0a747f19601069210647fb40999ffa011c787804b1fca0b8480282d11fda06942c740579ffa11c40238f0f00ae3b2c07280970576144c061405780963f9404c8245049e612c0238f0f05c240141688fed2aa6001402b805b008a107420c8fdd1fee039c0b3866b0116489c2488633203a404c05a81f1118519ae025804d138a52c44e146338922123c80984bf2011144e0258fe50132093cc258471009a1cc44f094b113a102667fe8099008e3c3c0258fe505c240141688fed07de107420c8fdd1fee059cb87409980963f94289921d1fc6011c78782e1200a0b447f68633053a3b2c7fe8099034a3f2c0dc8fdc8c6718cc28980471e1e012c7f282e108e21bc4aa989d113aa19ac4f088450fce276492086a9203919ae025804d296118ce0258fe50a2648747f180471e1e0b447f684710dea001402b805b1b4a368c3a697c30e46539c765829d2b91144e0258fe5008e3c3c1688fed08e21bd4aa98da51b461a4480e85132f861c8c38f923d29ce3f8c765829d139e197c8048453891e114a289d55300963f94348901d008e3c3c170953f200a0b447f685130e9e404c80f80eb0922149c323858f883a3f72238c0471e1e012c7f295531b4a368c238808301d203ac80982dd05c20b8c80287072da64df480e877f2a4e54fc0f885139766103456841f183e21d3c7f64471808e3c3c0258fe51b4a368c9cb80cc83e3012c7f2804705a23c3a0ccd57d015f53ecb6b409983323ff201ec409167d004600881ad002200f404c81a7000e2cb46d64099800e0634749403d8022001c3d887b3007a045c0c68e94807b00f432c86570da10046003806100061c0437981f101b611c4335858f013200447198dd71b2638dc2a481a3035235d416180fd2ae202bc58540118c6607c40688007019e144c00883691a2e487c6c68d4f1bc23752008c5130c6607c40688007019e0044168921f1a9d0046289866b075211c42c780990c66001c030806500c6033c0018879243e37ac6ea99fb1bce10b42a484651132244c00896ca90f3144c3198007019e487c6c645138cd60ea4238858f013218cc003993d1a2e21e42898ac51bb1144ec9e8d170752163c04c89590346144a562c6551bd637c4cfd87f5178d25660d188dc90f364f468b8ac510f24be22c7c7a50f62163c2bc4879b27a345c1d4808702c258f446e80990a2625643d986530f3e369c6b78d8f1b2a21e4a15495992b238841b78e5092b304bcb3245138f661e7c1b186530caa2ebc5d88b370a2658a2335c63303e2036c06880dd000e033c3d9879f1bd2367c6b18e3505a2387490f8e4b327a0dbc0fb81611b0223741b18e07066a2cda238c66b03e203740038de902d218cc238466b819e18ccaa5866a920305a42384879800610fc32f99a52c420dbc6c7466b893a18cc0f880db000e033c6eb85270ef237ca319c1f10c6618d406e80071bd21914754463383e2037400387a50f6219ac2bc857708ae18cc6f4466b83e2001c43c890112b219ac31e8d8c92b318f46f5466b8c22036c068800700c20194001863d1a9e375c6f383a905a210b42a499fb0cd61192480c1f101a203740038de91b3e358c3148ea5019e07349d88dc490f3195432b84768b1f1244b1e41f183e234f469380071a56163c0c88d288b1f072c0e48d391a46115c69f80e305aa34c20f8cd2703e2033c0e681d71a524ec469141f183e2001c6958d430b1e348c43c8d3f01c634c41688d2f12b218a448049599a4a349c3d9879f02ce2374699993d1a5a0d8c19a967a9203001c2388d2a90f3350c0038d2b0b1e348c0f8806100ca21e425d8d271a4a03f4ab8800290f318c46938d2501fa116c3d287b12f0a583c24f8d410af235142a4963f2a05163e6a181f11a4e001c69580cf01ae035469f8d310c62163c0fb83a91a8a34943d9879f010e059c0b4963d11ba34cc1b18d4116ce34b22c7c0d71a7e350c0038d2b0c6214fc2a48d4102d2163a238c0cf03ed07c600381a31a55001e06c80d3000e59b469181f11a4e5e640da8d2883e3036400381f12cda0ea46a280d31a460b4469784571a7a1a0c43c804f2d5a11c243cc0030ca619540208ab90cbe34b2238c0d9000e34a400380d903e2034c69182d5037234e2003c0e1000e06c4733400783e2034c2388879059e3574480800703723532480cd5d037e352a43cc0d308e221e422b8d61000607c41d48d690cb2194c54f8d510cbe354c341890104f219643298a9f0df21c043d9879f1ad61de44ac965329ae5a24178841510a124066b28d690ca619546ab87f51a1d21e6069847108ae358400181f1075235a432c8653153e354432f803d019e195424e89011a9621e46a9868315764c3cc9e8d5706de2f0a480c49d0006034c23884571ac210b40f883a91ad219643298a9f1aa2197c01e8065019e) (ReplayFast.packedGroup 6 0x62ba6aec6f53285355ec9b99089aab1c7cbdc4d538f7e565214fc711053d35463e897d29a9f1f44bea4d4d8f7a5f92381c4032fdd0c6e37f8702816700ecb78400f802e128413d8eb8800b12fcbc7887d01660014007831a9a9710d4b964d498d224e4a69fd6c52c0534e605696d09a4f0e1c9e8411581c20452691cd23214a43240ed8f389a47348c8c981c31f01348e0e381c51ed1345e84d841b227d343e43288e5062e54ac37083c89a1710543a5949e99fb1f6c3304c8d87420e6408897fc9903005c3809998938b07b44e24bdd8fd662aa5e3d96125be56425e1c1c303aa3f625d8c45f20192d9e0aa81530ff52d4680684e920252b460e181bf1e1d2b1e038806f03ed2b160f68ab980aa013c85d8f3509d242ca1c6c38d0f6d06660fd819886c702b41b14aa98abe512a541d4d103ed29ee056924e94e7039c90f4a6f82ba5b14a888139027e15bcabc4a6b800634e425f8e7e94c7005c92492b294b74e0406685270a4202843a2978294ab005cb8948bf890222fa527c63710a5143601a850c946f10b423d8446849b09d43db96fb2a3619b436b96ed0e820932509c03501ba21ba504c483007603840a9886c940b00d4068886093fb0ebc09149f782ca5e5a4f4c62d0b3d2796ac295f893c3020c04086d493bf005c90487770d9d27662f481ed191a29824eac7bb195927463dd87c316c1273e01b80351d8513be39c8945123a13e42774375926e338c3eb83a729060dd434f9848863b105418e48cf998e0c5c28983c7198e086434f88cf11924804ad097f912ab549ccb948cf87b23362289c7c50502144c467841912a91ebe00b87af26024ada4e4c28131092716ad083af2a75270e18a83a703e126ce4d990a5083242324d9c41f2b3102f6398828d017a0b0245fc0391f29203e056832506c919ae28184f917b9161e1f391f286f31cbc15e82c3040e08ca1acc01700a24cba18dc03b097e120c9ef42f78fd2104499f424589524baa0f8c7c528f902d605691f280fb4b14931996c80f748048e599e080f33e6c7d886191f6901de39b87528087176c932998c80831cdc940403380920de200bc017016a29cc3dd8245006601044fe840914260d644f491e704320e9c18a927c808300cc5398041135224dc2c381f0808302d4122871b2dba29ca019c245002e02d453987bb0fa201e403b807b00fa50344d489a3126e472c019809932c24b74020869f0b0e1fe2020c0410086549c5638ab90e3e19d2019c017016a29cc12287bb281a26bc43489a9126e338c38d87d1006626cc33583ab0806130ca4788bf101e108c246815504ca0bdc35d831b124e0124036466b8082010c5028a090e3e19d4ab1869f0cd61fe24d9c07b00f20f0c00b80b514e609143dd940d1346472c14c880d104201dc3a6873705f257bc4288311104a44544fb83590cd50aee20189b2848b29cc05a80170082010c4e4935514de29f434f86b13122298a05aca7b016a0aec00b8079008201ecbf58a7314c627f43de840914260d644f483c1074e100cbea8a6f26aa272410c90d31036436205ac0b514e507c63de80170fa21fe49e5869f03e102d615d8a63002e02d4c7982451392284c4f483ff2c91256602493b686b30c841ac48c38432277a45fc4030756108244cc5e52ef519e638f867890f31c3440a47cb8e324efa393c1d103923f72368cf35039a3bfa33bc31908021eeccb1466b87560ebc4f2458fa05233f47eb403f8bc6576a00dc1ed07fa427200bc017150500660a98fa2802f006c01f816d0b1e29cc5098017309627f400c8a5b13fa28dc539807900ee01ec03e83ab078619ac53d8847057629bc2938a630dae13f435891528cd729cc40687bb246621649aa89c880330c64424884b14f629bc3dd83fb3359005e2d98019002e0622319c7e729c9163e4cf874b00f2006400b807b00fa29cc4fe813903124afc2cd8a4f025e163c3198a5a807f006c01f8a130cd6296c03c807d0b3e1d2c03b858f149e4afc52a817503ee07b4818458f933e27f453985810b1d19ae4cf89fd00f20064bf8813d149e04bc33595d314a919aebf88a4f133e27f40978079003204f4539807b0c67180451b83c30bf20eac7fb458f80f201ec1e183ab22b100fe00d803e83e3549c535403f942629cc03c801900f600fc1fc8415106e27f41e1813907560c640f88849109629ec53787bb25de1c343e541f180f201dc52d81f703da60ba01fca1314e61d2c03d807d007e27f42c381f1108e0aec5378a630dae1ef4358870b2a4e29ac3e9873525e2570c14382f9139107c65398a13007e27f42c3984b07fa07c22c3c3a3075e161c4f441f1942629ec539807900f618cc1e280ad063e07c42c783ef1391163e3dd804100860a04a0689a9134624dc90083c90f265fec3fc8a6b0d3e1a8c2c74633a26a189c42c935507ee161e18f8586807f29cc03c803f008201ec1b487d707560c641fd83c321aa3e8481e863314f6528c3dd92ef02a248cc46a89932a0e0dd444782552f8118ce539807b00fa211c15d8a6f14c61b5c358914680372a0c2098bdf13fa29cc00d829107ba0f843d18313064227a43df83ab0082010c8ec83ed139229eca0689a9119a24dc19b84c304321a7c2c7c67714c5006e03e807900f601dc5ef874b08260a4400b801b17be27f403c807b00ee29cc1d583c30826)))) (q (q (ReplayFast.packedGroup 6 0x53d60e281bd20393e2e0e281bd1f1553be0a881451fb53e260a381551f115396b7e975a8017013400554d9821a04f2504c889141153562b68140920b10c40184009829a5bac6ce888d0012241422154c3836a372aa5cc15f0b3952c62a48a8ea94b05a4b8d53438bba4d0aa41c4832e89486e241842d243551f641b8852a1e71bcc37f84e4871b0e3409c4347815a0d1c3db50ef855a60e2792c04b008e3c92876d0ef21da099412b90f2a1db43bc876825b222543be12c826704c643ba845d0f504ae4452837c25b04ce41ba83ad07504b2422aa3cc5711c050e7e1cf80c2a8c71c1c2df984ca8b3550c51b544984ce62d2a21ccd11843140c27e8c20a8771fac2bc54398952615aa15cf2b204e07247ea54259f8a40a40de8f1aa84350840e781b903963bfaa10c58f036e06d4783438d8ab20e32393c6d10e4e06d40dd8f0e8da3508439386d0a8433c547dd81d7205d5076cdf80b0a82f053c43953ffb02213ac2738f729f5b3bec2748faca7c3097c13190d0800b120c00249398bb2160449c8cee91370eac44d5349892e14a21e4c2810e3651241e451cf82ea4aac9009443239d22669a48898a7bf02b432a87ed2b4d4b1e3e192c694ab059c07a8a548f5f1ecc3d74345815a0d129eec74929354f5e42383f0a79b123413387f52ec9081e103822ea78b05440aa81571f214efe24681550c2a29d29dbc0372cd511be073981508dd004e452890b00254e6e07884972e39148e07b8777093e148a9c8c20505a6014c24d866f247a0a8c71b96f4a71f55e4af4528fa8de0a4420a874b251d4bae9d982f091db0ff4975817511d933f618b87c319f91c9e0db8726841b0834128538d8c3241729c1c0e901154d8e84691590c324552604c05100a60e5a5eac05304e2022a5e9c52d16151ace35991b6979f197c588466b8cd62f54604466b8cd62f4c27e8bcea0c740e482e874f20c5233e5b28b19119e2fda9aec6170c2a46ca991c6f70de25a9a637c5e70bc631ba633c5e918cd33de31a99b689ff4c8c27f45e19f9606f479044ff8bc213fc67b535985be4e0438353558dbe1e2c2d253499376219cccd533f8fa265c2998c5e914c14cbe1918230a64b16648035321929247da98ed53b27794c5ec528814a61f4054a2690bea61b407ca69915aa6030c5c1e452f5880a47ca7d8c4b51f61269630f89a510294bc61328a74a5bf2134af6498780fe0eea342c401062a2004296812f130e2354a604513862e144a2a0c7d512c224dca5286850a821fda966cfa7066a437295bc3a70fae1fea95ac70f0a061d62474c55b0b2912f639b828105f20ffc41288bd11d225e425e470388061f7418c870329ea268c40a52b38e920a44207824f28de4a3ec0c809f05e14a2e043943aa50f48f493b921ca4ff3b7c85684bf217d49f613b827d06c549eec558acaa4ef1b043385265869208ba92bc27904ea0af2924c7210e86211c3bd5241806a036c968523f81ba5c5a91ac40326c652aa411c7d10bb6208a913c4a90e6e4f82911c0e10ff61fdc5b3941ca4375c6425f939aa41325742ed93fea3e7176c4ae882710522504a6251f1863e0d7a8f6c037029a037c43051e984e60d7a750c4912f0925764ae85db1376522c4d691ec92bb176c4dd948b11d647c44ae92a723d220a437388270f263a828f8c9bb0bb64a9ca4588eb29ba0fb45f043cb8f2e0f2a8f6d2a7104e20a43c386d91022323a8f4cbe130262e9245ec2810e6e0be445e82a0a38f12a4af393a88137026c0614b4b893e14a2395c3e32fb60a2c1908b4b0e5608b4c1b51538d1e487248bc801122d113e07b9607089e149a8a3c73b26b943561ff926d136a239443288130f1a47a2804c71320124db2869d1ef24fe49e284ec66f20d94026998803900761f043324fe381b6095c99291c8802f005cac94fdf802e61d27dac017282d3ec600b94209f47005cb384fa1802e47c27cdc01730153e5600b996e852f005c14b4f4f802e4a3a75cc01732593ab600b994e88db005c2364e97802e3f7a74ac01726413a4e00b931c8dbb005c36e4e8f802e57f2384c0170e1105fe00b817e9d1b005c9044e7f802e516273ec01723d9397e00b938c906b005c41a4e4d802e4e3a725c017272102a600b80a89c93005c9434e47802e3ae24c7c017131d38ee00b92229c6f005c9454e33802e49ea70ec017238d385e00b92349c17005c9134031802e00c2045c017011538260a58e5e814f029c25c4e07900e64fa702c2911016606417882e9013e028c3b789970f665b62701c7b10f4e1eb43d099649c036184cb64df9802e127497a4de7a69207540e18fe08457022426c96e3045611626b8c7251ae1045602681149507059c5414de186424ad2634c7b518d105c601c81708bff1c2c2ff44ff8c2213fa6e3c5db297137163eb9992917f013445f4dc38f86256a48fc73d123d36d62f792cc92a31eec4a84d4f8f7a353a6d9c1452ae9161e05685869b630954ba946338c0a18ca257c657095d369e19598d09b4302b4c754d9f815a50e26cac0ad2849364e05695889b1f02b4ad4435f815a0d7a1b2c0ad06c90d8605683608f9b02b43e640578092015a6c6c6052f7d360e056951a8f3b1e743cf87a10f360d4a6c0c0ad28c535d605693d69ae31d14cdc4d6f804e634a6b5c7ed2ffd359e29f95289acb02b491f4d638ffa) (q (ReplayFast.packedGroup 6 0x41840e48f809887448c8889145083a42225bccc4316f131ae67893ff0be217b463553ff98ea17dc6705275a4de49d403b53f98de21bdc174512bac024fe41cc50cfa19e038406f912aa19f41ec07190ba86070c14181808aa19b03840698f74a0bb06143044ebd81a6036475e502384e63b327dcd5810ea93b3699782369d933b3476481cd1db93b9677290311fc207348644ee5a04606d40dd901e96f32de46234843a19e5cec7728fb9032e5bcc421973b219e3b940b28fb9281e1d3486697a1032e5bccb354ee5a19e54c47724f27aa8a4172772cee51e4e066c9ff90cf2e76210e42194f69e4f4ffc772874d1e4e433cb9d940f0e9a066c866966a9e4f137479353ff834e3b9287cd3ff302e6042772d0f91dc93cde3e18f009e233c4479b4ee5a19e54c47728fb9219e5cec421902ba9ee06747f6d32b30613b963a68f271dc93ece143960e9dcb433ca988ee49e7f06749c44ee5a19e5ceca07874d219a433c7dc8ee521ae4ec4b354ee59f72433cb9d940f0e9a58847f6815f2dbe512cbcb970307063b141c88f3f219a48947d9814d1dca564a7f6d0cf2e76503c3a690cd219e40ac7dcc63928893c9e24e86351f71142628491029e031c34bba996c9df33c9c77c8f011fd955167bc81d1236d53de368872720473f340e090609aff35fc811482b9056426a8a5c70906c943e62e68594a0574894a7b95950e9e3bd2800c0d301b23b02284c36f201d118e27e850908c53bd677a90be9dcb400417e841f1dca452ca419042a00340ac8784d8b8f3e1ecc3d88e4a965b2cb46c54f318e620a241604f1d9e623c740db95449e3b3c740da8f0a9f8f096487c4f639ec63f1c78e81d5209d3d8e8008f631e1540060e781c92001432e60e90caacdb3de482e81c9202959ae9129063036a558ca7a874f2041599e41c9665a7ce40c47f081cb21494f9e9f39055037e3f329f3c1b927cd3ece7d98f9e9f734a2c2ce4fb39f721d3c7d94fd998523064613891f185d3e2e7c58fd91e4606f47e655bf8e96526aac9d22520c606dc7bc502b80963b147719127222a40e412c94829fb306dc0da8f129e633f6479881c9205553d6ac990389ec7072c7b15225a44a41f2889c5c930993c46a7a91131e21519eadf9466acc716cc2e9565f835a43ca5bac63716e9597690e820d06c5596620c9078a65f0d84997810a9c671ecc3d88e32ac971c241b05641820a65f2a6cc4993041444e0e08f7ea06f022481b50d7810601fc2cd50cf8c6e1652866c4a10daa40de042859a9f7f057ca6c4d7f9f7e07040da9036854b0acc1524261a19e435c8668261222502ce0018d7f1aee054c05950a7a14e3764a0b8d72ac7f09ec9c14e879d0e06e46e65119a232424ab1ed075212558c61aa82c0ac5f09b4106562b8de61c0416242a7854e0ad438356298bd64e92b12c6f30e020b0ab11d4d11b1e60a2a29c6f528a53e1e378995498871ac43548c42968f3e1c5a35621892611d2b09c3a51749448e8918419083e428a891d123083641ea744c7371d110cc619896fd0311583e3a582ea974f2f0427e8ba685730ae4baa55fd8dea62a2a21d4431971575ec738754a0eb41d489c5121a2423e4a834d0691f2d42be85d8f3109da42ba580c70d0e222c02ae9c70d2bae54b2834d085066a41a26cec14d1b393cfe026804b008e3cfaad4c0272ba53b1601b803b006a3b121adc35b2a3a56a263ec1ed18f941d620d91629f2306fc0de8f62968f41d47c281491f212d063a68b4709fa2d02a9bd5371a01579e3028188a19f435c8674fcf809601247e755db8052610276dc3d70f6d344e689977d1621163e76d858eaba700ac0c44e33822e38caae4c1cb204d50860e28efca233446489c4bc39e162f0c800458f8b1e508478a81d51f753efe7df81bb1fd956460da81bf0382414a1bec37d07793fde7fb81bb1f813e1e0a68f86aa77121c32f95912a75435e132825d04c610e486b50cf8872433aad4c6590f6d10e6129843921d9433e12f8267219d446620f9118ab43012c92955999152087a769c05304da022a58fcb1f1da5448683f833520cd40d60738e8a9fd740d47f581cb22415646ac8887cab2b41f47a581bd1fdd564e83e81b51fdd4d7628184fd1445379e6f38f69214a06f480346b3a6ba1acaac8c9030891563e06e80d11ef1562601b966e80334f1400c54e59f9206fc8284c1d8e9a307463ecc7d197141d60a7814d028a3f4a837d06f20e950962418446a707013c9c14fd1adfa030a76dd421284a070c0df8efc9d7f09cc13c810a9d773afc75d8eda9e933d247984ebb81ba035c75d4edb9db603447984ebf81b203840698ebe802712040094f8ba0623ce40e48fe09e932f0c84f4ef9837a07047a44ef59ef206f480a4ef39dea3e2c77981c11df13e1e0a981471f0d039602780e5011531f63548c7c983b510c3588c1c917f125ca724123824622fc4464f279e4e3f440eb907a8eb307cc0fa808a8eaf1d6436c8756916b1c343dd88b4aafb445483e841b2249539607894e4aaeb3fe482181c91ea9558e82e90bf036a4052a77c14d29dd554e36a9705011555360fc823aaa8b06f47e355438fd64872a9dc29d016d54c64cf944aaa530a745885523853a2f3aa8dc025018554460ae9510aa2f03f40984e0980923822a88c359076e04f2a7bd021037a3e0aa0ec08f2839) (ReplayFast.packedGroup 6 0x5a86056958332c9543e24a950f17a943ce001843f21e54a2e945958a9d9b3b34b7d8236ad33317c2c08c52ad2710c4b72568584ea08bab3ac7b316620d92aedcca10b02335aa2ed659184d4d263bc9348a05b2fcc2c08be69fb7517481690a103963f6a7b2cd9f2bb6592a78fcf1f2cea400c0e48f64aceb072c0e78f0caa53495c15e9361869e0f12359c6b326c15046b428f6703963c3a9c6d38d20613bbe76f86191ddd1ace3599674a6c31acc8624f33a6c2436ca948ee68d971b2c364808a99d733ac79990a0a36f46dc8645051892e50427e4c49730413cce675902d039e3cca78fcf1f20a207547e4568ba7021dc4b6c5685839e3d9aac9c097049200c2829c0f5243d401678295929ecf3d9c82981c920095a0e18f83609b4706d46d1567fae7e00a4b984f059e0a56447e581c71f8959ee07b8777169559e67c39790acef1bdc37e877eaceb432430990beace707340e98fd6ace30ccc89090efa1de0ab401397acacb3160461954e5a11e596483f4f05837206d480242a7836e06d4782409b81de0a9c04d545da8ba5392675cceb20a206dc7b24ceb8372070c78f4c7f9ece40140de90a298cf319c67585f918fd59be3588d74acd71f0c15d55a78f7657eaacec2ad204556560a581571fa53fd60a981471fe9564e81781cb1fb92dce07e99bc889f113c28f408381062dcaac1c0ad2b4d56060a48fdaaafb1f043e18b5caadb1c6c57b40f9817e03e2a57c7bb295d551637b82eaaa631f44ac187f8aa2f1ef43fc4b9787fa2e5aa7bc29d20cd537e651858119b1238e38d88e2a9b3239443283c8a8cf214c7c554218a32145404553ff810e66ca949c0f101351e169498784927712b449d9986a7cf25042d653b39e6a07547ee523d8ec248f29aac6f50df61e0246fc8df26e54d0e001843f1c1a388cc6196452d8148d61d59234988f0cd414e8ad896932d2462353198df21bcc5c2877a938b0ff44e252e78fa20ffc18b999523a1296e0758a5aa4cb05ac96b523d8eda1c1a1cfc0f1073d408680790210d063f9a8dfd1ad237e1a0c8855111894212743bf4ee181be036477050cb893a5e12752c4a1093a1e0a74ec003090e11ec74e4d438006350c6f68d851b923a940f7c4bf03dd1fc61fe8d0f11e61fc259ac3ab075e2cd284ec7bf16c525ce25489729f9b0c24185808a9e4f179c744c71909ee26926f1cbab256632a26e5c81526aa204a699c7c316b534be265878091f30fbc58646d1a526204c4d192ab239623e21c6c38d0da25a2493246d1871a1bfc379909d000610fc4ce86530caa1d3442c86d0983b64d42e946d19d5230749b941999a6634a46928d2d033234ba1c6c38d0da21d341fa8c409b4f03a49bd96d897472e8c0e19110974756748294b01a1923e040db9060871b1d3442c8dcb1012369c3688d15213a0e342af860516024ecc0c285bf1bce105c16b8471054a0fda580d5631f162e1c16a840527ce42921c6d09d1b4e372c29988090da234540c1922525b61bd437d94d9257e40ac69180510aca057c1c68fb10f7206743688d152056158c2b28d23247a3a2487c815f00a20bcc7938b8716824c446f183e9081e2c045d3935f1745378e3688d151f9a0fdc25082ab0cea432a6e5c5d31b4f1d3442c819d0da206a46d387e7275e1d2c2af883f05aa3e2a6d3c19d0b921b440d4874d0c16369c16a80e905b24dec6d795471881369e2e4860b0352348c36881a9033a06bc2e4860b2056057c0288dcb05ae0b2c1678de30f46499415583e92a8e083c20b8da71c6d4996368874d18831b3cb7b92e70b3d2e1e5c38c4109fa309291fc7a3015a657291ec2d7059e1a72797c4eb09ce3cba912c533327146de0dc9192902f1c3440b511183723c8284ec74d2ada1b42831c2cb05ae1c1a7e6c30307ed36fe0e88f2c9b5726742e946d183521b425c3c50318812dd60ec81db1e25273e4e78b750396073c7894b759e4607547e649cf9ed2401c0e490548da306745ba81b11b7e1284b3e874d2f6261a40b5815f170e3e2c3689563139e140c27c8c56939f273c0f68c2a8da31d3425097b102be05acc3496f72cfa12ec394937b139e13949f384cf1b560b7c1729466868b10b423d846484130d1410445e18e4e1b442f081c128412d1e91e83ef06b9273e5a389cf217e41f47ce908d1dbe40c47f0923f04c6012443e9483111642b4b6b909c9bc7157c2b28dcb222136fe5c38b75033a06a48314b758e9a2dd26d7cdbf1bde36bc0e98de29897057c6255111871a348a831d22520c659ac0dd855f2221467e2ee91458bce31521cdcf4f07352e1e3a68b86871b55e41c649d9880a2762002c0dd0009380639b8e00991b1ed46464d71804e35c200cc14d00311c9e0b6872698df17a463744bd8e1e12f2502c0471409448e0a295169f1305347c450e984aa5e6a832c27524c932063d98c80a03b056c97c4fb59b1a3ed2806c67b233d298e6048a629b030c8c6c0483587ae20d27cac03729bd143606c850c9d0b1f0cc334df58e6a611a6e8c7eb1f291b7638286dc988331fc27c8c409b9737d46e881bb1d6936fe6e581bb038e36fa6e5ce850372372a76ad065053a3b527dbd9190bd24d0a4d9cfb721d2456a4c5ccb9131632f221cc9b32af9098621c82609fcb403480e86831fc943a619a90e883c303740f05111a36e4c648984cf1a03e))) (q (ReplayFast.packedGroup 6 0x587e75583609b771c0437980b9057e38ccb4796b30df21c0413a947705d1356e6ee8dbb036e356a758c08726321b3a751c8831c5537c66ee8d5b038a39ba6b4cdf11d6207146b44c45a1e6000c21f86530caa67a4b5b8e7516f32de46224171ac26377400381709a83000c75180051a8138ae0018ea91a8e587c0024b7b8df2194c37986550f021b345bd963b19a137fe683805500a218a469bcd7d14a1311e3d983612c1a43cc001843f1c5635ec6ff8d3733d2311c72156f5a1e6174ab5bc0031bfe197c73a56b1ad62099c12d8e10ad63394412c8e20a14f000c73a8d371b76121c2864e819d02377205dc0bb1c1b066c719417f8cb2195c2e9817f0365316e001843f0f4a1ec43d586530cb21e7c62d835a9b9f000c21f80ff1b3a429a6bbc14d02a635da6c4cd611413000c6f98ea91c1a36246e78e5504be2824b6b53c58e021bcc1608003087e194c9e256479be636246ce8dce9ac335841688e1aaa770b5474055239bd635cc6d689eb1f293f8e0028de89cb33424af18003087e36dc20f8d772c8e0022680c2790ef2340270ac003007639ac6dd96131a6e37fc7158e15090a0a740258fe28693000c21f87a50f621eac329879f04ea0d241ad4e199c56000c3298d371bfe548c73a4dd7833638ac0038dd70cb2195c2e9817f00ea01bc2904dd78976000c69b8dff2a7639d269ed6b71cb134b600380030076386474c886d24a6222469296eb1a51048e001803b1c323a64436887b024602dc28699de824734b46928d3d024635126e4c0071bae036c69544ffaee613fa6c2cd851b915a9eb31819b21e55656001843f0dfe1bccaca56a58ada04fa996d6b11a554ab695685d29d57000c21f86f30cb209d4a3f4d09800e37a40718dd6912b1c043798d09112936160018eab265a3612596c05116593a6674c8002ad3f493cb46cddd1b7606d46cc561f9c1a095471156139bba055473541719bfe05c470a4e278b9a539a6ecce27338e09746fd4dd39bb2374c6f54d61809a011c6b055fd8ca61964b1983ef24a9578e0018483090a3a8aae7c3831659220e3d287ab00a60b444418d8aab935a34b4f5595903636aa6f6c27706bd37660ab81551bb130266048dec9c4f671c7134d91809601246c8558180ea01bc2944d3b9a7632e2556c7212b9d2aae65c8aab0d462ab29e2d6451c7a2c42971c6f90de64f12597c6f90de62cbc3be51c580ea01cc9714b2fb3121e02584d69909ee5172582c7ef2b0615a48e24aff8e86493257ccaff0b022be458e8e8916092bfe5978b091d122bfa7c7c4b11f1d559e3f491c4a38f13a48e354ef89521e62a5cc405295d1dae3af876a9a5f1c8c6978706a78b157c9e25491a92220dc61c508bad4a422a7e9cfd3039606fc8124fd39fa606e47e053c5a22252e29c6d3c529de57247ea505fa71a417aa87cfc3037a3c62a77c1bf03723f0a9e2d08f1ff606d4822535189ba147a99ac4dd2c3d49363c195670f013a6623d84851d313fd67ab8ffb03924112573cae71fea5604843522b871a210a8dec7430c1545fe3f7839c9f473e8c2bb4ef19de246ca8b6c25b001543ae9068378a1bb097c13390ea91574dccc6188aa9de31d3c8de4eef9dde3bc2857c0890102148284ad6f70d653f1e37b93509f1f4d54c1a99809dd3099c7e344d189a210ca5aac57716aa1ed473f4bcfa2fe43748b68ee9179d3e1e84a8f872bc53e26b1982b895c73e245714e7d89d64cd2639c57500aa39f25aac79b0f4215da2b0d6f518e62d822abc5610aad2cd65aa8b352c253e1601b80391f1d3cbe79790ae9e6303ac9154ae3a9de5a9c0a58f8493c3543c34889e0920b527c92682e6803300649e28ae2817b57f439880bd1e6224142724ae782aa5652571d087029e054c7cc4ae195ce2b8c2ed8ae0a63f100c3ee931f2b993cf602580471e7953de76b94f720f15c4e5d6840319792e96b448ba4ae1f115c8794ec38512397a58fcb1f1d853d4602680471ea1424e2448a749f0f1854309909298e70eac59b4ba585161cbc7c394530e0d2d5659a8b54930f02044c34b9b973613dc5d24c3b987613dc63956f5874a0ebc5da536ba27a4dac89d55398fa20ebc18b83ff2b8a54e2aebc2f90e22575c30f544187f60e94c2749618f6a14ac22f87df12562584a20493989fa24e2af1d1750c32425a989c5d716d94ade3df92b680fb1f443dd807ca38f11f49894b6dadea2ce41d58b6c98cb05b48e344f388be24744b184f32bc63192b81c977299a2bdab6ac45f13565b544d456f5875e5bd2b7ed86f15ed5be6656840917555bd65b683a517795bc618f83628a870fec2a1557b8f761fda977c15d2af547fe3dd8bf28a871eec18c94a323fe4bbc2a188d51b895b8e21b80a6adab258c495944086eb0c541ba436bb11a0dac2a056d38d52130aa20d44118c95b464a089ad29995b363e187caad9712dc25a81a50061151e8be8fff0a8e4602277c70f09dd5aee61584bd161d5ae69b688110e362c42b5ac6a911695ab6432986ead53132c91e52cd8e8a0c1cc005027a59a44f268bcd1722d53eee7dd90969e671bd437d877a93833ccc88b4975938225d2802d027039a3f52782d0051e0a428a7ddd13d083e446a6d1d673205207647dd4c099b4637221cdcc0907355a9e7c494ef1f315a9612c826321e1400680080d11e71505e13180d5282d) (q (ReplayFast.packedGroup 6 0x22563be80010012206c1f993cf2c291df600080090f4a1ec43d987ab0f3e22543be8191034e27ac97197111c9527ae38086f3034e0b0c32986550d9a22ae55f8e18912b0004004877d112a22ac97189eb157e589405c8e0c957f1ecc32986592c3e08d24f5c001001222ac37986f9112a1dfc888877d0e020afc99a8e18915722ac004885891571df473c48958efa0004329865509425bb4b59477d800200243be88950efa002400088ab13d606c40ce8c6a93d7000400486f90de605ac42c91110b3d22ae0d893c5112b515c62d477d801267d4000c0090e021ecc32986f30cb200043be8895034e0b0c4f588ab06c208d455f8e1895f3000c3298e512d2e37ea55fc6530caa5d64cba86d291571ecc4558a831d560d924f5c7010de60b0c3d986530cb227ac1b082351c32196438086f30586194c3d98361046a046462349eb8df21bcc42c8abf20a61dfa44ac0012d6622540008009115627ac3d996891d560d942e883bd29a25944294978515f2066c70c4af98e02573c98449eb80022254b44877d1156174400486f30df21dfc75587011a8258dca7382ec91575a2455f489580025acc44a800100121c0437988ab03365a9c1618eab1bae3772455c0010efa00240d9870128fa2164a7c9308912b57243be800100121ecc08c95e31a125a9c44a83612c664d946ec8d3116b62decb5580ff13d621ca44ac77d0012000432986552dda1b344298abf328e55823bec6f90de61df437980090df2194c32a86cd0f022e0c040808503ee22aa000c00916f22be46a184571d3206c40d48dc92b92067440d800300761c043d9865328fa21641f08d470ba612ec28a8519024631ac5a390ed1c3601b443688ef10f622546f580011a55225674c8db71b9e2ca2091cdc92b92000c21f87010ca61bcc1a488950582344c199812304a6383c04583b933dd351ea3e85c91a8e31ac8578c5a98d71c043d986f3058231aa6a3c701000610fc32986f306920b0468981ed0ca6195469d8e869a87206c37c86f30efe216257ccb791036002438087b30de60464aca85b3036206a4afe82c115f231ae1b18c098e021ecca3e99dc95f357f408c8003087e1bfc379899d0baa1be4b0d947d10a60f94aef8a6b03da1c0437982c11bd65df457c4a6b97d630ac1fe8a6a96f7595c6b94b798df21bcc5bc877d8efa350a5bcc1a91157195432999eb0d99002645580090c7639e2455c1af001218ec73c8b79001218ec1d486f9115618d4312977308ae146c07b87a5107a18f430885c7033a2decb1d8c6b1b092dee37c87a5107a1a5413c83591afa314c2fe8c0896f3002431d863d33d622ae31d8d42801322ac87986f9001218dc00186530de619545bd99f10ef63adc7548d4716ee12fc5bc4b7b91561be400486370c721bccab28e792c2a19543298e329157002431b81b11cf105c63d9836311550026004863f035239e2004cb7b0012065c0d781710b9a578c0018d87145a374c6cc82992c1a049405482d12d6236246f48d2b1baa037425f95a09b1305c400481af032e2dec2e68d87145a36246ccc7b316620d7cb4f4d89ac1a0494a9d80a8945b59840b192d7024a02a4168934d1bba000c21f865333d2584cb5b8a2d214d361e32a865333cd2dee00481af02e2065cb4f8b7b1a8235eeb3096b29a831bcc37c877f18892dee38086f305861e9437c87b10f66194c32a86590d9a49543c0835f0c4e5bb424a85732de65a32004c5cd02e200245bd8003087e1ecc6a0836111ba4d94cf48b429a83173c0b8800916f635046c386271b12439c00187a50f621ecc3d586550f3e59d459898c92ca20ef4b5b857727260da47358d7b1cc646c46cc4d898f4a1be4428884505aa37c26c3c6f90de61dec6a1d69526e5350632986550d9a439c55f4b7b8e021bcc16187b30ca619645bd8361046a311a5bdc7010de60b0c37c8abf0efe3aac6224abf8f66194c32c925503330d94b0d4009801262b40ce95c902e2173c30880030f66194c32a8b7b0c4e5a446c383630332212c34a830707ee320416796b1157e35046de4abf8006194c0258e211c2237dc55f8e1e9a83001cae495e3000600ec03689152b92578c6a18d410bf6162a0ccd8ad0f660d8c32a86532d221e9437c8851108a0b3c0cc829903df15ec1fb4199ad625724001819903de3f8a6c3c6550ca600242e78171033a2decb488627315a57240018883269a361c4258695170a36246decde9000a34aa6c4c4051d0606ec6de4b8584f21e943d887b30f561e7c5c24d8784f21e9437c87b10f661eac3cf8851108a2e16a3b82d51c952deec5686f90f661bcc5bd8363170a35163bd88aa970b62b45c284951b112deec5695c91d4500260ce81710b8e173c37c86f316f6189c6a2964f1a12578cafe8dd9001234c63d983632c2e548a004cdb71a12578c0018b291cb238d469884bf001135165bd968f000610fc37c86530de6196483297170efe344c0f7c0032d2a3a9c6c38d4503de3732b8bc6530caa1b34b76849510961e943d885730d2a170c6a1568f8df21c043d986f327920fbc1609633112a593e3bf86530caa593cc514b7b8df2194c37986550f022dec719c6cd1b770d249e241718b9a578c0d881ad033636ecb4787b30ca6196454f8365053202e471998c926ca3a0416781709b7717340d881ad033636ecb47d4e71ab5) (ReplayFast.packedGroup 6 0x2674932965b1a7639d2008d0f31411001e00480a90166000c73c8b7d21e605fa001c009000202a40598123000610fc3d286f90dfe1ec43d98653315a05c41b19939000e206c41e8eb30d2a5914c618b710bb62da2003c6ff00021ec4c9c80a9315a1ecc0b8836300220024059812307ee320416780070d7e5652003c003007637cc75b8e232686001c6bb8487115238ba0b8c0a9315a002400080b302461e943d9819d170a220c9a6817107e60ef4c6483a082e31e9437c88450006214c6f98eb71c46001c243804b2c8d048e001843f0f4a1ec432a99f1075262dcb2d90f3092a32d461585731a36325c22f8c56802302a4c5680b30012004409186bf31de05c2091c0092d121bfc00087b13272000c21f86f31b550046b448299015262b4059800100121e9437f87b10f661eac32a879f024664e40ce83ef11064994c649651269a57240088d051b22174c9c984bb1d3a494c6968d2a82470fbcb0d40b38152194c32c8a9f036202cc9b280090f660d9405dcb5b03da3772059c7b30f3e1ec400087a50336506c0d880a9001202cc26e899d0ba502ce0048001015206c405986530cb22a7c6c387b306ca1954c6492d7017605aca73965b1a7635a2059c7b30f3e1ec400087a50336506c00480a90ca6196454f81b10e025a244b685d281531c043798199016602a416188aa815302ccb5980b30332000400487a50f621c043d9879f0336506c054896b157d02a637980b30df20664054877f0f660d940049651266902a605480b30f660d94000800910ae612c1de40b383de19641308653046a0ccc0cc8b471c1e316c09181b11b92067437f80010f6264e400480a91036174ca2b84bb1ba65c3c74e8e1b016636b46b98f951bd502ceac480b283df02a4004881b10a6098409180010f4a1ecc1b181ee84c3048c0d8819d0dfe00043d899390de6066400480a91036000c21f87a50e021eac329879f05320fbc160835b06ba09846e485d328ae12ec6e9970f1d3a386c92989f282471bcc37c819900120004054881b10b21dfc3d288533262048c1c194770f62576422b945731b9048e3d280010f621bcc37c8199001202a440d88590efe06740d887ab1b16115c2be80eb0e020d2416088530efa0f9437f99390ba6165425d851502451df637c83f72be60ef20ccc77d11be196432987010de60b0c92a819891bf1df400080090f4a1ec438087b30ca619643cf819b2836237c92a896bad124ab246fc77d03335acc3d981988efb02a408c800100121bfc3d899392b2902a673c80a9036236ecb0a40a98012000405486ff0f621ecccc48b8324fa09dcc9c81b10caf1c0437982c10df21e9441e8eb3318638f457040a98df21bcc3c088df1d663aa430b8df28003002400080a90cae06a435f8e788caf000405480090d7e195c0d78e788d7f1de45be96890ba24ba232bce790cae02a400080090f4a1ec43d987ab0f3e06c40ce896b2d12174435f90cb0ef91afe974874d11ba0ea422b8e9d1ac258ec6e98003007610fc6f98e551d6e591400390dd0d7d25ae000865711ba1ecc1b1896b07ee32041678171033a265c9a385611ca925ae32b800111ba0c1c0b84657800202a432b896b133b1bcc3cf89ea92d7002400080a916fa39e432bc0a9000200240d781b1033a195c1f98b288caf220cc5683a908ae000c21f86530caa2df4b228d1d197d02a605481a9034e068c000800929d62374b1590f301e607dcbac99c31d621dd450441258b96182a054c99d0cae02a4379879f103e172c0048de51d0102a64ce85cb2d12000400487a504f228b40d6819702c64b5c09280a905aa60344b5860a945b195c379879f133a207c00096890b960024b3a92d9108e182a4cec99d0cae002473c947d1d012826001843f0f66194c1af96b733d22d24721499d8012000432b8d87000610fc37f8e7910a626740d681972cbe28b460e8594933b194c32c899d153e5a9c0d9499d9cf251f413c87a50f661e7ca6b836531920e84b5382d11ab5195e0008009000610fc37c86ff0de606c44ce86572d12206c1f98eb125ae2824b1697b10ef63102504c003087e32e45ad97791855195e00080090cae06bcc56819d14121ecc1b18a5d18120c1c42c4a5d8f660d8c37c86f31a892826329865533e25a44b168a5d1411195e0ce81b1000262b40d780090f4a1ecc13c888316520f941f78b8516f24d345bd88530cae5cbcce983a093e734ac6948d25000e367232bc003087e1bfc379899d033a06c40d7803b0caa195cae48dab0c0a29ac23b932d13e635846359483037237a2635d6ab1b592dee13c86f90e021bcc3bd980e96f3220cc5686530caa67c4b4895c91c552ca644187a50f661eac1de98c9339a362a4f5d6891a02207a3bed9d31c950006000877d035a06bc0d189eb2d665a2459449eb800206bc3be879f0b96002432986550d9a2ab4305477d8002068c3be484f894259f23bec0010012000c21f86f90dfe1c0437986590efa06b40cb82c313d61a942ca967d2cbe022425091110ba651fcc9a884f278927ae3be96b3001200043be81ad13d61c0437982c31653598470c49eb8e021bcc0d682c3032e194c32c925513d6391470a49eb8de6194c32a86cd0df21e0444ad47d1a7a37723bec1af0003002400094470efa5a2400080090f66194c32c889528ae08c41b293cf2d65)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x30dc66d89f31a6f17cc63149f39772100405a8b6513e654bc4d489a32d9a06d467192ab29821e449a540b589520f9457e816d032e5f842d480b5198e250411689ad30e53196056832116e239fc2958c649a6330d45a18c312cd62e62697d6f917d10bfe5e88c3305fe2e62696d3870e0d34ae3e387ed1aa934a613f87069a4b0a445984d1daf3240aa582c2e518b500060008b048ebb00043ae476b80021daa68dc0011a5d344e00096a88aaf00042ab4d0980024bba04dc0010135341e0008ecc9a0b0004b854d0380025a2a1a3c001068d340600096a099e700049494ce7800248f2670c0012b0532fe0009062873f00041cf420980020822646c0012e190a9600082a4990300048894c738002588a15cc001057131b6000947898d70004a314c5b80024d62626c001271d311e0009390988b000469f4a6f800229ba4f2c00113c9298e0008a6298830004cea42a380020a8a52dc00114b50936000824c983b00047034471800211c260bc0011f411b1600086c498130004c264bcb800242e25d1c0012ca92e16000995e814b00040524b838002642a5bfc00124612df6000990696f700049174b7980025f0a5bbc001272d2dc60008d9496d30004b6c41138002044a5a4c0012df52d1e000970686a700041a94b31800257e22b8c0010ae12cbe0009578965b0004b014b298002551a57cc0011b1d1da6000876895c30004a654835800220d255fc0011c75042600081088abb00042ae4abd800248e2555c00121691c1e00087068f6f00043db44f1818a13c254fccab195a5b4c6544a8da5224d046304a6b826e31ca52ec42d08c928b6c3b8bf6941365b44d191cb32c2672c67049fd8f7633624f9d52d16c927ae22f92f6933b1c7c5e546fd8dee1bf43bd4997828204fc012897380fe03324b5c001100e20c476d49518e8a66a246fc9252ec52376014802f096a3872455d8292e824f4244ad4a70b511ec663687b09107307ca668c32909f1fe497887fa87631f4c1d886af0ff11ece3928287060e58c487347b199e617bc68147abaac24f1a37fc7bb32da26a449b89ab128a1c34af089511bea5234c46804b04ae141c37f47a58faa0eac09793f706f51e7e2008dc48efb0da409785991fb90dae3dd996d135224dc3fe87350d520dac4a847018e6e618443c46ff82ae424a37cc5f5102d1bce0008da68d7f10048f546a59e063c443fa86958d2a60cc0e281c11e191a56a1a90c08d0b549c5f746598756334232bc391330519567c582d52cc9194e1d58ae88c5740140dd81c11f850d6e782835b1b4656447e245738fa2538a28ac1c71b4513fe27f850b03a6071c0ed8f148a1713fc5d1902f039e3cd227fc4ff0a1636fc814450b8376071478d44ff9746428a268c0012e16105a231c5d51e5d115e0279592887f05b4a0843a987d652421adc1bb2ce50d26055900084c303dc9a442358f4e323204ec09d09a107be3dd909c833318ac865417f89923f220b8d271258a048e3c384a90f224e842d241198a16118a05dc7451c0902ce01b948281531f8c3424017829a27f2008c47f1c1100260ad958a800f197c55d4003985a37046174001800201d4001973d0006001c5638000800f000c6ff80008007000403880750006167c00091c500e6196432980072d1208c4001807100de01d400b881b0ba2297c7e898f12b021de470c40078002000c03880750b3e000c003801716fa00040018011002e225400440178002341c8e2805500a6014432a8eaf1b523474a588e9e802300040ce804f1659001e0008003000e0024a3e8c168013471402a805300a21e943d886530caa339cbdb8d7d152a2a2c5468a8f0d465abccfd4007a38a015402886530caa341cb168a8b15563132001c00100aa01443d287b10006339c9ca8d36800700048e2805500a201d432986270c46189498c8d07000629446268e9b16ee2b02001cd07238a015402886530caa2a4455e8ac91a223132000c7a50f621ecc32986f30caa1e7c00480010006001c0d681af032e068c00b941b01525a2440f85d116625a446ee86bf2d1239bc3d28c452c16004430b8e6680231a5432a801081531ecc3cf87b100021e940018197283606bc003800901521a945be87a50df220f427f8e6e8153000c0d680a8800f000c0d18003000e06b40594007800e5a24001800100121e9432986f30caa1e7c366960b0d2a213c2e885cb035e005c40f81192cb60046c9d8beb1856329458789731969001e00181a30022000c00380b3835e35ec38086f305863862008c0070152046400840a98f661e7c3d880010f4a000c0cb941b00125bd2008c0070e021bcc00181af0586196432992550caa1b340cb80090df21e0472286a51c29001e0d680038012000c003801103525a2459894eb26ca1bcc3cf881f0caa194cb48967525f2056c57c993d0ac100460038003001202a405981a929d6237473c8b7f002102ce05480070006000400487a50f621ecc3cf83a921e60644a0d85d2800f001c38086f301520b0c45580070e021bcc05482c300061ecc329865924aa0d9405981192be2311a059c0070f661c0437980a905861964329925506ca19543668003000200243d287b10f3e2cbc0c8941b0cad02a60d38002800f06a4001c001001202a405981230006001cb448b312cea05c49b280ba82e35a24b3a86530caa) (q (ReplayFast.packedGroup 6 0x57cc0e859b0d9600ac01282ef1d4a629c066850b07060d8a57dc5e10e8a40dc1a682d50f063a94926972930d92a7eb7981b2949b46dc83040118022188c2e390372e5e512c772902b149a065c0ce809f1eca1582526d15b211a07047fc49eb9d4a2bfa46dc1c1213514563e08cc086b706742f0434d9e0a14541ad42ef85de0d342fa82ee91af0a2c1f493c903365f121e8ccb1195230a439d87d90e32502a05ac1710b8e17342e780b513ea212c0f780ad0022235c3f28d55182232845fa9173195e2edc66287e32fa20f4246bc01102e202d442589f50b8e173c46b86250a3611d46578ca118c233342f592bc91af00440b880b5109627d42e385cf0c9217546578bb719423184666812f0fc645cc4f58cee802305c405a884b13ea171c2e6801111ae503a1d8c0ad2fbd00460b880b5109627d42e385cd0c222a7c312851b254a11d463282bb15f6236c64f8a4d184e326c3dd83ab275246ec86491ad261a26a40f48011126e0ec246dc2bb15f6304446d4c6599523254c018c54953f05c405a884b13ea171c2e6864911af175446b8c11153e2bee5cc8bb5274a2ea254fc8db193e19dc5f348dba90a47fc9d18bd091af32b464a8bab0a8630445f44703997e1e0237fc72515791b2e38f86cb0ef507be0b880b5109627d42e385cf0dfe1c0ca0786252b7232bc5db8ca116c6335c66288010fc645cc18a8b6b03de192c46d470393ea171c2e78caf10022edc6508b63199a335c3f1852d062a2dac32681ef11b51bfe0b880b50e06212c4fa86ff0576158496746ff93a2212c4fa85cd0baa1bfc5cc93a317511bfe2ea89d118221bfc619867717a11c0e4fa85c7192a2d646568bab16d64da460f46ffa7461f2c0ba8be6841b4da49a940b58b9e02d466d80b50b8e17342e78caf186a2edc25487dd080634ec2fa820d15fa05b43cc420d816a173c2e38caf0bea173461a84a9176e100c3ee8b63074a335c5338799136e338ca6081b53389078e46d8b6a816b173430881e313fa0834540994d19b230dc5428bb907561c6440889ab1352268c4d78919119a338c49b92ab10d2523c26188d708021bbc651855116ca02d444a87eb199e108c1d881e9277d154620083ab062a0ce437c812d2d8d08362a881e3880a1c0c37f81710b8e17340f18a9f0bea52bc38d820d15ed2a7e38c85f5295d078e5da8c330bea078a3c3c71f1a511c0e20285cd0b8e05c437f89d50e061e1c106c3e90516202c1838b7921ce5f640cd8afd279202763d190e7060e1d1439294f9013a660c1ae90ab24ee08323c3c5c713aa1f442e687871022268c8e58a8da4da284639f8c548e0730f45de93a90fba100c4d191cb24da1cfc63a46ff8b9a171c37f82ff0e061c642fa94b88e072ed43818bf2929f4b343d2cb7927024c2a3c3c71b0e322bea37fcbab0e062fa2277d7db15ed0dae1a981b282e3171c2e786ff195e05c488e86ff0b8e32ac37f81710b8e0dac3138bab13aa65b44d48937195a2a7c33b953f08262fa21b5c6ff02e2171c2e68c6513aa30a46568bab192a0daccb68ca913561f943a3940f0baa13bc62a46ff82e21bfc88e85cf19a6201c2e685cf186a2edc66b87871942180cc50874b17ea614c58b82870f4a5f440f7982719891e9618c81750fce1f5c20083d10a5615dc0958dc5151a23523c3c3ab080214b42f7812f269624f4671892b126e1e7c3c6988d199a1f943a387a48dff05c44a78627309605c44a787870b9a1bfc6188719262e62845f846ff8e1a05c44a787870b9a1bfc98b98a117a11bfe3868171129e1e1c29f88070c22326498b91ff14222e3c5f9996d0dfe10041d589a917de569449b874706ea2bbc6a68b3f050e3a5c5f64c9982e2253cc5087878c4e1734c258d3f0c221e1c6198b99184e1eec200852d0bde0daccb68c2f13521f943a38ce312561e923c3cc99193e35042f7878699331eeccb689a9134624dc95586ef175234c420083ab098635341ba95a50d3e32645ab92cb1615350664f85ef0dde4e8c4a087c113a226b466189770e562c524a7c1712fe2253c2e68d3fa8b632747298c30929f17344cf8c650c22253c69f8c3317a219dc5cc4d3f8f0e17542f7940f1a611e1e254870d242e1e1a4a7c70d129e30cc61387bb0a5a17bc69ed5e51831253e308894f0bde34f24a7c94f1a6134f69d198fb13a134c65268c9f0dfe326a632c6030fce503c32498e1253612446729305321d1e1e5f993a517cd0aee2f785f318a505c62e785c702e232bcc4081710b8e32ac63281710b8e1cdc15d8d310f0e43545f442bb8b8e2754cb689a323960aec5ef983b177934c6cb689a3239634c42ea85fd1a7a0fe40e981c703b2348c81899bb1fc134f6cb689a3239651c463a4d31b2c229842058c0498cb05c42a849f3881617d4c95817509521e443cc4171b10205c244ac3e518c91be63eb94be82e317342e789f31a6205c461a84a9112905c60b886f9186122565fa81750bea225269dcbf5176e05d490546f997a205d437c41718e3217d40b88bf1081652bc6684d318b9a30dc2e78cdb13e61c6498b8bf693e72f7c4f985cd0b9e34ec61a8d3118622bf40b686f89a7727cc2fa89f30b9e34ec2548cd72fd6334c5db9961075610144db89b50f32338c948816d26962bf43cb83bd0f3e06d48464d3b82e249c4a558bb293e72f7c66a85cf0b9a) (ReplayFast.packedGroup 6 0x3bd430c990497d70fa40cb9572975b03640688f348dbb055c9e644e5ab1e494a16bc3e9089a4abc16b8294889b1134227c32f02fa4f22226c3e90dba4abc398880b089a32fc8ec444d81820fa414594f10b9a1b749578731101606040189865197e11349e084e50f46113a5b3c72117452d6e390891f908e656a3f1ca95123e2a8a0f1c7e303c52c3e5168cb08f971f2c6584a5f96b204b45d5499d87c2063cadd498b8e3255f4408497d80a23e2a4abc91f140d15362a6854520310d9e3a483668a9f3d141b78f1286ef0ddc3f9854e918b2cbc92d4729aab6127c2d3c49131d10ece5b383b30845117622e86ad1db10d8e24e99ec860301448ce42c7965e0502106c7432be507c62d38b5b06022fac1068cbb31e62eb41d281f1197a172c65285f531e6172c1f683bd324d08360f88363197907c61808beb0826169c5ad8729175a0e9420081f119760fb48ea8847077a32dc2e88c2b12fa315a0f8c729175a100410685a716b634cc1d2831506022fac20991d9298e2c3c3d1940d2b4a26a465b88cd03e232e44ce8cb2841b169c5ad8d330e522eb41808beb058e06041068cb5102226a42068cb8841b169c5ad8d330e522eb4200874b06022fac2098291058e1f84c0c8239041a2042394c30117d6104c2d38b5b14be0c9c959946f30964a3cc7994bd196a05b40c2818102fa17541248cbb161e32940188d330f9630ac2578e37196e2e0c4ab87291965169e1808beb0b4e63ec65e45a79972169c65d87bb06022fac16383e510c6604c63895fb1759169e1808beb31be32f4c978bad0fba0f9c190829107be05b4b8988630ba2329463894ef18550c062d38301078e262a180c5a7175a231465b830116b6297c4038cb9192e34ec58788590ba230ac3a582871d2e32cc6a68999128a17fc62b4d3b9972169c5d688c530a632da64bccb90b4e2eb44628cb706022d6cc298b0f07e234fc65d4c3b897a30ea2d3c5a7118a215c2d38cbd118a32dc1808b5b015a0d8c65d83f307e24e7cb5d45a7933e0c045ad984b1972175457c852b0fd20c7c4628cb710b220dc1f985af194a05d42d38da1127e5b144b183a1047262541278cb48aab1554421496182da3fec9c69567039229cc7ab48c59a7632f465c8d43192e1f544628d41058e20444d4893706022d6c69f831f15f21fa420a984b2ff625826a1c8c51a7632f46a082c71022268c1808b5b1a7e0c7c3f480ad0d8a3294c4583ca9a831eec65c49618baa32d44b08c569a7f32e416396dd135e21a44d192011352338c8fd4d3b918a0d8e65c82c72dba0d8c4d148c599760c045ad80ad118a32f4473c3f31559231665c87d107fe174461585cb194a31c40ba94ee8603231418b83c7058e0c0465b8cb90f7e0ebc4738d3b133e32ec94b8bac91cf32e465e898b3276354434f86a92a4e32d2180cd3b19760ccc699874d062e0b1ca9589a9134626bc466920110d2239c5d683fb074a48cc8fa944f29da0ce4180842091cf23144cf83631979231618b8333058e0ff44738cbb1a6654ac68793f11352268c47988cd2402272469f874d19720ebc1ec842108460ce4180c25d01be0c0446296ea9a7f2164473c5cb194a05d416383fd23c64ef465e88e724ba480449b89af11e254ac65d8847196e32e43df83af311a108465a82f305f210345878bad050e1054abb4d3b87fa315c2e58ca50be605d425693bd11d625042d44363a39650dc62b41af835e0d8a1e5d20102ea0ff41e591ce9a634c947674d2985f22bda49ccc270b9e30ac2e58c33185224e460c4cf5b1e62e62677c3ed199b67049064cc58b96182264ccc270fb6173c64c4c9b9686474c6194c9998565964a144c7b984e30a4296992a98cb2bdc624d9c107e130ee39b8711050222f417c8985053e10843aa842504be122c0a9850c881b10041ba421d8f761f44c8e412d881a1f743e18315074a30ec624940d26da204436c926d263e26dc4de812d119a338c43494ed067231ec8fa825d03f60874a7d97b4989310343ee89a9134626bc67191cb10d25304a5581c123e930ee1d287c32622108436c941911e5306e2f4840b00f6343c4d189b523c92f5e99891cd176307b4c2845a5a74e1692580c5f917612bee29685ef239d282661d850309fa306a08bc109022d205e18b87c319ea54b226bc73912e11326a0682f9254506c626b84c90e0d0046008899f0361142e8ff8bd7274630020d8c011036205c431185cd0b8e0bbc5ef850b15f62c040b6881713aa2822580d0c920c206e43804afb95f606748c04afb99a21f44a2d90c90afe418477291b7037248b41c894af29c2430c8d6910b0e3255ec3418c488a172fdc44189a330ee32c20d8c5c70c1e06c2160cfc705d506c60d885c705de46020d8c0110a162f7c3a285c70c920bbc28d851d0b9a06bc0ce81b116021c94b088307050e0b0413b8c6506b22bec3d2839118b6660a632c34d0bc2316c6d294c31bdd2c06177880d07ee2c0418f80ad0e8a1924177851b0a3a4e04b3f80cd218600a4013802505261144772951102760d8c04282310e3e19c438391a915f737bc727841f1c71142e0088bdf0b8e173431a86230022142c96690d715f63194b6f8fec98cb1784b79981d2a3606ca57dd2cd21ae539c9d880cd03660094b79981f063e2bea285d2cd101a06bc0ce83f7063e4b343a290d715f6))) (q (ReplayFast.packedGroup 6 0x13c3418f4309d24412518c055009e46ac7bf84e92369153602a807100de014403980751462292c51f8a452e0a554c5208a470d522b24b4d8575147616042a691a6959301545229705148201cc03a8053201a17449ae4a3190ae07c46c8970500e601d40f88d8f00aa014c564900d09ee17445184d919b1e01cc03a970500aa014c27e900d14d9363e038806f00e601d4aa985df0bb2363c6ca8d91152a36345514d95952236345504d9189fa1aa46c54d8fae0a2a3c6c68a9c9b17015402791a109da3dda6c4c5cf147207c46c3c05500a201c403a859f0aea013c2f291a514ee160452849cd85f227326c2c8371f1535f602a80530e825eca6bdc739333d1696256878d0f2e17642d24d778bb24c1a6b9c5fd27f935b685290550376464a6b4d82f1fee07040da90409ac31b04c2f4d5ba27a44e430b907e96971dbc38345a78a522d2c2d34d5187f656aa6a5c3bd0b02456498991ba980702b438487b6851b1cc4383828d1d850dd6a96837513512abe55785d7180507be31b81ee835f06bc1af4d4780aa237423b4d458e1e65c4ae098709a8753e46a0c725060e660c10282be9a7f34e43db4d3b89fa1ce4aeb46efada21bba699c3ed10b132f60ba85dd197923ae25688ea997b48543e4894133b132ee4a691f6996f4284981918891d705d41e583fd1346477ccb688eb0f164f9a65ac1d3039a3fea659d03b039a3fc25e1cf491f222f0a635d41f082d315e84690430376456a61dc1ed0bd248d25b6cb6d077a42321bec37d21112fae13182670ea52d4647289c8942f427c41b90be92ff140c4ec497381da07da462cffd036a425a44bd431289a1f9c5974565918a1594a25437d877a0df41bf834c8b7b1814421454f8e6e0ffc61d928087ab53b446698cc870b0434a1843538cde352c1a34349864a0d820d0c105027a5cdc1a9400b80160d247b080511f16379c1ea8a168017002c7aa806f243e01547b98f61031e3c8c0288f1303423bec0e683851f010d267b080551ee6014478983490342063c77d8f23039a3e0456383858c2218c43168f791efa11f42a496c8869301441e3800b1eaa01c4037807300ea3e2c8158de7066216f41e1800b1eaa01c40398d6d070a33841e242b78cb606aea2c811c832b36cca7d897e8017014c0288f130a9e2fac005819512e63bea0cac1ab1d8200d45f580551ee6008c15b8349032a120423d8f831ed6542cb968f3b0cb62d420cacbeb00a601447a28f13029225640818f23032a3d8215bc1a11ec106ae0d58f6080170084039833318ae3cec117800b056e3d82005c0730666008462b8f3b045e2fac02980510a9e3d1412c8f13029201547b9805d1d8200d46358efb2246225c7b082ab03d6036c920800b08f63e0cb848f6a98d70cccc314c5780a20cd477d8f61034206547c54beb80a23c4c02a8f730a923df429f939496a3014c7a281fb00a23c4c2a78b511df6618c19996c1114e22949a74b51866a25ce7c6912292b309641b7895892db0d84b4187a927f659723cec04b27851a36073816103ed183e076954a89cb0594b799473020a493c922855919c1133e7f9938888735da42b6975c86a715641a943d7893e2f520f5c1eb20fa06a488f42dbae6e133a0f5c1eb03ca53d40ce911e8413156c9f941eb83d644c40dd81c720724494086976712d907ae0f6879d225e25cc29f85690ade15b48948b511f3e00dc104847f009a13940f58a74841303640698ee329f23d2a0f5c9730ad215bc0f5903916a2183c71f825317d64454845826727c244cc69c8b2d0f6e021c09a868d08720f5c16d8c6b04121bd43348d0730d60ae4be2443983ca10e25f5c60f1c7e05745378d27015a43c412d970122652d4671f8bea83d71e744b9856d225215bc2b4853f0c1e38fc0db81b91e964494bb38b5103d63e7c5f5d47319c2493a0f5d12f08fe01345f581eb1b392fae897847f2d912d46170908a9557125c52d49738c1e38fc09d808712e644b4555862514b52aae3ce912f12e644b45a896f30c1e04ec0ae8f9f028201747a580d3038644941c8908b03da2aaa5a8c48508fe449c89484312a092aae88a803709ca005e968888d002e4c524b9c60f027605745a8802912e62aaa5a8c60f027601fc5a891250372070c81c93b11e952d463ce912f09120384307813b02ba4454b798f9f006e02140a0836900a213941c890f12116012c437887125a222dc43e888d16a22aae7a581b715552d467cf84e516a2009c04b809f1dc640e4b4096d7311e0a648688333045d2d46aa680308c1f043481c81b71e9604147cf80250f3a44bc066807f01d644b430c84890c1e14fcb64460f827e267c30685c70c1d1e763ce855f1552267c311860c8f3b1e7489881bb155740e44b6c1e51e7d1e763ce912529a63fcc2af9039037644c23cec1b9038e40e4b74913089cb38fc0aa8153028e053489791151fde3e7ca3981052de60e2c1bf879d099f15643db44cba7022de4a73444d96a23c3a16bc44d004e0a2c1f49573089e1cc416b8aab0b9a2fac14a92af18ae133c26592db12da08142728ca583da07c264bc61922ad31c630b8615229d1396957901d01821744227976709760a6494f8f251f3a3b7c8569077217e42342418259029e139262bc3e90b924abc22682952ae6009c96d85cd0ba20644c3284130c1621548154c2b83ca) (q (ReplayFast.packedGroup 6 0x1cb82833114921c8492484630da50cc62268121000e0494027805521f220e494c82c0800f2b5c0038a4a8583013c005807100de0154028807300ea1bc40fb8601066259b4274900f0392415a090c44d0242292c56a8125009e0fe402986f103ca1d1496682c113c60bcc951986e824304940908d8d00e601d4b828aff0caa28ec523807100aa013c028845d13f61fa4ceb92f90b3a28fc61593d88cab01c402a804f21f2180497c86f0824301cc09280752e0a2bfc09089f50ca91bc6027805527ca002c0288ef5037a13a4807465580e24be4092804f00a219540ce882a824304943938121148e11744cf89fa88bb01c4028807306d20eac09783c31ff1048609287270de2048434f970508ba1f8c565445dae0a1a7c22e899f12ae280222ec04f001601c402a807306d20f0c22e4727809e002c038805500e62a5451d899f078627fc22ec3ab08b91bc603980752e0a2bfc40387fd009e002c02a8053003a008c02884b90de22a5451d8c2715122a3c3dd84a70e324ea44d589a330f64aac13f85a90ed6072481046f1ae0a01540288699144628bc22f900f025e267c4fc4699803a008c25c970500aa014434c8a3d153a117c807812f133e280234cc7432e0a201c9d293a326fe291c56587890f8224fc39e8d630f0e2b02284caa3146649c496e88270f9e49ea226c44d1472001e092872132b6118c9b780750046115400f80710252013c005805500a60114028800701ae13a47d6900f2206465c871814501fa120c1e0c25510e5001e1e0800688c7656c0108023241a1f1c1fa85d12bfd001e011807508aa4dbc8cc800721c90f06027800b00e2015403980751afa1d045ee83c10b3611743fb91b2800f01548d1804f0016014c03980750da646e43c28006889b0494027800b07f2014c028807300ea113495389b9136a258c231869914ee1bc4561850909d24054883836f141a35f436987271599142602a805300a214244ca8a0d1afa2b32378c8650de11fde02a805300a2468c80a91070a923372378c7bb0de25ae23c2c4e90d06441a393c6a3132a13a48dc469987f24a9c4de8869136a21944db89370e7e013c005807100aa01cc22e86990e4e2b2c6be83c28e4f013c00583f900aa014c028807300ea19ec369878320420bccc1f4699809e002c1fc805500a601443e887270f7654c434f87830d320bcc2138785037a40823c2d36d15751c9e02a80531586545c9e5869f0d322b32231c3f9254e26e44b181250f0a2b4c39384630fed1c9e09295b9159a1c7c029805107460eac1d78a0d13e20c7c8bf872728ea2a5a3c2c1252b720fe495389b510ca1e1456587bb0fee0e8c1d5986f075e281c4e993bb13dd1fde38f873f2a621a7c3a2877a8f0b29dc38f83f9254e26dc49b89b912c604943dd87850e7e54c434f87268f0b04949dc83f90fb21c7cadc865b009e002c02887270d3e434c76c957b134213a40ab901532e20dbc3c290e52e6646643fb88ff146d1fde44988a52a6604c23c2d6c129fa36c2393c05500a61e0c7128f33197d1bc609292cc88bb4554274914c889b0fe45238a49291626d4432986f259a271a092c45d024a2034429845d089a1bc4038806f03ee013c41b80510b66163a378c44d024a117441b807100de07dc406885900a6007c00e804f00a2163c05d81888b2f007c00e935a824b1174226812510a621642cb883700a602ea2cbca1b10a620dc55a807100de015402781f700362922092c45d089a04942cb469b80a6013c3a282f0824b211c09245eb8fa250a22cbc45d089a17442f58a71106e07c49ae85968bd7117442b45e582da48222cbc07100de013c02881f717851536378954489d720944bc804088c71eec53f445d8c4e113622e970514da013c02a845d089a28e4038806f00e6212c03a955309d6118c5188a451ede06f431f8ab888c701c4037807308ba113442580752aa628e427581d7147217e4027805508ba113451c807100de01cc42580752aa615342738f7109d6165c18086450382118a2cbca910d522a522a6c05500a6013c6c58f410d063db2275c05500a6013c0288fe509d613b42738f0a89d701540278051201613ac784444d88ba013c028844d158e17842a68a0f033a4ac22a6c051009e178451f8071003e007403a83c70312363451d85e3309627ec097877d202618642ce8694889b11742a6844d0bce01c403781f71589113602a804f00a22a6c6c68a8b0bf21134097984b140515362f98055009e1534b4d91a48a9b153402a80510afe15d4528454d83e20154027969b234a160453b445d8a9a28e42cb8a7f08ba1794543878503e1179622e807100ea179440d8a988bcb117451c85e51b0e2a2a2f2ca3508bb15342cb8a7f147212b402a8053009e01442f28a51060215fc3228a87137e29dc2f887bb0fa25dec2268ab9136e26d48668147036a24dc94887fb0fee16b434f85310d36106c536845d148a256488045e58b2e28e402a804f00a217ac2268a870be212b402a804f00a249e429689b5252216b439381c90c8a3dea2cbc07100ea165c1808a590b8e167a2cbc59703e2171c52c4597947218440388055009e014403a8a8714b229442cb85e50b9246942268a290a924eaa51ac07100ea206e2cf83008a9b173c6c4854d108e2adc52585e7146a206c8ba4a3589ee174451a4a4580a6) (ReplayFast.packedGroup 6 0x305a287c0071f351426003997a852f001c14b44e9800e3d3a231c0071ab911760038eb8889b001c7564351800e0d421e1c0071d2d0f060038e948777001c7474363800e1c221abc0071d190cc60038de08623001c9694301800e397a173c00710690b060038e4c8567001c72442ab800e391a0d2c007131d06260038abe8253001c71b4125800e3872090c007248500c600380308117001c045411f8fce104c05d92988133181c00383e51bc101d6a2b972e80e731c464b915080e301c48c78619231501c630a835680df406c7f086192029015627e89a480a736142c7405183aa3f2a027c1c11e59008e3a18706803f1cdc7dc401d89722cc2003c01d14a2008c00f8007009e0144029811f009e001c011801f00aa01442ba86430bc1014e320862f06010076011801f000e013c0288053003e013c02885e1003a28e42fb8023000e190c323805500a246ecba891ac80a718bc08f4023803e01c4003958b009e01442f0801d0046172ca5d4045862e1f442c44023803e0074410804f00a22b1ca33401f803e16cc00f801d1042001c312860a803f05b400e819100461014028804f003a001c27a805500a615d402287db0bf6007c81588270c7626ecb218a9a80a70074003863500a617d42f48a9a80a715fc00e800709ea014c30d894723961b94a458aa280a7001c31a81f0808b007400384f5151217d43728947008a4aa45454045800e013c02880338c7640aa011c00700de01d42e380218b92148200fc7db131900765439705003a001c038804f00a201cc03a8023004218bc32386410daa612c00f40218042008e42580070ee61de4038806f00a6013c0288073004607dc1738837082a007e1e1801e804701c41b1401f8d4a29da00ec045150e00cc01185cf00e2007c00e805100e60494090899f077602642e38a0d143627c455383a52fe2062454b8175025e3f0204cc023133e02645058a192fe22a442a18cd08133173c011812502420fdc00384f5133e01cc03883bb335e0264029804f1f650266b82805105e60acc155809902522a3c4f783a5025e3fe2094d70500e61cd4b5a8f010f721f048ee8ac082430fbc4cf806f00e60c440948acf02422772094c06f00e60c440948a0b1432275c9ab925d135e61bc6684129939a07aa092c023133e5fc4092884300aa01448b88fff22fa15245284125803e00740288a0b14322a44092812f03122a840ba8fc2824b013c028860131fd02665058a0713ce1cd479b40238b8e02640038517100e007c00e8023097206246928053009e104c1734099800e013c02880990c7a178204cc0070c62026208fc6311f150266027897c808b01145434021800e01bc03a8526801705244ac400780e201bc092800b0252001c08f8a4a800f28e4092800b0252001c02780550c1643e2003c5c9000e29c4010812914564d744ec4021825204940038a71034a0084387873700e201bc02a805300e601d451f8503220e468c16082f30eaa25e48e595ef13f6026486192dd14810b0639b8053009e48a41738a4107f24a74341957e804304940948020834b04a4092800714e201bc039831103d60be401089c68253001c0058a7102522a1c2e38a590e1a4a5451c41298b9e29fa090c2f903d5047e0fb86f08017001c092800b008b00cc038806f009e01440fb902b0b2e3e2a010cac70de1002e005804500660b02005c01f003a00840118a4300165fc4421400bae0a29040118021003a007c5218a470d5201cc03a86d500aa014c02780510016408408f81d71476180c8df411f80aa014c02891af22121524810404580aa013c87c4033882606949918b82800f0494003844d024200cc02293452efe1fa41988a3b148e27ec2a18a0e808b292c0d2932317460ffc5074033824a001c226812100665dfc952845d02524d143f4874d00e201540298045009e01440059007231a43f48c380d708fa0f042878fab124600dc07e814511161e74438811f232a096419992612291117603880750c0228ec5238a3f0b3a16048c8412989764a942ea977f0d3228ea019c44d14961134003874d024a0154011804f00a201d40059007231a461c23e80331f560f0425d812908a24612019c0330666001c092918d00aa461c23e804f0016035c02990fd00a2401c090844d0e9a011401b81d7028a36cc8c9888d122245b496881c90a1e465412b905509761c640f594af0ebe16cc2844033800e04948c68055230e11f4027800b01ae014c87e8051200e0484226874d008a008403980332b72618c7d58037028a117428791c71242095c12a887b03d64384bab822f055a3bb222ec055230e0144803847d009e002c06b81d723261d3422e89230392144482a8dc70b662a7496389ec88bb0144803888b2a3d0f0606b850f124221ec0e4975720aa064c7764033a6de438402990fd04aa01548c3804f00160144803803330c63eaa094c4bf035a3bb2019c47d01ae00ca090c44d000e0494038805500a6011400f804f00a2002c524872132b6118c094936f0242401c8c690fd230e3eac87080d708fa03f40a283c0824329240908721034a2e8c50783ff14951136003812500aa013c028800b089a0754ccb900e889b4634274918686630a4434d41218e42118c03980752e0a1b4c9244007824a001c02a804f0baa43e451c4007824a01cc03a844d0242)))) (q (q (ReplayFast.packedGroup 6 0x23e403d81f107a232bc00092a130dd01ee2558cb1077632ac1e88caf03fe01ec58641ff895632c41dd83d103fe32ba255c3bb19560dec5f484ab1346472c1ff9471195912ae1e88caf077632ac0fe837b17d21cdca968b5911c623e21ddc4ab19620f4465783bb161a1c6c1bd8be9195a275440889a307fe472c2c144ab87a2154465743bb87a232bc1dd855119610eee1e88caf06f634bc1dd8b5907de07f21e8ccad03fa0fd458683f316b20dec5f489c5089507fe406828719561c34656881b2dba2eac4d489a3135e338c90088690ab501ee656837b17d207fcc298c951756180cc25400186f62fa49198bab03fe3254406807b1962201c0f683fd08460e8c20a8001309507f66568585196207f40f8911d17560dec5f48677095507f62c28cb106f62fa430881ed07fa07f4cd383d1161a271444d8b5917562be4c2584150ad2423c4b0819120890f462c28cb10c2207b440383d121ce2de426981a70ba6211c9eb899f16d90f462c28cb103da1d2c65587fd228a187c4a6894b1292254c48e894519c623944328869183e32bca4d84a50ab62eac1e8875718aa0bcc39c84f11a15156e1bd987d17d107f62c28cb103da0dec5f481fd0fce156c30e86210baa612c5d594a3195e582c3fe8caa8ab7161465881fd06f62fa430883fd03da25244728865183e32bc3cf87930fa61f5c4e48ca917562c34c25831d082a430c2e88a090ab632da3cfc37b17d225244328c1f195e254c434894b126e1614658874b100e47445ac80ad155a32acaea8ca70d7e2c34143943d304d1afe1fe8bb083fb0dec5f4861103da1d2c4038c9503fe1f542f19407195e252c4a4892b126e23948e98b59015a2ab465595d503fa329c3c689c9161a0f0e14383c28b0b0dec5f483ff0b0626d44328c1f195e173c2c281f08b071f44546455193ea32540ff8cac879321340f8437b879232b41bd8caf0aa207c42c18cb10b0b174441a4583879232b42a881f103da604c5d583ab0802104cc7d928d077a0644840455187920dec255c5cf195d112e2e781f087930fb41f283e9195e2d6458687c30e360f24a37840f030205f49598ca926be32c43f4928f0492503401889ad10ce22640b784af095607c21e4c3ed195e0f945ac83e9161a2eac65687c303fe61bc4d489af119a338c49b886909864adc24683a50f8663642a8437bb0262eac1d5840106f6297c1de98db19610deec098bab08021f5c1d5829103fe32543dd896531f632c41e48ca71a9e32ac1008b0d14f23152100c745064202b4c09829110161c9437f830721ce5f5ca0982b329f21edcaa182ea83ff1eec5298a570a7e1f542258cb110e207fc5d58d2f0756100c2e18a5f257604bca2f8321136e26ec2c18585283e338c4958937113e05b41bd879f09861afc12d82010f2e07a44308553114a55ba0ffccb10a7e07fa438c44b196214fc0ff85fb175634bc52f95a707c61c6c586444b90e214fc0ff8cb1082a112c29f81ff19621d0c3f491c102de181a438c89517560eac2a1840117d22eac097853f082634c45d5812f0a7e201c42581f1334e165443885e3231e450c80180ad105e342244accab089622545d5854317d1112e3dd880d19560f4453e8cb1133e112c1438c55240e2c3244cc291103522563dd8bab07561004ad28b0d082660b41de83e92269222e3dd998b12be2194cb6487bb22a474a438d9a7077a450a41acc2903da226462a446b862e0ffcaae895a80f71844235807b17d111ae1f2981318762eaa0fec1f1192a669c3ea85e303fa1a7c35483d1195263a45d5845b08d5206e225899e8ffb13f462a444b995e32ac4288859309610543018c9518aa1ce465683d113aa65b445a89ab05e6258cabb91ef19510f4634f86a92a4e32a21ddc40507762c3422591e6877710143e18cad0fa2631c6868be883ff325495d89b510ca07fc1dd87c310221c642e68c2887772d6464a92bb136a21940ff84050ffa329c1dd8cad30de087458698cb195507fe406807b17d207fcc628b5883ff20343e181ff10210eee2e18ca910420eec5ac87c30b9a0f421ddc405253a26d44328cad30de0eea3fec40526da112e4d191cb335631521e4c405101a297c2258be907920eea225ca5f17561f74202872b161a28444ea9912879332bc1e388e30e6e1cec6558ca9319e34ba1ddcb0d07de4b2ca1683bb308a1a7c2258c290e3233b4b1a8cab05e60c0c93a8da10fba2eaa0ffccaf0e362c340ff89a3239607c403d85e92f4e2fa496e8de283ff32bc0ff936d194e0eeca308b5883ff1ff4657407b995e07c42058c1b0bd22d6403d81ff1346329c8f289b511ca0f2458683bb0ffb533461441ff80f607fa3fdc3ab14c91b1e3a086c7048e51b23fbc9d132d91f8e770907b01b63b723e0c15f0c351ebe5978b2c8f3b0f9c90687898c7e18dc0b8478782522ca23c2c52b260d001e0038c02851b001c14641ef800e07ba16bc00705ad1d7e00388948d97001c3654171800e05c205ac0070169004600380108eb3001c46e4727800e2952384c00716a902f600380bc8de3001c7b246e5800e65a2369c00728411a960038fcc8607001c181469b800e592a34cc0072295195600387588c83001c9b34625800e1eba30dc0071bf1003e003800e8bef001c4ef459d800e366a2cbc0071fbd149e0038fb0844f001c1134511800e) (q (ReplayFast.packedGroup 6 0xe9e2e5812a8677211c4cf41ff90c604ae09595870256047c6138001008a30bc64c8c35228e26dc1f2893730262e640ff8c328257047c5e8812b18f630da095c0ad186204ac4738c348257047c6138c310256212c4cf832d97320b062a18c32825720342e9411f823e30c4619812b17a2000c61b89f516b60ff40f88c35046e2e6457c8471309614ac00085d5239e268c60f42378f761fea095c045185e30cc08f8c3131f630dc39d812b25be30d4c628b992b9a313c0ffc7bb0e761f4c20183ab2406644c9e5869f15ee4b2c616412b986630c408f98fb186e0114617873b05220c8440587d303e204ac3f78b9908060eacae689b7136a24dc43293cb185a0cec38f8af7174661bc2528c3507ce0f7c0b685b90bd21e64000412b83e230cc08f98fb186e0114617873b064202b45b886c50a6e14d40008823136e24dc1488045185e30c41f28965302606045cc850907564f2c616411f808a30bc6188b43025630dc3f381ff17a24a642bd811f108e17543028c19186630d400091db095a307c61689a30e3e25bc9559455298d07fe0958c37186227d40f88b43008a08dc1608847186607fc61a42c1860e1c944fa8745133e484a11bcc3113ea07c457b89c5186504ae5a18045185e14fc20287d9144a289c61987bf075e4a744db89bd126e21a4cb883b30846108435681ed03d2213a022cc3102560b0461b800317a24acc1608c3700062f4414880450d8e30cc3f58b430e822e641de812d186a659c5b38237060e0fac94294531a860cb211bcc2d168604b461a83af15ee08dc10c8c3b07924362160c04513ea07c45a18c3305822bdc2048c2d074e0f345cc43a7875e270c46698e4858301144fa81f116860b04ca08001183212b41fa8aad11da1e8cc768bd0858330cc61a82c1185a4db44d4831d081a2e62160cc350e4a30cc4fa81f1075e1efc360996b2e3e306433a82110582000460f89a91346233495583370f2e35da160cc33075e27d40f887eb0c0a07f42bd8bd0808b2d0c6198c27008a30dc3f282c1074e30b4cb38c3508ba212c0f891d31326219460f445d8d8258421d3c045186e1f942558b4318662e641d3864b184e1efc22e83bd09a607c4275c59528ba4562269d9d7015302a400044ab8582011418e8c3688bb211c4258c3510f607c2160c045186e2d0c57b82c1081230b41e6cc3325660f342898bd088131b0438f8d6131d25804c1e42c195ee011461b87e5184e2d0c5cc8c3316d6235443288cb30de270c61a9967185901166198c27193230d41608af7008a61ba160cb43193230d46138cfd17a21d0437f84a505820c9c2fd92bb136a4a449ba93c92bee0002160cb43193230d40968b98825730c40958c3505821024205cc99186d10260958b5b18690b060958c350e420b0448f8c3685831fac0958c35015a000c2028bd106422dc41f392df0d8a14ac22e81f10bca0002095c2c117a204ac17fc003186d04ae1608bd1015a04ac3f58d55185a27d417f831f173219dc61942ff83e23074362852b000205d49b685dd2b5d0b06056812b0fd63554616871318661eec1908b710d8a14ac00082c1186e27d40f885dd1a790b063f580ad06421b140008b710a560b043e885f512ca52540b683f9104e26d494894090b5904ae6198c2702560bfc61b800317a24aec4da886530de500217fc0ad0fca04acceb81f128ba16544048c270bc60bfc57c85392aad0bfe6138b99058e04bc200900325ca405a095cc19184e00044068c3302560bfc61b884b0ba50bfe25685ef0faa65244da929110ca57d40b6817530de13bc5e8412b8002309c61987bb0256285461b412b933e4bfc25685ef0a5a30cc3ea87bb1732104c5e8817530b257d2022c9a323964aea020c73709d5000e1e3882105fe04ac001869f06f604ac0018c330d461aa461680451861000e61987d107fe24dccb88b43000630cc3e88821186249bc53e89b9186a25140208c64879b1a7c351837baa4e30ba095cc330fa20ffc4db926d0e7e3062001c821078e0bfc5138a250e9a01146168c3308122d0c18f87bd0fa212ac1ff89370ff20e8c0958c3500060dec6b2840b30da20242388127191904ae6198045185a1ef43e889370ff20e8c49583ff10420f1c17f8a27144a1d342048b4309a61e5c18f8805079a30bc9ef90c330da116c2b5812b184e17ec2a943cd986601146168a27144a1d342048b4310420f1c17f83ff253a26d44728c9908e20f3400044d38f7a1f443ff85890dd61b8c61a852b100a33849ef87ef185e309c39d86a30a8110263de87d107fe0c5c20444ab808a30b43a683ff144a289c3dc80ad16860c5c61987d108130ebca9c92e72c925714235815511e2264410b842132e2037c35a88ba808b0ffc20487b9015a1f1c5a18c35008a30ca204c3c710421024617840b1aa91026255800107fe4a744da88e510ca1024a5b8c3489570ffc1e38821095626d427884d3186913c61ff83c710421a1c94e8c2f081635543dc80ad168630cc18b87d10dc512ae43285cb110630d2204c821078e12ac61783ff253a26d42e7840903e1134e255929d185d12aecb3840b8fda0bfa204c8e52522172c000992b0f2e102ca3243bb95d2102458a437ba3c6000603d81f107a232bc1bd8be900022d6465681ff875e07f60f683fd0846343c479400187a232bc0fe8cad13aa) (ReplayFast.packedGroup 6 0x1844423991b013a0224040830d0a425ef204ec351013a09244238611100a0ae41be83070f4a5ef21bed91b108e0fd43978805050e526c18382bf2f7a132c0bf8d4133064ed41198381074d0ae61a883f521cd0a26a7590532f79092604e83510c220fd4397837d108e1dd41248595288e5ec40af81650fde36840b5828905720ecc0d9428985120ca4c4b82be857302e406085950fde515c4028301057200b41c587a30b960e74b8f846d086e58e47c48678873b182c2be438b87ea1cbc40287b7073a1f1c6c1924b2b66549421e42b986021fbc40284e90a220e743e3924b218658e2124c35106fa027415c824886f30c7c05696f3191a0e2c1b042b98eea1cbc18f83f5282636842e580ad0ee6211c40283a707920d948738611017e02e40d382b9079a2d1c1808378879b4dec98543c9835a54a21d3d683035a439a124c351013a0df442387730eea0f241d3824887670fd40cd90e6849318441fa8249076618442e583798c123e1a124c3f50fde0f3404486c9092a0de42bc80b90f6a0c04124839c879b172c30587ef0aea15dc2e887b5073a0f3492543a78ee6211c30883f51506172c1d343eb89721c1a1e6cd2b0fde643a1e4c5cb06a20df43ba809d0c220f2481a8657293d0f261be83510ee6211c30883f5074f182c7c3407380e6421c842861321110df61a8837d093e4b321bec611060e0df42e8852130010df61f883f501020c3c05f90ea813b0e9c410835107920df42e583f5060e1d14a4d9525050e027446b43c987ea439c1838745082e53e4a4f43a78b960d441fa83a7108e4f5c1de830721ce069c9c443a78c220fd41d3994d0e560ef459e860b1f6e07b484483b3834e439a1d3d94d06fa0fd43a2830721ce5f641ae94f933050df6190830711ad0dee3f78ce086a3172c00083f506a22fc414585dd0c22201441d837b0322069cbed83df174a2d7c3d4832729d6407468a8bb30e120e94c2d8c9c86f70fd41a88bf110761774308949305160decbed83df16be0c9c5d983a506f90dee2e88003095217740b685a92556251c8fb8c5c86a331742e88003048a0cb68fe91f685ff478466842c197e607fe1d78b3e8257174400140c7af9a63cc5da400383fe26dc49b812b1732000c0638c35015201143a68c331a9a33bc6164003815230dc0018bd083ff01140548c370e6e57345cc812b83c604ac5e841e381520bfa095c0c731e630d2063c045015230dc39b870d00062f440638b432a5a1f0c4d589a3128a472cae68b990522103cbe3935f185d031e0548c3700062f4406398c51731031e0548c3700062f4402295ef136a21943ee83210e1a0f94619966f30de04aa054c0a9018e2d0a054cc330152078c4248c350f76011408f8c270faa54b41d789a919c624dc5b59971311a2e6434f837a818f30cc05481e3109230d408f8c27018e10545cc85430659031e05481e3109230d4619811f184e01140638b99063e30644458d6b185d031e61980a903c6212461a87bb023e309c02283ab0802150cad280c717a1078e08f80a9008a1d3449c88588153011408f88430e9a078c16080a903e251740f690c525165d6454194eb243e50fc18f81eb06a2020c77840a98582078c02281ff01521f943a3940f2b6a30642ea8001133e0ef41f88c3511d60cb62098bd08583078c0228c33023e210c16081f128ba45641d78b4307de45f2160cc33133e2e641d58045023e309c421874d173204bc7fc944d02e102a66178c33023e309c054804483ff30cc08f8c27008a4bfc61780a9983202a44458c3483c70114619874d15ee34a40f5899f17324f6c1d595ad17a2104c200914882df0ff40f686bf099223cc3c68b50823f047c0f8816f186a2124bf8416f98660114386811f03e2180c0b78bd12dba26a44d189af3096338c900886930fa2e620b7c11f314207c2095cc2d0e562bda08fc0450c221d340f68c190a3e13f42f3811f025605bc85d8a1707fa100467a8bd082df01143a6851f02de64dc20a98f300022f441fe8175209e063c8b1416faeb230cc022874d173250fc20083ab228258dc8a8412b986618444cf90bf17325d641d5943f22a9047e3088c350ba630642f3804509fa18443a6851f0e9607b43f395df0a661814c9b841317322f443f88b4322ea149c91240a99866011461786a910861d3460c8fd90b8a07c428f84fd28ba46ca022c11f015230d4205811f184e05bc000852d100202a461a812b16860114617864d18620cec5cc8c33062a1efc0f1416f815230d40958b43023e30c40b78c370b8a211c19d81f117320e941de84ea82df02a461a811f193102a60958b43023e309c0b78b9901522bdc5b58c332d5a2352054cc310e8a047c613812b168605bc5cc80a905822f444048045185e0a1c5bc8c19094a1cf45b5812d0bf2236461b841309e502a60958b4302de2e643e1811f184e0114617864d015105be0958b430f860114617811f184e1f7c0b78c370e76000c5e88327081e648400085ed281652f4ab6416f82562d0c3e1811f184e30c43a28045185e1fa4c25841502de17540f88c33193626644c9886530de204457b86d90dbe0a1c2798c1882570114617811f184e1f7c618812b101207fc5e883a7186a000c61b832d063e1fa457c984b082a14ac2dd85d518322de461996d52df90cb60ff8bd1074e30d408f832d184d))) (q (ReplayFast.packedGroup 6 0x454203ac10917ea02e44238bf100ea17540d68aef04522f6203ac74d00f602e403a885882132fcc8eb89ad10ce01ec08442958a064aa4bdd8948849f14cc0c18006848f4fb48eb41ad83e201ee05c8849035a612c300860317e62fd45f3807b2c522f620d6c0b9109606b45f98bed171e2fc46a68999128a17fc5ec41ad8172212c424874b100e2fcc5c78bf517e21eec1d584012b4a2bbc1e18b3f0fee0dd44d4992517dd04663148623016904260f891f717b102e65f980b9021206b408c899f048e171c5ca83ab0a7e302cbac94450b0250fc8ac4247972a04bc29f82471816180405a940f28962fbc5f196211601091e29f858103da4314a258fe0835b042429f85cb0b9e181c5f981090a7e267c2e7859503e2160485b8d4b23764b2455740b9817204244068119035a2f844cf8b930a7e1d2cada86010fca04bc2fc8473203e46b42cc8d46835b02e40848be1133e2e4c29f84bb197213dc09781ed261e4ffcac5813f1fc102e64068bd90232042405c81ad03e214fc4cf874b2b6a18043f28bef08be46b423a96212aa2558494141ad8bf2042205cc7bb0b0202e208cc119180a042460a85ef0a7e12ec285411997ea000408487bb1ca504265f393af0baa046408481ad17ea020c96481f115de2f645f8822983da34ea0d6c1ad133e0ef42b0913e835b04640f8874b17ce1f9c41f83f9275e1754084899f17ea0fcc2b08bd903da13dc21198e30c3d04260848119afe22f9a084c109197230046ab93af180a2f842ea97bb264104264cf874b02121f9c9d7883f0baa0fe40f891d7135e21a44d68867135224dc3dd84bb23ee07b45c6861f0756130c27a866b2fd2109a084c7bb133e2e445fd91d7135224dc816948e817f635c4c040b98bbe4e1204ed26314cd020e08c872f0b9e02743a6807510ae656a03ac11907ea01d43d480830452566c1b281ad24ad020e08c872f07ea020c03a87e90212173c0f8809d0ba21f9c49c85030b2a656c41688310f521d341d8822d0d9a0a1ca4d82e9304a0c148e180b906c25584294964d22ed02e609383030a3e128a03ac74b07ea020c04e874d100a04642e8872f00ea0424a4e86cd0b9e172c67082870e0e10eca4e96db1b421d3428f80bf097202e4161984b060615542b384a28213487414382bf215658bc1d840bf99c20a1c6964075823220141238ce107ea368418f8083013a1d34397807502121b342e885cf0a3e02fccad824f052a0aa485d8c7d23690aa641b96c507410a562e585cf233e07c2127cda125f25282123c72f07ea02743a68119010601d42e885cf0a3e02fc0f880ad0b965054cad95bf28a6091cb1b82d50636093c80e92f9288e021cc87829520b6404c0e48f74852b179cb4c9011039a4162127c74d0a3e06cca398f1c848f514c18286fb0e0a4dec1784109815a4b2c11691dd04f60af205fc5cf03e217441b1809c80eb02743a6807505525e24a7c960e80eb04640d680b9017e02ac04185cf07ea07c42e8809d0e9a0d9434c810b0f6a0c7cab080750f564b2c08482f31d7e0d643a5949b094a10dc2bc89390e1e140c262891b130659343ab41098e5e0fd4ba1408387ea04642e8809d0e9a1f943a3808330be1a74b8f8495285a5f3cbd499db2fd9020e04187470fca1cbc08c85cf07ea07c42e585d1013a1d34402828707864f74127824b052a1ca41688351058a091c0848025014a0d1c80e8f6306c7140c0014347aa7e1f940d983470a7a15a42c74109815a00c46c994eb0211091e3a685cf0ba21ca417982472a7e17543f280ad100a00b421d8437068e2d244b693eb0d3e1284c358363188a15e21b1c5cf03e224e428192b51306219c83a861e86a302e40d697890d32042c21b956127d50a569ee828701061cbc1fa94a1057e5cd448240838e8e1f9439781190b9e0fd405685cb282a656c2e8809d0e9a2014b1b828707864f7420a8c090106092c16782e1294202fc05c81a70b4e0a54c74843706c6001c63685e0852b173c0f885d10e9a5b849f484a130d6558494d89390a064462041c7470fca617c041869c84d30e048f841198e5e0df41a883b30e8e2af433d83f531ea0ef42e781f105ae0a2c22785cb013a1d3440283c90baa0ea40b681810322066c0cb8ba5058a0bcc39482730422104ca5e82952a3a00c496d86072dc610cc9da842b1ba23b1434f86c3060a08e47698143079a3d4408c893f074e2824b1e4119928a09a43ab811903da420a1e6c3bd166a13f4b1e43c986fa0d441fa92b087670df41a883f505161cbc1e483b305890f261be835107ea63b41be835131ea487414583f50e5e20143d187b5103e0f244b5819b174a1d2c97543c987ea0d44946837c8767066c94643a78b5212a400143518b9e02743a68857013a0df41a8873705ae0fd44028c3925c207c40cd83f9174a0bcc99889b9128a6674001439d90d616a21a8c39d06a20df416b809d16ca30dc5dc8cc719b21f5c3588d4518c50e76c79837d86fa0e2e2e5800086fb02741fa872f0896174400184a90a060e2c39c837d19750e2e5ec82458a06177495491fd0489042608481130365020e041986b2bd6125418182be86fb251448c870f098a1d5405582f329410d4604e874d07ea333204ec5cf01390c36a2885ac813b07c41a8874501390ae6180837a84934ffcac5409d84920d44b08824906a2) (q (ReplayFast.packedGroup 6 0x5346bc81531c82055473481431a42068202cc059045239040a781491af251cc6cb4229834635e40a28d9702a239a402c8d21045202b42b2422980b20ef202fc6510c96017a02cc0591cd205440d18d7880bf0ccc1a7828480b30da402f805900ce1944327864d0452365c0a28d790586384c11f88b303160afa161c2291b2e052472081451af20e0472b818b039636e215fcdb90206217404882a9833e34d214dc18b1b710a1610f8dfc84530da402f805900ce1944327864d0452356414280fb021a04146dc8d79012a053c42e8e4111660e1c11f8e12850b0da4034806702863484328864f0c9a57a4a8a92450a7e15647308ce108ca244c45b823f050908a6034806702863484327864d01ce5d04af49515248a14fc2ac8e6119c2119448988b704520a1670983871c82493c0a78d7884531944326823c8433340c28f84db0de5085e7b38215842a07440e68f06842b3c6c0eb8fc4813b0274c3741df96e2338420b41dd880a2f5a0d6c7352b8505f6446800d16a505e629d8030815735ec055897882ef65c49ea91d681830304cc8835d060e0a1cca940ab900212b426b40a991e21afa03bc65b0b4201dc0548bf716ca1c4c18b87c502ea508a054cb65015202ac0bb8bb90b42007c66d8b1904321f141ea41778b42007c0958cd502ee1a849598cce82ef336c58c82190f8a196cbf3890913525ae2095cc41095e0a44a378745081e12cc0be994b006102ae16b80a9800605dc5fb8b65025602a419387c51a6e168400f8cdb0db61f2a054c00302ee2fdc09580a916ca2ee418a85a1003e336c38a84a9150a1f141d28e8525aa26ac4d489a3135e246446692ab10d20cdcb0c82030422085c26384c1091603740558cd50e9e66f421440ab81560a2c392933c82ef30dc0bb89a30cb6262c0ee4177815206b432f8b65042a197401c812b0532196c9558c3709522a140ef81dd13165b349a589ab02ee05e4297829a83bf2a145b280a9025606b461b92010cbe085432e8039062e0a643e2865b0c96200411481df10ee14bc29885a303ba12a418b898b079e26ac142829b9232217c26084c710fa037405841df950a12a495585a10f2201dc4c585ab135605dc0bc89190982131c24580dd03be5a02114ca8516ca02a409581ad186e12a4955865f042a197401c831705321f1432d864b10021684296807710ee262c2a585ab135610bc0bb81791232217c26084c710fa0374b4041df90fa23ec42f842f09ce1a0423341ad986e077c95581ad05060a1437686e116ca0c5c3e2865b150a2a040ee898b135626a499c88cd0cca0cf419b8441029e0054101c10101fe16aa00ac0152d0d07762d08076835b196c2d08003035a268c0ee41ad835a000c38a84a915022a14298852f16ca0c5c05487c50cb6192c40085a1240225c403b949910220f3c4d48179119a370c19e8267029e047444388a510b621d433f836d048106b65b283170f8a192c40081df035a21da0efc65b0b42268c61b81dd931601da0d6cc370f9e02a432d864b10021684254871512e219f40d6807780ee336a0d6c7151002192c25489710e662d94955831701521a7c3e2865b131616ac80489ab135205dc0bc9339119a199419e8337150a333c220814f023a1a5c44382390406216a095c65b119e02a434f8b650f8a168458c801f19b608648f389a9119a53b44aa8bb8815302a461b41098bde673a063c23b116e284a054c0a916ca168432d807719b61c2c3e2996d13562514c388c6281532d943e280030e2a02a466d88c3102226ac99c97e7042220444d18cd51632168458783e9060e5f62054c65b0b4201de00f8083119d007e03b83d1003e031c96f81f10bba02a2063c3d100ee007c96f81f107ce02b455680c70bba07b466c8943255622844348947266e187ca6f84f50212228c5dc816d07561004c2181df05e6031414883e7015a2ab445192df0e4220143a282eb014a065cbde85871b3e36048a9830116910426c978076818f01dc00f92df03e20f440638941080a2572063c3d100ee17d4054c5d1074e05b4451401f803e01dc05498df19a902a600f8cd100ee0c841f383d110425ddc3e88a67021231244da8cc116264a4438b8d751a2233242e8800309520a444b2816d0b5a0c3429587eb16e101de03b83d107da173c0f89813077a15842ee992680ef007c1f68077108e4a2203bcb5f07da33441d7841330260ef4c4c8bb2803f020c00f80c7015207c200fc0770e9a007c6778b11198e2d74be698f3175d007e03b83d10e9a04245888cc70256330c3e882f90e22112c2ed8503003d04261f3879d10ae483203bc0770895031e4248c1280ef01dc308865b0e9a02a466c8b1910ae354c17c81eb16ca1b3c1f38321325e337cc118197204606ba054c3d101520fb4254850325624a342ea816d073902a63a580a90e5a0fb431298ec80ef0f4403b8737018e208c35889b9128a568c095407787a2031c3de80770255031e58a812b018e0f9c2fa82f90e16604cbf5801f09f2317a063c0c716c101de2fa92270d621c2c325873732c207745e39597137212140ab9339128a245c2c586630ea201dc5f589330a0e0a6c4e596bc817315dc3da917e80eb042403a8bf480f717742f38bda80eb01d40d685e717b101d605c884700f612ec28f866b00ea612c0d68bf3171e07b41d590bb3342) (ReplayFast.packedGroup 6 0x162a079c05f00ce348423f8e6129aa10c47368667038a05fc5b48d5881df15fc02f849701de35e429f8d21126a22bc46382291ce60d5c3bb813301e601ac23f821f1cc237f4218868b2dca5bbc0d840f383ca08fa077c53f01ee01640ac86e506ae022c7698e411ce6094c1398e131bfa052473487f5091a237c114405f9cca044472080f31bb603bc73484890c32017c29f81a11bb639947348619091208fe7348ddb00ce0164327864d0b1624bc48584651cc2106ca6a8e571cda0b540e28d58834314fc734810d020a04f66dc96c91af1017e0798ddb00be356409e810d036e36e209ec0670281017e0798ddb0222390416a805e81df03cc6ed81111c8239940af849901de39ccb1f8d590b36157c0d040ef82be038403380590ca2193c133848b047e37f4139808b270603bc6ac8d35008e00d4ab5808f057e216c07d813c847f099c0338039057e3efcb208db91af202be057821e81e70444720806701e639a424c800f05560b0c7398ee904e6384c6fe944b029300e4326864b02920afc440891281e703cc0ad81111c823994328864d047e3b4c0458e1304a609ec73982292a42259a11fc48902b6019c327864d0936123c7398e6104525c844b3411180ce3a42074caa91cd9019e0888e1304e205741c18e5704863974033825304b6095c7398e29062203cc0748ddb03863562033c2551af200dc1218e5d04e20444709804b00ce39a41b480590ca2193411f88a5116e0a1413a82a31c520b1473284892ad621bc69a80d729f23562162c49701ee0d62151c271050a09d41b486510c9a0444709823f114a09546bc8037048639741c18e570096019c73480592f46399424b8e93083a376a142c3690ca219340888e13047e22cc45482431cba09c40ae80671cd2192c6fe90e905320a14244848d1cca39cc1ab827d1c5222fc14e8d34850b0da4328864d0222384c11f88b31152192c6fe90e904e20dfc12a83651172249c45b8d79006e090c72e815d0096016443780cf0c8239cc35d82fb319238a212ac2710222384c1b486510c9a192c082924f2ad20ccc6fe82552a01090e0338e69090a044470983690ca219341138907116e090a138c1111c26019c73483690ca219347208259047e22cc458827104da3972138ce410222384c12c83690ca2193411f88b3115209c46bc821f1bfa5a0c0338e691172249c1148e73093619bcb84802f08a9087e328864b066a087a138c0671cd239041b486510c9a04447098259047e22e449382291ce634841388e5d249e126c8f8835304ee19bcb9c427186d2194432681111c2608fc45988b100ce39a4136c64f0c96093624284468453193432587f504ce123435e41118722395c1c38e41071e019c734836900b2193432581111ce61fd4133848d0d7a25a449388c7116223841da841b08320ccc6ed8e29249e056c079826d1af2022c19a8dfd240a0ab469a82271cba123c24b8e611cca013450942278c9e192c22341118722395c1c38e41058a044409b813506ae3994113856b0a6a398411480d701ba356422b8d34844f019c7348111026a0d5c73284890a7e089c13883911cae0e1c7208395071e3484328864f0c9a192c1bd87b7249e34e46bc8dfd066a087c453890b08ca398420d8e0b01e6376a088c2270722395c1c38e41072a0e3c0338e691a42194432581110f6e338469c924f1bfa35e419a821f115a223420d8ddb1abe5e546dc4111872a0e3c69087a1022209341148e61092a3522126c3951a42093473280e1189a376a126c271093e3a4c6ed80d305a23562114c0671cd211fc0268227070e390402c8d210ca2192c1148e5d188e47c46fe924f007235e443683352b3108a60338e6908fe013402c864f0c9600ec03688ef088d089e13883871c820e541c8838f1a4208a412f82630f4204446fe8e29040a0b4c142824d225608c4334937914c61c1c1139386850b1e840338e6900b2348432785690ae204d47368e6106ae1184732424d8546118c29e406782be019c1268e13070e390411482670ab25c9c739424d80ce348412c825504b60a147208dfd1ce61fbc2ac856306fe1284126428584b2096c72097291ce506860e28e6c80cf0bc40d083690ca219341428e13047e2294459804b00ce35e401b864f2dbe36e407f885d012234d46ed8d79006e057c02c981d005a5a8c72e97a11cca0384241886085e306841b486510c9a0a14709823f117223f4033864f0a7e157c2b18e6d1cc25c542348e6509da3564a7c9799036506861b486510c9a0a14709823f117223f4690864f034214fc2af8563029239b47308e732e2a11a42508e6509da190c52d8d5883430da4328864d050a384c11f88b31112019c6bc8d5f034236e2142c3911cae0a146ed82f11abe36e473b8645206a073c6ac42f1850a376c1c88e57070e3904327864d0a7e158c73082f11cba11ec232890d1162050a178c49905860b1620c8e28858709b415542bf8ac63984026805902921204ba642858722395c1c3841b1c8108a6690825904ce097c7098e731bfa0e3c1ca8d3e83430164a8341498c9e193429f85631cc2120423241438c9e192c2239425146e11e47328e610c86158caa040679a42139202fc41b1cad0166328864d00ce01646ed814d02a6051c6bc8e411b2e050c1b48387249e384ca7f805e828701646ed81471b2e))))) (q (q (q (ReplayFast.packedGroup 6 0x460a079c04d27e645c2078ca5b1ec103be0c581cd209903ae0c8904c81c711fc2429171086245ba007cd391cf6038c007913f059e45ac0748113165e41340e58ffe81d30e248a940e3820a041c16882cf139d003e007917d02ae0e8c24280fb004a00b410282731f521a6cb008233055a196c071917901d212ec31e967a81d3553c22440e39dd60814119865b2c020a6490c40af83c2541a02fc42d08f6110a02cc10d1a4d00e66829472802b09dc33797872a15002e00580af1af203ac6ed80151a6a06340718db8802b02bc6bc800b01d6376c07a805f1b2e03f401c804900b219443278015011a023c0668d58815f017c6cb81a301de376a033d50b005a311a01cc0671cba002c01b8d79007237f401a8d35015e39a407884d90c9a29a424b805f1b2e5e2c115905129d23984090943b1ce6152472087f5152502be078849702ca08ac045400b9cee017c6cb80af1bb6070473680e90b66002c7348623037e379472b40e9815e376c02f80f31b2d038e02f8d97009201643288103006e193c00a80951ab20234b9540af80ce39740058e69093202bc6dc816913d2017c6cb81cd1cd902be0338e5d001639a40b4849913d2017c6cb8e6d03ae5db46ac400b80be365c0748ddb001603f4081829b1af1002e0748ddb1cca02bc00581911b71002e088805f1b2e072c0e681c91cae39b46ac84890c5229cc720805f1b2e069c69a80dd0016038a088c037006a0aa46bc40e99cca122430c81111af200dc07480af00b224542c5411180be365c077c1b501dd02be0338e5d00be365c29f854927e63982033c0af1cd2192c3278067049902be0888e65093a04546ed8169015d045608880eb1cc90446327864b00ce5092079c1b51b7103be0cb8db881d7017c6cb81b5037a36e4bcc8d5880cf00ec02f8d97120e23fc45b80671bb603bc23c806b090a120c2438e691cca39cc0888d7901e603ac0de8d588223017c6cb80490ca2193c07e885b037a0234b9f8d5881e7017c6cb86510c9a05942ce8bd51c825afc70940ef80ce376c477803b01d3017c6cb804900b206f40df8d591cae0b5471480df00da095c071c2e11c2502be321859e80cf23bc448805f1b2e019ca8f8d7880cf23fc01d805f1b2e0124328864f033e062c69a8db90122040c42d405f80ce04cc03380af070a36e407f805f1cba0164326944d0a7e038c48683451cc2158c734954f04d9038e057805f1cba22c413681431cd102be6ed8067015e39a4b618aa91b7206ec73640af815e019ca398d7900be397402c8485044e22c447789311122162cb75853f034102be03394731af2017c72e864d015e39a42428615044e39b447f88ef12162244b7597b51b7203ec2cc94d50a7e297473040af815e39943088c4a815f019c071405f80ce02bc73280f300be376c071c6190c2e03a4734405f81de36e403394731af2017c7148d2102b65134a18802d005600940718e73022a082c720869b115a5c24446813c81c7019ca26853f02b603cca398d79006e017c71480af1cca038c327864d0c960994245874f057e1aec73489670c26242c73684652d4a3982079c06728e602bc732805f1c52193432580f302b65134a188111124a22b41058e7304ca122c3a786ba84170094015802d1af2348408a8e410d36098c10f97091bf9044603380f328620094015802d289a056c0778db928e635e4690888d022239cc08a8e410d365c2409ed6d71bf9045629b9261101e2d243f59732822324cc03380f3289a14fca398d79006e017c71480af1cca038c02c826509160afc2c58e6881e703bc6dc806728e635e402f8e291bb603cc4468a1d083e0ccc1de8e4081e702bc73280670c9e243c079944b155214fc2b18e6d2e2a3982079c90f00ce376c0578e6500be38a4327864d1cd212240798e61083e1194720853f2bb103ce0578e651cd21224077806728e603cc29f93f281e704f473440ef80ce51cc6bc803700be38a40578e6501c601641c293d32d8616646ed8e411cd214fc30c82630912044449a8933115e231c08a92d1043e08a4730804b1bfa39cc70982052dc102be03380af1cd2125c92d802d2a1102be24b805f1c5203bc6ed80af04160574079420b80ce51cc04592fb01e206ca0a4c4310d16199cb7086910416561438340f3883e3902057c253010a02040778ddb092e017c71480670ca2193c97d813928e636e401280fb1af202bc01b8e410c82385c7398e13091a012c06691ed1ab2025442d40ef892e017c714806700b21944327815b1d260e1407a82531b7250c4a39802501f635e401b80af1c82190470b8e731c26123402580cd1ab2035404a925e815f35e4326864b015e39cc13b83d71bfa384c19a9534815f35e46dc822912d22224bca405f80ce017c24b80f31c8202bc6ed815b1d260d5c12982731ce637f40778e69045225a4454821f026751cc6bc40ef82665bfa057c05f01e6390403380ef2c8235e40a48e690f823efc12982731b7202bc6fe414980be03cc720806701de59046bc81491bfa39dc3bc823f118e08a4a8c8e72847f019cb208d79111e5e540d0c5991b71052612f821f29f65e32077c05f01e6390424b81331cd203bc3088e7709aa0982099c0f702be1f041ab8ed304a609cc7398e13029237f2079c279058903be02f853f01de04442468e7306ae04cc079411180b2) (q (ReplayFast.packedGroup 6 0x174070800f22e201ac8bc938b01ce03848be80051ffe005c7d4972b29f200a40468eeb00be01b4059806784a6019c0b3808a816700dcbcf974680db039caac805c80d703848be80051ffe184473d94f914b63bac24b849f00d9003e02e80e1000a3ffc035909b27165e64007406b80ba184473d80e729f25db4b95937b1dd64134050806b015f124452d406b9cf645e403583670e0e1384b8f406b800a3ffc00b8fa9028a45bc25f80ae80bb0174070917d000a3ffc00b8fa901fa051473d96c7023a1224242848d08fe038c443917922de460c8b8866711261a2c8918369029243ec1b8836f22d644fc62d872710550176070917d000a3ffc00b8fa901fa0514024853f0a9245c408e888d00ba5af4059405d800a3ffc00b8fa901fa051408e8891122a03848be854922e2151c29f8e7b00d6164402e909b01de44fcca2826304b2125488f90fb24762784164876a81df03bc8c18265223e18a4a7540ef800a3ffc24a846f1ec203ae0e480ea80bb07940028fff00ba20aa070c0e1213603640028fff002e3ea4024882b037e45ac16a81eb01e22dcc070909b000a3ffc0da904d01de45e40e0918108fa120c8b8820922dd03c612b810281c303840028fff0c5a4604c7f81cd2eda4132076c18d1dd503860709181000a3ffc46d971101c20014c7f40e181e2038407d97111ec2005c7d480051ffe3454aa581eb01da0bd4a0e8eea81f703ec08ac005105503ee078909b000a3ffc02ec1bf00ba45aa078c0e101e245e40028fff002e3ea407e8145009221cc23e88e922e10386078917901c2240484d40f1893a03ec82680051ffe39ec0e480f081f75634077c0052f3220aa02ec2d505c201740f54017800a03ec8c0801701de3ffa07dc017031641340028fff03923d84314868d002d03ce0c6904c81674fcc8b74017a13600147ff8197001f06d48264005801e426c0029181322e071c0dd916b209a0b54267400f8346005c0598005001e03ac8be8fa90a7e45e424491810c265b22059c63d0011017612b90fa802f18e40c8904d000a46040e897111ec1003e0ad813b1abe41340029181004a5cacc864005800a005c89f813d209a0174316855f05625b3c7d4814f273245c402696e722f2003c059860f1dd5003e89f825904c6099c12f806721f6447c8c190df001e45ba059c0b3294a45ba02ec00500ba03ec77580dd01e645e207dc1a7000903ce318800880bb45f400280f31dd6067c09e904d1f5203fc00b913f02ae01748b8804d08fe21cc131825f00ce447c86f916f056e567202ec13d209a03fc00280ed002e44fc0ab815b29f2045402e887304a6099c705918281e7005c89f917d02ae04f4826800502b6050c8b8856d022a5da4b79802d01f63ea4a829179015e12fc8b780f300ce21ca099d6f3026651ca0a1c017227e45f40ab847f006a01340a192d1111a04f482680052a0e068c7d44143827a41340488017227e00140ad826304ce019c88f918300be0d5c8bc413d8322001200bc0051cf629bc3d1813d002e45aa09ed47729a60e0c7f997590c0631aa088ca6f015a1e6c1c3826f1a4e5a94930802b24a1005e00b8f610222073c8264111802e3d8402e80051cf629bc056815b1abe0e14b74818b031a15b41b4838722fa3ea4775917121f6054423f972301a2281443988a52a65005e00280172069017e90d916e802f18a4002c05f000a571ca69904d22d6005ca7c8a9e802f073c7b04005827a413489f909b000a184400b938b22fa044402f80d92de63ea40d994f909ba017420f911f2cf6460c1338d9c827b0014308805f0b66181a00bd6e9002e0ac402dd4f90365005eb7497f4800b017c84d8143027a45c402f909b01b244fc0a981a122fa04540de93f32cfe53e4b79916f22f23bac00b805b000906f609e9171034245f408a909b00be036402e96f3002d068609e91710926017cbae96ce827b426c0d096e9209a04f489f81b703723d848b582d5083e07aa09ec1a12dd2413484d805f0279068602f96f322fa11fc84d804d00be036400b8143ab8e413409ec1b929a645aa00bcfa9002e45f2033d13f04be019a00bd09b006e44fc20f911f02aa005c89f825921f60b3c68b405fa136036429f855f0ada45f48b88155009a11fc09e8fa9006e050c89f81a11dd6017c53a858b12620eb4b34406780ce437a02fd17d08fe013484d81551cf618449c59389043206f47b084bb09aa5d5c8b7887d1206017a0ded13f1f5200dc8be967b2306651413394968343426ca7c8f61033606dc8264143a13606840de904d1fe645ac0e18142837b068484d94f92fe5068684d813d03663fcc9e9810d034245ac0e18f60834316ccc0999b481b303640698eeb028753e47b0413d82b204142b48e7b027204ce1bd924e822b1224071950522f10446242848d08fe038c8b7918322e213542298ce52cf6655c28f406d829615248b79183090200d40248115223e044451b8c8b11fe23bc48583450d061abc87d813300d90446024918322de15240a58115223e15fc240803508b604f4485892f0b1a651435b886101b2044484d413d822a447c2408035068a1a0c35186a721f6525c099c2d101a23d8208ac481006a036c132886d10c2525c458890b146e1a8c1a241118afe0694251863d29d5040e17090fa80cf44fc73d825904c6099c87d911f00ce) (ReplayFast.packedGroup 6 0x25e76e80dd21761f8c04b8edd01ba42eca9b87e2819f1f8c76e80dd2176025e3bc90c880cb087c11080652c0e1f8a032c221019e087c6f780652146025c83d80d504663cd204bc4cd2cf6137c65f4065819e087c2fb821f00ca1dcc8644065843e127c83d80d51e6a033c1fc823f01ca37bc04b907304520884a7384bb273642a40328f3121661b5c216865b088a241c45b94db0cf61b5204bc09705c60b741cf4221819e087c6f7822120f61f8c06a8f350466428c115823f84fa310a119c09705ca0b7c1cf422b84421f8c83d80d51e6a033c10f80972eb6539c85485170976127c03280631bde039436a86d70cf61d2432d839f05ba41cc1148241116622c4224422986e20db47ee815d2111033e0678f3501aa41ec110c21f0eee050cb0340cf84421f8c067821f050e37bc26e93810eba050c3b442219bde0884113c7310de50886291821f9bde42ec06e8edd043e433c10c82b50de5087e10c90cf04f660343ba90c88433433485d80d71e6908562ac837a841f041416d96408027004c4304209815a0cfc3db4201871a16520f7c1c11d8d06867c785c0830f215c002417f89ea01e430b86131f3105ae3ad87670e0d03860b58321014a03847e383df1f8e57b4405815b03e21acc0d09662828b022c2ce8dec8237051408d416b81c20c840528fc707be1e0c0cb836124fa05fa070c0e1064205aa07ac321030e02b440583db07be55cc14b870501ea20e43db416b852251aa070c32131da0c84a0f97f7014a05ac0ad99a3064203841b0416b86420d840b5880b015a0b542ae8ff3205505ae190836103de05ac0bfd8132e5d05ae1908361014a056c82e80e19fe60b5481540a5800a63ec05280e10c5e331442940e182fe1db405280e11b3e5bcc7f68127a7022e8a070c2010a3a146c0f0851702fe1db43b9877931f6029419080ad283e648c177812706ca19cc1d8819331f20382093c17f04020c8428e851b03c263eca0f93d32f3205acc9180a505de1dcc3bc8333069e015c0938ef92656035479a4201b1f6214c2e8879531f664bc429417f8ee61d84c7d83210c8e068c1448360824f2b8c7798f111df21a54132848d2b11029e09e8212814b0c84c7680a506420a4410083de814b0c8414883df248e049c0b580ad1016029428e851902fe339c2dc860b2dc6029c2ba85351a0a4bea0bfc291014a147428c95ed06420f7c0c285d2814b049c19080a5041e08240bf835f0762608c13e998082ff0294107820906420a441ef81272f321d14af6832107be02b40bf928705d607bc0c28218841f57b4190829107be049c056880b06f62e1410782190442085210cc6d30782174a107c80b06f60c841ef924704d2083c10ac18106010826405829116620c841ef87450e0e5e642a6820b042a0ec2052c80b05221db43bc876106420f7c923812718b602941e0820b05d502963b0876d014a339c3b98d130b72148405384330112065c017947f06c903867dd827501c1049e148832107be0824042816b1016604c1d88215024e08643a2807f010e0d840ae979905d62cc44f289a70ae908663a282af2f321ddc1754215b0260c841ef9247059e081490e9957040208c2104c07f010e0c84056880b0ec21de43b6820902c607841b2829107be029406682eb040a487418094808413049c6cf416b864208241b0816b06ca09d42cb420982ca165c190820b02ca08243a2829105d65e64a0f420b84de09ac1af42098c3607be13c91e883c30edc1dc808a8237012401b811a839b43fc53441cb84ca095c88641bd935226dca0141ab865265420d3c21503b2076c0e98efc834316cc8de8d1a833f0aec000418d8f1221520b8ccb32279042e0858365063e5cba011c807004501c603890a11562428a0b3c477187d056e09e86488057009401587ef14d5055e14085dd02ea48543e483cf12821e344d6940c82a705d42ee8c1f02a3485446989a2829f17642d28c0e8293212c3c441438c6a18f40b8413d8232447408ec13d023a173c66d413d823a189c08c86290c4605c409e81250b9a000c38c931717be2fda09ec9f5002104962e38000823b171c00085cf0b9a04642ea811d024a1f4466b4125b00e26d494883a702ea2f7c5fa411d8b9a175408ac40517fe2504001934b0e321e2c3c8948682070fdc00240fb8d3a5c9434b40f58b5e0492079c3bb15dd02e63f780b881e3202412740c1b1fa0302077c5f311d503b63d6828c81d7201c44b40e38c7e07ba070c2bd179d036615e89c08167058ca94408d903a48fa036c047282d01aeb3181b280cf1ed43d48fa318d1017ea3983492861017602e8ffd2096072c8b3405d996a41140ec8fc2802f04e409f8537021e3072007d88305710016007800501b2426a002c00f000a3ffc00b8f6101a207240798eea802f5db40028fff209a07348c094f9001e39ec77580dd01b618a48bc8219223d003e070805d002e4e2c0078f61000a03ac7ff4017801e0014415805f22e2124402e861101ea148425d800f1ec200147ff80171f5203f40a2811d03922234826887f2eae03b202fc00f00ba1844070917d000a3ffc00b8fa901fa0514024847f10e6045407a805f22de03848be80051ffe152423f80171f5203f40a295032ae206ac25d86b7306a460a02fc49700cd003e02e861101c245f473d800f08f2122452d9178801f))) (q (ReplayFast.packedGroup 6 0x2c68c42d380162f22164c00b1a3d0b160058c928587002c59942bf8016276a15dc00b18ed0ae600583f6856f002c59d42b580162e22158c00b16dd0abe0058b80855b002c2e942ab8016308a154c00b16450a8e0058b1c8537002c593429780162bd2146c00b16550a260058cd684d7002c5db425b8016334a129c00b16c5082e0058b1683df002c5fa41ab80161f3202bc04b0092015c7e781bb1f790636764818d037607ba0c6cecb036a3b420acc0db264d0416c9c81830b72113202dc5b31f0d003e005834d09fe36bc129805b04b606cc08281592de649140e9818d0266493c3da90e7001e06ac1cc91f10602082c118871f16ed003e3a28387069e003c051829316960ba20e9cd6d149a071c0e99030801f3684007837884b753e427f405b89fe016c1a6425389fe0d34b04805ba8e6016a113c00b044d09169c0973f0a3e0914149880919cd09169c0973f0a3e182c149876d004500f601e8b65048a1f9c12981f10292180c420425380162cdc59f8b61046e2d8a122c00b16c62d8459b8b3f0a862d5a01ecb61007a2cda121c1492fe108ce005826a835b201c2f084ff1c0620c468041038016040a05fc00b194102ae3e183170cc102a60058c608107002c2f485fb19d1010e86d9117053a3b9a00fcb2f3039002e00f80430016020c58a8b13035a2d6c56e401f8ba2112c054800b0106172c000801f048a2bba054c0a9023e010a054c00b017e020c5854043817e020c0058b0b0b9e07c405483c70716010c0058083100a0ffc4ae8941015617440f180f3331a14ac1bd40ab8016090a054c00b010608cc577404384b6002e05f8043001602ac05485d10502172c2e7880503e2000465180032c4e0dec29583fd0bba50e2055c04300160a5c5b240a98b96094a005c0bf0016172c00f8be70002173c0f88c9f035a2d5c5ad80a91939002e2e5801f001602ac2e88075023d02ae2e781f1035a02ac390884732b6226c4cf8b368157172c00085cf03e202a43f385cb003e00042e781f1100a0a2462e80ad0ba20fcc2ec811f0a3e001427b9175103220cc6048175208d002e2e5801f17e6317c14085cb0002173c0f8828d0ba20fcc5ad811f0016334438e82f901550a362e58001095a2d842e580010b9e23b40f840438b96000402191e305190a261448b5e851b172c00f828c80870a6c2e880450b96007c225800100862fcc05f8805080a010c5f385db12ba25049a5852b06f630ec5c7404385020ffc02191f30f2e53ca14dc5cf03e217444bf8002815317740544297835a336205fc44b052e174405f838b0a7e020c00189811286497414d98872a910a6e2e582530b96007c03a40bf871602fc00140a9879602a214bc44b0a7e172c2e88c99052e007c0008bf30a5a010a14bc7db0b0250a206ad4e501aa106c20f9116851b2fcc0d68b3e8497200c39c828104950a260d68cd08487020c56e81ad04850a166378c6684f70ff42008075171509de38286fb096e12d4ca584e92d9614ec3db4271880a2e5a137c8530fce64c2136c0ad305a0b9cbed426b8e9a089a131c1ed04c509a6a24955484cf0e946a842618d3e1a8c342425b81062c62129c01f17ed06b62e781f103da0ebc12981ad0ba2172c00f811f0002095403a41ad83da06b42f191d31336219ca0341ad8b9607b41d7825b04a61efc00f808304ce271417c871104c206b43f28bee84cf2c6c12a8af084c307b43df8333138a0be43888d5304c22fe40d68bfd11ee23d447985dd17de251449b92910e8e234434f9971298a1d4a131c5dd25fa4d2a130c2f90851096e1298333075e07b412d83bd0716168412a801f06762fc212dc25304b6211c0418b13138a08cc5f8425b83da0ebc8468259835200120d6c7d30359094e119808304a62fdc4e28b1884ab05d41fe931c84a70ebc2f481ed338906c640081b0849f1d14381424d82922fda0d6c6a90359092e95c83bf12f5090e0418b148483604c5f9423f8d3e1aa4342423b855e56f4125846c8467172c00f41158bea0452115c5f30bea318a114cd7318ee17d4649422790a2052442c4223870a5b0c05a42218292335210fc7ef0d89086639c926a842f44f441b913483f70c8cbee822306be09bc1d841b18632101c29686e9021214b4c2c414382ea17bc57d89a32dba1b840a1418b81de00020a1c6df2441014621f821700a23c82031c3e50316018a072c74b24cd0376c25859881ab539489a841d221d033e7e9903d3056420204bc0651e2e41040e2902480cb019479481bb1ea501960db81d12111018e190921080c30184031821880c3018c79a80d520f637bc030809700ca1dc418384dd19e501960328060812f01843a2806582864d42031d4f900c3018476e8bad05b21f8a030cedd019e01845d687e300c61f9c16a884480c701943f18edd175a037485d80cf00c2025c864943305a241ccc2f806301ca5774b0e8cca81cb431c3fa86b12112594c16a90a323820ef4c1192cb04522eba031d0c719a21fd4844965305aa428c8e083bd30464b2c1148baf1a222f12030d0c90fc63b745d680e505a241cc06e90bb2ca6422416a90a306da018cae5906b03f608ec45c8915059a0b64c068089012e184403290c700c237bca1988510fea4ca493490a903621162072d0c90106214204bcedd175a037485d8097019e1f8c6f782270a3d) (q (ReplayFast.packedGroup 6 0x3cac0058367011e0cc45fb409f800a089c76b8ddf02ba29bc088879b015a41c4b809651078a426421c976b04ea495c84890670d060a74079828c80b3003406a841d00b206e40e190331e8e023e04f94d10199016600680d5015a107471681c7037e446c5378fe8801b0034652908e801b423c88b80051dce003406a836700b2038c31d8637023a0da48b1916522ce12240aa808f01d6010c17a96012d0a43dc0fc804b018d023ea68965124ae0d640e08ffa80b30d9c2e3811d0452459a006c00d222d013619d81f0801b0ccc84780d501be3b9c002804d1ff6003402c804321b6023c1a18fa5032a05f46d9408f9cb602b41b2808f057e458c241848908fa457c8b291610aae27da047c36502c611e4056814522d2089c24084872ebe4584ae8915e80b311e413a80590532056415f81e1044e5cbc3b9821a80b30ccc1a78fa51b66223443f8ee701be02dc05891c90976023c8228f572f32458c8fc848b08fa45a4b499160801b051c02480051dce396c06f80ad066600341a78341029a3e9413282f504ae36cc8b490f7111a03a443f82270f6e02dc3b984bb23f210d4b72400d9dce010c86d825d0019013600280d50762013415e804301f203ac02c40f982ba03e418f8325027103e623c815d1cb602b41b280f922c60afc0a281e122d2083c10240f9891211f48b2922d22c1013606a908f000a0ec472d80ad04ea0d3c1a0804d029a11e41d68359305a0afc8b180f903661224cdd91650b8e08521d8c15d04ca095c8b490f7070e567a1d6c27508f20d640ac82bf844e14743b996f7043745a4102c48d22c905668b1848b090645a400a915e809b396c026804b22c243dc2b88387040a58143498d0880b3423c06f833301aa0564021834f1f4a046c7fd814d009643dc02c81b2829b037c199834f1f4a0534ac441599dce037c15f81e7001b00d4199815910de4edc00688af1f4a086c1a790da875307b4744439785a20e5a1ced26502b50e6e0d48010854f61bc075426785f2099a106c317075e4ef421196eb067104b6a1582a72a1d03ae07580f303da0e32079c20d080a03ac40480f307360e741d48423025a2c521d4c20d080a23cc478886523964794cd585e9160d0e7610680eb0a662c2c95d839b03e217a44dd8867280e2c521cdc5c701d504b632983af19c22b72079c0eb0b8e04b410680f30fde03ac01f831507360cfa096c20d01d600fc19f83e5062a04b457487ef073706a40f885952a92557a096c405025a5f8c5b0420d81d600fc58c40eb800203ac1068b18871f0f94002420d8da22c0a08fc1f101d600042ee836d136a4bd458c40eb81d60ea41c7811f03e232f4577411f823e2ba40f880eb0bba0e7443498d907562c5208fc0eb041a07c42ea836d12924cdc5819549041a17540f68e890256047a1c7c3ad03e20e6c0f181ed01d617741b689490c3e0ec427e838e876363ec57243ad81d60eb45798cbd16490ea607583a906a62c4c1d6caef01de2c0a1d4c0eb13ea2f4c1b383f906a62bbc585814316290e7e4d789bd23c90e764a189af1b950e6e1ab8ae887174a3420980e52eda4ec44c380d483c70e6ca3040eb800200fe1ce8aef007e17541c681ed16063a242e481e2807f612c1ce838d15d203ac1cf81ed08020e2c1d485e30efa00fc84b90a3219265dc70182b9106202b4a0d438b871a07b41cf80eb15d20e742e4838b1f6a06740b69703212e268c2f3920130fe2bb21c5c0eb0b922ba41c681ed073e0e7415c90970bce0e2c3f88ada873f0794574838d073e06442e48fb52e0626bc43495b715b63c9c56c439f81d62ba41ce838d289a0ea42f1812f03523ff2075cae9073a0e3430280eb0572040c41b839f03da1004a268ffb025e2bc43f88ade81d70ec405683ad01d62ba420083b3025e06a47fd43b38c0a0e741d4838c87630eb43028ae9073a0e343088837288a0ea457495491acd0eb6056860515d20e3440383ad10720b1c41b860503da3f840978b0a875b2ba41c683ad105e4e721d6c0ad0c0a201c163860515d20e741c681ed08023f5c09783a995e208dc64f439f83da1004847439da8d22b74a348185069215eca378413251a531c3028ae9035265dc1d283bd019d0e6e4d788692b6d03d61f280f48733089c4cf439581c2018c57e438fb1f62b6a187c30f26350a562ee8294871b171c0f840ed8a6e04a4076438b80ea2baa1c4c29d02b10e1664081b280735bcc53d856900710e0e7be86191ef108560568565042a16521bfc0051ff620dc7fe437d8b5e34021bdcd0f136a537497991e486f312a4c2e4375a3ce2d821b7c3490af50db694888651b950d9e0a4899f02324eb200ec517003909f613e943e86bf14b4c2a435da7a65e049e8435786a6267c699981286a70d240a4929886a300148478fd5105e076484b40e187ca03821a4c7a9082651ea1a3c07500050d160168025026e0e6a19fc3150009013e0eb804e84df18ac462904a82f320240bc80068017002c1374229801608a2035c00b00d50cf600587b08677002caed433580162d3a194c00b174d0c8e0058a4e8637002c8b943158016214a188c00b10a90c360058aa4860b002c5ca430380162efa180c00b18a10bee0058c8e85e3002c60a42ef80162aca175c00b19fd0ba60058c0685cf002c67d42e58016336a171c00b17810b6e0058bcc85b3) (ReplayFast.packedGroup 6 0x14cc95f8e8b03e209142dc993900b5030e13285952dee030cbd8815f02d2181407c993526f6178207cc19d0442181410295df01f2008c16f8fec81f34dec7f640c3818616e440382650b2a1f9c302826d018603e4a23853328ae07c41ab8023032e07340fc8d07021649646ad828bb096158207cc5950b724892061d447040a09b415f85950a661814b7b8fb5326a33dc37a937b0bc2493c06180f907660ae2061c18303660ecc061426d8b2a18143829447244a1bdc102859528ae5bdc136834f02b2022c0af8605040a577c4038b051fd909b62ca82050596577a132c205257e1652063c2b9018e06ca0ecd13d226a07647f841fb8dea1bcc0c041df833a4cba08dc5c30bde046a0e3c7e904c9069e3d183270ac9064e18a8ee483034e041b2404f838e013c78381c51fad01460d3805081cb0edc63f40a581ca5f6c1f4828b014a04c490781f900c607ec13680e0814b0fa406a80e52fb60604c4d83e9014a1bc40c98386814b0fa407280a50e560a2c92397db1016604c0e082bd06260ecc0fd956105665bb40ef94f90d1e0112072c28b07d20ee418781f9077e03949bd802281cb0ee41df81c101c9085e10b8f4d038a075c83f94311fe10efe1f483bf318e038c00243bf87d20cfa1ddc13105c90ee61f480d4876f2b449d942db81b6037c76f42c9809601247f341db882e0e4402241c7809e071c0ed8efe856b127c52d41bfad8a1eba0a8c5dd02a221e20dcc29902062f7c15a856105320be40f581c3125a040c098840508020b6c0a389af10d210a40df81b91ff24bec82142b585320be40f581c3125a040c09885612292108416a942711ea23cc4788f552086338c43291cb03a207240a38a61056a0b6c37c82c8876b26c417142778fd210540e08276875b08cc4cf4277850e202415e820f06b207e41c4815929f235bc13b8d8307590116cc7804482631d3409840d58e9a035200ec01d008903860708044861f0c3c02240a7814e01121cac395008904ae09580448767254402240a5814a01120b5c16b0089008e01180448343068402241878e9a061a093c12700890ec637e8044875b654c02240c1818201121cfc94f0089093e127804487331b2c022438d93d601121c4c7a500890e1e3d98044870b25d402243839a0601121bad67900890dc6b3b804486cb4d540224359a61201121abcce700890cd63a6833486a31a94022434fa22201121a2cea500890d0e3a6944286833104022431d863a011205dc0bb00890cc69bb8044864b19c4022431fac220112189d0e70089084e1098044862335c4022430b93ea0112184d99100890c1e5d1804485ff633c02242f5b1fa011216bc74d27b50afe5bd8044857b2de4022428f87820112146d347008909d6985804484e34a940224265a586011212dc6c10089095e1858044848b1dcc022422d8ee20112113c76f008908863b3804484371d9402242158ec60112107c745008908163a1804483f31c9402241d58e4601120e6c71f0089070e3a686ce83830c1c02241958ef201120c4c51d008905fe184804482fb146c022415d8f0201120acc77f008905563bd8044829b1e0c0224147b0de0dd202ac70d0bba01520a2c7c3316504c61138c10823b17c449d40e9851e03a208dc149194504460a48bb8809f076402741058c5e091207ec7ef0689039620980e481f306241b740f78cae105a033c13900cd03ce193899c81d3009cca5404581d2011412d8cd501e60d4c1ab81f1176617741b688f30cb26362079c0e919aa011412d8bf107fa32f40f8814901e666bc64e945102863342079c0f301d3096c02286d118b902f625d8114808b096c668804501d2327405e854317e102f600080e9008a327407b838d000a0f9405e40f78b8e07c41889469017b2d7c5b598f72b6d011600080e904b6171c0f880f7008a078c5af40458c0a1f9c20083690b8e524c12d8533101202b47da8b7117963074089816d17e20c4cc3f925d24024fbc4d788f10a2a25dca66842516260114179942d045a138c26a80bc81ef171c0f88cd518763342074c25b01d200045d9847116be64dc66a84050b8e07c4a4985e9073e21a417f40e9976603a41cc8cd481e73354110899e81d3327412d8cd1044e001495d85fb136a02744328b1323ae01140748bf119fa0fbc5af40e984b6027458983e305ad03561138004818f53e409640b7818e02dc7ae81c322cd031e8478f2b03b6425a03cc07902fe3ebc30a8f968023004419e40b7838e6562059c25d071100ee01d81cc81630e0c79c409f9ffa459c0df9096811f0e1c45540698a0613f415540598f6a0412007c0f7212900368c98f8103aa407a005c00b00b2003406a80692ac260a404781630166003c70b8fd529ee41c41b88ae8811f023c06a8069077a02b40058059001a377c00282270e8a1004138827b06a21c8c1c2408f81aa01a4bfb83bc80d3604c00680d500d20ee40428059000a089c04f829929ee081cb0092c080d301a4005938c80d35dbc1b4800b00b2003406a8ed720f23f5400280b1053a419c13a83c50666023c1a780691f2603f46d981d9110e425cc5d88930b66181c29f81308163003402c809f800a089c87380f307fa0a5a047c33301b60a7417a906702360d3c7c9400f84ea4d82005c0d5001a016483c83fd080a00140ae809f212e003c0ed95c727c6)))) (q (q (ReplayFast.packedGroup 6 0x7c40f68065171e15841de8205014a304414880bb023e5804c3789af10d210a417982ed071653e40d48ed480e307c403281ef0152104c03f8071010a604c03983e50561021693982b680e751bc0b6807900e501fe16982eb28de04ac0b6830100f30cb41bc407180020294135820b00e201ce095800280e30ebc3df81ed09ee1c748fb8263129a252c4a98797123223344348337313a0a742144065826208cc032899f060901961198131133e0192036c5c9168101965ce818b171d016e2f781750a5a1f5418c81b1025e101ca5488d512520dda029c02d00ae014c000805b02920d9c05484ad07f202fc3ea8109127a338c495899f04d60c64a5a81b10fe636d202dc05300ae07c400080bf0bae013442182333205014e000802d00ae03bc029836707f2314c296814280af090c000805303e213f42ee817510d64d02029c1f1197a02a2016c02d00a6090c65c405382622fcc1448057000100b60298cb90c0e00b2029c13100b630141b383f90292014c64f8289000a0fbc5b08d0f11aa267c5b58bbc80b7016c64f836707f205240298289000a2bec1f789a32a5a2d82029c28900a603aa02bc17502a1014e144805300ae016e0988bf280af327c2f78157050232e41b383f906be317a029c28902623014590805302de32e2029cb21026230141448149133e2ef44ea9232805b08cc85b4021862a08cc003401b93a2204a005c3530016068c010800b03e60c2c0a48629014e06440d481c70f524844c11944d00350086005830b029218a4053863d032206a40e387a9029a4844a26827d003715840b8400b827a0c2c0a48007038e02d4a25800b0036041ccda902a803705240e380b500160c2ca2583670bc2059416a83450b35002e1858149038e02d4a25940f06ce002c2f082d5206e18d41c6400b861605240e380b52896084c3d4819d206e435cb9783610ac24ec478140078b8e001c2d980070c0a201c00d800b069203d4016883705220f841ee87a3064e06a41638561019d002e00386050baa030c403802d105e20dc0f88021001653e42e480291fb65bcc4cb81b304ee0df415c402986765a641d4945c804300b40f88007106e181400d85d50186201c0f2975900a640d4a7c80e72e564dec2e482bd03ee00a401380a1010e05840b5802308a211bc0e6822727f263a411882512de20ae406c805700420cea02bcfeb083244ea029c007005a07c441b882f0c0a1754061880700a63c7c626944d04ee02348249165039e3d6a029c1e50676016cb4c402d8b92001c30285d503e200b40f68883135a219c30f8b090c3900b60038605009a09640f880070c0a030c005991f133e265a010c1f100ae5a6200dc021133e001c0f8801b0016487c2d78c728037001c0108837005a29cc2e481050fd218140618205100e09dca3780e900a603349bd8029004605acaab81cd044e4fe40b3808f1c2e078400d4053840a095c0658c7329a214e40bc402d8c0a028416e80cd046a31ca010c0070c0a576440381f1077a60a490f800b019a53e401285af004220bcb33402184120daa00dc163018d002e00380530036001c30285d5018601940038605100e20e441b8391058e01cc005401b800e1814403801b005a14e4038806d02760504682808700fe0084005407180a6001a00dc00700a6001c03688370c0a08140388477003601ce0038605133e17249ff813e80db001c30285d50186019200dc0070c0a030c03683491072006a036c0070c0a030c403806d058e29bc17b801b0b5e341200dcceb2d32006c816406d800e18142ea80c300160196675833b2d3207b402dc5c900af3a24a2e400b8356073405680070c0a5bcc0618205100e20dca69815d26c616c42e48561013652cc0d982a50571001ec2582050016001c03681f10186201c02b8fb5326a15841de86f500b601cc582806480af0814005800700da17240f880c300ae1784a69813f27fe1acc03981ad0ac1015e005800703e2030c102806d0eb20b8402b847700e31f9407d4057932e081403682e100ae53e40c682d51afe036c16f880703da01c43da87a7107a16d41ab816b216248dc04283bd06663e1c1a58ae300f102166b48ae70ac20ccc0d78f8706aa01e6ac4807880e3081403682d50b824dec0c0938118e620c403985270ac101b6aef91c1069a265c27f405ba07e409430a9040800f06a4003853b034614ccaf487b500b6612c908405b80162a0c1458170800f016c005875903e2030c40385c1096e12c40d18071000e0924b958a8326d601b4824917b03a23d6a036c3f9010a412c7ae91751f4e072424480ff06fe4074036911a810b184c82381d11eb101c6418800480b7002c0f880c3040a577c422953f2382143c3d48d47034606a490883bd0ac244d489e913b226e40b42a283fb1751013e02780e48017081402d91c104e221141a4819103e2030c2e4819b033a09ec005819500e1016e0c880c3010a081440380dd107a16e40f8819d1fda0b7c1ab805a81bb030c042883103e23474359408581ba030c319808500fe612c97d408581f2030c319810d040a577c29998dd082a04e40438085096e08ec9be4085818618cc08682052bbe105409c808501f24afc7458ff30a66201c09983f931ba1f9c0f882bd033a03c42b085c900e63a8410b40f1815a03c40ef8431064903e610280c30c66) (q (ReplayFast.packedGroup 6 0x24dc99f8252809b005c20288210d1201a2021c0a500590106025802d8086082c020802c808700b4075804184660e3c02d40318bfa31d2016c0170e6e00c4039802d0b8e010400b80310e6e010c0ee820a80870ed414d4041802e20843448103006200b4202873708e2020c41489b9136a26f4460894511ca21a402081ed05360bbc2a740418e6e20a44de8869084a0be4105403183de02640168017080a08740ee8c58805b005c0168031080a0ba410e8c048063005c01680990e221cdc2fa80310f1e2fca018c01703de00b603a84050e6e0be438888e30082209445e84bd050223c44bc803523c656c4212842124d60c3404981e703d209a200bc059008600fc1b48131009a0d9c2e38149006202b403d8053005a0eac04c82f903d6070c16b82d5002e05cc0c79574813303ac14b407b808601340a48004809b00c4025804d008600fc0988401194a07bc07591ff09910136021804d00b201d6075820a80b3012c018404d807e3294a8640438062010c025c3ef01a9010e0188043009612ec17280eb05f21c3440a89ab134626bc4608945240221a45fb8a8507fa0a044c28421084a0a7c1508c6303ce097c10c84fb0a19012e17280eb0e1a00c4001804317ee318c1fe84a70495010e1f280d4806300c401f840100f6016418c80430e1a01343e1952d1a1e0e94a97814527ea5f244d488d511e6205c0f381e9036a03ac13f86e705062334210803706e653044ad82f305fa012c3f082110d5608f48cd95d3114a000c2808860809b00fc1b4803c808700c401f805906d201ec0268043007a00fc13383a50e9607c40f698d92882095447a816d19c62dac03a82a32f960aa203acb7f00010166018807b03de00fc03a8003167e10043e1952d074a05144d489af01d623344348287317900c603d8bf716ca0ff4172870d0f860c5c9f881750002171c172807b0d12061c01897f9082e06a402acca5214900c601881f1000617240f6807b000232f402a8be480631c3403d86890206061c40a89ad10ce026400081f1040207b428189a50c421754a6f80590a66087c912802b030606ac25a8225006102663868815134661dc14a8c0c80f702941dd80eb0466016e0dc800480af171c19e404d85ca0264ba4809900b6015c03d8843009a08cc8d9405b80b6000204cc12500b7015c0018075007e02fc02d828880af000c04c85c700ae01d204cc0990c0a0ab204cc233275d01a6ba480692319023e71381b2811b089c3794087816a046492d8d68810b0734997407fade604b2034c06906690086a2385c903e2008427b800280fb0c540aa402180f617242ea81f10afe01fc0108c25048e3242010cc5f0afe674c03f807b03e217242ea807d0b661eec3e89405037a187449b80850e3252bc1fc80212cc9021650f8a21244501fe03d81f105f617ac162407d8686140c27e8b8700fa0aaa03dc5c9000e0d8c0f84079841e070407b827480e7238c075407181d60b0a036d79d073100360068b751ed2075c80340438b8e014a01fc03f0046171c00581310292267c0298304807f008c0a4800504860e6a011c03f0002010c0f88023007e01941358af900a6081429585dd02ea02a425680790b5a000c4a18415309649740748607310e03b4105404383e200fc0328cbd0001008e0f88065007e01b4011804304a607b412a83af0511010e0f6820507fa201c15d830305620bac20a89c5075e0aa421181f903820c74184838911ee0564173823912c61a7c39e9892804707b40368205007e01941fe83c7100e32f403887e9082a612c2ea860700e60e8c07e802300860ebc6878c75264230f2021cb4d1d122d12011d84b0c0e081420a80e90fd2201c0ea807f0252008c08f82b90526423cb9595e72eb23fd41178135203a25cc021407381d232f40f683fd03fa108c5a688f31d1253645a2807f023d01c665e856103fa2ce2036c03f00ca08cc016806d03da267c1de8561211a54f48aa84fd0652054c5cf406d933e0b8c5d080ef177500fe032803f194a07c40038021078e00149158103216e1754302806d16fa00a2036c021218a54f454191b30b92456403683af184100fe003802100ca32940f890b70b7a181401f833b218a54f48d983ad065100fe003800502de0fbc01f406580ca001c6528131004207c485b85bd0c0a40b4862953d236613f41d68b8c80cb01c40f881ed00ca01cc042807b010e23cc1b68000810f0fe40f68423058202161fc80a50822047c2b09901028d01ce032841300e207c403d808517e50196032807317e607c4038806500e601ec042cc1f13464aac0008b8f17b21e1457c407386920264a17406583e201940398087010a17541b7807a810f081440380a5062201d45c980030fd2470403f8606810b01cc5b0807100ca081408f91e713464aac04281d517e60a441a08625094a0f84095816d0b522ef2042c07300e207c408f871b03da26945cd8bdf068d01ce0388065040a01cc8e085d5010a0294a37811f02da61bc09589a325560e9c000408580ca081403991c10c0e175407487e900e207c40f6880700ea000c03f811f30de1c6c4d589a9135e4ce449b8869010a2cfc5f68261295902160ea82ff17de1f4c4d284f5010a1a7c0ac82f303fe10a2042d971167d01fe0e08287071203043c380ed23360ecc3368113065604dc08b407380e2) (ReplayFast.packedGroup 6 0xa403280728053002400b85c7066600040378075007e096c2f98028807f1f4c2f9803e80eb002434f817700e71734001406f80121a7c2e3800100de01c602f800280df048c0bb405f8b9a0022009c00900be000c009833313a2000c9d489a9126e1c649af933f022a33e2009c02100261f4c0bb4069835206740e940638fa2015402481471346472c202980733562d3202ac05f17be015202fc1ef0092094c01a83ff062e017c3e887bf2a724b9c1d795c50dc611ac46488f113220ce4210933f0202037c12e848d337a478c186405f806a478c175405581c601260248000809700d429287d10511012602480350096478c0f7404b809200d42fa828914ce26d4948832107ca507c0b689890151012602f800123c617d40248055017a012c075809d0481017e000802100be307c02989a280bf6314024c00100aa01bc01087bb0092017c15389a9134624dc9009887049a0c84a0f806900c615fc05a4049814a0122037c00100de02f4025406f800217d402a840501d6478c38d809d17e60c84a0f97eb176a05b4afd878b023a317a034c021291e044202ac3ef00aa017c1f2800100421eeca0689a300d2093202ac00107ca0154035d1e317e501561f780eb00021f4402a986e80d34804c4340658f7615cc8eb40559346472cc0340398c220022014c03900aa00a202bc5a1063602fa025c0170095001e003805680bf001c0384011800e004202dc00704550166003822880ab001c03b4053800e28b2026c00713f90126003994c808b001c1914043800e5fe201fc007191100ee00384168073001c63c4035800e0b92014c007190900860038cd8803f001c5b24015800e328a009c007199d003e1c08044801b0ccc0814009800e0c54004800d0c1a003c4318471082e004cbac943f002a06a42d9805f139d005600397590c1a218c23884171012005cb9581fb041e0e7c14981a3035202143834013800e00343068009001e218c23897f9082e0c5402a400f801200342d8800700520f1c004801f0b92000c007800d0c1a14cc40485a1062a005c0098f8b0abe15b42b78133002a4ffc18381cd045a15340d581be802b07c482f80b1036e02549f290bf1f3a141407f817b113a22140644013800e007c00485c9001e003418a8039002600840cc95628027001c01c831529f2003c0148291007e0b540f582db003e002405285c900060034306853f1012005c00a82b514b62aac0578bdf05c256f401d81cb08f259442b090f505922b9c8a6801322b90056c8f81eb03e20534037905f1dde558c02481b5029600d4048848924fe02cc00a906c8073001c0148291007e53e400485c9001e00343068809002e00e42b7806b07a61b140d581cd060d00fe00380290012007c2e4800f10120c540f883e12cca0c9c19781a706ba158409c93ff26c500a6003801f001e00244048315002e040c01481fb057900a6003801700f23e2a00fc007001a00244048315002e06142df82bd0205003e0d4803e801b001c00681a9067d0036003800910120c5400b800d1a4640ac00781850b6e01e426880ad0205003e0038315001a40ac00481f10b92003c9ff815f0d65003e0038009062a07c4014800f0b9200348158d23002e007c2e086f50df6010c3598521011251dc62b804d0726103c2938079020501360038e310ac1010e00397b1336e01f2014c007062a003481580170052057c1a2859e8053001c00485c9062a00348158d23002e07c435993ff003e17040d087050102076ca3b80e118ae0cc42b0401f90121e843d3853319190036003800910120c5400b81f100860b540c0800d0b92064c2e087a10f4e14cc142801f005246ea006c00d03e1010e0f881d3001b4ec4bcc909480130134003860b062a005c0298043001a002480e83848087001c18a860b1f6e014c00b82ad03aa016437d805b008633c202dc017001240740ae4059800e005c0ea83151d6a093c021800919e1014e0038fb7062a182c75a80172e56028410780a3055a0754383404d800e0c547db860b267607c2021c19d007f001c19f402383520d6a005c0a501d5001e00b800b000e0da40114007807e013400b8007014a07bc0008043001609ac14483ab03da095401e82f50559013600b800b0046013401f82890fae0eac0218401002e63ec12998d911ea338cc3c82391822104c05d404d808600fc0f782891136082a021c017001607c201fc017001607c401f98fb0086014c5b04043809a00fc1e380170016317c60f89af10d2533c032403f8086317c0218bd9046e00fa021c04d0085014e0f1803e809b01342f3836d11e6533c01f404d802e001c000404397e6005c003800b0bce010c4ea803f03da078c9198e8916c2047c025c2f50005010e0a78bf28083013cb6f84fe80630ae403f81b2805b06a4c584017805a02940188041002e010c2f485c7080a087465c4043802e10143808040806300b40258041002e10140218e010bea010c2028e01080a087401840438f8600048f18b3e8083010402185c90005010e25d80410086014c00b8821082e171c02640418002005c39b9805136a2394021804103de62241294053808200b414c801710420efc029869f05121aa402c9527055d01662029471137a21a44da88e5136e233435c86b1047e1efc1ec9301041a0a0ca89888c80a710141449471136e))) (q (q (ReplayFast.packedGroup 5 0x39f4834402d802e010c1fc8333032a00749b8912103a2522415c401d802e002413997ad040e00bc013801c8057002400b80c50666493c09e85cd004600a406b80d301a201840088135005643bc139828f1d7500ae00b906900562c7a008c0090b8e0042015c22d043633ca012c009002e003c0af80250b260d42012c009001e057c01483332992607401285cd027a4b6c0208043081e60e4018402386666322007c017001200ac007802300520ccc96b81f3005a0e04021828d057204f47f6402d801204f4027402b802e00ac01083b30012003c01182d5005600a419982d1005a0ae42e3813d00ba0644cda809f06560e843f780118022002408d8000805b005c00482cd05aa00a4199880b01e602341ce402b8012005c011800f04f20ccc0c4817d045a00b4bcc812703820ae4015402d802e0024007802302fa06940ca813d2055003e004800f005a008402c813d0065003e00b8029004600b40108371002e003c1ac402d80460ccca6893b1002e0084028833300520ecca3782b900b200b2028c0092f3218ec00b802928de0084199803f863e040a016c009027a09ba015c0090242195404740238012005c0118021005a04f401f819d03365e640a68375008a00240cb819d0b8e00a419993b101022f7cad499b5045e00ac033403f80120084011802d00b200a4199813d069a00fc137840f057100fe00b8009076618ec18f402d80520b541cb40238012008c09e803e80470024016863f0045010e00b81c0805b18f400440238012010c0148065005a171c01186390322068c02882cf0172019e0cf902680cb005c0108333063e002400b81f303ea09cc045806d2665010e010804300b3002400b863d0c7e0532021c02d007f008c7f6402d827a0022014c009002e00a41998561077a0084071814d076200fc0d48191005a0f740219148805b002400b819103ea07cc09e803b05aa00b40bf9575065e019ccbb403f8012005c19983bd0ac204f4010802901c605341d8803f00b20ecc08140598012021c04b8d69021e0b541f0403f802e002419980e3005200840a6813d0ac20ef40ce82231fda0b540ec4029801218f431a80b4804300a401080090052171c01f87dd0fb2016417582d305b24acc8f182f080b3005c01f87d900521a7c02c80a5080a03ac8f389ab13464ce48e594ad00ca627c643825b1905019600485c72d39016600480290b8e01646028c7507fe17f41bd4059805201aa01fc0090052171c01f805901562fca02cc7c3014a101407591e73226268c39f91cb300e31d201fc28900531a7c0148035267e26448e58405001200d42e38059291500a600483af0d3e) (ReplayFast.packedGroup 4 0xd4202800700aa094c05480ad009627cc29581ef15c20e52003c001001a002400b8011006a602402a805f000612a402b8007300e26d412980bf252204242d681ef02da51bc1ca4011801201cc05e86ef0029003e00685f51699003600b80090b9a000c2e38021001a00440a680550f864ea44d192ab0c4e01140078333249e00a4a938bdf0766004c15c801900b6000200cc009007201547d3917522f6122c00084a904061bbcb6340118012005c1998029004218ec5ef803e801b004400b81c1001200a431f8bdf00190046007802300520ccc012924f003200741c882d50052010c1998011004e2f7c15c4027801204f42e681b31eba59c40dd8f188023002409e819d03363d74008853f1dee3d347958039004200dc75e8f5b1ebe3cf436e401d801204f400e8009027a171c013880b337636ba013c01700120ccc92785c7005200841c183b317be66ec15c808e8033002409e80c50032007627f819d016d0066004813d0666010c00c880b0572377c0e28e7080330024014800f0722010c2e680030666493c09e85c7004a008c0158019038a06dc013815b003a26ca013c00900aa1f0c9d489a325564bb400040198012005c021801900420ccc837802d02b642f41138215006209ccbd68207005e009c1f540318072005c02393711f0a)) (q (ReplayFast.packedGroup 2 0x2002c0050016001c008805f00061fbc000804d2752268c3af805280170034008805f00061c645b0801b1346472c00f8405295e50dc0074005801a0024008800500922d8400f803d00c6002a002c0170012001400983950ac20ef409e81a9033a315a009c009007604f4034401180e200040068009002e) (ReplayFast.packedGroup 0 0x485c70022017c0018005017a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40891 : (runProg 6 (evenMask 217) (s40891,get4 s40891 0) p40891).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4471 := (m.poolC true [37, 38] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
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
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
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
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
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
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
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
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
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
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h30 h32 h42 h64 h78 h87 h96 h103 h106 h110 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u23 := (R u87 Z1129 87)
  have u46 := (R u110 Z2348 110)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s40891 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u57 (R u53 Z3122 53) 57),Z7259,(R u1 Z4 1)⟩,⟨(R u1 Z825 1),Z4340,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u32 (R u15 Z1559 15) 32),(R Z5556 u124 124),(R u32 (R u15 Z1559 15) 32),(R u32 (R u15 Z1559 15) 32)⟩,⟨Z2430,Z6366,Z2430,Z2430⟩⟩,⟨⟨(R u68 Z169 68),Z3380,Z7435,(R u68 Z169 68)⟩,⟨(R u53 Z1032 53),(R (R Z4585 u42 42) u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1828 4),(R Z5738 u103 103),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2621,Z6582,Z2621,Z2621⟩⟩,⟨⟨(R u1 Z396 1),Z3633,Z7615,(R u1 Z396 1)⟩,⟨(R Z1205 u23 23),Z5136,(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2042,(R Z5836 u124 124),Z2042,Z2042⟩,⟨(R u117 Z2748 117),Z6905,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u78 Z633 78),Z3830,(R (R Z7767 u30 30) u64 64),(R u78 Z633 78)⟩,⟨Z1372,Z5410,Z1372,Z1372⟩,⟨Z2248,Z6146,Z2248,Z2248⟩,⟨Z2909,(R Z7035 u64 64),Z2909,Z2909⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3211,(R Z7292 u64 64),(R u65 Z26 65)⟩,⟨Z892,(R Z4471 u103 103),Z892,Z892⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R Z5660 u103 103) u124 124),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6442,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z213 65),Z3467,Z7456,(R u65 Z213 65)⟩,⟨(R Z1100 u30 30),Z4636,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u68 Z1864 68),(R (R Z5759 u42 42) u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2667,(R Z6652 u64 64),Z2667,Z2667⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),Z3690,Z7655,(R (R Z465 u14 14) u42 42)⟩,⟨(R u121 Z1268 121),(R Z5169 u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2078 u103 103),(R Z5914 u30 30),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u117 Z2781 117),Z6929,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u78 Z690 78),Z3868,Z7821,(R u78 Z690 78)⟩,⟨Z1393,(R Z5457 u103 103),Z1393,Z1393⟩,⟨Z2295,Z6214,Z2295,Z2295⟩,⟨(R u121 Z2933 121),Z7119,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3260,Z7350,(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z942 u23 23),(R Z4536 u103 103),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z1718,Z5692,Z1718,Z1718⟩,⟨Z2497,(R Z6493 u30 30),Z2497,Z2497⟩⟩,⟨⟨(R u78 Z274 78),Z3531,Z7480,(R u78 Z274 78)⟩,⟨Z1125,(R Z4684 u124 124),Z1125,Z1125⟩,⟨(R Z1945 u46 46),(R (R Z5775 u42 42) u106 106),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2693,(R Z6730 u64 64),Z2693,Z2693⟩⟩,⟨⟨(R Z545 u79 79),Z3739,Z7699,(R Z545 u79 79)⟩,⟨Z1316,(R Z5352 u103 103),Z1316,Z1316⟩,⟨Z2191,Z6010,Z2191,Z2191⟩,⟨(R u117 Z2833 117),Z6965,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u15 Z712 15),(R (R Z3935 u42 42) u106 106),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R Z1444 u124 124),Z5492,(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨Z2347,Z6262,Z2347,Z2347⟩,⟨(R u57 Z2951 57),Z7177,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3323,(R Z7396 u64 64),(R u4 Z152 4)⟩,⟨(R u4 Z986 4),(R (R Z4565 u42 42) u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1787,(R (R (R Z5715 u42 42) u103 103) u106 106),Z1787,Z1787⟩,⟨Z2581,(R Z6541 u30 30),Z2581,Z2581⟩⟩,⟨⟨(R u4 Z352 4),Z3587,(R Z7538 u64 64),(R u4 Z352 4)⟩,⟨(R u87 Z1172 87),Z5080,(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨(R u110 Z1967 110),(R Z5793 u124 124),(R u110 Z1967 110),(R u110 Z1967 110)⟩,⟨(R u53 Z2725 53),Z6826,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z583 68),Z3787,(R Z7734 u30 30),(R u68 Z583 68)⟩,⟨Z1337,(R (R (R Z5379 u42 42) u106 106) u124 124),Z1337,Z1337⟩,⟨Z2223,Z6074,Z2223,Z2223⟩,⟨Z2893,(R (R Z7000 u30 30) u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u15 Z730 15),Z4187,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1499,(R (R Z5539 u103 103) u124 124),Z1499,Z1499⟩,⟨Z2407,Z6314,Z2407,Z2407⟩,⟨(R u57 Z3014 57),(R Z7201 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u121 (R u117 Z3148 117) 121),Z7269,(R u1 Z11 1)⟩,⟨(R u65 Z845 65),Z4354,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1566,Z5568,Z1566,Z1566⟩,⟨(R Z2450 u79 79),Z6382,(R Z2450 u79 79),(R Z2450 u79 79)⟩⟩,⟨⟨(R u68 Z173 68),Z3413,Z7441,(R u68 Z173 68)⟩,⟨(R u117 Z1056 117),Z4592,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1836 4),(R Z5746 u103 103),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2639,(R Z6598 u64 64),Z2639,Z2639⟩⟩,⟨⟨(R u65 Z421 65),Z3641,(R Z7626 u64 64),(R u65 Z421 65)⟩,⟨(R u87 Z1215 87),(R (R Z5145 u103 103) u124 124),(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨Z2047,Z5843,Z2047,Z2047⟩,⟨Z2753,Z6910,Z2753,Z2753⟩⟩,⟨⟨(R Z651 u79 79),Z3837,Z7782,(R Z651 u79 79)⟩,⟨Z1376,Z5417,Z1376,Z1376⟩,⟨Z2261,(R Z6166 u64 64),Z2261,Z2261⟩,⟨(R u57 Z2916 57),Z7048,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3235 u64 64),Z7298,(R u65 Z30 65)⟩,⟨Z901,(R (R Z4476 u42 42) u106 106),Z901,Z901⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R Z5664 u42 42) u106 106),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨(R u110 Z2484 110),(R Z6453 u30 30),(R u110 Z2484 110),(R u110 Z2484 110)⟩⟩,⟨⟨Z225,Z3489,Z7465,Z225⟩,⟨Z1108,Z4648,Z1108,Z1108⟩,⟨(R u53 Z1879 53),(R (R Z5763 u42 42) u106 106),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2671,(R Z6670 u64 64),Z2671,Z2671⟩⟩,⟨⟨(R Z490 u106 106),Z3718,(R Z7672 u64 64),(R Z490 u106 106)⟩,⟨(R u121 Z1276 121),Z5182,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2082,Z5966,Z2082,Z2082⟩,⟨(R u117 Z2785 117),Z6935,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u110 (R u78 Z694 78) 110),Z3876,(R Z7826 u64 64),(R u110 (R u78 Z694 78) 110)⟩,⟨(R u32 Z1400 32),(R (R Z5464 u42 42) u106 106),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R Z2319 u46 46),(R Z6230 u64 64),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u121 Z2938 121),(R (R Z7136 u30 30) u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3293,(R Z7357 u30 30),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u87 Z954 87),(R Z4548 u103 103),(R u87 Z954 87),(R u87 Z954 87)⟩,⟨(R Z1738 u42 42),Z5698,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2505,Z6506,Z2505,Z2505⟩⟩,⟨⟨(R Z304 u23 23),Z3563,(R Z7487 u64 64),(R Z304 u23 23)⟩,⟨(R u87 Z1156 87),Z4696,(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨Z1951,(R (R Z5779 u42 42) u106 106),Z1951,Z1951⟩,⟨Z2704,Z6749,Z2704,Z2704⟩⟩,⟨⟨(R u4 Z554 4),Z3759,(R Z7704 u64 64),(R u4 Z554 4)⟩,⟨Z1325,Z5357,Z1325,Z1325⟩,⟨Z2198,Z6030,Z2198,Z2198⟩,⟨(R u117 (R u87 Z2845 87) 117),Z6979,(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R u15 Z716 15),(R (R Z4150 u42 42) u106 106),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R Z1469 u30 30),(R Z5506 u124 124),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u110 (R u78 Z2383 78) 110),Z6282,(R u110 (R u78 Z2383 78) 110),(R u110 (R u78 Z2383 78) 110)⟩,⟨(R u121 Z2979 121),Z7183,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3339,Z7405,(R u4 Z156 4)⟩,⟨Z992,(R (R Z4569 u42 42) u106 106),Z992,Z992⟩,⟨Z1791,(R Z5721 u103 103),Z1791,Z1791⟩,⟨Z2599,(R Z6549 u30 30),Z2599,Z2599⟩⟩,⟨⟨(R u68 Z366 68),Z3594,(R Z7565 u64 64),(R u68 Z366 68)⟩,⟨(R u87 Z1177 87),(R (R Z5092 u42 42) u106 106),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1984,Z5800,Z1984,Z1984⟩,⟨(R u53 Z2731 53),(R Z6845 u30 30),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z590 68),Z3794,(R Z7739 u30 30),(R u68 Z590 68)⟩,⟨Z1341,Z5391,Z1341,Z1341⟩,⟨Z2228,Z6094,Z2228,Z2228⟩,⟨Z2897,(R Z7008 u64 64),Z2897,Z2897⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R (R Z4274 u42 42) u106 106),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u78 Z1534 78),(R (R Z5543 u42 42) u106 106),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u15 Z2411 15),Z6326,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨(R u121 Z3038 121),(R Z7228 u30 30),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3180 u30 30) u64 64),Z7278,(R u1 Z15 1)⟩,⟨Z864,(R (R Z4381 u42 42) u106 106),Z864,Z864⟩,⟨Z1592,(R Z5581 u124 124),Z1592,Z1592⟩,⟨Z2454,Z6406,Z2454,Z2454⟩⟩,⟨⟨(R u1 Z180 1),Z3420,(R Z7446 u30 30),(R u1 Z180 1)⟩,⟨(R u117 (R u87 Z1064 87) 117),Z4608,(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨(R u68 Z1851 68),(R (R Z5751 u103 103) u124 124),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2649,Z6618,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z428 65),Z3647,Z7640,(R u65 Z428 65)⟩,⟨(R Z1234 u96 96),(R (R Z5151 u42 42) u106 106),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2055,Z5856,Z2055,Z2055⟩,⟨(R u53 Z2757 53),Z6915,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u110 (R u78 Z682 78) 110),Z3858,(R Z7790 u64 64),(R u110 (R u78 Z682 78) 110)⟩,⟨Z1384,Z5422,Z1384,Z1384⟩,⟨(R Z2268 u42 42),Z6182,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u57 Z2921 57),Z7071,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3244,(R Z7306 u64 64),(R u65 Z34 65)⟩,⟨Z913,Z4500,Z913,Z913⟩,⟨(R u65 Z1689 65),(R (R Z5668 u42 42) u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2489,Z6462,Z2489,Z2489⟩⟩,⟨⟨(R Z249 u14 14),Z3498,Z7469,(R Z249 u14 14)⟩,⟨Z1116,Z4660,Z1116,Z1116⟩,⟨(R u117 Z1905 117),(R (R Z5767 u42 42) u106 106),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2677,Z6702,Z2677,Z2677⟩⟩,⟨⟨Z517,Z3726,(R Z7686 u64 64),Z517⟩,⟨Z1282,(R Z5191 u124 124),Z1282,Z1282⟩,⟨(R u57 Z2102 57),Z5982,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u117 Z2789 117),Z6940,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u110 (R u78 Z698 78) 110),Z3880,Z7834,(R u110 (R u78 Z698 78) 110)⟩,⟨(R u32 Z1412 32),(R (R Z5468 u42 42) u106 106),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u110 Z2323 110),Z6238,(R u110 Z2323 110),(R u110 Z2323 110)⟩,⟨(R u121 Z2942 121),Z7160,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z3312 u96 96) u124 124),Z7365,(R u68 (R u65 Z116 65) 68)⟩,⟨Z967,(R (R Z4556 u42 42) u106 106),Z967,Z967⟩,⟨(R Z1760 u106 106),(R Z5705 u124 124),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6526,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u4 Z335 4),Z3570,(R Z7511 u64 64),(R u4 Z335 4)⟩,⟨(R u87 Z1161 87),Z4719,(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z1957,(R (R (R Z5783 u42 42) u106 106) u124 124),Z1957,Z1957⟩,⟨Z2715,Z6776,Z2715,Z2715⟩⟩,⟨⟨(R u4 Z561 4),Z3763,Z7720,(R u4 Z561 4)⟩,⟨Z1329,(R Z5367 u103 103),Z1329,Z1329⟩,⟨Z2214,Z6046,Z2214,Z2214⟩,⟨(R Z2880 u64 64),Z6985,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u15 Z720 15),Z4171,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z1473,(R (R Z5522 u42 42) u106 106),Z1473,Z1473⟩,⟨(R u110 (R u78 Z2394 78) 110),(R Z6292 u64 64),(R u110 (R u78 Z2394 78) 110),(R u110 (R u78 Z2394 78) 110)⟩,⟨(R u57 Z3000 57),Z7190,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3353,(R Z7413 u30 30),(R u68 Z161 68)⟩,⟨(R u68 Z1006 68),(R (R Z4576 u42 42) u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1814 u103 103),(R Z5725 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2607,(R Z6560 u30 30),Z2607,Z2607⟩⟩,⟨⟨(R u68 Z373 68),Z3614,(R Z7577 u64 64),(R u68 Z373 68)⟩,⟨(R u87 Z1181 87),Z5106,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2001,(R Z5815 u124 124),Z2001,Z2001⟩,⟨(R u117 Z2737 117),(R Z6877 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u15 Z613 15),Z3801,(R (R Z7753 u30 30) u64 64),(R u15 Z613 15)⟩,⟨Z1358,Z5397,Z1358,Z1358⟩,⟨Z2235,Z6106,Z2235,Z2235⟩,⟨Z2901,Z7020,Z2901,Z2901⟩⟩,⟨⟨(R u32 Z778 32),Z4308,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1544,(R (R Z5547 u42 42) u106 106),Z1544,Z1544⟩,⟨Z2415,Z6342,Z2415,Z2415⟩,⟨Z3062,(R Z7238 u30 30),Z3062,Z3062⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u110 Z3198 110),Z7285,(R u65 Z21 65)⟩,⟨Z882,Z4408,Z882,Z882⟩,⟨(R u32 Z1611 32),(R (R (R Z5653 u42 42) u103 103) u106 106),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2472,Z6418,Z2472,Z2472⟩⟩,⟨⟨(R u65 Z206 65),Z3430,(R Z7451 u30 30),(R u65 Z206 65)⟩,⟨Z1076,Z4620,Z1076,Z1076⟩,⟨(R u68 Z1859 68),(R (R Z5755 u42 42) u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2662,Z6634,Z2662,Z2662⟩⟩,⟨⟨Z440,Z3675,(R Z7646 u30 30),Z440⟩,⟨(R u57 Z1248 57),(R (R Z5156 u42 42) u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2072,(R Z5866 u124 124),Z2072,Z2072⟩,⟨(R u53 Z2761 53),(R Z6922 u30 30),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u78 Z686 78),Z3862,(R Z7807 u64 64),(R u78 Z686 78)⟩,⟨Z1389,(R (R Z5444 u42 42) u106 106),Z1389,Z1389⟩,⟨(R (R Z2291 u106 106) u124 124),(R Z6194 u30 30),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R u57 Z2929 57),Z7077,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3256,(R Z7342 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨Z917,(R (R (R Z4516 u42 42) u103 103) u106 106),Z917,Z917⟩,⟨(R u65 Z1700 65),Z5676,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u110 Z2493 110),Z6484,(R u110 Z2493 110),(R u110 Z2493 110)⟩⟩,⟨⟨(R u78 Z262 78),Z3506,Z7474,(R u78 Z262 78)⟩,⟨Z1121,Z4674,Z1121,Z1121⟩,⟨(R Z1919 u103 103),(R (R (R Z5771 u42 42) u106 106) u124 124),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨Z2684,(R Z6712 u64 64),Z2684,Z2684⟩⟩,⟨⟨(R Z540 u79 79),Z3733,(R Z7691 u30 30),(R Z540 u79 79)⟩,⟨(R Z1311 u30 30),Z5319,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u121 Z2126 121),Z5994,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u53 Z2809 53),(R Z6945 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u15 Z708 15),Z3884,(R Z7842 u64 64),(R u15 Z708 15)⟩,⟨Z1423,(R (R Z5472 u42 42) u106 106),Z1423,Z1423⟩,⟨(R u110 Z2330 110),(R Z6253 u30 30),(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z2946,(R Z7172 u64 64),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z3316 u96 96) u124 124),Z7383,(R u4 Z145 4)⟩,⟨(R u4 Z978 4),(R (R Z4560 u42 42) u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1764 u106 106),(R (R (R Z5711 u42 42) u103 103) u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6534 u30 30),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u4 Z345 4),Z3577,(R Z7521 u64 64),(R u4 Z345 4)⟩,⟨(R u87 Z1165 87),Z5076,(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z1963,(R (R (R Z5787 u42 42) u106 106) u124 124),Z1963,Z1963⟩,⟨(R u53 Z2721 53),Z6784,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z574 68),Z3778,(R Z7726 u64 64),(R u68 Z574 68)⟩,⟨Z1333,(R (R Z5374 u42 42) u106 106),Z1333,Z1333⟩,⟨Z2219,(R Z6061 u30 30),Z2219,Z2219⟩,⟨(R Z2885 u64 64),(R Z6995 u30 30),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u15 Z724 15),(R Z4179 u124 124),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨Z1495,(R (R (R Z5532 u42 42) u103 103) u106 106),Z1495,Z1495⟩,⟨Z2403,Z6306,Z2403,Z2403⟩,⟨(R u57 Z3010 57),Z7196,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3372,(R Z7424 u30 30),(R u68 Z165 68)⟩,⟨(R u68 Z1013 68),(R (R Z4581 u42 42) u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1818,(R Z5731 u103 103),Z1818,Z1818⟩,⟨Z2611,(R (R Z6566 u30 30) u64 64),Z2611,Z2611⟩⟩,⟨⟨Z384,Z3619,(R Z7595 u30 30),Z384⟩,⟨(R u32 Z1197 32),Z5129,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2033,(R Z5829 u124 124),Z2033,Z2033⟩,⟨(R u117 Z2742 117),Z6898,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z619,Z3826,(R (R Z7758 u30 30) u64 64),Z619⟩,⟨Z1365,(R Z5405 u124 124),Z1365,Z1365⟩,⟨Z2239,(R Z6129 u30 30),Z2239,Z2239⟩,⟨Z2905,(R Z7026 u64 64),Z2905,Z2905⟩⟩,⟨⟨Z811,Z4324,Z811,Z811⟩,⟨Z1553,Z5551,Z1553,Z1553⟩,⟨(R u15 Z2419 15),Z6354,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨(R Z3074 u64 64),(R Z7247 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u57 (R u53 Z3123 53) 57),Z7260,(R u1 Z6 1)⟩,⟨Z833,Z4344,Z833,Z833⟩,⟨(R u32 Z1560 32),Z5562,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2433,Z6370,Z2433,Z2433⟩⟩,⟨⟨(R u68 Z170 68),Z3382,Z7437,(R u68 Z170 68)⟩,⟨(R u53 Z1041 53),(R (R Z4586 u42 42) u106 106),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u4 Z1831 4),(R (R Z5740 u103 103) u124 124),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2623,Z6590,Z2623,Z2623⟩⟩,⟨⟨(R u1 Z398 1),Z3635,(R Z7617 u64 64),(R u1 Z398 1)⟩,⟨(R u87 Z1209 87),(R (R (R Z5138 u42 42) u103 103) u106 106),(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨Z2044,Z5837,Z2044,Z2044⟩,⟨(R u117 Z2749 117),Z6906,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u78 Z634 78),Z3831,(R (R Z7768 u30 30) u64 64),(R u78 Z634 78)⟩,⟨Z1373,Z5411,Z1373,Z1373⟩,⟨Z2250,Z6150,Z2250,Z2250⟩,⟨Z2910,(R Z7036 u64 64),Z2910,Z2910⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3232 u64 64),Z7295,(R u65 Z27 65)⟩,⟨Z895,(R Z4472 u103 103),Z895,Z895⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R Z5661 u103 103),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨(R u110 Z2481 110),(R Z6446 u64 64),(R u110 Z2481 110),(R u110 Z2481 110)⟩⟩,⟨⟨(R u65 Z214 65),Z3477,Z7458,(R u65 Z214 65)⟩,⟨Z1103,(R Z4640 u124 124),Z1103,Z1103⟩,⟨Z1865,(R (R Z5760 u42 42) u106 106),Z1865,Z1865⟩,⟨Z2668,Z6654,Z2668,Z2668⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z3691,Z7657,(R (R Z466 u14 14) u42 42)⟩,⟨(R u121 Z1270 121),Z5170,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2079 u103 103),Z5954,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u117 Z2782 117),(R Z6931 u64 64),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u110 (R u78 Z691 78) 110),Z3873,(R Z7822 u64 64),(R u110 (R u78 Z691 78) 110)⟩,⟨Z1394,(R Z5459 u103 103),Z1394,Z1394⟩,⟨Z2308,Z6222,Z2308,Z2308⟩,⟨(R u121 Z2934 121),Z7123,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3261,(R Z7352 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z943 u23 23),(R Z4538 u103 103),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R Z1734 u42 42),Z5693,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2498,(R Z6494 u30 30),Z2498,Z2498⟩⟩,⟨⟨Z277,Z3546,Z7481,Z277⟩,⟨Z1126,Z4688,Z1126,Z1126⟩,⟨(R Z1946 u46 46),(R (R (R Z5776 u42 42) u106 106) u124 124),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2695,Z6733,Z2695,Z2695⟩⟩,⟨⟨Z546,Z3741,Z7700,Z546⟩,⟨Z1317,(R (R Z5353 u42 42) u106 106),Z1317,Z1317⟩,⟨Z2193,Z6018,Z2193,Z2193⟩,⟨(R u117 Z2834 117),Z6968,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u15 Z713 15),Z3955,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R (R Z1445 u96 96) u124 124),Z5494,(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨(R u110 Z2376 110),Z6266,(R u110 Z2376 110),(R u110 Z2376 110)⟩,⟨(R u57 Z2953 57),(R Z7178 u30 30),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3325,(R Z7397 u64 64),(R u4 Z153 4)⟩,⟨(R u4 Z987 4),(R (R Z4566 u42 42) u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1788,(R (R (R Z5716 u42 42) u103 103) u106 106),Z1788,Z1788⟩,⟨Z2582,(R Z6542 u30 30),Z2582,Z2582⟩⟩,⟨⟨(R u4 Z353 4),Z3589,(R Z7551 u64 64),(R u4 Z353 4)⟩,⟨(R u87 Z1174 87),Z5081,(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨(R u110 Z1968 110),Z5794,(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u53 Z2726 53),(R Z6828 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z586 68),Z3789,(R Z7735 u30 30),(R u68 Z586 68)⟩,⟨Z1338,(R (R Z5380 u42 42) u106 106),Z1338,Z1338⟩,⟨Z2224,Z6078,Z2224,Z2224⟩,⟨Z2894,Z7003,Z2894,Z2894⟩⟩,⟨⟨(R u15 Z731 15),Z4188,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1531,(R Z5540 u103 103),Z1531,Z1531⟩,⟨(R u15 Z2408 15),Z6316,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨(R u57 Z3015 57),Z7212,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u121 (R u117 Z3149 117) 121),Z7272,(R u1 Z12 1)⟩,⟨(R u65 Z849 65),Z4356,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u15 Z1569 15),Z5570,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R (R Z2451 u79 79) u103 103),Z6394,(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩⟩,⟨⟨(R u68 Z174 68),Z3415,Z7442,(R u68 Z174 68)⟩,⟨(R u117 Z1058 117),Z4596,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1837 4),(R Z5748 u103 103),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2645,Z6602,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z422 65),Z3642,(R Z7631 u64 64),(R u65 Z422 65)⟩,⟨(R u87 Z1218 87),(R (R Z5148 u42 42) u106 106),(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨Z2050,Z5845,Z2050,Z2050⟩,⟨(R u53 Z2754 53),Z6911,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u78 Z679 78),Z3840,Z7784,(R u78 Z679 78)⟩,⟨Z1377,Z5419,Z1377,Z1377⟩,⟨(R Z2264 u42 42),Z6170,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u57 Z2917 57),Z7050,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3237,Z7301,(R u65 Z31 65)⟩,⟨Z903,Z4488,Z903,Z903⟩,⟨Z1659,(R (R Z5665 u42 42) u106 106),Z1659,Z1659⟩,⟨Z2485,(R Z6454 u30 30),Z2485,Z2485⟩⟩,⟨⟨Z228,Z3491,Z7466,Z228⟩,⟨Z1113,Z4652,Z1113,Z1113⟩,⟨(R u53 Z1883 53),(R (R Z5764 u42 42) u106 106),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨Z2672,Z6678,Z2672,Z2672⟩⟩,⟨⟨Z493,Z3719,Z7675,Z493⟩,⟨(R u121 Z1277 121),Z5185,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2083,Z5970,Z2083,Z2083⟩,⟨(R u117 Z2786 117),(R Z6936 u30 30),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u78 Z695 78),Z3877,Z7830,(R u78 Z695 78)⟩,⟨(R u32 Z1401 32),(R (R Z5465 u42 42) u106 106),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R Z2320 u46 46),(R Z6232 u64 64),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u121 Z2939 121),(R Z7144 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3298,(R Z7359 u30 30),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u87 Z956 87),(R Z4552 u103 103),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨Z1741,(R Z5699 u124 124),Z1741,Z1741⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6510,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u87 Z310 87),Z3564,(R Z7488 u64 64),(R u87 Z310 87)⟩,⟨(R u87 Z1157 87),(R Z4700 u124 124),(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨(R u110 Z1952 110),(R (R (R Z5780 u42 42) u106 106) u124 124),(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨Z2705,Z6761,Z2705,Z2705⟩⟩,⟨⟨(R u4 Z555 4),Z3760,(R Z7711 u64 64),(R u4 Z555 4)⟩,⟨Z1326,Z5359,Z1326,Z1326⟩,⟨Z2206,Z6034,Z2206,Z2206⟩,⟨(R u117 (R u87 Z2847 87) 117),(R Z6981 u64 64),(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨(R u15 Z717 15),(R (R Z4151 u42 42) u106 106),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R Z1470 u30 30),(R Z5507 u124 124),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u110 (R u78 Z2384 78) 110),Z6284,(R u110 (R u78 Z2384 78) 110),(R u110 (R u78 Z2384 78) 110)⟩,⟨(R u121 Z2981 121),Z7185,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3341,Z7408,(R u4 Z157 4)⟩,⟨(R u68 Z999 68),(R (R Z4570 u42 42) u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1799,(R (R Z5722 u103 103) u124 124),Z1799,Z1799⟩,⟨Z2600,(R Z6550 u30 30),Z2600,Z2600⟩⟩,⟨⟨(R u68 Z367 68),Z3595,(R Z7566 u64 64),(R u68 Z367 68)⟩,⟨(R u87 Z1178 87),Z5103,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1986,Z5801,Z1986,Z1986⟩,⟨(R u53 Z2732 53),(R (R Z6847 u30 30) u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z592 68),Z3797,(R (R Z7740 u30 30) u64 64),(R u68 Z592 68)⟩,⟨Z1343,Z5393,Z1343,Z1343⟩,⟨Z2230,(R Z6098 u64 64),Z2230,Z2230⟩,⟨Z2898,(R Z7015 u64 64),Z2898,Z2898⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4275 u42 42) u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1535,(R (R Z5544 u42 42) u106 106),Z1535,Z1535⟩,⟨Z2412,Z6330,Z2412,Z2412⟩,⟨(R u121 Z3039 121),Z7233,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z3181 u30 30) u46 46) u64 64),Z7280,(R u1 Z17 1)⟩,⟨Z871,(R (R Z4382 u42 42) u106 106),Z871,Z871⟩,⟨(R u87 Z1594 87),Z5583,(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨Z2459,(R Z6409 u30 30),Z2459,Z2459⟩⟩,⟨⟨(R u1 Z182 1),Z3422,(R Z7447 u30 30),(R u1 Z182 1)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R Z4609 u124 124),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨(R u68 Z1853 68),(R Z5752 u103 103),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2659,Z6622,Z2659,Z2659⟩⟩,⟨⟨(R u65 Z430 65),Z3649,Z7641,(R u65 Z430 65)⟩,⟨Z1235,(R (R Z5153 u42 42) u106 106),Z1235,Z1235⟩,⟨Z2056,Z5859,Z2056,Z2056⟩,⟨(R u53 Z2758 53),(R Z6916 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u78 Z683 78),Z3859,(R Z7795 u64 64),(R u78 Z683 78)⟩,⟨Z1386,(R Z5428 u124 124),Z1386,Z1386⟩,⟨Z2273,Z6186,Z2273,Z2273⟩,⟨(R u57 Z2922 57),(R Z7072 u30 30),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩⟩,⟨⟨⟨Z35,Z3245,(R Z7333 u30 30),Z35⟩,⟨Z914,(R Z4504 u124 124),Z914,Z914⟩,⟨(R u65 Z1692 65),(R (R (R Z5669 u42 42) u106 106) u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2490,Z6466,Z2490,Z2490⟩⟩,⟨⟨(R Z250 u14 14),Z3500,Z7471,(R Z250 u14 14)⟩,⟨Z1117,Z4667,Z1117,Z1117⟩,⟨(R u117 Z1907 117),(R (R Z5768 u42 42) u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2678,(R Z6706 u64 64),Z2678,Z2678⟩⟩,⟨⟨Z523,Z3729,(R Z7687 u64 64),Z523⟩,⟨Z1288,Z5192,Z1288,Z1288⟩,⟨(R u121 Z2121 121),Z5986,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2806,Z6941,Z2806,Z2806⟩⟩,⟨⟨(R u78 Z699 78),Z3881,(R Z7836 u64 64),(R u78 Z699 78)⟩,⟨(R u32 Z1413 32),(R (R Z5469 u42 42) u106 106),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u110 Z2325 110),Z6242,(R u110 Z2325 110),(R u110 Z2325 110)⟩,⟨(R u121 Z2943 121),(R Z7162 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z3313 u96 96) u124 124),Z7367,(R u68 (R u65 Z117 65) 68)⟩,⟨Z970,(R (R Z4557 u42 42) u106 106),Z970,Z970⟩,⟨Z1761,(R (R (R Z5708 u42 42) u103 103) u106 106),Z1761,Z1761⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6529 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u4 Z339 4),Z3572,(R Z7512 u30 30),(R u4 Z339 4)⟩,⟨(R u87 Z1162 87),(R Z4724 u124 124),(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨(R u110 Z1959 110),(R (R Z5784 u42 42) u106 106),(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R Z2716 u124 124),Z6779,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u4 Z563 4),Z3764,Z7721,(R u4 Z563 4)⟩,⟨Z1330,(R Z5368 u103 103),Z1330,Z1330⟩,⟨Z2215,Z6050,Z2215,Z2215⟩,⟨(R Z2881 u64 64),Z6989,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u15 Z721 15),Z4172,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨Z1474,Z5525,Z1474,Z1474⟩,⟨(R u110 (R Z2395 u106 106) 110),Z6294,(R u110 (R Z2395 u106 106) 110),(R u110 (R Z2395 u106 106) 110)⟩,⟨(R u57 Z3001 57),Z7191,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3355,Z7420,(R u68 Z162 68)⟩,⟨(R u68 Z1008 68),(R (R (R Z4578 u42 42) u106 106) u124 124),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1815,(R Z5728 u103 103),Z1815,Z1815⟩,⟨Z2608,(R Z6561 u30 30),Z2608,Z2608⟩⟩,⟨⟨(R u68 Z377 68),Z3615,Z7586,(R u68 Z377 68)⟩,⟨Z1182,Z5111,Z1182,Z1182⟩,⟨Z2003,Z5816,Z2003,Z2003⟩,⟨(R u117 Z2738 117),Z6884,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u15 Z614 15),Z3803,(R Z7754 u30 30),(R u15 Z614 15)⟩,⟨Z1362,Z5399,Z1362,Z1362⟩,⟨Z2236,Z6110,Z2236,Z2236⟩,⟨Z2902,(R Z7021 u64 64),Z2902,Z2902⟩⟩,⟨⟨(R u78 Z797 78),Z4310,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u78 Z1545 78),(R (R (R Z5548 u42 42) u106 106) u124 124),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u15 Z2416 15),(R Z6346 u64 64),(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨Z3068,Z7239,Z3068,Z3068⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u110 Z3200 110),(R Z7286 u64 64),(R u65 Z22 65)⟩,⟨Z885,Z4416,Z885,Z885⟩,⟨(R u32 Z1612 32),(R Z5655 u103 103),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6422,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z207 65),Z3441,(R (R Z7452 u30 30) u64 64),(R u65 Z207 65)⟩,⟨Z1077,Z4624,Z1077,Z1077⟩,⟨(R u68 Z1860 68),(R (R Z5756 u42 42) u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2663,Z6642,Z2663,Z2663⟩⟩,⟨⟨(R Z461 u14 14),Z3677,(R Z7649 u30 30),(R Z461 u14 14)⟩,⟨(R u57 Z1250 57),Z5157,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2073,(R Z5867 u124 124),Z2073,Z2073⟩,⟨(R u53 Z2762 53),Z6923,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u110 (R u78 Z687 78) 110),Z3863,(R Z7811 u64 64),(R u110 (R u78 Z687 78) 110)⟩,⟨Z1390,(R Z5451 u124 124),Z1390,Z1390⟩,⟨(R (R Z2292 u106 106) u124 124),Z6202,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R u121 Z2930 121),Z7079,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3257,(R Z7343 u30 30),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z938 u23 23),(R Z4520 u103 103),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u65 Z1703 65),Z5683,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u110 Z2494 110),Z6486,(R u110 Z2494 110),(R u110 Z2494 110)⟩⟩,⟨⟨(R u78 Z263 78),Z3512,Z7476,(R u78 Z263 78)⟩,⟨Z1122,Z4676,Z1122,Z1122⟩,⟨Z1924,(R (R Z5772 u42 42) u106 106),Z1924,Z1924⟩,⟨Z2689,Z6716,Z2689,Z2689⟩⟩,⟨⟨(R Z541 u79 79),Z3735,(R Z7692 u30 30),(R Z541 u79 79)⟩,⟨Z1312,Z5325,Z1312,Z1312⟩,⟨(R u121 Z2128 121),Z5998,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u53 Z2817 53),(R Z6958 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u15 Z709 15),Z3885,(R Z7847 u64 64),(R u15 Z709 15)⟩,⟨(R Z1441 u96 96),Z5481,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2332,(R Z6254 u30 30),Z2332,Z2332⟩,⟨(R u57 Z2947 57),Z7173,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3317,Z7385,(R u4 Z146 4)⟩,⟨(R u4 Z980 4),(R (R Z4562 u42 42) u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1765,(R (R (R Z5712 u42 42) u103 103) u106 106),Z1765,Z1765⟩,⟨Z2560,(R Z6536 u30 30),Z2560,Z2560⟩⟩,⟨⟨(R u4 Z346 4),Z3579,(R Z7522 u30 30),(R u4 Z346 4)⟩,⟨(R u87 Z1166 87),(R Z5077 u103 103),(R u87 Z1166 87),(R u87 Z1166 87)⟩,⟨(R u110 Z1964 110),(R (R Z5788 u42 42) u106 106),(R u110 Z1964 110),(R u110 Z1964 110)⟩,⟨(R u53 Z2722 53),Z6787,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z577 68),Z3780,(R Z7731 u64 64),(R u68 Z577 68)⟩,⟨Z1334,(R (R Z5375 u42 42) u106 106),Z1334,Z1334⟩,⟨Z2220,(R Z6062 u30 30),Z2220,Z2220⟩,⟨Z2890,(R Z6996 u30 30),Z2890,Z2890⟩⟩,⟨⟨(R u15 Z725 15),Z4183,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨Z1496,(R Z5534 u103 103),Z1496,Z1496⟩,⟨Z2404,(R Z6309 u30 30),Z2404,Z2404⟩,⟨(R u57 Z3011 57),Z7197,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3373,Z7431,(R u68 Z166 68)⟩,⟨(R u68 Z1015 68),(R (R Z4582 u42 42) u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1822 4),(R Z5734 u103 103),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2613,(R (R Z6568 u30 30) u64 64),Z2613,Z2613⟩⟩,⟨⟨Z387,Z3620,(R (R Z7596 u30 30) u64 64),Z387⟩,⟨Z1198,Z5130,Z1198,Z1198⟩,⟨Z2036,Z5830,Z2036,Z2036⟩,⟨(R u117 Z2744 117),(R Z6900 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z624 u14 14),Z3827,(R Z7760 u30 30),(R Z624 u14 14)⟩,⟨Z1366,Z5407,Z1366,Z1366⟩,⟨Z2240,(R Z6130 u30 30),Z2240,Z2240⟩,⟨Z2906,Z7028,Z2906,Z2906⟩⟩,⟨⟨(R u1 Z814 1),(R Z4328 u103 103),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u32 Z1554 32),Z5552,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u15 Z2420 15),Z6358,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨(R Z3075 u64 64),(R Z7248 u30 30),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u121 (R u117 Z3136 117) 121),Z7262,(R u1 Z8 1)⟩,⟨(R u65 Z840 65),Z4346,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u32 (R u15 Z1563 15) 32),(R Z5563 u124 124),(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,⟨Z2439,Z6374,Z2439,Z2439⟩⟩,⟨⟨(R u68 Z171 68),Z3386,Z7438,(R u68 Z171 68)⟩,⟨(R u53 Z1043 53),(R (R Z4587 u42 42) u106 106),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u4 Z1833 4),(R Z5742 u103 103),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2634,Z6592,Z2634,Z2634⟩⟩,⟨⟨(R u65 Z415 65),Z3637,Z7620,(R u65 Z415 65)⟩,⟨(R u87 Z1211 87),(R Z5139 u103 103),(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨Z2045,Z5838,Z2045,Z2045⟩,⟨(R u117 Z2751 117),(R Z6907 u30 30),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u78 Z635 78),Z3833,(R Z7775 u64 64),(R u78 Z635 78)⟩,⟨Z1374,(R Z5412 u124 124),Z1374,Z1374⟩,⟨Z2252,Z6158,Z2252,Z2252⟩,⟨Z2911,Z7038,Z2911,Z2911⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3233 u64 64),Z7296,(R u65 Z28 65)⟩,⟨Z897,(R (R Z4473 u42 42) u106 106),Z897,Z897⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z5662 u103 103),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R u110 Z2482 110),(R Z6448 u64 64),(R u110 Z2482 110),(R u110 Z2482 110)⟩⟩,⟨⟨(R u65 Z218 65),Z3483,(R Z7460 u64 64),(R u65 Z218 65)⟩,⟨Z1104,Z4643,Z1104,Z1104⟩,⟨Z1871,(R (R Z5761 u42 42) u106 106),Z1871,Z1871⟩,⟨Z2669,Z6662,Z2669,Z2669⟩⟩,⟨⟨(R u78 Z472 78),Z3692,(R Z7659 u64 64),(R u78 Z472 78)⟩,⟨(R u121 Z1271 121),Z5174,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2080 u103 103),Z5958,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u117 Z2783 117),Z6933,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u78 Z692 78),Z3874,Z7824,(R u78 Z692 78)⟩,⟨(R u32 Z1395 32),(R (R Z5461 u103 103) u124 124),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R Z2316 u46 46),Z6224,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u121 Z2936 121),(R Z7128 u30 30),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨Z88,Z3263,(R Z7353 u30 30),Z88⟩,⟨(R u87 Z948 87),(R Z4540 u103 103),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨Z1735,Z5694,Z1735,Z1735⟩,⟨Z2499,Z6498,Z2499,Z2499⟩⟩,⟨⟨Z281,Z3547,(R Z7482 u64 64),Z281⟩,⟨Z1127,Z4692,Z1127,Z1127⟩,⟨(R Z1948 u46 46),(R (R Z5777 u42 42) u106 106),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2698,Z6740,Z2698,Z2698⟩⟩,⟨⟨(R u4 Z548 4),Z3756,Z7702,(R u4 Z548 4)⟩,⟨Z1319,Z5355,Z1319,Z1319⟩,⟨Z2194,Z6022,Z2194,Z2194⟩,⟨(R u117 (R u87 Z2836 87) 117),(R Z6970 u64 64),(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨(R u15 Z714 15),Z3971,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R (R Z1446 u96 96) u124 124),Z5499,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u110 Z2377 110),Z6270,(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨(R u57 Z2955 57),Z7179,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3331,Z7400,(R u4 Z154 4)⟩,⟨(R u4 Z989 4),(R (R Z4567 u42 42) u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1789,(R Z5717 u103 103),Z1789,Z1789⟩,⟨Z2585,(R Z6545 u30 30),Z2585,Z2585⟩⟩,⟨⟨(R u68 Z361 68),Z3591,(R Z7556 u64 64),(R u68 Z361 68)⟩,⟨(R u87 Z1175 87),Z5084,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1973,Z5795,Z1973,Z1973⟩,⟨(R u53 Z2728 53),(R Z6838 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z587 68),Z3791,(R Z7736 u30 30),(R u68 Z587 68)⟩,⟨Z1339,(R (R Z5381 u42 42) u106 106),Z1339,Z1339⟩,⟨Z2225,Z6082,Z2225,Z2225⟩,⟨Z2895,Z7004,Z2895,Z2895⟩⟩,⟨⟨Z758,Z4254,Z758,Z758⟩,⟨(R u78 Z1532 78),(R Z5541 u103 103),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2409,Z6318,Z2409,Z2409⟩,⟨(R u121 Z3036 121),Z7224,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3158,Z7275,(R u1 Z13 1)⟩,⟨(R u65 Z851 65),Z4364,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u15 Z1572 15),Z5571,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R (R Z2452 u79 79) u103 103),(R Z6398 u64 64),(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩⟩,⟨⟨Z175,Z3417,(R Z7443 u64 64),Z175⟩,⟨(R u117 Z1059 117),Z4600,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1838 4),(R Z5749 u103 103),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2646,Z6606,Z2646,Z2646⟩⟩,⟨⟨(R u65 Z424 65),Z3644,(R Z7632 u64 64),(R u65 Z424 65)⟩,⟨Z1221,(R (R Z5149 u42 42) u106 106),Z1221,Z1221⟩,⟨Z2052,Z5848,Z2052,Z2052⟩,⟨(R u53 Z2755 53),Z6912,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u78 Z680 78),Z3841,(R Z7786 u64 64),(R u78 Z680 78)⟩,⟨Z1379,(R Z5420 u103 103),Z1379,Z1379⟩,⟨(R Z2266 u42 42),Z6174,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u57 Z2918 57),Z7059,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3242,Z7302,(R u65 Z32 65)⟩,⟨Z908,Z4491,Z908,Z908⟩,⟨(R u1 Z1663 1),(R (R Z5666 u42 42) u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2487,(R Z6456 u30 30),Z2487,Z2487⟩⟩,⟨⟨Z238,Z3493,(R Z7467 u64 64),Z238⟩,⟨Z1114,Z4656,Z1114,Z1114⟩,⟨(R u53 Z1885 53),(R (R (R Z5765 u42 42) u106 106) u124 124),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2674,Z6682,Z2674,Z2674⟩⟩,⟨⟨(R u15 Z505 15),Z3722,(R Z7677 u64 64),(R u15 Z505 15)⟩,⟨(R u121 Z1279 121),Z5186,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2095 57),Z5974,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2787 117),Z6937,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u110 (R u78 Z696 78) 110),Z3878,(R Z7831 u64 64),(R u110 (R u78 Z696 78) 110)⟩,⟨(R u32 Z1405 32),(R (R Z5466 u42 42) u106 106),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2321,Z6234,Z2321,Z2321⟩,⟨(R u121 Z2940 121),(R Z7157 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3304,(R (R Z7361 u30 30) u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨Z958,(R (R Z4553 u42 42) u106 106),Z958,Z958⟩,⟨Z1744,Z5703,Z1744,Z1744⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6514,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z3566,Z7501,(R (R Z329 u79 79) u103 103)⟩,⟨(R u87 Z1158 87),Z4704,(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z1954,(R (R Z5781 u42 42) u106 106),Z1954,Z1954⟩,⟨(R Z2713 u124 124),Z6764,(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨(R u4 Z557 4),Z3761,(R Z7717 u64 64),(R u4 Z557 4)⟩,⟨Z1327,(R Z5365 u103 103),Z1327,Z1327⟩,⟨Z2207,Z6038,Z2207,Z2207⟩,⟨Z2859,(R Z6982 u30 30),Z2859,Z2859⟩⟩,⟨⟨(R u15 Z718 15),(R (R Z4152 u42 42) u106 106),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R Z1471 u30 30),Z5508,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u110 (R u78 Z2389 78) 110),Z6286,(R u110 (R u78 Z2389 78) 110),(R u110 (R u78 Z2389 78) 110)⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z7187 u64 64),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3351,(R Z7410 u64 64),(R u4 Z158 4)⟩,⟨(R u68 Z1002 68),(R (R Z4572 u42 42) u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1805,(R Z5723 u103 103),Z1805,Z1805⟩,⟨Z2601,(R Z6557 u30 30),Z2601,Z2601⟩⟩,⟨⟨(R u68 Z371 68),Z3596,Z7567,(R u68 Z371 68)⟩,⟨(R u87 Z1179 87),(R Z5104 u103 103),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1995,Z5806,Z1995,Z1995⟩,⟨(R u53 Z2735 53),(R Z6855 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z599,Z3799,(R Z7745 u30 30),Z599⟩,⟨Z1346,(R Z5394 u124 124),Z1346,Z1346⟩,⟨Z2233,(R Z6100 u64 64),Z2233,Z2233⟩,⟨Z2899,Z7016,Z2899,Z2899⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z4284,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u78 Z1536 78),(R (R Z5545 u42 42) u106 106),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2413,Z6338,Z2413,Z2413⟩,⟨(R u121 Z3040 121),Z7235,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z3182 u30 30) u46 46) u64 64),(R Z7282 u64 64),(R u1 Z18 1)⟩,⟨Z873,(R (R Z4383 u42 42) u106 106),Z873,Z873⟩,⟨(R u87 Z1597 87),(R Z5584 u124 124),(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨Z2461,(R Z6410 u30 30),Z2461,Z2461⟩⟩,⟨⟨(R u1 Z186 1),Z3424,(R Z7448 u30 30),(R u1 Z186 1)⟩,⟨(R u117 Z1067 117),(R Z4612 u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1854 68),(R (R Z5753 u42 42) u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2660,(R Z6626 u64 64),Z2660,Z2660⟩⟩,⟨⟨(R u65 Z431 65),Z3651,(R Z7642 u64 64),(R u65 Z431 65)⟩,⟨(R u57 Z1239 57),(R (R (R Z5154 u42 42) u106 106) u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2068,(R Z5861 u124 124),Z2068,Z2068⟩,⟨(R u53 Z2759 53),Z6917,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u78 Z684 78),Z3860,(R Z7796 u64 64),(R u78 Z684 78)⟩,⟨Z1387,Z5429,Z1387,Z1387⟩,⟨(R (R Z2289 u106 106) u124 124),Z6190,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u57 Z2927 57),Z7073,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3246,Z7338,(R u4 (R u1 Z36 1) 4)⟩,⟨Z915,Z4512,Z915,Z915⟩,⟨(R u65 Z1694 65),(R (R Z5670 u42 42) u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u110 Z2491 110),Z6470,(R u110 Z2491 110),(R u110 Z2491 110)⟩⟩,⟨⟨Z251,Z3501,Z7472,Z251⟩,⟨Z1118,Z4668,Z1118,Z1118⟩,⟨(R u117 Z1914 117),(R (R Z5769 u42 42) u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2680,(R Z6708 u64 64),Z2680,Z2680⟩⟩,⟨⟨Z529,Z3730,(R Z7688 u30 30),Z529⟩,⟨Z1302,(R Z5316 u103 103),Z1302,Z1302⟩,⟨(R u121 Z2123 121),(R Z5989 u30 30),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u53 Z2807 53),Z6943,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u15 Z706 15),Z3882,Z7840,(R u15 Z706 15)⟩,⟨Z1418,(R (R (R Z5470 u42 42) u106 106) u124 124),Z1418,Z1418⟩,⟨(R u110 Z2326 110),Z6246,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨(R u121 Z2944 121),Z7164,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z3314 u96 96),(R Z7369 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z973 4),(R (R Z4558 u42 42) u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1762 u106 106),(R (R (R Z5709 u42 42) u103 103) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6530 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u4 Z340 4),Z3574,Z7513,(R u4 Z340 4)⟩,⟨(R u87 Z1163 87),(R Z4728 u124 124),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨(R u110 Z1961 110),(R (R Z5785 u42 42) u106 106),(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨(R Z2717 u124 124),Z6782,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u4 Z564 4),Z3775,(R Z7722 u64 64),(R u4 Z564 4)⟩,⟨Z1331,(R (R Z5370 u103 103) u124 124),Z1331,Z1331⟩,⟨Z2216,Z6054,Z2216,Z2216⟩,⟨(R Z2883 u64 64),(R Z6991 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u15 Z722 15),Z4175,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1476,Z5528,Z1476,Z1476⟩,⟨Z2401,Z6298,Z2401,Z2401⟩,⟨(R u57 Z3002 57),(R Z7192 u30 30),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3357,Z7421,(R u68 Z163 68)⟩,⟨(R u68 Z1010 68),(R (R (R Z4579 u42 42) u106 106) u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1816 u103 103),(R (R Z5729 u103 103) u124 124),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2609,(R Z6562 u30 30),Z2609,Z2609⟩⟩,⟨⟨(R u68 Z378 68),Z3616,(R Z7587 u64 64),(R u68 Z378 68)⟩,⟨(R u32 Z1193 32),Z5113,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2030,Z5819,Z2030,Z2030⟩,⟨(R u117 Z2740 117),Z6886,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u15 Z615 15),Z3806,(R Z7756 u30 30),(R u15 Z615 15)⟩,⟨Z1363,Z5403,Z1363,Z1363⟩,⟨Z2237,Z6122,Z2237,Z2237⟩,⟨Z2903,Z7024,Z2903,Z2903⟩⟩,⟨⟨(R u78 Z799 78),Z4311,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u78 Z1546 78),(R (R Z5549 u42 42) u106 106),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u15 Z2417 15),(R Z6348 u64 64),(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3072,Z7243,Z3072,Z3072⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u110 Z3203 110),Z7290,(R u65 Z24 65)⟩,⟨Z887,Z4420,Z887,Z887⟩,⟨(R u32 Z1614 32),(R Z5657 u103 103),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6426,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z208 65),Z3446,Z7454,(R u65 Z208 65)⟩,⟨Z1088,Z4632,Z1088,Z1088⟩,⟨(R u68 Z1862 68),(R (R Z5757 u42 42) u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2665,Z6646,Z2665,Z2665⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z3684,(R Z7650 u30 30),(R (R Z462 u14 14) u42 42)⟩,⟨(R u57 Z1253 57),Z5163,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2076,Z5871,Z2076,Z2076⟩,⟨(R u53 Z2763 53),Z6926,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u110 (R u78 Z688 78) 110),Z3864,(R Z7817 u64 64),(R u110 (R u78 Z688 78) 110)⟩,⟨Z1391,(R (R (R Z5454 u42 42) u103 103) u106 106),Z1391,Z1391⟩,⟨(R Z2293 u124 124),Z6206,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u121 Z2931 121),(R Z7081 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3258,Z7344,(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z940 u23 23),(R Z4524 u103 103),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1706,(R Z5684 u124 124),Z1706,Z1706⟩,⟨(R u110 Z2495 110),(R Z6490 u64 64),(R u110 Z2495 110),(R u110 Z2495 110)⟩⟩,⟨⟨Z264,Z3527,Z7477,Z264⟩,⟨Z1123,Z4680,Z1123,Z1123⟩,⟨Z1928,(R (R Z5773 u42 42) u106 106),Z1928,Z1928⟩,⟨Z2690,(R Z6721 u30 30),Z2690,Z2690⟩⟩,⟨⟨Z543,Z3737,(R Z7694 u30 30),Z543⟩,⟨(R Z1313 u30 30),Z5326,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R Z2131 u106 106),Z6002,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u53 Z2818 53),(R Z6961 u30 30),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u15 Z710 15),Z3886,(R Z7848 u64 64),(R u15 Z710 15)⟩,⟨(R (R Z1442 u96 96) u124 124),(R Z5485 u124 124),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨Z2334,Z6258,Z2334,Z2334⟩,⟨(R u57 Z2948 57),Z7175,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3319,(R Z7387 u64 64),(R u4 Z147 4)⟩,⟨(R u4 Z982 4),(R (R Z4563 u42 42) u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1771,(R (R (R Z5713 u42 42) u103 103) u106 106),Z1771,Z1771⟩,⟨Z2573,(R Z6537 u30 30),Z2573,Z2573⟩⟩,⟨⟨(R u4 Z347 4),Z3581,(R Z7528 u30 30),(R u4 Z347 4)⟩,⟨(R u87 Z1167 87),(R (R Z5078 u42 42) u106 106),(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨(R u110 Z1965 110),Z5789,(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨(R u53 Z2723 53),Z6790,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u68 Z580 68),Z3784,(R Z7732 u64 64),(R u68 Z580 68)⟩,⟨Z1335,(R (R Z5376 u42 42) u106 106),Z1335,Z1335⟩,⟨Z2221,Z6066,Z2221,Z2221⟩,⟨Z2891,(R Z6998 u30 30),Z2891,Z2891⟩⟩,⟨⟨(R u15 Z728 15),Z4184,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1497,(R Z5535 u103 103),Z1497,Z1497⟩,⟨(R u15 Z2405 15),(R Z6310 u30 30),(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨(R u57 Z3012 57),Z7199,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3375,(R Z7433 u64 64),(R u68 Z167 68)⟩,⟨(R u68 Z1016 68),(R (R Z4583 u42 42) u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1825 4),(R Z5736 u103 103),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2618,Z6570,Z2618,Z2618⟩⟩,⟨⟨(R u1 Z389 1),Z3621,(R Z7604 u64 64),(R u1 Z389 1)⟩,⟨(R u32 Z1200 32),Z5134,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2038,Z5833,Z2038,Z2038⟩,⟨(R u117 Z2745 117),Z6901,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u78 Z631 78),Z3828,(R (R Z7762 u30 30) u64 64),(R u78 Z631 78)⟩,⟨Z1368,Z5408,Z1368,Z1368⟩,⟨Z2241,Z6138,Z2241,Z2241⟩,⟨Z2907,(R Z7030 u64 64),Z2907,Z2907⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4330 u42 42) u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u32 (R u15 Z1556 15) 32),Z5553,(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,⟨(R u15 Z2421 15),(R Z6361 u30 30),(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7254 u30 30),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u121 (R u117 Z3142 117) 121),(R Z7264 u64 64),(R u1 Z9 1)⟩,⟨(R u65 Z843 65),Z4352,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u15 Z1565 15),Z5564,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R (R Z2449 u79 79) u103 103),Z6378,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩⟩,⟨⟨(R u68 Z172 68),Z3412,Z7439,(R u68 Z172 68)⟩,⟨(R u117 (R u87 Z1053 87) 117),(R (R Z4588 u42 42) u106 106),(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨(R u4 Z1834 4),(R (R Z5744 u103 103) u124 124),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2635,Z6594,Z2635,Z2635⟩⟩,⟨⟨(R u65 Z418 65),Z3639,(R Z7622 u64 64),(R u65 Z418 65)⟩,⟨(R u87 Z1212 87),(R Z5141 u103 103),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2046,Z5839,Z2046,Z2046⟩,⟨(R u117 Z2752 117),Z6908,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z645,Z3835,(R Z7781 u64 64),Z645⟩,⟨Z1375,(R Z5416 u124 124),Z1375,Z1375⟩,⟨Z2259,Z6162,Z2259,Z2259⟩,⟨(R u57 Z2914 57),Z7042,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3234 u64 64),(R Z7297 u30 30),(R u65 Z29 65)⟩,⟨Z899,(R (R Z4475 u42 42) u106 106),Z899,Z899⟩,⟨(R (R u32 Z1631 32) u64 64),(R (R Z5663 u42 42) u106 106),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R u110 Z2483 110),Z6450,(R u110 Z2483 110),(R u110 Z2483 110)⟩⟩,⟨⟨(R u65 Z219 65),Z3488,Z7461,(R u65 Z219 65)⟩,⟨Z1105,Z4644,Z1105,Z1105⟩,⟨(R u53 Z1874 53),(R (R Z5762 u42 42) u106 106),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2670,Z6666,Z2670,Z2670⟩⟩,⟨⟨(R u78 Z478 78),Z3696,(R Z7666 u64 64),(R u78 Z478 78)⟩,⟨(R u121 Z1274 121),Z5176,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2081 u103 103),Z5962,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u117 Z2784 117),Z6934,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u110 (R u78 Z693 78) 110),Z3875,Z7825,(R u110 (R u78 Z693 78) 110)⟩,⟨Z1398,(R Z5462 u103 103),Z1398,Z1398⟩,⟨(R Z2318 u46 46),Z6226,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u121 Z2937 121),(R Z7134 u30 30),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3292,(R Z7356 u30 30),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u87 Z950 87),(R (R Z4544 u103 103) u124 124),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R Z1736 u42 42),(R Z5695 u124 124),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2500,Z6502,Z2500,Z2500⟩⟩,⟨⟨(R u15 Z290 15),Z3550,Z7486,(R u15 Z290 15)⟩,⟨Z1128,Z4694,Z1128,Z1128⟩,⟨(R Z1949 u46 46),(R (R Z5778 u42 42) u106 106),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2699,Z6748,Z2699,Z2699⟩⟩,⟨⟨(R u4 Z551 4),Z3758,Z7703,(R u4 Z551 4)⟩,⟨Z1322,Z5356,Z1322,Z1322⟩,⟨Z2196,(R Z6026 u64 64),Z2196,Z2196⟩,⟨(R u117 Z2843 117),(R Z6972 u30 30),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u15 Z715 15),(R Z4148 u103 103),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨Z1447,(R Z5500 u124 124),Z1447,Z1447⟩,⟨(R u110 (R u78 Z2378 78) 110),Z6274,(R u110 (R u78 Z2378 78) 110),(R u110 (R u78 Z2378 78) 110)⟩,⟨(R u121 Z2977 121),Z7182,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3337,(R Z7401 u30 30),(R u4 Z155 4)⟩,⟨(R u4 Z990 4),(R (R Z4568 u42 42) u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1790,(R Z5718 u103 103),Z1790,Z1790⟩,⟨Z2598,(R Z6546 u30 30),Z2598,Z2598⟩⟩,⟨⟨(R u68 Z365 68),Z3593,(R Z7560 u64 64),(R u68 Z365 68)⟩,⟨(R u87 Z1176 87),Z5087,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1982,Z5798,Z1982,Z1982⟩,⟨(R u53 Z2729 53),(R Z6839 u30 30),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z589 68),Z3793,(R Z7738 u30 30),(R u68 Z589 68)⟩,⟨Z1340,(R Z5387 u124 124),Z1340,Z1340⟩,⟨Z2226,Z6090,Z2226,Z2226⟩,⟨Z2896,Z7006,Z2896,Z2896⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z4256,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1533,(R (R Z5542 u42 42) u106 106),Z1533,Z1533⟩,⟨(R u15 Z2410 15),Z6322,(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨(R u121 Z3037 121),(R Z7226 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z3179 u46 46) u64 64),(R Z7277 u64 64),(R u1 Z14 1)⟩,⟨Z859,(R Z4380 u103 103),Z859,Z859⟩,⟨(R u87 Z1590 87),Z5577,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨(R (R Z2453 u79 79) u103 103),Z6402,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩⟩,⟨⟨(R u1 Z176 1),Z3418,(R Z7444 u30 30),(R u1 Z176 1)⟩,⟨(R u117 (R u87 Z1062 87) 117),Z4604,(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R u68 Z1848 68),(R (R Z5750 u103 103) u124 124),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2648,Z6610,Z2648,Z2648⟩⟩,⟨⟨(R u65 Z427 65),Z3645,(R Z7633 u30 30),(R u65 Z427 65)⟩,⟨Z1224,(R (R Z5150 u42 42) u106 106),Z1224,Z1224⟩,⟨Z2053,(R Z5854 u124 124),Z2053,Z2053⟩,⟨(R u53 Z2756 53),Z6914,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u78 Z681 78),Z3854,Z7788,(R u78 Z681 78)⟩,⟨Z1381,(R (R Z5421 u42 42) u106 106),Z1381,Z1381⟩,⟨Z2267,Z6178,Z2267,Z2267⟩,⟨(R u57 Z2920 57),Z7068,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3243,Z7304,(R u65 Z33 65)⟩,⟨Z911,Z4496,Z911,Z911⟩,⟨Z1680,(R (R Z5667 u42 42) u106 106),Z1680,Z1680⟩,⟨Z2488,Z6458,Z2488,Z2488⟩⟩,⟨⟨Z244,Z3495,Z7468,Z244⟩,⟨Z1115,Z4658,Z1115,Z1115⟩,⟨(R u117 Z1903 117),(R (R Z5766 u42 42) u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2675,(R Z6686 u64 64),Z2675,Z2675⟩⟩,⟨⟨(R u15 Z512 15),Z3725,(R Z7681 u64 64),(R u15 Z512 15)⟩,⟨(R u121 Z1280 121),(R Z5190 u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2100 57),Z5978,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u117 Z2788 117),Z6939,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u110 (R u78 Z697 78) 110),Z3879,(R Z7832 u64 64),(R u110 (R u78 Z697 78) 110)⟩,⟨(R u32 Z1407 32),(R (R Z5467 u42 42) u106 106),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u110 Z2322 110),Z6236,(R u110 Z2322 110),(R u110 Z2322 110)⟩,⟨(R u121 Z2941 121),Z7158,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z3311 u124 124),Z7364,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u87 Z961 87),(R (R Z4554 u42 42) u106 106),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z1750,Z5704,Z1750,Z1750⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6524,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨Z334,Z3568,Z7510,Z334⟩,⟨(R u87 Z1160 87),Z4716,(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨(R u110 Z1955 110),(R (R Z5782 u42 42) u106 106),(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R Z2714 u124 124),Z6770,(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨(R u4 Z560 4),Z3762,Z7718,(R u4 Z560 4)⟩,⟨Z1328,(R Z5366 u103 103),Z1328,Z1328⟩,⟨Z2212,Z6042,Z2212,Z2212⟩,⟨Z2878,Z6983,Z2878,Z2878⟩⟩,⟨⟨(R u15 Z719 15),Z4167,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R Z1472 u30 30),(R Z5521 u103 103),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u110 (R u78 Z2390 78) 110),(R Z6290 u64 64),(R u110 (R u78 Z2390 78) 110),(R u110 (R u78 Z2390 78) 110)⟩,⟨Z2999,Z7189,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3352,Z7412,(R u68 Z160 68)⟩,⟨(R u68 Z1004 68),(R (R Z4574 u42 42) u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1813 u103 103),(R Z5724 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2602,(R Z6558 u30 30),Z2602,Z2602⟩⟩,⟨⟨(R u68 Z372 68),Z3613,Z7576,(R u68 Z372 68)⟩,⟨(R u87 Z1180 87),(R (R Z5105 u42 42) u106 106),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1998,Z5813,Z1998,Z1998⟩,⟨(R u53 Z2736 53),(R Z6873 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u15 Z611 15),Z3800,(R (R Z7747 u30 30) u64 64),(R u15 Z611 15)⟩,⟨Z1349,Z5395,Z1349,Z1349⟩,⟨Z2234,Z6102,Z2234,Z2234⟩,⟨Z2900,Z7019,Z2900,Z2900⟩⟩,⟨⟨(R u32 Z777 32),Z4296,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u78 Z1543 78),(R (R Z5546 u42 42) u106 106),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u15 Z2414 15),Z6340,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨(R u121 Z3041 121),(R Z7237 u64 64),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3183 u30 30) u46 46),Z7284,(R u65 Z20 65)⟩,⟨Z879,(R (R Z4384 u42 42) u106 106),Z879,Z879⟩,⟨(R (R Z1602 u79 79) u96 96),Z5586,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2463,Z6414,Z2463,Z2463⟩⟩,⟨⟨(R u65 Z202 65),Z3427,(R Z7450 u30 30),(R u65 Z202 65)⟩,⟨(R u117 Z1069 117),Z4616,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1857 68),(R (R Z5754 u42 42) u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2661,Z6630,Z2661,Z2661⟩⟩,⟨⟨Z436,Z3671,(R Z7643 u30 30),Z436⟩,⟨(R u57 Z1242 57),(R (R Z5155 u42 42) u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2070,Z5862,Z2070,Z2070⟩,⟨(R u53 Z2760 53),Z6921,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u110 (R u78 Z685 78) 110),Z3861,(R Z7802 u64 64),(R u110 (R u78 Z685 78) 110)⟩,⟨Z1388,Z5430,Z1388,Z1388⟩,⟨(R Z2290 u106 106),(R Z6193 u30 30),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 Z2928 57),Z7076,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3247,Z7340,(R u4 (R u1 Z37 1) 4)⟩,⟨Z916,(R (R (R Z4514 u42 42) u103 103) u106 106),Z916,Z916⟩,⟨(R u65 Z1698 65),(R (R Z5671 u42 42) u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u110 Z2492 110),Z6474,(R u110 Z2492 110),(R u110 Z2492 110)⟩⟩,⟨⟨(R Z254 u14 14),Z3505,(R Z7473 u64 64),(R Z254 u14 14)⟩,⟨Z1119,Z4672,Z1119,Z1119⟩,⟨(R u117 Z1917 117),(R (R Z5770 u42 42) u106 106),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2681,(R Z6710 u64 64),Z2681,Z2681⟩⟩,⟨⟨Z535,Z3732,(R Z7690 u30 30),Z535⟩,⟨(R Z1310 u30 30),(R (R Z5317 u42 42) u106 106),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u121 Z2125 121),(R Z5990 u30 30),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u53 Z2808 53),Z6944,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u15 Z707 15),Z3883,(R Z7841 u64 64),(R u15 Z707 15)⟩,⟨Z1422,(R (R Z5471 u42 42) u106 106),Z1422,Z1422⟩,⟨(R u110 Z2328 110),Z6250,(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨(R u121 Z2945 121),(R Z7171 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R Z3315 u96 96) u124 124),(R Z7382 u64 64),(R u4 Z144 4)⟩,⟨(R u4 Z976 4),(R (R Z4559 u42 42) u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1763 u106 106),(R (R (R Z5710 u42 42) u103 103) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6533 u30 30),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u4 Z341 4),Z3575,Z7520,(R u4 Z341 4)⟩,⟨(R u87 Z1164 87),Z4732,(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z1962,(R (R (R Z5786 u42 42) u106 106) u124 124),Z1962,Z1962⟩,⟨(R Z2718 u124 124),(R Z6783 u30 30),(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R u4 Z566 4),Z3776,Z7724,(R u4 Z566 4)⟩,⟨Z1332,(R (R Z5373 u42 42) u106 106),Z1332,Z1332⟩,⟨Z2217,Z6058,Z2217,Z2217⟩,⟨(R Z2884 u64 64),(R Z6992 u30 30),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u15 Z723 15),Z4176,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1485,(R Z5529 u124 124),Z1485,Z1485⟩,⟨Z2402,Z6302,Z2402,Z2402⟩,⟨(R u57 Z3003 57),Z7193,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3359,(R Z7422 u64 64),(R u68 Z164 68)⟩,⟨(R u68 Z1012 68),(R (R (R Z4580 u42 42) u106 106) u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1817 u103 103),(R Z5730 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2610,(R (R Z6565 u30 30) u64 64),Z2610,Z2610⟩⟩,⟨⟨(R u68 Z379 68),Z3617,(R Z7588 u30 30),(R u68 Z379 68)⟩,⟨(R u32 Z1196 32),(R (R Z5128 u42 42) u106 106),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2032,Z5822,Z2032,Z2032⟩,⟨(R u117 Z2741 117),(R Z6891 u30 30),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z618,Z3823,(R Z7757 u30 30),Z618⟩,⟨Z1364,Z5404,Z1364,Z1364⟩,⟨Z2238,Z6126,Z2238,Z2238⟩,⟨Z2904,Z7025,Z2904,Z2904⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z4314,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R Z1548 u96 96),(R (R Z5550 u42 42) u106 106),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2418,Z6350,Z2418,Z2418⟩,⟨(R Z3073 u64 64),Z7245,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3206,(R Z7291 u64 64),(R u65 Z25 65)⟩,⟨Z888,(R Z4469 u103 103),Z888,Z888⟩,⟨(R u32 Z1623 32),(R Z5659 u103 103),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6430,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z212 65),Z3465,Z7455,(R u65 Z212 65)⟩,⟨(R Z1098 u30 30),Z4634,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u68 Z1863 68),(R (R (R Z5758 u42 42) u106 106) u124 124),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2666,(R Z6650 u64 64),Z2666,Z2666⟩⟩,⟨⟨(R Z464 u42 42),Z3686,(R (R Z7651 u30 30) u64 64),(R Z464 u42 42)⟩,⟨(R u121 Z1265 121),Z5168,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2077 u103 103),(R Z5872 u124 124),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u117 Z2780 117),Z6927,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u78 Z689 78),Z3866,Z7820,(R u78 Z689 78)⟩,⟨Z1392,(R Z5456 u103 103),Z1392,Z1392⟩,⟨(R (R Z2294 u106 106) u124 124),Z6210,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R u121 Z2932 121),(R Z7117 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3259,Z7348,(R u68 (R u65 Z63 65) 68)⟩,⟨Z941,(R Z4528 u103 103),Z941,Z941⟩,⟨Z1712,Z5691,Z1712,Z1712⟩,⟨(R u110 Z2496 110),(R Z6492 u64 64),(R u110 Z2496 110),(R u110 Z2496 110)⟩⟩,⟨⟨(R u78 Z268 78),Z3530,(R Z7478 u64 64),(R u78 Z268 78)⟩,⟨Z1124,(R Z4683 u124 124),Z1124,Z1124⟩,⟨Z1937,(R (R Z5774 u42 42) u106 106),Z1937,Z1937⟩,⟨Z2692,Z6725,Z2692,Z2692⟩⟩,⟨⟨(R Z544 u79 79),Z3738,(R (R Z7696 u30 30) u64 64),(R Z544 u79 79)⟩,⟨Z1315,(R (R Z5330 u42 42) u106 106),Z1315,Z1315⟩,⟨Z2189,Z6006,Z2189,Z2189⟩,⟨(R u53 Z2820 53),Z6964,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u15 Z711 15),(R (R Z3934 u42 42) u106 106),(R Z7852 u64 64),(R u15 Z711 15)⟩,⟨(R (R Z1443 u96 96) u124 124),Z5486,(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨Z2336,Z6260,Z2336,Z2336⟩,⟨(R u57 Z2950 57),Z7176,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3321,(R Z7391 u64 64),(R u4 Z149 4)⟩,⟨(R u4 Z984 4),(R (R Z4564 u42 42) u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1782,(R (R (R (R Z5714 u42 42) u103 103) u106 106) u124 124),Z1782,Z1782⟩,⟨Z2576,(R Z6538 u30 30),Z2576,Z2576⟩⟩,⟨⟨(R u4 Z351 4),Z3585,(R (R Z7530 u30 30) u64 64),(R u4 Z351 4)⟩,⟨(R u87 Z1169 87),Z5079,(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z1966,Z5792,Z1966,Z1966⟩,⟨(R u53 Z2724 53),(R Z6792 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z581 68),Z3786,(R Z7733 u30 30),(R u68 Z581 68)⟩,⟨Z1336,(R (R Z5378 u42 42) u106 106),Z1336,Z1336⟩,⟨Z2222,Z6070,Z2222,Z2222⟩,⟨Z2892,(R Z6999 u30 30),Z2892,Z2892⟩⟩,⟨⟨(R u15 Z729 15),Z4185,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1498,(R Z5538 u103 103),Z1498,Z1498⟩,⟨Z2406,(R Z6312 u30 30),Z2406,Z2406⟩,⟨(R u57 Z3013 57),Z7200,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3376,(R Z7434 u30 30),(R u68 Z168 68)⟩,⟨Z1023,(R (R Z4584 u42 42) u106 106),Z1023,Z1023⟩,⟨(R u4 Z1827 4),(R Z5737 u103 103),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2620,Z6578,Z2620,Z2620⟩⟩,⟨⟨(R u1 Z392 1),Z3632,(R Z7611 u64 64),(R u1 Z392 1)⟩,⟨(R u32 Z1202 32),(R Z5135 u124 124),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2039,(R Z5835 u124 124),Z2039,Z2039⟩,⟨(R u117 Z2747 117),Z6902,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u78 Z632 78),Z3829,(R Z7766 u30 30),(R u78 Z632 78)⟩,⟨Z1370,(R Z5409 u124 124),Z1370,Z1370⟩,⟨Z2242,Z6142,Z2242,Z2242⟩,⟨Z2908,Z7034,Z2908,Z2908⟩⟩,⟨⟨(R u1 Z819 1),Z4336,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u32 Z1557 32),Z5555,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2428,(R Z6362 u30 30),Z2428,Z2428⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7256 u30 30) u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40891 ok40891)
