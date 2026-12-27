import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s33783 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3260709) (lf 155653) (lf 155653)) (node (lf 1297089471455625232) (lf 15435874311) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 174830805049390) (lf 17046683724) (lf 174830805049390) (lf 174830805049390)) (node (lf 108203214782563297027211302) (lf 140752723673156) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1384581) (lf 3473755) (lf 1384581) (lf 1384581)) (node (lf 15637749925) (lf 125353251864666) (lf 15637749925) (lf 15637749925)) (node (lf 14564270277) (lf 1035941172315209806) (lf 14564270277) (lf 14564270277)) (node (lf 8523735143) (lf 1153030365788028942) (lf 8523735143) (lf 8523735143))) (node (node (lf 14026940559) (lf 1294343) (lf 14026940559) (lf 14026940559)) (node (lf 105015240155279) (lf 117658348109910) (lf 105015240155279) (lf 105015240155279)) (node (lf 1728659) (lf 1022439170734014478) (lf 1728659) (lf 1728659)) (node (lf 8121131109) (lf 1153049058022850582) (lf 8121131109) (lf 8121131109))) (node (node (lf 12416458905) (lf 95666572329006) (lf 12416458905) (lf 12416458905)) (node (lf 12416606359) (lf 95665833902126) (lf 12416606359) (lf 12416606359)) (node (lf 16711885001) (lf 1022413883442593828) (lf 16711885001) (lf 16711885001)) (node (lf 14093884496544902529118) (lf 1153035864956862502) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1138823) (lf 3178809) (lf 1138823) (lf 1138823)) (node (lf 8338730055520019054755) (lf 8926216268) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13624713411) (lf 786522) (lf 13624713411) (lf 13624713411)) (node (lf 13282128667113555558440) (lf 140754334449752) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 11476770955) (lf 3424615) (lf 11476770955) (lf 11476770955)) (node (lf 11745452171) (lf 126452897726560) (lf 11745452171) (lf 11745452171)) (node (lf 12249124497688531386380) (lf 125351037239386) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 17248936169) (lf 8191102047635353419796) (lf 17248936169) (lf 17248936169))) (node (node (lf 10403094675) (lf 10604290172) (lf 10403094675) (lf 10403094675)) (node (lf 1369121227842846736) (lf 98967589650476) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 1613973) (lf 1022425976996937748) (lf 1613973) (lf 1613973)) (node (lf 8523800663) (lf 8191147090228696973344) (lf 8523800663) (lf 8523800663))) (node (node (lf 10805797013) (lf 1026919677798285319) (lf 10805797013) (lf 10805797013)) (node (lf 1107986675349635222) (lf 963869282075770932) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 52232909938767) (lf 1022424878693253158) (lf 52232909938767) (lf 52232909938767)) (node (lf 3260675) (lf 1153040263674527792) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1155205) (lf 3195205) (lf 1155205) (lf 1155205)) (node (lf 8412526040113556504708) (lf 963883578881130574) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 56630687948871) (lf 15436054630) (lf 56630687948871) (lf 56630687948871)) (node (lf 893003) (lf 8191102043237306908684) (lf 893003) (lf 893003))) (node (node (lf 1171471) (lf 3424627) (lf 1171471) (lf 1171471)) (node (lf 103915460059301) (lf 126452897906790) (lf 103915460059301) (lf 103915460059301)) (node (lf 122609573945543) (lf 17181925475) (lf 122609573945543) (lf 122609573945543)) (node (lf 1071986469257216176) (lf 1153035863748902932) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 1253525) (lf 963864887183458348) (lf 1253525) (lf 1253525)) (node (lf 1532083) (lf 94564040409132) (lf 1532083) (lf 1532083)) (node (lf 103367511432038389123694614) (lf 1022439171270885398) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 13872496543863466033208) (lf 8560289137286418513952) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1220749) (lf 102260621656071) (lf 1220749) (lf 1220749)) (node (lf 136901614280857) (lf 98964368736308) (lf 136901614280857) (lf 136901614280857)) (node (lf 1585320401457315920) (lf 1044959919931719728) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3293453) (lf 1153049060572987452) (lf 3293453) (lf 3293453)))) (node (node (node (lf 335879) (lf 3211601) (lf 335879) (lf 335879)) (node (lf 2751782949) (lf 117656804606038) (lf 2751782949) (lf 2751782949)) (node (lf 1646665) (lf 8322285644) (lf 1646665) (lf 1646665)) (node (lf 1859787) (lf 1153049057351761932) (lf 1859787) (lf 1859787))) (node (node (lf 7600842271574581174406) (lf 3359103) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 8707709976289488486540) (lf 1035926880945750068) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535523156041) (lf 1022439170599796748) (lf 44535523156041) (lf 44535523156041)) (node (lf 2007267) (lf 7969822184643240591382) (lf 2007267) (lf 2007267))) (node (node (lf 2214797335) (lf 810743599498428462) (lf 2214797335) (lf 2214797335)) (node (lf 93091568025196665124454420) (lf 117659421818926) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9076798002144061472918) (lf 140752723329050) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9187586568371679461560) (lf 1153049058962374692) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 122606218076311) (lf 14362386518) (lf 122606218076311) (lf 122606218076311)) (node (lf 9224227823600260169882) (lf 927843783860142138) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 107598678076773038304280644) (lf 1022431477239513148) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3227927) (lf 1153040265150922822) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 548871) (lf 3227943) (lf 548871) (lf 548871)) (node (lf 1297089471455625232) (lf 16643981319) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 105015911243935) (lf 125358150811726) (lf 105015911243935) (lf 105015911243935)) (node (lf 135805189808295) (lf 1022439174492110918) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1646737) (lf 3375457) (lf 1646737) (lf 1646737)) (node (lf 8560118009301034123428) (lf 136348368306266) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15638143177) (lf 1026938369496268886) (lf 15638143177) (lf 15638143177)) (node (lf 8523735087) (lf 1153043559927758862) (lf 8523735087) (lf 8523735087))) (node (node (lf 11879587985) (lf 113260301951054) (lf 11879587985) (lf 11879587985)) (node (lf 131403384938639) (lf 10603987034) (lf 131403384938639) (lf 131403384938639)) (node (lf 14564352197) (lf 140747018821646) (lf 14564352197) (lf 14564352197)) (node (lf 7852564533) (lf 1153018271965249562) (lf 7852564533) (lf 7852564533))) (node (node (lf 1269787) (lf 837768495663366196) (lf 1269787) (lf 1269787)) (node (lf 12416508055) (lf 7600896326860307644468) (lf 12416508055) (lf 12416508055)) (node (lf 50033349713947) (lf 1022424878559035428) (lf 50033349713947) (lf 50033349713947)) (node (lf 115457101795695841518534718) (lf 1153043561538371622) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1204363) (lf 3326265) (lf 1204363) (lf 1204363)) (node (lf 55528894341157) (lf 9060483148) (lf 55528894341157) (lf 55528894341157)) (node (lf 8338874188302428700867) (lf 1015898) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15638257893) (lf 140753059471464) (lf 15638257893) (lf 15638257893))) (node (node (lf 13624270987) (lf 3228009) (lf 13624270987) (lf 13624270987)) (node (lf 1417261) (lf 139646903238752) (lf 1417261) (lf 1417261)) (node (lf 44535523139599) (lf 125352647884890) (lf 44535523139599) (lf 44535523139599)) (node (lf 17248919785) (lf 7674674278363839266836) (lf 17248919785) (lf 17248919785))) (node (node (lf 14161207443) (lf 139648581034110) (lf 14161207443) (lf 14161207443)) (node (lf 11879702673) (lf 810742497369554988) (lf 11879702673) (lf 11879702673)) (node (lf 1761367) (lf 1044959918052671508) (lf 1761367) (lf 1761367)) (node (lf 16712130775) (lf 1153022670414479392) (lf 16712130775) (lf 16712130775))) (node (node (lf 12684845205) (lf 1116991671687872519) (lf 12684845205) (lf 12684845205)) (node (lf 66524279119913) (lf 1116991671688069172) (lf 66524279119913) (lf 66524279119913)) (node (lf 140202699579599) (lf 1022439172344627238) (lf 140202699579599) (lf 140202699579599)) (node (lf 3514795) (lf 8191201146618365050936) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1105927) (lf 3162439) (lf 1105927) (lf 1105927)) (node (lf 10846892702916925472774) (lf 113258623926350) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 118211393167559) (lf 17046683772) (lf 118211393167559) (lf 118211393167559)) (node (lf 909355) (lf 8191183108030599725068) (lf 909355) (lf 909355))) (node (node (lf 9961593105863934074886) (lf 3424633) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 97318390243469) (lf 136348368339064) (lf 97318390243469) (lf 97318390243469)) (node (lf 131405666967695) (lf 1022401787203895308) (lf 131405666967695) (lf 131405666967695)) (node (lf 974965) (lf 8191048005539336503318) (lf 974965) (lf 974965))) (node (node (lf 10256777027746147745798) (lf 94566926254124) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1482805) (lf 963864884700430380) (lf 1482805) (lf 1482805)) (node (lf 135804653084887) (lf 140754333909014) (lf 135804653084887) (lf 135804653084887)) (node (lf 136905775456441) (lf 1153012775078117412) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 88521357615255) (lf 102263507877946) (lf 88521357615255) (lf 88521357615255)) (node (lf 33539064487979) (lf 9150611980239078457396) (lf 33539064487979) (lf 33539064487979)) (node (lf 12986944728738332016672) (lf 140754334122032) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3244303) (lf 1153035866567475262) (lf 3244303) (lf 3244303)))) (node (node (node (lf 335889) (lf 3408215) (lf 335889) (lf 335889)) (node (lf 3288670245) (lf 1026938371845161046) (lf 3288670245) (lf 3288670245)) (node (lf 7047028807) (lf 8412679181188222074958) (lf 7047028807) (lf 7047028807)) (node (lf 1663147) (lf 1153003977508569102) (lf 1663147) (lf 1663147))) (node (node (lf 2214731791) (lf 3473791) (lf 2214731791) (lf 2214731791)) (node (lf 34637904994343) (lf 1294412) (lf 34637904994343) (lf 34637904994343)) (node (lf 12396576851988690042896) (lf 1022398488803180558) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2023651) (lf 1153024868766679062) (lf 2023651) (lf 2023651))) (node (node (lf 3825410069) (lf 11677319175) (lf 3825410069) (lf 3825410069)) (node (lf 101716973740181) (lf 126455514972206) (lf 101716973740181) (lf 101716973740181)) (node (lf 66526963769431) (lf 1022413883174158368) (lf 66526963769431) (lf 66526963769431)) (node (lf 1024123) (lf 1153018272770555942) (lf 1024123) (lf 1024123))) (node (node (lf 105014031999119) (lf 1089626) (lf 105014031999119) (lf 105014031999119)) (node (lf 68723570860077) (lf 102261024571450) (lf 68723570860077) (lf 68723570860077)) (node (lf 128108474179749) (lf 1130531062436134972) (lf 128108474179749) (lf 128108474179749)) (node (lf 3162395) (lf 1153040265822011472) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 286739) (lf 3457325) (lf 286739) (lf 286739)) (node (lf 1335331) (lf 1015815) (lf 1335331) (lf 1335331)) (node (lf 17114325151) (lf 139651802185806) (lf 17114325151) (lf 17114325151)) (node (lf 9076870067985174806694) (lf 1022435876628267088) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7379454317793767374980) (lf 3490145) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 3154468899) (lf 139646903238746) (lf 3154468899) (lf 3154468899)) (node (lf 6107553867) (lf 1144031961552732246) (lf 6107553867) (lf 6107553867)) (node (lf 1958095) (lf 8191029990041315360788) (lf 1958095) (lf 1958095))) (node (node (lf 1204243) (lf 10604306522) (lf 1204243) (lf 1204243)) (node (lf 8781505959783715651726) (lf 139648580960346) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14161584277) (lf 1022405086275698708) (lf 14161584277) (lf 14161584277)) (node (lf 2007269) (lf 8191246166121964421146) (lf 2007269) (lf 2007269))) (node (node (lf 10671579283) (lf 98964972601396) (lf 10671579283) (lf 10671579283)) (node (lf 12819259543) (lf 117659824472116) (lf 12819259543) (lf 12819259543)) (node (lf 104576584825607806998102042) (lf 1022439172210409508) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 9445881521099734106302) (lf 8191201142220318539824) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1597587) (lf 3473723) (lf 1597587) (lf 1597587)) (node (lf 95119098552483) (lf 126452763508812) (lf 95119098552483) (lf 95119098552483)) (node (lf 97926681079912863791333380) (lf 16643981408) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16712016101) (lf 8191029985643268849676) (lf 16712016101) (lf 16712016101))) (node (node (lf 1155085) (lf 3359083) (lf 1155085) (lf 1155085)) (node (lf 33538393350157) (lf 1117018060839911524) (lf 33538393350157) (lf 33538393350157)) (node (lf 43435743043599) (lf 125352647884896) (lf 43435743043599) (lf 43435743043599)) (node (lf 17248919729) (lf 1153024868632461332) (lf 17248919729) (lf 17248919729))) (node (node (lf 10182836929063844724740) (lf 810742499986800684) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1466419) (lf 11543347244) (lf 1466419) (lf 1466419)) (node (lf 48934106488855) (lf 1022407285433204758) (lf 48934106488855) (lf 48934106488855)) (node (lf 2089207) (lf 8560172043696106668064) (lf 2089207) (lf 2089207))) (node (node (lf 1548443) (lf 12483338298) (lf 1548443) (lf 1548443)) (node (lf 1405189058262794264) (lf 927840487606960180) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 139652943757518) (lf 140754334040102) (lf 139652943757518) (lf 139652943757518)) (node (lf 3227913) (lf 1153043562746331192) (lf 3227913) (lf 3227913)))) (node (node (node (lf 581639) (lf 3293511) (lf 581639) (lf 581639)) (node (lf 11342766243) (lf 1035941172919189582) (lf 11342766243) (lf 11342766243)) (node (lf 127007486173379) (lf 1117010363385823308) (lf 127007486173379) (lf 127007486173379)) (node (lf 1941731) (lf 1153029266142167052) (lf 1941731) (lf 1941731))) (node (node (lf 113810124972175) (lf 3219847) (lf 113810124972175) (lf 113810124972175)) (node (lf 130304007577741) (lf 139646433460231) (lf 130304007577741) (lf 130304007577741)) (node (lf 131406606491791) (lf 1022413881831981068) (lf 131406606491791) (lf 131406606491791)) (node (lf 974947) (lf 8191075027137100775446) (lf 974947) (lf 974947))) (node (node (lf 14429659287) (lf 1026915279751708679) (lf 14429659287) (lf 14429659287)) (node (lf 33538930286629) (lf 1144008871808548908) (lf 33538930286629) (lf 33538930286629)) (node (lf 122609976631447) (lf 1022418280818081818) (lf 122609976631447) (lf 122609976631447)) (node (lf 136905641107641) (lf 8560118002699601379364) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 88521357582479) (lf 622597) (lf 88521357582479) (lf 88521357582479)) (node (lf 105016045559987) (lf 117660227125306) (lf 105016045559987) (lf 105016045559987)) (node (lf 843875) (lf 1022431476971077688) (lf 843875) (lf 843875)) (node (lf 3178773) (lf 1153043563148984382) (lf 3178773) (lf 3178773)))) (node (node (node (lf 598057) (lf 3178841) (lf 598057) (lf 598057)) (node (lf 7046832169) (lf 1117010364392734806) (lf 7046832169) (lf 7046832169)) (node (lf 5973352521) (lf 113256140849230) (lf 5973352521) (lf 5973352521)) (node (lf 7315693613) (lf 8191102044336818536462) (lf 7315693613) (lf 7315693613))) (node (node (lf 3288473613) (lf 98965106622469) (lf 3288473613) (lf 3288473613)) (node (lf 34637770743823) (lf 1294432) (lf 34637770743823) (lf 34637770743823)) (node (lf 14027448465) (lf 1022407284896333838) (lf 14027448465) (lf 14027448465)) (node (lf 2056403) (lf 1153029266813255702) (lf 2056403) (lf 2056403))) (node (node (lf 5973155865) (lf 963865986829303854) (lf 5973155865) (lf 5973155865)) (node (lf 101716973625493) (lf 7896134300734210031662) (lf 101716973625493) (lf 101716973625493)) (node (lf 12691900403601495359512) (lf 1022425977802244128) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2089211) (lf 8191201136722760400934) (lf 2089211) (lf 2089211))) (node (node (lf 7010483411371519295630) (lf 1089632) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12685107381) (lf 8486529196882861523002) (lf 12685107381) (lf 12685107381)) (node (lf 9003074085041039229092) (lf 1022431477373730878) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3178785) (lf 1153049062452035672) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 1138821) (lf 3260721) (lf 1138821) (lf 1138821)) (node (lf 11208532131) (lf 17046683655) (lf 11208532131) (lf 11208532131)) (node (lf 4765294659) (lf 126458199326806) (lf 4765294659) (lf 4765294659)) (node (lf 57731273498665) (lf 140754334384208) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1812062219) (lf 3424613) (lf 1812062219) (lf 1812062219)) (node (lf 12550774955) (lf 125353251864672) (lf 12550774955) (lf 12550774955)) (node (lf 42336231399437) (lf 9371972927815693402198) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911023) (lf 6789122476433113088020) (lf 16040911023) (lf 16040911023))) (node (node (lf 5570207763) (lf 125354929872996) (lf 5570207763) (lf 5570207763)) (node (lf 11215841098488869093392) (lf 1035953269224816740) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16443449541) (lf 1022418280415428628) (lf 16443449541) (lf 16443449541)) (node (lf 8523817079) (lf 8560289133987883630618) (lf 8523817079) (lf 8523817079))) (node (node (lf 12550627467) (lf 98965106933812) (lf 12550627467) (lf 12550627467)) (node (lf 16577257623) (lf 126455917625396) (lf 16577257623) (lf 16577257623)) (node (lf 69825498701915) (lf 1022413883576811558) (lf 69825498701915) (lf 69825498701915)) (node (lf 17249059064) (lf 8191246178216592326704) (lf 17249059064) (lf 17249059064)))) (node (node (node (lf 106501) (lf 3309887) (lf 106501) (lf 106501)) (node (lf 125906229502117) (lf 8926494796) (lf 125906229502117) (lf 125906229502117)) (node (lf 15369576645) (lf 136354743648356) (lf 15369576645) (lf 15369576645)) (node (lf 16712016073) (lf 7231844329804901122060) (lf 16712016073) (lf 16712016073))) (node (node (lf 9887797121270329483268) (lf 3285391) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 90673421238057828838834188) (lf 1117019160351539302) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 100949364644899552838074382) (lf 1117019159747559526) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 15638077617) (lf 1153029266679037972) (lf 15638077617) (lf 15638077617))) (node (node (lf 1243022086067363844) (lf 11543830572) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 1482931) (lf 126455380754476) (lf 1482931) (lf 1482931)) (node (lf 103367511432038939215151174) (lf 1022424877619511318) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2039929) (lf 8191291205416773091360) (lf 2039929) (lf 2039929))) (node (node (lf 12684894349) (lf 102263641702458) (lf 12684894349) (lf 12684894349)) (node (lf 16711622837) (lf 9150548929844295155764) (lf 16711622837) (lf 16711622837)) (node (lf 53332690018385) (lf 1022425978875985968) (lf 53332690018385) (lf 53332690018385)) (node (lf 3178765) (lf 1153030368875036732) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1630343) (lf 3408207) (lf 1630343) (lf 1630343)) (node (lf 15503515811) (lf 113258758373454) (lf 15503515811) (lf 15503515811)) (node (lf 8486430125394151096454) (lf 136347495645260) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1958115) (lf 8191327223218675843084) (lf 1958115) (lf 1958115))) (node (node (lf 113811198828687) (lf 3441021) (lf 113811198828687) (lf 113811198828687)) (node (lf 130304812884109) (lf 810743601041932334) (lf 130304812884109) (lf 130304812884109)) (node (lf 8781650092566125297806) (lf 1022424876948422668) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 679987) (lf 8191102048734865047574) (lf 679987) (lf 679987))) (node (node (lf 14429708439) (lf 1116987274648551468) (lf 14429708439) (lf 14429708439)) (node (lf 33538661720085) (lf 8412526041208705155118) (lf 33538661720085) (lf 33538661720085)) (node (lf 9076798002144061571270) (lf 1022431474957811738) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136904835801273) (lf 1153025969217847332) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 122606352326799) (lf 13825515598) (lf 122606352326799) (lf 122606352326799)) (node (lf 9224227824150620029098) (lf 126456320278586) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1859747) (lf 140752723574840) (lf 1859747) (lf 1859747)) (node (lf 3293461) (lf 1153049061109858372) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1384583) (lf 3342681) (lf 1384583) (lf 1384583)) (node (lf 12416524455) (lf 1144031961552699399) (lf 12416524455) (lf 12416524455)) (node (lf 14027399367) (lf 113258019946574) (lf 14027399367) (lf 14027399367)) (node (lf 1941733) (lf 8191201123528620867598) (lf 1941733) (lf 1941733))) (node (node (lf 5436219409) (lf 102265185058823) (lf 5436219409) (lf 5436219409)) (node (lf 97318524510351) (lf 1294460) (lf 97318524510351) (lf 97318524510351)) (node (lf 6107586627) (lf 1022421578547707918) (lf 6107586627) (lf 6107586627)) (node (lf 1728691) (lf 1153035863883120662) (lf 1728691) (lf 1728691))) (node (node (lf 14563877015) (lf 1026916381478387758) (lf 14563877015) (lf 14563877015)) (node (lf 9002839869819446395028) (lf 1026916379263713326) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16711885015) (lf 1044959918857977888) (lf 16711885015) (lf 16711885015)) (node (lf 1711436586065756220) (lf 8191237165519779430438) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 8191210140627843072142) (lf 15301910628) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1564735) (lf 786508) (lf 1564735) (lf 1564735)) (node (lf 1892455) (lf 1022431477776384068) (lf 1892455) (lf 1892455)) (lf 3522851))))) (node (node (node (node (node (lf 90119) (lf 3309861) (lf 90119) (lf 90119)) (node (lf 158336117121048) (lf 15436144742) (lf 158336117121048) (lf 158336117121048)) (node (lf 12819325103) (lf 117661569302606) (lf 12819325103) (lf 12819325103)) (node (lf 131407277777063) (lf 140754334285892) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1646725) (lf 3490139) (lf 1646725) (lf 1646725)) (node (lf 12416589993) (lf 125353386082394) (lf 12416589993) (lf 12416589993)) (node (lf 15638012101) (lf 1117005965608026190) (lf 15638012101) (lf 15638012101)) (node (lf 7449927759) (lf 1153035863346249742) (lf 7449927759) (lf 7449927759))) (node (node (lf 10805715085) (lf 1294471) (lf 10805715085) (lf 10805715085)) (node (lf 131404458762415) (lf 117658348159062) (lf 131404458762415) (lf 131404458762415)) (node (lf 14430134467) (lf 1044959917650018318) (lf 14430134467) (lf 14430134467)) (node (lf 8121131061) (lf 1153009475872096282) (lf 8121131061) (lf 8121131061))) (node (node (lf 14563942553) (lf 1144009971790233646) (lf 14563942553) (lf 14563942553)) (node (lf 12819308711) (lf 1035923580129165358) (lf 12819308711) (lf 12819308711)) (node (lf 16711884953) (lf 1022418281489170468) (lf 16711884953) (lf 16711884953)) (node (lf 14093884496544902529086) (lf 8191327237512327004198) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1204359) (lf 3227961) (lf 1204359) (lf 1204359)) (node (lf 1351717) (lf 9060433996) (lf 1351717) (lf 1351717)) (node (lf 13624729795) (lf 15301640282) (lf 13624729795) (lf 13624729795)) (node (lf 108807751456828358694338600) (lf 1044959923018727518) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 13624254603) (lf 3457383) (lf 13624254603) (lf 13624254603)) (node (lf 12550758563) (lf 8322285573) (lf 12550758563) (lf 12550758563)) (node (lf 12249124496039062568972) (lf 8322285658) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16040927441) (lf 1153012774004375572) (lf 16040927441) (lf 16040927441))) (node (node (lf 14161191059) (lf 10604306556) (lf 14161191059) (lf 14161191059)) (node (lf 1369121227708629008) (lf 810742496027377708) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 2007189) (lf 1022431474555158548) (lf 2007189) (lf 2007189)) (node (lf 7986798679) (lf 1153018272367902752) (lf 7986798679) (lf 7986798679))) (node (node (lf 12684894363) (lf 1026919680147488820) (lf 12684894363) (lf 12684894363)) (node (lf 1107989974287171734) (lf 98962086920244) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 69825364451415) (lf 1022425978204897318) (lf 69825364451415) (lf 69825364451415)) (node (lf 3293443) (lf 8560289146082511536176) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1220741) (lf 3227973) (lf 1220741) (lf 1220741)) (node (lf 8412526040113757855876) (lf 963883579015348302) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 98530627489893313900199942) (lf 139653412798566) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 892971) (lf 1153012773467504652) (lf 892971) (lf 892971))) (node (node (lf 9961448974183116652550) (lf 3252619) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 95119232770189) (lf 1144040758115811430) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912858267791) (lf 1022395190134030348) (lf 114912858267791) (lf 114912858267791)) (node (lf 1153052362329948336) (lf 1153040261795479572) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 1482901) (lf 963864887317676076) (lf 1482901) (lf 1482901)) (node (lf 1466531) (lf 94564443062316) (lf 1466531) (lf 1466531)) (node (lf 122610110882003) (lf 1130525562327777302) (lf 122610110882003) (lf 122610110882003)) (node (lf 13872496543862660726840) (lf 1153043561135718432) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1548437) (lf 102263641817146) (lf 1548437) (lf 1548437)) (node (lf 1116994424494424216) (lf 1144013269855060020) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 12986944728738332016672) (lf 140749300326448) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3326221) (lf 1153029269497610302) (lf 3326221) (lf 3326221)))) (node (node (node (lf 598023) (lf 3244369) (lf 598023) (lf 598023)) (node (lf 3288670247) (lf 117656670437462) (lf 3288670247) (lf 3288670247)) (node (lf 4899528773) (lf 139646433460300) (lf 4899528773) (lf 4899528773)) (node (lf 1859755) (lf 8191020979543525720078) (lf 1859755) (lf 1859755))) (node (node (lf 7600842271574514024582) (lf 3383707) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 8707709974640019669132) (lf 98966650716212) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53331750412365) (lf 1044959917515800588) (lf 53331750412365) (lf 53331750412365)) (node (lf 2007251) (lf 8191183113528157863958) (lf 2007251) (lf 2007251))) (node (node (lf 3825410071) (lf 837765197128482862) (lf 3825410071) (lf 3825410071)) (node (lf 93091568025198314593222676) (lf 11677679662) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9076798001593970114710) (lf 140754333941786) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445854497302006923448) (lf 6789194543922755797030) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 105014032031887) (lf 14362001415) (lf 105014032031887) (lf 105014032031887)) (node (lf 1548349) (lf 963872580879171642) (lf 1548349) (lf 1548349)) (node (lf 107598678076773038304280612) (lf 1022435875286089788) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3277079) (lf 1153043563685855302) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 155659) (lf 3260711) (lf 155659) (lf 155659)) (node (lf 10805829785) (lf 16644104312) (lf 10805829785) (lf 10805829785)) (node (lf 140200551866527) (lf 126457662455886) (lf 140200551866527) (lf 140200551866527)) (node (lf 9076870068535266394310) (lf 1044959921408114758) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1384601) (lf 3408225) (lf 1384601) (lf 1384601)) (node (lf 1400875) (lf 136348502523994) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 1035945568885227606) (lf 1663051) (lf 1663051)) (node (lf 7449731119) (lf 1153049057485979662) (lf 7449731119) (lf 7449731119))) (node (node (lf 14027071633) (lf 113260301967438) (lf 14027071633) (lf 14027071633)) (node (lf 7010555477762724118670) (lf 125354929586266) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14564352149) (lf 140754333843470) (lf 14564352149) (lf 14564352149)) (node (lf 16712114405) (lf 8191183115727181119514) (lf 16712114405) (lf 16712114405))) (node (node (lf 50031738707979) (lf 12080685108) (lf 50031738707979) (lf 50031738707979)) (node (lf 16577405095) (lf 7896044232040197341236) (lf 16577405095) (lf 16577405095)) (node (lf 12765696389844703002698) (lf 1022425978070679588) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 141304358953183) (lf 8191183127821809025072) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 1335435) (lf 3359035) (lf 1335435) (lf 1335435)) (node (lf 88253503491431971867082756) (lf 125353251864652) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1613893) (lf 17046683738) (lf 1613893) (lf 1613893)) (node (lf 16712016103) (lf 140754334580840) (lf 16712016103) (lf 16712016103))) (node (node (lf 11476885643) (lf 3260777) (lf 11476885643) (lf 11476885643)) (node (lf 33538124898341) (lf 139647037456480) (lf 33538124898341) (lf 33538124898341)) (node (lf 52232238784583) (lf 126452159529050) (lf 52232238784583) (lf 52232238784583)) (node (lf 15906709713) (lf 7969822183543728963604) (lf 15906709713) (lf 15906709713))) (node (node (lf 14161240211) (lf 783720902088310828) (lf 14161240211) (lf 14161240211)) (node (lf 11879686313) (lf 9371756731943835041836) (lf 11879686313) (lf 11879686313)) (node (lf 48934106587207) (lf 140752723279892) (lf 48934106587207) (lf 48934106587207)) (node (lf 2040055) (lf 1153024869437767712) (lf 2040055) (lf 2040055))) (node (node (lf 1269909) (lf 98965107212340) (lf 1269909) (lf 1269909)) (node (lf 1405154423310975000) (lf 8412643138097551884340) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 122609976598687) (lf 1130525563401519142) (lf 122609976598687) (lf 122609976598687)) (node (lf 3383707) (lf 1153024871048380472) (lf 3383707) (lf 3383707)))) (node (node (node (lf 122887) (lf 3211591) (lf 122887) (lf 122887)) (node (lf 88859811084653856798556166) (lf 113258758144078) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127007486189767) (lf 113256140750924) (lf 127007486189767) (lf 127007486189767)) (node (lf 614443) (lf 1153022669072302092) (lf 614443) (lf 614443))) (node (node (lf 9961593105863866925062) (lf 3449251) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 130304007577765) (lf 136348502556792) (lf 130304007577765) (lf 130304007577765)) (node (lf 113813078204559) (lf 1022405085738827788) (lf 113813078204559) (lf 113813078204559)) (node (lf 958563) (lf 1153006177068728342) (lf 958563) (lf 958563))) (node (node (lf 1252047977019793414) (lf 94564442800135) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 31339638579237) (lf 9371909854331165917228) (lf 31339638579237) (lf 31339638579237)) (node (lf 122610110881943) (lf 1022405086678351898) (lf 122610110881943) (lf 122610110881943)) (node (lf 136905775325369) (lf 6789194542823244169252) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 88521357615247) (lf 1144016568860000314) (lf 88521357615247) (lf 88521357615247)) (node (lf 94905178124558541550665770) (lf 9150620987438333214772) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1585320401054597152) (lf 1022420481854636088) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3260687) (lf 8191327250706466537534) (lf 3260687) (lf 3260687)))) (node (node (node (lf 598033) (lf 3424599) (lf 598033) (lf 598033)) (node (lf 3825541157) (lf 1035945570965700694) (lf 3825541157) (lf 3825541157)) (node (lf 5436416069) (lf 8486466157483194499150) (lf 5436416069) (lf 5436416069)) (node (lf 9224444023323630321834) (lf 1153006176531857422) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 3288473615) (lf 3506559) (lf 3288473615) (lf 3288473615)) (node (lf 26941189316623) (lf 13825720398) (lf 26941189316623) (lf 26941189316623)) (node (lf 12396644407632502259728) (lf 1022399588314824718) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2023635) (lf 8191210135125922136086) (lf 2023635) (lf 2023635))) (node (node (lf 5972893717) (lf 11678048302) (lf 5972893717) (lf 5972893717)) (node (lf 103915996995749) (lf 136351119769646) (lf 103915996995749) (lf 103915996995749)) (node (lf 66526963769417) (lf 1022418281220735008) (lf 66526963769417) (lf 66526963769417)) (node (lf 1040507) (lf 8191183122324250886182) (lf 1040507) (lf 1040507))) (node (node (lf 122606218043535) (lf 737287) (lf 122606218043535) (lf 122606218043535)) (node (lf 68723570810925) (lf 1116994970223067194) (lf 68723570810925) (lf 68723570810925)) (node (lf 134706081079461) (lf 140752723607612) (lf 134706081079461) (lf 134706081079461)) (node (lf 3195163) (lf 1153043564356943952) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 548883) (lf 3522861) (lf 548883) (lf 548883)) (node (lf 2617548835) (lf 1106044) (lf 2617548835) (lf 2617548835)) (node (lf 140200551768223) (lf 14362034262) (lf 140200551768223) (lf 140200551768223)) (node (lf 1908841) (lf 1022439175163199568) (lf 1908841) (lf 1908841))) (node (node (lf 1138699) (lf 3514795) (lf 1138699) (lf 1138699)) (node (lf 3959808043) (lf 139646433181703) (lf 3959808043) (lf 3959808043)) (node (lf 13893198019) (lf 1026938369496318038) (lf 13893198019) (lf 13893198019)) (node (lf 1958063) (lf 1153003977911222292) (lf 1958063) (lf 1958063))) (node (node (lf 1543675923) (lf 10604290144) (lf 1543675923) (lf 1543675923)) (node (lf 8781505959783715618958) (lf 125354929586272) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1777861) (lf 1022407285298987028) (lf 1777861) (lf 1777861)) (node (lf 16443547829) (lf 1153035864151556122) (lf 16443547829) (lf 16443547829))) (node (node (lf 10671579275) (lf 98965106819124) (lf 10671579275) (lf 10671579275)) (node (lf 12013854871) (lf 12080332852) (lf 12013854871) (lf 12013854871)) (node (lf 1826911) (lf 1044959919126413348) (lf 1826911) (lf 1826911)) (node (lf 9445881521099733975230) (lf 1153024870511509552) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1597603) (lf 3522875) (lf 1597603) (lf 1597603)) (node (lf 125906229436579) (lf 126452897726540) (lf 125906229436579) (lf 125906229436579)) (node (lf 11953940559313576148996) (lf 1015904) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15638241481) (lf 1153003977374351372) (lf 15638241481) (lf 15638241481))) (node (node (lf 9887652990688889487364) (lf 3391851) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 33538124849165) (lf 1117018059967332359) (lf 33538124849165) (lf 33538124849165)) (node (lf 52232104501263) (lf 1144039658134208608) (lf 52232104501263) (lf 52232104501263)) (node (lf 15906513073) (lf 8191210134026410508308) (lf 15906513073) (lf 15906513073))) (node (node (lf 1243006692703223812) (lf 837764097616855084) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 3959857203) (lf 11543461932) (lf 3959857203) (lf 3959857203)) (node (lf 47834326425623) (lf 1022413882503069718) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577781975) (lf 1153029267484344352) (lf 16577781975) (lf 16577781975))) (node (node (lf 10805747853) (lf 12482723847) (lf 10805747853) (lf 10805747853)) (node (lf 11511308765289616048152) (lf 963869282344288308) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 122609909481630) (lf 1022418282294476848) (lf 122609909481630) (lf 122609909481630)) (node (lf 3260681) (lf 8191210156016643063868) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1171591) (lf 3342663) (lf 1171591) (lf 1171591)) (node (lf 11745435815) (lf 1035941170838618119) (lf 11745435815) (lf 11745435815)) (node (lf 127008023044291) (lf 117656066375756) (lf 127008023044291) (lf 127008023044291)) (node (lf 2056429) (lf 8191246158425383026700) (lf 2056429) (lf 2056429))) (node (node (lf 113811198713999) (lf 3375485) (lf 113811198713999) (lf 113811198713999)) (node (lf 103915460010125) (lf 139647037456508) (lf 103915460010125) (lf 103915460010125)) (node (lf 8781650092566125297862) (lf 1022418279878557708) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 974931) (lf 1153009475603660822) (lf 974931) (lf 974931))) (node (node (lf 10671546515) (lf 1035922481221517356) (lf 10671546515) (lf 10671546515)) (node (lf 33538930286613) (lf 1144008871808598060) (lf 33538930286613) (lf 33538930286613)) (node (lf 118211661586583) (lf 1022420479841370138) (lf 118211661586583) (lf 118211661586583)) (node (lf 141303956185305) (lf 8191201135623248773156) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 105014166282391) (lf 1089612) (lf 105014166282391) (lf 105014166282391)) (node (lf 105016045559979) (lf 12482986042) (lf 105016045559979) (lf 105016045559979)) (node (lf 1876195) (lf 1022435875017654328) (lf 1876195) (lf 1876195)) (node (lf 3195157) (lf 1153049060707205182) (lf 3195157) (lf 3195157)))) (node (node (node (lf 79791760605869320014184452) (lf 3211609) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 7046897705) (lf 117656670666838) (lf 7046897705) (lf 7046897705)) (node (lf 7047094345) (lf 113258019897422) (lf 7047094345) (lf 7047094345)) (node (lf 8389501005) (lf 1153012773601722382) (lf 8389501005) (lf 8389501005))) (node (node (lf 5435957261) (lf 1105925) (lf 5435957261) (lf 5435957261)) (node (lf 34637770711055) (lf 15302115428) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912791167120) (lf 1022408384407977998) (lf 114912791167120) (lf 114912791167120)) (node (lf 2056371) (lf 8191246163922941165590) (lf 2056371) (lf 2056371))) (node (node (lf 10268893333) (lf 95663551791111) (lf 10268893333) (lf 10268893333)) (node (lf 103915996881045) (lf 8486430111093989425198) (lf 103915996881045) (lf 103915996881045)) (node (lf 103972048137830297584074776) (lf 1022431475360464928) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2056379) (lf 1153024869840420902) (lf 2056379) (lf 2056379))) (node (node (lf 8191075032088930599054) (lf 786439) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12685107373) (lf 13825065036) (lf 12685107373) (lf 12685107373)) (node (lf 8707908163813707907236) (lf 140750239850558) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3211553) (lf 1153049062854688862) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 1204357) (lf 3309873) (lf 1204357) (lf 1204357)) (node (lf 11476967587) (lf 17046757502) (lf 11476967587) (lf 11476967587)) (node (lf 5033746499) (lf 136353804124246) (lf 5033746499) (lf 5033746499)) (node (lf 66527500755017) (lf 1022439175700070488) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 5033385995) (lf 3457381) (lf 5033385995) (lf 5033385995)) (node (lf 11611234443) (lf 125353386082400) (lf 11611234443) (lf 11611234443)) (node (lf 44535388872717) (lf 1035945570361720918) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114718415) (lf 7969714097152671875092) (lf 17114718415) (lf 17114718415))) (node (node (lf 1812127763) (lf 126454441484390) (lf 1812127763) (lf 1812127763)) (node (lf 1369121227842879528) (lf 126454441410662) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 14564237461) (lf 1022420479438716948) (lf 14564237461) (lf 14564237461)) (node (lf 8121147495) (lf 1153043560733065242) (lf 8121147495) (lf 8121147495))) (node (node (lf 102815008776339) (lf 98962489376775) (lf 102815008776339) (lf 102815008776339)) (node (lf 855785096216887446) (lf 136351522422836) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 53332690001999) (lf 1022418281623388198) (lf 53332690001999) (lf 53332690001999)) (node (lf 3162371) (lf 1153030368069730352) (lf 3162371) (lf 3162371)))) (node (node (node (lf 172037) (lf 3350935) (lf 172037) (lf 172037)) (node (lf 6641602578041397330052) (lf 9060712524) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1026930679425286276) (lf 15301836900) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16712016041) (lf 8191075021639542636556) (lf 16712016041) (lf 16712016041))) (node (node (lf 11610988683) (lf 3482023) (lf 11610988683) (lf 11610988683)) (node (lf 97318390292645) (lf 1117019160485757030) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912858300615) (lf 1144040757646032998) (lf 114912858300615) (lf 114912858300615)) (node (lf 17248690353) (lf 8191246162823429537812) (lf 17248690353) (lf 17248690353))) (node (node (lf 12147925139) (lf 94566926090284) (lf 12147925139) (lf 12147925139)) (node (lf 12550840499) (lf 136350985551916) (lf 12550840499) (lf 12550840499)) (node (lf 103367511432038939215151126) (lf 1022425977131155478) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 66527500640313) (lf 1153035864554209312) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1319053) (lf 963872580610506759) (lf 1319053) (lf 1319053)) (node (lf 16711622825) (lf 9371909858729212428340) (lf 16711622825) (lf 16711622825)) (node (lf 53332690018337) (lf 1022431476434206768) (lf 53332690018337) (lf 53332690018337)) (node (lf 3195149) (lf 1153035866433257532) (lf 3195149) (lf 3195149)))) (node (node (node (lf 57349) (lf 3457359) (lf 57349) (lf 57349)) (node (lf 15503581351) (lf 1144027563976278094) (lf 15503581351) (lf 15503581351)) (node (lf 8486466154191170060422) (lf 8322236492) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2056431) (lf 1153040261258608652) (lf 2056431) (lf 2056431))) (node (node (lf 6420178585566483398790) (lf 3473789) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 6936768500368374268044) (lf 11678236718) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8781650092566125265038) (lf 1022425976460066828) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 111830139851395718072385586) (lf 1153012774138593302) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7895918115861830975622) (lf 94566926483500) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 93089501971846011145191444) (lf 102266258800686) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8191327264458147414166) (lf 1022435873004388378) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9445854497302812360920) (lf 8191246171619522560036) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 122608365609119) (lf 13825064967) (lf 122608365609119) (lf 122608365609119)) (node (lf 9224227824150620029082) (lf 136351925076026) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1876069) (lf 140754334187576) (lf 1876069) (lf 1876069)) (node (lf 3326229) (lf 8191291226307494019142) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1646727) (lf 3359067) (lf 1646727) (lf 1646727)) (node (lf 15637749927) (lf 1144031962157006934) (lf 15637749927) (lf 15637749927)) (node (lf 14564270279) (lf 1144027563506270286) (lf 14564270279) (lf 14564270279)) (node (lf 1941677) (lf 1153024868229808142) (lf 1941677) (lf 1941677))) (node (node (lf 9731956877) (lf 102265185689658) (lf 9731956877) (lf 9731956877)) (node (lf 105015240155303) (lf 17046945918) (lf 105015240155303) (lf 105015240155303)) (node (lf 6107586579) (lf 1022424877082640398) (lf 6107586579) (lf 6107586579)) (node (lf 9224480056518695862450) (lf 1153040261929697302) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10805780629) (lf 1035923578652311559) (lf 10805780629) (lf 10805780629)) (node (lf 9002857884217955877012) (lf 1035923578652672046) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14564384921) (lf 140752723378208) (lf 14564384921) (lf 14564384921)) (node (lf 1711436586065690684) (lf 8191246172719034187814) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 8191210140077751713934) (lf 15301927012) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 69823216705583) (lf 15301640268) (lf 69823216705583) (lf 69823216705583)) (node (lf 57731273252903) (lf 1022435875822960708) (lf 57731273252903) (lf 57731273252903)) (lf 3178789))))) (node (node (node (node (node (lf 155655) (lf 3162407) (lf 155655) (lf 155655)) (node (lf 158336117121040) (lf 16643981317) (lf 158336117121040) (lf 158336117121040)) (node (lf 12819325087) (lf 13825163342) (lf 12819325087) (lf 12819325087)) (node (lf 128108608413863) (lf 1022431477910601798) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1253521) (lf 3539291) (lf 1253521) (lf 1253521)) (node (lf 15637815465) (lf 126452763508826) (lf 15637815465) (lf 15637815465)) (node (lf 14564335817) (lf 1144027563506499662) (lf 14564335817) (lf 14564335817)) (node (lf 7449927727) (lf 8191327224318187470862) (lf 7449927727) (lf 7449927727))) (node (node (lf 11879456909) (lf 10604290124) (lf 11879456909) (lf 11879456909)) (node (lf 96218744414351) (lf 117658348388438) (lf 96218744414351) (lf 96218744414351)) (node (lf 14430134419) (lf 140747018625038) (lf 14430134419) (lf 14430134419)) (node (lf 8389566565) (lf 8191093043734633545754) (lf 8389566565) (lf 8389566565))) (node (node (lf 14564139161) (lf 1144009971319816199) (lf 14564139161) (lf 14564139161)) (node (lf 12819308695) (lf 1116988373421981742) (lf 12819308695) (lf 12819308695)) (node (lf 1117012018962432152) (lf 1022420480512458788) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 14093884496544902398014) (lf 1153040263003439142) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1335431) (lf 3277113) (lf 1335431) (lf 1335431)) (node (lf 55528894275619) (lf 8926265420) (lf 55528894275619) (lf 55528894275619)) (node (lf 14161600707) (lf 15435874394) (lf 14161600707) (lf 14161600707)) (node (lf 13282196222757367775272) (lf 140752723886174) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 10403045515) (lf 3178857) (lf 10403045515) (lf 10403045515)) (node (lf 12550758539) (lf 8926494816) (lf 12550758539) (lf 12550758539)) (node (lf 12249124497688531337228) (lf 139646433230938) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 16040927409) (lf 1153018271562596372) (lf 16040927409) (lf 16040927409))) (node (node (lf 10403111059) (lf 139648581017726) (lf 10403111059) (lf 10403111059)) (node (lf 11879702701) (lf 7600869300864496861228) (lf 11879702701) (lf 11879702701)) (node (lf 16443285653) (lf 1022435872601735188) (lf 16443285653) (lf 16443285653)) (node (lf 17114800375) (lf 7969822190140798730272) (lf 17114800375) (lf 17114800375))) (node (node (lf 1319067) (lf 1035926879268028468) (lf 1319067) (lf 1319067)) (node (lf 1107989973884518550) (lf 98962489573428) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 69825364451407) (lf 1022431475763118118) (lf 69825364451407) (lf 69825364451407)) (node (lf 3326211) (lf 1153043562209460272) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1351813) (lf 3260741) (lf 1351813) (lf 1351813)) (node (lf 1368103) (lf 113258623877198) (lf 1368103) (lf 1368103)) (node (lf 98531217785703672605851654) (lf 16644014200) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 909411) (lf 8191147079233580695564) (lf 909411) (lf 909411))) (node (node (lf 9961593089371192508422) (lf 3375481) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 103915460059277) (lf 1144040757645852679) (lf 103915460059277) (lf 103915460059277)) (node (lf 131406606508239) (lf 1022398488668962828) (lf 131406606508239) (lf 131406606508239)) (node (lf 1153052362061512880) (lf 1153043560330412052) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 1237015) (lf 94566926204972) (lf 1237015) (lf 1237015)) (node (lf 1466515) (lf 927836089560449068) (lf 1466515) (lf 1466515)) (node (lf 119311441748119) (lf 1044959918186889238) (lf 119311441748119) (lf 119311441748119)) (node (lf 13872496542763149099064) (lf 1153049058693939232) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1548429) (lf 102261024309253) (lf 1548429) (lf 1548429)) (node (lf 1531963) (lf 1026919677798645812) (lf 1531963) (lf 1531963)) (node (lf 1585320401457315872) (lf 140752723509296) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3162383) (lf 8191246185913173721150) (lf 3162383) (lf 3162383)))) (node (node (node (lf 335877) (lf 3260753) (lf 335877) (lf 335877)) (node (lf 3825541159) (lf 117656804655190) (lf 3825541159) (lf 3825541159)) (node (lf 5436416071) (lf 963883575995449422) (lf 5436416071) (lf 5436416071)) (node (lf 2056395) (lf 1153002877996924942) (lf 2056395) (lf 2056395))) (node (node (lf 1187857) (lf 3408255) (lf 1187857) (lf 1187857)) (node (lf 8707709976289488437388) (lf 1144013272002838580) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 53331750412361) (lf 140752723214348) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007219) (lf 1153022669743390742) (lf 2007219) (lf 2007219))) (node (node (lf 5972893719) (lf 837765197262700590) (lf 5972893719) (lf 5972893719)) (node (lf 103916265447603) (lf 11677728814) (lf 103916265447603) (lf 103916265447603)) (node (lf 1777753) (lf 1022407286104293408) (lf 1777753) (lf 1777753)) (node (lf 9445854496202495295672) (lf 8191147093527231856678) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 122606218076303) (lf 14362402902) (lf 122606218076303) (lf 122606218076303)) (node (lf 33539064504365) (lf 963872581281824826) (lf 33539064504365) (lf 33539064504365)) (node (lf 107598678076771388835266596) (lf 1022439173821022268) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3293463) (lf 1153049061244076102) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 286731) (lf 3309863) (lf 286731) (lf 286731)) (node (lf 10805829777) (lf 1015813) (lf 10805829777) (lf 10805829777)) (node (lf 12819226783) (lf 136353267253326) (lf 12819226783) (lf 12819226783)) (node (lf 9076870068535266394278) (lf 140752723689542) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1646745) (lf 3440993) (lf 1646745) (lf 1646745)) (node (lf 3154485291) (lf 8926494810) (lf 3154485291) (lf 3154485291)) (node (lf 5302231115) (lf 1117010363385856086) (lf 5302231115) (lf 5302231115)) (node (lf 1958119) (lf 5903633724897170210836) (lf 1958119) (lf 1958119))) (node (node (lf 14027202705) (lf 117658348478550) (lf 14027202705) (lf 14027202705)) (node (lf 8781505959783715651750) (lf 126454441230426) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1728709) (lf 1022399588717477908) (lf 1728709) (lf 1728709)) (node (lf 2040053) (lf 1153024869035114522) (lf 2040053) (lf 2040053))) (node (node (lf 1270046982567772170) (lf 12080021511) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 16577405079) (lf 12080218164) (lf 16577405079) (lf 16577405079)) (node (lf 12765696389844703002650) (lf 1022431475628900388) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 141304358756543) (lf 8560118009296671146032) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1597579) (lf 3391803) (lf 1597579) (lf 1597579)) (node (lf 88255274378863047984037892) (lf 125351037075463) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 55530505183301) (lf 15301640288) (lf 55530505183301) (lf 55530505183301)) (node (lf 15638257865) (lf 1152999579327774732) (lf 15638257865) (lf 15638257865))) (node (node (lf 13624369291) (lf 3309929) (lf 13624369291) (lf 13624369291)) (node (lf 33538393350181) (lf 1035953267547095140) (lf 33538393350181) (lf 33538393350181)) (node (lf 44535523106831) (lf 136347764326490) (lf 44535523106831) (lf 44535523106831)) (node (lf 15906709681) (lf 1153022669609173012) (lf 15906709681) (lf 15906709681))) (node (node (lf 7748434236364146507923) (lf 810742499852582956) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879686289) (lf 102266124582956) (lf 11879686289) (lf 11879686289)) (node (lf 52232775721031) (lf 140754333892628) (lf 52232775721031) (lf 52232775721031)) (node (lf 17114783975) (lf 1153025968949411872) (lf 17114783975) (lf 17114783975))) (node (node (lf 12684845197) (lf 1144013270325116980) (lf 12684845197) (lf 12684845197)) (node (lf 1405189058262892584) (lf 8486430114392524308532) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 140202699579551) (lf 1044959919260631078) (lf 140202699579551) (lf 140202699579551)) (node (lf 3178761) (lf 8191210153817619808312) (lf 3178761) (lf 3178761)))) (node (node (node (lf 188423) (lf 3227975) (lf 188423) (lf 188423)) (node (lf 10847144904496058220550) (lf 1026933973664432206) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 127008023060679) (lf 1026938369496236108) (lf 127008023060679) (lf 127008023060679)) (node (lf 109412288176133264657432618) (lf 1153024868095590412) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 113809185431691) (lf 3473785) (lf 113809185431691) (lf 113809185431691)) (node (lf 103915728511117) (lf 1144050653854679160) (lf 103915728511117) (lf 103915728511117)) (node (lf 122609439662223) (lf 1022407284762116108) (lf 122609439662223) (lf 122609439662223)) (node (lf 958547) (lf 6789122477532624715798) (lf 958547) (lf 958547))) (node (node (lf 1252047976952643590) (lf 94567060471852) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 33538661834789) (lf 94564443177004) (lf 33538661834789) (lf 33538661834789)) (node (lf 119311441649815) (lf 1022408385213284378) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905641238745) (lf 8560081973902582349860) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 105014166282395) (lf 1144016568389681159) (lf 105014166282395) (lf 105014166282395)) (node (lf 94905178115550791936065562) (lf 12482871354) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1859683) (lf 1022424879901212728) (lf 1859683) (lf 1859683)) (node (lf 3293455) (lf 1153040264614051902) (lf 3293455) (lf 3293455)))) (node (node (node (lf 335897) (lf 3473751) (lf 335897) (lf 335897)) (node (lf 7046766629) (lf 1035945571099918422) (lf 7046766629) (lf 7046766629)) (node (lf 5973286981) (lf 963883578277150798) (lf 5973286981) (lf 5973286981)) (node (lf 8389501029) (lf 1153009475066789902) (lf 8389501029) (lf 8389501029))) (node (node (lf 5435957263) (lf 3539327) (lf 5435957263) (lf 5435957263)) (node (lf 34637904994319) (lf 14362591318) (lf 34637904994319) (lf 34637904994319)) (node (lf 12396644407632368042000) (lf 1022401787338113038) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2023603) (lf 1153025968278323222) (lf 2023603) (lf 2023603))) (node (node (lf 3825475609) (lf 963865986695086126) (lf 3825475609) (lf 3825475609)) (node (lf 103916265447589) (lf 11677958190) (lf 103916265447589) (lf 103916265447589)) (node (lf 66526963769369) (lf 1022420480244023328) (lf 66526963769369) (lf 66526963769369)) (node (lf 1007707) (lf 8560118003799113007142) (lf 1007707) (lf 1007707))) (node (node (lf 122608365592727) (lf 1106010) (lf 122608365592727) (lf 122608365592727)) (node (lf 1423171021246464044) (lf 102262903619642) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 130307497435301) (lf 140754334220348) (lf 130307497435301) (lf 130307497435301)) (node (lf 3244315) (lf 1153049061915164752) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 548899) (lf 3211569) (lf 548899) (lf 548899)) (node (lf 2886000675) (lf 17046683653) (lf 2886000675) (lf 2886000675)) (node (lf 1144019321196232862) (lf 14362083414) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 66527500755045) (lf 1044959922079203408) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1006739467) (lf 3375461) (lf 1006739467) (lf 1006739467)) (node (lf 11745468587) (lf 139647037456474) (lf 11745468587) (lf 11745468587)) (node (lf 13893197963) (lf 117656066457686) (lf 13893197963) (lf 13893197963)) (node (lf 17114718439) (lf 8191048004439824875540) (lf 17114718439) (lf 17114718439))) (node (node (lf 1812111379) (lf 10604306528) (lf 1812111379) (lf 1812111379)) (node (lf 8781505959233624260750) (lf 10604216416) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 2007257) (lf 1022408384810631188) (lf 2007257) (lf 2007257)) (node (lf 2007221) (lf 8191327230915257237530) (lf 2007221) (lf 2007221))) (node (node (lf 12550660251) (lf 927840488345157684) (lf 12550660251) (lf 12550660251)) (node (lf 12819161239) (lf 12080382004) (lf 12819161239) (lf 12819161239)) (node (lf 53332690034775) (lf 140752723410980) (lf 53332690034775) (lf 53332690034775)) (node (lf 9408965512754617893054) (lf 1153025970023153712) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 7158066364012550996100) (lf 3309885) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 99517413531813) (lf 136348368306252) (lf 99517413531813) (lf 99517413531813)) (node (lf 11953940561512800755716) (lf 17046683744) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 15638241449) (lf 1153006176397639692) (lf 15638241449) (lf 15638241449))) (node (node (lf 9887797105876965343236) (lf 3441003) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 90673421238059478307651620) (lf 125353386279012) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 100949364644900102929465414) (lf 126452159529056) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 17248886993) (lf 1153025968144105492) (lf 17248886993) (lf 17248886993))) (node (node (lf 10182836929063844724740) (lf 11543814188) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 3557187619) (lf 11543511084) (lf 3557187619) (lf 3557187619)) (node (lf 52232641372183) (lf 1022418280549646358) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023655) (lf 8191246169420499304480) (lf 2023655) (lf 2023655))) (node (node (lf 12684894357) (lf 12483354682) (lf 12684894357) (lf 12684894357)) (node (lf 12416622761) (lf 963869282746941492) (lf 12416622761) (lf 12416622761)) (node (lf 139652943757470) (lf 1022420481317765168) (lf 139652943757470) (lf 139652943757470)) (node (lf 3293449) (lf 1153025970828460092) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1237127) (lf 3375437) (lf 1237127) (lf 1237127)) (node (lf 15503532199) (lf 1035941173053407310) (lf 15503532199) (lf 15503532199)) (node (lf 127008023109831) (lf 6443188300) (lf 127008023109831) (lf 127008023109831)) (node (lf 1941707) (lf 1153030365653811212) (lf 1941707) (lf 1941707))) (node (node (lf 96217938911371) (lf 3391869) (lf 96217938911371) (lf 96217938911371)) (node (lf 130304812884133) (lf 810742501530304556) (lf 130304812884133) (lf 130304812884133)) (node (lf 8191291231262545068174) (lf 1022420478901846028) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 974899) (lf 8191093041535610290198) (lf 974899) (lf 974899))) (node (node (lf 118208171532435) (lf 1035922481355735084) (lf 118208171532435) (lf 118208171532435)) (node (lf 31339638464533) (lf 98967723868206) (lf 31339638464533) (lf 31339638464533)) (node (lf 122609976533143) (lf 1022424877887946778) (lf 122609976533143) (lf 122609976533143)) (node (lf 141303956185273) (lf 1153024869706203172) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 122606352326807) (lf 622599) (lf 122606352326807) (lf 122606352326807)) (node (lf 105016045559963) (lf 12483035194) (lf 105016045559963) (lf 105016045559963)) (node (lf 1892579) (lf 1022439173552586808) (lf 1892579) (lf 1892579)) (node (lf 3227925) (lf 1153040265016705092) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1187975) (lf 3227993) (lf 1187975) (lf 1187975)) (node (lf 11342766245) (lf 117656804884566) (lf 11342766245) (lf 11342766245)) (node (lf 7047159881) (lf 1144027563506221134) (lf 7047159881) (lf 7047159881)) (node (lf 8389500973) (lf 1153018271159943182) (lf 8389500973) (lf 8389500973))) (node (node (lf 3288604689) (lf 125353386082309) (lf 3288604689) (lf 3288604689)) (node (lf 61026049777679) (lf 15436333158) (lf 61026049777679) (lf 61026049777679)) (node (lf 1728595) (lf 1022413881966198798) (lf 1728595) (lf 1728595)) (node (lf 1859795) (lf 1153030366324899862) (lf 1859795) (lf 1859795))) (node (node (lf 10805780631) (lf 95666572050478) (lf 10805780631) (lf 10805780631)) (node (lf 9002857885867424759972) (lf 927837189072076846) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12691900407449987383320) (lf 1022435873407041568) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 1711436586065756268) (lf 8191210143922015158310) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 8191210140627843104918) (lf 1106016) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12685058221) (lf 14362001484) (lf 12685058221) (lf 12685058221)) (node (lf 9003056068993060733092) (lf 140754334236734) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3244321)))) (node (node (node (node (lf 1335429) (lf 3424565) (lf 1335429) (lf 1335429)) (node (lf 12013838499) (lf 113258623778892) (lf 12013838499) (lf 12013838499)) (node (lf 5570650179) (lf 14362312790) (lf 5570650179) (lf 5570650179)) (node (lf 66527500738633) (lf 1044959922616074328) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 9597722763) (lf 3359079) (lf 9597722763) (lf 9597722763)) (node (lf 11745452195) (lf 126450683084805) (lf 11745452195) (lf 11745452195)) (node (lf 59928820162573) (lf 1117010363654537302) (lf 59928820162573) (lf 59928820162573)) (node (lf 17114718383) (lf 1153009475469443092) (lf 17114718383) (lf 17114718383))) (node (node (lf 3422740499) (lf 136350046134392) (lf 3422740499) (lf 3422740499)) (node (lf 11215841098488869093392) (lf 136350046060664) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16443449493) (lf 1022421578950361108) (lf 16443449493) (lf 16443449493)) (node (lf 8121147479) (lf 7231862355198526914592) (lf 8121147479) (lf 8121147479))) (node (node (lf 102815008776331) (lf 98965106982964) (lf 102815008776331) (lf 102815008776331)) (node (lf 1107989974287270054) (lf 12080611380) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 69825498701911) (lf 1022420480646676518) (lf 69825498701911) (lf 69825498701911)) (node (lf 3195139) (lf 1153035865627951152) (lf 3195139) (lf 3195139)))) (node (node (node (lf 303109) (lf 3547567) (lf 303109) (lf 303109)) (node (lf 8412490009117514285188) (lf 139646903238732) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1630279) (lf 139653278580836) (lf 1630279) (lf 1630279)) (node (lf 9150634525732254580904) (lf 1153009474932572172) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 11611021453) (lf 3359091) (lf 11611021453) (lf 11611021453)) (node (lf 103915728511147) (lf 126452763689062) (lf 103915728511147) (lf 103915728511147)) (node (lf 122609573945547) (lf 1144050653250683000) (lf 122609573945547) (lf 122609573945547)) (node (lf 1153052362330144976) (lf 1153030366190682132) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 1220755) (lf 94563100622855) (lf 1220755) (lf 1220755)) (node (lf 12148170915) (lf 11543740460) (lf 12148170915) (lf 12148170915)) (node (lf 103367511405016791359471638) (lf 1022431474689376278) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 13872496543863466164312) (lf 8191327234213792120864) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1548449) (lf 963872583899070522) (lf 1548449) (lf 1548449)) (node (lf 16711622809) (lf 98962489688116) (lf 16711622809) (lf 16711622809)) (node (lf 53332689952801) (lf 1022435874480783408) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244301) (lf 1153040264479834172) (lf 3244301) (lf 3244301)))) (node (node (node (lf 139271) (lf 3490127) (lf 139271) (lf 139271)) (node (lf 8486285992611741450374) (lf 1144027564110495822) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8486466157489772093574) (lf 125351037239372) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1958091) (lf 8560289126291302236172) (lf 1958091) (lf 1958091))) (node (node (lf 7600770206283894702214) (lf 3506557) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 8707709976289488486564) (lf 837768497341087796) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8781650092016033906830) (lf 1022431474018287628) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2023669) (lf 8191147084731138834454) (lf 2023669) (lf 2023669))) (node (node (lf 1253401) (lf 1144008872278605868) (lf 1253401) (lf 1253401)) (node (lf 93091568025198314593337380) (lf 11677564974) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076798002144061571222) (lf 1022439171539320858) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445854497302812360888) (lf 1153030367264423972) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 87421577519247) (lf 13825531982) (lf 87421577519247) (lf 87421577519247)) (node (lf 9224227824150619963546) (lf 12483264570) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 59930430971973) (lf 1022424880169648188) (lf 59930430971973) (lf 59930430971973)) (node (lf 3162391) (lf 1153035867104346182) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1187973) (lf 3391835) (lf 1187973) (lf 1187973)) (node (lf 11879653541) (lf 8926265434) (lf 11879653541) (lf 11879653541)) (node (lf 15638012103) (lf 8486529207877977800782) (lf 15638012103) (lf 15638012103)) (node (lf 15906676909) (lf 1153029266276384782) (lf 15906676909) (lf 15906676909))) (node (node (lf 10805715087) (lf 1294341) (lf 10805715087) (lf 10805715087)) (node (lf 97318524477583) (lf 10603987020) (lf 97318524477583) (lf 97318524477583)) (node (lf 1761491) (lf 1022425976594284558) (lf 1761491) (lf 1761491)) (node (lf 2007157) (lf 8560289131788860375062) (lf 2007157) (lf 2007157))) (node (node (lf 12416393365) (lf 1035923580867362862) (lf 12416393365) (lf 12416393365)) (node (lf 12819308723) (lf 1116988373153300526) (lf 12819308723) (lf 12819308723)) (node (lf 136903762043081) (lf 140754333990944) (lf 136903762043081) (lf 136903762043081)) (node (lf 14020088513050675347516) (lf 1153030367398641702) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1318945) (lf 15435874309) (lf 1318945) (lf 1318945)) (node (lf 174826577149998) (lf 16643981388) (lf 174826577149998) (lf 174826577149998)) (node (lf 108203214782563847118798918) (lf 1022439174357893188) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3195173))))) (node (node (node (node (node (lf 286727) (lf 3211559) (lf 286727) (lf 286727)) (node (lf 1297089471455625232) (lf 16644087928) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 17114325179) (lf 13825212494) (lf 17114325179) (lf 17114325179)) (node (lf 131407143297191) (lf 1022435875957178438) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1384593) (lf 3318163) (lf 1384593) (lf 1384593)) (node (lf 15637881001) (lf 126452897726554) (lf 15637881001) (lf 15637881001)) (node (lf 15638077641) (lf 117654187360342) (lf 15638077641) (lf 15638077641)) (node (lf 8523735119) (lf 1153040261392826382) (lf 8523735119) (lf 8523735119))) (node (node (lf 14026940557) (lf 10604306508) (lf 14026940557) (lf 14026940557)) (node (lf 105015105872015) (lf 1144031963700510806) (lf 105015105872015) (lf 105015105872015)) (node (lf 1777875) (lf 140752723230734) (lf 1777875) (lf 1777875)) (node (lf 8389566517) (lf 8191102050933888303130) (lf 8389566517) (lf 8389566517))) (node (node (lf 7969822190145161576596) (lf 1144009971924451374) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 16577454265) (lf 102266661453876) (lf 16577454265) (lf 16577454265)) (node (lf 52232909905995) (lf 1130506871569350692) (lf 52232909905995) (lf 52232909905995)) (node (lf 14093884496544365527102) (lf 8560289140584953397286) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1597575) (lf 3309881) (lf 1597575) (lf 1597575)) (node (lf 55528894308389) (lf 6443073543) (lf 55528894308389) (lf 55528894308389)) (node (lf 14161633475) (lf 16643981402) (lf 14161633475) (lf 14161633475)) (node (lf 13282196222757233557544) (lf 140754334498910) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 11476787339) (lf 3211625) (lf 11476787339) (lf 11476787339)) (node (lf 6862972516324592599178) (lf 9060712544) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1695823) (lf 1035953265466703962) (lf 1695823) (lf 1695823)) (node (lf 17248936145) (lf 6936804515414115024916) (lf 17248936145) (lf 17248936145))) (node (node (lf 12013723795) (lf 139648580960263) (lf 12013723795) (lf 12013723795)) (node (lf 11879702697) (lf 810742496966901804) (lf 11879702697) (lf 11879702697)) (node (lf 1098997070428668052) (lf 1022439171136667668) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 16712130791) (lf 8191183119025716002848) (lf 16712130791) (lf 16712130791))) (node (node (lf 10403094669) (lf 1116991672560844852) (lf 10403094669) (lf 10403094669)) (node (lf 1515577) (lf 1026919677798481972) (lf 1515577) (lf 1515577)) (node (lf 69825364418639) (lf 1022435873809694758) (lf 69825364418639) (lf 69825364418639)) (node (lf 3416479) (lf 1153049059767681072) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1613957) (lf 3342661) (lf 1613957) (lf 1613957)) (node (lf 56628003266595) (lf 113258758094926) (lf 56628003266595) (lf 56628003266595)) (node (lf 98531217821732469624815622) (lf 139654620758136) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 909387) (lf 1153018271025725452) (lf 909387) (lf 909387))) (node (node (lf 81605370723237347941498886) (lf 3408249) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 103915728511141) (lf 1144040758250029158) (lf 103915728511141) (lf 103915728511141)) (node (lf 122609573945487) (lf 1022399588180606988) (lf 122609573945487) (lf 122609573945487)) (node (lf 1153051262549885104) (lf 1153049057888632852) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 1252013892092182534) (lf 94567060422700) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 12550824099) (lf 963864884297777196) (lf 12550824099) (lf 12550824099)) (node (lf 122610110881991) (lf 140752723296278) (lf 122610110881991) (lf 122610110881991)) (node (lf 136905775456473) (lf 8191102056431446442020) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 846764701211852940) (lf 1026922978548154426) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 34638710399003) (lf 1144013269855109172) (lf 34638710399003) (lf 34638710399003)) (node (lf 1585320401457250336) (lf 140749300523056) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3211535) (lf 1153030369009254462) (lf 3211535) (lf 3211535)))) (node (node (node (lf 204817) (lf 3359063) (lf 204817) (lf 204817)) (node (lf 7046766631) (lf 1026938371710943318) (lf 7046766631) (lf 7046766631)) (node (lf 5973286983) (lf 963883576398102606) (lf 5973286983) (lf 5973286983)) (node (lf 2056363) (lf 8191029986742780477454) (lf 2056363) (lf 2056363))) (node (node (lf 1140973581) (lf 3441023) (lf 1140973581) (lf 1140973581)) (node (lf 1433647) (lf 12483543098) (lf 1433647) (lf 1433647)) (node (lf 53331750395921) (lf 140754333827084) (lf 53331750395921) (lf 53331750395921)) (node (lf 2056439) (lf 8191201127926667378710) (lf 2056439) (lf 2056439))) (node (node (lf 2214797333) (lf 11678031918) (lf 2214797333) (lf 2214797333)) (node (lf 101716973740197) (lf 125356003328046) (lf 101716973740197) (lf 101716973740197)) (node (lf 53332287348809) (lf 1022408385615937568) (lf 53332287348809) (lf 53332287348809)) (node (lf 2056315) (lf 8560081975002093977638) (lf 2056315) (lf 2056315))) (node (node (lf 122608365592731) (lf 737285) (lf 122608365592731) (lf 122608365592731)) (node (lf 68723570860085) (lf 9371909862027747311674) (lf 68723570860085) (lf 68723570860085)) (node (lf 134705812644005) (lf 1044959920737026108) (lf 134705812644005) (lf 134705812644005)) (node (lf 3326231) (lf 8191327260602071187536) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 548875) (lf 3440941) (lf 548875) (lf 548875)) (node (lf 88521290481808) (lf 1089660) (lf 88521290481808) (lf 88521290481808)) (node (lf 17114325167) (lf 13825441870) (lf 17114325167) (lf 17114325167)) (node (lf 9076843046387410583718) (lf 140754334302278) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1646761) (lf 3473761) (lf 1646761) (lf 1646761)) (node (lf 3959791659) (lf 9060712538) (lf 3959791659) (lf 3959791659)) (node (lf 6107537483) (lf 117656066408534) (lf 6107537483) (lf 6107537483)) (node (lf 2089199) (lf 7969669061156398088212) (lf 2089199) (lf 2089199))) (node (node (lf 7674638256168252850316) (lf 10604290138) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8781442908838841073806) (lf 10604216410) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1728661) (lf 1022401787740766228) (lf 1728661) (lf 1728661)) (node (lf 16712114357) (lf 1153025968546758682) (lf 16712114357) (lf 16712114357))) (node (node (lf 1270064574753816586) (lf 12080701492) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 12819259559) (lf 113261777895476) (lf 12819259559) (lf 12819259559)) (node (lf 12765696389844702937114) (lf 1022435873675477028) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 9445881521099734106334) (lf 1153022671488221232) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1335443) (lf 3440955) (lf 1335443) (lf 1335443)) (node (lf 88255274414891845003001860) (lf 125353386082380) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 11953832472922519257092) (lf 15435874400) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15638257833) (lf 1153002877862707212) (lf 15638257833) (lf 15638257833))) (node (node (lf 7453250302387237781643) (lf 3342697) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 26941055082509) (lf 1035953267681312868) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232238784527) (lf 139646433460314) (lf 52232238784527) (lf 52232238784527)) (node (lf 17248919761) (lf 8191201126827155750932) (lf 17248919761) (lf 17248919761))) (node (node (lf 1220629) (lf 810742494416699399) (lf 1220629) (lf 1220629)) (node (lf 797232803100295312) (lf 7600896322462261133356) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 52232775720983) (lf 1022405086409916438) (lf 52232775720983) (lf 52232775720983)) (node (lf 17114783959) (lf 7305793446681575456800) (lf 17114783959) (lf 17114783959))) (node (node (lf 1269901) (lf 1144013269854748679) (lf 1269901) (lf 1269901)) (node (lf 11511308765289616048152) (lf 9150512901047276126260) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 140202699514015) (lf 140752723427366) (lf 140202699514015) (lf 140202699514015)) (node (lf 3211529) (lf 8191246182614638837816) (lf 3211529) (lf 3211529)))) (node (node (node (lf 319495) (lf 3260743) (lf 319495) (lf 319495)) (node (lf 10847144907794660253702) (lf 1026933973798649934) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 118211393151171) (lf 1035945568885194828) (lf 118211393151171) (lf 118211393151171)) (node (lf 1958125) (lf 1153025967607234572) (lf 1958125) (lf 1958125))) (node (node (lf 96217938927759) (lf 3187075) (lf 96217938927759) (lf 96217938927759)) (node (lf 130304812916909) (lf 139646903238780) (lf 130304812916909) (lf 130304812916909)) (node (lf 131405532684431) (lf 1022408384273760268) (lf 131405532684431) (lf 131405532684431)) (node (lf 958515) (lf 7969714098252183502870) (lf 958515) (lf 958515))) (node (node (lf 10671562903) (lf 1026915281966759980) (lf 10671562903) (lf 10671562903)) (node (lf 29140480991253) (lf 1035922479141044268) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804250415255) (lf 1022413882771505178) (lf 135804250415255) (lf 135804250415255)) (node (lf 136905641238713) (lf 1153018272636338212) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 122606352326811) (lf 1144016568994218042) (lf 122606352326811) (lf 122606352326811)) (node (lf 94905178124557991190806554) (lf 113262180548666) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 827491) (lf 1022425979412856888) (lf 827491) (lf 827491)) (node (lf 3326223) (lf 8560289153779092930622) (lf 3326223) (lf 3326223)))) (node (node (node (lf 598041) (lf 3490135) (lf 598041) (lf 598041)) (node (lf 3825606697) (lf 1117010364258517078) (lf 3825606697) (lf 3825606697)) (node (lf 7047028805) (lf 9371909873022863589454) (lf 7047028805) (lf 7047028805)) (node (lf 7315693645) (lf 1153011674090078222) (lf 7315693645) (lf 7315693645))) (node (node (lf 2214731789) (lf 95666437472263) (lf 2214731789) (lf 2214731789)) (node (lf 25841409253391) (lf 1294426) (lf 25841409253391) (lf 25841409253391)) (node (lf 14027448521) (lf 1022405085873045518) (lf 14027448521) (lf 14027448521)) (node (lf 2056419) (lf 8191237156723686408214) (lf 2056419) (lf 2056419))) (node (node (lf 5972959257) (lf 963865983540641799) (lf 5972959257) (lf 5972959257)) (node (lf 103916265447573) (lf 139649654702126) (lf 103916265447573) (lf 103916265447573)) (node (lf 12691792317210438467608) (lf 1022424878290599968) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1007675) (lf 1153022670817132582) (lf 1007675) (lf 1007675))) (node (node (lf 122608365592719) (lf 786437) (lf 122608365592719) (lf 122608365592719)) (node (lf 103916399665325) (lf 1144016568389943354) (lf 103916399665325) (lf 103916399665325)) (node (lf 9003074085041039229124) (lf 1022424880303865918) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3277083) (lf 1153043564893814872) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244337) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 87650737709102135901454371) (lf 17046741118) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 1597507) (lf 125358687682646) (lf 1597507) (lf 1597507)) (node (lf 57731273498697) (lf 140752723771472) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1812045835) (lf 3391845) (lf 1812045835) (lf 1812045835)) (node (lf 11611234467) (lf 125351037239301) (lf 11611234467) (lf 11611234467)) (node (lf 44535388921869) (lf 1144031961552781398) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040911055) (lf 1153006176934510612) (lf 16040911055) (lf 16040911055))) (node (node (lf 3422724115) (lf 125354929856612) (lf 3422724115) (lf 3422724115)) (node (lf 1450033) (lf 139648580960352) (lf 1450033) (lf 1450033)) (node (lf 1777813) (lf 1022413882368851988) (lf 1777813) (lf 1777813)) (node (lf 2023543) (lf 1153040262198132762) (lf 2023543) (lf 2023543))) (node (node (lf 12550627475) (lf 98964972716084) (lf 12550627475) (lf 12550627475)) (node (lf 16577454231) (lf 125356405981236) (lf 16577454231) (lf 16577454231)) (node (lf 53332690034767) (lf 140754334023716) (lf 53332690034767) (lf 53332690034767)) (node (lf 17249067257) (lf 1153029268558086192) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 1089541) (lf 3162431) (lf 1089541) (lf 1089541)) (node (lf 125906229469349) (lf 136348502523980) (lf 125906229469349) (lf 125906229469349)) (node (lf 15369543875) (lf 126459138850916) (lf 15369543875) (lf 15369543875)) (node (lf 136904835899593) (lf 6051252709085342334988) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 81000834017446539126980612) (lf 3457387) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90673421238059478307651596) (lf 1144039658738401380) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100949364644900102929465358) (lf 1144039658134405220) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 17248886961) (lf 7969876226739257507860) (lf 17248886961) (lf 17248886961))) (node (node (lf 1243022085866012676) (lf 11543085063) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 3557187603) (lf 125355869110316) (lf 3557187603) (lf 3557187603)) (node (lf 65426780905495) (lf 1022420479572934678) (lf 65426780905495) (lf 65426780905495)) (node (lf 2023639) (lf 8560181050895361425440) (lf 2023639) (lf 2023639))) (node (node (lf 1319061) (lf 102263507484730) (lf 1319061) (lf 1319061)) (node (lf 12416622745) (lf 8412679166894570913844) (lf 12416622745) (lf 12416622745)) (node (lf 139652943691934) (lf 1022424879364341808) (lf 139652943691934) (lf 139652943691934)) (node (lf 3326217) (lf 1153029269363392572) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1368199) (lf 3457357) (lf 1368199) (lf 1368199)) (node (lf 11745419427) (lf 1117005966212005966) (lf 11745419427) (lf 11745419427)) (node (lf 7896134315035445444742) (lf 125351037190220) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1941675) (lf 1153035863212032012) (lf 1941675) (lf 1941675))) (node (node (lf 113810124955787) (lf 3416479) (lf 113810124955787) (lf 113810124955787)) (node (lf 130303739076749) (lf 11544018988) (lf 130303739076749) (lf 130303739076749)) (node (lf 8781587041621250719886) (lf 1022421578413490188) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 811091) (lf 1153011674626949142) (lf 811091) (lf 811091))) (node (node (lf 14429642899) (lf 1116987274514333740) (lf 14429642899) (lf 14429642899)) (node (lf 64325255864357) (lf 7896017207143898185774) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804116066455) (lf 1022425977399590938) (lf 135804116066455) (lf 135804116066455)) (node (lf 141303956054201) (lf 8191210142822503530532) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 105014166282383) (lf 1105996) (lf 105014166282383) (lf 105014166282383)) (node (lf 103916399583387) (lf 125356808634426) (lf 103916399583387) (lf 103916399583387)) (node (lf 1859779) (lf 1044959920468590648) (lf 1859779) (lf 1859779)) (node (lf 3277077) (lf 1153043563551637572) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1253511) (lf 3277145) (lf 1253511) (lf 1253511)) (node (lf 11879653543) (lf 1144031962022789206) (lf 11879653543) (lf 11879653543)) (node (lf 13490512069) (lf 1026933971449806926) (lf 13490512069) (lf 13490512069)) (node (lf 7315497005) (lf 1153022669206519822) (lf 7315497005) (lf 7315497005))) (node (node (lf 5436088337) (lf 95668115193863) (lf 5436088337) (lf 5436088337)) (node (lf 105015240155307) (lf 16644292728) (lf 105015240155307) (lf 105015240155307)) (node (lf 6107619411) (lf 1022420479036063758) (lf 6107619411) (lf 6107619411)) (node (lf 1859763) (lf 8191291199919214952470) (lf 1859763) (lf 1859763))) (node (node (lf 12416393367) (lf 95666572099630) (lf 12416393367) (lf 12416393367)) (node (lf 9002857885867424759956) (lf 963865986091106350) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14564384969) (lf 1022439171941974048) (lf 14564384969) (lf 14564384969)) (node (lf 14020088513050675347516) (lf 1153025969352065062) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 8191210140627843104910) (lf 15301640197) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 103916332548268) (lf 737356) (lf 103916332548268) (lf 103916332548268)) (node (lf 9003074083391570215076) (lf 1022425980218163268) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3277089)))) (node (node (node (node (lf 1597573) (lf 3473717) (lf 1597573) (lf 1597573)) (node (lf 11476983971) (lf 117656670355532) (lf 11476983971) (lf 11476983971)) (node (lf 13356277955) (lf 139652339056726) (lf 13356277955) (lf 13356277955)) (node (lf 66527500738601) (lf 140752723837016) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 10403029131) (lf 3408231) (lf 10403029131) (lf 10403029131)) (node (lf 12550791339) (lf 126452763508832) (lf 12550791339) (lf 12550791339)) (node (lf 12249124497688531386436) (lf 1144031961553010774) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16040714415) (lf 1153011674492731412) (lf 16040714415) (lf 16040714415))) (node (node (lf 10134659219) (lf 136350046150776) (lf 10134659219) (lf 10134659219)) (node (lf 1369121227842879504) (lf 95669054717996) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 2007237) (lf 1022424877485293588) (lf 2007237) (lf 2007237)) (node (lf 8523800679) (lf 8191102054232423186464) (lf 8523800679) (lf 8523800679))) (node (node (lf 837756402512576650) (lf 1026919680013271092) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1107989974287270038) (lf 139650057355316) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 69825498701903) (lf 1130506871703568422) (lf 69825498701903) (lf 69825498701903)) (node (lf 3227907) (lf 8191327243009885143088) (lf 3227907) (lf 3227907)))) (node (node (node (lf 565253) (lf 3178821) (lf 565253) (lf 565253)) (node (lf 8412526037914533249156) (lf 139647037456460) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 56630151028807) (lf 136354877866086) (lf 56630151028807) (lf 56630151028807)) (node (lf 909421) (lf 1153011673955860492) (lf 909421) (lf 909421))) (node (node (lf 774698310208405636) (lf 3391859) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 97318390292621) (lf 126452159528967) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912858300559) (lf 124805308178464) (lf 114912858300559) (lf 114912858300559)) (node (lf 1153052362330144944) (lf 8191291198819703324692) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 12147957909) (lf 94567060308012) (lf 12147957909) (lf 12147957909)) (node (lf 12148170899) (lf 139649520484396) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038939215052822) (lf 1022435872735952918) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 13872496543863466164280) (lf 1153040262600785952) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12684796045) (lf 102263507599418) (lf 12684796045) (lf 12684796045)) (node (lf 136901614280873) (lf 1116991671688183860) (lf 136901614280873) (lf 136901614280873)) (node (lf 53332287299617) (lf 1022439173015715888) (lf 53332287299617) (lf 53332287299617)) (node (lf 3260685) (lf 1153043563014766652) (lf 3260685) (lf 3260685)))) (node (node (node (lf 204807) (lf 3178833) (lf 204807) (lf 204807)) (node (lf 1384489) (lf 117656670388310) (lf 1384489) (lf 1384489)) (node (lf 8486466157489704943750) (lf 126450683084876) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1958059) (lf 1153043559793541132) (lf 1958059) (lf 1958059))) (node (node (lf 7600842263877932630150) (lf 3539325) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8707655931444491223180) (lf 12080889908) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1712209) (lf 1022435872064864268) (lf 1712209) (lf 1712209)) (node (lf 2056437) (lf 1153018271696814102) (lf 2056437) (lf 2056437))) (node (node (lf 1677910037) (lf 810743599364210734) (lf 1677910037) (lf 1677910037)) (node (lf 93091568025198314593337364) (lf 113261375242286) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076770979996205891734) (lf 1044959918455324698) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9445854497302812229816) (lf 1153043561404153892) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 105014032031895) (lf 14362001413) (lf 105014032031895) (lf 105014032031895)) (node (lf 9224218816401005428890) (lf 139650460008506) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 57731139018789) (lf 1130512370738184252) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211543) (lf 8191327255104513048646) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1253509) (lf 3440987) (lf 1253509) (lf 1253509)) (node (lf 12416524453) (lf 9060483162) (lf 12416524453) (lf 12416524453)) (node (lf 14027399365) (lf 9150611994532729618510) (lf 14027399365) (lf 14027399365)) (node (lf 1957999) (lf 8191246159524894654478) (lf 1957999) (lf 1957999))) (node (node (lf 11879456911) (lf 1294469) (lf 11879456911) (lf 11879456911)) (node (lf 131403519221927) (lf 1144027565653999694) (lf 131403519221927) (lf 131403519221927)) (node (lf 1728707) (lf 1022431474152505358) (lf 1728707) (lf 1728707)) (node (lf 8389599349) (lf 1153043560464629782) (lf 8389599349) (lf 8389599349))) (node (node (lf 14563877013) (lf 1116988374025961518) (lf 14563877013) (lf 14563877013)) (node (lf 12416606375) (lf 95665833852974) (lf 12416606375) (lf 12416606375)) (node (lf 136903762043033) (lf 1022408385884373028) (lf 136903762043033) (lf 136903762043033)) (node (lf 2089087) (lf 8191291208715307974694) (lf 2089087) (lf 2089087))) (node (node (lf 158331889188880) (lf 15436128358) (lf 158331889188880) (lf 158331889188880)) (node (lf 174830805049402) (lf 1015884) (lf 174830805049402) (lf 174830805049402)) (node (lf 108203214782563847118798886) (lf 1044959921273897028) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3227941))))))
set_option maxRecDepth 524288 in
private def p33783 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b7c37387fd0eba1d7c8788c3b0cb6376c882910b18ee1b0c453910f0dce1b7c3af875d0c7618e431587710ee615e46508a9b192602442d1832d1c4e0fdc2d881432219443e70c86df0dce1d7431586390c761d7c3b886650cb616f471385790a2e16c488680912076014c26b510d8de6199432d87730dbe01d407f832d09ae0fdc22d8379006608f263bc16d0c7218ec35c8dc904de03d463b87390af2144c701910d0b3a1664644510d807e1dc471385b1098e13046858e0f0096118c8304c7798ee32ca885c6df0dce1ff4884c5830ebd441e2d8845d1c4e12ac7075105a1e21dc461e51038af2358e2d88e2695072a0c540809099672a6454d809091c340dc3d747fd8ffa18e4878877311c232cc6e486b9114e0ee41fb832d058e365c1308db1077a40fa659c26304d236c46cb836d20b531de3b884f118ee32cc62e9093194123863fe87590c7243c44708d6320bb06f46be4d639b9203d4710816f038634b401d8e210de21b7c29380470876107c70781b100a2119c6b18073022a1ece3d9813311721f5a660c07320ba21da470d0f10ffa1ae44538cc118760f8c47050f5a1ea1ec2880c47102de16fc2ba84ed10ea43d6461886291c31d643158639050e184c3b389fb186e238447188d30ef21dec38390f5206a28ae196809091c31dc461e871f0d02308c37886e7113a23842fe90d7087a164c2d18559182d229e70c80470082380c673849b14551ff687886e70cb61b7c39c86bf0d7a1d6c141810d090a0614715910105520b341638ce71b2e00e413691030c4e229c46887fd045a084c6d889f9207d440e234846f1c1e380c02c8047012144063b990ff87720fda3ffc8c30ffd43c6377865b0ee61b7c31890f10d7e17c416383f6a1fb040404850fb838a0b7a87cc185012143de2d28c6ca1eb30ec879c675166d43c637786e70e1e18c43ae836d0be143be1928693062143b61d2839d024a05dc0ad50eb832a0f761f983dca1d31dc439686950f21409e084820e90d7232c435487da04e21f242ec89310b9439e0c2828321cb043404850e3907a20ca451c8bb1145438622a860aa1bf238441587838ed61e0c36a83caa1bb40a446950db89ee16542c550d991ae222a839c5d120e5435e38f86810f01435607f80dca1a711042fe508b8f56422a84bc283078522ce241809090fb21f445990968fd3233c3f450d18fee433e82e8072a19b1fd4411c8c31045209e4438826a19713dc29d50c9916e1932863c68f0f1d4316349830ca1871cbc3c747a78f4e2352860c34120f9420e3b6848f0ce6420a85fc29f0cd542f606c84d8a177065485950a9a15221aa85cc8e310f5422e3b6858f0b1a191c84547878ed61e1a85bc88b0b8d42d622a8ff891231a1c3c347ab8ed2238447287ab0f4e234c43e90b48f531ea4448505f80e6417c1d950b58b1e163432086cd0ee941c63b9834120e142ce3b98341080a0f6a84fc675213e1e02858c4ff0a0200d2857c77308161e52856c285065d158639b81590749156e2b086eb0ab542ae348866aa153232c47350a7892a124c01a50a58ed61dd483d90a38ed61c7c34087828c03174430050a18baa1a5c22a87330c21427e83d877aa13b103c3c8509b84f609d42f850998baa176412e50978b161b5c32648b18f5622c432650958c9a234c47188b091071ea444150938ce642462d2876b211e1dd446987ab10f62384809508f8b4a1244343876b0d921b343c084270b15423646b887c884f409c43e412b815a109c0958034a0ef41dc473508b8da61e02844c5d70bb200d2843c7210b4e1e02842c8db10af22ec42b508391ca1e9c43e88e10f56234c3ba86cd0b1542063b58782a0ff174c33e9040a0fb1cdc0ac839ea0f7419447050798df2158a83bc8cb114141d61f983d89ffb3ff4326507388821802838c40507b11e063b58780a0df162c250906d90f6238c42a506b830a0f0a834c19507c1419e43d906591c6234a831c0e301c200a4042815aa0c30ec4039905f904a417645c87b28c07107c22c42ff80ae180c17f825ca0b7011413a8219047d416601f816b027104c60b381150262080c82bc7d320ab23443f9505381de07fa032c06900ca025c0595051800600140c6504f86760f62826c73702b5412e19c839e9ff31cd47fc5049808605f404850478baa181c3355045843208f2821c4bd09e53cde2e985d708753cc613b827505b93cbe7978f3708c63cc2797c46908de3cba820c773053219aa81fc05704f2024281ec8d1102940ee02c847d012140e62ea87710e5a1bea81bc8d10ff940d61e08631172d40ce0c0820e9093233c424477d8f56234c3be503185320b8c0d783dea05f121c048502d8db60f2c46088cb105d40ae34f84dca053238c41550278f4e2392812c15903f5408e271848d0941408606c8310a00b173c38486712009407e0ac855ca03b0cec1bd501b8ba617ba80cc7e111861f2280bc7370df5405611183170569404e3b5868709221e04369858aa02312043ad500f8ef6190c1e5500d8e0e19d41f58776a0171dac3c287870d9218fc3bb500991ca20b646b882ca00f0ccc1e5500584521792801c4e30b8140063b5887b10fa1eac3d388d311ca1dd431f878087bb0a641ee4fff8c9a23947fec8d711653fee47188e09ff3175434c825b0c213fde39887949feb166c24684410969) (ReplayFast.packedGroup 6 0x17f23d8c8c30f6201ca3e9d0f500e515fe56d83fb15cd13b627686df0dce44142c3863b0cb631bc36187fd10fa31dc650862b0c26176c3b386f30e7238646be87d30eb2440c048857f02f205fc69691191c1e119488e803b1a9201346ed816d1c3203dc32d86c3222e0aa41928db10422447c6cb826b06aa238603988e10455447e37986e720b60e8288ec7050cda173c1bc837704460f8c2f187772237226446588d8a22f1dcc88b51199a5a00ec07b86f30ee61b7c22d8033083e380c2358db1064a08f41bc911787ee2cb46f64db19a9201346ed816d04ba36c41329060a207376c0b68e1901ee041407f8ce71a16025402580c520b31f1446788758fe2414a3e9ce190dbe1b9c6508d7d01ee1ce4710847102de16fc27588630ae7230c43a857489db1b7c37391050b0e18ec32d8c6f0d8631dc650862b0e72129c70c8d7d01ee440c3af8e2102de16fc276845d223203fc88b44ed9c32388423884a70de21b9c294857310ea21cc46188d110c61f4c27690592232157c07f910782ee024282cc4590c0600b4701849b19ce041405f81c5059207046f68d971a5a0d6482c51039c32440c2bf809101fe342c88c84af0a8e389a881ce19094e1dc488342fb85f60972650cd9f190e1d7a438c8710fbb233c3ee4c878302328263bc65b0cca014c02c84d718ee1d646439119220522fe46b88bf0db5446670c8e0f095a342a881c6f100aa0164373855f148638842988e0e990f01546a44c6f8b0e44146438c6e965b440c59683e71641440e1f483eb170d31be37386df18de1d7c35c863b2206445e1de80908f671ecc03951158402327e64f87e0a20738846e486f10dce199c32d805500a6015c02c8d491a1636c41878e0f0abe0bac298897099233244099903d90e6325e46887d2990f44143fe858710fa31bc35c861301ca041c0858101190d1eee3dd903d064532462368574990f1c1433685cf0ece37247108d7d19ce342c0b78039012a012c3ba88db1176226c2f185e104d20abc23680730166321671587ae98f71fd41044c6f98f613c42bc877118dd31ee3ac863b0b06024463bc05700aa1b9c37983a098eb044c0a44c6f8b62389c3b88c7518cf319c2ca85970b3231ba633cc6718f6168464b4c678b4616946334c758ee231d46528c7198e2169c6434c758ee224b4632cc910b3631d2496c59d0b3e319243ec5870c76441437986e70cb61b7c63b86c310fa1d7c4968c8522261b9c36f875f0ee213c48814c858dce1b7c3af8c8509e2444e2c18090990b1b9c36f875f0af23212888c3210762205e4118816a0ab41543dd505d88b6137243ec65b18ee1b0c2c3863b220a199c43e83f920ba0ef4048810106221dc43b9910f97ba31241fd8b6ca0bb0fe437986e71ac7015402b83a490fb161c31d910510fa0ef482e487d9ac6196c63b86c30b0e18ac3fe87710ece1dcc2788c4918522f7459e8c411866303c340871f051e19c42cc849110fa1e226b1c5870eb2196c63b86c30c5618ec3fe85db220a199c1de905d020e0b846b182dea21b1c24460c8cb11821b6a6b1c7710de21b9c1b6823f0066009404884f11bea11641c2855f190a358a885c8c310e943fe3f890f7919e1f126c3c20110ea327e46187f4990b1dc46c38caf190a168464f4d879b0e43dc6474d878b46169c6394c778b0e1ff488286e70dbe31dc3af83bd0c761b9c36f875f0772361c82eca130121361e2ed8773065a090c5ee877307ee2cf45ce83e50452361a63bcc770ee23122715c8d10f7531de2c386b90c764414332865b0ee638ac6518bed151e31dc2c9859f0b3a31cc64784d90afe03fc0484e2b9866161c3b985990dce1bcc3ac892d17ba31de2c391050c761d6437986e718ee37d41fd8e2b02f20e7a715c09106522db263bd1050b0e1ae431d8e2718ee18ac3b886650cb60bec12e80330af216c42da845b03de135a63bc7590ee21bcc3738c771bea15e42da8de983da0e826efc1590741367e0c18ca18212024263bc6f30dce0fe41ce492d80aa015c1d045878ffa441437786e70cb61b7c35f86bd0eba31dc141810d0b0e24b4048903f00b218344188ac08b0f161c496c045008e38ac6cb85df1c05229e1f483e71259161e382866d021a1b7c373875d18ee173c2c348319c5636c42fd8e0e8b0f196c37786e7207e1834141809100b21dcc4da8a030b0e0c9449c83e921fe367a2c3c77114361c7c34089ed0ee626d43b3896b07f60a4c1dc898f07ce0ccc1e58831105e20cc45d88cb107a22dc46088ed0c9a1b6c2c387888ffb441437786e70cb61dcc36f87fd114e328431886bf0d7a17bc3ae85f1050604340238091207e01643068a13136a280c6cf83e907ce24e411c898e9b3f37a46cf85fb1bbd3286882865b19424174141863b0d7d4416373865b0dbe18e435e90f1890a1d6a82ec8a70ffa441461d87731bda417419690f0a20b229c3fe86670cb61dcc3618c3b1bda417408382e121e32f5c1f48b36a0bb27e44fd8090a06b042c0484ca1914e1ff437386df0eba18ec31c8ded206a32841f38c3aa06b1dcc5eb4ca18de61b7c5cb83771876010c33383e913f62cdc048832d192702f417048a78ffa1bcc37387730dbe31dc3188ded114e1d7c6ed817f06ee34b41a98b96914f18c461d8631114d31de37386df0eb606143ae48a7a06a0f9c5eb47fda0ba)) (q (ReplayFast.packedGroup 6 0x17fa44bc8d7112d1b6e47186da9133238c44e486791c6219a3d0c8b90f41211645c8844901722e44054801917220023dfc8b90f7d224e45c88aa903322e440c47cb91721f2a432c8b910c9213e45c884e8f3f230c3cf484d918622a2421c8c31085202646188088fc3230c3f047d591861f5241ec8c31099085e41e8216902720f4409486f912621ba443c8bb219121e646588c8903b232c40e48479196226241dc83b108d214e41d88ae908320ec43c48399076214a41bc887115920d644388389037221c41a480d910e206a402c8871019200e44388028f3b23443ce47f991a221023f5c8d10fd51e6e467879a8f6f233c41b47b5919e201236dc8bd0db5085e3fc821680e71edc03947af8f6a01ca3d6c7af00e51e963d68072802f1e9400b47a18f42005a3d1c7a3002d1e7e3cf80168f3b1e7400b4833906620f4476878891231dac44843cb8ede0f2a1e7c76f079d0f363b783cc8eeb1da43ba477b8ed21dea3c4c76b0f11163e3b6858e8b231db42c8458b8eda162a2c6c76d0b19178e2e785e28bcb173c2f2442380b2108a89bc059226d446633d9118951b1dc454648b58ee222d286ac05321a922862ea88a087bb1dcc1ee50eb8ee643aa877c29521dd431e3b890c6a1871dc4861504d80aa413217fc27705fd426e2e9909a8c07016430150878d0e421a827c773209d411613a904484bb015c12e445b80b2116a22fc05908bd116602c845888af016422b445d80b211723c9c7710f251e463b887908f1f1dc43c747958ee21e527fbc7711fed08f6022823c87c31dcc1f042218bb20882214c5d70851037e02980de81c7014c07146118baa18420adc05502b5038602980e081b7014c06d40dd80a6037205fc041017d17c62e985f08beb174c2fa460f8baa183a306c5d50c19182e2ea860a8477011411d4243808a090a11fc045047d090602282408877011c21d43d98ee60f621edc77307b50f7e3b983dea01b1da480645f38ba617ca2fbc5d30bed44d6029913497db1da45f64caf8ed232ba75dc0451d75193633c864c94e719ec539509980ae426279bc0471e6d452e15882ad1c7d1e6e3cd8016a293036c0539147815219aa8a2c45b0bae109437d51438df604b489d51418cc60a9415186fb227f140c2828034a27b3cac7dd85bf1f7944ee331913a992305ac01f8c90a277198405790889bd337a41ce51398d0217fa89ac101097e44d289bc4bb0847108c22c513581520372415c5d504b620aa5f6c76d0ede2fb2899c70b0c621d6a898c67104520ad2897c341080a1582657c76d0ed632ba870c7290d22175431590e0a25b01642ad512b8bb2198c11f82dea247123427184b6a2131c348845119865a4412808c3bd223117be38590110bdd1d968918764a2531ca438691278af21d7a5c1c6890d022e0a82ec02d092a4172892c4fd0a4d448e2cf859918e51d9663c85a519451d8e3b186dd0ec9448624a80d7015d447e0bc81770ebd44661dd80909d7f1cac31d83bb0eb93aee03c8025047d398e75f8e63095a3aea88bc70d0b021d6a882c69109e21b0a881c6910c7213bc35e477d8ed21df287ac70521bf0a4c86cc3fb21bd235686c88d4a1bf1a246cbc7691b2d41d60b49060a0d31b8c2a2875ea0cb1c1433687778ed21dda803c5d51055380e14c82de901f203c7014a8d8e4a22d2407c80f14e6283c023864d008a0d244fc893507d608a4546880f09da0a7c1a0840307b206c41f0481f903e204645d8810901f203c7014e0f8d221afa701c9b71315376e3f4818c8ef31da43bc48958526401a415c62b0e4e2282407c0470c9a27e43958a0f069201f404084ed10560cbc673880f07ee011449a83eb04523d52407c07d01020cbc33685cf0e0e0d046378a17126a0fac114896713fe1a24146871f1bb60fe447f90690cbe1afc30985e3112a226447188cb113a203c2ff82e90569376e0228f59080a23fa673c62b0d1a1afa637c407116920ae507866d0e561c1c3b484ed18de22d450b896719ce26c41f3829306660fec4154db189ee168c2c64d978eee419486f485b9176216a673c341053241d2650c5a30f0132160218041003600640cf81c698df283c1fc866d0e0e1da44b3858713620f9c149833310570f2c3bec77d105526de38789b68b0f01040228586957b010c022833b07e20dea546c3f71ea929ce0208045064a0a5416f4a21856a2264465880e9393197c36149b78086011419c83b906f1256e1148d84929309846d64945990a01ca4a0c2f906020f82490c693053e100c18a45878532161a45bc07d01020cba45ac68f0f212286346860c90f7010c02385270aca17023fec87b11c622242e0464d8ba619323b3c3410739193638586310bdd161e1f982e289db13b402080450b0e1ff4882866718de1ae416f86b90c56184c2e787710ece1bc43738773136e19bc4a08a8d159e272455e895b091e0a3c38f86810c9a22d445b88cb1176228444085fd087a123c03e8aa509e6436c53989210b5615e42ac49418086011c3b887670de21b7c38285270af228844ae89451292254c4a0848f0b321c7c80090da944301040228a20913722ec44d4a219b92365c1578ce6936f28f451889b7147224ec510871f0d020fa463b8a2498df31bc2764c778b32427a637c041008e274c70c8e030936339a3e2c04b119e1f14062487d8d02) (ReplayFast.packedGroup 6 0x1f6a95ac1830b094ace0db8ea4a56311a43d852af867249c283cc73702b241e42b052ad8e6a1a6412d860c8747195433482dc87370e8c376839aa55705ac08992a98a620522953c73b075d14662c2870d0e4e1bea284c5090a321bea952c4c301bd49ae07d926aa547044c09952a18e8e18f43998584a53f0ce437d421d843a08fa3e0c06f00d601c411588030fb21f0494ec135001602ca94ac06f00d600340089294a5370e341c086faa5330e4c37d52978f7a02ca94ac0b3245a04ca949c11502654a46260855508ad4a3e45c87df251b325c099528b90061f62944ce2b0f8d48de09a923702914a1e04284f2a50b0d1401a5283867e00d2063c095018d497e92f87c8a503046c0c781490fc21fb293fc09d01f603723c1cffb20521e0a93ec6f70dd20e8293dd08124f340241e5527784fa08fa93ac71502860ddc1bd927384fe08f2938c72b073949be08490329167011c459526d965a2e7459e83e517b949ae04e80be97b7168c8da4b3b96760fa45ed52698e3a15a42ca85388bc3446c2f052678daa0f2a932c11b028d498e0be836f0785498604c80c4a4bf1f840a3525d8e6a184292dc4711c2949667038da70bf6387292bc7af106e189a92ac63f0ee9494e89f855ca4a31c7c851907710f9493e37c855ca0df11dc837524d90f2239a925c21304554926164823ca48f34a41ac8d92a48b0c0407f832ea48719d43bd52418ee60cec38783df0cc61bea91fc7730682405a915c341245548f607e80e0a4771a5c12c8610a47304d491bcc970fbd48d63448788a46720741af523184da433a917c6ff0ef148b63df87d6a457100c14f83e08947123c2515223a19e488a914c8710ae1489e38c8784a44b06241ef522390ee15c2910d14107b147ee39591faa43f0d0420191eaa43b1c843c2521b84b60e9290cc6730ef5485e092815aa42b1b4c323858aa3d70a7c8f59174a2cf0ee48b3521385320fcc1ec521191d623743c387850c7e483e3648774a41b1cc42038790a4170d0437d51fb8e1e47ea904c71923cd481e38a86faa40b1a5c39984550c15480e11487090bc548061f38894a3ff1a243c351678672459a45ec7310d3a22f28fec34304b947ee1dc875e8c97192c1e651f986720ee41ba51f7852a0b828fac295062147ce114835ca3e308e41bd51d987e247628f7c143238912e6248868b097147b6366915aa3d706c41f04427884e163a8f4d0a70cd5479e3ba907b0f0946a634b91a8a3cb1c4c80d51e3813a00d28f0c6750ee9477e3938610a3bb1c1c8ad516f8ce645ba8edc2390be1476619d83daa3af1eac3c2464b8c96163a84fc68b213d475638a81430a4d45e68ae91790a75474e3838778a3a31b6c46951cf81ee434686881fea39b1bfc8ad51cb8cd20b828e4c089041d471e833858ea38b1c541bb51c3902e0c8a8e0c451006946fe19d8376a2fb0fcc8be42d585aa19aa8decc970f5946ee11c867d0bed46e619d86faa36f11cc13987d38fa613a28dac7190dfe46928d9c7a70ee946c633687050ee946be14c904ea35b0a8c8d5c2a5216146a622a84d2a34f1cb434a878ea34b40042c586410c8e1dd483d8780a347222c44487a71ff646863ba863f0f01467e7fd858b233b191c3c0519b910616328ccd07b0eed465e10e823aa32b04041885193883e115a8c8d15b09c645268a488dca31f1fe4218518da11a162a8c5c42f107601ca44ccc8709ad18de44c88c48bdf18dc2f75189917e23921a6c34d0bc5461e05280daa30b1c342c0875ea3071e9c4635181830a16128bfc7010c2a1cfa8bec29907bd45ee3d78805049145e6435887ea2ef099c3d85175853e0f628b9d16f0b1d3d167a28f3f0e763ca28b8c7af101a0c8284ed09d1fe545be8338776a2db19d43bb516b84e6099446551698f3a1f1a8b3c70f06ed4596089814922c71f743d251618e22406a8afc0a501b9457624788aaa2b719cc3ba48cf89c6233a8acc6ff22af19cc89c9155a0ce1dd28a9c10101c1454642d8880a29f1a6c861514d8ad23fba8a4c7a90b8144e627b912b891e162a88ec4910b154406247858ea1db1ebc4068322a14b19cc85250db8ad21cf21e7c293079d434e392869b0f1d432607f80e0a13f0a3444344d58cba13527c2cf850bf63f8284ecfb10e763fba837c41f08b541a61778886a0c7185439e505d82da4182818c7692239404e3b6906ea01f1da484f4ff58ee640c26d8c769201d321e029914898ef174c8954c7580424172637c76918ed25066b190ec8bdf174c2f748e381ee440246bc72321a523462d29012919f1a0c7fa48cb8ba244e2464c6eb20d1230e3b88c6e917b1dc484e48bb8ee6250244ac76f112922e60268c7490fb174443e42fb80ae0bea457c283190d22b63b58db091571db486d48a980aa418a44ec485208517862e785e08bfb17442fe422d807a08b2117c03d045d08ae01e822a886300fc218442f807e10ba219c03f086502de01c80b6816700e405940b5807202d205cc039017105260268148829b01340a6414b809a052a0a3c04d028d04d601d81348187012c06140c78096031a062c04b0189032e02580ca8193012c064424b809e092a126c04f049909260278248827300ec09c4435807e10d2127c04f049d04de01d8136826700ec099444580a21112223c051088d110e02884428f0b1dac3c245ff8ba2))) (q (q (ReplayFast.packedGroup 6 0x364a9c6c35924954e2e0b781671a494e2607d809d01b54e1e0779385812e02ca93bc5d30bb249da9c1c0f901d633fa9c0d3811a360d44689538186a60d546c2537f9ad635b41a98d10a6fb37842df8de2a6f709b41338d7ea6f300fc01e8d88a6ef11cc2378df891c3084c4705371a6e21eb29bac0ef01ee33729b9c7b10f5a1ef494ecc9725394dc664b8138a6df0dc45f4536d9c2a16fc70e536b809e012c6795369813a037a9b3d3671b82098c6d6536784e2099c6cc533b88f64cea9b2d3631aea35dc2dc8d72a6c74d8c70885bb1c254d8e2df85bd1c354d8669285bf1a454d7e3f18148a6bb021c04283c2a6b7023404783c290e30524438856ea6b3039c867535781de025c0599355a0aa08029a9d2db0fe14d462e985d5050e18f404683c297d3174c2ec8be8a69f130c22c534d8bbe35ba9a5c16102914d26028804d1a754d1e07a90eca68b1ba437a85d50bae157c2ae84c108b14d0e7148e1f0e7637629a0c5d30bb20a0411f533f898e49fa99ec5950b1b13dc2c64c7780fa021c083810d18ed4cde99b8d66906f20dc3d7533b8baa175c2a3845aa66f17ec6b8431d85d60c72998ce1f1c2e16fc6bd52f188fe10ea953c32b050e1afa5f1c04317c54a6637486f70baa17641cf83a1081a0972914cd931a520d546eb51db9b06177c6e65185820e13ca878c6e90dee17542ec808b030a09741d04cc18dd21b8424390f098e31ed43d24be984fe08fa5f2c16704ce4b5a148c77f18ce31c2123ce091c3614c46a04225864a1afa10bc291048e089419a821697c7048404f90889353110470548538d3616bc7fb48298e26476a311c5a30b322f92292cbe30b3a2fa2288c3c30e7248a40a44369809a0da47344399998215ba1c9c64f0cae0c421b4c051009e3a0473983990c0a181c304852506d21d6c978875c86d3341c685804f1ce6014474083990c12149430283690a22188c743839304aa142480d85f50cfa4cba311c5110bb6013c73983891cee014474083990c0a3a2c2fc805f00c6018439d862310a620a41d8451186d2013c73983891cee341c68580511d020e6430485250c0a3a2c82d8e6f230a3a1c998873b13520d547328511253146160278e7306d2416c7378d071a16014474083990c1214943028e8b07261bec284850b230914960288e81009e39cc1cc86051d1618241b48d0b1a0e1b94388838920b639dc73785251d0e142428e91859cfa4cdc732439986d2013c73980511d0201546858d0707320e4c1c48e77230a15342ab91291d0e1c4482d92a71cde149474551859cee013c73980511d0241bc73e91850e1a1c4482d8e6f254e3a2c29285df1d0e268428e8a08a54f09ec953518580a23a048378e77009e39cc6859145011e11ec23e91851d0e4cc499ad05b265e4cce33e901aa6633a2c73e8e6f0bea2aca953c47d0c791496388870d15661cec73e89a90a4a28261aa8e6486d3013c73980511d02342c683871526661c540278e7300a23a046858d0714120da40bb8179266239dc74386050e763a2a1b4ca0906d24a9c38a804f1ce6014474080551a160e641c98389228a39dc3028e8b0e7616147434a0994120da695387150692013c73980511d02001402f8d0b1a0e1ce41b48e65026a1f6c420933500a23a0402f80630a5215342b88e8686d31c5499a87150aae0da489452a782860144740847d1d1611ec7438349009e39cc002805f00c2399409a87d9104e0e249538e7695671cec2ef8ab2a673211443b533786aa177c4d0533580aa0e641c983890eba18148a245578aa6155c37d53338aa6155c94c5331811a116c212839925314cbe10c823aa4d313dc9344b598e0e1c145ac532d868e0a8c1ec459189ee164297dc4071fed4b4e143818125a5231697d88c4a65709fc121520789fa481a994c72b073d4c9e39084f7234945be8b79138a64b46643c046c789ee419a362c6c70c9e1b1246bc5d111ad419e3ba906722394c8e38e856926431dd48c1873c8bfb17f439e843d0aca1562650c72119414c7e3d3877698f71ec463d520b8e56482a25ac48d0969482e3b9920aa5070a5c14d9282a63b16ac0ac855a8c6f1cf431b85fca6370434197531986820f6298bc6290d1a1af298ac68f21854c4e241843aa6234474987c88311ba1dea986c7710e624a7a985c28f07954c262cc90d6a60f1cd437d51ab8df24b948d583dea60b08e433e82dc912f225c463530383064c06085820ea5ff0cfc09d8376a5fb1bac3b052fb9ff61e0297cc70707ce1dda8edc67d23b51d3609381290e9a1d1c37d52f785e6092297ac0e903fd4bce1aa822aa5e31d643a583890c194bbe09481270df51f3e41c87cea5db1a6418652eba5b61e92974c1790a9a056a973c11302694b961a382a307bd4b8e09a92e187564b7e41387d8a5bb118c20c8133256e10ba96dc7dd028d4b6617380daa5af03bc01c804d02261eca96ac6ab0d4619aa969c75507854b46038806d00d2361e6c3856ea59f1d64244863d259e17da113c7f9192e01c403681330272004c1138432a59f1d64966c6790c794b2e41c87e6a593106421744db825e149a26ac4d509b54b1e028804d1de54b1634a8794863b1ebc406831ca58716fc7f752c1885e20ee41d87c2a57f022c2c24ff1810a16127c2cf851fe14af60a3801104914aee23e845ca57314d477d52b79076) (ReplayFast.packedGroup 6 0x525281ac05520694f660b493d8a8b303b4a2c53ef81da4fba9f9c0ed27e54fae23793eaa553059495440b781da02da9c6c2612719085e2e78216a77303fc9dc52a78cf64a9aa63c16702654b2623392c8a98b059497352f384d64bca8bfc71b22fd10d61408434a2a7131c8a954a38502528aa61c183280d50460b99410a7eb120c9fa524b84c2492a63bc65118ed4e76328939ca1e305e487852af87724aba46bc68311ad4c5e33c9316a52311e4948523b8e6a48ea063c0e7018d492613e9248a2d71c7c8b548cb8e3e232a45cc15f117121f638f887c85f709dc17d48c38e62230a1b4c04b06d14da607d936890a7104442952c58e5a4b128ddc7132375464e23b9192a26f11e489b44ed8ca613b2301c4770c0541160229044a6331a7c06c83149fff17447ff90a2867f101c98c433d867e0cf22a8c16b0aa147de19291f6a983438c46f8778a90b1c94a4254bf841a082c04854bda0520f2aa5dc5a50b1d52e631f864324f543e614190f8a96f10ec01680bea96b09f411d533982ca10642988433267215c2a22c7110be920ee23c84c108b910d62419444817303cc24d8435107602e2a59c5312963046c0a454af8e760ec2a56c08f01120b24924802b017d454e0f59152a3cb08ec8f2823ca957099c2ef94a9842608b28a3c70b0be10be607f80df05f2451aa53c07100d202e441d8430a2bf040426381e522bd529634f84d6a94717a411f54a184e605c43d8549f8cf61b02a4ec03f10861ec4004842ea93703fc8c352958cbe19a426e47c1a52a1f02a4cc35502711f163f8800b0f89525e327865f05b9525602381070122009c21d549390321fdaa48c10101bd523e08380bea05f0a1481740ad815a02ac335433d867a00d2a46c0330479522e2639489820213ca24fc673091e127a81ac1752069521e39788b4a90b1e5c86351b98ee646e2a41c69d08261e420ccd17d2082065e0cc81972111520607f8c86a8ff123424f547d8bae175437a86e90ab251ee23c845895ff2c1c57f85a116213fc6930811b24bd0c4e0448ff086170c4c32f830aa8f310148ec48ed91da1e1aa3bc8db113617928bac34122e93f9e372839e9fbf1bfc9924e859d0a3f9c2568fdea8eb1a343055473831e1fa43e8539182264e42a09c46b083212aca0952a382be4a8aa38c55502b551be7159434a8db19e42f8546b90a22014127546985520902a33c7e3028d519622b860d08b5518e04a9462a8a30bcca28546381ce02d2a30c34502590b0e161866aa8bf1064a18545d842609229aad3550169516e23d8090a8b302649f75457807203dca00c161280151560ea820ea67f07ac99f545388f2130c22b54518bf6093a9e4c097286d146623d81830a8e1462172c35527910b6e16d865705c9146628c845aa89f0524a26d2cb088d512e2df8206a893497c9da53e383064f8a983c02f04ba0d1498354478ae24a3443954458bd218f2a21c209253a1fcaa20c185281150fe23e845aa87b12242c2533384764ccc11f5353a6a607faa1dd41b026950e636e838d06ed50de079849b016950d604b80b4a8671cbc2d493dea8631194221542f850e0242a16c18301fa083aa15c183041d50a60b18273028e0ec4a13c8270fc94e460af81330fa21f749c852178392485aa12c09501ce0312a11c631284319e435f541fa5de056a866c1ff219a0ec2a0ec1332837325c1cbc7f303fd0e461c883970df52a363cb8a8ca83311ec22b54178fe60822a0ac1132779504e29a8442a823047c0f4815aa81f0e1c1be86faa81b0a0481d540b8a16147494d49298e621e4a492c929124a0242a04c2870785501e2428584a563014495840238036008c04854058032008404853f983c24fe294ece2b25394b7e96f8138a807021404484fd0b09500602690d0a7ff12149fec10b09e51086210843a917f22fc44f8600a7f70a1c31e460d8d2e1832051c1672525028605080a30cd54fe62a593e6a7ef00ec10487f30fea325c3d8800502654fd62f4843aa7e712bc06253f185e6030a997c275265d4fbe25680c48f6700ec3d953ed807605ac23887b2a7d710642fd8444a7d3078c8c340b7812a126c05b53e782f2485a9f2c4fd0ac54f8e020810301214f8625f84c90cd54f7e34d8794a29f16a48a753dd8996133c33553db83c2485a9ecc11506aa04d29ebc26507554f5623e860508454f4e2f3905aa7a305e42a5815aa79f1ebc41383aaa79b013c23485fb0f5e4f2e402824ca46300f40b2804d08ea48c281ec161023644540a34551826640f42b741298aa204a40ad53c984d60eaa9e3c45d08be022401680dea78b133422b51c98306472495a53c384c2084c11753c189fa15e43868526a77f057c089928e85f3029c17c80dea77b080482b8132a77711dc2669192a05f043481753b985fa097401580dea76f00fc23690cea76b026406153b39a2a17ec69053b18a6235129d7cf3105f60e7a9d6ccdd0b7e337a9d5c03f219d4ea670e85bb1c454e9e0529088a74b356c2df8d58a73b198c9ce53a387722fa29d0c05500ae49f29c0d3811b06372c1ac8d18a73f03a467f539d85c649dc170539b9a2205ac6ba5399893603cc05c5397835e06ec6a5539586a605a409a539382be4e460898146a71f1ba437b83a51ac6054c89d537b8dd21bdc0eb81d107494dde9bb8dff08d638524a4d37b1292)) (q (ReplayFast.packedGroup 6 0x18c4a1191330bde1af4873875cab8323542e34c938cf6324aadfd22d254556f609295b9814a067aa17c487285d55c6343918caa63170421e9530aabb1044aae5253882224a22f8c5a122ad0c4638c878084af1c442f840ab82b21cdc2d5869f01b2103481281f92ae256e412b82532b76494c98e855d0156112437c8311115e0e7aaddc183012211ec24284d4ab7310342d590790ac24c6422782a1250955c606c869f02160424ab855b789fa15e42ae55b58d9a1dd2470c26111c14af63f08809257956ce04a80c2ab631204023805301fe43e2ac4c16b022a5622ad7d00d167d56b638a837aa37f1c548df55ab89ee168488e55a98c26446e906911b2361569e2368471093d223e44785c0a50725149c350158b4245ba389c6792a3618a480a423987ea050c8dd82390e2610dc94155a582261eca982c295064a0fd498255a3891e221aad0c3e7173d550e8c19064840b0cac10250bf8ee642faa57c273295d4c9e2cc93268c031c7c30055298e5e550a975c6632a51480e33892028cfb013c975451182ca144211cc67d07ea050c8dd823905c61c4c21b80bb0679225e30a889722fd567e0b387b2ab3b1214279559ba11a22aa29ec051009a14f2accc4e328fd560e44585c0a46f044c91b4b4f85260f2a399c7332b052c365bd8b0d169e036414a8325061d56366028599180d225e44b958cab2f107c21d42258cf61a4c112559581a2043aac9c69109ad1236343848c896b138c25a559181ea0c8ca49d49303fd47a634891e890e30594438558f8ede1a241498886ab1b1c0433785e2ab0b1a7cac2558b852a1a4c192830cab1346f409a55878b3244aaac2c0d9061d400e2cf9002ab0711542b14b758d122dd2ac0c2bb059619aa5bac68716e9113631687330d1a1134305557f85320cbaabed4b9233155ee83d91b0aaf319ec35f477d8efa0f2aa8dc68d2a3547462e791d1236155de2278428aaeb015402981f0a46748cc46c420584fe525c95342038406019c10254e1a9c221b28d9d1b3118d546e33c951aaae7121c27954f7852622c2246c48d29ed548e39a9522a4f70fec344829324f555c685e956f8cd20c42a8dc6290d7d22c6345848d11611e4e248951a8f231cc43c887930d3616caab6c0d903f1327e64f814aaad709cc86855698cbe0b82ab3c6891fbd559633c901aaac719ec16f55618cf60b82a80c5d12a0118063408600a1b30fa4147867521b1557e2d18b02a65b45d4996825ca9830f9ca60555d8e62555a9dcc27727714a161a19284a9ab0a54a6a555b9f7a3f0439d8faaaab31cbc37d55578d1e1e52aaac04500860deaa6bc17329ad3ffe3408ffeaaa706940fc5025881a4092aa8c0d90615553e3449080a9b31034a6c554d8e6a2282aa5c40d20955306a608894a17f1a4c85f5479832a51e2a68c69329a1552623e855aaa8f4da40f9554584ee0cbaaa1c5ad0f2555063988411116942be39785ad215d54fe2088ff6aa7b1044a9dc5ad1fed48e6089815f24714f7e20985af27bd04fe19c813f076e0ddaa98c4df09a91a76397869d0b5a54c2a9cc40b2a4954de0fe81c6aa6b102c87555338d3a54c62098794aa5f17443418491110d14160ab8505025954b639a839caa5718a49565015a02a17c26efc7371bbd54a63748341080a537c0ce8d63033642228a0c7372281549e0bb9096aa4b06548ec55238d2e182a3dcc79b0f711c3e395870f07721d82a90c7f910c14bf637192fcaa3f11cc3d8433b86761022a8ec7270c15546e34588868c23015c02c8610aa3319a416f480b8492202c3f15517811e0972250c673091e1282a8ad06f09a5544e1a083e0aa23086412e45f38cfa17ca252c03f0072129287fd0ff04014d5604b80ef26a948e691c8146aa1f045409a550da0ae0802a85c7bd270d53f62e894fc8f4720143d151f98e1e47e2a84c40d2435541e206907caa0b053c0c355038ba21a0c44355018d0622c2307c7350c1d20d641a87e4a9ff09e418554fd8e462302a7dc69d081e3fda8f8c031033d1c4e38991f0a9f3041405f54f78cee221aa7ac283065d46be1f791aea9e71ca42ae5175880645d2a78c05908a600d2a77c34120fa44bca76c27904b9226632f86630cd22262976c25b25d9486e39a921aa9d7015402981f8a9d30c3486a8314a137426c12e54e782ee0f0aa72c19529bd538e0ca922aa9c3228c30054df868210141f050bd8d3e42f2204c29f08120f828c6cca109ee168c8c688e4a9bb19ec36154db82ee056aa6cc25b0e6a4ab41ce8613074e1cfa827c29f209d535e08f815aa9ab1a4c192867b0d7e0b743098223241b19b438285e2a38f123c8e391b0867f483432f833ea9a71a4c14a83250cf60c3482d82dca97b234c32494bca9a30a5433d866aa99f11f422b5173891e45ca409c81311bd46668cc9080a99b4be486e9200a6170ccc1f2930aa9971e843f7818e917f174445f53f782ce4fda910c77324413ffe3b58ffea9930584a0a4519a6761462a23c16b288d4f3613393cca77b059c9de53118b2e4c42971c16925c54a8624092a0a2831dcc8a0514580b24512809c48f20254ce62339338817311ac05c54af82e252baa50c475294151461339450a60f42649834fdf8e323f7a311c161040114963118524a5af058496b52cf850e4b3a098c03b026152ce0b294b2a93305a4a4c549588fe) (q (ReplayFast.packedGroup 6 0x1ba437b85d30dc249dcb1a924906ee047ca6b94112c0e44ea41bc27326f24d340b6895b009e32446c68d8b01ee17ec41b4c918bbe084c6fc8df701ee4f324adcd7f0bbe36822e6c6590ca2184c36086e90cc21bdc2ea85d9073a091412e963b294a17548d888db1146310c60f9073182116260cb83e0842f4e8437486f7064a0cac16690992cc20e7204dc5d52c86026c10b44db87d6256a04dd6430c26194432c809b0d7e1b04624866327460ee43ab8b9f083a419480683e305ba2cfa20eca1b142e0d7c61a83b9173e4e8c33683a70cc6194446d885706c62cfc63b82df202202c42778c11204630021b1c8d9103a1c1437a86e107d608a426d836286bf174c2eb92f08137026c1aec5d3187a175410bcc430c2a311a04dca1b142e174c61e828318921ce430993a307720ef4b3587570d760d7419290990cda0ee41d38b9f16de44c45ef95a125f2175462188df042e234c81488d9103a236c3428a1514321c1433687690dee17341998293112a0f341af8afb110e0fe404d81150ac2307ca7e841d0b12532a1aec317074e590c3368705173e2cfc1f58229201a207c1ae8bdf1aca4bac813435d91b2207446d889b0452363c6c685e506ba0d8c2df8337192159b60cb83deacd7196432886bd1982043480856698dd21bdc2ea85d9073e0bec93e566783d210529a6d34d1ac959969be8d6cacc758dc1d056618dd2198c37b865105be597c192832b07421054b1e815303d244eab2fc6630ca20b7c192832b213159760f593d0acb738146fb849b19b559666638d3d093634e2b2bc16f18f5595619983e706b95946b288b9eaca7020c03d86e90dea1bdc37786e1036e06948a156518452364ab27cd951b8a0abc672564d9b2a37641aa8d2aac9709ec84c56498dd21bd437b86ef0dc2074c0e69142abe317542eb95f0ac8f307c61a96458b2a30aab21c5d31879590616e81bf05bd58fe37b86e9073a0f540529607247e1052b1ec6e90dee17542ec825d073a581c20a563b8dd21bdc18082fd073958e608f913aac6f074c10756358ba61764163963384fa08f2898c6590cc21bdc3288198903f0ccc384828f045244c440f835ca50735bc66c8d5501de059c94156318016531aa77c61720c14e9e6c58e0b0bbe37da996c125274d48fe32c866304a60c3a838c5d320e148862439278a283195c32f86bea25f03bc87ec16703fd066e0cd961129dd0676152819d29bd4306247849117e541c627e8711247d18062ae855f0b2610f42044505890a43f2204d0d720ee18020cdc19b2c2210148608159068244bc13c87371ac60654afd83e10812450415286e30ea2157ca7881c30a09066eb088737068210146b190c102b242cc838922103361b8c3a8855e88131024afd825c87af00cc12c84588337066c0ce9611225e1014860827907ae0a8ca78932cac2b13f4b0a562f8f56435ab08c195080a0d040ac840907b606f403e80192c2258baa77d12f080a430413c87370682358c0ac9479032a4d6c9ae840907c253bca5f82a52c5f037c0f85233a4661ddab16c5790eb5405e942901697b713dc5ed562b8c7218ec04856299d0612cc7ee56278c265592b12cfeb1fc612b4744562380ee01eca4285850e5e13f4b0b56218b2e138cac1d58323db42343d391ed2255418e38d906286231a1c188561f8d2a1cb4308561d8d22195425e86bcac3711ec24284d2aa3b18aca8e540d808a5032b0cc03108ad53be0ac85ab080a537cafd82a529de44fc399561780aa01642b156158e1a48fab09c52d0a623bfab08c5ab03e9516e02c945aa22309bc888531182ee4f6a83ac8e7103a23a4408889b0ce20a3c19983e50e1208a490182b506ba579c1b085e508de09c483a47938eda4c4436b8792ac1f13dca7e560d87d20a3c1fd960b8d12365ab04d0b90dae4472b03c39d03be0e82b02c47908b5580e3678776a0e71c8c83956018e3e1e2284ac5cf0cda425483252798baa174c31e50819136480a6cbcd9721021b3c93c5081a1021b246cb55ffa1d20972afec281047957ee1a382a307c141ce3419072aafb1c8499254bd89ee52ee2d18721234941a624894ba85eb0bd48344833813e00d21e7c6d90da60fec41983cea97352e4abe94bd0eed57e638a804500860de2632cc6718c957de29c90cb088a4b2c0a3479f8faa1e7c02f813491c3013c47055f5a1ba419231bc71d08821a0c31b50db8e3a436aaf9c3e9167d57c623e8458a3ef19ec8fb54f78ede53daaf7c66d0bc246c22fec71b0bf957b67cb85df1e9d57ae07f82fd2a8957a630a887c8c6f185431b55e7857203c415a55e584d64832a6cc6fd0dca53628cfd0b9233d316e8018c5aabc7113c2694c7198e2093aaf0d2ad16ed577e1fd8786a4771ccc22a91a92476055c853521191064842933c7870f0a192493355dd85261e4aaedc67b292e1b0aaecc5a51121575e4008824a9c353842a055d58cda419aa1dc11502ce50ea8e0c69704b2136426980d72381235646a87789bb7376c3e855d3ab1619ec19282530d7e1b0c243863caba31a1c2d28780aae31244ab855cf8e1a1d7a2f7c70b0d1e1c942f74837906e1892ae6c4d32b9711ec22d55c98e521d82ae3d17104de09c439f55c5836e149a8aac6730da61b248aa912aab87420c908878511061b4cac350e7911622248468ffb2b0e1b4c3c245ef8cf2) (ReplayFast.packedGroup 6 0x174c2ea8197074e30f46248c430cda1c141b183e30136311c41b877681370d8c1f18c490ba630f43368a17143606640cb809b0cb219441dc83bd2c561d643aa8b9f119a1b0c63b841d2b5d233618b832d06522cfc5b7822924060a345104363942e312450d85d3187a06640cb88cd27460ee41de962b173e0d8c1968c9086c7065c46683b9173e06643aa8759274631242e98c3d074e196433186510d860b741af8b3f06c64032466cc490ba630f4382866d0baa310c0cb83a7188e46cc8bf4199989206640cb809b0ba630f459f88cd17d25942466c5d51886174c61e81991306065c1d386f70bb21b841dc83b5188e08f41bd917f07c6550a0ccc6590cc21bdc3288a1b142e06644c18197074e026c37b85d30baa1b8461e8c4313520ee4623917f119a231c44d87a7241a419411183e306f526a65ef809b2b42379c4d481b11abd26a604d89831a52062457d89a9272235124d4ca170baa310c50d809b0cc2198c2ec85d702b2054c60f8035017602bc06b845f135230424c1c1c30136198c37b8de7130626b40d383df13973124ad08bde935b026c0cb8be91b26379c33186511359260e04d8de7032e198c32883711892364c4c189ad99c60b8c1598b3e9307286c02186630dee17642eb8be307be2f7c1f48b3f027602ec01a48b799aa377424d8de0906f460c8bf45cd999635a41578d64842f08f41b682e0832f17340cb82170dee1b8441b81c306f1211e13d825c906f17340cb82170cc6194487d8b9f1892174c61e809b167e20be90183f3908e236480642178dee174c3708375187a43c462441978b9a4e8433186f70ba619443709669032e0dd461e8c49142e2e7c9c0811f2112085c6c28229167e0f5605d82e2842f2e7c50b86590cc21bdc32895a107d62f7c0cc8b3e837f35946b583511ad9065e0cb83f30dee1ba40cb85cd059a597c1ce83f9064a59a42ea8217082a57e456789ad1586260c4e581590ed21c1c900833314ee20bcb078a90832f59a42e693a10dd21bdc370819707ee57e41bc81a9027606fc89d963b2bd6599c1ce4197a43e22dcb3488370b9a4e8404d86590cc2198c37b85d50bb2175c1f8819707c2537c17d83d5065e49140728105021a4dac89d8111023e055c81a943f09ae16dc57f8dd51b22349c6bb8e131c1205b413584650f650f5614281c32069065e9d086e90dee0f540cb839d00fa551281ad229173d20de0de85cd036e1b8437b8375106d0c3e1878414947b0f841fb4a2b9b66360c1578cd2902f09ac1378d808b9b088c04d85d3187a446c624435d8dd21b843b086b50ebd0c6e13780f50645026e37486e10c26312404d835d0e721d843ae96430b9a1aec5158a3d06350eb6b31839c8637121437486f70ba617542ec8c430c320c6c11e9045010e444a18dc045274217542ec82a922620d2411a903524fa4a6412e82e7260635ac6b483ad102e0c6a81ac48502f240d40488d6b1ad203948e183aca263121437486f70ba6176411f905b18ee444e045839d074241ccb1b9336947b1ba430986e10ec212143ae86bb0dee174c2ea85d9147a08fc120905b04be0aa41d090731886286450a8617226205b49a391da947b1ba430986e10ec21d7435d866d0dee28f41bb83e320ca236c4089112a3b736e42fd8d98a263366c2fd8dcea2271bdc370837707c6088c37485d307ea411459f9113073a02c415c828f051a2f7c2018b6ea22701149d086e90dee174c2ec823d208a0e741d091132262054c57d5131a26244ea889c6e90dee0e849d085d90bae58fc0928034947b011424293a10dd21bdc2e985d902fe0dcc51e823d208a2cfc1ce83a1023e422488981ab0cc2198c057913183d22bea889c6e90dea2f8c04e9241247e10545ef81ed02b20fa4b238de4947b0114331865105c208d4083809094571ba4309809b0dc20d743b085cd090a1d7435d96430e724e8437b85d5147a57e48fc837902fe06d488991310122097c28d937923b628ac9a65131a7421ba437b8087020e040484c839d0742047c89d83d52c79444e37b86e106f205fcafc848527424f340488505020e04ec0d4913a947b184c04d86e90dc20d743ae85cd0d7628f49e68761090a4e848988a7318ee444a9e6c253051144c662496430dd21b84309809b06ba1d742e686bb21e228f490f83f6a1e3198c32882dd21e128f6374861301361b841ae85cd0eba1aecb218c490cc6194451e9641038643c65cf8c9189b62cfa51eca3d0dd2184c04d86e106ba1d84878835d0dd21b84309809b0eba1734085820f0ec2121435d93a1142e2e7c04892eb27020a241fb81b92cbd28f637486e10c26026c1ae875d0b9a1aecb2187610e721754289937923b64d341398a2b82da28ac07a8c43143253ba515cd810bbe36da41bd381173d1736b21835d0dd21b84309809b0ec21ce49d086590ca21b04b3481790b9a41cc4ae8513106d25762e985d9008a09f4515823c906f196432886130d824e8433086f70baa176441b827704ba0c94194963b01225294afc89ad1552257452d8229147a138c6c64837a3b6184c9bb96690dd21bdc1ce8c91106d41ce2ea85d70a9a116a648c1092c6d1736374861301361b841ae87610cb21944360966902f2590c39c8c490baa17640418089011e11842be848108f6173417d9637192220dc8ed4c918baa176417d96692742))))) (q (q (q (ReplayFast.packedGroup 6 0x7fc00c8dcd0fea1fdc40c80c91b120c341a482e4861b00646e6812f2c0e36dc13781690076174c2ea85d90bae4d04120905b047e37fc1548da1011e4ac418c8df705d611642618cfa85cb00646e6812f01923624b038db704de1fd441195ae81931fd4411816905c90066700830d100e35bc0b38019019200ec35a8dff1b6e09c407a96390cc6174c32885d5035e06c466c82e1230e185c59c4def836237725b8c0950165201e0d28018861b0c3406442e986024fa200cc2e90032355408a8c97026d0ba61748d6f06922fa46c48359037a3772186c6bb1c010ba66aa8019192e028a064c12f00761bd437b85d90bae0c340648da1009e0c7c5b88db704c6201c6b7816705d237bc93982e705d633ec02992d92506010407d809d006a47e406d5283a5b2201c0648da116e236dc131804f061a00ec66c918725054b665b88db70192368401d804f00320c7c13188071ade059c18682e91bde49cc1758cfb00a60b9c64b85d90bae4fa4052807d006a0444a635273861a45c2174c263009e0ba48b8480796e236dc00c831f1c5653bc8c39385100d461e2e985d905520abc9398d8896e3006481b80c91b420c7c7158b7119f64b6466c809526f235bc05982a906c6461c6c4537996e233ec96c8cd9012a00640648da1063e013c1868df91c5600ec0b394771b12518c13087b10fea1f2406284e304014b665b88cfb050603246d0831f009e0c3401d85d30bb249240828d8904c24b6416681ad065e35541738099037235bc0b387b10f92030a96cc5d90ba649246c48019192e37741ac81af037635546b791af822a532a5b8c019063e325c02992d91b1246bc6b7816716e2010404e9089022207146ee917b86b204d25b8c03b0192368400c9037063e4b646c48261061a013c8d78d6f02ce33645b88ddd22f60aa40d89282a2f7362413080ff05060cbc173917aa5b3014c14180191c56174c2ec804517d208f492483490552336494e938502be35549968d38a35f006481b80c91b4236240dd8cd9230f06f46ee8b7185664e3218fcdf901e603dc66c81bb1add03261868df904f2426406480f901da36dc17e8cfa861b118418640c981920e2469c815f2c725692064c27921320b9c2e985d92c821f943f1880d0f960c7c6db82fd19f656cc0648cd9094e12b49248df71b1257c41368dfe863f09e484c82e70ba617641348d89047a0aa418f40198fbe590400c4807834a3552269c2870eb24882186c5d30baa37e423893771bf61d649fd40e183a2083a00ccda1100e1fcc37486592c7e0e1400c8795013638040708dff04ce0c342fd8df709a609241098d8927461e62269cdef0dd219643ca809b1c0205dc33186f705ce0bcc17483fb19f636dc14180ff0d76134c1f081dd230d134e6fc8ae713620744a2d8d6f26ca059c07b8200861b37bc2ea824f049a0ba41fd82131b6e2f646c49277235e0d8a070cdfd1bde1ba432c8e011b42198437a86630ba617543aa86b527f61adc6fc847d091236dc1868df709a615646fd82e90a5a12ac5b84019870a37bc40386f50dee1bbc2e985d50bae0064036816702d635bc6fd851903aa4f446fb802901c237fc3ac848927f50386a2885fb19f6093c07e92d880330e146f788070076174c2ec96472c6600646ff8be32c7a03841098d89008a2fa413f823d06da46bc6ee937919f603ac0739650a6f301542ea85d7265a35541e38bd90bf637dc266855508bd038697b824d049233ec2fd82e703d603842668df68033591c1c28def02ee01540278807050e59846c4821325ee092467d82e705d207ac06d8db700320274a028cd908c24de43d65661850e174c2ec80452746024491084611bf21eb407980f92ca333649248db6ac67098c1338db72c6637fab23c17700aa0224b23826104c636244ae8db6ac8f039404483851bde013c40385d30baa1eb45f18dff27f64e8c3ac8d891bf6084c23892f71bf2040467d563f8fbe58fab21c5290baa175c29785351bf6572c6fb5641871258fe9c98d38ac7b013c13387acac73013c0268da1071234e2b19c6b71c010eb6122963302120e9c37486f70759575e1d795d7045558ce1d3817524f94de607980e71bf233ec029902ea2f7013c6c49379042645ea5f1c46117c611a4b07d0731bed581e37b86e12c6a0ddc93b55af82d20eaaad4c1b71add550e230841d26ed53be0dd8cd8a997059c09a547786c60aa4059524b8566492a9e6c26504914ece0c99088a69b308c1148b32a66f03d4a4983188c2f2cdc30b90eca53303a407a8cf487ab198c32883d4a4b727e49018934a4b309ec91052419a66047c68b523f80a6015c18a52298272014423491bca41b010c2ec85d7014a048401a477d851e1df28fcc1e90259476e07491b30185470e37b85d30bb21b84afc837506ee4924b1c51b3a1ee460e3f881fe90e756a43604575a4b215d44398c97026a4ecc6945131a1e2381281ad0351ae1444e23b843aa1f743ec23a84731c2143ee92d8e1ca1e338542fd8da4a06b359c2fd8d78959f2b3c7144c918cda1c14a3b91b097c711bc23a8dfa95ff37dc2ef8d8a959f36bc2fd8e0c9587177c6c74a219c5238042ef8d94935b4d346bc49a98cc61bdcb36498383ae40ca466c489083920de1439220883b0a1493c43638ba61764b1941999b1a333424d8d88832f35a41568d6c8137) (ReplayFast.packedGroup 6 0x2eb60af923696e706441074291894e167c1484b2599b612cc67041198baa129c3018d71095a046208bc019022e2c945d58d70964b00641af8b24832306449d94b2580322e240db81bb01822eac69086610cb2135c5b980ed0096011c2e985d719b6025421d807b011e1204703816b2ca606940de913b1aae26a40889293164a1f5c15487bf01652eae2e985d722252dce2e985d72226381208bc019022e04640db8b8906be198421e86590182135c33185d51a4631a46f88bab175a44c46d2831505e62dca5d6c389272234f25d5cdf11a4600ec70a84690cc210f432c80c109ae012c6e8827302d22eac6dd938305da45c25d5cdd11a46385402386e90dee174c2ea86e12c0e36341bc8355175a2eac4ca90f10c2a09dc5d787610902367a634cd230cc2196406084d70dee17542ec86e117620bec8988c691ba2581c6c6837906aa2eb2634c5d514aa042402381bb2c9240ca5d8c6590ca21b02597c15f2b491f3640287cc8c3305d4b1b411986be35ca08bc43d0096030400c86e90cb2198437a85d30baa137c076846509ae2cbc2898d75171235e429081171a2234bc2af816b0a625694634861918d5045e597801909be198421e86590182135c5c48d790a2635d437485d30baa1b8408b8c7d206a0e246b587610e7631fa08bc01909be198421e86590182135c59785211a22144c5c48d791aea32fc076804b0dd217543708117190240d430a8c8307121d8208bc16b0076119438291b11922236413693ed00e6004c08c811710721114a7e94309713174c2eb9312965f2cbc00c4b4587d21dda597c661087a196406084df09ae03b402580470dd2198c37b85d30ca217642eb81bb0a2606940de81b7015e0f7c21d807b0112023404784832ca600d40888b2505520b84813963702aa07543ca809b1aaa0254059928927dd2c9637b85d30bb208f493a8b2f168a36146c78b2527da4e041c48948968b2e246f18de704da4fb2597ccc51a36344c1598b25168a0f9c5974b8986b22c965c48bb107d22c926b7c26d0f65355666f8cdd19c216e41484d3b86be011c32c86610dea1bdc2ea80590c0641bc89d84d90a4215540964d398a6221c268fc09b0dd21bd42ea86030ac6319c496c92d0521336670984ad1c1120ce38295ee848f091c419852d0a5e34ea419ce070a6a34fa2b7c175242d0c7602a812510650c3625784b31c090b9694480b2819311ec83940198032347c1868da10a520c746fd8d390aaa37dc02884670356070c0db81c11aaa37746b78cd902de00e407780c9270e1ef488587b10ade16fc6fc8e0105ca37349b783890d6a25228c1c6e90dea37fe02a80590abd37f62d487989b43006468f8dfd29ae34e669c80191a3e06ac0db8da11aa937f618680191a3e010c33086631bfa01540b9811f27b607ac84481c1015d37f669c8dff1bfa35526ffc30d0032347c02186e90dee04840c981e71ac642226fec0191a3e06dc6d0cda11add37be02991e29b6f1f748c14da182c2006468f81c30382377466c80ef01924e1c6c4ce2b072d33ee08f90888c2f047cb2e430d8032347c28b830d1bfa006468f8dfb0b7656a2186c0191a3e0c746fd81ab038606dc0e08d551bba35bc66c816f06190eb6029920c863f17542eb9604863b006428b8d1e861b4d5c064c2a905660ac46c483631b6d006606480191b9a04bc137826b1b6e581c6c440c9819200646e68169061a34e408983ad19b2185c09a831f0639185e00c8dcd0ba617641a4835506a636246ee82d304810eb61868d39022603246fc80191b9a05a42e980f3063a04d41a483551b12416c93e431d822601346fc80191b9a05a401d85d50bae1f443eb87dd219e11842328df708b614a40a4430d819237e400c8dcd02d200ec02a8617061a1f5c1d68dff19f6012c3d69037063a36241aa93d9026a35540888011045620cc66c82b31bdd20ce2ec85d7008220ca18ec0c91bf20eb430b80191b9a05a46ff8cfb061a1f5c09786f70dc20c741a48377026a04540d88d54863b006409796071b6e012c6e681690076174c2ec905b04823684154831c9bff03246fc83ad061a1f5c30b8055003237340b4803b0ba617648c38db723f23624022932d1aaa045409a834906a6416c9a082411bba36846ff82a905a658f466c8e2b063147e618687d7230e36dc0648df9075a185c02a80191b9a05a401d835527b204d46aa800500224cb43d68041206e3364157822aa30f00646e6812f2c0e36249ec8d5503ba58eca4d43ad8032373407280f901da03cc07b8db719f633646b783ad013a07446d082fd01b50c36064831f06192f8e13b880785fa4262186c03b019237e430b80191b9a05a4867804f1b42001400c8dcd0ba60c3482d8d8906aa263230bc46108e21194b078dfa861b0d2497140c98192355408a80191b9a0c341a48616861b00640648d55022a3734186861785ca4b8a18cc09701e202ca186c0c91aaa00646e682e502d204bc01d86e90dea1bdc37785d30baa17642eb86e106aa0d4c6c48ddd008a581c11f93411d76090482d82d31b6e023c6ff82a91b423364078804f270a1ef43d892b117c637dc9a79142819303240d28d6e819300646e68169025e032407a80ef01d236dc66c8cfb2c0e01040d6805322be4cb49c08dfd1a72590c91b42e584e609bc6ff86b91b6d032600c8dcd02d2)) (q (ReplayFast.packedGroup 6 0x400c835f21f602bc2ea93630aea337c009906f0aaa148469f92d726c1004e1bb83a70aea32fc0008cdf00320d7c87d8bab1c0e02bc00c835f26c6384407b85d30bae10ec290808d27164d843d6807325ae355471588390f6634fc9d2800b00264f6c05a852909c650c22bac0af00320d7c0008e1101ee0ddc87d85d30bae14849c59361087611dc5d58d55035e4e92000c01906be02bc02386f50dee175429580010b7e15d407a81ad26ea36ec029809d0a422f8c8449131035e04b40a98af48aeb02bc00085bf06ee00641af90fb0a562eac0b7857500761eb40398c97107221c46aa93a5138a06bc66e49c59c0a531c96b80131a7a111c1c491308aeb02bc000801906be14849b04399a8de1eb2000c37700320d7c87d852b175602bc0b783a71a3e000465f8c7a800300641af90fb0a56347c2e985d7087601ec2908377073202bc0b780470baa06bc0e289a927ee343c68d8d3b00022a8c4e28a97153a0f9c1e386150aea0e0c68e4d3b9756595a68fc01906be02bc2ea80f701ea06b46dd8be3226230ba67dc7f5041202ba65fc03b007a00e465f8cc497572f841c4934890e314a4057816f00320d7c70280510a5a14c47098d3d02ee4f6c6ac8d550a42348a295cbab00310e6600c85d30bae444c057816f00320d7c9b6839919c6385407b90fb1c16014401c8c7a8733382c02880af00320d7c70a80f726da05bc87d85211a5200ec1cc437780320d7c87d80af0ba6175c4388d1f19f60ddc70e8e1519c64db407b85211a5210ec01d84771c1601441ccc3990f5a045c64b831d0146357a1bbc0191a3e33ec057887106be43ec2e985d70a420ddc6e98dd119a634642df80f7007610ec23b8dcf00a20e643d68531192e34d4051831d1aa10dde00c85211a3e33ec37486e10ec202bc438835f21f6174c2eb843b08ee34ec1bb8e111a4a337c07b81af0f6604546ad43778dee174c370873b186216ec2df936119ba38140d781c5274a37841bb811506a62ea45e48bbf288e19bc29590129a7700642e985d70dc210ec23b835f0dd21d8405780511c0e34ec7024d55822a1eca69dc73b0b7e30c268fc6e90cc61bdc2e986510baa176412f8d3b04e209cc13682671b66360c6cd823f047a58d4b03805717c6347c9d74d3b84be174c2ec8dd704de09941358dc11b5a364c02b8be3047e58d4b0396691a3f06ac8e14cfb99f602bc077801906be43ec68f852127ee34a268fc01906be347c67d80af01de00e443890fb1756373c0288c7a9a3f33ec37486e10ec2006468f8d3b0a42349268fccfb015e1ba4370876110e200641af90fb1756347c69dc73b1861347e68f8e0699f702bc438801906be43ec2ea936326da33e49b08cfb1ba609cc68f8e0720de155496b8d3e9a3f09cc05780ef0072174c2ec805125621eb43de8c97298e04e4a4c800b0692363ca3480b299f702bc00c835f26da33e49b0936301de00e443890fb008e16fc6e8873b04e633ec68f8e0500a21eb40398c971082196433092a30ae234f4294805503c24cb426b85b29a3f02bc00c85d520de155496b8d3c99f702bc00c835f26c603bc05885d5274a33ec7028603099a34ea67dc11500a21eca67cc521003133b6138826904de364c9b78dd699b3196433185d50bb209e412e903f070604348ca4cbf999a4dbc6694c7f80aa33ea63ec0f501de3342635c16f02c234fa5f0c051009e368a45dcb2d186521c60b7880782da374a186c25f21322522166d0ff276906b607b939e822f38749d88e0a815f06b400c835f0a2602bc16681a5037606dc79b808d011e11dc87d80fd00a6011c37486590dea198c2ec85d7061a083c01a81d703a2076406a91212692157c3ca82472132026c68f8da91aaa384c70d8d411c46349c133803901e605ac8b240af835a045c00c80470dd2196433086630dee0d7c67f81a5037606f479b8bab19da02bc67b83df00f60224046965319fa135c844820f03a607540aa8cf91a021e541e38c6709562f8233ec11b10e10b365c48018835b006408b8cef0ba6175c989835f0a4235e46b984731a2206b466580f317620b340b4816b1ad656c46ba42cd900e35945f18d67009e35e4136803d008e1eb464b82cd2526352a166cbe31ace014c2ec85d7014a4cb401a8d2f022219f20d6cd11035a05ac2898d74835b014c2eb85d9008e027401a81111a2235cc6bc88071aca09b437b8c6b01f235a45f18d67042631f40d6932d11760b3409a87d7100208ac154926a859b34446b2834906b235b416683f6835b35940888d110dea1bdc697812d035a4b6c6b687d122f531f602985d70bb2011c04e803501f61bd437b936901b631f40c8812c98fb196433085d503d60554a8a4c6b98d6014c2eb85d9008e027401a81111a2235e46b98473100e35bc6b24c6b8ba6175c02891131ae1201e403835f17621484b0348079af20d7c6b984730ba617642eb827f17d24dbc11e834906da344401d85131aea05ac4039249087635a423b939701f209c46b880512b11201e01d82a908e6198c3288ccb05c203cc94e963d100e359a43bc7bf10ed31a6143904896e71bd437b81d1039604b2186c0530dea1bdc1078b7303a204b208cc6590ca2107436141178032045c08c801918d217542538603061a336406085d30bae06ec21d965301120234a2a4c6986be00625d7c3f50479) (q (ReplayFast.packedGroup 6 0x116445c84a70fca1f8c40187cb0316330c26c80eb19a21ae4671822d2c92073417d8081008a33246678ccd013252ac065829185520b9c197422d834a07ea0c5c059002e332c2ec85d716e6035c06c80350102062a0d6c6e90cb2198437b86ef0baa175c370831f08be451426c90bd011e062e84c937a8263005c66581b70126336c2ea85d7026233840c5831f035a117a0c5ccc50316331a0d6c4cd19ba03b4661418b8a52044c033928e8263024c66d80171996039437486f50b2604c4a15855c8263000421586e90dea1bdc37785d50dc2451423d85268127331c37486f5087a008c66281130126164c2b181310a6a000420c88711606165c58041318a6a164c0008419087a005c66586e90cb221c45928cc303ae1e54148809a8127005c6658ce10126330c0ec813119ba03e4668818b030259a20c5c01719960394107413199c2005c66580931986008c263800108561bd437093ff0a4d024e0118cc70126005c66580eb19a2331403381bd19aa48dc1a4835924ee3332049c0ed19ba03ac66886b919c6005c6658cc50226000420c806700d614cc0d28cc901324a8c96e87d10fae1fa4422818f086617748094023802e06dc665401780d6000407780e9004604c49ba8cc30d722f8c6718ccf152e336c20c85fb002e331c0d68cc90236024c0c5844725964d2a0c5ca9719b614c428b8cde812704c40778017198e01ac9ba80e91986008c5f18ccf0d72338c54b8cdb0bf6024c000841900a60394662818b0a62337c2428aa2835b000454b8cdb08320eb48af8cc519c214d40c5d44d1171005e077813100464dd435c8ce301d2330c5f18ccf152e336c2fd809300a64cb400b40938002174c2ea804503162ab200bc13101de008c0748cc317c6333c9ba86b919c62a5c66d85fb00a6000437486f50cc61bdc2e985d51992005c0218173012633541ef8bd9078e335c18081e92822454c2ac850504fa2c640c5c5df1999024e09880ef004603a46618be3199e4dd435c8ce3152e336c2fd80010ba61754b1a8ccd0bbe30da00bc0ef0262332401180e919862f8c66793750d72338c54b8cdb0bf6014c00085d30baa54dcb1a8ccd0bbe005c556908902a62c6200bc13101de008c0748cc317c6333c666821300024dd435c8ce30bbe331408a8a9719b617ec20c805d00d600fc2e985d50126005c3d08b1910721fbc0f593eb088e063c2d08ce08263008c07b806701ca000421586630dee174c2ea85d90dc20104924818b035a07146c68053013a2f8c6f090891b4a044411685df1c2a06bc6ac83df063a31fc54e8b0b06f6348c6f887d906b20f1c413813115ba4f5c0f58dd1259e4d8a18ec18b035a014c020809d063a4222585cde100822c4a116c0f70bb2008c2e99249031636340d68be31b4a014c020809d211204440e28de100ce08b43fd88010fae2c2c69e8b1398fe45ec6914b0b80ce4b6a116c21300d2039411682a9017d2bfe02b8aa3a1f259a2438c06700d621c20c5c02301d2062c35d8d06952f130c3ce418b835e062a4adc00108562bfc2fd895a8317014c020809d2112008c0c590d502a60c723cec5d50bae51ea0c5c0230d72062c35d8e288317176401185d324921ae404e8053008242240888a97094e131c261818b0dd22f8c03480e5000210ac32c831d153a1e543ce809b01b60b9c551895b15fe4fac2fd946a9547174c585859916252a760f4830101b50c7637a86f706391e7604e80530082422426381fd02a607d20c5c6f700462f8c02e8001007e198c2e985d51b5236446ae8d411c12388c10984190bbe17ec9f58b19194e212c0f4879d07c2062c5f84a97813a014c02090890dea1bdc0a2831c90e321c40a449c58832110a405c80b028d21c63f1884f0885008e07a80f701ca1bd437b929918fa36ec029809d008242240118145035e0c760e0812c8047014c020809d21124904699831d1a9e008c0518c970fe6080a011cd33267e36fc18e8d4f00a6010404e90892482000433186510b7636f46e2848502f241cc35a80231b7213cc9358dc1094e07147988d9901464fac2bac84f0fad085e12f827104e609b410b8db2803338ac64b96310169000600c8513000114ae07780a306ef48b4a1a435f822a4ef2057c465219d01ce23490ce8027543409c400180322e242e985d50bb2000412f80731c3a004c13882671b7a369c924857504b901ce67c800106ee00641af90fb015e174c2ec85d700e609c4136852b087611dc4388389138a49246dd8d331b7216fc29892d0938b344c6c68d311b1616fc0898d3890e3174c2ec936724922522295c00100e6099c67c837700320d7c05788711b4a16fc295487199f20004039826d06ee097c138821700d20e2443842178cc6174c32885d91b02085c5f448718baa176412e82e717c615d46898ccd1a6233c4ad99019272515d62e985d9047a58d48fb452b80da01a412f85d30bb23454667894917d208f41a482a9288501ce67c800100da01a412f837700320d7c05785d30bb24db4694807317d208f41a482a90a56510c67142e981fe0ba2295ccf91a5202bc1bb800100320d7c9b680730ba617642eb924908764d9c23b92d10712045a039c06d00d202bc4a48389282a3512009ce1d04da363a000c0190a4200042958e07002602bc00c835f1c2203dc70e938b1a4a00ec9588cfa8027) (ReplayFast.packedGroup 6 0x2a242cc91572116560c08a944688bf0c742ee8c3114e6255c5648a35236223743d488d3217208a44d387151512166422f95868bbb104c4fc44238e32010c02386ff239a2364469887921721cf486d85650a4e13d427e958714bd0c462cf83108827011402387110c390dee2e7910c863b285c18e841306f64f7c47f437b80fe010c02380830dba108a18ec413008a011c50785dd0c0e13f418e8a6f14ae2a24ad5888311ba46c430e8ab0863b283c30384fd063a29245208a450b2a456450e431d8c0e1bac18e85932a660dec489431d941e181c27e831d14c629f48ac8a24863b283c2ee8607008e1bfc3758045063a187633c85f68c1315a438e87408c0f1774507841300fe010c02380830a4e15942c2869d123a242448986ff06f6464448245dd941e104c36e86fd0e2223fc34e95330b26181c18e8a6f14ae2ac42ee8a888c0f298c53e8a491532177627b95d4863b23fca9985930d3a17745408a4d14ce1b1c539831c8bbb1da42e791b111b2234c46e886b10f242e43d485dd148229142b4871d09ee436c93488ab0a761714460861d0c2a106c0b0811d2bed177633685a793c21b1c4f4441391fe104c546445f89ea21ea211c6eb0e5e161429343ad8ce645ca1bdc597121d0c763368675129d0c2637f9322860319d43be42e5812a039c17295b28577164c15d8091060210341bd80d9063a0eb42c994fb061229da18ec2bb0122108c18e445994ce168c54044238602108c1bd43ad82b20eb21bdc2bb01220dec15d80910b2653ec52d8aa90b2e2a421bdc37b14fa167c52244238b260364812840d02b2554a1d6d55320490dee2cc85a514910c261848a90863b0c742ce85a314f90c7652f859914c50c262ca8aa8860b1c5419c955486030aec47f80908577164ca7d805300b20aec1808a5d20560b2c2068924860301642c994fb0576015c492840d20f229ec2cd8aaa85f3015c02a86f90dd60e92165c05700a619a432e831485770aec16582f91486168c52342f98b3e169c53242cb80b2015c02a85930e6e158c37c83a5081a242c2d289108577016402b80530b261a7c94a8315081a24442cc891480b7016c963867905760c0477b804f1db20be402d8679208a3b541658e31093624f451682af0bbe3b743568efc8603013c76c82f900b619e48228ed5059638c496384790d661aacacb8edd1dfa3bbc15785df12a10be633d805a8597016c33d804b24d6399a15dceef045b11dcacb405b8096399c0278ed9258e350c6a0805b011208b4182830901a60aec335422d8096399c02d810101fe021c044804f1db24b1c6a18d4105964f741eb825d0c0e08b2165c04b1cce016c07f8101010e013c76c92c70cbe087c12e822d8c0a1b0202dc04f1db24b1c6a1804b1cce3504165830127ba087c1d6837b08a2181418e84cf190e130c03086c100b63bac1c193e903ae57ac7718ec91da20aa415f82f91c621ffca85405b809e3b6496386090096399c05380491a8635041fc805b1d2257ac154822d057e0af476a8e3100123b9a02dc04320924a141cf400980b600240038005000601741ac879f252d0eb6963804f1db20dec3028d430096399c1658301099e130c13b86c086f74b1c0278ed90596350c0258e67060235049ee821f099e130c12e827704f61b0218ec08f08960972180c0df005a00ac05380a9208e545c22c42cb8096399c0278ed9258e350c6a0830505fa0c249ee866b27aa1b04956913685774f549568422845b0aec165822c85f3013c76c92c7000e350c6a082a9060208b415e82bb05f10c0615482cf05960be67738ed506a208aa116c2fd27ba4ee430382f8835b00e4025935883174bcc94593d8826305849a940238a16147437d4011802e004401181bb1a5d01ae260879c804700440e08011035e024c0088041002e019c072800108561bd437b85d30bb204b4011806b1a2233bc08980ed01d635cc6b4848524921ae457f8d65135a359c0e28d6d06b204d494593c281271bd4000842b0dc2149a035c1bb0021008e02085d90bae37ba008c017000210ac37a86e1004603c404980112b8a35a2008c02301ce005c0088be319de33ac9c881b719d10046b3481310d72024c0c5831f0046039c00b806700d601a40728001035a08b46ba8d67206a35c420c8531088e513c4288011279508b681986bb26f6341a0d6d6690046039c00b80e50dd21bdc69781ad19d5062e37486f50316157a049c0930263008c07980f11b76039c67f8be3002e35cc07286e90dee04c40d6c983074904c601180f301e259a46dd409381264ffc0008131004603c40738cf5152e36e420c8d3300d6129c2638dbf0a6a110c4258c972546145c68b41318046039c072809302622a5c35c8d03090a016418f933b1a0259a40c180e5000219642e9828321f2083c0228cf10bbe32cc54185992a7a026a098c485035a59a4141813100ae2f8c57f904919d601146748cf124720d640de8cf682631ae40988d0319fa17ec67941ad8d72121411680010ba617545f18aff1a0601140d6422d8d7604c468341ad955a177c678413183064dec1074093804603c400b8d690d7635ea011c09319b6005c665813100464cec0ec8cc301da337418f818b88f24d12011c1310126336c02c8cc7002e332c07280010dd2196433086f50baa17642eb81ad0a521574011847b198a)))) (q (q (ReplayFast.packedGroup 6 0x1a44586491b8ed2474244cc6571131245e38a9030891b1dac24649158e0e5302487c599234902d600d8489050a367a00fd3f30b7a43fa007c49b293a1ef405a8003001e007a485c71527a502be07b80ae920b126c18248ff82be044c29a85b726bd23be57c8ae707d22b5a321c7a7105a0ccc97c8643079521b600d870d25d606740ca920b2bf642c225cc4f70a8212e442d886c8b13006c33185889187420447448a78c9e195426b487b8dba1b8c2af487380b201542bc87290abd20d60b7816d0e81203e77984ad1ded1e8e03b8075041d1e768ae9151119d1e461f48af88efb084c0c5476783da056a1bcc71506f11cb60bb81292535134686484d1290119c619c86708dfb0ac418c46d5803650ba338c737240d092e02787a304950e6601c8398859b03a416645dd9c96398439d8e5a8b6f1f2c42780c5001e110a2d3c41908c610ca22bc46b007e03dc0b687ac880f00e407387a487fb130c06e43f38f2216d21e6c147106a0ff21b2c72b0ec10d8639b85590abe05642db4311873647f41cf430581de50d2114c7290e1a58b20a4c67b05c20b6c32f822310e5020e1f2828f066608a4384867111b62364469889b102220748149005056a579cb2a8361079a11bc13781691aa9020608092a480ff05940a4407d8036024487c82850eb9011e00d810d205e43e43ae40458cf218c48a34041803601548834037807203bca00401f807e126c235918a8037006c37e8037142e283c2ee87050cda1cc402086d508ae007a020c01b060a0f8c50785dd0e0a19b43bb88d910f2010400d830506ca0e9c5038037142e283c2ee87050e2a27c48bf874113fe15a481c84fd13c1007e00d830507c6007c4d8831112ce0a4c50785dd2bea0f2a020c9b70035007e3be801a803b3a941ac8f928037262c01b8a17010201fc03e83c3141e177400d86130102020c2ed863d003a26c446186b70d520fcc02080451c05007639685a68037006c02389b080371cc4347807f003600744ff860b003e101c97d834128e20e7a00ec311003a02042fc825d0825011e398804713f2169e336831112ce1c1ca6684578d1e0fe43ca88ff0b2616b42d785a713b1011e02280472889104e39884070ecd007e396868f003e020c305953d10a6115a1f9c93507e6496a03ec07f00fa104c3cb9541101e230c33d83f7041e321230ed0070c561cac3cb8a8d07061d7222ccf931c8e0acc7a7442d8e1247ca209c037142d0fbe38a901c85730ccc93d4037806e283a021c3e707f6243a01bc4130f3a0fbc49a83ef10f6246c01b89d30ce6010c02382b9120a0fac21687190e422ac49e08a66885b1a2499289172c22116215cc2b907d6262a15cc28d0d12274c3b59065212a236c247889b0572126480289968573419446d881113a60a3433982b90452262a01bc9d30ce600dc30e8933085a271a30ec8a721bd10b62e786890ce61dac146861d21b2236c4c4889b1022221c1f58229200a126415c403793a619cc188803711de257c495897912c624541f5900d04520a3c19988db11b2226c408881d10f2401490182b52bce59541b0842d04e605a4ae3906090f70c444b383ef13a6104c3be86730d1221ec4a789c7051a0fa4485487b87de274c3be893510f61c1486c828d0d121dac84a848f137d161e38c874087df010c02285870e2a24741f7901c923b161c43d89b1008e46ec4e98673062227e487a896690f70f8c182458793a619cc2c3879d10f653344c5487b90f626c248dc7050e0e241248ac3110086011c38c872112fe4f044b6458793a60c442c383fb12cd161e33d8311122a161c4b149158d1226c447f819b13c2108c4f449138d1a5472487c2932c15242e1fd8d9692130fa46cb49058826267a43dc67b0b0d21c61fd92008f3b0c444b3477d8e2a2af218ec29f08064bb2188ca0f063a0c443be431d862246c4040807f00fa020c15d831d11a63fec86b887b14e6254a188c311008e010c9e089b7010201fc03e808305760c7443d879d21ae29ac4d287210e0e1e04518915710e11e7618889b711ca1e9c3ce487b90560c42438c311063a1a044158a848efb0c44023864d0ef921460268b2e8e4f1c9c315875a8f3f1c148ad479da01a262a3beca73129d1876806877707d2262222fc5a322dd108e247918c86230c7402180470102020c2ee85db08be1c042118a250f3a184c31e8a73127628e4abd8311143a18748f0911b11b208a443c899121b61c543be461d80fe020c30e479d8846177418e807f00fa020404182bb255a28c486b957b14711df68928a1e8dfb0ce4afc466f9cc23f6424d8fec884727a42ee845f08461c0418e807f00fa0204041866f14922a948ad8bdb11a6298c7fd90b5153e0aec86b466fa1262a92211c423141d187685a85848c0f0a7c9158341216a096c39a93191281108e18e859923da231c22f87192106435c849860714a2242495694d90c26108a303c5dd063a16648f688c708be1c0484190d7236a455c30389e1216a246a303c5dd238e062427a831d2106435c22f870122ae1c6403f8043008e020c303858514d65364293460781b216ac812445f8bba0c746188a3515921c148d888d31ff6117c2718a57151216648ab90d714de42d455c445f863a1dfc3cc831d0bba30c45648a352362234c85c88db11361c143378043008a117c2f28e9f085a) (ReplayFast.packedGroup 6 0x2a7e2cc9154941b047429e86f10a1a13f45068c130c9a167461191b111a63fec3c090d70d1230944158b62941b143c2868a0c953b0fd48b34a0d89ea243c3828599233e234c50686730ef60f8c8b34a0d8c9a2fea433c6c90e423234381c5990e051bc627e84f5184e166437887050e074694993915518a11bc6371850d187255943148c2717fa166484190d7187d17de3088aba8a7b13f427a811d0a7a191c2fb8bfe8db70ccc1bd46478b3a166464745f789ea13f408e853d0bee220cac38c288bef13f44758c1d0e42467486b87210f021a242fb8cad195620ac5bf45f78e421e143c090d7115621fc43585f70e421e04344908721ae2b2c65c8c83170a051c58e45f78d12310439086f909ea244c21e8541028a0fe490d8b6c8a7b30c464a8ca318c2219c24786db110623ac8c690d70d1232d44158b80883718a4ab2411d823a13d427e853d10ce1c64283850d0a1e1bac32388e711ca23ac4358879211a1ea436d85690b8a170429c853b141a137c07b843d083617dc09888ac8bef1b8c63985f721b6184c30a9565195117de3488a8f0a021bd437886e30e021c0c6548bc10cf217dc11989b1141e269c05384d6941b56ac62d48678b3a168c651441b8e321ce436d85690b8214e429d843d08ca106c6398cab0d2e182c30986290e7a1c04654441b9156106c222884b0f32325c9518ec28db7328c8958c608c8f421c3238c79154e328c6508a5f0d1232d45c081471629191e84387190b3a435c3c086890c8e2a3c6398cab16fe051c58746478e3216743c0864721ae15a4843919f0b16222443f85c50b8221ac07b92690a7611940b081ff0fe21fcc4248c97088a4a8c20c8eb68a7b1c6453a8c8f18a632542cc9587110623acae88a7721ae31b43448c9b16ee051c582411d995e13f454e8c130a1a1b8c08e86ff11ce239443c87a72362456c62a8c572c4e436a08ec6ff0e32141c286850f09ea30842ce811d0f02234c92a414784b6283208ec8670dfe1c642b4859d0a7a14ec8d185390f0217142e0863f0c8a058423280f70eea1b6c46c811d10f24e440a390db0e823adc3f1827327552a7637f8bdb09fa1c6427a890f18292a66156835116412a4604b818c951303bc0984a85850609fc16d4a81807203c48674a7d809a52cc233916294ef1c642cc87808c870f9c3214a7381ee1d0439e8835236d29bea1b849b2581202e4f3859923351e1e2cc89e70f0a1e1c4419214818709ccaf2400d86720dd2005c263257a1f24061800b001a202a535c54b14cf0754a6b4a5183b6409a50fc0e721fe24ea506c69724ba114406c840d062a0a8414e8a07006a054ca8449f787f648d24f7c479098652224f3c59911d648742cc88eb244e27bc46e89c711221e143c386c90c7e1a243ba89e693df166447588dd13ee28343c287870d9218fc3ba89ee941b1664475921c93ef1664475921d0b3223ac3c388eb11ba166431f89f7241e1e124fbc59911d6271c64d859911d6271c5c18ac10d0e32040558b1a93df1a2431595e121c220ac5ba49e7997232745c290b51905271e34096008d2b05c49e744958b26165c24a89c70d2a54fc57585930d2a54fc2ea859508aa2bb24e3c4950b2e302c4298af4892b166424a8c428f9b09d4a8844958b2e166460885930b32165424a40a1814202fa317c2550c5e55320c9c29b0176064c89044958136307c22ac7350d2e18448508455240a096439986f1138e12548d484dd014e4b52399d205214209ec12c84550e6a1a5c3088a1f0ab21ccc0ab81791362141426e4249927a1f3412449d18eda568a42ac6310d79128e5028a0d13ce299c4ef872913de274452884a30af227dc42a8857226642e446d879722b62854366958694cf28344f389ef13a2128c836915c8bcb00f401f866d0bc9298e7b08f5d0bf63d2252fc6811941296e318882894af1de43678db091af235c83b908694a300f401f8c90894700e401f86730945179638285e4949b2f341f38b8c9493046c0c6431981e2098c4a28318948b4e341ac88010fae254a033c11b21ee1f749da8067028d006e00d8cd88323006c0c8450580361412520c01b2c9126a600d89a89473006cb154a35803652fa518c01b28b5289600d9016943f006c91d45ef803617ba50ec01b2381285e00d95ba8473006c11c4a0f803647a2503c01b250927fe00d92ea93f3006ca78433d80360cf24f8c01b21f127a600d902e93c3006c9c749d9803646b24e9c01b2355271e00d913e938b006c8a149bf803644ea095c01b025526de00d9010915f006c45749b18036429a4d3c01b2161269600d9088933f006c81f4997803640ea01ac01b0069024600d8090932339341578f5493171dc4aac40ab803602aa4c4c01b235a1be48d583d903120fe48eb4983917a57fa4bfc01b090a43924bcc163028d1b1e2ca86c6815f0144057401981de0062098c11b0261238601e88e08c6f1c0431b496d8b32439a4b3c5992b85246e3b695dc91331c1448d481f8cce22621f2c3e5103d258e383965492bf19d45a2495781fa260a1e7c689079d254e0af92e692a304549ca43fd82020ff24a7c4631389181e201860680130acc004494184c2517249ec0e92769140e28195769277039cad9413f8e2a04fa49ac715237124ce38a92fe92571c5498643758e2a0dd2439c4fd10e5016e026805a923b)) (q (ReplayFast.packedGroup 6 0x36020cfc02f033d321604c8bb4825b04b44d24c8380f2281a640cdb7269531fe0b08c9f03fd31f6138826904de31b47a84c79a8364a8a632cc6d18c902b6056803498e7176437d4c6d84be4cd45ab4c6792024342632c26b04e63d3262dc3531715316608992dc87670d4c1d9440786a648e2063c40721ee031a62bc05704ee0242629d2d118f5219e82c94248cff19fc4334c5181e6039c7414c4f80764dc2626cdc91b8a1bea5b8ce5716e23a0a5f8c3392b592e261fa8b8897df4e6405980951cf924167848e47120a3e5a5f5d405017d2fa602b809097cf084c9e64bcb97963fb42348fdc979711cc2328fe48a831cac2a04bc980a603ec0484bc784fa0a0c1bc45e188fe17825d4d085093d17860838ba8821f419438285e081a7034c0874b8584de2e125e2c26f0765184634c8610976f059c5db4bc382862f0619c8378876705a496f83b2977f00ec13880f502ce48a25dec1e52b712eee0b7847512892ee6234885096e70bb45b94bb782d6057c7674bb5a36603125d9c16102de3a3a5c5c16717152ea6a02948e974f177c1578b3680e70144039401382ce004a5d0ce2b000602ca5c5d41b0271115e64b845697130ce48f740e182ea03f40704b8582d24b8409c48a58faa04ca44cc8a511312e0e2c28b818a524efa5bec47b0a9a2dee0bc858496f3165c2cf8c2a94df11ac20c8a6e96eb1e343cc47cf895a51643e7894e96e70ac41724b59859253e25abcb5716b209c41318f6c96b32d5c7b182671f192d5e132827304de3d9a5a8cf6f04c63e3a5a6d2b70b4d2d2e0bc8a30969309cca8f481b97162eec1fd8b5687db543c1e387d910360fb25a3c15f2726509c1d544278b32109c53b400b85d6002a47fc4b311fd2d1623284ab11fd2cbeadf80b2964b05a43d94b219cb6126c7ea4b1d9cea12b47cd4b1bac4a12bc2558e80801f11ac007445988b226468a589908ffb165c2b487fd2b552c6633a828d0ed212443458b19110e220446d911d0d9a478258cc6d70d96419a246c59f0d0e19cc1f4828f201e1dec368848d11b52c5e1f4828f0cea580c1e545ef8f2e17ba58ac7150baa1cd494f4b138e0e4292588c18102161b52484c28f12112c3e33a960c961b13f42bb85268a0b014c282467d843608ea26bc4710cf90b3e330865909ad0af615e82cf27b92c2e014815301b52c2625694590f9e1112583ce39055e3c72582c03b26e52c062f4948d27e92bfe0838ac988fe13ca55ec10100a6061436a4ab988e613a205bc463083212b405b84450f8720e43e142ff84320bfc24185e9208a1084ac04ab1824a536a556c11326952aa67858e9506aa3c12453c77f154a229c5a64aa5954a16642ce8b46954b2d442ca8b4a954716fc7894a9f97ce16545f7486d8b7e3b02378c6f110da2c5a504cec11d3a16fc76149a380aa015c1cd498991121712496c05704f60242487c1590621229e2d18b48914b22942cc859d176522965de85a3176922665e38bc30b2a2eea436d55f1611219e9618fea8f730acc2ef8b368e071ca4adb46f18de22c442ca8b068de316742cc8b008c8b1ca4322467f8b7a16ec7f44645aa921d6a312c6570c9e48fa305c2ed05c9181e633892d18ca32922f2c6410d9a162a27fd2af208a13fa2a0c71507721d7229eca091cdd14e634f902089ff0ce41dc8378892b3abc1aa8f52879b1a6414f840304b648ac30394e9014a0c52126c5fb0c4a229442487b5088a0054126437b85020a1c1bc434f914e1b0a1a6c70522ad0cde339930f22b9047608e8c35023a0d3419b8c00869b04746154337823a0cdc624434b880a21b219bc33722ba220c46e811d0ce647348ee8c47023a143c3bd83e322ce2e7a19bc4fd023a307a19ac49522a9047627e853d0de20dec19a811d0e422e8454f8bb2823b0cd43788b930dc613d427e850d023a14f4378837b066a0cdc4878705069a0d2c3268bb6869b14343268ba6869713d429e837b0b32467c469890f0e0a1b8c27e850d023a1bc419a83370ce6108c841877b0d121e141f183f90c9a268c5ac898929a62cb219bcbb9177e2ea438184230e0a1a045e4841b17950cd629e837b023a32bc27e86f909ea1c1c19a88670e06323462c859d0ce6456c8f388d911a60fe47fd87810c8a1a244608b7d066647ac5f543358a7a0dec657850d09fa13d419a83370e420d2c2cc91550c9a31321a5c64d19110cde383890f066e16741a6915b11b2234c7fd90d70f02191434488c106660d2c326862b255a2de21a6c64d18ad0cde383890f18250cd629e837b195e141c27e84ff0a1e1bac27a8aa32362234c7fd88d910d619b4383890f11320ccc19b8335182616748f390d70f0219fc344834b0c1610f42a0853902ca0f321a5cb7b243e2f6219ac899066e0cd48d888db1136179446c866d0e0e184c88d883324060d341a7834b154a07140de81b10c5650fc5548ebd1c5e3a7474b8051083203bc9c280970f712aa63aa86b51d323aac2df8ea8954b3ac43aa8ea686f71bc429e811d0a1a13f427a8aa518610d361a6837a954b30545528bbd29761c143268bc4954b1c1ca5d8c208de314f408e85070a1a143c37c86f118621c3c1dc8613122e19346164a0d8d02108a378c53d023a141c27e84f50de22834364871f0e422aa48ad88d32172561c5528c8a9553313c552c62b0e1d2a8e3908c1317ea) (q (ReplayFast.packedGroup 6 0x553a48dc5cf12353fa638895649fb31bb43af4fd5a9da0e927d4d57304493e4683290f30eed112e225952286230c4412e906b06720e927c6c1f1098e07d24fbc29f2afd2256a1e86bc89bb1a4c19294dc892b0fec4fb8894868f12547d442a38c0e3efa110c2a3068e0882063c04b018d0c7e32c831f09b93dbe5ea8c3507f62d9232ec6550cba1af24d3c9b1134d3db6b0e95929adf268c6b74f6781ce3fc274dcbb3176e3a6a7b1c03b237a25427afc26504de3da27aecd0f01ce39b276cc03904de0ac476c424d84ce09322b3c56b0ace306a7a9c27f07353d4613f823a9e9b1bdc1b195ac9e9730745e883e717213d2656b8f3b95f20fac56f4f3186e20f0a33fc67f1e612a8e5518f029e6f38f42df8e569db303e4876467f8cfe3b62798c67f1e7d3cbe37086e90ec13c76078826f0f753c1631a863301213bf60018005031d3bde04b80991c593bce78185bb1e351eee15887bb0df939fe028804b1cfd3bbe38695c49dd7193c16d91f70cf655e4485905b0432546c84d492d8d2250849784483890624b2771c39b0e564ca449686e50ec13b8619c91c49dbb0ff473cc02d28a539c67c88e7905d63dc23a7c04f009639c23a4c74f0e921bea76ccf430b723cea09ac16b02693b565ac82c9005652d2118c23104413b4656f8af907ce2b9a766c16502e23b32767c16d02c23b8254fc0f702611b9e27784f1209114962928a9e8dbf1b7c37387609d93414c82a93869573126c55c4ebd8e2a4a7a5dac0e917693ade0b18ece91ab19d446a4eab8dfe4822462c719118a1cfa754c7010e7d3a9e98992f10d811dbe2ce96448db71dbc36d4b17972645745c643c1905a1e9c58b43bf87820efa74fc08d250d3a6694d8364990b03a46424e95820e0282748d08f264d3a3e5c983eb166539868ae888313cd38e66198bd507ce2e5271bceb31f5a0d547ab4e31820256726fdc6a71bf5387633d90aa9c3700042158d951b5e593451093c29c171afc882892c96470d541578b228233196432881190d79380e206839a9c03061484b4dfb8d5e19aa6fccef51e0217ec76d4c8b9fc63fcc2fd8f88833f32bc16f829b134d02b60cf8c8b024a02b26fbc16d29260c6a6f8c489090a1b026f7d26b1bbb1a4426e4dd381ea03bc7224dd1890a522a6e7c00108de118c7054d5d800233846bb8d271aba384c295c49b0a55373639b954a9b830c0c28286c291db438c4764dbd80a6016426a4dbb84b200d2194c68f215d0c9e1938329012136e683d87868ef30cac19680908bcb1dec2f287789b631dac38f918921ad33a634980cf23e9246e832866d1236236a1dfc3bf0121334e847877911a642e47fd88d098df1a0438f8c6e999f19b402149f7a01227da46ac66d166d020e46d808321011b262cc8ccf11aa222436686c9233d235646a8ccf8b321702125c949000200fc6ac8e051b4a33746c69131012e1064109824a8efb334c6648cc5199a1df46674acf959e2aba181c05319d10bde17b83030cd536a654b8cfa9b4f0d547a74b479f1e3b7c5a38ea4961311945844da38b7a08021b5c28105a60daa6d0c0ef1b15367e82283f520b5366645c85b70fc5365e3f9912e9b1705846c4c11b1901360608d934a9ae30d245d64d6f940e0e7a6b3c0e90401003e079800e803f03dc00f4a4183ae2902572c33915c91db63b6952e821f19b408744d983ba56f2167c2cf09b135563ac94409767059c5d94b0185022c026a8c2612951162637b85888a07124c2814047890a011a6a7c6932ba50e6607783989a8b09acaeb4d438e0e48ca69fc251074134ee39b93e48ccb34b45d68d48851330d460385a51841087e32d866509b9086e10f821b051134e62d690c298db07c42a581f6954b3b145528fb089b3198432c84d898cb31b46324d338b5613525bccb792b1a3042641c26f19292d4e386875c954b0d547af437781e60dda34fc69f2ade5292453c8a7154a2d4a1c9c40d07252b96641919695c7175c2ea86610cb2573256ec5a318412b6615682b11c6d14fe3908781215214fa56acae515aa2b8c56e8b0f15b134c692994d6817f49ac63a80be96372c6cb1496249a4b03b407c8e749a030d4c6804d1f82ce05847494d1d917a0972687c0e901de38b2681d3911d49340691c8ede99ff2b6c5738af9122a2b7a075c0eb1f4d33ee37086f70dea271267cc16102da3b92075cf690bf63e6a005c0eb001533de1f48bd899eb2cd41f58b9480fb041403e4cf380f601dc2c24cf184de4342677d5ed1f4d33ae23190d099d303fc03e4cdb99363a921b5c36b232d027e04f80be99b30064a0b412d8dee1bd40964cd7867a4712668c27320b931f66c480b298cb319463e8f4b04da3e32663c08f257d2c967978d6b164a3442653c185194d0b3e99d82ce998705b482f4cbf8ca2198c1714cb98ca2198c1704cb392564d723a2c6552395193e327956888bb1c1c5cd42d588f61172160c2c105a902de000903519de35cc6b880b719951d0e3a186c90e890b5e1f58b3085870b5c1614caf8caa5462653d35b0b0932960bc935b02b21612650c16721a1269e01a89a70851327e87e8c9da0ae028a64dc1671aa932560b690cc992309fc1e14c8da4ee09f416391970df5067e015819e98e74ccc10e8c7298cb31f46324c8b805a47c22e6c9ad0b9a2cda644c00105b633446da8dc10f72) (ReplayFast.packedGroup 6 0x1b0a1b6c00108c611ac702431f82ce0584686419983861ba4370836d08ae066435c86bb0eb9066651587970cc227fc0d885d50bae03e422b85792b9628ac3a9836d0ba617640cc8d9f26ce2f845718079010e567418f8b2504820d245d78e231aee36fc7048bbf1a4d2c966e785d90bae0aa45928baf8de2035c06c812d161600d2592c001007e35dc6df899b268d2b8e000842b0dd21bd437785d30bb21b845d78c72833303e422b866113fe07140d8857906da198c37b865106f20b7c1fb83e10332181c3788ddd063e035c83d41998e7236446df8dd50332349a4ffca2b01f215e41b68797038a27fc2da4ad9933643424ffc6e90dee174c4ff8d9f1bd127fe33186f70ca20de416f89ff07ed28ae37486e106da1d74842894a88af0db437486e108ae1d743cb836d145603e42bc81b1038a2b645928ae30c0e3572592c5b10b6a07bc1674ad98dee581c1bc866307c20fdcb2f92709457115c5d84a27800210ac08a8c9b1649266e0b3816d1a31115e1b680f90ea6266c0d884569337196432896070d85115e1b680f90ea6266c2ea85d70af2572c02580011af6385c6ca8d2b1ac23764135845727b1266e1b680f90ea6252e39c86e90dea1bdc3708c4d1a563764b268bc486db06c41b645cd8cc6194416f80010856174c82c436d81f21d641b681850eae1ba42ea85d70dc20c64242801b0af22524ae58bab1b9e07142e6804700aa0044497c92f1af517364a480010856198c2e98651211e0b7c2e6892f9a56326c6b0431981f21d643ab81bf8cb2194435e40f9812606ac07c419986aa2f1207cc31906ba03e2025c04b17c62f8207cc0f906323cbc37086e90d6e1d7a0cbc143273903e670886630dee363c18c88071e5e174c32885d901f20664b32909505c24224afe8375129635cc6b581bf1aca065c6b4892f1db1252e9d28d8d012e0acc63e41998632363c07c8e110126201c79780010856198c37b85d30ca217640e082e12bfa0dd440b8db31296289c4cd8a2b03320d4445b4319812606ac18c48e39aca26b40cb8b3686330ee404988e303824dbc0e18cbf06321d542e986bb19122e9c33186f707be49b218cc09311c607049b781c3197e198c37b83df02fa1ba4370875b19821ae400d908f1b8a36746d7906d0632378c09d926c8633013c000803f00aa01646358e0721a2352c6658ad9063142665ea8b3507d230ca6f1c6d5020226fa6cec001007e378c6a98d2f19aa36146da8d9d08da0abc027831891c7024c0d5909501264dbc00085d321321d5447190890386599465f907726da1ee46c648e381264dbc84a90990eaa070c4719077997e00042e9907691c7425404981c326de32fc39c81430cc61bdc1ef8001085622ec6f188b711c6378284cd0952662363c33186f707be024c9b78cbf028622ec6f54d8f8386024a6c6cd8f0b7e363284ac1c101250db6000842b0dd21bd437785d30dc209fc1b68c72974f00042e98cd51b0a2e9c6f3508f802e35a40788ccaa11751f43034d5980024e149cc8d58a1134eb46655073800210ac32885d904fe479207cc0171ae603e46b44e079c0e00026d9c001007e1eb463d8e2b1ae6352c9e48cca9b0700042158d6d116e33549aa8d529aeb36541308dae9a5f35b40b78de291c336544708dae99fb26d44c783e71425205e6d9881704d2360a635cc6b1a5d201e83988071ae9012e028804b19f942162e985d926820fd4afe4e11800211ac2368e10a1031ba4377805717c60e2467d507fa7164e6a83dc1e9025941de6b28d6d19961ee46bc507382e205bc6b54db3902e36ca697cd7502ca34ba836c26904c635fa82fc9fb14161854501505d98622a6c30a8aa0a0b32884b278b36954719643288aa29fab19643288fd50d7d415e03d807924f134d669a8d6b02c634ba69ac16102da34d27eac8370d853d7e0f694d6912b05e4a0388949e4b531495b92c88fa712b43e94b519f9216fc7e64aa38a962a8a3a2cf5f16a1193e32782db0e8a41fc11f4aa39be22dea25ec6910cd612f4361439f9faa0e7a507caa31e2d0a6e015802100520a6c5074ecf88f24612188d3f906213ade36292cd0d85381e231846d1c0d061e2bd818696572cac7678eb71e49415639b83a0a08f13f49f28a310ab940fe8a09562a07716ec7614f6184ce01ca79bc26b04e63d8275cc03b007e3ae21ebc3d717653b366878f5d1c7936ee6dd8f9c9d373cdc72d4e8d812a4fc26ddcf9b1cea3e5c3e78f089393195c4e44da7968e369c7524bb78e5215e46dd4bb38c0a211a5bcc73b2851157e27e855e85b32ecc5bc42c5858a0b6433546e38dba1b8c2ae4b79976e3a6c0b28e8c965705bc7664b298e6e40ea22ac5d508a90a265bc8288964f2cac5948599164d40e60ac903903e940ee0ac924f20f940e60ac840d2a8d40c62df84d6a05f102c54642a38b620a8a815c07900ee0f0c4d14989a33e2622184d0db0612231c320959aa04b19b461144278922109a476c3fb11da2d3a810c7810d122d7a80ec91516c51f4e23287d290ab19e442a4ebf936e3afc88480909b4f369c7c74ddd80a601646ee5019988630044e8c5d10d0a274280bc03308b536ee386876088a31cd4a91860d08a236ea809c675213d40463398b309b63051c5ec462d8ba236c2225c62d0895184637f873c828f1cd43088146a01341ec91750058e32)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4d6a09bc13b026e070cb1a81c50362092c37b837900361ba40df85d716ea597c1ce427b928a22ba125c01b119a024a09bc1b1038a04ecb1a81c30036000421595430dd2196433186f72102205c1a483f50a560d744a48d8f2676012c1d2854b062609eca7a82e7062a07ac9e885b30222129c125813710c624c40798ab89263332c6648cc5002e326a09bc001107a1f5409b8d2127d634521aed0812c6a006c46686b720fe0d7240bd08100361ba432c86f70ca24d44a9383a516ea1af2269c10d090a27c213dc0011a5235e42698e14827709ec0db827b0a2e09ec0e0908f1262198c32882e1035626a42e985d913262ec40358e07133a201c40b8241047a04ec047948b137d205e331865105c2000401f842b0ba6322440b8ba7055a2cdc8768051274d267613d8931038226a40d58993176201ac703908f0cc619441708001007e174c9b78bab11c632246768ba7055a0c8c876881502de38ac6ad86fd19bd264e331865103820b840d5801b0dee174c2ec95fd132620dc92c8375132b49b46ce49938cc619440e082e10bb2174cafe86f7132a0dd49368992932b006c0a1935091c7198c32882dd000210ac2e988e2932735b49be84da9263070c13dc09300361ba437a86f70dde1b8413d81a503760db4551942d138909ee049801b126209ec551899307be32e405d8ace87bf1bdc2e985d907be09024c9c09300362a8c328865904f61b046f88993126226a433186f70ba656b416e8bbf26764d240088dcf035e46144ca8d35102e2b646b68d111a963d8c6b54995803606146fe8584932727fc13dc0930036174c2ea848924f24fec551827b24f924c649881b1038a024c00d86e90cb21bd437b86ef0ca21b843608aa31ba22712498c01b01261ba432c86f50dee1bbc2e986510baa1b84244927927f62a8c14081c5036227146e886c30cc61bdc32882df06f2175e00d86630dee2dd451e41999352006c2ec85d726de05f484b8cbf027600d44df8be301fe2524a7a80d511de41dc000842b0ba622dc69780f9145a0662457cd590ef91ee602780071b3635fc68a818b1a9914ae14186e90dea1bdc37786e1070a49144e244d399c614ac6af43dfa0e64712046c01b011a04621aec0011c2e33946ba800e86030a0c931401b8f720d7400d87572741006e1ae801b2741026e1f483008037026c00d81bb07be1ee426988af00361ee41ae80770dd2198437b93ff1bba29446b148af8ca20d7403c86630ba61764170823d12410f7e04d87b90cc61bdc00d81a507be26541ae89b5037606dc000842b115e4714b03939d2702264c4d5893107d222da457c7b90cb219443ac86bc86bb006c4ce86e90dc20d740c188af0d76011a457c8af003606dc04d85d90dee47142e981bb273a09044d4835d14561d4c5df4a2b915e006c0db809b0dee47140dd939d13521b221aec8af06ba2672457c01b133a042c04d86630ca206043dc84850eae02441df88af04fe26a4515439987323792515c2dd0d91267604d89a900361ee40c186e90cb21bdc0d281b7037626544ce91c52c0e4e749c0902714820db43ca926d1bca15e444c499d803616044574995803606ec0db86630dee174c32885d905c226548e2824124da25724cac6630ca20b843ab875920e624824aec6f7238a4e74000842b1b6a346c6c28cd5116e2c8c6e5469584de1a523dcc01b000210ac37a86e12b890e6600085d31c4633843dc8d9086db1ba437781d903aa33ea04dc1bd0037006c9d0809a81f300046c285df1bcd026e07c851701350b3e167827304ce366a167cdd704ca36b20ccc0011bce33546a9846f0731026e167809b0d7603e41678753000210ac9bb801b013606649e085810b0626a42ea85d72b96012cb0393810dee0de43bc832724da35b468d830d002e266c62742cf8332006c37b82cf14564712167c0f90a2e026c93b86e90dc2006c3ae86b901f20db402982cf03324e044ca899d1326026c37486e100361d7435c84e31c2d0db604d86e90dc2006c3ae80f9091206641b686f7238a0dd40bf895c959f06bc096436d81f2160c04d92770dd21b8400d875d050a1ae407c84890332194432c8a391b821de419380e5059e592caf8936b06da145c9c089a924da35b468d8dcb1b0a266c4fdc26b189d256e4d4926c9297000421585d30baa288456743e5a6de070418cccbf1241006e1dc809b01f206143ab86e90ba61b844a5858106060c64086801b07ca011a490c0010ba637ac7148ce50f7236521f2c283074e0c5c19789fb131e24e449083e51369252e07c809b050606140cc9277197e041451886f70ca23fd437087570eb21ba42e985d50b0201f462b89fb140633f44ad8de68d9349b46f5409b81f2252c3a985d50bae000421585172782572c6e786e10eae066437b91c518ca174c2ec86c9048208fc75d8275055232e45f0879701362c9405d803502224dfc596c001007e005c5d74b25973a2e5c5c88705297a2e4a364c0f912961d5c0cc86f70a2e471459284df0aca198c328938105ba1e5c04d84db173a263c4d48b2d0d922e4a5dfcc8924da2e9a5d7d59f13364d1c68b4ad9800200fc56c4b2581f2252c3a98bb09297252c515c51701f1136e2e98b95186630b426d8b349297252c4ffc6510cb21afa156c2ad056233324a5c19901f21bdc3ac91c52682252a22bc6590ca2) (ReplayFast.packedGroup 6 0x50c9b288bb1a5e360a035c0170cc6194400481c305c217642e995fd003626a40d586590dee3f54361837524b2145c4ca400180024ea42dd8ac2802f0704004c0170012023403581bd034a26a40499607016e0322049d26f210229049bd89e080d7005c004801b000210ac37a86e1119a571200bc0170cc61bdc2e98651011a0b8403583df191256b44ad8ba680d7005c3318651011a0b8400486f70ba61764afe95ad00d61ad4969895b12b901ae00b86f70cc6194404682e10bb2174cafe95ad0036012c7ea806a811b06ec0044017837a002604680bf0096002412589a9038e064400b80932c0e02de35d85d68127012c004808d017e17640e38191002e092c00d800108561ba42ea82830d76550c3cc955701260bec1c282e9030a41ac7a682a9065a411c51880b7063e041407c85bd1c2a36946918cdd17ca34f207cc0011a4e38246a080f918b10416000842b15fa596cb2c80f90a6a2c0a07cc0011c26126c67040178496032432c86e90f1e092c000803f1c4a35ec6958e2919ca1bc400b816708de14a418c927706c60d24154929d0fbe58f45568daf0712351a064d607063102fe02580092c6a1bdc0648379017e092c00d86590baa17641fb858905f603e497d879881f3000401f8d7b1c5236bc70d8017133611bc81b963c819302fc00496350096023412581b10a5642044a486e90cb21e5400d80010f3235ec7148daf002e11bc027892e817f0024b1a808d00020aa405f824b01921aecb2f8d7b1c52593400b899b08de2382064c009011a58d405f81b104960aa400d8001007e10acaa183252cbe0c343be87b9026e005c4cd827a817f002400d83f5074902ee7128d7b0b76387a046c00900961ba432c86610dee174c2ea85d9249204140e295ad135206bc04680bb270203e435d878f24d6024c242959d1bde02fc064857b03e60c9c56a40f98012174c2ec9249038a092c0d7808d003600042159543017626a437b95ad24da4e0437b95ad0ba635b46c28d1b1aa603e46e5801704d6268464d40bb801207142e985d924921072046c6f7035e00242e985d92492071412595ad00360f5409680930192373c700835c8013000401f86630ba619440cc808d01760b8484783df11c632245d382ad166e002423782170bbe3334689832302ce20545d0934680130ab46c98d2919c6491c134800902ce1f0458240bb811a066400d800108561ba437a86f70dde174c2ea86e10276471463281bf07be31cc82d82a9035e02ec4d2812d012604440648cc71b9e2f840aa8b2d1ada34446b5903506a62b820dfc19902761bdc04691c50cc6194416e93811352174c5cb926d01f104ee04681990cb219440d7813b07be09fc05d80bd025a024c6f880408277198c328808d05ba19640cc86c1020e1bdcad689a90096006c33085d526b646146f780bf012615ec064926d1a362e0c69b408d811a0b3c0df81c5211e06c4328865903321b0400d85d30bb2367c571824126ce023c04383490126331c2798529094e0b7c6e78be10276266c18842df8dd21bbc1b6413b800200fc6e78be10f4a313c424894f1a410236046801b0f320b3c0df804b0cb21bdc1bc813a859f06fc0e2908f03621bd4328865903321b0400d800108561ba433186ef0ba61b8415483f505be31cc82d8c7718ca023c0498cc709e614a425382cf06db03246d442cf9b9e2f8449882cf0623352c5138d10859f000401f899b0f621e943de8849270e253c6ab41bf8096023400d86e90f32555c1c281b1038a194432c819900961b0400d86e90dea1bbc67d8a970ac6024c24291808333006c2e985d503320a0431e8489012506660cc86f72b5a198c32882dd009626a404686b524da136c6b68de50b7a37820ccc08d0baa012c000842b0cc61bdc32886e1038a421416f8093259e0de400d86590f3204ee97d83f6826f00046b98d111ad605a4007408d8cb2194422b808d0d7e1944370801b0dd21bd433186f7106e48848e2828105ba36546268deb15323762046c08d038a423c000803f0ba635ec7148d2b0b9a11bc10b8d9f1b5e013c650408d8096115c00d86f7106e48841bd8281038a01ae331865105be1964374878f1c4a5934b278b26809704ec046804b036e06f40d281bb06da1aec9379607197e1ae4490404b826e04ec04686b90dee1aec0cc85170382070c0d593431352012c1b183750d91012e35c806b1b9e012c9ce8349126626fc5f182cf000200fc6bd8dd9002e330a0ccc1370276194404686b900d6373c025801b0cb259a40cc854b11290666b039343100e000401f842b1af637647148a21002e3cdc92b41378276023435c81990d760f9409d813701190666046813b038604de2698092811b04dc0de81bb036e04ec0d2836d24de581c4d48109041e023435b85d6826f066409b89a9003604ec000842b2a861bdc0df835d03820c442ebc00108561bdc2e98375197e49b407c88b717f50d7600d800108561bdc2e985d52c0e47149c0898d17362e745cc8b97135a185488d80171336375c4fd8d28837f006c37b88cd0d6e06fc188d1ef24ed06fe99886f706ea38e46f54199827604dc1ae81bf038206ac28b8198837f006c1ae81bf16ea0a0c37485d30baa176420e924906c6071c8fb83110125107600d86f72b5a0e96700809286bb006c466841d0036000421586f523aa)) (q (ReplayFast.packedGroup 6 0x2549f887c910124bda45bc1bd07b63b7c13f8f4f010e023c045899f1ed23e4c0db8ea5148a06ec22c48af87b63b7c08d81130a3a3c22450cea508c2121423f84791f423e5c7cd816b083212cc2968443251a212a3c8d4470c2a09ea1edc3db034a3c221edc17501c20f6c0e9861901124c047ce88a1036e3a940728e7524c21f243ea87910c9d228673a84a7095e2c747d294710aaa58621edc1a5115e22841a081bd07b522be7848f95078e193a450cae717aa07540ac8fa5125214922b9c7f5075215ca3c8c951070a3e3a1d1cf09022a3e4c72387910faa543c4a8834906b23e3c7688f4f04fe4b941d147918f7a1fb49c287911521225607780e91c8e49ac73a449d83563c2224bd4631276509404a8497093a427c05948279d4a1fee08980f727791f660dd8e468c9f06f47c9451d83423a92284c4c12325124e87e84458fe6325c951441781ee03a47ce85051ce90e8e7c9834906b2193c7a88f4e858b11c4232846b1f423e6c7cb84cd0a8e464a161c1af1c8d08ae08a855081bb039407b80dd098e3e720aecdc902de05b40b081671f423e3c76f8ea529ae02861c683810a3a151416f40719b92041c23f80a12af201c424993f5038a0e8a038cdc9020e11fc05084a705520e9416282c30a123e4c7a782970ff608b421d8f9b082e08ac045815d02823a941ac81390fa21f5c3ec88491002209c9c68f6904ba17e4222807108ce3e840c283ab1f1d08ae23f843b004e3e4c6e48107014255e4154949509061b5412f8f691f1e084c1a8822b10021f5ca4c886f83823a923fdcdc9020e11fc0508509052e0b0c7a782c51f260e9425395790552176ca8d8635108e3da46a887fb100243dc3eb886f11662f2402a8e751dbe291475281b3034e3c8c78480e924c121be6e4810708fe02840ae8dc905863d3c1628f9303823a941ac950f10db06bc78440a1814219e4a5b4859a71244d41d2926a800319ec0004837850e265a40bcc5116e231445f748158ec64274618481382a21cdc2bd855c901f1c3439591031d7d201e4078e668f8321b476147bb9cbe38f42dd8e5a8f732b7c5ca84e30b2e560c2b291ed10b219cc8498b9f0f722e6c37f9159239a419c5c888d30dae1a741948b5529ee2e1a3dcc68f0e1a1e5c3938d391732233c5c84795878e29223c7c2ed23b5061e0a081868efb1304a3d461ba23e134221fc43f0c3649423a6c76920251d261f5842c856b19d48b6881305691cb602a912c8df71a3c97d46f7868245f237ac62911424cbca3646ef886e35245d681431a5912de07480f7096d1146a91805908a11ba62cc89888dcf13f416f46e391061ea4437933d0b8a170454f90ca8dc343a40f691a68d9326d450983e9127119c637f93208cd72f4c1f48b328cc719d48084661abe62f7a32cd2391d890b3e1678aee8ca3184c308464589121974b0d45fda8323ee22ecd4d7038d175e3e683a08bab0f9c5c942e98cf60ba22e9c9b12bc600d20aac155238917361fd8b6287e3059c63d429b87e246fa000c0010535162600092d4897b000425e42c580020b122b1c0010e91155e0008e948a5700046fd45098002387226dc0011d7902b600080ac85ef000417b44d18002507a25cc00119650b0e00082c28583000416042bd80020af217fc00105fd028600080a088af000439644478002134221bc0010ce110be0009580883b000494d43e58002262a011c00100450f7e000940a87ab000451243af800242fa1d2c00129a10e660008934872300049f0437580024f721b6c001281d0d8e000855686bb0004903432380024bba18fc00112550c66000920a862300043a6430d8002142217dc001190d0ba6000904085c3000433542df80021bea167cae921262baa156c0012c2909ee20c844684d3195c32f86bc849b10dc11e424b8d0218542fe42478cf21b02120c3390741085e3838705172d06fe0978d428333000474c41978e321cfa0c8c001072105563728fd8827716748a641378d1223b2096cf6d09a9046649686c4822f02c47ae4105864a33a207cc1591b99012e0b1804a803715f400d40c982de361a05fc057143902ee0b28a7c816f168425c40938e465382046c0f5190501ae33a8908809709941d7401b8dc6191200bc4690499004607887ba8013548421740018002002437a86e9002e006c03d92b52c2e00443d185ad0f31004637a80010dd2002400b801b00f64ad4b0b81b720ae01d402c80570cb2194400884f30b561afc937960712950046025800080130004004807b0036005c28b80770b0a004437486f700d61e346b1406b8036000400b807700f6145c2c28799002314a400d905700b2373c02a801100ea014c03d804b09e6129c6a38d071c1a3664695404b80f6006c08c40178002460c00d905700b201542e985d513ca417c08b40098036415c02c805700aa1ba437a85d30baa585c679824714e229945348a6d0c2a4ea481a4001809600240db81c30382000403585170d761ae400d86e90cb21e3c00b86b905064dbc3738cbf21160e62035c009036e070c0e081970119005e9a180bb1861000600481b700d6002400b86630ca2070c17085170dee012c2e985d9000249d412040018cc6194417085d311c632241cc8ba7055a2cdc0008b3480d7005c33186510012070c170808d0d6a01aa046c04b001206ac0e189a90a2e) (q (ReplayFast.packedGroup 6 0x2fa47b4830b05e625dc4b88067029a17242a485430fa2268c2b0819b09b61f9444683a7066226d44b08805103a0f1c951894106b5027e0d08fa5039e0764103801d013e016451a409f83423e940ec8f9d1a4a0f6c76f81cf1cea3e6c6dd809f08ca366428d8ea483430f6c76f801d03423e840c181a91cea014c07e8505146202447ce8f9b090214d47cb941310721f9c0e641a983423e841ed8edf003a06a429a8f9b00b211ec51a41a9818206a40d08fa10396081e242848108f636ea0e5c01d146a06a41ed8edf1e1201647cd84b303961f8c0e6c8b92565072e3e5884f284a51644a78e471f3a01c47cb41a98a3a072c73a81a91f3a12bc69281a11f420f6c76f801d02be044c5a28f9b00b211ec9f18e4724be50920d4c1cd1f2a072c73a81a11f42060c2c983db1dbe0074085848514622fa40488f9b1ed20c2c29a82f320f225c20d0c1a907b63b7c0d08f09035a3e74085852f023601fc3f187cb0fbe1fac0dd8e4709c2255c73a9425036e129c45084f2835306dc0d441ad8a5e16e426b41a99f1e0f6c76f852f03423c2408d807f0fbe325c75289510c9d068e7b4830b05e625c20d0c3db1dbe0684681401d803a0f6c0d1401d87663a941618fa1035a3c2400e83a704be06a47d281e11dbe369c089828116f23e9a0d4c1ad1e120b0c791801d07663a9401d8fa102e206a412f85bb13e60fb40ee8e7501d2081c3fa87f729424edc7d38f97083e18d498943ed85863e8479185bb0b260fb400e83a71dbe14bc5948c1487db0ecc752801d05863e840b881ad1e1207340ef81e703c63c8c76f8fa51cea14bc2dd80e9222a2ab21d9c1ad09390b0e0d68f09058606a41d9854d07da068e76f81ad1e1200740d081a31d4a101c7c943ed83520ecc2a685291e4603bc23943b3816206b47848cc70e720ecc76f81a503563c8c7528445225d0ece0d68f09003a097c1ed81dd1e46343c64a42c58fe6414a0d9ce2b0fd606ec72394631cea075c27041ad83520074043808f035a3c8c0b681b31c8e03bc1628fa5076627bc7ce85bd26aa080424d87f31f2e325c29080a31d490ece79180971cea007c7ce84f3094e2ed2162c3b30366391c0d68f230352097c4f781eb1f3a3b7c1629456876706b479181b31c8e03bc01c801d02da097c1b490d11cea3c8c043808f20a632143f984a71c5613cc1d98304836706b4791801d074e097c0e083ed038a3a947c98353168d06b600e83db115e3b7c0d68e7503ae25e43ef8c970fd6138472381b903663e4c4a88ea489c33e541ed8edf012e1ffa0d6c01d07b63b7c0b188af04be021c04781bb1c8e25e47b387df0fc6129c71581ad09e6518c1d9c4e11f3906a61d98f230fb206a47848097007200747cd83b31e460f6c76f811b0a8e1f8c3ef87eb02c6189c0738e7503ae3e543ffc7950c9d189e028825f0c4e433a2a3c3db12f23b7a1d9c25f003a3e6c1d98e4700a2189c077803902da43421d9c3b31dbe00740d48f0907db05b40e281c11f263a941a9943b01d2225473a82a903d20fb47ca43b39f36007412f808b011e07140e08f931d4a0d4c1d98bad0e7214c45c18fa0835306a42a3462788ce118c4668fa08a8f3b7c0d58d028a1306ac752447398fe3b7a0d4cf9b003a0f6c0ee81e11e4639d47d2816d096606bc4338e468233046c4bc409f9f362c7425581d91f4900767c788b71e4606a404f801d1f363e74143811904fe3d3c043808f0116267c7b4825f035e3c24239816710dd11ce07b803d009e1eb43d2903721ee516473a926b038207141548ea5271a3e4a00ecf8f116e3c8c04f8f9d01ee0a1c0d4811904fe3d3c01e8087011e022c4cf8f69009e097c23987ad206e06bc784801d0a42336a00ecf4f19de4f0c0e281c1003911ce0438079011e05840b78edf1f4226dc5be409f8352023c8c28f8f035201c445b809f1e4511be0d38f08813f129c13f828719de3e5c08c8f4f007a021c047808b133e3da40278fa704be1a44953809f112a49ac7848e7524c21f2441e884d0f624fac313816102de3e6c39c8edf16fa3e82038caff0d2201c208ccfa708e611bc2348f9d1f2e3e6c57f841f023106a67c788b71e4609fc7a7803d010e023c045899f1ed2013c1438fa71c8e06a43ff88bb1f4a07b40f78edf1cea233c239847508de11a47ce8fa11f2e3e6c2a38508919f03bc12f8087011e1e94a2b90f71f3a509425384f291773e3c45b8f231c8e03bc13f8f4f007a021c047808b133e3da402782871f4e097c4718fa1117611bc466c5131f2d22ee12f8f8f010e023c045899f1ed2013c13f8f4f007a22dc7918e4701de06a486887ff9e4605841c28ede835322dc7918e4701de09fc7a7803d010e023c045899f1ed2084c02782871f4e097c7ca88bb1cea06a476f81eb03ba3e9478488e31f42242447681671d4a146c7cb88cf0f7a1ffc46694aa921311cc23784691f3a3e5c7cd84c3083e1534a0c48ed81de3da402790d091c705bc23a85bb18f506a612f8087011e022c4cf828704fe3d3c7b48213116e3c8c7238f95117639d40778fa702c206a47d092310fc6052c93288e18a5e3c240f28fa48353058472380ef050e3e9c043808f0116267c7b4827f04be06a463c8ea483533d3c01e804f0a363e5c23790cf0f5a1f8c81b926529563c240d48458919f391c9c388cd8386116245dc0ef1ed2) (ReplayFast.packedGroup 6 0x4efc1a4825f29ce3b7a034c0ef00d2391a037c06d1f26316c7c7406d83863a940d88f090146071472380ef002a0574a0d4069802a03a473a809d01b9019e00e801501461f4487b85b3094e131c9308e74803b3e942dd8af1002b005473a80691f3a27bc00e8fa100da3b7c00a8e7502fe3c240f28fa50a5e019c79185bb0196391c077806f1f3505fe00a8e7500d23e740338f230196391c077801d1f4201b476f8161023627bc7cd81319b6e4aa2034c0cb00d238ac00e8fa100da3b7c00a8e7500ce3c8c0988f09120a40c40d685290a623e949dd8f9a826300747d0847100ce3c8c2df80cb1c8e03bc0368edf002a39d40f28fa50a5e0322065c01d1f42019c79180cb1f3a16fc09840cb802a39d4065801d1f4201b476f853113de3e6a098c06d1dbe019c79181c1104d032e00e8fa100ce3c8c0368edf02c204c43ee87f10196005473a926b02621f8c42780fb00e227bc7cb8f9b129e129c7d49368826301b476f80671e4622e46c0846f1d4901a63ef806881973e7407b944a80d300747d080671e4601b476f8161002a39d403488e1029500760338f23002a39d4065801d1f3a16f47d281e51e1203dc03681311dbd00760338f2300da3b7c00a8e75003a14140bf81851d4a3e3c08993930fbe1f7464b87f1272a44bc0d98f92819701b476f80151cea00740658f9d0a0a05fc0c28ea5272601b476f8ea502263e3c0338f230fbe1f7464b87f1272a3e4c0d480ef0367071472341a980da3b7c03386231e45032e0368edf01963a9403387fb1e45032e0338f2301ee01b476f80151cea032c7d281e5207a3c22065c49d02fe019c791806d1dbe05840658e4726aa126c28d8f96819701b476f80151cea019c791801d01f62f2451884811f363e5c29a941325963602036c06d1d4a145c0368ea5002a39d40f58fa503ba3c240338f231f4205bc2dd80cb1f3a06a47239355093614847cb41a980da21ba065c0cb002a39d40f58fa500ce3c8c2dd806d1d4a05cc029801d0202024423084791f36053629680c88197019c791806d1d4a03bc0e08e4680db005473a81eb1f4a019c791806d019605347d085bb040505360338f23003a05e420b40cb80da019c87e8f2280db019c79180151cea077464e8f08802b019c79180151e1201b40ef8edf01d206ac2498ea480db005478481ab002a3c240368edf03c23e947ca80671e4603a475280cb0fe21fcc87b8e2b036206bc72380951276509405993f105ce129c22c8f6905121b843e6406d80ce3c8c0b080e903fe1fc43ee80151e1206ac9c98ea4802b019c791801500da3b7c0c480c103e605340d041a38fd60e5a0d0c16101d210447f884a70b610536033806d1dbe3c8c0b080e901d714a46c4406d802a03ac6e485230a1e064200ac0671e4603a404c8189018207dc0f880151f2a0bcc7b4806d0fe243dc06284a70f6e05340ac85b10efe0ffa0a6c0eb1f2a0f1c0e18f9280db019c0368f2281d7019c79180e91d4a03ac64b87f321f903ae752806701463c8a065c0671e4603a487e401580ce3c8c49e80151dbe058487b87f125e9005600a80671e4624f487b87f101d201b61c4806c80df119c064406d9f1e05b40ff40159ed2019c791893d21ee1fc407481ff00ce3c8c49e87c9101225047a78843003a01b4037816f02ce05b41248fa11d4a3e3c10880150a360dc411f8f970bb610ca034c16124c9019e1ed8edf03423e940e781d903b63c2473a8f950132019c3e487c70fc21fac9c98ea50f2a06d47c9406787b63b7c0d08fa503b2073c78481db1f2a019c0758f6900d23e840c18e7505e60c2c2948099003a4ed449d80cb01ca34947238a311f3a3e6c242940708824f8c803897c80d339d4179852902ca14c49328f9b0fca1f8c40287cb276a01a4692824f1f3a17e441d40eb80ae007451a80eb05ce019c1ed8edf03423e940e78f090236076473a814d1f4205942988f9b08f23e746929448829b06847d281db03b203ac45e80670a52121423d869f0b6103ae02b81a11f4a076473a81cf1e1200740758fa1035209742fc814d090a120423d81a2835303ac7d0805700ce14a41ed8edf03423e940e78f090236076473a804d003a00cc10882191e9e00f412c95cb1f3628d404c848509023e747cb9459083245a20d1cf9b1f3a3e5c20c8b0881d706847d281cf1e120f6c76f811b02ca519c033852907b63b7c2988f9b013e3e9c0d08fa5039e3c240ed81d9003a1f2c0d180eb08f23e7469292311e9e08640d440eb83b603ac0d4c9830b61068e73a84a7098249846928f9c81d700cc12c845a813f11f45d98605202d019e0d08fa5039e3c241ed8edf0236019c7d0807f0fbe027c7ce84d703b239d43f187cb0132349406284e30365027e0d08fa503b63e540ec8e75013e03ac02b81a281d703ac0a6c01d146903ae04f83db1dbe06847d281cf1e12046c0338fa100fe1f8c42781d91cea0264026801d08c2121c23f84791f2e3e6c01f8419129e09ec3d084a70bf203ac1088d1d0b61027e1ed8edf03423e940e78f090236019c7d0807f0fc6213c3e581d91cea0264026801d013e1184243847f08f23e5c7cd803f083209ec3d085f901d6084412e82e712761f6204fc1a11f4a16ac9fe406787b63b7c0d08fa5039e3c2408d81db1f2a076473a81fd003a37242b28183040e027c26f810b0122)))) (q (q (ReplayFast.packedGroup 6 0x9ec44b85a680ff0164740841908c60154734804b1cee015c739807727fe129c22193eb018a3a2a039c2b3148901c673e80551cd2057c08980591d02176c032cb4d026500f602c8e8100ae39cc012807900e600f4737823b1d760aa42ed807f1c5a343c0328e6500e239f420c80af04ce098ca538e8b002a126c03440af80b23a0473e846300aa4b5c734407180ae39cc2f48e8b04ce01c2032cebb0bb601e4012823b05520154734816100ca148473e406580b23a04065803906d2169c3fc88430f5a1ef403280dc80ff01cc01e8e6f1d7601e4012823b00ae39cc164801504c603d405d80551cd2058402c8e8106d200ec0388ceb1cf901c602c8e8100aa39a42f48bb91d1500f602a8e6902c2016474080571ce601dc03c803d04c201fc73e811703823994522807105521f5c2f080af1d05045e03f8e7d00ae39cc02a8e691c5a0acc52285211cc901fe02b8e7304c200f402a8e6902c20164740836908c601fc7168d0f05661eb45228e2b1cca4e1c06ec1ab1cd501fe03f80bb8382399203fc0571ce60154734807700ea01e403d80ba80e7015c73980551cd201dc03a807900f6050c73280731a1e03d400a807f1cde02ee52282a917d501fe0108b5880e70d2402a8e69028639944a987d7108a1efc64b803b02c2012c73b80591d02015c739802706d23d8474580731cde0d9c05d87ad27ea39f403f80571ce6098c00a802500f208f492482a91c5a1ae440b40bb80b23a0403b80791a16118c2338e7d1d0e17a4950830c80e70d2402a8e69028639944a987d7100200ec0b080591d02015c739807700f20da41308213249608bc05790cf1c5a176c7418463292a39f2025c0551cd2012c03980bb175a3992065c46308ce39f428d8e868177050c4c780738096009403c8349019639bc75d823b00e60b4c06e8e7a80e701e41a48025019639bc11d804b00ae015473982651cd2058c02c8e8106d238b401c80bb1cca22e41a987e31cf60b1c00a80f1150201cc2318e8b294639f205dce2d0072015c02a8e7304ca01647408e690a2e06dc0d58e87022e02ec73540dd99fa41c44f240cb86aa0d4473281c31cf5012e065804b0692015473480591d0214c47438529074e009467987390e562d4c06e8e7d0a36528c29e40cb80aa39a402c8e810a623a1c29480770195012e02a8e6900b23a042988e870a5201dc06580551cd2016474085311d0e14a403b807b1d06012c2c240cba80e1ce4065404b80b23a0402a8057074e0e6c73485351d1239cc13281630e721cac02583a1104a0ce4478815481bb3a0c02a8057074e0e6c73480591d0214d47448e7304ca058c01f80dd009620940aac0af1cda040e0ed87a281bb00fc02c8e811d06119402a8e69074e015c1d083391ce609940b18021004e0da406e83511cde41845728c511a4a0b2471640dd80b23a0420c803f08ca1be437280571ce6099402a8e6902c601e468583691cf60374737821d191a0dac2ed8d251c5a1eb424d918e81bb015473480591d0214c474383550a2e3992065c0551cd2016474085311d0e0e9c02b872b07420d044da86e50eba0ce4198839b07f214d474485330a6e058c7398075004200946858d051a12227435c85890d46508c1458ebb1cde084c06587b517ce0b9c15382a91a8a0d5c1a8902c819709940b188210761031629485311d0e1d64a03407f8bb6169a038c35912a501a635c8e8280cf013c8bb40198a46071a00ac0191e4606dc75281bd1f2600547c783db1a01005600c8f23037606f40d283db1dbe00540db8ea502be40cc07283a2803b040ca154019803a3e840348f0903563a9403f8f9d00e2391c077801502ba144c7cb846b0936336400c85bd10c23e9403385b3094e13a203fc0691e1201fc0d58ea500e2391c07790fd00321fca03fc0691e1206ac75280711c8e03bc00a815d00fe39d4052915f07fa3e947cd80c51dbe044c29a8c80818b00540348f0900fe39d405283fd1f36457c7d2801d1f42040406d848500e2391c077803902ba05e415d86270fee07fa03fc0711c8e01a4784801d1f4200540ae809500fe3b7c9fc812525d23e947cd84b3176901fe0388e47012a00747d080691e1206ac75284df01de371c6e1851329924a8c9df8b2f1f2e1f4433b849921ee031449d859b213e223a038c06910d901be00a8dc900dd01a600a8dc900d201be07b80ef01d23e7472388591ce901a600e8fa10a2e01a2036c7dd10e901a664f8ea480cf00747d085290a9606a200ec07f1d4a032c7848115003a01a49de80cb00fe01b40fe85bf1f3a019c03881c680cf032c784807f1d4a0454037801d00d23e5c23694470a52019a065c1af019601fc752806f00da3e4c2b280151f1e0d4c57b815515bd032e72380dd01963e7206ec0150b7e2bc2065c01d00fe3a948af8e75012a032c06e81a9a77e3b7a06ec01502ba0e141c48f951ed20bcc8ed40cb802a14a455885b31dbe13042988f9a80ff12740a181c11c8e0074034806d1f2600540ae81ff0fe638ac79d938680df007400a8dc900de3a9406580dd1e122bc403f8edf02ff148c22b40dd80de1422065c06f1d4a0074034801502ba3e3c0ff890111fa2bc43fa81430ad61ec41d48ade80ff046c0378ea5002a05742b4807f03821f7443a8e4680df0074034806f00761ce400a815d15e215a42b58b8b18ce) (ReplayFast.packedGroup 6 0xf402c824905e625ac26e82cb0c4a0ebc50d89ed0d92334a124cfc9095a3f1a109c5cf0ba22aba0e5c05700aa072a103c28d13a100860e6802100b2014c2c98b1b09aa292c1038a43262a29742cc8a46840f1654523402192060734aa080211435058e029803d00b2015c7be84ad1f0101c6483890d12220d3448c402180a60fe402c8071004236f4ac9848b02c62b2c91388e5211a2a3c55388ab14ea16ac491416387f21a4409683f9244e275c84189ec825b2a2c51b908321ae1e1438b85f6804301c40e68053007a0fe403c807b13ba224447488e511460084109812d02c62ad40d9863d049e2b020b1c7a7113607341fc807900f609240b181b30c79058e3d386870ed6014c01e805900ae2f2c30789fd155e173c832866d01860f8c0b18fdd1f0212c47fe82ef12fa5354201820682c7014c01e805900ae012402a80ed095a12a477a8f7d1ffa058c1778c7084931bfc451876b039a014c01e805900ae012402a807900f617e421f916b0c7a37e40b1824f11ea092412e8fdd01da12a45a487af0f7a1f2440182c305563e42161c1cd00a600f402c8fdd01da015c7be86c50ba200941548d5114c6492424b8e548557016402b802500f2235411e8b372a060aac531425d895a17ec7c0424984924942127c6152bd209262568fec84270fe444888e710f21a1c505805900ae1c6410986ff118a184c307905e8427016402b8ab51d5245fc309860f1581008650981cd262e280c0388021141504b60388a0a804319e41fc889111ce21e40e686ff025a008434388c50c26084a010c1cd074e0fe438f867900a600f4109861311ae49440108610842701d402c805700f21b14418865d05ee0cba096c3f91122239c43c812d0c2620a41fc889111ca263c1fc8643120610144da412d839a1bfc38f8053007a1cfc46b92510c220e9c010c4ad0aca3864010407187f2073402c805700a6244c03884d51636097452a88e519161e9c3188a4f23622962038c05912260fe40e6807700ea014c03c807b042604b4ac98631091619a44398249049e239484687a700e2420c13dd1b11505093e86b87850e4229b2124ca3b1466288c5178bf50e3e1a0486b87050cda13dc47291990c5a3ffc84683e306620f242c89225137101c60388a3a84271dfc13d41cd839a164c50982490f32093c1fc8213143609ec02c80532b2634cc24589ed058648442c542c38da613dc3c2908317e9097686b889114a9093e03b8075039a284c124824f041e09743cc42b18682358a12ec0591226097413dc8730b61097602c80531a66280c4f68a1b13ae28344f2424f8f32084c02c8799122655d450181890b2627b4b178a1a84931e5c0e6878b0f1a1dc412489a2815f01244fa88f313da279405789dc849301dc03c83c305f2136a120cc311452456453f422f923e241c8ac8910842721cc2da420799ee2552101ca9513860fec4ba407190e629d4553915d151d008602c80570042009c02a89e510f6415437c807083c7016402b8a5d158e1a5c8ef41cd80a6016426a89dd13da07342cb89f4839b073402c805303c6588c74241e3839a078c02c80550aca156c4f241e393ea587c02c80530f2e588c742856915761e7451b41cd839a078c101820704263a444fa421380a6016402a85a1100e13dc55581a91102220c42b88dd236228fc339915909c65664b1093391fb5081e0f18203039a081c5558a7b0e5a1594b108a3e840f078c10181cd040e424c5fa420783c60734396805300b201542d2880700ee01ec43985171706398a101c1cd040e080c53a4207aae22b4a0f1c1e3040721cc3cc41e394fe0734029805909aa015454a860714c2288c403908709c623ac7ed87a90a62400a0e6c05300b213544ee41cb877209020dac687084d06ce02c80570d1a49720d6d1490ef506a62cb911c82bb49ac0eb81e3038d05562b4859522ba21fc85c886b111254c493441178c2a45fc1d3891682271c5419e82de81bb19cc34387690b3e456c46d88d310ae216c7fd9023224622443c082e505e21b4445840cb8f2e22f205dc36d0ebd01fe05d807f171d02ee05d8ed080ff01fc5ce40c58b5a557205dce39170e02ec5c88853173a56845ce898f01562d541fd8967171902ee71c8b9d0b2a02ec5cb870522ae2e3205dd26d173a16545c38a4d162e123c8ab915911021b2c5cd88570176127c215864c817719cc4c784df0d2217bc31895a1293e563c1928b54815f124445590b9111221fc43c886b0b4213dc37f871d0ad21ff486d853b0b8a1d0407b84e502c255aa03fc7b9171901ce16a92bb0eb501c639b8dff07a901a65a88f2c8097220447488d0807b00f473d81b1007a39ec0de8e6b009638b402a8e69151239b2025c03d038a39ea01ec03d1cda06ec01e8e6d036e38b402c8e8100ae39cc02a8e69004a39940398e6f009601a4a518e8b0bf6183c5014069804e01ec21d8e6500aa39a41a489530fae224c02b8e7300e639bc02c8e810bb617a474582670bf611a4310404b80aa39a402b8e731c5a01cc737803d1cda0164740802500f239f4231841900e20d2438a895300961f5c15482b1108a08f400a85db0862126c034956480e3015473480571ce601cc73780711d75012e02c8e811cfa118c02a8e6902be38b402589530fa21f5c3ed88490f7e2114420881700fe3a1c2988f250ae2)) (q (ReplayFast.packedGroup 6 0x8d619c871529ae50e4268400d876a08d400642cb8e6e136a161c295064a103429c42bb82ea4c0215acdb923610ac61f4828f05690aae0ac950884f7167486d924d21ad03c66e98f2101e238ea130c65f0cae040417d425d8d12577a089c6ff06110026004811284af0024407424f8012174a124c00909a509060048b10847300244d3422f80123c12109c009077d02b600480ac84070024193419f8012067a0f1c0090ef107360048cd680fb002403e41cb80120d2a0d3c00912fd02d600480b4808f002402341a180121b520b1c00918d105560048a388277002451a40ab801202aa096c0090bdd04ae0048a168207002450340ed801208e2063c00913e102be00489e8812300244ec407b8012274a03cc009116501de004812a80eb00244db4071801226c202cc009209100d6004803480af002404840559df63b4c2df8ef880a73b0c5d68efa807b1a3c170402582c205bc77d40219fde584c7f1400994260024012872b136a240c20282b08013009401e8a03004200244c783330e0e0f1467e807700ea015c029807900f61a0438f82b9297225ac1fc830b05760c948078938807b016448940258012240c4c7807900ee0f0c02b80552056380c1fc840512d624544da40098042009406380af0012240c505840d0e3225acaa788e50f4e47344eb400980421dfc01287990672002439b80ed09fa37fa004c00900e200843bf80250f32248c5658aa7015e01dca03812d14ea00f478b40ed869201dc02a807b0b0a14a40a1866506b900f6029803d0042015409d856902063cfc0d08efa815f031c010877f004a1e6419c800900ee358c38b8737280e3f34057812c818f009419c83f91426358c38b8737015f01c4010800909be014c02a89f51206282c4f281f10dfe15a42ce81fd2346170a038c0710b2606240108903032a26d44f689f5018e220c47580ae818f22b483489e50b562772057c05921ae1e1c50183fb1ff225aa038c1a5120606544da94eb031200844f683f900e227d43c385990f5501c61fc8aa71016166420683cf1301008650d80211206557448180090f2e02bc03885ad0e5902be03b94070b5a588a038c5af142602bc50540258e56072a010c00900ea01ec50d84f3004a587c4298009229e137c03b807900f601c42c2863d121a031c550905d0041031e03d961f00f218f448680770b0a016402b80c7150e2a2c2b48f84818f24342ca8155018d01c68698593229e214c0388a12818f01dc03a807900f6031c07685c1111642343d3816322ba09ec5474163947646c451740ed954e29fc514834d1535031e53a8a6514c2560c5fa40258012453c03b8025280e0126289864c804b014c00486792c3e214c8a784a70ee200f426f81a702c61ae43098015004a164c25e80ed0516012453a8a6514c22fd453895830ce647b48aa86ff0ad647342b688c711b61cfc42b89d104de031c25040498e4601241208aa6809301245478a8b144619cc2b486708093073451d8a370ad201220e6d15d217222242e08155845e04b2012c00900b2014c33c81632c3e069c35c80150e22214c8a7869b0ee2431c6ee92950dd600940d98557039a264449f894d128e250c0aa8958839b0f8c57889071246243419b891083670b740e28cae804b002435c802500f210d429391d50382070cab0823a82c7069c33c8853229e1a6c35f8fe904ae14340b18af1121a165448841a78e4a44ca0b1d61f0ee201d402c8057004a01e403d80ed1916410c217831f047504b65538a750ad22b2a076ca8714662b04536915915750126ac18906804f10ac5d4915a8043016402b80551fca3e142988df8801307340108163142600244eb804900b2014c4ee86912b260d3c1658027120601d403c90eb065d009e029805913ba564c1658203004e273c4b2868911f634cc21189bc804f014c02c89dd2b260b2c6de859300ee01d403c807b01da009c4928acd1a66456453d40ed87f625aa004c1cd00420024024c73111690026509876902c600840e6805900ae014c0048a5d2b2628fc24582cb0ce6261c0138acd0dfe456c01e8df31eee0bd446d402780a6016452e95930596261c54a8a3f0ce619a42458dbd0b261a443b4891310aa078c1098ab70d0a1c144398a7b0e4645bc27b913907c6220443f888711820a4c19883d9139d002601081cd0012009c0a18eb4804f00241a48021039a3f2402c8fc708ca014c01e80ed00ae3ddc02a8eed1426058c03b8075009201e403d803b11fe057c4a987d710ca3d8486784eb09d23f4c131826112ce19cc00a911b1d561a9409688551505002601081cd1f9201647e3846500a600f407680571eee01547768a1302c60124012807900124c5c0138eb50076057c0d384e90fa6218413182611c5600547ac946304760b2472741a780b23f1c2328053007a03b40d3886309d6259c5438b131331069e02a8eed0faa4a8a013c021039a3f2402c8fc708ca014c01e8163004e09242908fc2804f03b4274885f10c243dc715926128c63c3c0d38e4e8013009c03d8ebb1eb2002421d8fc28013015c7bb826100b23f1c2328053007a03b402a8eed083206cc75a8249001213a2124c49b0382393a0d9c46501da21420b1ca130042073412789032a82058c029803d00b20924179896b0d26189435e86131436279446b81b31405093ea43816300a6) (q (ReplayFast.packedGroup 6 0x3ac49488fbb06ae126c7db81cd014a1eca00cc0671f563ef40b884670072014400c90cf0fae027c786800f2526060200cc09f1e1a025c0338fab001e05d41378273014a3e4c7e08019015e3eea033c3891ee60e147da80671cf6003c0ea8ded08ae02b40dd8e4c815b0bcc38a82e512760aa43e4880912823d549958f510bce08447e0826725ed027e0d2800e80cf0384007401994de3eda007cf2b0646006400780e31f7a44f40a680ad26220e147868fb500ce07ac99f85d880cf05dc0b78e7b01321e3c7c9834d015e3edc7e0803f013e4ed43e48067024502b679580e31f7a05bc007913d06463eac0568f0d024a07b40f58fb506d239ec04c81ff0f1e1fd47c986b91f82556c3b18a05294104960568f0d1f563cac00780e3227a3ef40a6816f00320c8ca6b8eb1038e00ec99f836919e23e4c35c8fc104e6326a056c00f01c644f400c8ded03c206bc8af8e4d07e616cc2da82c9072a131420986b30159038e9fc8f0d1e560c8c64f80c98a2e3ac2009c47b0eb21d2c1c4841d084a5192007c0191e5637b40648fb9001e4c441c28f0d1f6a004c0718e7b024a059c0bfc3df1d610496166809f85e6048a009cf2b0032003c9888f0d070a3ed40648fb906463ef40b782010fe243dc0098e7b01324fc40914013899a07ac93f85d8801f03247dc80191e560c8c7d5816d024a3ef4168809f099a07ac9dd8edd24fe535c7db8fbb1c9a004c030800e813f03247dc81251f7a0b447958fab02da006419183691cf6004c0b98f5f27b63ed47868201059a1fd417382f310463dcca57809f1f8104967958fab02da03247dc8019064605e49fc8f0d04021fc487b80e31cf60b3493082e7094e0b54a0c803125d21d9c85986e11ede3ed2071c47b03d64f1401893d0819303249fc8f0d01c63ac408a8f2b06464ef2071d3f91e1a05e400c8ded1ebe185c7da8e7b07be02647958fab02da32148ed878f095a0bcc7c98fbb034e3dca064c0191e560c8c7de816f019205cca6b8f5f27b607ac7da8f0d040239ec3f887f5059a43dc41182ed05e651647c98f731f760e240578fab295e3f02064cfbd08ce3cac028801906463ac4009931106be3c32009ceb100263ef2052cfab04d6038a009cf2b007605bc63d8fab1e5605bc10485730025006679583230a52152c2aa8fbd1f7205bc028846702fe3ac401d8019014a39340648c5281c708fc7aa40c99f7a119c0288f2b02de44f40648f2b1f7a44f47d58eb102de0054164826f1502457c3eb92931e1903267d58eb100763ef435c8fc12ab609cc91140a580323eac0bf8eb10076152c7de85551f72119c0288f2b02de14a419180a5227a06bc786811519e23e4c35c955b288d02967588fbd08ce14a42a8811505fd006600c82ff014a05fc758854b1f7a15547dc84670a5208aa052cded02b2115c38a801902fe152c7de85551f72119c0288f2b02de0c8c89e933f1cf606bc7868099014a00543c783851f6902960bb810703423f047588ed504da3d5200cc17702fe3ac42a58fbd0aaa3ee423380511e5605bc2948323003207840f681eb1e1a3ed473d8ef7019204543c7913d1f260d340578fb71f82019464d861f288d0066726854b1bda115c052913d003205dc0bf8eb10076152c7de85551f72119c795816f06460e148af8fb5071239ec7b9809527e21e3c3e48f9300ce02bc7e040a59e56152c7de817f1bda115c3728e4d02de071c1c28125014a3ed41c48e7b069e3dca052cbbd014a0f648ba80db01c6195c223910482ff3cac1918ded06b60bac0ac817e86b700fc2908fb6864703dc07780e91f76393499f8e7a85d705cc7d5854b1f7a15547dc846700a23cac0b78529019233c489e8f93015e43441398fc085a311c409092911f750b2673d8f2b1f560254058801504de05b407a81ff23b61fcc3fa82eb1c56208c7b980b30552116413ed32f06920eaa0a6c46d08ea119c09085bb1f6e3f047dc8fbf045a1df435c951a813b06ec13e926b01f6027416480df01023ee400a8f2b01ea131c7df84c9055255e40a68fbd157a37dc7d5414d8b76119c0a642c985a20b2217fc1af1e190b4633d926a859349ac14a8ded0722089407d957284fb49ac6f6827c857f37b407b80f501d23eec7c98e7b24d609f615f82d107220c949b4423f9f5637b4132826f04e63dcc7c982ff1f810736028836927763ee20c0c1b71d6105ee0d28f0c82470e247b9412188ce11b47dc841f1f6d02e6088890b04fa37b408480b51f7a11b40908eb101723eac0c088371f720e2c1918ee90a6235c42884121816a3ef4084890b04fa37b40bd811f0242048ca0680af1dd23c349838fb91f760bf429887cf1cf502e61d38029006209f40e6932f059202e435c8fba8173393410c823f0bb64cbc15480b886af0ddc9494213830a084c2c2424d806609321aac10700ad0d36141834c869f0bcc50f434d88fe0434020431581ee368a0d3c277034d035634c825b1ff20aac18a845301aa040a1a5cb15255a3fe41558147084a533a19ec54f0e56501a193c325052a558a186c59915e1091e318824686131bfc2b48308861745642ca8af08613166c8c842fb998e0c7c83542f98a0e47ea128c4f70b4618b2118c25104610bde36e8fe685eb16a422a426d84da326a178c5990b4a312a177c57f15f50b8613a8f5285a72a1416d82750735) (ReplayFast.packedGroup 6 0x9e03e8af302522be42b28aef004e2bacb108ae8804f04b457b86ff0cf21c4426f8aef229e1ad45748027203501f609484df15f2159457791b111b2237443c87a90b82164c2cb8595290a2bac5768af708aa01f457a412995f21a3c0a6861302d22bcc38291b111b221e40b68aed21b62bdc3cb8747025105b65778af902d22bcc8d888d32172236443c866d029a184c2b2857915ee19c403e86d315ea06a417a8aea82d305343098af90aca04b43148af715ea1c6c338867315d105360a68af30e2219e4289901a829b2be40a68aed0af22bdc37f856515de240447e866d2362236446e88790f5201f457a920515d6165c83385c50b821b4c41a84e50ce2187c8e7414d95f21a3c0988af70f2e1c940968af30e0a04a2098caef06162ba2094caf115de15e457685950b0616040948ae915f22bbc8b78f4911de141c1cc412983c65372093c4fd07c9049685a8ada8247236447391a082431c343ad411197f6473461c40f3801e0d4c763403d8ee200f2075c67b05c503961a182de81c7078cabc40d591ba1654064c71d0ad21b8a05cc72109ee467c469877b0c7e19048c640afa1ae23ac3d485c50b821c7c37f88e711ca21e43d391cd14e502b608182de814b0b3c57c40a187ee49b4007409f8caa06ca00fc711003d027620680d4811b0ce41a5407d8e02418a037c0f500dd019e3338260808f0a5c118403f89fa204a01dc0751dc500de3488e0a804716042c18056803f10e41179564803b3b5c1598e3280331ca4893401388c213ca007c00f1dd2004c9c88eb0802706dc0e08013001e3ba479581611c9a03bc28b85211f7a3edc236801d227a06ac786811b003e006401181311f71008e00a883b004609c41318fc10c0a3dca011c00f006e3ba200cc517003a44f47de8013001e3ba408680190a623ee4260847909e5006672681ab1e1a0064795401f9c9a06ac7868f2b001e3ba4077816101d500760d58e4d1e5603bc0078ee9207a3c3200cc0ef001e362c77440139e563efc00e8f2b001e3ba40d58f0d03823934077903c801f37b40078019013a028400994d71a6202b485d85230a1e06ac0c88fb503ee03647b74013803e3ac400c8f2b00263ef40b780a100ce008c73d8d670f8a4ef2011c00f1f7e006479580a11d62007c1af8f0d013a13640ee833f0de1007e00c80af1e55004e04e801316f6028400c8f2b1bda1184240847b090a12247db8fb91f763f0401f805101ee027c63d816d02ce05fc7d540138b021cac050809d00323cac6f6801f07120e043ac80750ea23dcc7e080e50026008c02782671f723ac4234803b07e1007e395873900323cac7d5816d011a3e4c386817900323cac0078fbf008e0c0c03e8fbb1cf6393404a801e8143027400c8f2b001e3efc6f685bd0b763eec7de848502f22dec3868507067a10740528faa813f09cc13381231f5502760078fbf00323cac04e8fbd0b760564578409d80323cac04e81670191027600c8f2b001e3efc04e8fbb0b7a03dc04f854d1f7214a40508af100ce0064795800f1f7e077418a8f0d0fe21fcc4248c9728be028c7db851b1d61028603380191e5639ec2db87f71acd027600c8f2b0142027404f854d1f7201442a2854f0a52019c6f685170a2614547588fb71d720b7c4a7884b1092325c3fc87a50272169c12f82270692176c10e8f54813f15347dc8463013d02be07782bf1c99029639c817900323cac023808d0029028600c8f2b1bda05b40b38fab01423ac2033c0a5015e019c25380191e56003c7df8af10b7a16ec7dd8fbd090a46149f381c6815f0064795800f1f7e05640578fbd0b762bc2057c4a7001e3efc2a68fb9095612cc7dd8e311cf502b60078d310545019e03380a5894e003c0ac92530545027607780e91c9a027473d406780323cac0078fbf15e200762dd85171f7900660db801900ce003c00e817b1f7a3ac42948fbb08e23efc2dc822a80cf06dc00e80a51e1a14a400c8fbd02ea3ac40b58115026602b43ea81bb1c9a0aec0078fbf03a2019c73d40ad82161544236847502423edc7e0822f25e102960e482ba803b007400c8fbd001e3efc0528fbb0b722bc2052c2bb003b15bc7868019001e3efc0e88e7b036e3ac408a8fbd02d604cc3ea81bb1c9a0074033c0990f921fb4a128597031d00767588115013200743e487ed284a063c2d08c14803b3ef4758816b1149006600c8159003a00640ac8067034a3c347268097003215347dc8529001e3efc25585131f6e253c3e19436813f144c7db4067a6063eea00cc175001e15bc00c815b03a206040dd8f0d1cf6494c72680e7041a0a8c08a8e7b094e04ac9308cc70f920eec3ea813302d23eaa00cc56f1e1a05d40078fbf1bda047c75881bb02a608d400c80fd161622f437840199c9a00c473d8019284a129c25985fc8033393473d80e7005e1f243e380191c563eac9c2926f05523d4422c40198faa04440b48132801f37b400781d502ea04a40338fab003229ac9e88eb10062044409381690a323ee4028809f1f76119405280ad003a3932052cfab04ca09bc139826b014a3dcc7c98fc11eaa02e47db40ad81e61eca04fc54b280e0cf41888b528033003c0ea8019013e393407982bb1f75006600c8e4d013f06ec007401980ce3eac7de8171013e3c34007817503aa00647dc855505a251c453380310222))))) (q (q (q (ReplayFast.packedGroup 6 0x1a245ec80931375042e4d9896907f62862002c00500c23acc7d68e3725c50356398840b2aad031e33a80c7173630341158b6a818f1bfc06a8774816b0a7c07f89c8803f303cab88c288037334c5c740178e6e243a007c69109de191433f400b801e042c2428075002e003c242800b256a006c3cc86a72a75006e00b800f090a4ad4085818300ae09fc12482410016006c0dc903f0136066c050401baa52015c13f826d047e026c0cd926c802f4c0c007c001001e005c2be812a802f02d4007800b2a52060c00b8e01078632940cd80a100360f8c0dd82d2802f003c10685770135003e0de80c7194e4ad42408183198e0c4c5188017036e02d4007856503fa2fc40af801f0d8a0e9ca568169022206146188c61196205c465a41858222088c1d38185195a306c65e87210dd106160c28c631976225c65b41858e321ba46548185191d0446004809d0b8a222c3d391b1022105a636686d302d2002404e85c5111a468c43c8741188d05a60b48cad185632a46478ca3030b09ec655416989ee30720afcca70c1e548c1c485b105ed04ae1dd813a818f003c05a86c5021216040634127a9ca028200bc00b151a005a05ac00b03061d5c3cc82c90d1e083ca9d80178a0e0bea007c18502d202d46aa84370ca6196c361400b801e002c044808726ba04ec00b400b8016060c10784110035003e3ab800b037a003a00dc1bd04d9002e0af800b12ae006c11a8619024e0bd40db8213011e04ac17bc3490c0e048a17ac1830036186411a800b076a0e1c8234127803608d40c19253041d006e106800b002f042438a895707720df41c383832392500c1cc835d024e196c333830e8017057c00580170212005200bc183041e186411a815f1aaa0f8c4ab83832176104417a873900ea006c242847b04c62c6c7c48ff3002e3f8a17ac183041e057c70082f482bf1d5c164942b08221e62005c3171aaa002c08586c480170c5c4ab8183046a186410782f7036e1014208838304c63b147448eff1f12057c00542f7846a18640c1820f05ea006c03a42f587c6060c1e190bb04fe08fc936428784fe3cc20c2c28705920612087c47508da043a176c88511be1792175c687096905d63cb817485cb0cb464942e3a11a1e9cada81a885a301fc5c940f781ee07fc3f98e2b012a2ed42719462859f3a1c2df8e82859b0504a8242c98eae500c25c879885670acc764418b855e062a15fc0d5245d02e62d180b884f71c0430a827a8577190c47283e724ce437480542ab85260fec3448782854b025c0e642a3a11a1e9c2f242a199ea30ca14fc9c9215a09a214ec56918890a5e6d88b5a84eb16ac0c042738e1618c41b24271853e53941e6426f8e5205640c0870f06720ee42af90550b5618e4a8383d682af08c43cc4031806200a40ab8d6e84db1e64007426b949a2ffa133c8a711320fac04e8c3284c7027471c41b38e5606ca130c2f70736120c293423fa92e0b6caed82052af2121c1aa41858912061402b423d83ea000211ac1db206508c61dc8b88808f0d0c023422b8922403446d88d32c121d32113c72b221205540d942198cc23122108c72b05f2136a0bac8bd02e9081e2d5867e8403023460c41cd822a376c09941c98cee081a0d9cb53222e01d20d3cfcd1fa216ec7964035abf600d41f041758e6222d4aa087710e2a0c7c19c83b923f618740ba850b0bae0de20d0c85317e5063e0558c1883030564381417f828e009c2d8417b8b9a2f4a0bbc7370dcd05362d2814c82eb1cac1c2861b1192064205dc72b017505c630a866e82db0fd41974169830a1d64a1e414d8eda23a486b4131843209d43e6951b0479037624680dc82532dbc094859321462da45b2859d0b3e2d8422a8b5e8253428c5b492270f0a22445b5872116be43845b04125823a4752091c6591dfd02bea3c8000814b10740fc4035854a00d204ec76f1826166460f409b876a0edc02b407d8786425ca7f4027813a0aac7fc829d05420d144fc4009800230c40048027032a00046188009004e30cc03e8b65053e537a03ecc350dfe1c64344840503360d0460a921321762cd41f1867515ba4c92013cc21186a30cc37f8bf9297a424c8ad8c15180e234c0558ffb16ca3dbc80240098d1e0024a9e8c14801300244298c06801330c46108c330dfe17c45fc400180021dfc004879915f22bbc1868ae922aa420c86b878115ea1a244158ada80132be40008aef061a2bc40048af717b62bb457482cf2106435c53b8af50d120492004c00115de0c34013870d0e4e2bd486b908315d1000657d8af900122b7c3838aef00022bac248890115e2165c57496210ce6138c8f6915b20ce222c46d88d309f613e42e38857217205bc81195992b4e163c0779053012e1fc43f987e91c561fe40c69385010610ca004c0010ee2002421b85b28013521457b813115da1dc421b40018ee2009c03e8aed09fa1cbca19914f0b5215641fc8797089e2bdc37f80a507320d740048ae70662000404d8ad6814b01f457694330b520fe437d840f19fd01f65748aef15e216541858af722ae04b43828af2804f2bc40138afb00fa129c052407d95f22bbc0138afb00fa2bdc2bc8aed297a1c140248af280fb2bac57c8aef004e2bec1868565120223f437f871917b602bc0918aed15ea21e43289204804f2be403e8af3025a2bdc013813115d9) (ReplayFast.packedGroup 6 0x1e1447287a7105a2e8c03f8a5683732ffc5e682bb17f206e40669327174506e65ff8bcd0e421e1447283c117f2239c43c814317fa1bfc3049327074e3b841fa8b40834742ec9364199971a0b5c5ff418ba4da42ec00041099c5e4efc71940b5939209a4142815f13ee02d408481f6830b019c18941118f321af2010c11100423bd42978fe0830719ec88c825682fb0f9c16840a981525244053852a82e303343ba40a9815212fca4841698a025182063d4e3018d057e14c94e5000104ae7138d7d0b76388202cc12b000213c434884ef013601d420280a1254e41ac02c813b0012056c9c88e9d20763b120adced31dfe16ec77d41539132048a09ec521027a08e2095c12b0f325574000413389e201d2095c4f109de01d2094c8530001047e13b8006822310f4b0992b90041042e18683ac81fb1cc4395879881b71cac12288cb0c02184c1c486df0331035633e932f2189033637f845c817f51e45b680c7205e02fa063cb6d019a214c19480d52a7254d42c98009163e2d840638b62819b03341fc8b6d16d604a447287a7239a2d72066cb6d2a4a02fe5b78b5516ca1c1c5b1932703362d8205bc59705c642da04fc57904dd024e334809e811b05f414340318e6e00c2001c0031cfd0216001874e81031c0412540718b561cca033c4fd0a5205641658d49277e145c69640638e6e407a030c1bf2249017e1f382be80bb13dc8bc405ba63a0d82028c7190e42306a027d1010b1a2fd2026c16b02661f44424806508da1e42017cb3b188900b61678e6c805352440fb4007812a24ec14880b2800b059ca0e4003800200bc067802905fa0b9c02d81d100ba017c0288389029e094c0018f351e423c9c5a589971e7a013c7a0400380b600a401782fd0712094c0a780cf05ce000c5a5899700ba017c03081ff0fee20640028f8b1f3e00b47d1400580ba01841904003800600a401782fd05ce01440038f988007016c014802f05fa0e24173805d00be018402880031ca63ebc7cc81ff266e1fd415482af104609f47ad400380b607740f4802f019e00a41c4814f04a60bf4026825b05ce00145a5899700c63c2c0018e4880c70174030806300063c640168f1480c7017402f8e591cba3914027c73b2221000e001805d00be013c02890530fe21fcc3f487b71c563bf420083050166102433b8a5321222afa026c05b00ba01840288fc51f5a2d2c4cb8c951f961cec7e7402f80b607a4014800500ba0184026805100c60e240ac802f1f8a3eb49e38605192a4b147e7896913b6278c50c873b0d1614fa017c05b00c600140ee802f00a23c444b4815f07f6557450c406380b600140e880511e6a00be0f4804d00a203044b489db02b24f1c4f192c514321c8405b89ea8053001402d802f0052074491e4029809e3c7c031805b000a00bc01488a880c7016c02e805f03fe1fcc7158159009e001401793691c8201447bd800323263de4a1b8f7f1cf20202017c04f00a23dec002802923263de402d800103d23dd40e88f1f03ba3c1c017805d00be018c0308a1113b6278c4c6815f03fe0f1c38387f10fea1fa477e9015293900be014804f00b600040f481d11e3e07747838005067600bc38a8349009e01447bd91931ef23dd46d5805b00ba50ec4d98ea1078e3dc4046838d255e0dcc16a92bb1ed63d1c2fa8f8315663e1a017c00100b6077419d8349009e07a47ba81d11e3e3c1c02e943b13663a841e38f7106720dbc1ce402980b60564000400780be018493582a9266d001600280d900010016028804f000a3dec267800700b600a47ba80711e3e0744033802e80e3013c00280291eea01447bd84cf02223c1c003815f00ce214c085406791ee0fec7fb8926805f074447c402980b607a4000400580b60e5402d800101b2034406b802910a60012014c7cd029e054c0144005805e2f0c002402f8712016a002c05b0712000406b80d101b2001c002802f1f5a3d5c0e18fb306a20b42017c05b02e6047c0ac8029005e024c03383fb137613dc4e0406792e613dc4b7402f97da013c0288ad1152626bc53c89cd130a2b14383833309ee1a1439188be800b000406c800702160012016c73b192900a612a825908a2015c0388487017d001e088922b0256016c0168395037a016c01681e9271204ac1e987730222013c0288f7b1e0e390426784c309960dd40148087010a03fc0668f65070a013c78380511ef60f4402d80071ed6019c017811f1d42036c0c58f4681b71dcc160829b0475019e3b9904d02b6093c2a9836304420e642f586f7048500a60278f7f1e3e016c0f493891c8201447bd800300ba017c06d8029070a4ba47c185bf00ce3d9410493570fe60abc7158f47286e3de42f6822c80cf1ab43588814805b0f14088805b009e00b40338f0702be3c7a016c0fd03a2036c0168029068200d2033c1112bf604ac0338169176605c42618f391e42132c26782e90d8219e449b926b13aa08b48228e3b09362c1a0b8c11102560f1402d83dd23b24cbc1c4898d02be070c55441698ee603fc15e954480cf04441e2805b00a23c44033816902be3cd20b4c0fd03a2207ca89415f80ba017c0af406780a2044478883c500b6017402f834107c2019c0e88f3502bf068c828412b822242cc480411180b607744804093809a013c028811112f625bc340809282230134027805107f6)) (q (ReplayFast.packedGroup 6 0x144c0dc4091807a3042040c03d16dd005e2d58455002d002601e8c21186a30cc040809117aa0004004882b185e04b459a90990cea0a3c0a68c07015602e460a412d807a30d40008c21186602041618c070253424c03540edaae61372048d21f0103002401e808101220f147b78c2116ca00f461a8c33161e2cd407688e52bb2428c60390e1185d03b661987a70c862e5452d91b11859030e33d86912232440c0aa80e280331c541dc801881230204000819b17a90206000808101862f540af8b348103020401e83c51ede30cc60a8c2116ca1c842d186890f1223944168871172a02443d3882d052630cc1e586cf0462257c59a40c385522f5406194790541030e6108c15186602e404040b7828613fa048c2312131020601e8c3480f700f40a18a9d025900f601e807b045630c203dc739007a002203bd5c1239900f6094803c809f31041388b6c807b0204115806b007a30744ef89e31826300c60d87690ce643042cb84e30dfe473417190672b0602dc8aa88db11b2234c44f88c709ea1b6427d84f90aca159c2b6889b10ae207485c947f2046013c215809723aa01dc60b84330cf21c448b0841b107e184c60c879b2a021a0c10a85fe80ef2e440778c1d18361bfc4f189df00ee1d2439f93870c3e2eea03bc9e313be307406190d0807b01ac11581a9188a309c8ae888311ba00f48d88c38807b06a41158c2722ba220c46e8c450ce619e43bd817107c6050c076802f0e620e641f7809100f608cc03b803c842719cc33841a9835230a4035830902523012107cc29041e17540af8bd2835306a42ca8212835314a4000873110a6303c0d48c3b0e2208ec620879d00d508ee314841b232651d20d4c00110a6303c39884f70ad21c0431b8c41047642340d4423b8ad21c7443488c724d21cf421e861328e908d6329865b0d7908ae546841100010886614901d1725084e8ac806a841f3a3c6144209983a07767308c2883972e745cf8b911726085c22f41bf839600020dccfd71cbe126c7f541b5817e2d6a0d0cef31e2d009e013819b221d05be472908d01270314035405f939630f45ef8001173e024c623879900be307c0b78b6f081a009c6a7416f89fa419446d866d12360a4c60880712031024e4e58bdf0002024c5b7891b182209d40358337183d024e33d89cb20ca236c44d866d173e1c1c3498325052a043c36184ed2af2162430985e30446024a065c0cb01072f7c50c8b9f167e30f4041900c821f1e5c06e800102ae2f7c5cf83330e0e272c0c788dd0f52234c81490b911b6215c44d867b064a0a540d08c3d0cda043c30985e304460b740e28326821f1c3414a832500021ce4349949f09be043c2c98289013a1c0cac2857907125722087c66d0552192c0d685c7021e05bc0358337094215c443b938683430c94349864d048e10ac26f849f00d5063e8d88c3d0c62063c41489cb23a62e7a0c7c21924862cfa0abc59902ea16643cb90d710562f640ab817d19a602e40c78c0a82af0ee407c815718322ce41f480b882eb420c03540dd8f2e00046108c291856538c06e8bd302fa2e4c4158c2502ea435c14480ab013905d661488e50f4e474a06ecc2918422f4c615806b01ba308c52d866b16664864246817511a503765e98c2b0f3e1c1446980dd02eb3fec602882b0156309404e90d681ab0aa41a4882b0e720e9c1dd83bd094606840cc8a1111ca20b490f926d02ea4c2c83a83f9187619340228439040603520d0c82b07d6068490f8174834340344698ffb11b220741f582a90666258c2168223008a30dc6169309269906666198c41261230a20bacbd917a62f746378bd4825b04940a1870f07722c045e0411396ee45745bf40c5983a45746144081818a0002035cbff00d600040d0806b17ee020400081130e4a40bc096879729062f341358bfb12362d72089c06b17ee2fe42cb868f01022e340008bfd0226057c5e6826b0666017c1768bf521c654ec1fc869d169e2d72089cbf717f2165c0408b8d0e0e01ac0008b310cc62c643638b5d0d3a2fd2040c00100d602040628bf4810301ac08987050101044e5fc8bf70b2a05d45fe81130c26032446e91b1033105d60ba806a833347845fd8829166101ae0358c0081032fec37f812d17f901ae000806b080a01ac0cc819b010106665ff806b032a0f748ec819929c602fc3448b8d0cc6066c383957d17e902060df8bf480d702045ff8bfd17f21bfc0dc8bcd00d60fec5ae8bf901022ff400080ab17e62fdc0ee83c70369041626e81051f5106e65fa932717ed0206035800107f2020413581b917ea09d40eecbff17ee334c5f941b997fe02e45fb408197fe0ce41dc91ef20fa2fdc1f180b917e901ae0dc8bf50102082403583b90af209ca035cbff179a01ac0ee420997fe2fe45fd82b517ed077615d8b8c8103020419c8bff179a01ac15d81b917ea1dfc21b814317fa1e649138df51a5a23943d38bad1a920e148f783e3245d02065ff8bcd00d60aec5cd8bff179a489c47287a7105a09ac52b406b83722fd439b8bcd0b2607741048c3100d6317c22a82f118a901ae27e8bff0d02428c03588e911ce23945a188a310f2190c0408ba501da3172104c59917ed07762c981b917ea060400041b9837206fe2d1859d18a906e65e68bff0e421e1447283c1037206fc1188b30837f2ffc5e682bb0e42) (q (ReplayFast.packedGroup 6 0x144c03582df0c9a0d0c1a2821d007249b41fb804b083a0d1c0e54039817a00e2025d26d07ee3b9c9c88eae80731c3433d832d033e339c03940299dc20ce45e08d9f0741001600185830009001e000800304160834002c1550365000e01e804d000a00043cc8003032a42ec0ce840529ca06f401480b4800700f408e80050f3200b471380070162000400180391d8a06ac0db85231e363d0c0c88a891dfd00e601e811d1c4e4e4477f819103d2077c0e98385072a145428f83691d9a3c6c7a18fb11f123fbc7eb811504ca11b4acf4003807a1e64002802d009a047471380011fa2000c1a483390286136c0918ec5071a3ec47708b85036206f400a81f7178e03fc0b64003807a01ac026910f0ce61e64002802d0096001c0588009014205c415488dd0f52000c0dc812d0a2614840de81a51fde3b141368f1b02d605f41524003807a00b400380050f32002426f8e9f0b8e501c001810d020200543058e88800700f400380ef005a00e4002879909e655cc230935b08f23fcc7d8909d00063342026c03d00021e64a71840d009a0414050404d807a01ac025802d000e02c40028799009a0c4c289959d0371013601e811d005a1e6400281431d8a0d24173806b0096001c058800100123fbc8ea816b232604e47f187d121ee1f7449d92ab1d123bfc07080cf159204b2025c03d005a0014000879909fa14a40ac80631dfe4efc28b8ec4803b00f43034007807a00143cc801d0a5201940dd803d003a14a400280010f3200240258067009a0154036867f230a001c9ad8fb080db00f400e85290f3200040028067009a01540258ca71f62001e01e87990012001c0e28ec504da42ec1a982d080cf00f4032c6071cbd01560258529009a00f43cc800502863b141a48009035e047478d806b00aa0c4cace8feb09ce50ea02ac0090cfe2bfc8ea404d807a14a4303404b807a14a400287990c0e3d0a012c15f0345007600e8001001600f4002879903763d0c0d780012072181a005c03d0f3238f410581bd034a06dc1368e351c5e002c7198bad06920d4c1ac81a88017045410581d303a2393c7168ef7078e06343f687d5272a392c00583891cb6390c09a82f3069201f40da401d807a00140008799001207f400e8007004a397c71987bb0b7a05e472b8159280d0096012802d807a0a22012c03d035e00143cc8eff1d8a3c6c08a8025230a3b3c57f81072ae612147f18fd71fe601347f74025807a01ac3cc81af1e3607f4004867f1fd62df427185131fc63f5c4a785750145007601e8799000a00740d782891cbd007601e814503fa0014000879903ea07cc00e826d03860714084401d807a07f400280010f3200241f18007038e057407d936901da0892003c1fd0382145c3dd4005807a00740e1826d0f32070428b81ab000a001c2c980090286148403585b10a52009479f8f031c7a3ccc0b2811b012e52c424d814d25021f7c2e387eb12da2a441e289ca804b00f42d88529000a00940778c7e804b00f400281610b6214a400e85210282050c3cc80010382145c0d580070012396c7288e9b1c6a11b46c087e7108215c401684f3004a4d74725402d890e4d6c2ee401d807a00140a280070f32002401685b10a524efc74e87c1003a38bc8c28ecf15fe21ec586401d807a00b43cc8007000a00042d88529277e3a74696814505b203bc0258e97032a079473284370039012e294806d1b0100b601e8005000e1e642d88529005a4efc74e402d807a00042d88529000a1e642bb857b277e34b40258ead086e00b484b94090d89012e2bd8577028a347c0338024805b00f40008b83028a1e6468f80251d5a4d7427940258a52066c0a580a10fca0aa40f1880d0636005200ec09502c202841548c7c800b00f40008799000a00740f081ab1d25007601e80050f32007474981c1007a00143cc801d1d263b2c0038ed3001238cc07781c304da145c77d8055004a14842d88ef10a5211b40ff82b30fe61fd476b8e2b2216023437e85711dca005439d86b91e01001601e800700021e64004809901ce00140f581ed1cda39ac0608167022a00b40258aff230a3b3c73e84871d023a2c03285df193e176c73794ad00dd012e01e8799000207ac0038e6d1cd638b407b8d96800b00f43cc8001013239a40f78eed01ce3b2c08a80071da6164c08c9369038a538c13683c717be2f4c5e7804b0d0e124442d84b70009046601e8799000202640038ed301ce3b2c0748e3281ef025c08a8e2b192e1fac9c391af031a0aa41a483c5014103a60778c9e81cf07840f28e68813300f4097800700021e64004809903ce07847698eed1a3e03a40d78e33012a1e3c00a905301ee476c3f887f31df20bcc87b8e2b021a047c76d40c1807a31b42d840b3807a16c204cc03d000e00043cc809903da3b4c76580e9007a1e6464f8ed281330304000800703e2007601e800102b216c2003c03d00021e6410681db03b2073c0ea81bd036e06ec13681191dda39a47498ecb1c6602641e3811501ce2dcc54880150fda1fbc3ea87cb0f7e254405980071dca09fc00e4119807a06f413681bb036e00040e781d903b608343cc82151cca3ad474b8e2f078e046c0738b73152200543f687ef0fc21f2c3df81191d1a001c75682791d45085601e8b810b6106a671f8c911c9505363ca81650fda1f84a58412d8cfe) (ReplayFast.packedGroup 6 0x38c08188471bbd01460288c1c80b7014402c85ab1839016600480050006014e894801d0451014603580670012077403380090b3a1c84614805d028a14a400280670e42002427b915d110623ac1fc84230dd2066434481fd16da03ecab6401980ce02bc00080190006014c028811f028e01ac60e8c2908461a0462040518012019c0298647003201440b7878480a70004027c1590a520d24377401980320fe42a08631046202da00cc009003230a403389e71106024a025c0670b461e0452f8689009d011605a852680870024021810700ce18c43a98613007220cc21580ed00ca20bc02a815f00bd010e02183390eaa18ec31887530d6e1a84354814301da47bc1bc83f5049a3a9c07640438c5618c43a98613008601140af804b18762e74620819917ba1c2438f88e911ce0ccc36d88a304a213d443e8c1d087a016c000404b82be00242cc810f0096435c47287a7054646c40be8bd6809730dc5cc8bd9199e2da2022c0090b32011446a82170eea234c7fd90d7186e2e644178b38808703746148c2317262d8c336804317a6057c4178b32808b30ec59e8b9d1186066201ec579000a160c06140058166001201dc5ab00c500de33c869109de18cc08840338c5e54aca8d931b262d0086010810512ce19aa015c6730012259c7558bd30cd6309c11885d48047304c4b3806c80430824033401d80021d54276870d016a10743ac80bb077a055431c83bb027600740fc80d1000900761dd863902761d54276870d016a107418c875901760ef40aa80210a4e06ac0f8948b019e007403440218eaa13b405a856306fe1c3420e83190eb202ec31c8631077a1cac11685210abe008405982032aa1008639583bb077a1d543ac81550c72007427686310e1a02d405d841d0a4e08b42af80010276069c03484f101650076035801181de00442c981810139004608f80ef00261cac1fc870d2106455400e857902b209d427e855d0abe027c010822d1dde149c0d581c10282070c0f8801113de00ec07f802324da020c6699020804719cc0a4805f21223022010c09f0e5605642bc855f04ea1c34326804504e610e430182e100ea401c34686f502760cb41bf824702ee27bc33381f103620b9200ec01307f2006c03d8231009202da00dc11f22aa006c8ab83370e0e01fa00dc0c117a201b47a582b916c1004e0bd810680231c3431c8365074e1c3c04780890e5603bc08f83f90166056427e855f089a11dc0358eef161a19cc0f881c10386037c01580a726660e7c075833124da01845c9801b00c9001e2778691002603f401b80110a2e070c0db80070286050485d80e30141004600980fd001213bc278801d0276015c0f995050986004200ec72b0e6a1cdc07e86ed0dba02d40048cc70a4e41bc0108c1b003a0d24770837b00a6048c0de85bb1e89007639b872b011603f40048125003a07d41cd82e1037a06ec62b8eeb154a046c08e401d8e6e022c34884050142038c140809d1549004e2778691002607cc0fd81fd041606f40db81bb027601642028ee102d218bc00e80a30142078c071828105b5007602c8ee1080a103405a800909de13c434884df0e1a1c0c11381550ec231d435d85650a26172c00e888b111212ecae5908d105a1e9c7fd803300460b7c3339561013a012a011c6bb09de1a4463a83f900d600243798331071e14ac14582a70552008c90c83cb0226039c73840238012038408c8787138e47fc48e401d843e039411c4013816a13c406b84bf098600dc00980a30d6a1c341b285170a26008c0b484290472040c69f4013898634ec01b801d002500de27784f100b201d404d81f5037a06ec09d811d150a062a009c4c3097e035c05a84f1044e004c28a8513298610a46be80ac802713c411384c30042306c00981b7000e3d12009c2271836002401b93bf002500de05a8d2d1d3a3ab47618ec509b6082c0de81d70e7602f413080f2803b130c05a800909de13c40fe823d00b2101467c801102560b3426d80570142097c15481e32b220052008c5171a760044009c09d1dfd00469c8809d1d89001e00484f10d72121c0e181ab0382058c0008007002607cc08e84c303421eec0ad801500423c746d08f28800f00240e184f1090e058c35c81c103561aac0b98007006e04743a281a10f76004400a400782e6001c35a815509e20012009c1ab03e60404009876302820552009c1ab03e60404595823d0e72070435d86af0d6a1b7c05280a905ce0c1c00e8b57010a004c01e401d8d6a4bf4a79801c814b040426184ef0722035c09e81410436015a01ec0f1094645c48688f20800f148c1b240058006001400480070cfe1cac00084ed024255cc080872b0e1a02d4ae780bb0149009e01e802680bf00f402f4083807a020a096c03d031d044601e8110824b00f40a9411f807a443a02dc03d00b5047601e826c823700f41334119807a098a083c03d1855041601e821881f700f40bf40ef807a0bba076c03d0249039e01e8524813b00f404e40e1807a272a060c03d103502f601e8898816b00f408e40a3807a1e6204cc03d1885025601e8a18811b00f450a407d807a1052039c03d188d01be01e8bde80db00f460f4067807a3122032c03d173d015601e8b3e809b00f464c4039807a30f2002c03d00061cac00084ed000a021c0c08607037e1c3408e85170422)))) (q (q (ReplayFast.packedGroup 6 0x144b381bf0006028c00480110017001400180a3001203740ab8000800f007c60e400580d6041c247800900ce000c0518005025a234c85c88ab00da000413a80030146041c247800900ce001409688d3217222ac036857909fa236c42b867300de00b4048912b2b321b5c21594f70c9a4754040805f01950016083800128f20004a7180bf02be015414680670cea000c0518043001201941f5900d11b6234c3c990b9012201ac8ae81c900da481404c40038012000c00280030012014c00180190012001c035800b0022008c00681830041003690c833711a6041c5e982ab16c5002e0df8002800f000c00581bf000d002e34880030e1a13b433d80c3007a0e94192910302820114a118420800f028400184ed0421000e00380190012000c61380730b3201ac841896722aa435c1fc8781187e1a245b590b518364c9c05c8705019a0f8c61c904f260a00ba003c0070016057c02a80190dfe002408391e111ba0034036809d01910036005819b0001002e00080190dfe1ce400186910012002c050800d2af2184c035915b11b221e40038107001e082c00a873f0c220e9c2b282cc802b1c6c19a400f8e72000c00c8009001602840068691000e041cabc9119045e017a006c739000e002c00180190012028488c832b020e00040068057006e017a006c0070016038400c80090e72028408e8107245e236c42b82c7001a137c35c806b093e10ac2f9805e801b082c0a780070016038400c80090e72000c050922f11b221e433d86910dfe044430990db001a0e9c036820b030d00363a1806d0aca081a005c0070e72000c00c86ff0012002c1f181bd245e236443c800d09e2003c1d386090002061433f85ab00d9003e39c8003001a13c4043800f001607140e181bd07ea0ce4348837904460054aca80d31d6e01f4098952c802b006400583f5000e1bfc18b806f05620152006c00f0032002400583e3245e236443c88db1022070c1fa83390692001c39c80030dfe026c1bc8223002a015c00b808d012a01bc02a8099001a0a3c15886750e3619e4af383171c1e01ac30982130e7e15ac34a401786720de41fa86ff0e6a00cc0148d9f02a2183430990db122e013200ac00b03860ce41bc801907c648bc46c8879000e18bc11b800c801f006400583e3245e236443c81c30672001c39c8003006e112c006c039022e0262005c0070e72000c348811d027e041433d9119001a015c277811100f2122407640078012002c2cc8001000e0274027820e80170064004800b00d6259c84190d7001d002e0058739000e000400a801907c6000c5e9820f0cd60f1c09f9119001a015c75580372049002e005806a802b0f8c0578024801f01ac000800707c642ec38c87390006006437f915b11a63fec3c0868900160f1c14b400b8e32006437f915b11a63fec3c086892002000400383e321761ce4001910116c60b0c33540078e7204740de80190dfe002439c806b22b6236443c8015000216742cc8593023a1c640d881c3038a005c0058835000e06843dd8ec301ee0b12003c739023a07140e180150b260024001800f00021674003801b0211001e0048739000600542ce8001023a07142cc81b10386005c00585bd0b26003c00d80071e2603a4760401b82b22dea005c0190dfe0024035915b11ba1ea439c800b0b963cfc24d85131e65005e2c980090aca16ec2b68ef30f763a7404b9293022a51ca00ac7190032005431f90090f01005600a801900121bfc3bb88d31ff6489c1fc88d910f23f7c34095670e72000c00b861321b6006c5b48b610c5213f45b3806b16c601c4419810b0afe10ac0c483410a0600c401a401b8dfe1ddc4698ffb244e0fe47ef86812ace1ce400080c701b243bc00e80a0802f000400c80090e72000c03586ff0eee234c7fd922707f2236443c88db10ae559c38c8017062e1b148a084df0a7201dc0d684a512d203d441a856b2b8d005e00c80090e72000c00d811d2ace1bfc3bb88d31ff6489c00a8017018e02847ef8681003b03e40a38c19264e309200dc0090e720064001811d2ace1bfc3bb88d31ff6489c00a8017018e028438a806b07f2236c4088fdf0d02192419c907d163e2da45b082b70e261cd4a3a85690162412c5be822d164206b200bc06b07f21a440af82252af20fd42bf832b002e006c009401580321bfc3bb88d31ff6489c1fc8739023a000c34883a7003a184c0de80150cf6057c112957907ea04442bf9527008d005600480190dfe1ddc46c8879074e161c2b6856b0aca007430987190c12234c7fd922711b6215c7ef86812ace1ce408e8003007601ac1fc86ff0e7200fc00a86c509be01dc25280f52b8e26cc4b4831d140100fe141803f021a13bc0208001008f06c47c6403f860206c40e28a0f1d36025c0e68a088077159439c800300120f140508001007e00ec11a867f0b5608045b0403b8006043401d403f8d8a13c401dc4ef0135007637f8197118a231c31f931e8033000400c8003007e159400480b500760a7460e401980120064002c05300090066000803f0aca0064348801d0ec6011c88181330d79011e32b867b024d007601f856500121cac00e95ce807f000400c800900b2016c02884550156056439b819b0d22019c6148b9d17ba2db462085990e3e12541f1926d2232064c01f8d3b208e11242278047040a) (ReplayFast.packedGroup 3 0x36002800917a616640068bd902ea435a006c00517a6000c051800721c204a45e740078002003c0028009001a01ac003811f0411001e00382c300260054006800301461c34021800506ca005e59e80d51739004e00380d90d22000c05180430b061604101801307261b02009c56500d60014004800d0c8e137c2e080131115001e002800d000d005600680030146010c002800900d600541fa820907f202dc024870e802b050c00191670145004e84680c4801f00340028009183a30a4390816f0095003600180a3037e0024035800f000a000c051809d18260374008802b0019004606e8012801f01ac00180a30012)) (q (ReplayFast.packedGroup 2 0x24002800f13ce2174005800d0eca000400381590006028c39485790abe10f403582eb181d003e0058c28801b000c051800104ea001a005c00d02fa000c051800b001e0ccc00980110441004e00380050006028c00485990546334c09b88e516be435c8708b68801f00140048b9316aa166415188e504b9) (q (ReplayFast.packedGroup 1 0xab400080070006028c1dc8043176d000600380050006028c000800b008600241fc811f004e066462088e911461c3427e8579176e036cac580168013) (ReplayFast.packedGroup 0 0x180a3000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33783 : (runProg 6 (evenMask 217) (s33783,get4 s33783 0) p33783).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2604 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4235 := (m.poolC true [22, 50] [2] 0 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 38] [2] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4535 := (m.poolC true [38, 50] [2] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
  have Z5950 := (m.poolC false [63] [48, 60] 0 1 (by decide))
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
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6099 := (m.poolC false [6, 63] [60] 0 0 (by decide))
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
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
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
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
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
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h64 h78 h91 h96 h106 h110 h112 h120
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u110 (R u106 (R u78 Z2381 78) 106) 110)
  have u102 := (R u110 (R u106 (R u78 Z2392 78) 106) 110)
  have u126 := (R u110 (R u106 (R u78 Z2393 78) 106) 110)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s33783 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3493,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z780 u14 14) u15 15),(R (R Z4451 u32 32) u96 96),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R (R (R Z1578 u15 15) u27 27) u32 32),(R (R (R Z5597 u32 32) u96 96) u102 102),(R (R (R Z1578 u15 15) u27 27) u32 32),(R (R (R Z1578 u15 15) u27 27) u32 32)⟩,⟨Z2639,(R Z6626 u64 64),Z2639,Z2639⟩⟩,⟨⟨(R u68 Z166 68),Z3738,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u68 Z1012 68),(R Z4626 u109 109),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1859 68),(R Z5745 u126 126),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2817 53),(R Z7021 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z367 68),(R (R (R Z4071 u15 15) u32 32) u96 96),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1163,(R (R Z5021 u15 15) u109 109),Z1163,Z1163⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6090,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z2948 57),(R Z7292 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4248 u126 126),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u91 Z1370 91),(R (R Z5296 u112 112) u126 126),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u106 Z2282 106),Z6354,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R Z3232 u64 64),(R Z7622 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3581,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z859,(R (R Z4482 u102 102) u109 109),Z859,Z859⟩,⟨(R u65 Z1692 65),(R (R (R (R Z5625 u32 32) u96 96) u109 109) u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2689 u56 56),(R Z6688 u64 64),(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u65 Z207 65),Z3787,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u117 Z1065 117),(R Z4656 u112 112),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z1948 u46 46),(R (R Z5817 u109 109) u112 112),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u120 Z2890 120),Z7104,(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4114 u15 15) u126 126),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1207 u32 32) u56 56),(R (R Z5075 u32 32) u96 96),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R u110 (R u106 Z2180 106) 110),Z6142,(R u110 (R u106 Z2180 106) 110),(R u110 (R u106 Z2180 106) 110)⟩,⟨(R u57 Z3011 57),Z7431,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u78 Z679 78),Z4291,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u91 Z1391 91),(R Z5354 u102 102),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2412,Z6418,Z2412,Z2412⟩,⟨Z3323,(R Z7681 u64 64),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3633,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z915,Z4518,Z915,Z915⟩,⟨Z1782,(R (R (R Z5645 u32 32) u96 96) u126 126),Z1782,Z1782⟩,⟨(R u53 Z2724 53),Z6815,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z281,Z3837,Z281,Z281⟩,⟨Z1107,(R Z4704 u126 126),Z1107,Z1107⟩,⟨Z2008,(R Z5950 u64 64),Z2008,Z2008⟩,⟨(R u120 Z2908 120),(R Z7162 u64 64),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),Z4154,(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5130 u102 102) u109 109),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2215,Z6222,Z2215,Z2215⟩,⟨(R Z3075 u64 64),Z7486,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u110 (R u78 Z696 78) 110),(R Z4391 u109 109),(R u110 (R u78 Z696 78) 110),(R u110 (R u78 Z696 78) 110)⟩,⟨Z1436,(R (R Z5395 u109 109) u126 126),Z1436,Z1436⟩,⟨(R (R Z2475 u46 46) u64 64),Z6486,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3378,(R Z7768 u64 64),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3690,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u4 Z973 4),(R Z4592 u109 109),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1818,(R (R (R Z5691 u102 102) u112 112) u126 126),Z1818,Z1818⟩,⟨(R u117 Z2747 117),(R Z6883 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z332,Z3880,Z332,Z332⟩,⟨Z1126,(R Z4947 u15 15),Z1126,Z1126⟩,⟨Z2031,Z6018,Z2031,Z2031⟩,⟨(R u121 Z2932 121),Z7243,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4192,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1313,(R (R Z5238 u32 32) u96 96),Z1313,Z1313⟩,⟨Z2240,(R Z6290 u64 64),Z2240,Z2240⟩,⟨Z3102,(R Z7566 u64 64),Z3102,Z3102⟩⟩,⟨⟨Z744,(R (R Z4434 u32 32) u96 96),Z744,Z744⟩,⟨Z1499,(R Z5534 u109 109),Z1499,Z1499⟩,⟨Z2581,Z6546,Z2581,Z2581⟩,⟨Z3425,(R Z7826 u64 64),Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3501,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z784 u14 14) u32 32),(R (R Z4459 u32 32) u96 96),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1593,(R (R Z5602 u32 32) u96 96),Z1593,Z1593⟩,⟨Z2659,Z6642,Z2659,Z2659⟩⟩,⟨⟨(R u68 Z170 68),Z3758,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1018,(R Z4638 u109 109),Z1018,Z1018⟩,⟨(R u68 Z1864 68),(R Z5790 u109 109),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2821 53),(R Z7035 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4078 u15 15),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1174,(R (R (R Z5029 u15 15) u109 109) u112 112),Z1174,Z1174⟩,⟨(R u106 Z2164 106),(R Z6099 u64 64),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z2955 57),(R Z7342 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z599,Z4258,Z599,Z599⟩,⟨(R u91 Z1375 91),Z5329,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2313,Z6370,Z2313,Z2313⟩,⟨Z3237,(R Z7631 u64 64),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3587,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z882,(R (R Z4488 u102 102) u112 112),Z882,Z882⟩,⟨Z1706,(R (R (R (R Z5630 u32 32) u96 96) u109 109) u126 126),Z1706,Z1706⟩,⟨(R u120 Z2693 120),(R Z6710 u64 64),(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u65 Z214 65),Z3795,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1076,(R Z4670 u112 112),Z1076,Z1076⟩,⟨Z1981,(R (R Z5826 u109 109) u126 126),Z1981,Z1981⟩,⟨(R u120 Z2896 120),Z7122,(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4120 u15 15),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u120 Z1218 120),(R Z5081 u112 112),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2189,Z6162,Z2189,Z2189⟩,⟨(R u121 Z3028 121),(R Z7443 u64 64),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u78 Z684 78),Z4303,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1409,(R Z5360 u102 102),Z1409,Z1409⟩,⟨Z2444,Z6438,Z2444,Z2444⟩,⟨Z3337,Z7694,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z88,Z3642,Z88,Z88⟩,⟨(R Z938 u27 27),(R Z4526 u112 112),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1796,(R (R (R Z5652 u32 32) u96 96) u126 126),Z1796,Z1796⟩,⟨(R u53 Z2729 53),Z6836,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z306 u15 15),Z3860,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1114,(R Z4722 u126 126),Z1114,Z1114⟩,⟨Z2013,Z5966,Z2013,Z2013⟩,⟨(R u57 Z2914 57),Z7185,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4162 u112 112),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1288,(R Z5158 u112 112),Z1288,Z1288⟩,⟨Z2221,(R Z6232 u64 64),Z2221,Z2221⟩,⟨Z3087,(R Z7500 u64 64),Z3087,Z3087⟩⟩,⟨⟨Z732,(R Z4414 u126 126),Z732,Z732⟩,⟨Z1452,Z5405,Z1452,Z1452⟩,⟨(R Z2479 u64 64),(R Z6492 u64 64),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3385,(R Z7786 u64 64),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3718,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u4 Z982 4),Z4600,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1828 4),Z5719,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2751 117),(R Z6916 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3884,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1134,(R (R (R (R Z4979 u15 15) u32 32) u96 96) u102 102),Z1134,Z1134⟩,⟨(R Z2053 u56 56),Z6030,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2936 121),(R Z7256 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4203 u32 32) u96 96),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1317,(R (R Z5242 u32 32) u96 96),Z1317,Z1317⟩,⟨Z2248,Z6302,Z2248,Z2248⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7577 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z748,(R (R (R Z4438 u32 32) u96 96) u109 109),Z748,Z748⟩,⟨Z1509,(R (R Z5559 u109 109) u112 112),Z1509,Z1509⟩,⟨Z2602,Z6564,Z2602,Z2602⟩,⟨Z3441,(R Z7836 u64 64),Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3531,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z811,(R (R (R Z4463 u32 32) u96 96) u126 126),Z811,Z811⟩,⟨(R u91 Z1598 91),(R (R Z5607 u32 32) u96 96),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2665,Z6654,Z2665,Z2665⟩⟩,⟨⟨(R u68 Z174 68),Z3762,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u53 Z1036 53),(R Z4646 u109 109),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u53 Z1885 53),(R Z5795 u109 109),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u120 (R u117 Z2835 117) 120),Z7050,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨Z387,(R (R Z4092 u15 15) u109 109),Z387,Z387⟩,⟨Z1179,(R (R Z5035 u15 15) u109 109),Z1179,Z1179⟩,⟨(R u106 Z2171 106),Z6110,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u121 (R u106 Z2980 106) 121),Z7380,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u78 Z626 78),(R Z4266 u102 102),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u91 Z1379 91),(R (R Z5343 u32 32) u96 96),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2321,Z6390,Z2321,Z2321⟩,⟨Z3259,Z7649,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3594,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z891,(R Z4494 u102 102),Z891,Z891⟩,⟨Z1735,(R (R (R Z5635 u32 32) u96 96) u112 112),Z1735,Z1735⟩,⟨(R u120 Z2703 120),Z6761,(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨Z228,Z3801,Z228,Z228⟩,⟨Z1090,Z4682,Z1090,Z1090⟩,⟨Z1990,(R (R Z5841 u112 112) u126 126),Z1990,Z1990⟩,⟨(R u120 Z2900 120),(R Z7136 u64 64),(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨(R Z461 u14 14),Z4128,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1235,(R (R (R Z5115 u32 32) u96 96) u102 102),Z1235,Z1235⟩,⟨Z2198,Z6178,Z2198,Z2198⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7466,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u110 (R u78 Z688 78) 110),(R (R Z4370 u32 32) u96 96),(R u110 (R u78 Z688 78) 110),(R u110 (R u78 Z688 78) 110)⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z5371 u126 126),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R (R Z2448 u109 109) u112 112),(R Z6448 u64 64),(R (R Z2448 u109 109) u112 112),(R (R Z2448 u109 109) u112 112)⟩,⟨Z3353,(R Z7731 u64 64),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3649,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u91 Z945 91),Z4534,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨Z1803,(R Z5677 u102 102),Z1803,Z1803⟩,⟨(R u117 Z2738 117),(R Z6862 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z316,Z3868,Z316,Z316⟩,⟨Z1118,(R Z4731 u126 126),Z1118,Z1118⟩,⟨Z2023,Z5982,Z2023,Z2023⟩,⟨(R u57 Z2920 57),Z7199,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u91 Z529 91),Z4167,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1299,(R Z5171 u109 109),Z1299,Z1299⟩,⟨Z2228,Z6250,Z2228,Z2228⟩,⟨Z3094,Z7520,Z3094,Z3094⟩⟩,⟨⟨Z736,(R (R (R Z4421 u32 32) u96 96) u102 102),Z736,Z736⟩,⟨Z1474,(R (R Z5512 u32 32) u96 96),Z1474,Z1474⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6510,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3412,(R Z7795 u64 64),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3725,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u4 Z989 4),Z4612,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1836 4),(R (R Z5725 u109 109) u112 112),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2760 53),Z6968,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3910,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1143,(R (R (R (R Z4984 u15 15) u32 32) u96 96) u112 112),Z1143,Z1143⟩,⟨(R u120 Z2066 120),Z6046,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u121 Z2940 121),(R Z7271 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4220,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1328,Z5259,Z1328,Z1328⟩,⟨(R Z2266 u42 42),Z6322,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7594,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z752,(R (R (R Z4442 u32 32) u96 96) u112 112),Z752,Z752⟩,⟨(R u78 Z1532 78),Z5572,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2608,Z6578,Z2608,Z2608⟩,⟨Z3469,(R Z7848 u64 64),Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3548,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z840 65),(R (R Z4467 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1663 1),(R (R Z5620 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2670,(R Z6672 u64 64),Z2670,Z2670⟩⟩,⟨⟨(R u1 Z186 1),Z3778,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u117 Z1058 117),(R Z4650 u112 112),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1931,Z5806,Z1931,Z1931⟩,⟨(R u117 Z2845 117),Z7071,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4100 u15 15),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1203 u32 32),(R Z5042 u15 15),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u106 Z2176 106),Z6126,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 Z3000 57),Z7395,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4284 u109 109),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u91 Z1387 91),(R (R Z5347 u32 32) u96 96),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2404,Z6402,Z2404,Z2404⟩,⟨(R (R (R Z3313 u96 96) u112 112) u126 126),Z7670,(R (R (R Z3313 u96 96) u112 112) u126 126),(R (R (R Z3313 u96 96) u112 112) u126 126)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3611,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z908,(R (R Z4506 u102 102) u126 126),Z908,Z908⟩,⟨(R u106 Z1752 106),(R (R Z5640 u32 32) u96 96),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u120 Z2709 120),Z6785,(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨(R Z254 u14 14),Z3823,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1101,Z4698,Z1101,Z1101⟩,⟨Z2003,(R Z5866 u126 126),Z2003,Z2003⟩,⟨(R u120 Z2904 120),(R Z7151 u64 64),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R (R Z4140 u32 32) u96 96),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z5122 u32 32) u96 96),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2210,Z6202,Z2210,Z2210⟩,⟨Z3052,Z7476,Z3052,Z3052⟩⟩,⟨⟨(R u78 Z692 78),(R Z4376 u102 102),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u91 Z1424 91),Z5387,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2459,Z6466,Z2459,Z2459⟩,⟨Z3372,(R Z7753 u64 64),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3682,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u91 Z958 91),(R Z4548 u126 126),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1814,(R (R Z5684 u102 102) u109 109),Z1814,Z1814⟩,⟨(R u117 Z2742 117),Z6875,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z327,Z3876,Z327,Z327⟩,⟨Z1122,(R Z4921 u15 15),Z1122,Z1122⟩,⟨Z2027,Z5998,Z2027,Z2027⟩,⟨(R u57 Z2928 57),Z7224,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u91 Z538 91),Z4180,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨Z1305,Z5202,Z1305,Z1305⟩,⟨Z2236,Z6270,Z2236,Z2236⟩,⟨Z3098,(R Z7538 u64 64),Z3098,Z3098⟩⟩,⟨⟨Z740,(R (R Z4426 u32 32) u96 96),Z740,Z740⟩,⟨Z1495,(R (R Z5516 u32 32) u96 96),Z1495,Z1495⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6530 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3418,(R Z7817 u64 64),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3732,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u68 Z1004 68),Z4619,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1851 68),(R (R Z5736 u112 112) u126 126),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u120 (R u117 Z2780 117) 120),Z6998,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4067 u15 15),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1158,(R (R (R (R Z4989 u15 15) u32 32) u96 96) u126 126),Z1158,Z1158⟩,⟨(R u57 Z2100 57),Z6066,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2944 121),(R Z7282 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4230,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1338,(R Z5286 u109 109),Z1338,Z1338⟩,⟨(R u106 Z2271 106),Z6342,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R (R Z3181 u46 46) u64 64),Z7609,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z756,(R (R Z4446 u32 32) u96 96),Z756,Z756⟩,⟨Z1553,(R (R (R (R Z5591 u32 32) u96 96) u102 102) u112 112),Z1553,Z1553⟩,⟨Z2613,Z6606,Z2613,Z2613⟩,Z3486⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3495,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R (R Z781 u14 14) u15 15) u32 32),(R (R Z4452 u32 32) u96 96),(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨(R u91 Z1590 91),(R (R Z5599 u32 32) u96 96),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2646,(R Z6628 u64 64),Z2646,Z2646⟩⟩,⟨⟨(R u68 Z167 68),Z3739,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u68 Z1013 68),(R Z4628 u109 109),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1860 68),(R Z5750 u126 126),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2818 53),(R Z7026 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z371 68),(R (R (R Z4072 u15 15) u32 32) u96 96),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1164,(R (R Z5022 u15 15) u112 112),Z1164,Z1164⟩,⟨(R u121 Z2123 121),Z6094,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2950 57),(R Z7306 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4250,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u91 Z1372 91),(R Z5305 u126 126),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u106 Z2284 106),Z6358,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R Z3233 u64 64),Z7624,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3583,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z864,(R (R Z4484 u102 102) u109 109),Z864,Z864⟩,⟨(R u65 Z1698 65),(R (R (R Z5626 u32 32) u96 96) u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2690,Z6702,Z2690,Z2690⟩⟩,⟨⟨(R u65 Z208 65),Z3789,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u117 Z1067 117),(R (R Z4665 u112 112) u126 126),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1949 u46 46),(R (R (R Z5821 u109 109) u112 112) u126 126),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u120 Z2891 120),(R Z7106 u64 64),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4116 u15 15) u126 126),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1208 u32 32) u56 56),(R Z5076 u102 102),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨(R u110 (R u106 Z2181 106) 110),Z6146,(R u110 (R u106 Z2181 106) 110),(R u110 (R u106 Z2181 106) 110)⟩,⟨(R u57 Z3013 57),(R Z7433 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u78 Z681 78),Z4292,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u91 Z1392 91),(R (R Z5355 u102 102) u109 109),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2413,Z6422,Z2413,Z2413⟩,⟨Z3325,Z7685,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3635,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z916,Z4520,Z916,Z916⟩,⟨Z1787,(R (R Z5646 u32 32) u96 96),Z1787,Z1787⟩,⟨(R u53 Z2725 53),(R Z6817 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z302 u15 15),Z3854,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1108,Z4706,Z1108,Z1108⟩,⟨Z2010,Z5954,Z2010,Z2010⟩,⟨(R u120 Z2909 120),(R Z7166 u64 64),(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨(R u106 (R u78 Z485 78) 106),Z4156,(R u106 (R u78 Z485 78) 106),(R u106 (R u78 Z485 78) 106)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5131 u102 102) u112 112),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2216,Z6224,Z2216,Z2216⟩,⟨(R Z3077 u64 64),(R Z7487 u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u110 (R u78 Z697 78) 110),(R Z4392 u109 109),(R u110 (R u78 Z697 78) 110),(R u110 (R u78 Z697 78) 110)⟩,⟨(R Z1446 u96 96),(R Z5396 u109 109),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R Z2476 u46 46),(R Z6489 u64 64),(R Z2476 u46 46),(R Z2476 u46 46)⟩,⟨Z3380,(R Z7775 u64 64),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3691,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u4 Z976 4),(R Z4594 u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1822 4),(R (R Z5707 u102 102) u126 126),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2748 117),Z6898,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z333,Z3881,Z333,Z333⟩,⟨Z1127,(R (R Z4950 u15 15) u126 126),Z1127,Z1127⟩,⟨Z2032,Z6022,Z2032,Z2032⟩,⟨(R u121 Z2933 121),Z7245,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4198,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1314,(R (R (R Z5239 u32 32) u96 96) u109 109),Z1314,Z1314⟩,⟨Z2241,(R Z6292 u64 64),Z2241,Z2241⟩,⟨Z3103,Z7567,Z3103,Z3103⟩⟩,⟨⟨Z745,(R (R Z4435 u32 32) u96 96),Z745,Z745⟩,⟨Z1500,(R Z5551 u109 109),Z1500,Z1500⟩,⟨Z2582,Z6550,Z2582,Z2582⟩,⟨Z3427,(R Z7831 u64 64),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3503,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u78 Z785 78),(R (R Z4460 u32 32) u96 96),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1595,(R (R Z5603 u32 32) u96 96),Z1595,Z1595⟩,⟨Z2660,Z6646,Z2660,Z2660⟩⟩,⟨⟨(R u68 Z171 68),Z3759,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1023,(R Z4640 u109 109),Z1023,Z1023⟩,⟨Z1871,(R Z5791 u109 109),Z1871,Z1871⟩,⟨(R u53 Z2822 53),(R Z7036 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4080 u15 15),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1176,(R (R Z5030 u15 15) u109 109),Z1176,Z1176⟩,⟨(R u106 Z2166 106),(R Z6100 u64 64),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 Z2974 121),Z7350,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z619,(R (R Z4262 u32 32) u96 96),Z619,Z619⟩,⟨(R u91 Z1376 91),Z5331,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R Z2316 u46 46),Z6374,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3243,Z7640,Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3589,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z885,(R Z4490 u102 102),Z885,Z885⟩,⟨Z1712,(R (R (R Z5631 u32 32) u96 96) u109 109),Z1712,Z1712⟩,⟨(R u120 Z2697 120),(R Z6712 u64 64),(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨(R u65 Z218 65),Z3797,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1081,(R Z4672 u112 112),Z1081,Z1081⟩,⟨Z1982,(R (R Z5830 u109 109) u126 126),Z1982,Z1982⟩,⟨(R u120 Z2897 120),Z7123,(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨(R u65 Z431 65),Z4122,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u120 Z1221 120),Z5087,(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z2191,(R Z6166 u64 64),Z2191,Z2191⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7452 u64 64),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u110 (R u78 Z685 78) 110),(R Z4308 u126 126),(R u110 (R u78 Z685 78) 110),(R u110 (R u78 Z685 78) 110)⟩,⟨(R (R Z1415 u27 27) u32 32),Z5367,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2445,Z6440,Z2445,Z2445⟩,⟨Z3341,(R Z7696 u64 64),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3644,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z940,(R Z4528 u112 112),Z940,Z940⟩,⟨Z1797,(R (R Z5656 u102 102) u112 112),Z1797,Z1797⟩,⟨(R u53 Z2735 53),(R Z6838 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z307 u15 15),Z3861,(R Z307 u15 15),(R Z307 u15 15)⟩,⟨Z1115,(R Z4724 u126 126),Z1115,Z1115⟩,⟨Z2016,Z5970,Z2016,Z2016⟩,⟨(R u57 Z2916 57),(R Z7187 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R Z4163 u112 112),(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨Z1290,Z5164,Z1290,Z1290⟩,⟨Z2222,Z6234,Z2222,Z2222⟩,⟨Z3088,Z7501,Z3088,Z3088⟩⟩,⟨⟨Z733,Z4418,Z733,Z733⟩,⟨Z1469,Z5409,Z1469,Z1469⟩,⟨(R (R Z2480 u46 46) u64 64),Z6494,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3386,Z7788,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3719,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u4 Z984 4),Z4602,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1831 4),Z5720,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2752 117),(R Z6931 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3885,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1135,(R (R (R Z4980 u15 15) u32 32) u96 96),Z1135,Z1135⟩,⟨(R Z2055 u56 56),Z6034,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2937 121),Z7262,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4204 u32 32) u96 96),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1319,(R (R Z5244 u32 32) u96 96),Z1319,Z1319⟩,⟨Z2259,Z6306,Z2259,Z2259⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7585,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z749,(R (R (R Z4439 u32 32) u96 96) u109 109),Z749,Z749⟩,⟨Z1518,(R Z5563 u109 109),Z1518,Z1518⟩,⟨Z2604,(R Z6566 u64 64),Z2604,Z2604⟩,⟨Z3443,(R Z7841 u64 64),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3534,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z814 1),(R (R (R Z4464 u32 32) u96 96) u126 126),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1599,(R (R (R Z5617 u32 32) u96 96) u109 109),Z1599,Z1599⟩,⟨Z2666,Z6662,Z2666,Z2666⟩⟩,⟨⟨Z175,Z3763,Z175,Z175⟩,⟨(R u53 Z1038 53),(R Z4647 u109 109),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1909 117),(R Z5796 u112 112),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u120 (R u117 Z2836 117) 120),(R Z7052 u64 64),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4094 u15 15) u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1180,(R (R Z5036 u15 15) u112 112),Z1180,Z1180⟩,⟨(R u110 (R u106 Z2173 106) 110),Z6114,(R u110 (R u106 Z2173 106) 110),(R u110 (R u106 Z2173 106) 110)⟩,⟨(R u121 Z2981 121),(R Z7387 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u78 Z627 78),(R Z4268 u102 102),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R u91 Z1381 91),(R (R (R Z5344 u32 32) u96 96) u109 109),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2401,Z6394,Z2401,Z2401⟩,⟨Z3260,(R Z7651 u64 64),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3596,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z899,(R Z4496 u102 102),Z899,Z899⟩,⟨(R Z1736 u42 42),(R (R (R (R Z5636 u32 32) u96 96) u112 112) u126 126),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u120 Z2704 120),(R Z6763 u64 64),(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨(R Z249 u14 14),Z3803,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1093,Z4683,Z1093,Z1093⟩,⟨Z1995,(R Z5842 u112 112),Z1995,Z1995⟩,⟨(R u120 Z2901 120),Z7142,(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4134,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R u57 Z1242 57),(R (R (R Z5119 u32 32) u96 96) u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2204,Z6186,Z2204,Z2204⟩,⟨(R u121 Z3039 121),(R Z7467 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u78 Z689 78),(R (R Z4371 u32 32) u96 96),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R Z1420 u32 32),(R Z5382 u109 109),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R (R Z2449 u109 109) u112 112),Z6450,(R (R Z2449 u109 109) u112 112),(R (R Z2449 u109 109) u112 112)⟩,⟨Z3355,Z7738,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3651,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u91 Z948 91),Z4535,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1805,(R (R Z5678 u102 102) u126 126),Z1805,Z1805⟩,⟨(R u117 Z2739 117),Z6866,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z317,Z3873,Z317,Z317⟩,⟨Z1119,(R Z4732 u126 126),Z1119,Z1119⟩,⟨Z2024,Z5986,Z2024,Z2024⟩,⟨(R u57 Z2921 57),(R Z7201 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u91 Z531 91),Z4170,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1300,(R Z5177 u112 112),Z1300,Z1300⟩,⟨Z2230,Z6254,Z2230,Z2230⟩,⟨Z3095,Z7528,Z3095,Z3095⟩⟩,⟨⟨Z737,(R (R (R Z4422 u32 32) u96 96) u102 102),Z737,Z737⟩,⟨Z1475,(R (R (R Z5513 u32 32) u96 96) u109 109),Z1475,Z1475⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6514,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3413,(R Z7796 u64 64),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3726,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u4 Z990 4),(R Z4614 u126 126),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1837 4),(R (R Z5730 u109 109) u126 126),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2761 53),(R Z6970 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z3922 u32 32) u96 96),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1146,(R (R (R Z4985 u15 15) u32 32) u96 96),Z1146,Z1146⟩,⟨(R (R Z2078 u102 102) u112 112),Z6050,(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,⟨(R u121 Z2941 121),Z7275,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4223 u109 109),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1331,Z5263,Z1331,Z1331⟩,⟨Z2267,Z6326,Z2267,Z2267⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7596 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z753,(R (R (R Z4443 u32 32) u96 96) u112 112),Z753,Z753⟩,⟨(R u78 Z1534 78),(R (R (R Z5587 u32 32) u96 96) u102 102),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2609,(R Z6597 u64 64),Z2609,Z2609⟩,⟨Z3470,(R Z7852 u64 64),Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3550,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z843 65),(R (R Z4468 u32 32) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1672 1),(R (R Z5622 u32 32) u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2674,Z6678,Z2674,Z2674⟩⟩,⟨⟨(R u1 Z193 1),Z3780,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R u117 Z1059 117),(R Z4652 u112 112),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1937,(R Z5809 u126 126),Z1937,Z1937⟩,⟨(R u117 Z2846 117),Z7077,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4102 u15 15),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1204 u32 32) u56 56),(R (R Z5049 u15 15) u126 126),(R (R Z1204 u32 32) u56 56),(R (R Z1204 u32 32) u56 56)⟩,⟨(R u106 Z2177 106),Z6130,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z3001 57),(R Z7396 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z637,(R Z4287 u112 112),Z637,Z637⟩,⟨(R u91 Z1388 91),(R (R Z5349 u32 32) u96 96),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2406,Z6406,Z2406,Z2406⟩,⟨Z3317,(R Z7672 u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3613,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z911,(R (R Z4508 u102 102) u126 126),Z911,Z911⟩,⟨(R Z1761 u102 102),(R (R (R Z5641 u32 32) u96 96) u126 126),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u120 Z2710 120),Z6790,(R u120 Z2710 120),(R u120 Z2710 120)⟩⟩,⟨⟨(R u78 Z262 78),Z3830,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1103,Z4700,Z1103,Z1103⟩,⟨Z2004,(R Z5868 u126 126),Z2004,Z2004⟩,⟨(R u120 Z2905 120),Z7155,(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4142 u102 102),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u121 Z1268 121),(R (R Z5124 u32 32) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2212,Z6206,Z2212,Z2212⟩,⟨Z3072,(R Z7478 u64 64),Z3072,Z3072⟩⟩,⟨⟨(R u110 (R u78 Z693 78) 110),Z4387,(R u110 (R u78 Z693 78) 110),(R u110 (R u78 Z693 78) 110)⟩,⟨(R u91 Z1429 91),Z5389,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2461,Z6470,Z2461,Z2461⟩,⟨Z3373,(R Z7758 u64 64),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3684,(R u4 Z143 4),(R u4 Z143 4)⟩,⟨(R u91 Z961 91),Z4550,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1815,(R (R (R Z5685 u102 102) u109 109) u126 126),Z1815,Z1815⟩,⟨(R u117 Z2743 117),(R Z6877 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z328,Z3877,Z328,Z328⟩,⟨Z1123,(R (R (R Z4924 u15 15) u32 32) u96 96),Z1123,Z1123⟩,⟨Z2028,Z6002,Z2028,Z2028⟩,⟨(R u57 Z2929 57),(R Z7226 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z541,(R Z4182 u126 126),Z541,Z541⟩,⟨Z1309,(R (R Z5222 u32 32) u96 96),Z1309,Z1309⟩,⟨Z2237,Z6274,Z2237,Z2237⟩,⟨Z3099,Z7549,Z3099,Z3099⟩⟩,⟨⟨Z741,(R (R Z4427 u32 32) u96 96),Z741,Z741⟩,⟨Z1496,(R (R Z5518 u32 32) u96 96),Z1496,Z1496⟩,⟨Z2560,(R Z6532 u64 64),Z2560,Z2560⟩,⟨Z3420,Z7820,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3733,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u68 Z1006 68),Z4620,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1853 68),(R Z5737 u112 112),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u120 (R u117 Z2783 117) 120),(R Z7000 u64 64),(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4068 u15 15),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1160,(R (R (R Z4990 u15 15) u32 32) u96 96),Z1160,Z1160⟩,⟨(R u57 Z2102 57),Z6070,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2945 121),(R Z7286 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4235,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1339,(R Z5287 u109 109),Z1339,Z1339⟩,⟨(R u106 Z2272 106),(R Z6346 u64 64),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R (R Z3182 u46 46) u64 64),Z7615,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z757,(R (R Z4448 u32 32) u96 96),Z757,Z757⟩,⟨Z1568,(R (R (R Z5592 u32 32) u96 96) u102 102),Z1568,Z1568⟩,⟨Z2623,Z6610,Z2623,Z2623⟩,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3498,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R (R Z782 u14 14) u15 15) u32 32),(R (R Z4457 u32 32) u96 96),(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨(R u91 Z1591 91),(R (R (R Z5600 u32 32) u96 96) u109 109),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2649,Z6630,Z2649,Z2649⟩⟩,⟨⟨(R u68 Z168 68),Z3741,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u68 Z1015 68),(R Z4630 u109 109),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1862 68),(R Z5752 u126 126),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2819 53),Z7028,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4074 u15 15) u102 102),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1167,(R (R Z5027 u15 15) u126 126),Z1167,Z1167⟩,⟨(R u121 Z2125 121),(R Z6097 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2951 57),Z7317,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4251,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u91 Z1373 91),(R Z5310 u126 126),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2293 u112 112),Z6362,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨(R Z3234 u64 64),(R Z7626 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3585,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z873,(R (R Z4486 u102 102) u112 112),Z873,Z873⟩,⟨(R u65 Z1700 65),(R (R (R Z5627 u32 32) u96 96) u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2691 u56 56),(R Z6706 u64 64),(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u65 Z212 65),Z3793,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u117 Z1069 117),(R (R Z4666 u112 112) u126 126),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1950 u46 46),(R (R Z5822 u109 109) u112 112),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u120 Z2892 120),(R Z7117 u64 64),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4118 u15 15),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u120 Z1212 120),Z5077,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u106 Z2182 106),Z6150,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 Z3026 121),Z7439,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u110 (R u78 Z682 78) 110),Z4294,(R u110 (R u78 Z682 78) 110),(R u110 (R u78 Z682 78) 110)⟩,⟨(R u91 Z1393 91),(R (R Z5356 u102 102) u112 112),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2415,Z6426,Z2415,Z2415⟩,⟨Z3327,(R Z7686 u64 64),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3637,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z917,(R Z4522 u109 109),Z917,Z917⟩,⟨Z1788,(R (R (R Z5650 u32 32) u96 96) u126 126),Z1788,Z1788⟩,⟨(R u53 Z2726 53),Z6826,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R Z303 u15 15),Z3858,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1110,Z4707,Z1110,Z1110⟩,⟨Z2011,Z5958,Z2011,Z2011⟩,⟨(R u120 Z2910 120),(R Z7171 u64 64),(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨Z493,(R Z4158 u109 109),Z493,Z493⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5146 u126 126),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2219,Z6226,Z2219,Z2219⟩,⟨(R Z3078 u64 64),(R Z7488 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u110 (R u78 Z698 78) 110),(R Z4393 u112 112),(R u110 (R u78 Z698 78) 110),(R u110 (R u78 Z698 78) 110)⟩,⟨Z1447,(R Z5397 u112 112),Z1447,Z1447⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6490 u64 64),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3382,Z7779,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3692,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R u4 Z978 4),(R Z4596 u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1825 4),(R Z5717 u109 109),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2749 117),(R Z6900 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z334,Z3882,Z334,Z334⟩,⟨Z1128,(R Z4951 u15 15),Z1128,Z1128⟩,⟨Z2035,(R Z6026 u64 64),Z2035,Z2035⟩,⟨(R u121 Z2934 121),(R Z7247 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4200,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1315,(R (R (R Z5240 u32 32) u96 96) u112 112),Z1315,Z1315⟩,⟨Z2242,Z6294,Z2242,Z2242⟩,⟨Z3104,Z7575,Z3104,Z3104⟩⟩,⟨⟨Z746,(R (R Z4436 u32 32) u96 96),Z746,Z746⟩,⟨Z1505,(R Z5552 u112 112),Z1505,Z1505⟩,⟨Z2585,Z6558,Z2585,Z2585⟩,⟨Z3428,(R Z7832 u64 64),Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3505,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u78 Z786 78),(R (R (R Z4461 u32 32) u96 96) u126 126),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u91 Z1596 91),(R (R Z5605 u32 32) u96 96),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2661,(R Z6650 u64 64),Z2661,Z2661⟩⟩,⟨⟨(R u68 Z172 68),Z3760,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u53 Z1027 53),(R (R Z4642 u109 109) u126 126),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u53 Z1874 53),(R Z5793 u109 109),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u120 (R u117 Z2833 117) 120),Z7038,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4088 u15 15),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1177,(R (R Z5031 u15 15) u109 109),Z1177,Z1177⟩,⟨(R u110 (R u106 Z2167 106) 110),Z6102,(R u110 (R u106 Z2167 106) 110),(R u110 (R u106 Z2167 106) 110)⟩,⟨(R u121 (R u106 Z2975 106) 121),(R Z7361 u64 64),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R (R Z4263 u32 32) u96 96),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u91 Z1377 91),(R (R (R Z5340 u32 32) u96 96) u102 102),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R Z2318 u46 46),Z6378,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3247,Z7641,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3591,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z887,(R Z4491 u102 102),Z887,Z887⟩,⟨Z1724,(R (R (R Z5632 u32 32) u96 96) u112 112),Z1724,Z1724⟩,⟨(R u120 Z2698 120),(R Z6730 u64 64),(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨(R u65 Z219 65),Z3799,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1087,Z4674,Z1087,Z1087⟩,⟨Z1984,(R (R Z5835 u109 109) u126 126),Z1984,Z1984⟩,⟨(R u120 Z2898 120),(R Z7127 u64 64),(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨Z436,Z4126,Z436,Z436⟩,⟨(R u120 Z1224 120),(R (R Z5102 u32 32) u96 96),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2194,(R Z6168 u64 64),Z2194,Z2194⟩,⟨(R u121 Z3036 121),(R Z7460 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u78 Z686 78),Z4310,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R (R Z1416 u27 27) u32 32),Z5368,(R (R Z1416 u27 27) u32 32),(R (R Z1416 u27 27) u32 32)⟩,⟨Z2446,Z6442,Z2446,Z2446⟩,⟨Z3351,Z7702,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3645,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z941 u27 27),Z4530,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1799,(R Z5674 u102 102),Z1799,Z1799⟩,⟨(R u53 Z2736 53),(R Z6847 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z311,Z3862,Z311,Z311⟩,⟨Z1116,Z4728,Z1116,Z1116⟩,⟨Z2021,Z5974,Z2021,Z2021⟩,⟨(R u57 Z2917 57),Z7191,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R Z519 u15 15) u27 27),(R Z4164 u112 112),(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨Z1293,(R (R Z5165 u109 109) u112 112),Z1293,Z1293⟩,⟨Z2224,Z6242,Z2224,Z2224⟩,⟨Z3092,Z7510,Z3092,Z3092⟩⟩,⟨⟨Z734,Z4419,Z734,Z734⟩,⟨Z1472,(R (R (R Z5509 u32 32) u96 96) u102 102),Z1472,Z1472⟩,⟨Z2507,Z6502,Z2507,Z2507⟩,⟨Z3388,(R Z7790 u64 64),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3721,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u4 Z986 4),Z4604,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1833 4),(R Z5723 u126 126),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2758 53),(R Z6945 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3886,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1137,(R (R (R Z4982 u15 15) u32 32) u96 96),Z1137,Z1137⟩,⟨(R Z2056 u56 56),Z6038,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u121 Z2938 121),(R Z7264 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z563 4),Z4218,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1325,(R (R (R Z5245 u32 32) u96 96) u126 126),Z1325,Z1325⟩,⟨Z2261,Z6310,Z2261,Z2261⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7586,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z750,(R (R (R Z4440 u32 32) u96 96) u109 109),Z750,Z750⟩,⟨(R (R Z1521 u14 14) u32 32),(R (R Z5564 u109 109) u126 126),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2605,(R Z6568 u64 64),Z2605,Z2605⟩,⟨Z3445,(R Z7842 u64 64),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3546,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z823 1),(R (R Z4465 u32 32) u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1603 u96 96),(R (R (R Z5618 u32 32) u96 96) u112 112),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2668,Z6666,Z2668,Z2668⟩⟩,⟨⟨(R u1 Z176 1),Z3775,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u117 Z1053 117),(R Z4648 u109 109),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1913 117),(R (R Z5800 u112 112) u126 126),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2843 117),Z7065,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4096 u15 15) u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1181,(R (R (R Z5040 u15 15) u112 112) u126 126),Z1181,Z1181⟩,⟨(R u110 (R u106 Z2174 106) 110),Z6118,(R u110 (R u106 Z2174 106) 110),(R u110 (R u106 Z2174 106) 110)⟩,⟨(R u121 (R u106 Z2982 106) 121),Z7389,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u78 Z628 78),Z4272,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u91 Z1384 91),(R (R (R Z5345 u32 32) u96 96) u112 112),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2402,(R Z6398 u64 64),Z2402,Z2402⟩,⟨Z3263,(R Z7659 u64 64),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3603,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z901,(R Z4502 u102 102),Z901,Z901⟩,⟨(R Z1738 u42 42),(R (R (R Z5637 u32 32) u96 96) u112 112),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u120 Z2705 120),(R Z6778 u64 64),(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨(R Z250 u14 14),Z3805,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1098,(R Z4688 u126 126),Z1098,Z1098⟩,⟨Z1998,(R (R Z5845 u112 112) u126 126),Z1998,Z1998⟩,⟨(R u120 Z2902 120),(R Z7144 u64 64),(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨(R Z464 u42 42),(R (R Z4138 u32 32) u96 96),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u57 Z1244 57),(R (R (R Z5120 u32 32) u96 96) u112 112),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2207,Z6190,Z2207,Z2207⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7471,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u78 Z690 78),(R (R Z4372 u32 32) u96 96),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u91 Z1422 91),(R Z5383 u112 112),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R Z2450 u109 109) u112 112),Z6454,(R (R Z2450 u109 109) u112 112),(R (R Z2450 u109 109) u112 112)⟩,⟨Z3357,(R Z7740 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3671,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u91 Z952 91),Z4536,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1808,(R (R (R Z5680 u102 102) u109 109) u112 112),Z1808,Z1808⟩,⟨(R u117 Z2740 117),(R Z6868 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z321,Z3874,Z321,Z321⟩,⟨Z1120,(R Z4905 u15 15),Z1120,Z1120⟩,⟨Z2025,Z5990,Z2025,Z2025⟩,⟨(R u57 Z2922 57),Z7212,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z532,Z4172,Z532,Z532⟩,⟨Z1302,(R (R Z5195 u32 32) u96 96),Z1302,Z1302⟩,⟨Z2233,Z6262,Z2233,Z2233⟩,⟨Z3096,(R Z7530 u64 64),Z3096,Z3096⟩⟩,⟨⟨Z738,(R (R (R Z4423 u32 32) u96 96) u102 102),Z738,Z738⟩,⟨Z1476,(R (R (R Z5514 u32 32) u96 96) u112 112),Z1476,Z1476⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6522,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3415,(R Z7811 u64 64),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3727,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u68 Z999 68),(R Z4616 u126 126),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1838 4),(R Z5731 u109 109),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2762 53),(R Z6981 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3950,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1148,(R (R (R Z4986 u15 15) u32 32) u96 96),Z1148,Z1148⟩,⟨Z2083,Z6054,Z2083,Z2083⟩,⟨(R u121 Z2942 121),(R Z7277 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4224 u109 109),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1336,(R Z5266 u126 126),Z1336,Z1336⟩,⟨(R Z2268 u42 42),Z6330,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R (R Z3179 u46 46) u64 64),Z7602,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z754,(R (R (R Z4444 u32 32) u96 96) u112 112),Z754,Z754⟩,⟨(R u78 Z1543 78),(R (R (R Z5589 u32 32) u96 96) u102 102),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2610,(R Z6600 u64 64),Z2610,Z2610⟩,Z3471⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3566,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z845 65),(R Z4470 u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1677 1),(R (R (R Z5623 u32 32) u96 96) u126 126),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2680,Z6682,Z2680,Z2680⟩⟩,⟨⟨(R u65 Z202 65),Z3784,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u117 Z1062 117),(R Z4653 u112 112),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1940,(R Z5814 u126 126),Z1940,Z1940⟩,⟨(R u117 Z2847 117),(R Z7081 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4110 u15 15),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1205 u56 56),(R (R Z5054 u15 15) u126 126),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u106 Z2178 106),Z6134,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u57 Z3002 57),Z7403,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z639,(R Z4288 u112 112),Z639,Z639⟩,⟨(R u91 Z1389 91),(R (R (R Z5350 u32 32) u96 96) u126 126),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2407,Z6410,Z2407,Z2407⟩,⟨Z3319,(R Z7677 u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3620,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z913,(R Z4510 u102 102),Z913,Z913⟩,⟨Z1765,(R (R Z5642 u32 32) u96 96),Z1765,Z1765⟩,⟨Z2716,(R Z6792 u64 64),Z2716,Z2716⟩⟩,⟨⟨(R u78 Z268 78),Z3833,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1104,(R Z4702 u126 126),Z1104,Z1104⟩,⟨Z2005,(R Z5872 u126 126),Z2005,Z2005⟩,⟨(R u120 Z2906 120),(R Z7157 u64 64),(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),(R Z4143 u102 102),(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨(R u121 Z1270 121),(R (R (R Z5125 u32 32) u96 96) u126 126),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2213,Z6210,Z2213,Z2213⟩,⟨(R Z3073 u64 64),Z7480,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u110 (R u78 Z694 78) 110),Z4388,(R u110 (R u78 Z694 78) 110),(R u110 (R u78 Z694 78) 110)⟩,⟨(R u91 Z1430 91),(R (R Z5390 u109 109) u112 112),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2463,Z6474,Z2463,Z2463⟩,⟨Z3375,(R Z7762 u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3686,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z966,Z4552,Z966,Z966⟩,⟨Z1816,(R (R Z5687 u102 102) u112 112),Z1816,Z1816⟩,⟨(R u117 Z2744 117),Z6881,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z329,Z3878,Z329,Z329⟩,⟨Z1124,(R Z4938 u15 15),Z1124,Z1124⟩,⟨Z2029,Z6006,Z2029,Z2029⟩,⟨(R u121 Z2930 121),Z7235,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z546,Z4186,Z546,Z546⟩,⟨Z1310,(R (R (R Z5235 u32 32) u96 96) u102 102),Z1310,Z1310⟩,⟨Z2238,Z6282,Z2238,Z2238⟩,⟨Z3100,(R Z7551 u64 64),Z3100,Z3100⟩⟩,⟨⟨Z742,(R (R Z4428 u32 32) u96 96),Z742,Z742⟩,⟨Z1497,(R (R (R Z5519 u32 32) u96 96) u126 126),Z1497,Z1497⟩,⟨Z2572,Z6538,Z2572,Z2572⟩,⟨Z3422,(R Z7822 u64 64),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3735,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u68 Z1008 68),(R (R Z4622 u109 109) u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1854 68),Z5738,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2786 117),(R Z7015 u64 64),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z365 68),(R (R (R Z4069 u15 15) u32 32) u96 96),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1161,(R (R (R Z4995 u15 15) u102 102) u112 112),Z1161,Z1161⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6074,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z2946,Z7290,Z2946,Z2946⟩⟩,⟨⟨(R u68 Z586 68),Z4236,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u91 Z1368 91),(R Z5289 u109 109),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2276,(R Z6348 u64 64),Z2276,Z2276⟩,⟨(R Z3183 u46 46),(R Z7617 u64 64),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z758,(R (R Z4449 u32 32) u96 96),Z758,Z758⟩,⟨(R (R (R Z1574 u15 15) u27 27) u32 32),(R (R (R Z5595 u32 32) u96 96) u102 102),(R (R (R Z1574 u15 15) u27 27) u32 32),(R (R (R Z1574 u15 15) u27 27) u32 32)⟩,⟨Z2634,Z6618,Z2634,Z2634⟩,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3500,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R Z783 u15 15) u32 32),(R (R Z4458 u32 32) u96 96),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u91 Z1592 91),(R (R (R Z5601 u32 32) u96 96) u112 112),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2658,Z6634,Z2658,Z2658⟩⟩,⟨⟨(R u68 Z169 68),Z3756,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u68 Z1016 68),(R Z4632 u109 109),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1863 68),(R (R Z5789 u109 109) u112 112),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2820 53),(R Z7030 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4076 u15 15) u102 102),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1172,(R Z5028 u15 15),Z1172,Z1172⟩,⟨(R u110 (R u106 Z2163 106) 110),(R Z6098 u64 64),(R u110 (R u106 Z2163 106) 110),(R u110 (R u106 Z2163 106) 110)⟩,⟨(R u57 Z2953 57),Z7329,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z595,Z4252,Z595,Z595⟩,⟨(R u91 Z1374 91),(R (R Z5327 u32 32) u96 96),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2306,Z6364,Z2306,Z2306⟩,⟨(R Z3235 u64 64),Z7630,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3586,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z879,(R (R Z4487 u102 102) u112 112),Z879,Z879⟩,⟨(R u65 Z1703 65),(R (R (R Z5629 u32 32) u96 96) u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2692 u56 56),(R Z6708 u64 64),(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨(R u65 Z213 65),Z3794,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1070,(R (R Z4668 u112 112) u126 126),Z1070,Z1070⟩,⟨Z1977,(R Z5823 u109 109),Z1977,Z1977⟩,⟨(R u120 Z2893 120),Z7118,(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4119 u15 15),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u120 Z1215 120),(R Z5080 u109 109),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R u106 Z2186 106),Z6158,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u121 Z3027 121),Z7441,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u78 Z683 78),Z4302,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1394,(R Z5357 u102 102),Z1394,Z1394⟩,⟨Z2418,Z6430,Z2418,Z2418⟩,⟨Z3331,(R Z7687 u64 64),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3641,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z930,(R Z4524 u109 109),Z930,Z930⟩,⟨Z1789,(R (R Z5651 u32 32) u96 96),Z1789,Z1789⟩,⟨(R u53 Z2728 53),(R Z6828 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z304,Z3859,Z304,Z304⟩,⟨Z1113,Z4708,Z1113,Z1113⟩,⟨Z2012,Z5962,Z2012,Z2012⟩,⟨(R u120 Z2911 120),(R Z7172 u64 64),(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R Z4160 u109 109),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R u121 Z1279 121),(R Z5157 u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2220,(R Z6230 u64 64),Z2220,Z2220⟩,⟨Z3086,Z7498,Z3086,Z3086⟩⟩,⟨⟨(R u78 Z699 78),Z4398,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1450,(R Z5402 u112 112),Z1450,Z1450⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6491 u64 64),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3384,(R Z7781 u64 64),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3716,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u4 Z980 4),Z4598,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1827 4),(R Z5718 u112 112),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2750 117),Z6914,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3883,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1129,(R (R (R Z4966 u15 15) u32 32) u96 96),Z1129,Z1129⟩,⟨Z2045,(R Z6028 u64 64),Z2045,Z2045⟩,⟨(R u121 Z2935 121),Z7254,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4202 u32 32) u96 96),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1316,(R (R Z5241 u32 32) u96 96),Z1316,Z1316⟩,⟨Z2247,Z6298,Z2247,Z2247⟩,⟨Z3105,Z7576,Z3105,Z3105⟩⟩,⟨⟨Z747,(R (R (R Z4437 u32 32) u96 96) u109 109),Z747,Z747⟩,⟨Z1507,Z5558,Z1507,Z1507⟩,⟨Z2601,Z6562,Z2601,Z2601⟩,⟨Z3430,Z7834,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3530,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z809 u96 96) u112 112),(R (R (R Z4462 u32 32) u96 96) u126 126),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u91 Z1597 91),(R (R (R Z5606 u32 32) u96 96) u126 126),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2663,(R Z6652 u64 64),Z2663,Z2663⟩⟩,⟨⟨(R u68 Z173 68),Z3761,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u53 Z1032 53),(R (R Z4644 u109 109) u126 126),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u53 Z1879 53),(R (R Z5794 u109 109) u126 126),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u120 (R u117 Z2834 117) 120),Z7048,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨Z384,(R (R Z4090 u15 15) u109 109),Z384,Z384⟩,⟨Z1178,(R (R (R Z5034 u15 15) u109 109) u126 126),Z1178,Z1178⟩,⟨(R u110 (R u106 Z2169 106) 110),Z6106,(R u110 (R u106 Z2169 106) 110),(R u110 (R u106 Z2169 106) 110)⟩,⟨(R u121 Z2976 121),(R Z7369 u64 64),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R Z4264 u32 32) u96 96),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u91 Z1378 91),(R (R Z5341 u32 32) u96 96),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2319 u46 46),Z6382,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3258,(R Z7642 u64 64),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3593,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z888,(R Z4492 u102 102),Z888,Z888⟩,⟨(R Z1734 u42 42),(R (R (R Z5633 u32 32) u96 96) u112 112),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u120 Z2699 120),(R Z6747 u64 64),(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨Z225,Z3800,Z225,Z225⟩,⟨Z1088,Z4676,Z1088,Z1088⟩,⟨Z1986,(R (R Z5837 u109 109) u126 126),Z1986,Z1986⟩,⟨(R u120 Z2899 120),Z7134,(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨Z440,Z4127,Z440,Z440⟩,⟨(R Z1229 u96 96),Z5104,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2196,Z6174,Z2196,Z2196⟩,⟨(R u121 Z3037 121),Z7461,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u110 (R u78 Z687 78) 110),Z4311,(R u110 (R u78 Z687 78) 110),(R u110 (R u78 Z687 78) 110)⟩,⟨(R Z1418 u27 27),Z5370,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2447,(R Z6446 u64 64),Z2447,Z2447⟩,⟨Z3352,Z7715,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3647,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z942 u27 27),Z4532,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1802,(R Z5675 u102 102),Z1802,Z1802⟩,⟨(R u117 Z2737 117),(R Z6855 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z315,Z3866,Z315,Z315⟩,⟨Z1117,(R Z4730 u126 126),Z1117,Z1117⟩,⟨Z2022,Z5978,Z2022,Z2022⟩,⟨(R u57 Z2918 57),Z7197,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u91 Z525 91),Z4166,(R u91 Z525 91),(R u91 Z525 91)⟩,⟨Z1296,(R Z5167 u109 109),Z1296,Z1296⟩,⟨Z2225,Z6246,Z2225,Z2225⟩,⟨Z3093,(R Z7511 u64 64),Z3093,Z3093⟩⟩,⟨⟨Z735,Z4420,Z735,Z735⟩,⟨Z1473,(R (R Z5510 u32 32) u96 96),Z1473,Z1473⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6506,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3390,Z7794,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3722,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u4 Z987 4),Z4610,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1834 4),Z5724,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2759 53),(R Z6958 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3907,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1141,(R (R (R (R Z4983 u15 15) u32 32) u96 96) u109 109),Z1141,Z1141⟩,⟨(R u120 Z2062 120),Z6042,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u121 Z2939 121),Z7269,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4219,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1326,(R (R Z5246 u32 32) u96 96),Z1326,Z1326⟩,⟨(R Z2264 u42 42),Z6318,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7587 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z751,(R (R (R Z4441 u32 32) u96 96) u112 112),Z751,Z751⟩,⟨Z1531,(R Z5565 u109 109),Z1531,Z1531⟩,⟨Z2607,Z6570,Z2607,Z2607⟩,⟨Z3446,(R Z7847 u64 64),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3547,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z833,(R (R Z4466 u32 32) u96 96),Z833,Z833⟩,⟨Z1659,(R (R Z5619 u32 32) u96 96),Z1659,Z1659⟩,⟨Z2669,(R Z6670 u64 64),Z2669,Z2669⟩⟩,⟨⟨(R u1 Z180 1),Z3776,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u117 Z1056 117),(R Z4649 u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1928,(R Z5801 u112 112),Z1928,Z1928⟩,⟨(R u117 Z2844 117),(R Z7067 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4098 u15 15),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1182,(R (R Z5041 u15 15) u112 112),Z1182,Z1182⟩,⟨(R u110 (R u106 Z2175 106) 110),Z6122,(R u110 (R u106 Z2175 106) 110),(R u110 (R u106 Z2175 106) 110)⟩,⟨Z2999,(R Z7391 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u78 Z631 78),(R Z4282 u109 109),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u91 Z1386 91),(R (R Z5346 u32 32) u96 96),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2403,(R Z6400 u64 64),Z2403,Z2403⟩,⟨(R u120 Z3295 120),(R Z7666 u64 64),(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩⟩,⟨⟨⟨Z35,Z3606,Z35,Z35⟩,⟨Z905,(R Z4504 u102 102),Z905,Z905⟩,⟨(R u106 Z1746 106),(R (R Z5638 u32 32) u96 96),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2706,Z6779,Z2706,Z2706⟩⟩,⟨⟨Z251,Z3806,Z251,Z251⟩,⟨Z1100,Z4692,Z1100,Z1100⟩,⟨Z2001,(R Z5862 u126 126),Z2001,Z2001⟩,⟨(R u120 Z2903 120),Z7147,(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),(R (R Z4139 u32 32) u96 96),(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨(R u57 Z1245 57),(R (R Z5121 u32 32) u96 96),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2209,Z6194,Z2209,Z2209⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7472,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u110 (R u78 Z691 78) 110),(R Z4374 u102 102),(R u110 (R u78 Z691 78) 110),(R u110 (R u78 Z691 78) 110)⟩,⟨(R u91 Z1423 91),Z5384,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R Z2451 u109 109) u112 112),Z6462,(R (R Z2451 u109 109) u112 112),(R (R Z2451 u109 109) u112 112)⟩,⟨Z3359,(R Z7747 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3675,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u91 Z954 91),Z4542,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1813,(R (R Z5681 u102 102) u109 109),Z1813,Z1813⟩,⟨(R u117 Z2741 117),(R Z6873 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z322,Z3875,Z322,Z322⟩,⟨Z1121,(R (R (R Z4908 u15 15) u32 32) u96 96),Z1121,Z1121⟩,⟨Z2026,Z5994,Z2026,Z2026⟩,⟨(R u57 Z2926 57),(R Z7214 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u91 Z535 91),Z4178,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1303,Z5199,Z1303,Z1303⟩,⟨Z2235,Z6266,Z2235,Z2235⟩,⟨Z3097,Z7536,Z3097,Z3097⟩⟩,⟨⟨Z739,(R (R (R Z4424 u32 32) u96 96) u102 102),Z739,Z739⟩,⟨Z1481,(R (R Z5515 u32 32) u96 96),Z1481,Z1481⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6526,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3417,(R Z7816 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3729,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u68 Z1002 68),Z4618,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1848 68),(R Z5732 u112 112),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2763 53),(R Z6991 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4055 u15 15),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1157,(R (R (R Z4988 u15 15) u32 32) u96 96),Z1157,Z1157⟩,⟨(R u57 Z2095 57),Z6062,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2943 121),Z7280,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4228 u112 112),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1337,(R Z5283 u126 126),Z1337,Z1337⟩,⟨(R u106 Z2270 106),Z6338,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R Z3180 u64 64),(R Z7604 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z755,(R (R Z4445 u32 32) u96 96),Z755,Z755⟩,⟨(R (R Z1548 u96 96) u126 126),(R (R (R (R Z5590 u32 32) u96 96) u102 102) u109 109),(R (R Z1548 u96 96) u126 126),(R (R Z1548 u96 96) u126 126)⟩,⟨Z2611,Z6602,Z2611,Z2611⟩,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3568,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z849 65),(R Z4478 u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1689 65),(R (R Z5624 u32 32) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2681,(R Z6686 u64 64),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z206 65),Z3786,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u117 Z1064 117),(R Z4654 u112 112),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1945 u46 46),(R Z5816 u126 126),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2848 117),(R Z7094 u64 64),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4112 u15 15),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1206 u32 32) u56 56),(R (R Z5060 u32 32) u96 96),(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨(R u110 (R u106 Z2179 106) 110),Z6138,(R u110 (R u106 Z2179 106) 110),(R u110 (R u106 Z2179 106) 110)⟩,⟨(R u57 Z3010 57),Z7420,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z651 u109 109),Z4290,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u91 Z1390 91),(R (R Z5351 u32 32) u96 96),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2409,Z6412,Z2409,Z2409⟩,⟨Z3321,Z7679,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3632,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z914,(R Z4512 u102 102),Z914,Z914⟩,⟨Z1771,(R (R Z5644 u32 32) u96 96),Z1771,Z1771⟩,⟨(R u53 Z2721 53),(R Z6805 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R Z277 u102 102),Z3835,(R Z277 u102 102),(R Z277 u102 102)⟩,⟨Z1105,(R Z4703 u126 126),Z1105,Z1105⟩,⟨Z2007,Z5895,Z2007,Z2007⟩,⟨(R u120 Z2907 120),Z7160,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4144 u102 102),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u121 Z1271 121),(R (R Z5126 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2214,Z6214,Z2214,Z2214⟩,⟨(R Z3074 u64 64),(R Z7482 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u78 Z695 78),(R Z4390 u109 109),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1435,(R Z5394 u109 109),Z1435,Z1435⟩,⟨Z2472,Z6482,Z2472,Z2472⟩,⟨Z3376,(R Z7767 u64 64),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3689,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z970,(R Z4590 u109 109),Z970,Z970⟩,⟨Z1817,(R (R Z5688 u102 102) u112 112),Z1817,Z1817⟩,⟨(R u117 Z2745 117),(R Z6882 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z330,Z3879,Z330,Z330⟩,⟨Z1125,(R (R (R Z4939 u15 15) u32 32) u96 96),Z1125,Z1125⟩,⟨Z2030,Z6010,Z2030,Z2030⟩,⟨(R u121 Z2931 121),(R Z7237 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4190,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1311,(R (R Z5236 u32 32) u96 96),Z1311,Z1311⟩,⟨Z2239,Z6286,Z2239,Z2239⟩,⟨Z3101,(R Z7565 u64 64),Z3101,Z3101⟩⟩,⟨⟨Z743,(R (R Z4433 u32 32) u96 96),Z743,Z743⟩,⟨Z1498,(R (R Z5520 u32 32) u96 96),Z1498,Z1498⟩,⟨Z2576,Z6544,Z2576,Z2576⟩,⟨Z3424,Z7824,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3737,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u68 Z1010 68),(R (R Z4624 u109 109) u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1857 68),Z5740,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2806,Z7019,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z366 68),(R (R (R Z4070 u15 15) u32 32) u96 96),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1162,(R Z5011 u15 15),Z1162,Z1162⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6078,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z2947 57),(R Z7291 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4242,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u91 Z1369 91),(R (R Z5290 u109 109) u126 126),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2278,Z6350,Z2278,Z2278⟩,⟨Z3211,Z7620,Z3211,Z3211⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R (R Z4450 u32 32) u96 96),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R (R (R Z1576 u15 15) u27 27) u32 32),(R (R (R (R Z5596 u32 32) u96 96) u102 102) u126 126),(R (R (R Z1576 u15 15) u27 27) u32 32),(R (R (R Z1576 u15 15) u27 27) u32 32)⟩,⟨Z2635,Z6622,Z2635,Z2635⟩,Z3491⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33783 ok33783)
