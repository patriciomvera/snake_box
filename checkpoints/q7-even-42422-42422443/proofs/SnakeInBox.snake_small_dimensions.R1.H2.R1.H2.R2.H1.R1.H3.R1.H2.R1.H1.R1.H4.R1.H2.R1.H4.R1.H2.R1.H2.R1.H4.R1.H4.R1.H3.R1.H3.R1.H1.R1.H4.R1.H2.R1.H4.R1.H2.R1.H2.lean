import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1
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
private def s15105 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 117655797940308) (lf 286731) (lf 286731)) (node (lf 62125695672337) (lf 7674692301558441803812) (lf 62125695672337) (lf 62125695672337)) (lf 6510338129) (lf 927853682350473292)) (node (node (lf 3288473615) (lf 1022424877082640398) (lf 3288473615) (lf 3288473615)) (lf 1548461) (lf 1941733) (lf 927828392173748254)) (node (node (lf 981886983952621714) (lf 5903651734897633214476) (lf 981886983952621714) (lf 981886983952621714)) (lf 14698537163) (lf 69826975096895) (lf 927837187193028654)) (node (node (lf 11745419427) (lf 7674584206371291693076) (lf 11745419427) (lf 11745419427)) (lf 14967038163) (lf 3375473) (lf 102261024522298))) (node (node (node (lf 1155205) (lf 125352782102612) (lf 1155205) (lf 1155205)) (node (lf 31339638579237) (lf 7969930285327948841008) (lf 31339638579237) (lf 31339638579237)) (lf 107598678076773038304280612) (lf 6443139077)) (node (node (lf 10403094675) (lf 1022425977399590938) (lf 10403094675) (lf 10403094675)) (lf 103366442483872) (lf 16040714415) (lf 86868935573534)) (node (node (lf 4093911053) (lf 7231862344203410636812) (lf 4093911053) (lf 4093911053)) (lf 52232238784583) (lf 3162407) (lf 95665968119854)) (node (node (lf 15637749925) (lf 8560136008302017871892) (lf 15637749925) (lf 15637749925)) (lf 6376087579) (lf 3187075) (lf 102263037886522))) (node (node (node (lf 1646745) (lf 117655798022230) (lf 1646745) (lf 1646745)) (node (lf 9002857885867424645268) (lf 8560226106682844512324) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 66528037642343) (lf 1035947769988956250)) (node (node (lf 1302675) (lf 846773493613166640) (lf 1302675) (lf 1302675)) (lf 1026932878649892996) (lf 1859763) (lf 918828887621337132)) (node (node (lf 10805829787) (lf 666610814337318926) (lf 10805829787) (lf 10805829787)) (lf 53331750412365) (lf 3522875) (lf 981883680853753908)) (node (node (lf 33538393350181) (lf 846761396502233114) (lf 33538393350181) (lf 33538393350181)) (lf 696397) (lf 783720902088310828) (lf 963882478497087564))) (node (node (node (lf 918813498284261508) (lf 126451891093600) (lf 918813498284261508) (lf 918813498284261508)) (lf 103366643826858) (lf 1941707) (lf 783713203023888414)) (node (node (lf 14563877013) (lf 1044959921408114758) (lf 14563877013) (lf 14563877013)) (lf 14027399367) (lf 8523800679) (lf 94565516967980)) (node (node (lf 8338730055520019054755) (lf 6789095454835348815892) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 14698602707) (lf 3318163) (lf 98964100350004)) (node (node (lf 1433647) (lf 8191201133424225517600) (lf 1433647) (lf 1433647)) (lf 52232909873183) (lf 95666438078510) (lf 8043744299713359953998)))) (node (node (node (node (lf 1204363) (lf 1035947767908483156) (lf 1204363) (lf 1204363)) (node (lf 797232803100295312) (lf 8560172045895129923620) (lf 797232803100295312) (lf 797232803100295312)) (lf 6510288929) (lf 1026932874152804428)) (node (node (lf 5436088337) (lf 1022425976996937748) (lf 5436088337) (lf 5436088337)) (lf 69823216705567) (lf 15906480301) (lf 86867861733406)) (node (node (lf 2214813709) (lf 7674539165976971395084) (lf 2214813709) (lf 2214813709)) (lf 1679437) (lf 14093884496544365527102) (lf 95665028497454)) (node (node (lf 3288670247) (lf 7969786154746709934100) (lf 3288670247) (lf 3288670247)) (lf 53332287348821) (lf 3482023) (lf 102263037788218))) (node (node (node (lf 122887) (lf 8053981268) (lf 122887) (lf 122887)) (node (lf 33538930286613) (lf 8191291218610912624696) (lf 33538930286613) (lf 33538930286613)) (lf 9003074083391570215076) (lf 126452763508820)) (node (node (lf 1728659) (lf 1044959918455324698) (lf 1728659) (lf 1728659)) (lf 14161600707) (lf 13577312605488510992432) (lf 1026907584512950302)) (node (node (lf 172045) (lf 7969786150348663422988) (lf 172045) (lf 172045)) (lf 100949364644900102929465358) (lf 3457327) (lf 837768494254080052)) (node (node (lf 3959791659) (lf 8191327227616722354196) (lf 3959791659) (lf 3959791659)) (lf 122060489244826) (lf 3408255) (lf 927853681478058060))) (node (node (node (lf 1006739467) (lf 117656200872022) (lf 1006739467) (lf 1006739467)) (lf 66524279119897) (lf 128108541542600) (lf 8926462048)) (node (node (lf 2214797333) (lf 1022424879901212728) (lf 2214797333) (lf 2214797333)) (lf 127007486189767) (lf 8121131093) (lf 927836088755142700)) (node (node (lf 14966579355) (lf 6493974567954688507918) (lf 14966579355) (lf 14966579355)) (lf 62128917192777) (lf 3342661) (lf 98964502904884)) (node (node (lf 90673421238059478307651620) (lf 999883785980330010) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 69825498701915) (lf 94566926155820) (lf 8486529206778466173004))) (node (node (node (lf 43433863667727) (lf 1035953267077333092) (lf 43433863667727) (lf 43433863667727)) (lf 102816283967642) (lf 1958059) (lf 837756397747126302)) (node (node (lf 3959676955) (lf 7674485122781442850828) (lf 3959676955) (lf 3959676955)) (lf 15638012101) (lf 2023655) (lf 1035922479812231212)) (node (node (lf 88253503491431971867082756) (lf 8191048004439824875540) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 14698569875) (lf 3375461) (lf 98964503199796)) (node (node (lf 91277957943850287122169894) (lf 7969930276531855818784) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 69825364418591) (lf 98964972666932) (lf 981897976920883278)))) (node (node (node (node (lf 1597587) (lf 125351037239380) (lf 1597587) (lf 1597587)) (node (lf 12550840499) (lf 8560118003799113007142) (lf 12550840499) (lf 12550840499)) (lf 843875) (lf 981897977390645326)) (node (node (lf 14026940559) (lf 1044959918052671508) (lf 14026940559) (lf 14026940559)) (lf 1548473) (lf 7584210991) (lf 8043744273325080887326)) (node (node (lf 4093861909) (lf 6936696424625011425292) (lf 4093861909) (lf 4093861909)) (lf 130306155323533) (lf 3227913) (lf 963865984212058158)) (node (node (lf 3825541157) (lf 7969822183543728963604) (lf 3825541157) (lf 3825541157)) (lf 53332287348761) (lf 3473779) (lf 963872582892437562))) (node (node (node (lf 1187973) (lf 8412697199984778100822) (lf 1187973) (lf 1187973)) (node (lf 93091568025196665124454420) (lf 7969930291925018607676) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 131407277777063) (lf 981902375437156438)) (node (node (lf 5704687637) (lf 1022425977802244128) (lf 5704687637) (lf 5704687637)) (lf 55531042054213) (lf 111830139851395718072385586) (lf 783720899605282860)) (node (node (lf 18144022454287) (lf 846753699920838668) (lf 18144022454287) (lf 18144022454287)) (lf 122609573945487) (lf 3473717) (lf 918833286473154612)) (node (node (lf 12550774955) (lf 6936696432321592819738) (lf 12550774955) (lf 12550774955)) (lf 6510305365) (lf 3539327) (lf 112156629172300))) (node (node (node (lf 11476770955) (lf 119854821277786) (lf 11476770955) (lf 11476770955)) (lf 1515673) (lf 128108407095464) (lf 125353252077668)) (node (node (lf 5972959257) (lf 1022425979681292348) (lf 5972959257) (lf 5972959257)) (lf 1035941177416278210) (lf 7852433461) (lf 1026915279752036396)) (node (node (lf 6509830175) (lf 8191075022739054264334) (lf 6509830175) (lf 6509830175)) (lf 114912791199944) (lf 3244369) (lf 963869283820683316)) (node (node (lf 103915460059277) (lf 7969741125347505913888) (lf 103915460059277) (lf 103915460059277)) (lf 53332690001951) (lf 94566926385196) (lf 963883575726997582))) (node (node (node (lf 113810124972175) (lf 126452293894246) (lf 113810124972175) (lf 113810124972175)) (lf 4094124077) (lf 1071986468854513834) (lf 7600977379558972555294)) (node (node (lf 120407194820755) (lf 6493920523659648335884) (lf 120407194820755) (lf 120407194820755)) (lf 1663051) (lf 13872496543863466164280) (lf 810743596881182766)) (node (node (lf 8412490009117514285188) (lf 6936696429023057936404) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 5973385237) (lf 3539301) (lf 918836585008037946)) (node (node (lf 1071953480082866318) (lf 6789194542823244169252) (lf 1071953480082866318) (lf 1071953480082866318)) (lf 122610245034143) (lf 98964972896308) (lf 113258154164302)))) (node (node (node (node (lf 106501) (lf 8456503380) (lf 106501) (lf 106501)) (node (lf 1466515) (lf 7231970450385677025328) (lf 1466515) (lf 1466515)) (lf 1859747) (lf 113258624057422)) (node (node (lf 11879587985) (lf 1022418280818081818) (lf 11879587985) (lf 11879587985)) (lf 12416589985) (lf 8523735087) (lf 981871586628550686)) (node (node (lf 499739) (lf 8191075021639542636556) (lf 499739) (lf 499739)) (lf 1062963875027697804) (lf 3162383) (lf 981880382721572910)) (node (node (lf 7046897705) (lf 7305757411287486660628) (lf 7046897705) (lf 7046897705)) (lf 14564376776) (lf 3408249) (lf 1026922976333529146))) (node (node (node (lf 1253521) (lf 981902374967394390) (lf 1253521) (lf 1253521)) (node (lf 9002857885867424759972) (lf 972891874627551294) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 9076870067985174806694) (lf 117656670568534)) (node (node (lf 98966248267908) (lf 1022439171941974048) (lf 98966248267908) (lf 98966248267908)) (lf 918844288368394372) (lf 2007219) (lf 7527109346167288709164)) (node (node (lf 52229017165839) (lf 8560136003903971360780) (lf 52229017165839) (lf 52229017165839)) (lf 8781587041621250719886) (lf 3359035) (lf 8412643138097551884340)) (node (node (lf 11745452171) (lf 8191075029336124031002) (lf 11745452171) (lf 11745452171)) (lf 745549) (lf 963857190602063902) (lf 112158239785036))) (node (node (node (lf 13624369291) (lf 125351842578528) (lf 13624369291) (lf 13624369291)) (lf 94905178124558541550600218) (lf 811051) (lf 8926511224)) (node (node (lf 1515673) (lf 124807723647038) (lf 1515673) (lf 1515673)) (lf 5436416071) (lf 2023543) (lf 8043744281021662281772)) (node (node (lf 11208532131) (lf 999877188910563342) (lf 11208532131) (lf 11208532131)) (lf 114912656949392) (lf 3277145) (lf 981883683269722164)) (node (node (lf 8707709976289488486564) (lf 7969822190140798730272) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 52232909938767) (lf 95666437783598) (lf 1035941170838667342))) (node (node (node (lf 927828394321764490) (lf 1044959917515800588) (lf 927828394321764490) (lf 927828394321764490)) (lf 1548475) (lf 7584194605) (lf 918821193455861790)) (node (node (lf 120409073868947) (lf 7674512144379207122956) (lf 120409073868947) (lf 120409073868947)) (lf 5302214667) (lf 1007675) (lf 837765195719196718)) (node (node (lf 1368103) (lf 8191075026037589147668) (lf 1368103) (lf 1368103)) (lf 1761367) (lf 3457383) (lf 927843784262795322)) (node (node (lf 62125695688749) (lf 8560081973902582349860) (lf 62125695688749) (lf 62125695688749)) (lf 122610177917086) (lf 981886982274367546) (lf 117654187327572))))) (node (node (node (node (node (lf 1138821) (lf 117656200593492) (lf 1138821) (lf 1138821)) (node (lf 11216124826914795094032) (lf 7969840206738331500580) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 6510338081) (lf 112159112200268)) (node (node (lf 5435957263) (lf 1022401787740766228) (lf 5435957263) (lf 5435957263)) (lf 12685058221) (lf 15906676941) (lf 927828393113272350)) (node (node (lf 981886983952621706) (lf 6051225687487578062860) (lf 981886983952621706) (lf 981886983952621706)) (lf 13893197963) (lf 14093884496544902529118) (lf 963865983540953134)) (node (node (lf 15503515811) (lf 7969732111551181389844) (lf 15503515811) (lf 15503515811)) (lf 14967038151) (lf 3408241) (lf 1035930175722389562))) (node (node (node (lf 1220741) (lf 126451354222676) (lf 1220741) (lf 1220741)) (node (lf 31339638579221) (lf 846777889176649784) (lf 31339638579221) (lf 31339638579221)) (lf 107598678076771388835266596) (lf 8926265428)) (node (node (lf 12013707411) (lf 1022431474957811738) (lf 12013707411) (lf 12013707411)) (lf 5570601027) (lf 131407076245678) (lf 86869472444446)) (node (node (lf 270349) (lf 7969732107153134878732) (lf 270349) (lf 270349)) (lf 44535523106831) (lf 3440941) (lf 95665968250926)) (node (node (lf 15637881001) (lf 8560181044298291658772) (lf 15637881001) (lf 15637881001)) (lf 104576584825607806998102042) (lf 3416479) (lf 102263038017594))) (node (node (node (lf 1646761) (lf 117656200675414) (lf 1646761) (lf 1646761)) (node (lf 1466535) (lf 8191327260602071187536) (lf 1466535) (lf 1466535)) (lf 66528037642341) (lf 119855693938778)) (node (node (lf 1761427) (lf 1022424879364341808) (lf 1761427) (lf 1761427)) (lf 1630279) (lf 1728691) (lf 918828888426643500)) (node (node (lf 122606352326811) (lf 693632412101591054) (lf 122606352326811) (lf 122606352326811)) (lf 62127843434573) (lf 3162431) (lf 98962489638964)) (node (node (lf 26941055082509) (lf 8191201130125690634266) (lf 26941055082509) (lf 26941055082509)) (lf 1826911) (lf 810742499852582956) (lf 112157703012428))) (node (node (node (lf 918828891447050372) (lf 8053981280) (lf 918828891447050372) (lf 918828891447050372)) (lf 103366643826842) (lf 1941675) (lf 783713204097630238)) (node (node (lf 12416458905) (lf 1022435876628267088) (lf 12416458905) (lf 12416458905)) (lf 15638012103) (lf 8523800663) (lf 94566053838892)) (node (node (lf 1351717) (lf 6936669407425293664276) (lf 1351717) (lf 1351717)) (lf 14430134467) (lf 3375457) (lf 98964503003188)) (node (node (lf 34637904994343) (lf 8560136014899087638560) (lf 34637904994343) (lf 34637904994343)) (lf 69825364451359) (lf 95666438127662) (lf 963883576398102606)))) (node (node (node (node (lf 1335435) (lf 119854284357716) (lf 1335435) (lf 1335435)) (node (lf 1466419) (lf 8191291207615796346916) (lf 1466419) (lf 1466419)) (lf 6510223393) (lf 1035940073407561804)) (node (node (lf 5436219409) (lf 1022431474555158548) (lf 5436219409) (lf 5436219409)) (lf 69823216607263) (lf 7584211047) (lf 86868935475230)) (node (node (lf 4093911067) (lf 8191048000041778364428) (lf 4093911067) (lf 4093911067)) (lf 5436448781) (lf 115457101795695841518534718) (lf 95665565368366)) (node (node (lf 3825541159) (lf 8191147083631627206676) (lf 3825541159) (lf 3825541159)) (lf 66526426882133) (lf 3359091) (lf 8043744288718243676218))) (node (node (node (lf 319495) (lf 8456634452) (lf 319495) (lf 319495)) (node (lf 31339638464533) (lf 882808885621538876) (lf 31339638464533) (lf 31339638464533)) (lf 108203214782563847118798918) (lf 8926396500)) (node (node (lf 12013756563) (lf 1022407286104293408) (lf 12013756563) (lf 12013756563)) (lf 8338874188302428700867) (lf 13577312605488510795824) (lf 1035914783767707678)) (node (node (lf 499733) (lf 8191147079233580695564) (lf 499733) (lf 499733)) (lf 100949364644900102929432590) (lf 3309873) (lf 837768495193604148)) (node (node (lf 3959808043) (lf 8560289130689348747284) (lf 3959808043) (lf 3959808043)) (lf 122060489179290) (lf 3441023) (lf 927853681880711244))) (node (node (node (lf 1812062219) (lf 1026940568519573594) (lf 1812062219) (lf 1812062219)) (lf 1405154423310975000) (lf 128108541542568) (lf 8926511200)) (node (node (lf 3825410069) (lf 1022425979412856888) (lf 3825410069) (lf 3825410069)) (lf 127007486173379) (lf 8121131061) (lf 963864884029325356)) (node (node (lf 122606218076303) (lf 720654009865863182) (lf 122606218076303) (lf 122606218076303)) (lf 62128917192721) (lf 3227975) (lf 8043744285419708792884)) (node (node (lf 90673421184014633310388236) (lf 8191327230915257237530) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (lf 53332690034719) (lf 963864887183458348) (lf 1026932873280389196))) (node (node (node (lf 81604190059559036492267526) (lf 125352782200932) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (lf 1548349) (lf 1859787) (lf 8043618172535514284062)) (node (node (lf 6107160603) (lf 5682263784414951669772) (lf 6107160603) (lf 6107160603)) (lf 14564335817) (lf 2023639) (lf 1035922480349102124)) (node (node (lf 125906229469349) (lf 8559982885914686996500) (lf 125906229469349) (lf 125906229469349)) (lf 48933972369477) (lf 3391845) (lf 7600977394952135344186)) (node (node (lf 91277957943849737030778894) (lf 8191291205416773091360) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 69825364353055) (lf 981883683739484212) (lf 1035941170838765646)))) (node (node (node (node (lf 1597603) (lf 126450683084884) (lf 1597603) (lf 1597603)) (node (lf 12148170915) (lf 7969930279830390702118) (lf 12148170915) (lf 12148170915)) (lf 1876195) (lf 113258623926350)) (node (node (lf 10805715085) (lf 1022405086678351898) (lf 10805715085) (lf 10805715085)) (lf 12685025441) (lf 8523735143) (lf 963857188119035934)) (node (node (lf 221205) (lf 720652910354235404) (lf 221205) (lf 221205)) (lf 1062963875027697860) (lf 3260681) (lf 8486466139891008454702)) (node (node (lf 7046766629) (lf 8560117993903508357140) (lf 7046766629) (lf 7046766629)) (lf 66526963769429) (lf 3539315) (lf 981886979791339578))) (node (node (node (lf 1253509) (lf 8486484176279750525014) (lf 1253509) (lf 1253509)) (node (lf 103915996995749) (lf 8560226102284798001212) (lf 103915996995749) (lf 103915996995749)) (lf 135805324288199) (lf 117656670437462)) (node (node (lf 810731505810817156) (lf 1022431475360464928) (lf 810731505810817156) (lf 810731505810817156)) (lf 55531042086981) (lf 2023669) (lf 810742497369554988)) (node (node (lf 34636831121435) (lf 7674692288364302270476) (lf 34636831121435) (lf 34636831121435)) (lf 122609439695047) (lf 3522869) (lf 8412634130898297126964)) (node (node (lf 11611234443) (lf 720660606935629850) (lf 11611234443) (lf 11611234443)) (lf 794715) (lf 8926167047) (lf 1026932871938080844))) (node (node (node (lf 13624254603) (lf 119855223930970) (lf 13624254603) (lf 13624254603)) (lf 1531963) (lf 909411) (lf 126452763656294)) (node (node (lf 5973155865) (lf 1022431477239513148) (lf 5973155865) (lf 5973155865)) (lf 1035945575462789314) (lf 2007269) (lf 94565516869676)) (node (node (lf 88521290481808) (lf 7674638246268285353998) (lf 88521290481808) (lf 88521290481808)) (lf 941365585509941392) (lf 3342673) (lf 963869284357554228)) (node (node (lf 103915728511117) (lf 7674638256163890004000) (lf 103915728511117) (lf 103915728511117)) (lf 69825498701903) (lf 94566926450732) (lf 981897974504915022))) (node (node (node (lf 113810124955787) (lf 1022398488668962828) (lf 113810124955787) (lf 113810124955787)) (lf 4094074925) (lf 1941613) (lf 918821191039942686)) (node (node (lf 102815008776331) (lf 6789068428839538032652) (lf 102815008776331) (lf 102815008776331)) (lf 5302231115) (lf 13872496543863466033208) (lf 810743598894448686)) (node (node (lf 8412526037914533249156) (lf 720657308400746516) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 48933972254741) (lf 3359079) (lf 918836586081779770)) (node (node (lf 1071953480082833550) (lf 6936768495413189017636) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 122609976598687) (lf 98964972961844) (lf 113258154295374)))) (node (node (node (node (lf 172037) (lf 1035953265466703956) (lf 172037) (lf 172037)) (node (lf 12550824099) (lf 7969840213335401267248) (lf 12550824099) (lf 12550824099)) (lf 1876069) (lf 113258624172110)) (node (node (lf 14027071633) (lf 1022420479841370138) (lf 14027071633) (lf 14027071633)) (lf 1515697) (lf 7449731119) (lf 981871588239163422)) (node (node (lf 2214764557) (lf 8560009903114404757516) (lf 2214764557) (lf 2214764557)) (lf 1062962225558880396) (lf 3244303) (lf 1026916379263762478)) (node (node (lf 11342766245) (lf 7674692292762348781588) (lf 11342766245) (lf 11342766245)) (lf 14564376728) (lf 3424633) (lf 1035930175722487866))) (node (node (node (lf 1384593) (lf 1026938369496318038) (lf 1384593) (lf 1384593)) (node (lf 9002857885867424759956) (lf 999917870841004094) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1908841) (lf 117656670683222)) (node (node (lf 14429659283) (lf 1044959918857977888) (lf 14429659283) (lf 14429659283)) (lf 8412634141899923931268) (lf 2023651) (lf 837764095133827116)) (node (node (lf 34636696870927) (lf 936825693676224524) (lf 34636696870927) (lf 34636696870927)) (lf 8781650092566125297806) (lf 3391803) (lf 927840486801653812)) (node (node (lf 12550758563) (lf 8560009910810986151962) (lf 12550758563) (lf 12550758563)) (lf 6510256205) (lf 981871589111578654) (lf 112158642438220))) (node (node (node (lf 5167751181) (lf 125352379449440) (lf 5167751181) (lf 5167751181)) (lf 94905178115550791936065562) (lf 109412288176133264657432618) (lf 774706003769131038)) (node (node (lf 1777817) (lf 1022431477910601798) (lf 1777817) (lf 1777817)) (lf 5973286981) (lf 8523817079) (lf 963864884700430380)) (node (node (lf 11476967587) (lf 7969930266636251168782) (lf 11476967587) (lf 11476967587)) (lf 1728595) (lf 3359067) (lf 1026919677798645812)) (node (node (lf 8707709976289488486540) (lf 846764695037116448) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 69825364451415) (lf 1026916381478387758) (lf 113257214541902))) (node (node (node (lf 1187857) (lf 1022398488803180558) (lf 1187857) (lf 1187857)) (lf 12685107381) (lf 7315693645) (lf 7896134291938117009438)) (node (node (lf 120409073868939) (lf 7969660049559096819724) (lf 120409073868939) (lf 120409073868939)) (lf 13893214411) (lf 2007229) (lf 918829987132964910)) (node (node (lf 10846892702916925472774) (lf 8560009907512451268628) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 52232775721031) (lf 3391851) (lf 927843785336537146)) (node (node (lf 62125695688745) (lf 7674674287159932289060) (lf 62125695688745) (lf 62125695688745)) (lf 122609909481630) (lf 1026922978548154426) (lf 1026938369496236116))))) (node (node (node (node (node (lf 1204357) (lf 119853210615892) (lf 1204357) (lf 1204357)) (node (lf 11879702701) (lf 8191201135623248773156) (lf 11879702701) (lf 11879702701)) (lf 53332690018385) (lf 963882479369502796)) (node (node (lf 3288473613) (lf 1022405086275698708) (lf 3288473613) (lf 3288473613)) (lf 34638576082975) (lf 1941709) (lf 963857187447930910)) (node (node (lf 981886983751221386) (lf 6789095450437302304780) (lf 981886983751221386) (lf 981886983751221386)) (lf 14698504387) (lf 14093884496544902529086) (lf 981880382318870574)) (node (node (lf 15503581351) (lf 8560027921910960783380) (lf 15503581351) (lf 15503581351)) (lf 16577716439) (lf 3441009) (lf 102262098264122))) (node (node (node (lf 1351813) (lf 126451891093588) (lf 1351813) (lf 1351813)) (node (lf 29140480991253) (lf 7674692312553558081592) (lf 29140480991253) (lf 29140480991253)) (lf 9003074085041039229124) (lf 6443139079)) (node (node (lf 14161191059) (lf 1022435873004388378) (lf 14161191059) (lf 14161191059)) (lf 13356277955) (lf 62129454063665) (lf 86869875097630)) (node (node (lf 499745) (lf 8191093036038052151308) (lf 499745) (lf 499745)) (lf 52232238784527) (lf 3457325) (lf 7896044232040197341236)) (node (node (lf 1400875) (lf 7969930269934786052116) (lf 1400875) (lf 1400875)) (lf 122610245001371) (lf 3359103) (lf 102263038083130))) (node (node (node (lf 900812294652559492) (lf 1026938370838528086) (lf 900812294652559492) (lf 900812294652559492)) (lf 135252279705766) (lf 66527500738633) (lf 7516979205)) (node (node (lf 1761439) (lf 1022425978875985968) (lf 1761439) (lf 1761439)) (lf 56630687948871) (lf 1108019663920054450) (lf 918828890037256236)) (node (node (lf 10805829775) (lf 7969687072256372719630) (lf 10805829775) (lf 10805829775)) (lf 62128917192783) (lf 3350935) (lf 98963563380788)) (node (node (lf 33538393350157) (lf 8560136011600552755226) (lf 33538393350157) (lf 33538393350157)) (lf 53332690034775) (lf 837764097616855084) (lf 112158239883340))) (node (node (node (lf 918828891648401540) (lf 8456634464) (lf 918828891648401540) (lf 918828891648401540)) (lf 103366643761306) (lf 1958115) (lf 810734800788160542)) (node (node (lf 14563942553) (lf 1022439175163199568) (lf 14563942553) (lf 14563942553)) (lf 14027399365) (lf 7986798679) (lf 94566456492076)) (node (node (lf 55528894308389) (lf 7674539170375017906196) (lf 55528894308389) (lf 55528894308389)) (lf 14430134419) (lf 3473761) (lf 1026919678603984948)) (node (node (lf 26941189316623) (lf 972865486348337184) (lf 26941189316623) (lf 26941189316623)) (lf 69825364418639) (lf 837768495663366196) (lf 963883578411368526)))) (node (node (node (node (lf 1597579) (lf 119854821228628) (lf 1597579) (lf 1597579)) (node (lf 3959857203) (lf 6789194543922755797030) (lf 3959857203) (lf 3959857203)) (lf 12986944728738332016672) (lf 112159112544332)) (node (node (lf 9731956877) (lf 1022435872601735188) (lf 9731956877) (lf 9731956877)) (lf 1432179320012783646) (lf 8523751535) (lf 86869472346142)) (node (node (lf 270363) (lf 8559982881516640485388) (lf 270363) (lf 270363)) (lf 114912724082829) (lf 3514795) (lf 95665968021550)) (node (node (lf 7046766631) (lf 6936804515414115024916) (lf 7046766631) (lf 7046766631)) (lf 53332287348809) (lf 3391859) (lf 963872581281824826))) (node (node (node (lf 581639) (lf 8456699988) (lf 581639) (lf 581639)) (node (lf 33538661720085) (lf 936852081955291196) (lf 33538661720085) (lf 33538661720085)) (lf 108203214782563847118798886) (lf 8926462036)) (node (node (lf 14161240211) (lf 1022413883174158368) (lf 14161240211) (lf 14161240211)) (lf 1613893) (lf 974947) (lf 86869875228702)) (node (node (lf 499725) (lf 8560081960708442816524) (lf 499725) (lf 499725)) (lf 122609573945543) (lf 3375413) (lf 918833285667848244)) (node (node (lf 11745468587) (lf 6493974574551758274586) (lf 11745468587) (lf 11745468587)) (lf 120410617757850) (lf 3473791) (lf 963882476215369804))) (node (node (node (lf 9597722763) (lf 1035947767908532314) (lf 9597722763) (lf 9597722763)) (lf 1515701) (lf 1049465172316979368) (lf 125353251962980)) (node (node (lf 5972893717) (lf 1044959920468590648) (lf 5972893717) (lf 5972893717)) (lf 127008023109831) (lf 7852564565) (lf 981879282807242796)) (node (node (lf 999887088878043278) (lf 7674566188674247294990) (lf 999887088878043278) (lf 999887088878043278)) (lf 101553310987325458780586000) (lf 3457359) (lf 963869282746941492)) (node (node (lf 90673421238057828838834188) (lf 6493992592248802672672) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 53332690001999) (lf 981879285692973100) (lf 1035940072535146572))) (node (node (node (lf 81605370651179753903570950) (lf 125352782266468) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 33539064504365) (lf 1859755) (lf 837756398552432670)) (node (node (lf 6107389979) (lf 5903624713299868942348) (lf 6107389979) (lf 6107389979)) (lf 15638077641) (lf 66527500640313) (lf 94566456623148)) (node (node (lf 125906229502117) (lf 6493974571253223391252) (lf 125906229502117) (lf 125906229502117)) (lf 46734814781461) (lf 3424613) (lf 918836584202731578)) (node (node (lf 792729753094504590) (lf 8191327234213792120864) (lf 792729753094504590) (lf 792729753094504590)) (lf 122610245099727) (lf 98964972765236) (lf 113257214640206)))) (node (node (node (node (lf 873787397950750852) (lf 7516979284) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 1532083) (lf 8560118009296671146032) (lf 1532083) (lf 1532083)) (lf 1892579) (lf 1026933973664432206)) (node (node (lf 11879456909) (lf 1022407285701640218) (lf 11879456909) (lf 11879456909)) (lf 1548465) (lf 7449927759) (lf 963857189729648670)) (node (node (lf 4093861901) (lf 7674566187574735667212) (lf 4093861901) (lf 4093861901)) (lf 936861435992506508) (lf 3293449) (lf 963865985285799982)) (node (node (lf 3825606697) (lf 846758097967349780) (lf 3825606697) (lf 3825606697)) (lf 66526963769369) (lf 3252619) (lf 981886981401952314))) (node (node (node (lf 1384581) (lf 981902374027870294) (lf 1384581) (lf 1384581)) (node (lf 103916265447573) (lf 8191327249606954909756) (lf 103916265447573) (lf 103916265447573)) (lf 9076870068535266394310) (lf 1026938371710943318)) (node (node (lf 83572884127876) (lf 972865487086747680) (lf 83572884127876) (lf 83572884127876)) (lf 97926090784102505085681668) (lf 2007267) (lf 810742498443296812)) (node (node (lf 52229017165851) (lf 7969840193544191967244) (lf 52229017165851) (lf 52229017165851)) (lf 113813078204559) (lf 3178809) (lf 918833288486420532)) (node (node (lf 11745452195) (lf 7674566195271317061658) (lf 11745452195) (lf 11745452195)) (lf 6107603021) (lf 774706006252159006) (lf 1035940071327039564))) (node (node (node (lf 10403045515) (lf 119855224127578) (lf 10403045515) (lf 10403045515)) (lf 94905178124558541550665770) (lf 909387) (lf 126452763705446)) (node (node (lf 1253525) (lf 972880880249536572) (lf 1253525) (lf 1253525)) (lf 1035945575865450695) (lf 2007221) (lf 94566053740588)) (node (node (lf 2617548835) (lf 8560136005003482988558) (lf 2617548835) (lf 2617548835)) (lf 114912791199888) (lf 3424597) (lf 963869284760207412)) (node (node (lf 103915460010125) (lf 7969786161343779700768) (lf 103915460010125) (lf 103915460010125)) (lf 53332689936415) (lf 94566926499884) (lf 113256140800078))) (node (node (node (lf 113811198828687) (lf 1022405085738827788) (lf 113811198828687) (lf 113811198828687)) (lf 12685107381) (lf 7584194661) (lf 918821191845249054)) (node (node (lf 120407194820747) (lf 6936642381429482881036) (lf 120407194820747) (lf 120407194820747)) (lf 6107537483) (lf 1040507) (lf 837765193840148526)) (node (node (lf 8412526040113556504708) (lf 7674566191972782178324) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 5704818709) (lf 3408231) (lf 918836586618650682)) (node (node (lf 1071952929991475342) (lf 7969786163542802956324) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 122610177982670) (lf 98964973010996) (lf 113258154360910)))) (node (node (node (node (lf 303109) (lf 125351842578516) (lf 303109) (lf 303109)) (node (lf 12550824083) (lf 8191201142220318539824) (lf 12550824083) (lf 12550824083)) (lf 57731139018789) (lf 117656670355540)) (node (node (lf 14027202705) (lf 124804905025562) (lf 14027202705) (lf 14027202705)) (lf 1515681) (lf 16040911055) (lf 981871588641816606)) (node (node (lf 4093911061) (lf 6493992581253686394892) (lf 4093911061) (lf 4093911061)) (lf 1062963875027648652) (lf 3326223) (lf 95665028595758)) (node (node (lf 15637749927) (lf 7969840197942238478356) (lf 15637749927) (lf 15637749927)) (lf 14564262040) (lf 3449251) (lf 102262098362426))) (node (node (node (lf 1646737) (lf 1035945568885276758) (lf 1646737) (lf 1646737)) (node (lf 9002839869819446395028) (lf 7674737355146901635140) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 62129454243941) (lf 119855693693018)) (node (node (lf 1302681) (lf 1022424878559035428) (lf 1302681) (lf 1302681)) (lf 1026930679425286276) (lf 2023635) (lf 837764096207568940)) (node (node (lf 52228882915343) (lf 8560172032700990390284) (lf 52228882915343) (lf 52228882915343)) (lf 8781650092016033906830) (lf 3440955) (lf 927840487338524724)) (node (node (lf 12550758539) (lf 6936768489915630878746) (lf 12550758539) (lf 12550758539)) (lf 794709) (lf 86870344859678) (lf 8043744298613848326220))) (node (node (node (lf 112711552868493) (lf 125352782102624) (lf 112711552868493) (lf 112711552868493)) (lf 103916399648923) (lf 1958125) (lf 783713202218582046)) (node (node (lf 10805780629) (lf 1022435875957178438) (lf 10805780629) (lf 10805780629)) (lf 5973352521) (lf 8121147495) (lf 981879283209945132)) (node (node (lf 12013838499) (lf 5903651739295679725588) (lf 12013838499) (lf 12013838499)) (lf 5839167571) (lf 3440987) (lf 1035926877187604532)) (node (node (lf 8707709974640019669132) (lf 7674692299359418548256) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 52232909938719) (lf 95666438012974) (lf 113257751412814))) (node (node (node (lf 1140973581) (lf 1022405085873045518) (lf 1140973581) (lf 1140973581)) (lf 12685058221) (lf 7315693613) (lf 8043708244528061857822)) (node (node (lf 837756402512576650) (lf 8191020978444014092300) (lf 837756402512576650) (lf 837756402512576650)) (lf 14698520779) (lf 1941693) (lf 7896125293534955274286)) (node (node (lf 11745435815) (lf 6493992585651732906004) (lf 11745435815) (lf 11745435815)) (lf 12618104419557713788998) (lf 3457387) (lf 963872580610719802)) (node (node (lf 62125695688721) (lf 8560118002699601379364) (lf 62125695688721) (lf 62125695688721)) (lf 1004422578034032798) (lf 102263507779642) (lf 1035945568885194836))))) (node (node (node (node (node (lf 1597573) (lf 1026940568519524436) (lf 1597573) (lf 1597573)) (node (lf 11879702697) (lf 1044925280483262500) (lf 11879702697) (lf 11879702697)) (lf 6510288977) (lf 981896877879017548)) (node (node (lf 3288604689) (lf 1022424877485293588) (lf 3288604689) (lf 3288604689)) (lf 69823216705583) (lf 1941677) (lf 981871586225848350)) (node (node (lf 2214813717) (lf 6936669403027247153164) (lf 2214813717) (lf 2214813717)) (lf 14698504331) (lf 14093884496544902398014) (lf 95663954755630)) (node (node (lf 1035923583082487970) (lf 6936768486617095995412) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 9076798002144061571270) (lf 3457393) (lf 102262635135034))) (node (node (node (lf 1613957) (lf 126452293746772) (lf 1613957) (lf 1613957)) (node (lf 33538930286629) (lf 8560136028093227171896) (lf 33538930286629) (lf 33538930286629)) (lf 9003074085041039229092) (lf 125353251864660)) (node (node (lf 1269907) (lf 1022439171539320858) (lf 1269907) (lf 1269907)) (lf 13624729795) (lf 13577312605488510992464) (lf 8486529181489698734110)) (node (node (lf 4093812749) (lf 6936768482219049484300) (lf 4093812749) (lf 4093812749)) (lf 100949364644900102929465414) (lf 3522861) (lf 837768493180338228)) (node (node (lf 3154485291) (lf 8191291198819703324692) (lf 3154485291) (lf 3154485291)) (lf 122060489244874) (lf 3383707) (lf 927853679062138956))) (node (node (node (lf 1138699) (lf 1035945570093285462) (lf 1138699) (lf 1138699)) (lf 1515577) (lf 66527500738601) (lf 7516979207)) (node (node (lf 117658348617874) (lf 1044959919931719728) (lf 117658348617874) (lf 117658348617874)) (lf 98531217785703672605851654) (lf 8121131109) (lf 927836087681400876)) (node (node (lf 14966595743) (lf 8191048001141289992206) (lf 14966595743) (lf 14966595743)) (lf 62128917192781) (lf 3547567) (lf 98964100251700)) (node (node (lf 33538124849165) (lf 972862187813453850) (lf 33538124849165) (lf 33538124849165)) (lf 53332690034767) (lf 918828890909671468) (lf 112158642536524))) (node (node (node (lf 1171471) (lf 8456700000) (lf 1171471) (lf 1171471)) (lf 846779546229620890) (lf 1958091) (lf 7600896314765679738910)) (node (node (lf 1269787) (lf 1022439175700070488) (lf 1269787) (lf 1269787)) (lf 14564270277) (lf 16577781975) (lf 1026915280557473836)) (node (node (lf 55528894341157) (lf 7969687075554907602964) (lf 55528894341157) (lf 55528894341157)) (lf 14698569923) (lf 3490145) (lf 98964503134260)) (node (node (lf 34637904994319) (lf 999887084515213344) (lf 34637904994319) (lf 34637904994319)) (lf 52232641437727) (lf 918833288956182580) (lf 981897974907617358)))) (node (node (node (node (lf 1335443) (lf 119855223881812) (lf 1335443) (lf 1335443)) (node (lf 1482931) (lf 8560081975002093977638) (lf 1482931) (lf 1482931)) (lf 827491) (lf 963883578881130574)) (node (node (lf 10805715087) (lf 1022439171136667668) (lf 10805715087) (lf 10805715087)) (lf 12685090977) (lf 7584211023) (lf 86869874999326)) (node (node (lf 1812111373) (lf 6493974566855176880140) (lf 1812111373) (lf 1812111373)) (lf 114912724033677) (lf 3178761) (lf 8043744282121173909550)) (node (node (lf 3288670245) (lf 7674674278363839266836) (lf 3288670245) (lf 3288670245)) (lf 66526963769431) (lf 3424627) (lf 963872582355566650))) (node (node (node (lf 79791760605869320014184452) (lf 981902372954128470) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 93091568025198314593337380) (lf 1044938474622795836) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 108203214782563297027211302) (lf 8926511188)) (node (node (lf 3556974613) (lf 1022424878290599968) (lf 3556974613) (lf 3556974613)) (lf 55531042021443) (lf 811059) (lf 86869875294238)) (node (node (lf 1302559) (lf 6936804511016068513804) (lf 1302559) (lf 1302559)) (lf 131406606508239) (lf 3424565) (lf 7896125296833490157620)) (node (node (lf 11611234467) (lf 6789122479731647971354) (lf 11611234467) (lf 11611234467)) (lf 999919527894007962) (lf 3506559) (lf 981896874993287244))) (node (node (node (lf 10403029131) (lf 119854284406874) (lf 10403029131) (lf 10403029131)) (lf 1515689) (lf 128108541313192) (lf 125353252028516)) (node (node (lf 3825475609) (lf 1022424880169648188) (lf 3825475609) (lf 3825475609)) (lf 963883583378350274) (lf 7852564533) (lf 94564443127852)) (node (node (lf 1318945) (lf 7969714093854136991758) (lf 1318945) (lf 1318945)) (lf 114912858316945) (lf 3178833) (lf 8486466143189543338036)) (node (node (lf 95119232770189) (lf 7674593220167616217120) (lf 95119232770189) (lf 95119232770189)) (lf 69825498701911) (lf 1026915281966759980) (lf 112158642667596))) (node (node (node (lf 81605370723237347941498886) (lf 126452293828710) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 4094124085) (lf 1663147) (lf 837756399626174494)) (node (node (lf 102815008776339) (lf 6051198665889813790732) (lf 102815008776339) (lf 102815008776339)) (lf 15638143177) (lf 13872496543863466164312) (lf 7896017207143898185774)) (node (node (lf 6641602578041397330052) (lf 6789122476433113088020) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 5973385285) (lf 3457381) (lf 7896125300132025040954)) (node (node (lf 1071953480082866342) (lf 8560289137286418513952) (lf 1071953480082866342) (lf 1071953480082866342)) (lf 122610245099679) (lf 1026919680013271092) (lf 113257751511118)))) (node (node (node (node (lf 1089541) (lf 8053850196) (lf 1089541) (lf 1089541)) (node (lf 1466531) (lf 846773491130138672) (lf 1466531) (lf 1466531)) (lf 1859779) (lf 1035941172919189582)) (node (node (lf 14026940557) (lf 1022413882771505178) (lf 14026940557) (lf 14026940557)) (lf 1548449) (lf 8523735119) (lf 963857190132301854)) (node (node (lf 221197) (lf 7969714092754625363980) (lf 221197) (lf 221197)) (lf 8707800064226900869260) (lf 3326217) (lf 963865985822670894)) (node (node (lf 7046832169) (lf 7231970434992514236436) (lf 7046832169) (lf 7046832169)) (lf 103971162662587912732344344) (lf 3375481) (lf 981886981804605498))) (node (node (node (lf 1646725) (lf 981902374564741206) (lf 1646725) (lf 1646725)) (node (lf 6936804533563976614036) (lf 8560262131081817030716) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 9076870068535266394278) (lf 1035945570965700694)) (node (node (lf 98966046916740) (lf 1022435873407041568) (lf 98966046916740) (lf 98966046916740)) (lf 125907840311491) (lf 2007251) (lf 810742499382820908)) (node (node (lf 34636831121423) (lf 8191201122429109239820) (lf 34636831121423) (lf 34636831121423)) (lf 8781650092566125297862) (lf 3277113) (lf 927840484922605620)) (node (node (lf 12550791339) (lf 7969714100451206758426) (lf 12550791339) (lf 12550791339)) (lf 745557) (lf 927828393583034398) (lf 112157702914124))) (node (node (node (lf 11476885643) (lf 1035953265466703968) (lf 11476885643) (lf 11476885643)) (lf 94905178124558541550665754) (lf 909355) (lf 8926511216)) (node (node (lf 1319065) (lf 1044959920737026108) (lf 1319065) (lf 1319065)) (lf 1035945575865442498) (lf 16443547829) (lf 94566456393772)) (node (node (lf 3422855203) (lf 972855590743687182) (lf 3422855203) (lf 3422855203)) (lf 114912791167120) (lf 3359063) (lf 981883681256456244)) (node (node (lf 6936768500368374268044) (lf 8191147090228696973344) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 69825498701855) (lf 810743599364210734) (lf 1026933971449708622))) (node (node (node (lf 783713206245908618) (lf 1022424876948422668) (lf 783713206245908618) (lf 783713206245908618)) (lf 12685107373) (lf 7584194637) (lf 918821192918990878)) (node (node (lf 120409073901723) (lf 666609714825691148) (lf 120409073901723) (lf 120409073901723)) (lf 6107553867) (lf 1007707) (lf 837765194645454894)) (node (node (lf 8412526040113757855876) (lf 7969714097152671875092) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 102762974708232082422267924) (lf 3424615) (lf 927843783457488954)) (node (node (lf 1450033) (lf 8191147092427720228900) (lf 1450033) (lf 1450033)) (lf 122610177982622) (lf 102263507550266) (lf 981902372551442516)))) (node (node (node (node (lf 565253) (lf 125352379449428) (lf 565253) (lf 565253)) (node (lf 1482805) (lf 8560136023695180660784) (lf 1482805) (lf 1482805)) (lf 107598678076773038304280644) (lf 119852807913479)) (node (node (lf 1220755) (lf 1022424877887946778) (lf 1220755) (lf 1220755)) (lf 1450145) (lf 16040911023) (lf 1026907583170740254)) (node (node (lf 270357) (lf 6936714439023520940044) (lf 270357) (lf 270357)) (lf 1695823) (lf 3227941) (lf 95665565466670)) (node (node (lf 12416524453) (lf 8191201126827155750932) (lf 12416524453) (lf 12416524453)) (lf 1794139) (lf 3473785) (lf 102262635233338))) (node (node (node (lf 1384601) (lf 117655261151318) (lf 1384601) (lf 1384601)) (node (lf 9002857884217955877012) (lf 8560181070686570725444) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 66527500755045) (lf 1026940570734198874)) (node (node (lf 1761433) (lf 1044959919126413348) (lf 1761433) (lf 1761433)) (lf 1026932878448541828) (lf 1859795) (lf 7600977387255553949740)) (node (node (lf 52231030431759) (lf 8191327223218675843084) (lf 52231030431759) (lf 52231030431759)) (lf 1712209) (lf 3473723) (lf 963869282075836468)) (node (node (lf 1417261) (lf 6936804518712649908250) (lf 1417261) (lf 1417261)) (lf 794701) (lf 86870345105438) (lf 963882476886474828))) (node (node (node (lf 774698310208405636) (lf 126451354222688) (lf 774698310208405636) (lf 774698310208405636)) (lf 103916399583387) (lf 1941731) (lf 8043564129339985739806)) (node (node (lf 12416393365) (lf 1022439174492110918) (lf 12416393365) (lf 12416393365)) (lf 13490512069) (lf 8121147479) (lf 1026915279752134700)) (node (node (lf 11476983971) (lf 6493947549655459119124) (lf 11476983971) (lf 11476983971)) (lf 6107619411) (lf 3539291) (lf 98963563479092)) (node (node (lf 8707709976289488437388) (lf 7969840204539308245024) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 69825364451407) (lf 95665565057029) (lf 113258154065998))) (node (node (node (lf 2214731791) (lf 1022420479036063758) (lf 2214731791) (lf 2214731791)) (lf 1548469) (lf 7315497005) (lf 927828391100006430)) (node (node (lf 981871590588432522) (lf 8559955859918876213260) (lf 981871590588432522) (lf 981871590588432522)) (lf 13893198019) (lf 16376496316) (lf 927837186387722286)) (node (node (lf 15503532199) (lf 6936714443421567451156) (lf 15503532199) (lf 15503532199)) (lf 14967054551) (lf 3285391) (lf 981886979388637242)) (node (node (lf 62125695672361) (lf 846766894060372004) (lf 62125695672361) (lf 62125695672361)) (lf 6510338137) (lf 102263507845178) (lf 117655261069396))))))
set_option maxRecDepth 524288 in
private def p15105 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x12b42578b059516297412a4b03833e05c2580c56109e12bfe2798afd8a2e165a03fc08100fe274a4a4c04b00d902260448083129110e6274843895f70d7c1ae880e95f32be43b484d110592be626484cb0e91164e16f859295ef15842d54af589a60af41894317804e008418b4a6b842a29aa070c0e101712bce049806495e312740c1843889ef126427b4aef84f22932576c75f10b2059c3704aeb89b6141a3bdc0a7018d1dce3bd83410ee52ba60b1842089cf127427382cd08692b9e0b384cf08412b9614584990a112b2e13b8aca95c713742c74ae1835a07c256fc1ad08e1097612e84c495bb139c2624a4b893a292a132c1bd04c92b6e21d8436945f06dc5174ad988de076a56bc03b007e054a56ac03906b12b4e074825695a309ec27f4acf841a096a566c4a108e12b2e0d88260956b06c45174a9b80a229e253dc2fd074d292e1668336945f09d422545a794ba141a0aec15d02dd151615282ce856b0ad42a2802e8aaf15cc27785570b2d14ae12382388a2b131c21f84f08407145429582028b4706640c5856e8b43015403c459d814e03f22cdc4c9072613ba2cac38f09dd164e15282d28b230e2c277458989ea292a2c3c02114f515ce2728ab48adf1044565442b823a15ba0b4c4f9145d007600e8168883f103c20f42c7882210aa15ac01f056901ae014806a80df00a4037406d805201b20bdc02b02f500b601682c68a0f13d4283442d882210b22b5c5a30ad5145e2d385168aaf169c2b9454b8b4e155a2a3c5950a9514ce2a385328a4f151c293445b8b12116a2b6c5890b0d15862ce859a8a5f167429745558b3a15522a4c59d0ad915162a285488aa715142a9452b8ac214aa2a1c5a10a8514862d085208963164c258458b8b2212c228bc58b096100be28b802e8a2b1454017450f8a1e00ba2b3c48b08222a6a285c4f50acd095627c825484af13e412b425b89f2096a27bc4f50a150e8e27b83a28843103c210405f812a017a551c41315452a4624b8a9085af066c16b40b3804602ca0b8c02502e1018e010806280c30084030416188320582155c417055502de01180b6816b008c05a4439882a10e253bc02314ed019601080648173008c05c44278826109a21bc415086d10d620a843482df00940b74177804a05da0b9c02502e505d601281748577009c15d42b9804e0ae215fc027057d0af601382bc8583009c1604429882610a21b2c46d037a06ec262836386c60d9400a4acb892610b20e4c47d02ce072252bc11f024623f22a0c913025225ca282c5410a8e1412292c5890a4928be0d58a56945728ac517454d8b121532515c41d14552b261ed8502920f15bc488810f136115be083811b120d14162d885048a6315bc2c485308a4715b42ce8522958f16242b745118b2a1444017458d8b4616342584ac5899e163e2ce858f096114662d085188ab3026c0224513805e144c2ac451f8b2a147a561c6510089040e04880448203040c004810085530d8415482ce958303640634169831e05a2525c48d07b6138c5254abf8a8e15022bcc5890af12af625481f703dd10be208842e957713842498502957311ac25f83ac956f06dc54a4ab5858a10aa559c1b7153f09e452f4a4985f60c4a523ca4704ce292410d821d153d2ac6289802e948f11bc0dd81bd148d15f6246850288b715f422d4a9d8986086c10e8a9d075d2abe1b38014955b01d419d455b8b4e156a284c4f50a112aae01e804102a52aa6166832c8acf125c284450d877a1d1a1cdc50d0acd0e661cc804107352a4e07b8a9285ff0c0c17f8014954f0c042bf450589ea13842498504954b105424e82cd09ce10e2551c19d0336109a550c4150832061a525ca4b0a052a7e1838a9d860a005254dc43d08592a662bb85aa952f105c20c8014952b08541344a9386c20fbc1d74a9189c60f942814a8f8b4a1602546c48d151713d42824a89890611c2543c41309a612042134a85842a09e454245778b3a15da2bdc57b08b510be162842e950b11a41304a8188ca1174540450389ea140a541c33f094d2a0626984268aff0d841d345298b1214a2289c57f0a2529fe10c80a909890b4615282d0848300940cd815902e508de11b84b90481017e01081d300bd02961b083a88147029405184c488970844130433389d6031a196c4e908950b5e0ac8170854f0ccc15382ce85ab0b5c53f82d505a60cb4152831294ff0b7c170831285af0ccc16b4a7d893a0bec238424b832a092a059c0a101be02ca53dca7900c212240ec4a798042017a52dc0f714b529de04f80b694eb13d4144825914ba142a539c4a1067929c607880f5002914e62d3853886ab05f410381f286a30d4401e8354948b29141d74a6f877a208a52dc1b104ee099223fc47f14b5108e20784cf08fa108a536c211047d1096209842494d713ac2624a6985fa0eb2533c48505fa13fc25b83ac84b313d414480e904e206a412c4a6584e6059c531c0b112fd158e2d2856294c30d841f68301075d297e10a826094bb16a429dc5a30a75296e02d81cc94b30d8418083ed074d295e106825494ab0854529c1b704c1108e0b3842294a30ba42274a4f8a3216842a74a4d842a098a525c45b0b5215ee2d1857a8b4b169c2d24a49875a130c1334a47875a29161b383690029112e20a849f030a10e216bc2a705ad112622480430895) (q (ReplayFast.packedGroup 6 0x2ea617382b8974f009401081d6801b003400880fc81bf037c58542f785ee0e8a5c5c4410951099e1d483ab098611bc1334b2588ea2c924afcb8b04cd23de4af811f11ed2e7e24884a8935b2ab45af82b891ef257c08989ac8a83150408f812311ed257e4af810d12d92c6604b857e83df06140f74869888221a22d0c04d0b42024458c4a81889e109a0d0c1a1089e1092218c19b08622a025afcaad00860ba40b7842696072a8c574c42714a210a20a6c07502992ab621481a102dd29b626d84e31001160e2508aac84d306dc1344537809e018a171c443098e11d4590851303ee16b457481d8833f08440cf80a114da2c0c11d419f8422160c0b8803f033e2d7a0d1c1a305c61142154c18509d210dc122843b048e13c204fc09f018d05860da818102c10a9e21b832d05c60aa415383ac860b0ea41d5836905b70c1c00a41fb86ce0c141d341eb9642144c0fd81fd0b5a0b6c294802b005207aa16dc5130b5a2b1c20f85ab0ac22c8422184db174a13bc06982db0a6e092a58ecb9f16392e962218ba39602144a590c48d08ea144c2218b20957b127c21b818508762af25d0c32d086e0b8c1674b9f8016003c07f4b8388f611d43db4b2d965a12a25b5c05b04e6247a594caf70a252b4e106826f15a52bd6106826d1651206e221881a955f06f4557455789ca155a256c48515e90c9616e832486fb0e2c1be445388a612b2025c083009501b6041806c886306742184b39860a2e0a59ac0211671145626e8514889709ec2254b1186022daa20fc475083d15ce24a857295e313a4578404980fa012203fc08300fd022604580888b4713842d1456f89c215ba026c04d16210b7e16f8b34973b0b9c5a2454585be1512168c2df05a10b5e01282d69737128403a81f488e711cc3678479102911ce2398b9b1022134c5ad4b9b88ea20525ccc2770f0105b6107824d02d92e5e177839c972b0bf40bd4b9385ba022c2874b91812e01925c7c48509fd0cc60488331029616825c6c4a106710c96202832506991f9604a857e8ab3293c1a6435988d211bc19e405980b2015c238409b81360d621f3c0d70ab107ce0f986970d060f6434e41f383e61f941f0883883e70f9c1ee87e883db07cc23481ec82870bf42428143096e13fa53ec48114f9112e22584d51717118c27f4aa787860fa455387f8971316c42844b8787560eb41b083fa92830a2c034894086230c440278ab914392e1620b841300820af22b1c57d0ac610325c1c00d00220d9c07e83ac9703024c2bfc04f14f1050e1d68143074d05ee1f7857e815b0e0c06340ab815a02aa0aac15502f52dfe18680608097012c0364b49969229ba0efc14702a5075e0eb846303bd10c6218844e96fb002453c4b7b85d20af25bcc2e305a52dde04980608ef705043bd4b7594fe031a5b9c14b06390236026808d00c116fe2df804496e300140224b6f80060112190c2d906420d325b6c039007a0e7250ec05100a611c20cdc19b143901b6191806c80d707940354b11811a29e22a5c021012601121bec4df06ba132427985970a960df2141c28316212dae1f883a696d305243bd4ab1870202a406342db803e0b6c5584b67809601aa215c42b11d6042c47a4b6589aa134c0b94b6380aa2a5a40dc44110351f3621e87cc80ef0234026807696c329dc44841dd804a00840ee4b5f816a08ea5aec487096a2d6e14084fe96b308ec5abc0d5013e02d25aac8af020e227a5a9c11311252d4608688a6963f11d458f4b4f86420dec3e84b4d81ba02e240fc81f087a20925a5c0a1016d2cf6209841916792d2621f844110b114b629c852c883b10744574b4780e20cea5a2c413082e0af2466c8bf112208ac4664b4381be02e25a0c5a90a76095a59dcb3b117521ce08f812310e52cee0868b3a967f0f9433f47e387d61f8a59ec19f02e52cee454811f0246224443c80a11673013c54b409d813a0d5a289c48d09b62a2a1cbc513072d2cd615282bc96130ccc5844a1d82b205ba10dc21b037609820d0c42903421092132c0fb04c9107e263841e940b24dc50281c314392a7607b8a9d16692abe23781bb155e0e9a59bc2fd07552cd607b8b3504d12a762618a9c966b11bc0dd81bd148915ce20885729667035c0634b318a2e129a2abc48f082211042ab4a9d875e0c1c54e4ac989c62b22549ca9301ee11bc1344b2f888613ba53ec4d309fd135e07b826284fb105453e4277836209dc52f416d89ae05b413e823896472c8c21044579516115c12a4b2d89e2145e2b0858488b7116c2c542238446145a595c48d08ee0d1c2534b2983520952593c1f709512c7e24684db08862c7c545452b8b5a16ac5638561084213c40b1852a96432c842d64583842229b411c80df016915ae2b5858296032c042d54b258886108459184f0883f110c20f4b238ad61662574cac715d12c862b684a8963f2a3c2534a6f94de217a58bc35106b2024419e431d809a023453c806100f201dc17d84a1162d07be24f81ee862b0c742308314963b086c0dd8266963702741ac4b1988ba119c18c4b1789122b7a58ac04300760d5a21bc4e9093e061421b4b1388c211bc0ec4b11890e2c3e26a84fe861b0c341888470815702ac2624b0d841e1312585c0a101692c2612184c4960f013c03044af80ae03fa037c21900290126024806e80f301340468078895b) (ReplayFast.packedGroup 6 0xfbc3368b3900de26b41838b8700b21684218894103da1bda0bdc1a3045e05ec101c3990ec61e843728843016209cc577827907162d2c4ce417b89a6104c53587a08297021426484f906ca052c36f875b04e206a4106885d09b61234582884d0e361a7c5e180c5073220ec1ae838b0b22166429d858d04b6043446a82971169052e042822f09a629f4135853109b6052c0bd820307821b0a101c085088e123426d848109a608bc26481a9041602c41068b0505520d741bb85850b56191454882f108de0c043808203157a1faa154c3c10f7d082e1e0873082f7123420984eb06c2031426283c10416213433a414b810a14c424684db14fa09ac24084d3082608bc17e82b705220a540bd814b0d661b6c058820d06ee2c142d586450d622a440d28bb50d8d052e11784db010a12340bd848109a613e426481a90b4e02c4106884d160a1914297837704621a4c38882a902c60e9c58883ad084e10a45d0814b14a22a8c0f645a789b6134c2408bc1045e1d342d386650d42130c03780f507591a8604284d309022f0411786a10b5615842c8843b0882109c3ae819b15c51a8624684db0a26140c14383c317961bc20bdc48109a6104c12984eb06c205ec53f84c5075a082c10b80fd109a2c145af805900aa198421881ec8c8b14f42d5825b0a06039c1e183aa8a6329f4117853107821f1a298c26b0902134c20982fd056e0a5414b86e50ec606a4058820d0a620e64421838b06ee14f412d80e7075a12f4051810d12ed14c626984811782104c275836102f6028c26283ad0d4a085c0378055009e2d7c02c854108620a140f68720845f08bc42585310f262a7c5778277089609e40dd8b4b0dba1d5c0ba8a648a630214117884b088614c414086450eae02c4137820d10a6136c58287190c8f07bc2248a77134119161418531810a08bc425844308ea132436e827106ca1d5c058820d08b7059c573853104610d9610784d5049a09fc5ac422f8c7a134c1178793153e2bbc13b8215089609e41b28b4b0dba1d5c4178399016209cc1c5899c845f12042698b5b14fa021442984db0dba09c40d18757041a2c1438c822f091a213434c80b1035213d424084d309920a5c062882f07320d741c5859106ee166429e858d04b6043445a41a38902134c13f84fe810b116c432884f010a068c13b879c8347068c3f6431787821dc20d1c08508361e743708a9f089609e418b81b703761d7c57686a10e3a05d4139828b13fd0216042848705020a0c3af80b10fda1d7c106826f09b6106c53384ff169612cc25c8b050e3a068c42f8449087e2682042c4c90c8e1914370827110b21d7c0588085078214b41ad87c301ce29a242cc4d504fe0f045c787c28a5b08340d4816704b614b4118483f82ea15560b3827312fd116e22d826b04f20a0413f8865109e1e7442c86e10ebe02c410685550fdb0f043e145558352120426984db05fa155441f85a706ee1a8429e85ab04b62a440738a950fd9155652c817b0fda1a8424b83eb14e90dde1c5835d099215542b08bb706ed2c16143849903562c125dbcbb70b21169e144825907d2169a535c36114d52d0602c80fc909b03a41448b411515162e2218475091a16b41b5856d0d661bc40fc84a886d7110c23a84db099216b42d5836b158e1584299c421044213c222dca7d10b102161368084888f11e423b86c286d7110c20784db09ea13242d685ab158e15841b5858e888b11bc0f8422f8876110421b884c840713d4208849308b5021610681a909b613d4207847d02ce162c2588ac70a4a14cc55f8ae7039207341178255088e11140428249050e080a5e9c20f049a09125e8c5a90a762bd20a6c3f102992f3e52e8ad2979b11a40ed42a98ac20d6c26180f305512f2e0fd83ab074e03d407884bd002a060412242db83f60b6c1d34bc9892e0fac281456f887e15ba5e3c3db0d252f1610282a0977300fc0634bb18356096a42bc44310ad07be0d6820503dd2a060b78b5f15010b5e25a841305ae08e259fc0b10cc92c3637b81ad176901be10b806e84bb0d8427d825d014920f6031853700a60eb2154c2a910792a5618083f1075503561b084eb01a908fe0128023047d035626a8b0c813f035404f41bd80c614dc0de8a948fc701d40f6467f87d220ba229c4f508a50c5e24282fd177203dc0de81bb07560eb41f8836706d20c5c00a42a985521c4222bc45707d22cfa22bc7e30d25114e22984b10b1e2afc2d5845688a7116422943e18cfe0f841f583e30fcd0f8642983e10fe119fe352869907be19fa12fc25f08e10c5e01b803106ae0c5a510c40b14411ba609389008dcf1b9c21f86e88347068c5d84bc38876110421b8856975f2e5c1778bae95fb137c57e859095bf121c5ae8ade9783009c0128428977f0bf418c4ae389d20912079c41115c503be07980ef152d0d962758364977b11ac26242a797420a9c0fd4bbb816217d25dcc0f715292ede21d82ad08490dae277836b083d2e2e2458b8a885b122c22084dd085914a620885288147028c05b416182c6085c0b042b780260adc5564591899216425dac4a1060211c25d9c2b3083d2ec60c28244834710dc0d1832c8b23137c2c84baf807e11425d6c4750886129a5d5c48f088611d41598343083e15ae2b584a695b703b434e452989ca163a0f4c5290ada07a4254817915b5))) (q (ReplayFast.packedGroup 6 0x1e7c106833310822e543518ad314ba085224ac66110a2114c17e886701321e7c25b84d514d20e9c3b080e7078608341378257157e16c424a44538f8a0f0440b442f85c20b4a1d7c4e5085d0d565de83ae86670d742718452842b02643cf8289092a0fac1f486750fdd05360a680c51081053632484e31522140c3f783c3060212842c1807506d605341aa82e107cd026657784d704ee1b8c04c82150ec209cc19980b304f219944ca433384f2198442882770dc6026410a876104e603e426b89ff144608ac05b8994842b085426a824d04ea08e204cc44b04ee0264127816f02b62a7a04cc277033602640a782150cc2214407b80f909ae091453b8333007215fc2a0409984f21a7c13b86e30cc2214428586930a0e03dc56b84d704362954225816f13fe070c50b809904111a7e13b86e30a161a4c2838b8109ae09e4498450b84f209dc37187c500b614dc26b893104e6112c3b0450789ae09dc371850709ae09dc371850b13b61a4e139855b860e1d82285c4d704ea1d8440b8b4b016225ca283c7c50a6e016c48944958a1614242838abb0fde126427188610e3e2aa442042198b4a156c1af83db04322b22217c495085d19d652c88408ccb02c440b44d784f2219c559871f05161a8c10a84d710a219861db88168a5314a4430465b952a1a8c14488668c8f16644338389109108f626a8025004608f2322c34f168d165626f85948b4f0f543f4459f89b6167a2d0ca830b05167e594822e8b3b03143fb459b850e2c822ccc3930059165e26d805915ee08ba2c8c2cd14962bc406182fe866b11bc19a81f48b1f07dc0f8458d8b5a2b922c5ca2b13fd159e21e86aa8abf1234284455d887a29022a3c37f0731150e26d8b0100b114c640e8829087e208a295c81b103d015602a859c8a472aac04d451786020daa241c4830f3513261e784e30af9120e1de878288b3136c28142ab85560b9458b4455836a2ed20e9c1d30fc906de0db8acc85af130416b42b789060ada192c0830649111e23e8ae68863131c2954427807611421f7c26f04e21ada1d1ca5712f204a448c438b81ce14b21bec55d0abe163c55f845904b50dde220843f0ec90c1e242830686df12045e042c185820aaa1b5c07514e50c1e13f8b0e85c7110c117851705b50956245844104a90b6e2478345094d0956598859a835706ac12a42b1891e0d145d642af900a0e3c3fb42a9868a12aa146c48d094d098e3d38a590f5908be2638b2e8443131c23d8420843b09c413786b4840b01d410284a115c1086622a83a2842f128456f41e3882a078a105c21d01f2098a071c0e302a5080e0138021063507ae5e8851283c70d8456e41bb85fa2e3c25b83a682f710fc23e845a82af003c07e4085969602dc10e8262805b0edc016405989b615f2016c08500b205ec1018365041606ec24684db09ea110c23a840f099216440f5859f0b2e2b1c2bc856d0b4a2ecc20f84210952129c289850315220abc158815701160d341f485510a9e151c28f8543051a07e40f1801d0ace0884016837c8377106c3c6874d153e2bbc13b8279016206ec5a5883f0db5082e1b280850406123427a8059045e082c2218475081e16440f5859f041a2b1c2b68bb3083e129c39882ad067e121417e831284170164042844302f6080c1b284db08ea106c264874d041a02c41378b0508b61c4436d82810c8d080e0bd820b06ca1e8413b820284170d9427c817b010a0164221840f0ec6083442181eb89920d7457e417b810a0164117820b09b607ac1b2821701620dac289817b018a106c3368aef04ee09e410d8b4b107e196a0bdcbc9051608642438b5d04ee05ea10cc0b104322bbc5a582790836295410d883f0d61086652c8778842f0214117805903d60d941058727153e09dc10a81b715261bc42c586650516144a0f5c20b06ca085c05881eb018a2cfa0f5c08500b21324144821903d61aca10bc05904160214264821683d7121c14081ea842f106c1b2848d09b6110c10b8281055209bc1068b05109a191c062866085530d9410b8281090e07ac14480c50cc907ae24682e3034a06b40f586f0842f123426d844308ea085c35980c50cca0866144825914ba144a10bc26f041a116c42680c50cb5082e02c841b04160d943d08763153e2bbc13b8279016206ec5a5883f0dc9082e117805906ca1d8c058826f0992021423a8443041a116c3728281018a0d8452c820b0fe22eac3e382fd14ce0e9c5a5837f1339082e11784c900b2021423a844308360d943b180b104de083422d86e50502094c52c8b390fe22eac3e38a67169626845bd836f132d072623a81f915ce148c0e4405980b209dc140820b0f32085c1cc883b0716137c42e82830eb602c4137820d133a2c145a18b4d178a1c6a10bc05904ee082c3cc8b5d045e021406a875b04de083442e84db091a2134062869e841701641408a7c82f72c343bc414b809e2dda02cc22f0296016436f879915de085413c8a530896217407b8b4b0e361d6c34f80b104e60a2c4ca4059845e021426984811782068c0bd84db091a01641cc8a7d04f21aec3c68727071602c41bb85ab1522140c3bc83c307d20c04336827905220a541d383ab09862d2c5e5898903f21bda051c27914f9016626984811782104c275836114d6028c26287270432085c0588b5f14fa0a5452c82db0ef2) (q (ReplayFast.packedGroup 6 0x16fc1e485bc81d701145b88b6f00da0f8c1e5864a815f134c1b7406d8c8616ec1f483eb0c62184403685bb0512020c06e80af0bd50376107824d047902be2e68aa90c82141457a40838502012a036c5f901fe2ada02fc4d5041e08fa025c1ad090e0772017c22b1341000600082ad08d6117c18d400182822e740a0850b0282104c20b845f000211ac26b4001805e00041f7810d023e220a023c11f111900be0258b0b009602e40178001046a0434036402f80020434000802f02820c3c45488a3008e049415b889b094a225c02f8009052501b6092889a80972e140a0401d805a1d0a000c141003a00045c2808f028a054a023c8a5115213b444c4001803a00045ab887b052e04ac43f402f8532050200ec001028221f45ab8027110a12545a9401b863e0f4c1f0400180ce0504232846b097e14d4000889300360c3c4598083075a2e7445b840705ba0074184802f067222c4191834d0a9e146402580eb0fcd00be033846508d61054168859307060cea00ec413082e0aec01e82e88037224c08b887480030504272806702821194235841501260c3c00082d10b260cec1f98b8502a5000629a80010282051c236400182820c3c06e850300022e7400d801d0612092a00ec4bf09760e1c26084b506aa11ac23280670672007446d88dd0a5e293c192401d803a238c1bd83a10fc1007609e8083009614742a984010641006e25f84bb070e130425a835508d611940338339114a22841bd87e1076e1f42000c1410a060c3c06e80930052104c20b837105ce0aec18485591142228c441808308020b64095834d113615442a785530a3e1464000806d027e2272000c01b008e000453c805f037e075444b8895031e0074057802e8ab304f4089888b1112020c20082d90ab2012a1b8c4c1096a12ec25f8355070e0dc4446811311490dc6235846500ce0ce42ad88a11146220c1b88b4e8ab711ac23280670672044c1d0888906f61f82281c8a70a06044c4474503914e237c18788e505b2020c25d84bf01ba2e741c388e7080e14bc28e8553069a0c24281452f81062524097809e8a07024c174cb5d00c9037618780dd11460a5c08c88d281bb105418f82d10646228408c811311a2222406e8b45173a237417488e1016a140c00488cb00be13b429788c4857f104c20b82be861f104c20b82e5061d14d61f7814109cb13945a2452981ae1dea285c2e516890396072815288db2aac5a243ef814e2cd214cc413082e2dea149cb45008202d2125c4170282104c15f41d388be12d414b84fe828305045ab88868283142c0e98529097613040a08ad7052609120a0c8d9025221dc2ad81d3118614a446480cb097613040978245049605040a28535113e220428c808103ce2d9a0a0c29302822b5a149c46508da2a8414c80d707dd074e0e988770236049c4578293119d074e14f88af16aa04740e988ce8ab714a446484130832087c1158229117a233c0ea81748a5f129415b4529853a142e08f88ae81df13040774507847a17d2134c0e915b503be07782688a0708d45a142d785ae22ea20ec875115a070c455430f861e0aea16bc41d11550a3e14785070a52134416b821f0976130420982450482142a16bc4d105ad0fbe281815285af0b5c13f83ef052622ec2978b6087df10645ae841305ae09fc0ba88bf0d6e0a3c232846d118e07e40e186f310f201340f842d791ae11b452f8529097613045ae83ef05ae09121f7cb5d07de1caa29ec8bb0a5e2d5c448452f8832105c083811b115221e402780a700420052294c28f082610542248507053a22ec148812511ad142e53b88cc8a0f10542838443087a21c2283c413082a21a4436450388ca11b40a281f089cb11ac209845f082e0b9426bc319057d1346209841508910a3e20a841308920a3c209886b0cae105443782b7087e2cea24ac0a716c50a3e14b828e8533023c0f8428f829e0a3c15b846d14be1e8c209886b082a21bc25d84c1087e112446b8b5d0dda09b412282d70ecd0a3e209886b082a21bc236845f049a112415b8b3d0ece10fc45f88bb02ce0a3c14c81d90dd90d5e5b682eb06ad10be217814c8393069c0e4438b8716175222cc769016220b2229c82b105a110c410442f805a2062081c2eb020502660168098871700cc0188023004a00dc2fa8ac314ca18ba1b3c36114f50d7624b84588667160c217836a860b07ec5388304840711bc2318202854b0bec18782a506710bde17b869b07ae215217bc3c907961aba130c279171e12e413042d5890e13fa15bc14d077a20a2155c0b11351036606c8b68846304c44ac421586be0bda0b0c36705960aaa0a6c8670133205c04c879f042a19844288453060e1d8410682890d462e5442082870e3e13e4268835d10c612340b08a690cb605341b38ba10a5216aa0b0c333042a19844288453060e1d8405884d101321e7c10682d50dc609c40d482870e3e0a24351864901ce14b412d885b0a7a0adc2978a7102c208c2199c66110a2114c18387610162134404c879f05aa1b8c13884b709a629a41c5885a85ab02643cf8215050e1c7c14486a3090e0a0410281ef0fde205c16a83c10f890b563308851102e218404c879f060e2e540dd8a670ec22d2c42082d504de02c41628998842b205c229821509a2156a10ac4530ab619844288453092a2e3c13588670132) (ReplayFast.packedGroup 6 0x11d400185e3092200d401b84510046017c2fa80170baa020c0fb829b095216142a48421005e289c1168992802f000c0188025006a06fc0fc8167041227e2002c017000a03742f98281090e07740d885ff04de01b400b80050502121c0ee81b10bfe0a1c057864f056e11d423481a5174e07dc06e85f3093205540b484d909c214fc0f48652802f00142e9806d002e00140fc82b6802f037400285f3000a174c00280170062000c01a8209004a059c0bd8026802f02bc3274005818e09e400284870095001600b80c704f200d401b80af08a2136c06e806d0932000c01880250412001401985cf0bde0084013c27313e50086063806d0932037426d8035006e02bc2288279002e00c40018209000a00cc2f784cb0b9e008c0138021130e23040528a188043008c01081c7045a23c2019c021004a131c23a844313f22cb44968a1f044e03aa002c27901ba001200bc0c704f203740fb8083002e00162f885d1015e0014326401783ee020c0638279006a00dc057845101ba01b40fc80330b86103c23a8443153e2bbc0d280e703aa0a2c2da80c501ee172c2e682190b120bd42c0801683ab110c26384db004a009c5d2858b044e281a063c035006e02bc22884db01ba01b4011802503aa031c0fb81f9010600cc2e285c3098e110c14381551746089c114898483ab136c03685fd03d617c2063c0af09b6037403681d50502078406385ef03d709bc0aa41e1806a00dc057845109b601b424c8023098e11d42218b2109522cb414385850bca1524017842083ab01b40018031006a08240ea80330b3617120eac035006e02bc228806d03aa031c2f7828703d507560128443164227e414381670bc905ee0108025123a008c4be8297023627320aac20d1609029627a85ef0c9e189c115822509b60dcc1b68afe80db01b413f805f00db000c2ee800300da1762041c281174d01b600185d7000602bc2ed8475091a133c0118021004a00d401b80830b820a040eb81f70bc2114403684db08862cb4017c227005d020e00180af0bb6059c036c003015e176c23a84cf081e13d40118025004e00d401b85e108a2136c2218b2508422614504856906da088a025c1b103b900ce05785ce802f008401385c70ba20c5419f828c800f123425440038006005c04185c70106172400383b70b99001e2428021004e001a001c0af002e008401380030c4e182424283b70c7e001e17e831a8007000c00380330786017c2f381bb014900ce0368003000e00cc02585990b2e017c2f840338c0617a426a8b8e800f000c002c023004200940b3855504e604a448f4003800609fc0368033006200d401b800702ce17a402585990b2e17c2001c27f00da000c2f48203025202bc0118025006a00dc22881d51309000e13c806d015e00d401b80030bee02c42288023004a261422185fc800709ac263847d041a000c30180b108b605ec21d84370c15000e13c826b098e00840028003004a009c242815506360bf40948113020a240a0aac023004200940aa406d80460084012862d099a03742f9816700da09ac13c85ff01620556296811711dd01b606e85f304e618b4011802514c5005e1e0862d015e189c23d84c70096136c2d981e1002e08d42d685ab158e15e42b6856100da08f43148493087e168c2b784ef0442055431580d30a4212a45c984a6847b10dc0c284e903de10ec5e985c9088e17a211ac04b006a00cc0188037000e0164315406d898e012c26d84f10a2a10ec036420380460084012802711de0dd449041d58bde110c2f841ad87a60d720a9c40f1589051e0b38b6a828307144fb410991ea25c40848962809704fc02f8035015e012c1c5413f8522050410f813e828b033c4c8413f852a19643178033006e0e742cc8bbb027d05062fa820f0a0d04fe0118021004a26244c188fb03860a042ea40ff80ea0d645cd40eb838e170a063c0af0bf501b621b8628800f0114003862f000e0114036861d079e188a036c0c500d9001e03680c5000d02962fa85ed079217aa003c04500da0294075813f000e0f0c063860d07b60f9430386010a2e050416940c7808a01b405280eb027e001c0a28ba1059e031c226814701fe054c1f28617087a18620a9c657087a195207fc023004e03fc30d8655058a268c1ba8a3e81ff008401383e501fe18420a3cac307ca18520a2c06d008a001c1e182fb066606141018b9a827f181409f814188a210da09fc007078604fc17d8332827f008401380c70c6203fe17e8485063503ae0578044814b011405780a4818f031c1ed83d90c35031e07f863a814b01b402280a5018e03ac09f83cf07b618f209fc3b50c6103fe1ef860e81d70f0c022806d014a001c169851701d618d415986370c6a183c184802706a6113431c83430ab903ae022806d014a031c1848021004e0f9430b8615056618641a9844d087a2904185893c818f001c16983c30c76195432882b3076a190c28b861b058a186c184802706a6195c1a18a3c814b0c2400383c3093e0cb40c28ba1066a01d42c18b1b03d901b60228b6f16e201b407585bf014a296406340a58b6e0f942dc83c3014a03f41f285b906c20f0c1d3846b09d6097452a40eb80da011407580ff07d20f5c52c863281ff03ac32583d114b218ea075c0eb07d60f5c30940eb8c360f54325406d808a2dc45b7806d01d6)))) (q (q (ReplayFast.packedGroup 6 0xb43d840e1832606640c4824113e1036e1b08a68807f036c062829709f613f4140827f04f22ce452c836116da0d5c07082eb0afe2efc5d4825d172e2ebc0d0803f085205740f1425d86ae0972175c54707510516016814c81b7051406d8b96846f05340168688828b03140a2829704fe09e40708101046d00be01783e100361a0a0a2c2eb01b60e7201bc4c3006d0326064814483bb11e40ee402787be009a0c8c1950321095e3f883430f8d084e144821283170f8400d818a83a328740e842138426095a177c3b3077e0ef43d742ed85da0ecc1de870485db1c641db870685d31c341e7870283a3074453c427b894211145c6422b8ad61082046c9e1025625e203cc27b045501de03c8077011a0134173c2fb042d001e5468a8f000d08b6116831d022d0b8e4f789d7094a27aa037c06f15c5045e08b810d0246242a08bc9b9022e2462169c2d3023204944dc42d393c204344e142cf85c60b4c167811912b90b8e16982cf12e10b664c589ab094a269a16bc2d71372044c4bc42d7821a047c4b4422d96a222e20f3c22d03cd0b4607e829285771f94149412985a20aec480812912b90aee08b811311d90ad615a82bb12e909760b881c3094a097415ac11f056909760b881c3094a0aec0244237846e0482063c0c702ed057e005815f0b0d08ae3e687ca83430bbc0d0844883870974115897a8373070c0dc42d382560b3c08989b083a312240e8847085a3047c086812311d502064b58127121901fe03f808083cf245409689dc820f042c08389a08243079c090897483cf047c08689648033079c00c42cf823e04940868962846708cc0ae426d85f6121418c422d824a048c4994171845a048c08f88f0818f05c4063423791ee1294136417182e208da166c20f018d056e0cd815d0489048608989b482130484084815b0dd2257215dc12912290ad609188f8845b08b44b642b38566049408f89a08567278c095897a855f118456c429988ba2f32149c299052604ac09688ec8533049408f812311e90a4e488812912e109ee22184410f9109b6136811f021a25aa136c049022626ea12ec11f024623fa116c129121d08ae094891a845311d42638b23045d089e113822d133608ac5004227845a08a41138980845b27ec4c7822d1449022e16b841d0371021e04386a908821a9a043c4430acd01fe043807e809301244ba408180fe022c0404191832206644fc404992da12944bd4019803214640244145819a0512125c24b02990956484893b027623a2044c347068a19c203fc07f0112254a125c44110ad08fe2048a208407080c35f4081810225320e1c443087a1baa0c6c1c30371007e00f82b483170f2c2d34189831606340cb8189142106360c58a0d031a28520c5c18b03320654507423d8e4a1d5414386ee8477026440a41218212048421541b7856e0d1c1a287a880270cb45d0854500262ab20adc111022a23b2084c907021103be07781b681a3056c0b740cd819a0344069896e847311ac2328338846b29fc599422589aa2b42111c94d139e07944e94209941608ac5144203868e080a0f4c1e904121a9442183dd10a5088611088fd0226242a110c117025225a210cc2fb093a0ce2109ca5d0abd0846093812112f10826104867f0d3108261f18bc6828328140a081c1038e24aa0a0c1411249081e18b878084070d0c363411b926e267c08d89e0808700f40218208804300843b9879c804300843b883450ed507d60e1893480471d2436b80230f1107a60f483d707a20f2c41c41e983d21a741e2869683d30f3c1e4869083c3115c1eb83d3079e19ea00dc01b07920f5c33e41df8dea0a2c33441d7850e0a2432e41cf89aa084413d895e83731b7c1de86d082e3084c0b841b587e2075206ec4c70a92158421084f102c6091c06e419f84ee09e453e819f036a208441586d708a609cc0e48a550e1906d61de842e833f067c2258748833f067c1dd842e833f067c2258734833f0c1c3b183bd0e9106060208ad482f70ccc237817b03022e6a05fc185017d067604b81cf143a2dfa0c1c38f0b2d030e1de80988183083c06e40bf893a10e4165807503ea06e40da80c10029024614384f68007127455282cd09ce060c0ce8003033e0c0c525833d05da024405f80448007139c552819d03060b34274849d03ae0e1c06180db02f6000c19e41dd83f22e7a07ec04f01f9040e2b98a991521000e001810281df000c07741db80060c120ebc0030b2107560018a9c80df000c03741cd800629c20dfc00307cd06c60018aae833f000c1b1417d8006291a0bdc00305fd05ce0018a9682d7000c522401580060052022c0030089055601f8043016a02e4008816b0579029626a80a4827f035c0ef40eb85f6191202fc4c700bd037626a8238818f135411d40af840e05f40f640a989aa10c2052c20f16b1020e26a819e80fb137412a406d8b320aba02fc4db1749012e5588b08806f09140548ac0806b09ec53e4033880e27aa018c0310b3205341c4869480631a24342838f0d1900be18f801b07c20f1c34e4019803201f4287402787ca0fac348402588ea137c1c782e2804720840b384cf08fa08340d4826d08a6111c22d85690ae214e4293825b021e0732010c34706861de200bc48703ae076c0ad8172800b110c0e44003800a04fc05780050ca2196426386570886) (q (ReplayFast.packedGroup 6 0xfc40da848716ba085c1cc817f00de1d4c3a8872f047a04c439f834708ee01f43a78071147101be1808217036a066426d806f033906be1de83bf04c506763c781eb0e2901be14084db07320c0410b8b5d090e01bc13781eb0dfa0c84381834708ee28c403e80710e2501be5ae8487036a0fc4180876f0efa0d1c23b807d00de120a0ccc301042e2d7424381b5056e1e443e0871704de0d1c0f58287050213844238071145905fe1cc828102fe06461de83bf0e5905fe1e78161071e28d413783bd077e1db20b0c4e3077a1e1c0f5870a81d7023405ec3bd077e1eea037c49d00e201bc19d407187e20c0424e8471036606bc0b08070808b02bc05e80eb05c201120bdc4750455044e089811f021a2582089c9af022625ba0b5c1eb0e0905a62218228825b1d24416880f0fbe09bc26f812c80df01bc19b4071839a05aa037c2c900de01c412740ff8916110421682c702f20b0c07f407389b607aa037c07100e60b2c16480bd00de05fc022412d86be03b41ec819102d102461378090823b15842658475088614cc0a94099829a00b4383408d8132067c0464099811a112c11d811d011a04b413c80a3029a02644088a550e861b3c22182ed04e607220b3c443088d04b613b808c823b0234079c0f715dd023604687a101321e02046c0f3029a10bc04c808d0ff22014096823b01da10bc04c814d0332016438385a90772047429d87b10d9e0c1c13881a9159e1d0a079c14d005a1fe4046842f09f208ec0cc8707023a1b3c13881a902ce0c1c0bd874300b2083426585ab0b5214ec12d80e714d22a54153835b01e6204a0b3c14d005a10bc3fc823b011a0664383811d0d9e06a413887b106ca1d0c106817b00b216b42d485250a7611fc12d816302ce039c4088a95054e2a1c3ea88130876040a0bdc7f907860f940ed81fb0faa003c05f817a823b00b410281ef0faa04744094199885e053401681eb06ca1d0a0c8c20d099606420cbc4e902b5064627c837c82d303b410a411d8882040a046c4db0119042e08e810b022225ea08ec96b023a26ea083c9c5020e278a048c287012205a208dc11b0422246408e88fc825704ac50b418f938226540878930831b24bc4c6810f137d03860c880e113fa063c50a4183829a092c5a440e1832e038209bc7dd071e1f42099c1b707260e3c3ff83450fa104c6098839307121d4a098c73f071e1d1a044c089033104ae2c589ff031a24c206cc0d913ca03644db813b129d03e607c8133046103e64e48137128d036606c89c70262255a06cc133026e251205ac043096a117c27f4043808603e40a6802d01b204b40a6802d037604ac21787f903b60f9400787d5152a2c4425b80bd05aa02d418a40d9808629f406c412d8ff220641ed8804825705342178237005a0fa43fc40f9808629f41e180d9829a00b4217823b08e620442638443091a01642a185ad048e15b459382a081432d2c149408d89be210a021c04301f20bd4169840307fe04644db404381f2010c17a808d025a0362046c40307fe04b448b404381f200cc02180a105ea049417a808d07fe04ac4bb40f984a2010c07c4105812e04145c8406d80da20320beca7d0506005a0a4c1c1140607d450d410595360c3207dc23f0446102c203894f03ca274207cc14907ed0286050804f1632041455a8b4a81bf066c0688b9a81b32464204893e8087010c53e8a67077a0efc3d687b90f661edc3dd83cf030502ce1888a788087010c06c80df00660e940ce817d01f603e4225821b07f602cc00a81e70525067606f829b05fe29f41208307057602cc0c0857f0342012206fcb1901be0a4a06cc04305aa121c25b829b01b206720f3c1fb16e614dc2428261062611a4152409d86460c3a021c043013a079c15042bb890a2efa0f3c2ff0fca079a120c2ff0a6e079e18b81e68303087435e82730e510276021803305aa0a0c25c8acb02920b42021c33d054206041208b19008602741f8807514e606ec1708b1a813b0d4404e848505ca0c6a021c31d008606ec1f8809c8483060419e82d5096e05241d34181854209040c082ba84830cf416a8487096e12e41d38acb066a0cca0c0cb0b16960c1c0c0423f847e09044e9433d85fa0c041a842d19696029c1684335865e0fea199c0a71681088e111823f0812284c0f2895a809304ac09280488483101c4ea41c7812e2c1a0d0c03d084d06260c48240832706840c941c5890a0af418d41c1838224a40e389f4838307140e08922864b07e4386432387fe100c4f2432186420e4c1c4871686431c2c1c78702863b010c58d4317824a04b42038916814b0934052425196ae0b3a127c251049e01120cec3a70066119c0ce8b12862b14dc149417d81ee05f2187c9e7081228ea185c20d04250c263238803071e0e24416430383122192019c30900650bd618182f485ff0bfc182c409081628c20cec19d055d00ce182803313d90c261ff8403080227a2182c4090816290a181c3ff0806277a17fc9df080e277217ac9e1081228d2175c67907761a32142c3a30afe0b5a120c7cf06821fca0d0c2410512068212ec3d705122bd452e8aea84af2afc5c442418cde0a1c331409194ba02420abc00b02ad068614586f8833319dc1a0868083271e8c35682850e4506260c48257068a1eaa01fc295007d04f609e894a83130d1c12b415d829a) (ReplayFast.packedGroup 6 0x1b605c818c80c700140c9806280d700140c981810255018e0c0818e80a7024c09f4009800a04040048a7702510026002810100120a445a182ce801329dc05d8295050213f427d837f000a040408988f7032a01dc1fc837900d60e041c2838300da01940318b91007201ec0048053024208e45c6804b00dd01b600283f900fe025c1978a9b020a09f4209828f09a214f4061852b00d901fe17d812100fe08e45c684c5048601be05f80d9080e01ba05fc23701f60bb205dca77000a0404167406780ce061a05cc0b9022a049c4b040b991e6044448240818102044408a88fe816f02e405b803916f902be148829d0525024606980cb13390216016881480df053401686210c4a00aa036c06d077a0ecc405406d902a0edc427404f809e2db453c406b819203344ec80cb019e25da033c15902bd011e1a28226808b062418140438216041a00ec01d029900ae16e8396804b02e405d80b6800b03140024013930e249c08789bc800b0234002802507660ef43fb4005811a001401283bd100100160128045004a001400983bd0fa1004e0128013068a0ef43ff4013873200940028047090a03ac01580f3077a1df440187ff04de08341e9849714da06b402180b501be16b414084fb064215b436582b108f21fec16d801308821ff2023c025077e0ef43d64025811a011c012850c808f023401281b3011a00940338047068a0ef43a240478732137c1c783cd032203ac1de874900861d12015c29702850096033808d000a0094035802b033e02fc1de812c8057132c26f81ad0b5615841de85950766202c21d844100da2024051843702d50096046839900ce0f34002812f004a0adc1a283bd105a138c1df87b901d603cc0b0878704de0834021838d072200ac07786d480570f34271857d0b5214ec2d6856d068a123c0d4847904b612ac073820103fe0a9c01540438afa16bc1cd8563029e011c0218091050202ba012c08d0732019c1e68005071e132c04280bd090a03ac1de882b068a00942ab8821104e134c53e8281052e1b5c23c8091015e15942b6801300dd02464d2811f13d1021626584df011a0e3c1cc8067079a00140d685ab0ac20ef42ca843b010a0244077c28116ba050c021409181e603ac26581ad0b56158427982470b5e0e6c04880af867e10340868123023e23ec58c8966812303ac17e8485035a16a429d85ad158e2efc189804d055a03bc3c2821d0da6083404881a908461c2412d881d015e039c5438a69097a056a077c3450ac6047c4d2408589be0e3c0d685ab0ac213cc123859508760efc1e683510f6e0d1401285570ac61ecc3da8125023e0c1424084d3150e10944d2828102aa065a035c3b3077a2032033c08d0766019c046800500d60ef439b406b800a02340358485010a0ef43ef87770fba1f6c27183cf0122132c2cb84c90dfe1f5c2d584d314fa158414084ef002611043ec40eb969602dc1b48a6880d70014035808c810b0e2409b406b877e0ef43d34067811a067c1e780a3000a019c39e81310e72165c39d406784f202140468399033e0f3c002806707ea1f4c1c482aa80cf09e404283990436028c0028a5b01ee0994533817500c60d44084829d053e089c099814904061b22015c82503ee15e42a682c5075e01ac195802b02f2146c03381e50a2207b42ef406b8af2153416283af064e0cac17c806a81bf0a1c12b81aa817f0ef43c4406f8e1a126c415807d0551001603780eb000a0234022c3bd0e7d0016046819901e2051c24280f5000a05cc02283b3106a06dc02c80750b5a2b1c05f80af02ce037c41884d315d10016139848505f6028c13c80ef043602140ba819d076620d441880050e1d06764228a651001051e0788199011a051c0b983b309b620d40db87bd017e20cc2208b2b0b0a16042bb85a501fe0f0c02c4173876620da0a3c0f5014609e40de821b02ea0ecc3de8147106103d61d986d881e302340e0808d03320fc40ea81b5073206ec59b8485052e0a5407880f5169607ec019809d002a05cc1a78b1908aa0a140b88501033a0ef40fc82e883830c7c0d741b5877a1b2a0ccc08d077a200a022c2fb07860f240db807509420dac022858281d7023403780eb036a06cc03780eb011a0f3c0da83bd076620341c781c10332202a0e0c3b3077a028c403859710150666265838f09c613242d58561077a13bc2208199017e20220dac3cf07e207540da826b0376070409881810a1a165c1df8a7d0e650706139826f077e1ae20dac39907e20f3c0da8131146a0a5c4f68a95023e2d2c4d441b587320fc40ea83cf077a0efc54a8b4b036a0e3c51a89a9052e047c4f641b5962212fc1f887b902c2076c242845481d701bc075808d01db0ef41d9880e81d70a3c04683f101d60e640dd8485166e2d2c14b829500662c640ed817108aa0ef403ec82b064a1b5a037c0ed00de0bec046807d042e06d413b81c107661d2a0e0c3b3036f1e2c3878073106d06d617d821704ee06660cc81b387660ef43a0419989c60ef41d9816b82d61dfa036c06d101a08bc40340ed80de0bec046807d04ee085c07683b3107103b61408af901da05fe1d9875881db2bec184839902fe13e4137820d11aa066426f84b1077a2afc407870d01da2ec20ccc855076e20b20bfc3b30f2d01f603783f100e30a040dd406f811a0bbc075808d0602))) (q (q (ReplayFast.packedGroup 6 0x27a013c7b909b6001c37d87b7091a009c559876c800f001c3db87b908861ecc0518048800f001c13f8007041e01343b682870f6e1ee426d85130b5a16ac2b681dd0d8205b43d98b8301b9013622580078f721edc02680070eda123426d8026800f1edc13b86c108f207e400384db0f71013614580050ce501260d1876d0f72136c013848d0f6d009e396820d04de00144268672803f2034005c027101e007c366800b009209fc3a0404980921dfc10f800504ba1a1a00fc2810017203c013880b101a29f4403844308ea131c024877f09f2187c26d800b0e82083402685ad0b562b1c2b6856102a6107c2108b2b051a08bc151816506960d241ca801e809b01243bf8513009a0a24343404d809a0162005c443098e123426d820f001602a40b1805902d210140bd404d879e1672024c44b101e2acc3828499000a1a1c145880d09b62a2c2d68ac70e82028c403880b02ce09dc3664047860e000201ec0ff0aee161403a803d171606942c7403d8822122c22080ff0aea15dc2bd858505e2168201cc3d113d900d63a383bd0ec100be0a880e904de26e414b89c2801b003401e402d831600ba015c14d005a009e40c802b004e1a22015c815009204bc01c8781005609d458e8283006a020c0e7402b8e86012440283e3008e1c1c145849909ea00e43c086210c4a14242d685ab158e028c0a6881109b6017c08e8b21163e167c124819506be07f40154049809200e43c08485044a09e4025c001037501260248aa7102a1ec40238707051611cc57285ad0a4a15b4025814d0d9e069c02d81f903ba072c590843b02c62a1c408404b80722e62024c7b1008e1c1c24c87d507d601a4179881506860ca42a6858c808f00e43c08279007229543c04039804e20540238743009200e4367816d1022110c0a640398d12206414480470e8600e440a855f0b5214ec12c40498092053201cc3e907c600e2024c0470e8609fc40c88150d120a2428985a90a7616ac26d820f08e60374408816d04b21b3a01cc7f900722012023c21f008e001434440479032053440a8289179e144a013c0c5011900860f9802103e6009c1ed83e30cf500860138020801b003412f4041801a041201ec00d168100ee00682348073003406a403788960012010c7e107d219f200ec4a10cbd005600a80f9137204ec4a84015802a007409e89b2803b04d409c8942802b03e44f34013849a0b32007c4bd006d00360e98413082a003c0c183bd001a003e268853c801b104c20a852b08261054298400b849a0302004c27f0003000400580091499002e000800b001a09dc5c0400d800209e4005800f0a6e2d2c051857f034212140278b190fca001427f82b30966003416f8a85086a060c17f8049056e29bc373827306ed0036524800d0625003e13b8000801b0e941fc400b8002002c5268a7700160a5c094400b8012002c0028ad70002028c555821b14be118c2378057037e035c29480a707020c6405682c10029002e050800984f2000653b8001053e0024167800900da0a4a004c29500030014000800900322d0c005800105220b3a005c00500c600260008b43015d0006004800500022b5c006800f14ce004c0498af300c2121c005805103b22d9427f40138002002453b800d001e00145558a6701362b5c59c8a7d02fa0ae422880c701ae04fc558808f075a11bc233830103e20fec1bc8020801b00340298000801b00140ab800901ce000456b8a7707860034009816f001e0aec00e852906f200e200ec005029a10bc11b801d040e0214137830a80730efc1de80390f6d008603580210073064402381ae80430534217801d040e01cc04c401395ae0a5c0be400d80120e94002800d00022aac04d829714fa0712007c297000329dc004800500260fb41808021001a003c0b882930502000415a82bb09fa13ec2a08039094212740c984a5038611240ab89ac807300e400280548073001400683390072106420a841310e60afc5bc803a807300141994001804229dc00782930502004c19780390832104c0008873057e134401dc175011500e6149800509fa0cca007c021000a003400980fd001e00e42bf8b19009a14dc01e803b02de12145248b45057a134c5438a81015610cc10c40398012004c1f6828100530e6405a402194ee04a4004801314ee00a41978097004202cc5c840298012004c53b8029059e0c0400283ad0082019401c8ab080830c041d6836915722ce427d84fd009a0fb418980410672074401c80ac808312f424e8b75006e01040cd8b03057900a653b802185020b3a009c009000a0fec53b804b001a0e94037817105260a0427e84fb0a8200841a88b150662000418d82e5057a004c5748383065a00a4022c3bd028900a603e81d703bd004e0cd81ed002608cc0f184a280430c6415a804500420a24014406f809601b60028063814e03f2025c009000a0fec53b812905420d8414080db107900a604482368033024c071401381a22a240bb4009800a0fdc002800900262db4072401380120a7414f800515562b5c14b83f9063e014c06b813f070a0e0c0df808f04f608e4136806f00262a94273845109a629fc0254013800a040453b806300da113c0ad8a8701c201dc0408013031e28dc49c8a3312aa024416e8029003101de0c1808700f206e41a3805b04a901be14c82af0671) (ReplayFast.packedGroup 5 0x404012800b007e0a040158003052e04a416b8033013a01041e48027050e0072005c01306ca001c0158005050200a4001804500161d12009c00301861e12003c02b076601141b2802b0002004c0dd80068027011400f400b8d1609743694007877e001a004c03f0731000e01583bf0026000c004802b073e03b2004c0450052002c4108307000a29f43478297001200ac0a8836707320c2401c88028007004c00180451055000e20d8003060e067c0228022805300a41b280348053053401483b3005900a610f8001000a00a413c819f0146099c0dd8b4b005e19e41e0868c805f087c0008005056e05340a883d700620a7c56b814b005e09dc0bb81408063046c58381c7012a0684171402f843e000400282b7029a0a7c5558ad7053a026c13b845102ee1b1416c8347041100a610f8001000a0adc0a68029005e054401887a507ae00dc13581bb0eea2d2c3c383470162269c2918978806f087c0008b4b0f0e02c401b4031829a00a4017815101ce087c00082b704de083401882131696116401bc979052e267a018c14d07ae0f441ea884914b21fd2017c21f000a1abc10f800501861a32014c21f000200140a68b3705d6087c000814d006200bc014403187ae0f441ea884914c21fd2016c21f000200140a6801702020bdc016802f0d3500b600b879480531e1c1dd8774804f19b401383d30cd62964333402180420ff408b4017806e005a013c3c90055006600281e8802f09e452f8aef014e12ba008c0050202008416b40038006005c217830700320044137817e803300040384017850209dc3d0878907621e5c183804a80230014129800100e200b408082690502270a001c02700060a0400880ed085d004652c80288007009c0018281014a0012001c281014a0004140801109d6029400b82e70006009416a8277050200ac0dd810107ae12e411082cf00ba006456b829f00ce0912008c281002e004425982d480230a0401483f704ee040401583d700220056116801480230bec5558ad7037e00ec5998011095900a653385290051005e1408277002e0e640188047037604040f489cb023228d200bc281014a000413b828103760404001802514fa1124043804315562b5c14f801701ae152a013c15d077a001a009c0bd0f8d001e3dd87b7000e1bec3dc8027009219cc06287ad007a2f4c27487b50882040c5ab87a700260a543f1403d8f72001c37d80490ce603143d684db09ea1edc0bc81850f6a110421681030aee1e9c2d584a1040a016436083c308f200f2024c0070df61ee40138a2f0eda1edc09782890a2616b42bc827f002601240bc8185085a1ed2024cbd309d6)) (q (ReplayFast.packedGroup 2 0xe8c0068bb903c2128424e818680230d940008005000600ac080801107ae0054009c297000d004600382970022000c1b280050056004c00d81010002009416b401186ca001c0028013020200041408297004202dc0084013800e0d94002810100020a040098019052e045c05b82d680270d940038001000a) (ReplayFast.packedGroup 1 0x18279002e297c105844b000206c2001c00300560d9400382810016004400984fd000200140048033067a0eac1d3815716962c641b48361001e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15105 : (runProg 6 (evenMask 217) (s15105,get4 s15105 0) p15105).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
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
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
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
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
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
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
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
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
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
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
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
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h14 h46 h64 h75 h78 h91 h95 h96 h106 h126 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u11 := (R u75 Z493 75)
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u126 (R u121 (R u117 Z3136 117) 121) 126)
  have u127 := (R u128 (R u126 (R u96 Z3294 96) 126) 128)
  have u124 := (R u128 (R u126 (R u96 Z3303 96) 126) 128)
  have u120 := (R u128 (R u126 (R u96 Z3305 96) 126) 128)
  have u112 := (R u128 (R u126 (R u96 Z3306 96) 126) 128)
  have u67 := (R u75 (R u68 (R u65 Z116 65) 68) 75)
  have good : Claims4 f s15105 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5758 u106 106) u124 124),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1198,Z7525,Z1198,Z1198⟩,(R u46 Z2456 46),Z4470⟩,⟨⟨(R u4 Z340 4),Z6070,(R u4 Z340 4),(R u4 Z340 4)⟩,(R u126 (R u96 Z1541 96) 126),(R u126 (R u117 Z2784 117) 126),(R Z5008 u120 120)⟩,⟨⟨(R Z648 u78 78),Z6764,(R Z648 u78 78),(R Z648 u78 78)⟩,(R u117 Z1911 117),Z3230,(R Z5261 u112 112)⟩,⟨⟨(R u91 Z954 91),Z7089,(R u91 Z954 91),(R u91 Z954 91)⟩,(R u75 Z2228 75),Z3826,(R (R Z5544 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z5778 u106 106) u127 127),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1290,Z7673,Z1290,Z1290⟩,Z2582,(R (R Z4561 u106 106) u112 112)⟩,⟨⟨(R u65 Z418 65),Z6266,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u96 (R Z1653 u95 95) 96),(R u117 Z2848 117),(R (R Z5038 u112 112) u120 120)⟩,⟨⟨(R u14 Z666 14),Z6798,(R u14 Z666 14),(R u14 Z666 14)⟩,Z1982,Z3498,(R (R Z5297 u112 112) u127 127)⟩,⟨⟨(R u68 Z1012 68),Z7135,(R u68 Z1012 68),(R u68 Z1012 68)⟩,(R u46 Z2299 46),Z3866,(R (R Z5571 u112 112) u127 127)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z5799 u112 112) u124 124),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1340,Z7806,Z1340,Z1340⟩,Z2671,Z4630⟩,⟨⟨(R u91 (R u75 Z531 75) 91),Z6453,(R u91 (R u75 Z531 75) 91),(R u91 (R u75 Z531 75) 91)⟩,(R Z1764 u106 106),(R u121 Z2943 121),(R Z5128 u106 106)⟩,⟨⟨(R u75 Z732 75),(R Z6892 u95 95),(R u75 Z732 75),(R u75 Z732 75)⟩,Z2032,Z3596,(R Z5374 u106 106)⟩,⟨⟨Z1087,(R Z7353 u95 95),Z1087,Z1087⟩,(R u46 (R u14 Z2366 14) 46),Z4122,(R Z5677 u124 124)⟩⟩,⟨⟨⟨(R Z276 u78 78),(R (R Z5844 u112 112) u124 124),(R Z276 u78 78),(R Z276 u78 78)⟩,(R (R Z1495 u95 95) u125 125),(R u117 Z2740 117),(R Z4930 u112 112)⟩,⟨⟨(R u68 Z587 68),Z6646,(R u68 Z587 68),(R u68 Z587 68)⟩,(R u68 Z1851 68),(R u57 Z3010 57),(R (R Z5174 u112 112) u120 120)⟩,⟨⟨Z859,Z7057,Z859,Z859⟩,(R u121 Z2121 121),Z3756,(R (R Z5400 u112 112) u124 124)⟩,⟨⟨Z1129,Z7450,Z1129,Z1129⟩,Z2416,(R Z4242 u124 124),Z5717⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5763 u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1231 u120 120),Z7544,(R Z1231 u120 120),(R Z1231 u120 120)⟩,(R u46 Z2467 46),Z4490⟩,⟨⟨(R u4 Z352 4),Z6142,(R u4 Z352 4),(R u4 Z352 4)⟩,Z1569,(R u117 Z2789 117),(R (R Z5014 u106 106) u112 112)⟩,⟨⟨(R u14 Z654 14),Z6773,(R u14 Z654 14),(R u14 Z654 14)⟩,Z1924,(R Z3235 u64 64),(R (R Z5273 u106 106) u120 120)⟩,⟨⟨(R u4 Z976 4),Z7113,(R u4 Z976 4),(R u4 Z976 4)⟩,Z2243,Z3830,(R (R Z5550 u106 106) u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R (R Z5783 u106 106) u120 120) u124 124),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1300,Z7720,Z1300,Z1300⟩,Z2611,(R Z4570 u106 106)⟩,⟨⟨(R u75 (R u65 Z428 65) 75),Z6286,(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,(R u65 Z1700 65),(R Z2881 u64 64),(R Z5044 u124 124)⟩,⟨⟨(R u46 (R u14 Z670 14) 46),Z6824,(R u46 (R u14 Z670 14) 46),(R u46 (R u14 Z670 14) 46)⟩,Z2001,Z3540,(R Z5336 u120 120)⟩,⟨⟨(R u53 Z1032 53),Z7164,(R u53 Z1032 53),(R u53 Z1032 53)⟩,(R (R Z2344 u110 110) u125 125),Z3882,(R Z5660 u124 124)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z5815 u124 124) u127 127),(R u1 Z176 1),(R u1 Z176 1)⟩,Z1410,(R (R Z2713 u120 120) u124 124),(R (R Z4662 u112 112) u124 124)⟩,⟨⟨(R u4 Z557 4),Z6502,(R u4 Z557 4),(R u4 Z557 4)⟩,Z1797,(R u57 Z2949 57),(R Z5144 u120 120)⟩,⟨⟨(R u75 Z744 75),Z6934,(R u75 Z744 75),(R u75 Z744 75)⟩,Z2047,Z3641,(R (R Z5381 u106 106) u127 127)⟩,⟨⟨Z1098,(R Z7367 u95 95),Z1098,Z1098⟩,Z2404,(R Z4150 u106 106),Z5693⟩⟩,⟨⟨⟨Z301,(R Z5856 u127 127),Z301,Z301⟩,(R (R Z1499 u95 95) u125 125),(R u117 Z2745 117),(R Z4969 u106 106)⟩,⟨⟨(R u14 Z602 14),Z6725,(R u14 Z602 14),(R u14 Z602 14)⟩,(R u68 Z1860 68),(R u121 (R u91 Z3040 91) 121),(R Z5183 u120 120)⟩,⟨⟨Z885,Z7065,Z885,Z885⟩,(R u121 Z2128 121),Z3775,(R (R Z5416 u124 124) u127 127)⟩,⟨⟨Z1151,Z7474,Z1151,Z1151⟩,Z2420,(R Z4274 u106 106),(R Z5731 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5768 u106 106) u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u121 Z1268 121),Z7586,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u57 (R u53 Z2518 53) 57),Z4522⟩,⟨⟨(R u68 Z367 68),Z6162,(R u68 Z367 68),(R u68 Z367 68)⟩,(R u128 (R u96 Z1645 96) 128),(R u53 Z2810 53),Z5021⟩,⟨⟨(R u14 Z658 14),Z6783,(R u14 Z658 14),(R u14 Z658 14)⟩,Z1966,Z3353,(R Z5278 u112 112)⟩,⟨⟨(R u4 Z984 4),Z7123,(R u4 Z984 4),(R u4 Z984 4)⟩,Z2249,Z3839,(R Z5556 u124 124)⟩⟩,⟨⟨⟨(R u68 Z164 68),Z5790,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1313,Z7754,Z1313,Z1313⟩,Z2646,Z4590⟩,⟨⟨(R u14 Z459 14),Z6322,(R u14 Z459 14),(R u14 Z459 14)⟩,Z1726,(R u57 Z2929 57),(R Z5066 u112 112)⟩,⟨⟨Z707,(R Z6839 u95 95),Z707,Z707⟩,Z2012,Z3568,(R Z5356 u112 112)⟩,⟨⟨(R u117 Z1058 117),Z7297,(R u117 Z1058 117),(R u117 Z1058 117)⟩,(R u46 Z2349 46),Z3886,(R (R Z5665 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z5820 u112 112) u124 124),(R u65 Z207 65),(R u65 Z207 65)⟩,(R u96 (R u91 Z1426 91) 96),(R (R Z2718 u120 120) u124 124),(R Z4690 u127 127)⟩,⟨⟨(R u4 Z564 4),Z6542,(R u4 Z564 4),(R u4 Z564 4)⟩,(R Z1814 u67 67),(R u57 Z2956 57),(R Z5151 u106 106)⟩,⟨⟨(R u14 Z762 14),Z6943,(R u14 Z762 14),(R u14 Z762 14)⟩,(R (R Z2077 u112 112) u120 120),Z3691,(R Z5386 u120 120)⟩,⟨⟨Z1110,Z7418,Z1110,Z1110⟩,Z2408,(R Z4174 u120 120),(R Z5708 u106 106)⟩⟩,⟨⟨⟨Z316,(R (R Z5867 u124 124) u127 127),Z316,Z316⟩,(R u14 Z1508 14),(R (R u117 Z2752 117) u125 125),Z4991⟩,⟨⟨Z638,Z6736,Z638,Z638⟩,Z1871,(R Z3074 u64 64),(R Z5201 u112 112)⟩,⟨⟨Z913,Z7072,Z913,Z913⟩,(R u46 Z2149 46),Z3783,(R Z5525 u112 112)⟩,⟨⟨(R Z1179 u95 95),Z7501,(R Z1179 u95 95),(R Z1179 u95 95)⟩,Z2442,(R Z4298 u120 120),(R (R Z5737 u112 112) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R (R Z5773 u106 106) u112 112) u127 127),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z7644,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,(R u121 (R u117 Z2551 117) 121),(R Z4538 u120 120)⟩,⟨⟨(R u68 Z377 68),Z6250,(R u68 Z377 68),(R u68 Z377 68)⟩,(R u96 Z1649 96),(R u53 Z2821 53),(R Z5029 u112 112)⟩,⟨⟨(R u46 (R u14 Z662 14) 46),Z6790,(R u46 (R u14 Z662 14) 46),(R u46 (R u14 Z662 14) 46)⟩,(R Z1974 u110 110),Z3382,(R Z5285 u112 112)⟩,⟨⟨(R u4 Z990 4),Z7130,(R u4 Z990 4),(R u4 Z990 4)⟩,(R (R (R Z2289 u106 106) u112 112) u124 124),Z3859,(R Z5566 u112 112)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z5795 u127 127),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1336,(R Z7782 u95 95),Z1336,Z1336⟩,Z2665,(R Z4606 u120 120)⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z6338,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,(R Z1760 u106 106),(R u121 Z2934 121),Z5103⟩,⟨⟨Z714,Z6846,Z714,Z714⟩,Z2026,Z3589,Z5367⟩,⟨⟨(R u117 Z1065 117),Z7304,(R u117 Z1065 117),(R u117 Z1065 117)⟩,(R u46 (R u14 Z2357 14) 46),Z4086,(R (R Z5669 u106 106) u124 124)⟩⟩,⟨⟨⟨(R u65 Z219 65),(R (R Z5839 u112 112) u120 120),(R u65 Z219 65),(R u65 Z219 65)⟩,Z1471,(R u53 Z2732 53),(R (R Z4726 u124 124) u127 127)⟩,⟨⟨(R u75 (R u68 Z580 68) 75),(R Z6570 u95 95),(R u75 (R u68 Z580 68) 75),(R u75 (R u68 Z580 68) 75)⟩,(R u4 Z1825 4),Z2999,Z5157⟩,⟨⟨(R u65 Z840 65),(R Z7006 u95 95),(R u65 Z840 65),(R u65 Z840 65)⟩,(R (R Z2082 u112 112) u120 120),Z3729,(R Z5396 u127 127)⟩,⟨⟨Z1124,Z7439,Z1124,Z1124⟩,Z2412,(R Z4214 u106 106),(R Z5712 u106 106)⟩⟩,⟨⟨⟨(R Z329 u67 67),Z6022,(R Z329 u67 67),(R Z329 u67 67)⟩,(R u126 (R u96 Z1530 96) 126),(R u53 Z2757 53),(R Z4999 u124 124)⟩,⟨⟨Z644,Z6742,Z644,Z644⟩,(R u53 Z1887 53),(R u57 (R u53 Z3123 53) 57),(R Z5231 u120 120)⟩,⟨⟨Z917,Z7079,Z917,Z917⟩,Z2189,Z3789,(R Z5535 u112 112)⟩,⟨⟨Z1186,Z7510,Z1186,Z1186⟩,(R (R Z2451 u112 112) u127 127),Z4390,(R (R Z5754 u106 106) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5760 u106 106) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1207 u32 32),Z7526,(R Z1207 u32 32),(R Z1207 u32 32)⟩,(R u46 Z2458 46),(R Z4474 u106 106)⟩,⟨⟨(R u4 Z341 4),Z6106,(R u4 Z341 4),(R u4 Z341 4)⟩,(R u126 Z1544 126),(R u117 Z2785 117),(R Z5011 u127 127)⟩,⟨⟨(R Z649 u78 78),Z6765,(R Z649 u78 78),(R Z649 u78 78)⟩,(R u117 Z1913 117),(R Z3232 u64 64),(R Z5268 u106 106)⟩,⟨⟨(R u91 Z958 91),Z7090,(R u91 Z958 91),(R u91 Z958 91)⟩,(R u75 Z2233 75),Z3827,(R Z5546 u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z5779 u106 106) u120 120),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1291,(R Z7688 u95 95),Z1291,Z1291⟩,Z2585,(R (R Z4562 u106 106) u112 112)⟩,⟨⟨(R u65 Z421 65),Z6270,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u1 Z1668 1),(R (R Z2857 u120 120) u127 127),(R (R Z5039 u112 112) u124 124)⟩,⟨⟨(R u46 (R u14 Z667 14) 46),Z6801,(R u46 (R u14 Z667 14) 46),(R u46 (R u14 Z667 14) 46)⟩,Z1984,Z3530,(R (R Z5309 u120 120) u127 127)⟩,⟨⟨(R u68 Z1016 68),Z7156,(R u68 Z1016 68),(R u68 Z1016 68)⟩,Z2321,Z3875,(R (R Z5583 u120 120) u127 127)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z5801 u112 112) u127 127),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u91 (R u75 Z1381 75) 91),Z7834,(R u91 (R u75 Z1381 75) 91),(R u91 (R u75 Z1381 75) 91)⟩,Z2677,(R Z4646 u127 127)⟩,⟨⟨(R u91 (R u75 Z535 75) 91),Z6462,(R u91 (R u75 Z535 75) 91),(R u91 (R u75 Z535 75) 91)⟩,Z1765,(R u121 Z2944 121),(R Z5131 u112 112)⟩,⟨⟨Z735,(R Z6923 u95 95),Z735,Z735⟩,Z2033,Z3606,(R (R Z5375 u106 106) u112 112)⟩,⟨⟨Z1088,Z7359,Z1088,Z1088⟩,Z2401,Z4126,(R (R Z5689 u112 112) u120 120)⟩⟩,⟨⟨⟨(R Z279 u78 78),(R (R (R Z5847 u112 112) u120 120) u124 124),(R Z279 u78 78),(R Z279 u78 78)⟩,(R (R Z1496 u95 95) u125 125),(R u117 Z2741 117),(R Z4933 u120 120)⟩,⟨⟨(R u68 Z589 68),Z6654,(R u68 Z589 68),(R u68 Z589 68)⟩,(R u68 Z1854 68),(R u57 Z3011 57),(R (R Z5175 u112 112) u124 124)⟩,⟨⟨Z864,Z7058,Z864,Z864⟩,(R u121 Z2123 121),Z3758,(R (R Z5402 u112 112) u127 127)⟩,⟨⟨Z1134,Z7451,Z1134,Z1134⟩,Z2417,(R Z4250 u127 127),(R Z5718 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5764 u106 106) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1235,Z7554,Z1235,Z1235⟩,(R u46 Z2469 46),Z4494⟩,⟨⟨(R u4 Z353 4),Z6146,(R u4 Z353 4),(R u4 Z353 4)⟩,Z1573,(R u53 Z2807 53),(R (R Z5017 u106 106) u120 120)⟩,⟨⟨(R u14 Z655 14),Z6776,(R u14 Z655 14),(R u14 Z655 14)⟩,(R u46 Z1939 46),Z3237,(R (R Z5274 u106 106) u124 124)⟩,⟨⟨(R u4 Z978 4),Z7115,(R u4 Z978 4),(R u4 Z978 4)⟩,Z2245,Z3833,Z5551⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R (R Z5785 u106 106) u120 120) u127 127),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1302,(R Z7733 u95 95),Z1302,Z1302⟩,Z2634,(R (R Z4574 u106 106) u120 120)⟩,⟨⟨(R u65 Z430 65),Z6294,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1706,(R Z2883 u64 64),(R Z5048 u124 124)⟩,⟨⟨(R u46 (R u14 Z671 14) 46),Z6826,(R u46 (R u14 Z671 14) 46),(R u46 (R u14 Z671 14) 46)⟩,Z2002,Z3550,(R Z5339 u127 127)⟩,⟨⟨(R u53 Z1038 53),Z7170,(R u53 Z1038 53),(R u53 Z1038 53)⟩,(R (R Z2345 u110 110) u125 125),Z3883,(R Z5662 u127 127)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z5817 u112 112),(R u1 Z186 1),(R u1 Z186 1)⟩,(R (R Z1415 u27 27) u32 32),(R (R Z2714 u120 120) u124 124),(R (R Z4670 u112 112) u127 127)⟩,⟨⟨(R u4 Z560 4),Z6506,(R u4 Z560 4),(R u4 Z560 4)⟩,Z1803,(R u57 Z2950 57),(R Z5148 u106 106)⟩,⟨⟨Z746,(R Z6937 u95 95),Z746,Z746⟩,Z2050,Z3645,Z5382⟩,⟨⟨Z1099,Z7389,Z1099,Z1099⟩,Z2405,Z4154,(R Z5695 u124 124)⟩⟩,⟨⟨⟨Z302,(R (R Z5859 u120 120) u127 127),Z302,Z302⟩,Z1500,(R u117 Z2747 117),Z4971⟩,⟨⟨(R u14 Z603 14),Z6732,(R u14 Z603 14),(R u14 Z603 14)⟩,(R u68 Z1862 68),(R u121 (R u91 Z3041 91) 121),(R Z5184 u124 124)⟩,⟨⟨Z905,Z7066,Z905,Z905⟩,Z2138,Z3776,Z5521⟩,⟨⟨Z1155,Z7476,Z1155,Z1155⟩,Z2421,Z4282,(R Z5733 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5769 u106 106) u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u121 Z1270 121),Z7618,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u121 (R u117 Z2538 117) 121),(R Z4526 u112 112)⟩,⟨⟨(R u68 Z371 68),Z6234,(R u68 Z371 68),(R u68 Z371 68)⟩,(R u96 Z1646 96),(R u53 Z2817 53),(R Z5022 u112 112)⟩,⟨⟨(R u46 (R u14 Z659 14) 46),(R Z6784 u95 95),(R u46 (R u14 Z659 14) 46),(R u46 (R u14 Z659 14) 46)⟩,(R Z1971 u110 110),Z3355,Z5280⟩,⟨⟨(R u4 Z986 4),Z7126,(R u4 Z986 4),(R u4 Z986 4)⟩,Z2254,Z3841,(R Z5559 u112 112)⟩⟩,⟨⟨⟨(R u68 Z165 68),Z5791,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1319,Z7757,Z1319,Z1319⟩,Z2647,(R Z4594 u112 112)⟩,⟨⟨(R Z487 u78 78),Z6326,(R Z487 u78 78),(R Z487 u78 78)⟩,Z1729,(R u121 Z2930 121),(R Z5081 u112 112)⟩,⟨⟨Z708,Z6842,Z708,Z708⟩,Z2014,Z3570,Z5357⟩,⟨⟨(R u117 Z1059 117),(R Z7298 u95 95),(R u117 Z1059 117),(R u117 Z1059 117)⟩,(R u46 (R u14 Z2352 14) 46),(R Z3935 u106 106),(R Z5666 u106 106)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z5822 u112 112) u127 127),(R u65 Z208 65),(R u65 Z208 65)⟩,Z1447,(R u53 Z2726 53),(R Z4698 u124 124)⟩,⟨⟨(R u4 Z566 4),Z6546,(R u4 Z566 4),(R u4 Z566 4)⟩,(R Z1815 u67 67),(R u126 (R u121 Z2977 121) 126),(R (R Z5153 u106 106) u120 120)⟩,⟨⟨(R (R Z806 u78 78) u112 112),Z6976,(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,(R Z2079 u120 120),Z3696,(R Z5387 u124 124)⟩,⟨⟨Z1116,Z7428,Z1116,Z1116⟩,Z2409,(R Z4178 u124 124),(R Z5709 u106 106)⟩⟩,⟨⟨⟨Z322,Z5958,Z322,Z322⟩,(R u14 Z1517 14),Z2753,(R Z4992 u106 106)⟩,⟨⟨Z639,Z6737,Z639,Z639⟩,(R u53 Z1874 53),(R Z3075 u64 64),(R Z5207 u127 127)⟩,⟨⟨Z914,(R Z7073 u95 95),Z914,Z914⟩,Z2151,Z3784,(R Z5528 u120 120)⟩,⟨⟨(R Z1180 u95 95),Z7502,(R Z1180 u95 95),(R Z1180 u95 95)⟩,Z2445,(R Z4302 u124 124),(R (R Z5749 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z5774 u106 106),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u121 Z1279 121),Z7647,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2560,(R Z4550 u127 127)⟩,⟨⟨(R u68 Z378 68),Z6254,(R u68 Z378 68),(R u68 Z378 68)⟩,(R u128 (R u96 Z1650 96) 128),(R u53 Z2822 53),(R Z5033 u124 124)⟩,⟨⟨(R u14 Z663 14),Z6791,(R u14 Z663 14),(R u14 Z663 14)⟩,(R Z1975 u110 110),Z3385,(R Z5292 u112 112)⟩,⟨⟨(R u68 Z999 68),Z7131,(R u68 Z999 68),(R u68 Z999 68)⟩,(R (R (R Z2291 u106 106) u112 112) u124 124),Z3860,(R Z5567 u112 112)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z5796 u112 112),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1337,(R Z7788 u95 95),Z1337,Z1337⟩,Z2666,(R Z4618 u127 127)⟩,⟨⟨(R u75 Z523 75),Z6342,(R u75 Z523 75),(R u75 Z523 75)⟩,Z1761,(R u121 Z2936 121),(R Z5108 u112 112)⟩,⟨⟨Z719,(R Z6850 u95 95),Z719,Z719⟩,Z2027,Z3591,(R Z5369 u120 120)⟩,⟨⟨(R u117 Z1067 117),Z7305,(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R u46 Z2359 46),Z4090,(R (R Z5671 u106 106) u127 127)⟩⟩,⟨⟨⟨(R u14 Z248 14),(R (R Z5840 u112 112) u124 124),(R u14 Z248 14),(R u14 Z248 14)⟩,Z1472,(R u53 Z2736 53),(R Z4914 u112 112)⟩,⟨⟨(R u75 (R u68 Z581 68) 75),Z6630,(R u75 (R u68 Z581 68) 75),(R u75 (R u68 Z581 68) 75)⟩,(R u4 Z1833 4),(R u57 Z3000 57),(R Z5158 u112 112)⟩,⟨⟨(R u65 Z843 65),Z7022,(R u65 Z843 65),(R u65 Z843 65)⟩,Z2083,Z3733,(R Z5397 u112 112)⟩,⟨⟨Z1126,(R Z7444 u95 95),Z1126,Z1126⟩,Z2413,Z4230,(R (R Z5713 u106 106) u120 120)⟩⟩,⟨⟨⟨Z334,Z6030,Z334,Z334⟩,(R u126 Z1533 126),(R u53 Z2759 53),Z5003⟩,⟨⟨Z645,Z6743,Z645,Z645⟩,(R u117 Z1900 117),(R u128 (R u126 Z3197 126) 128),(R Z5248 u106 106)⟩,⟨⟨(R Z938 u27 27),Z7080,(R Z938 u27 27),(R Z938 u27 27)⟩,Z2194,Z3803,(R Z5538 u120 120)⟩,⟨⟨Z1189,Z7516,Z1189,Z1189⟩,(R (R Z2452 u112 112) u127 127),Z4398,(R Z5755 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5761 u106 106) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u96 Z1210 96),Z7528,(R u96 Z1210 96),(R u96 Z1210 96)⟩,Z2459,Z4478⟩,⟨⟨(R u4 Z346 4),Z6110,(R u4 Z346 4),(R u4 Z346 4)⟩,Z1567,(R u126 (R u117 Z2787 117) 126),(R Z5012 u106 106)⟩,⟨⟨(R Z650 u78 78),Z6768,(R Z650 u78 78),(R Z650 u78 78)⟩,(R u117 Z1914 117),(R Z3233 u64 64),(R Z5269 u106 106)⟩,⟨⟨(R u91 Z961 91),Z7093,(R u91 Z961 91),(R u91 Z961 91)⟩,(R u75 Z2234 75),Z3828,(R (R Z5547 u106 106) u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z5780 u106 106) u124 124),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1296,Z7691,Z1296,Z1296⟩,Z2607,(R (R Z4563 u106 106) u112 112)⟩,⟨⟨(R u65 Z422 65),Z6274,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u65 Z1689 65),Z2878,(R (R Z5041 u112 112) u127 127)⟩,⟨⟨(R u46 (R u14 Z668 14) 46),Z6803,(R u46 (R u14 Z668 14) 46),(R u46 (R u14 Z668 14) 46)⟩,Z1986,Z3531,Z5331⟩,⟨⟨Z1023,Z7158,Z1023,Z1023⟩,Z2336,Z3880,(R (R Z5585 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u68 (R Z174 u67 67) 68),(R Z5804 u124 124),(R u68 (R Z174 u67 67) 68),(R u68 (R Z174 u67 67) 68)⟩,(R (R u91 Z1389 91) u95 95),Z2680,(R (R Z4657 u112 112) u120 120)⟩,⟨⟨(R u91 (R u75 Z538 75) 91),Z6466,(R u91 (R u75 Z538 75) 91),(R u91 (R u75 Z538 75) 91)⟩,Z1782,(R (R u121 Z2945 121) u125 125),(R Z5135 u124 124)⟩,⟨⟨(R u75 Z736 75),Z6927,(R u75 Z736 75),(R u75 Z736 75)⟩,Z2038,Z3613,(R (R Z5378 u106 106) u120 120)⟩,⟨⟨Z1090,Z7360,Z1090,Z1090⟩,Z2402,Z4134,(R (R Z5690 u112 112) u124 124)⟩⟩,⟨⟨⟨(R Z280 u78 78),(R (R (R Z5849 u112 112) u120 120) u127 127),(R Z280 u78 78),(R Z280 u78 78)⟩,(R (R Z1497 u95 95) u125 125),(R u117 Z2742 117),(R Z4945 u112 112)⟩,⟨⟨(R u68 Z590 68),Z6662,(R u68 Z590 68),(R u68 Z590 68)⟩,(R u68 Z1857 68),(R u57 Z3013 57),(R (R Z5177 u112 112) u127 127)⟩,⟨⟨Z879,Z7062,Z879,Z879⟩,(R u121 Z2125 121),Z3761,(R Z5404 u120 120)⟩,⟨⟨Z1135,(R Z7456 u95 95),Z1135,Z1135⟩,Z2418,Z4258,(R Z5724 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5765 u106 106) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u57 Z1242 57),Z7567,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R Z2479 u64 64),(R Z4510 u127 127)⟩,⟨⟨(R u68 Z361 68),Z6150,(R u68 Z361 68),(R u68 Z361 68)⟩,(R (R Z1574 u27 27) u32 32),(R u53 Z2808 53),(R (R Z5018 u106 106) u124 124)⟩,⟨⟨(R u46 (R u14 Z656 14) 46),Z6777,(R u46 (R u14 Z656 14) 46),(R u46 (R u14 Z656 14) 46)⟩,Z1954,Z3337,(R (R Z5276 u106 106) u127 127)⟩,⟨⟨(R u4 Z980 4),Z7118,(R u4 Z980 4),(R u4 Z980 4)⟩,Z2247,Z3835,(R Z5552 u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R (R Z5787 u106 106) u124 124) u127 127),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1305,(R Z7735 u95 95),Z1305,Z1305⟩,Z2635,(R (R Z4578 u106 106) u124 124)⟩,⟨⟨(R u65 Z431 65),Z6302,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1712,(R u57 Z2920 57),(R (R Z5053 u120 120) u127 127)⟩,⟨⟨(R u46 (R u14 Z672 14) 46),Z6827,(R u46 (R u14 Z672 14) 46),(R u46 (R u14 Z672 14) 46)⟩,Z2008,Z3563,(R Z5353 u106 106)⟩,⟨⟨(R u117 Z1053 117),Z7295,(R u117 Z1053 117),(R u117 Z1053 117)⟩,(R (R Z2346 u110 110) u125 125),Z3884,(R Z5663 u106 106)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z5818 u112 112),(R u65 Z202 65),(R u65 Z202 65)⟩,(R u96 (R u91 Z1421 91) 96),(R Z2715 u120 120),(R Z4678 u120 120)⟩,⟨⟨(R u4 Z561 4),Z6526,(R u4 Z561 4),(R u4 Z561 4)⟩,Z1808,(R u57 Z2954 57),(R Z5149 u106 106)⟩,⟨⟨(R Z755 u95 95),Z6940,(R Z755 u95 95),(R Z755 u95 95)⟩,Z2052,Z3684,(R Z5383 u112 112)⟩,⟨⟨Z1101,Z7399,Z1101,Z1101⟩,Z2406,Z4158,(R Z5699 u124 124)⟩⟩,⟨⟨⟨Z303,(R (R Z5861 u124 124) u127 127),Z303,Z303⟩,Z1505,(R u117 Z2748 117),(R Z4972 u112 112)⟩,⟨⟨(R u14 Z609 14),Z6733,(R u14 Z609 14),(R u14 Z609 14)⟩,(R u68 Z1863 68),Z3072,(R (R Z5189 u120 120) u127 127)⟩,⟨⟨Z908,Z7070,Z908,Z908⟩,Z2145,Z3778,(R Z5522 u106 106)⟩,⟨⟨(R Z1176 u95 95),Z7480,(R Z1176 u95 95),(R Z1176 u95 95)⟩,Z2438,(R Z4286 u112 112),(R (R Z5734 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R (R Z5770 u106 106) u112 112) u120 120),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z7641,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,(R u121 (R u117 Z2544 117) 121),Z4530⟩,⟨⟨(R u68 Z372 68),Z6238,(R u68 Z372 68),(R u68 Z372 68)⟩,(R u128 (R u96 Z1647 96) 128),(R u53 Z2818 53),(R Z5026 u124 124)⟩,⟨⟨(R u14 Z660 14),Z6787,(R u14 Z660 14),(R u14 Z660 14)⟩,(R Z1972 u110 110),Z3357,(R Z5281 u120 120)⟩,⟨⟨(R u4 Z987 4),(R Z7128 u95 95),(R u4 Z987 4),(R u4 Z987 4)⟩,Z2261,Z3854,(R Z5563 u124 124)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z5792 u120 120),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1326,Z7760,Z1326,Z1326⟩,Z2660,Z4598⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z6329,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,Z1734,(R u121 Z2932 121),(R Z5084 u120 120)⟩,⟨⟨Z709,Z6843,Z709,Z709⟩,Z2016,Z3581,(R Z5362 u127 127)⟩,⟨⟨(R u117 Z1062 117),Z7301,(R u117 Z1062 117),(R u117 Z1062 117)⟩,(R u46 Z2353 46),Z4050,(R Z5667 u106 106)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z5836 u124 124) u127 127),(R u65 Z212 65),(R u65 Z212 65)⟩,Z1469,(R u53 Z2728 53),(R Z4706 u127 127)⟩,⟨⟨(R u75 (R u68 Z574 68) 75),Z6549,(R u75 (R u68 Z574 68) 75),(R u75 (R u68 Z574 68) 75)⟩,(R Z1816 u67 67),(R u126 (R u121 Z2979 121) 126),(R (R Z5154 u106 106) u124 124)⟩,⟨⟨(R u1 Z814 1),Z6999,(R u1 Z814 1),(R u1 Z814 1)⟩,(R (R Z2080 u112 112) u120 120),Z3710,(R Z5389 u127 127)⟩,⟨⟨Z1119,Z7429,Z1119,Z1119⟩,Z2410,(R Z4186 u127 127),(R (R Z5710 u106 106) u112 112)⟩⟩,⟨⟨⟨Z327,Z5970,Z327,Z327⟩,(R u96 Z1527 96),(R u53 Z2754 53),(R Z4995 u112 112)⟩,⟨⟨Z640,Z6738,Z640,Z640⟩,(R u53 Z1879 53),(R u57 (R u53 Z3116 53) 57),(R Z5225 u106 106)⟩,⟨⟨Z915,Z7076,Z915,Z915⟩,(R u46 Z2154 46),Z3786,(R Z5529 u124 124)⟩,⟨⟨(R Z1181 u95 95),Z7507,(R Z1181 u95 95),(R Z1181 u95 95)⟩,(R (R Z2448 u112 112) u127 127),(R Z4310 u127 127),(R (R Z5751 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z5775 u106 106) u120 120),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u121 Z1280 121),Z7649,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2576,(R Z4554 u106 106)⟩,⟨⟨(R u68 Z379 68),(R Z6258 u95 95),(R u68 Z379 68),(R u68 Z379 68)⟩,(R u128 (R u96 Z1651 96) 128),(R u117 Z2844 117),(R Z5035 u127 127)⟩,⟨⟨(R u14 Z664 14),Z6794,(R u14 Z664 14),(R u14 Z664 14)⟩,(R Z1976 u110 110),Z3390,(R (R Z5294 u112 112) u120 120)⟩,⟨⟨(R u68 Z1006 68),Z7132,(R u68 Z1006 68),(R u68 Z1006 68)⟩,(R (R (R Z2294 u106 106) u112 112) u124 124),Z3861,(R (R Z5568 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z5797 u112 112),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1338,Z7797,Z1338,Z1338⟩,Z2667,(R Z4622 u112 112)⟩,⟨⟨(R u91 (R u75 Z525 75) 91),Z6370,(R u91 (R u75 Z525 75) 91),(R u91 (R u75 Z525 75) 91)⟩,(R Z1762 u106 106),(R u121 Z2937 121),(R Z5111 u120 120)⟩,⟨⟨Z720,Z6861,Z720,Z720⟩,Z2029,Z3593,(R Z5370 u124 124)⟩,⟨⟨(R u117 Z1069 117),Z7333,(R u117 Z1069 117),(R u117 Z1069 117)⟩,(R u46 (R u14 Z2361 14) 46),(R Z4094 u112 112),Z5672⟩⟩,⟨⟨⟨Z270,(R (R Z5842 u112 112) u127 127),Z270,Z270⟩,Z1479,(R u117 Z2737 117),(R Z4927 u106 106)⟩,⟨⟨(R u68 Z583 68),Z6634,(R u68 Z583 68),(R u68 Z583 68)⟩,(R u4 Z1836 4),(R u57 Z3001 57),(R Z5165 u112 112)⟩,⟨⟨(R u65 Z845 65),Z7053,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u57 Z2086 57),Z3737,(R Z5398 u112 112)⟩,⟨⟨Z1127,Z7447,Z1127,Z1127⟩,Z2414,(R Z4238 u120 120),(R (R Z5714 u106 106) u124 124)⟩⟩,⟨⟨⟨(R u4 Z335 4),Z6042,(R u4 Z335 4),(R u4 Z335 4)⟩,(R u96 Z1537 96),(R u53 Z2760 53),Z5004⟩,⟨⟨(R Z646 u78 78),Z6745,(R Z646 u78 78),(R Z646 u78 78)⟩,(R u117 Z1905 117),(R u128 (R u126 Z3199 126) 128),Z5249⟩,⟨⟨(R u91 Z948 91),Z7083,(R u91 Z948 91),(R u91 Z948 91)⟩,(R Z2213 u11 11),Z3806,(R Z5542 u106 106)⟩,⟨⟨Z1192,Z7520,Z1192,Z1192⟩,(R Z2453 u127 127),(R Z4406 u120 120),(R Z5756 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R Z5762 u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u96 Z1213 96),(R Z7537 u95 95),(R u96 Z1213 96),(R u96 Z1213 96)⟩,(R u46 Z2465 46),Z4482⟩,⟨⟨(R u4 Z351 4),Z6138,(R u4 Z351 4),(R u4 Z351 4)⟩,Z1568,(R u126 (R u117 Z2788 117) 126),(R Z5013 u106 106)⟩,⟨⟨(R u14 Z653 14),Z6769,(R u14 Z653 14),(R u14 Z653 14)⟩,(R u117 Z1917 117),(R Z3234 u64 64),(R (R Z5270 u106 106) u112 112)⟩,⟨⟨(R Z966 u67 67),Z7108,(R Z966 u67 67),(R Z966 u67 67)⟩,Z2236,Z3829,(R (R Z5548 u106 106) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z5782 u106 106) u127 127),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1299,Z7695,Z1299,Z1299⟩,Z2608,(R Z4566 u106 106)⟩,⟨⟨(R u75 (R u65 Z424 65) 75),Z6282,(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,(R u65 Z1698 65),(R Z2880 u64 64),Z5042⟩,⟨⟨(R u14 Z669 14),Z6819,(R u14 Z669 14),(R u14 Z669 14)⟩,Z1998,Z3534,(R Z5333 u112 112)⟩,⟨⟨(R u53 Z1027 53),Z7160,(R u53 Z1027 53),(R u53 Z1027 53)⟩,(R (R Z2342 u110 110) u125 125),Z3881,(R Z5653 u106 106)⟩⟩,⟨⟨⟨Z175,(R Z5808 u124 124),Z175,Z175⟩,Z1394,Z2681,(R (R Z4659 u112 112) u120 120)⟩,⟨⟨(R u75 (R Z541 u67 67) 75),Z6486,(R u75 (R Z541 u67 67) 75),(R u75 (R Z541 u67 67) 75)⟩,Z1788,(R u57 Z2948 57),(R Z5141 u112 112)⟩,⟨⟨(R u75 Z738 75),Z6929,(R u75 Z738 75),(R u75 Z738 75)⟩,Z2044,Z3620,(R (R Z5379 u106 106) u124 124)⟩,⟨⟨Z1093,(R Z7365 u95 95),Z1093,Z1093⟩,Z2403,Z4142,(R (R Z5692 u112 112) u127 127)⟩⟩,⟨⟨⟨Z281,(R (R (R Z5851 u112 112) u124 124) u127 127),Z281,Z281⟩,(R Z1498 u125 125),(R u117 Z2744 117),Z4968⟩,⟨⟨Z599,Z6678,Z599,Z599⟩,(R u68 Z1859 68),(R u121 Z3039 121),(R Z5179 u120 120)⟩,⟨⟨Z882,Z7063,Z882,Z882⟩,(R u121 Z2126 121),Z3762,(R (R Z5414 u120 120) u127 127)⟩,⟨⟨Z1137,(R Z7458 u95 95),Z1137,Z1137⟩,Z2419,Z4266,(R Z5725 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5767 u106 106) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z7576,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,(R u57 (R u53 Z2512 53) 57),Z4518⟩,⟨⟨(R u68 Z365 68),Z6158,(R u68 Z365 68),(R u68 Z365 68)⟩,(R u96 Z1644 96),(R u53 Z2809 53),(R (R Z5020 u106 106) u127 127)⟩,⟨⟨(R u14 Z657 14),Z6781,(R u14 Z657 14),(R u14 Z657 14)⟩,Z1963,Z3351,Z5277⟩,⟨⟨(R u4 Z982 4),Z7122,(R u4 Z982 4),(R u4 Z982 4)⟩,Z2248,Z3837,(R Z5555 u120 120)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z5789 u112 112),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1310,(R Z7739 u95 95),Z1310,Z1310⟩,Z2639,(R (R Z4586 u106 106) u127 127)⟩,⟨⟨(R u14 Z452 14),Z6318,(R u14 Z452 14),(R u14 Z452 14)⟩,Z1720,(R u57 Z2927 57),(R (R Z5055 u124 124) u127 127)⟩,⟨⟨Z705,Z6829,Z705,Z705⟩,Z2011,Z3566,Z5354⟩,⟨⟨(R u117 Z1056 117),Z7296,(R u117 Z1056 117),(R u117 Z1056 117)⟩,(R Z2347 u125 125),Z3885,(R Z5664 u106 106)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z5819 u112 112) u120 120),(R u65 Z206 65),(R u65 Z206 65)⟩,(R u96 (R u91 Z1425 91) 96),(R (R Z2717 u120 120) u124 124),(R Z4682 u124 124)⟩,⟨⟨(R u4 Z563 4),Z6538,(R u4 Z563 4),(R u4 Z563 4)⟩,(R Z1813 u67 67),(R u57 Z2955 57),(R (R Z5150 u106 106) u112 112)⟩,⟨⟨Z758,Z6941,Z758,Z758⟩,Z2060,Z3689,Z5385⟩,⟨⟨Z1108,Z7417,Z1108,Z1108⟩,Z2407,Z4166,(R (R Z5704 u120 120) u127 127)⟩⟩,⟨⟨⟨Z304,(R (R Z5865 u120 120) u127 127),Z304,Z304⟩,(R u14 Z1506 14),(R u117 Z2751 117),(R Z4975 u120 120)⟩,⟨⟨Z637,Z6734,Z637,Z637⟩,(R u68 Z1864 68),(R Z3073 u64 64),Z5199⟩,⟨⟨Z911,Z7071,Z911,Z911⟩,(R u46 Z2147 46),Z3780,Z5523⟩,⟨⟨(R Z1177 u95 95),Z7486,(R Z1177 u95 95),(R Z1177 u95 95)⟩,Z2440,Z4290,(R (R Z5735 u112 112) u124 124)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (R Z5771 u106 106) u112 112) u124 124),Z35,Z35⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z7643 u95 95),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,(R u121 (R u117 Z2550 117) 121),Z4534⟩,⟨⟨(R u68 Z373 68),Z6246,(R u68 Z373 68),(R u68 Z373 68)⟩,(R u128 (R u96 Z1648 96) 128),(R u53 Z2820 53),(R Z5028 u127 127)⟩,⟨⟨(R u46 (R u14 Z661 14) 46),Z6788,(R u46 (R u14 Z661 14) 46),(R u46 (R u14 Z661 14) 46)⟩,Z1973,Z3359,(R Z5282 u124 124)⟩,⟨⟨(R u4 Z989 4),Z7129,(R u4 Z989 4),(R u4 Z989 4)⟩,Z2264,Z3858,(R Z5565 u127 127)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z5793 u124 124),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1335,Z7761,Z1335,Z1335⟩,Z2661,Z4602⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z6330,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,Z1744,(R u121 Z2933 121),(R Z5087 u127 127)⟩,⟨⟨Z713,Z6845,Z713,Z713⟩,Z2024,Z3585,(R Z5363 u106 106)⟩,⟨⟨(R u117 Z1064 117),Z7302,(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R u46 (R u14 Z2355 14) 46),Z4078,(R (R Z5668 u106 106) u120 120)⟩⟩,⟨⟨⟨(R u65 Z218 65),(R Z5838 u112 112),(R u65 Z218 65),(R u65 Z218 65)⟩,Z1470,(R u53 Z2729 53),(R (R Z4718 u120 120) u127 127)⟩,⟨⟨(R u75 (R u68 Z577 68) 75),Z6562,(R u75 (R u68 Z577 68) 75),(R u75 (R u68 Z577 68) 75)⟩,(R Z1817 u67 67),(R u121 Z2981 121),(R (R Z5156 u106 106) u127 127)⟩,⟨⟨(R u1 Z819 1),(R Z7004 u95 95),(R u1 Z819 1),(R u1 Z819 1)⟩,(R (R Z2081 u112 112) u120 120),Z3716,(R Z5390 u112 112)⟩,⟨⟨Z1123,Z7431,Z1123,Z1123⟩,Z2411,Z4190,(R Z5711 u106 106)⟩⟩,⟨⟨⟨(R Z328 u67 67),Z5998,(R Z328 u67 67),(R Z328 u67 67)⟩,(R u96 Z1528 96),(R u53 Z2756 53),(R Z4998 u120 120)⟩,⟨⟨Z641,(R Z6739 u95 95),Z641,Z641⟩,(R u53 Z1885 53),(R u57 (R u53 Z3122 53) 57),(R Z5228 u112 112)⟩,⟨⟨Z916,Z7077,Z916,Z916⟩,Z2160,Z3787,(R Z5532 u106 106)⟩,⟨⟨Z1182,Z7509,Z1182,Z1182⟩,(R (R Z2450 u112 112) u127 127),(R Z4382 u106 106),(R Z5753 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z5776 u106 106) u124 124),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1288,Z7650,Z1288,Z1288⟩,Z2581,(R Z4559 u106 106)⟩,⟨⟨(R u75 (R u65 Z415 65) 75),Z6262,(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,(R u128 (R u96 Z1652 96) 128),(R u117 Z2845 117),(R Z5036 u112 112)⟩,⟨⟨(R u46 (R u14 Z665 14) 46),Z6796,(R u46 (R u14 Z665 14) 46),(R u46 (R u14 Z665 14) 46)⟩,Z1977,Z3491,(R (R Z5295 u112 112) u124 124)⟩,⟨⟨(R u68 Z1010 68),Z7134,(R u68 Z1010 68),(R u68 Z1010 68)⟩,Z2295,Z3862,(R (R Z5569 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z5798 u112 112) u120 120),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1339,Z7801,Z1339,Z1339⟩,Z2668,Z4626⟩,⟨⟨(R u91 (R u75 Z529 75) 91),Z6394,(R u91 (R u75 Z529 75) 91),(R u91 (R u75 Z529 75) 91)⟩,(R Z1763 u106 106),(R u121 Z2942 121),Z5127⟩,⟨⟨Z725,Z6875,Z725,Z725⟩,Z2030,Z3594,(R Z5373 u106 106)⟩,⟨⟨Z1076,Z7343,Z1076,Z1076⟩,(R u46 (R u14 Z2363 14) 46),(R Z4118 u127 127),(R Z5673 u112 112)⟩⟩,⟨⟨⟨(R Z275 u78 78),(R (R Z5843 u112 112) u120 120),(R Z275 u78 78),(R Z275 u78 78)⟩,Z1481,(R u117 Z2738 117),Z4929⟩,⟨⟨(R u68 Z586 68),Z6642,(R u68 Z586 68),(R u68 Z586 68)⟩,(R u68 Z1848 68),(R u57 Z3002 57),(R Z5172 u112 112)⟩,⟨⟨(R u65 Z849 65),Z7056,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u57 Z2095 57),Z3741,(R (R Z5399 u112 112) u120 120)⟩,⟨⟨Z1128,Z7448,Z1128,Z1128⟩,Z2415,(R Z4241 u124 124),(R (R Z5716 u106 106) u127 127)⟩⟩,⟨⟨⟨(R u4 Z339 4),Z6062,(R u4 Z339 4),(R u4 Z339 4)⟩,(R u126 (R u96 Z1539 96) 126),(R u53 Z2763 53),(R Z5005 u112 112)⟩,⟨⟨(R Z647 u78 78),Z6746,(R Z647 u78 78),(R Z647 u78 78)⟩,(R u117 Z1909 117),(R u126 (R (R Z3209 u110 110) u125 125) 126),(R Z5258 u106 106)⟩,⟨⟨(R u91 Z952 91),Z7085,(R u91 Z952 91),(R u91 Z952 91)⟩,(R u75 Z2222 75),Z3823,(R Z5543 u106 106)⟩,⟨⟨Z1195,(R Z7522 u95 95),Z1195,Z1195⟩,(R u46 Z2455 46),(R Z4410 u124 124),(R (R Z5757 u106 106) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15105 ok15105)
