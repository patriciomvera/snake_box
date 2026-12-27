import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s25539 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 10603446279) (lf 90117) (lf 90117)) (node (lf 87046200935750735069642768) (lf 123159127523406) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 98531217785703672605851654) (lf 7969840197942238478356) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315693613) (lf 120952588042320) (lf 7315693613) (lf 7315693613))) (node (node (lf 1006739467) (lf 123154363039840) (lf 1006739467) (lf 1006739467)) (node (lf 3959808043) (lf 119855223980122) (lf 3959808043) (lf 3959808043)) (node (lf 52232238784527) (lf 972859989193064470) (lf 52232238784527) (lf 52232238784527)) (lf 2072701)) (node (node (lf 10403111059) (lf 927828390428917790) (lf 10403111059) (lf 10403111059)) (node (lf 8781442908838841073806) (lf 738667311011233804) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14765744330) (lf 7010591498306157215776) (lf 14765744330) (lf 14765744330)) (lf 3260709)) (node (node (lf 15944730714125) (lf 12080300084) (lf 15944730714125) (lf 15944730714125)) (node (lf 105016045559963) (lf 6936768483318561112078) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332287299617) (lf 846773493277622320) (lf 53332287299617) (lf 53332287299617)) (lf 3490135))) (node (node (node (lf 1204363) (lf 1089590) (lf 1204363) (lf 1204363)) (node (lf 1351717) (lf 131956025983066) (lf 1351717) (lf 1351717)) (node (lf 7047094345) (lf 6789095455934860443670) (lf 7047094345) (lf 7047094345)) (lf 8523751535)) (node (node (lf 81000833945388945089052676) (lf 13825064988) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 90673421238059478307651620) (lf 639588119208902668) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 62128917192783) (lf 738675007592628250) (lf 62128917192783) (lf 62128917192783)) (lf 8523751521)) (node (node (lf 711652314142883974) (lf 8043618180232095678508) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 797232803100295312) (lf 846753701128798220) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 15101305051) (lf 8560145022098342395936) (lf 15101305051) (lf 15101305051)) (lf 3178801)) (node (node (lf 85837127537679366701088780) (lf 1008908577555300406) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 68723570810909) (lf 891790797853736974) (lf 68723570810909) (lf 68723570810909)) (node (lf 107598382910851810972958756) (lf 846777890384609336) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3375461))) (node (node (node (lf 188423) (lf 15033475168) (lf 188423) (lf 188423)) (node (lf 56628540203047) (lf 16107159664) (lf 56628540203047) (lf 56628540203047)) (node (lf 14698520779) (lf 738672808569372694) (lf 14698520779) (lf 14698520779)) (lf 7584161873)) (node (node (lf 113810124972175) (lf 119852807929884) (lf 113810124972175) (lf 113810124972175)) (node (lf 103915460010125) (lf 6124994649384040972300) (lf 103915460010125) (lf 103915460010125)) (node (lf 120960776175764) (lf 8560136011600552755226) (lf 120960776175764) (lf 120960776175764)) (lf 3195149)) (node (node (lf 10268893333) (lf 98967723868206) (lf 10268893333) (lf 10268893333)) (node (lf 103916265447589) (lf 8117540246923703418892) (lf 103916265447589) (lf 103916265447589)) (node (lf 53332690001951) (lf 7010591500505180471332) (lf 53332690001951) (lf 53332690001951)) (lf 3473723)) (node (node (lf 17044242358287) (lf 1026943867054456886) (lf 17044242358287) (lf 17044242358287)) (node (lf 69823216705583) (lf 6789095454835348815892) (lf 69823216705583) (lf 69823216705583)) (node (lf 62129454243881) (lf 8117450201319434911804) (lf 62129454243881) (lf 62129454243881)) (lf 3482023))) (node (node (node (lf 598057) (lf 1032197) (lf 598057) (lf 598057)) (node (lf 3825606697) (lf 1008919574685155406) (lf 3825606697) (lf 3825606697)) (node (lf 100344827939107644646129676) (lf 846759198686937110) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 811091)) (node (node (lf 3288604689) (lf 1008893184392478750) (lf 3288604689) (lf 3288604689)) (node (lf 91277957943850287122169894) (lf 8117261023746805940236) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12691792317210438467608) (lf 738678306127511584) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3211543)) (node (node (lf 102815008776339) (lf 8265069182209072152622) (lf 102815008776339) (lf 102815008776339)) (node (lf 11437260579116744491030) (lf 675618014800035854) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1843297) (lf 855775194034716710) (lf 1843297) (lf 1843297)) (lf 3375437)) (node (node (lf 105014166282391) (lf 8855446063959214129210) (lf 105014166282391) (lf 105014166282391)) (node (lf 111063963566275) (lf 8117306064141126238228) (lf 111063963566275) (lf 111063963566275)) (node (lf 614443) (lf 972881979425620030) (lf 614443) (lf 614443)) (lf 3359103)))) (node (node (node (node (lf 548871) (lf 86870479323166) (lf 548871) (lf 548871)) (node (lf 123705863954577) (lf 138552290541646) (lf 123705863954577) (lf 123705863954577)) (node (lf 109964519030918) (lf 7969849205141493235732) (lf 109964519030918) (lf 109964519030918)) (lf 16175177957)) (node (node (lf 10403029131) (lf 10603446300) (lf 10403029131) (lf 10403029131)) (node (lf 11611234467) (lf 123153758863456) (lf 11611234467) (lf 11611234467)) (node (lf 100949364644899552838074382) (lf 6051252716781923729434) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 8389369917)) (node (node (lf 10182728842672787832836) (lf 981871586225864734) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1450033) (lf 7010555458514021908492) (lf 1450033) (lf 1450033)) (node (lf 14698496154) (lf 8560118000500578123808) (lf 14698496154) (lf 14698496154)) (lf 3260711)) (node (node (lf 51129237069837) (lf 131953475846196) (lf 51129237069837) (lf 51129237069837)) (node (lf 855787295844155546) (lf 792711606051405838) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 15101296856) (lf 8117423173124600873008) (lf 15101296856) (lf 15101296856)) (lf 3277145))) (node (node (node (lf 1597587) (lf 13690830853) (lf 1597587) (lf 1597587)) (node (lf 88255274414891845003001860) (lf 15033221216) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15638012103) (lf 693636812295585814) (lf 15638012103) (lf 15638012103)) (lf 7449927759)) (node (node (lf 774698310208405636) (lf 15301640220) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 97318390292645) (lf 6051198665889813790732) (lf 97318390292645) (lf 97318390292645)) (node (lf 101553901283135817486237712) (lf 792718203121172506) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 211114689167456)) (node (node (lf 86871553228934) (lf 119858310889516) (lf 86871553228934) (lf 86871553228934)) (node (lf 1080961229026295952) (lf 855760900383555596) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 16980353243) (lf 882793494203629600) (lf 16980353243) (lf 16980353243)) (lf 3408183)) (node (node (lf 85837127663781805736230924) (lf 14630469686) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 139100906021045) (lf 990869989656068110) (lf 139100906021045) (lf 139100906021045)) (node (lf 128108474179749) (lf 855785089639366712) (lf 128108474179749) (lf 128108474179749)) (lf 3506533))) (node (node (node (lf 1237127) (lf 15301640199) (lf 1237127) (lf 1237127)) (node (lf 783718705347707014) (lf 9298140910026889052236) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 13893197963) (lf 6936768487716607623190) (lf 13893197963) (lf 13893197963)) (lf 111225344864161882050265136)) (node (node (lf 7600770206283894702214) (lf 1135026961187029020) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 8707709976289488486564) (lf 7010438364923710062604) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 48934106488855) (lf 855768597904474138) (lf 48934106488855) (lf 48934106488855)) (lf 3162383)) (node (node (lf 10805780629) (lf 8264979110216524578862) (lf 10805780629) (lf 10805780629)) (node (lf 103366442524836) (lf 5534689832924518449166) (lf 103366442524836) (lf 103366442524836)) (node (lf 52232909938767) (lf 846766895268331556) (lf 52232909938767) (lf 52232909938767)) (lf 3350935)) (node (node (lf 52228882915343) (lf 113262180548666) (lf 52228882915343) (lf 52228882915343)) (node (lf 69823216672799) (lf 8117261028144852451348) (lf 69823216672799) (lf 69823216672799)) (node (lf 132506789388457) (lf 891816086621175868) (lf 132506789388457) (lf 132506789388457)) (lf 3506547))) (node (node (node (lf 1384583) (lf 927853682484691020) (lf 1384583) (lf 1384583)) (node (lf 12416524455) (lf 1135026961187029078) (lf 12416524455) (lf 12416524455)) (node (lf 130306960629957) (lf 7305766419586253045782) (lf 130306960629957) (lf 130306960629957)) (lf 8389566565)) (node (node (lf 10805715087) (lf 8855274911780210950174) (lf 10805715087) (lf 10805715087)) (node (lf 105015240155303) (lf 6789122472035066576908) (lf 105015240155303) (lf 105015240155303)) (node (lf 1777865) (lf 7969741125347505913888) (lf 1777865) (lf 1777865)) (lf 3326231)) (node (node (lf 120409073901723) (lf 981880384734838830) (lf 120409073901723) (lf 120409073901723)) (node (lf 11511025036863824265240) (lf 6936669404126758780942) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 53332690018385) (lf 990883183661285414) (lf 53332690018385) (lf 53332690018385)) (lf 3539277)) (node (node (lf 105014032031887) (lf 1135009369135480890) (lf 105014032031887) (lf 105014032031887)) (node (lf 11953940559313576148996) (lf 7010555462912068419604) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1941675) (lf 107758448410692) (lf 1941675) (lf 1941675)) (lf 3473791)))) (node (node (node (node (lf 286739) (lf 918828887084204039) (lf 286739) (lf 286739)) (node (lf 123156108132496) (lf 15301640278) (lf 123156108132496) (lf 123156108132496)) (node (lf 4899528773) (lf 891794096388620308) (lf 4899528773) (lf 4899528773)) (lf 16980484325)) (node (node (lf 11476787339) (lf 837764092583575580) (lf 11476787339) (lf 11476787339)) (node (lf 11745452171) (lf 792710506875322380) (lf 11745452171) (lf 11745452171)) (node (lf 113813011087502) (lf 7010483408616565243930) (lf 113813011087502) (lf 113813011087502)) (lf 16980476092)) (node (node (lf 12147957909) (lf 981871588641816606) (lf 12147957909) (lf 12147957909)) (node (lf 11216124826914660876304) (lf 792710506539778060) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 53332555816989) (lf 8117414157129253093408) (lf 53332555816989) (lf 53332555816989)) (lf 3391789)) (node (node (lf 51129505521685) (lf 1008905279020646452) (lf 51129505521685) (lf 51129505521685)) (node (lf 33539064504365) (lf 828740403070435342) (lf 33539064504365) (lf 33539064504365)) (node (lf 15101264032) (lf 972874282441506864) (lf 15101264032) (lf 15101264032)) (lf 3391835))) (node (node (node (lf 172037) (lf 13825531982) (lf 172037) (lf 172037)) (node (lf 99517413531813) (lf 15301656676) (lf 99517413531813) (lf 99517413531813)) (node (lf 1044953874296258756) (lf 6936696430122569564182) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 7449731119)) (node (node (lf 1171471) (lf 1032220) (lf 1171471) (lf 1171471)) (node (lf 95119232770189) (lf 7010429357724455305228) (lf 95119232770189) (lf 95119232770189)) (node (lf 14832836805) (lf 8117396139432208695322) (lf 14832836805) (lf 14832836805)) (lf 3547567)) (node (node (lf 3825410071) (lf 131952938975276) (lf 3825410071) (lf 3825410071)) (node (lf 3959873587) (lf 7969876222341210996748) (lf 3959873587) (lf 3959873587)) (node (lf 16980353229) (lf 87967239110688) (lf 16980353229) (lf 16980353229)) (lf 3211577)) (node (node (lf 34636831121435) (lf 16912449590) (lf 34636831121435) (lf 34636831121435)) (node (lf 138551150198964) (lf 6789077440436839301140) (lf 138551150198964) (lf 138551150198964)) (node (lf 129757741613220) (lf 891813886658396216) (lf 129757741613220) (lf 129757741613220)) (lf 3457383))) (node (node (node (lf 139271) (lf 16107044869) (lf 139271) (lf 139271)) (node (lf 1384489) (lf 981897974504931406) (lf 1384489) (lf 1384489)) (node (lf 1679437) (lf 6936804516513626652694) (lf 1679437) (lf 1679437)) (lf 1085498367919587504)) (node (node (lf 1187857) (lf 123153758814236) (lf 1187857) (lf 1187857)) (node (lf 8707709976289488437388) (lf 675616916227932172) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12617996333166656897094) (lf 972862188216320026) (lf 12617996333166656897094) (lf 12617996333166656897094)) (lf 3293455)) (node (node (lf 14563942553) (lf 11677646894) (lf 14563942553) (lf 14563942553)) (node (lf 846777897163456660) (lf 7969660050658608447502) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 52232909873183) (lf 990882084283973668) (lf 52232909873183) (lf 52232909873183)) (lf 3227973)) (node (node (lf 52231030431767) (lf 125356808634426) (lf 52231030431767) (lf 52231030431767)) (node (lf 12819316894) (lf 6936696429023057936404) (lf 12819316894) (lf 12819316894)) (node (lf 893027) (lf 8117540273311982485564) (lf 893027) (lf 893027)) (lf 3219847))) (node (node (node (lf 1253521) (lf 112159246762060) (lf 1253521) (lf 1253521)) (node (lf 15637749925) (lf 1080987063388209238) (lf 15637749925) (lf 15637749925)) (node (lf 1062970472097464516) (lf 855766398881218582) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 1908921)) (node (node (lf 11879587985) (lf 10603905054) (lf 11879587985) (lf 11879587985)) (node (lf 131403519221903) (lf 7305631306099873546252) (lf 131403519221903) (lf 131403519221903)) (node (lf 1794139) (lf 6789194540624220913696) (lf 1794139) (lf 1794139)) (lf 3408159)) (node (node (lf 981871590588432522) (lf 1008901982499110958) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 12416622745) (lf 693632414249074702) (lf 12416622745) (lf 12416622745)) (node (lf 53332689952801) (lf 6936804530807277813808) (lf 53332689952801) (lf 53332689952801)) (lf 3457359)) (node (node (lf 855771900802187406) (lf 123158993305676) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 15369543875) (lf 8560081965106489327636) (lf 15369543875) (lf 15369543875)) (node (lf 130857723052202) (lf 990900775847329862) (lf 130857723052202) (lf 130857723052202)) (lf 3342721)))) (node (node (node (node (lf 1138821) (lf 11678031918) (lf 1138821) (lf 1138821)) (node (lf 11208532131) (lf 1032278) (lf 11208532131) (lf 11208532131)) (node (lf 5436416069) (lf 1044916484390387732) (lf 5436416069) (lf 5436416069)) (lf 16980484269)) (node (node (lf 1155085) (lf 442396) (lf 1155085) (lf 1155085)) (node (lf 33538393350181) (lf 6493893502061884063756) (lf 33538393350181) (lf 33538393350181)) (node (lf 1071970524325265550) (lf 8117288053041151606810) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 8523604031)) (node (node (lf 84022336846697872777953286) (lf 98967589650476) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 132503030849705) (lf 8117396131735627300876) (lf 132503030849705) (lf 132503030849705)) (node (lf 68725987057741) (lf 855771895499833376) (lf 68725987057741) (lf 68725987057741)) (lf 3522861)) (node (node (lf 33537050976269) (lf 8855446060660679245876) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570860077) (lf 855761999895183374) (lf 68723570860077) (lf 68723570860077)) (node (lf 1876069) (lf 972874282844225584) (lf 1876069) (lf 1876069)) (lf 3539291))) (node (node (node (lf 1220741) (lf 14630469637) (lf 1220741) (lf 1220741)) (node (lf 8412526037914533249156) (lf 16107044966) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 6107553867) (lf 7969714098252183502870) (lf 6107553867) (lf 6107553867)) (lf 1974385)) (node (node (lf 81604190059559036492267526) (lf 113255469662236) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 130304007577765) (lf 666609716973174796) (lf 130304007577765) (lf 130304007577765)) (node (lf 14765719748) (lf 846761397710192666) (lf 14765719748) (lf 14765719748)) (lf 3227913)) (node (node (lf 5972893717) (lf 1008900880974135340) (lf 5972893717) (lf 5972893717)) (node (lf 33538930286613) (lf 972854491232206860) (lf 33538930286613) (lf 33538930286613)) (node (lf 69825498701915) (lf 990879885260718112) (lf 69825498701915) (lf 69825498701915)) (lf 3326265)) (node (node (lf 52229017165847) (lf 1008919572671742006) (lf 52229017165847) (lf 52229017165847)) (node (lf 34638576148527) (lf 8117243013746342936596) (lf 34638576148527) (lf 34638576148527)) (node (lf 13208364209366475784230) (lf 972878680890736696) (lf 13208364209366475784230) (lf 13208364209366475784230)) (lf 3457387))) (node (node (node (lf 204817) (lf 16912449541) (lf 204817) (lf 204817)) (node (lf 7046766631) (lf 8265123242996786741326) (lf 7046766631) (lf 7046766631)) (node (lf 51132458639373) (lf 828744801116946454) (lf 51132458639373) (lf 51132458639373)) (lf 132506990739632)) (node (node (lf 5435957263) (lf 8043555122140730982430) (lf 5435957263) (lf 5435957263)) (node (lf 34637904994319) (lf 6936669403027247153164) (lf 34637904994319) (lf 34637904994319)) (node (lf 53332287348809) (lf 6789140497428692369440) (lf 53332287348809) (lf 53332287348809)) (lf 3277077)) (node (node (lf 50029859676187) (lf 11677777966) (lf 50029859676187) (lf 50029859676187)) (node (lf 34638307680295) (lf 6493929531958414721038) (lf 34638307680295) (lf 34638307680295)) (node (lf 69825364418591) (lf 8117396146029278461990) (lf 69825364418591) (lf 69825364418591)) (lf 3211591)) (node (node (lf 88521357615255) (lf 12483280954) (lf 88521357615255) (lf 88521357615255)) (node (lf 4765294659) (lf 8117288049742616723476) (lf 4765294659) (lf 4765294659)) (node (lf 909387) (lf 891817186132803646) (lf 909387) (lf 909387)) (lf 3441021))) (node (node (node (lf 1646745) (lf 123154228576342) (lf 1646745) (lf 1646745)) (node (lf 8560118009301034123428) (lf 1008926170144309338) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1062970472097415308) (lf 891795195900248086) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 1024123)) (node (node (lf 1812127763) (lf 10604036126) (lf 1812127763) (lf 1812127763)) (node (lf 131403384938639) (lf 720652912501719052) (lf 131403384938639) (lf 131403384938639)) (node (lf 104576584825608357357895706) (lf 7969786161343779700768) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3244321)) (node (node (lf 18143888236565) (lf 102266661453876) (lf 18143888236565) (lf 18143888236565)) (node (lf 94905178124558541550665754) (lf 7969714093854136991758) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510321745) (lf 7305757426680649449520) (lf 6510321745) (lf 6510321745)) (lf 3260753)) (node (node (lf 18144022470681) (lf 138552156323916) (lf 18144022470681) (lf 18144022470681)) (node (lf 1630279) (lf 8117396136133673811988) (lf 1630279) (lf 1630279)) (node (lf 7584194637) (lf 990900775981645894) (lf 7584194637) (lf 7584194637)) (lf 229383))))) (node (node (node (node (node (lf 548869) (lf 10604306462) (lf 548869) (lf 548869)) (node (lf 10625756950164884619280) (lf 125358150811726) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 98531217821735768226848774) (lf 8117414150532183326740) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 8389501005) (lf 127550328914000) (lf 8389501005) (lf 8389501005))) (node (node (lf 1812045835) (lf 1080989262411497479) (lf 1812045835) (lf 1812045835)) (node (lf 3959775267) (lf 1080983765792981082) (lf 3959775267) (lf 3959775267)) (node (lf 52232104501263) (lf 990874387702579222) (lf 52232104501263) (lf 52232104501263)) (lf 8389566557)) (node (node (lf 84672462880915) (lf 8043708244528061857822) (lf 84672462880915) (lf 84672462880915)) (node (lf 8781505959783715651726) (lf 7969741114352389636108) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14765744282) (lf 7969822190140798730272) (lf 14765744282) (lf 14765744282)) (lf 3309861)) (node (node (lf 33537051025429) (lf 119858847760436) (lf 33537051025429) (lf 33537051025429)) (node (lf 105015911211163) (lf 7010555459613533536270) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510288929) (lf 8560136023695180660784) (lf 6510288929) (lf 6510288929)) (lf 3178841))) (node (node (node (lf 1335435) (lf 12482723845) (lf 1335435) (lf 1335435)) (node (lf 55528894341157) (lf 138553095848026) (lf 55528894341157) (lf 55528894341157)) (node (lf 7047159881) (lf 6936669408524805292054) (lf 7047159881) (lf 7047159881)) (lf 7584211023)) (node (node (lf 81000834017446539126980612) (lf 704540) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90673421238059478307651596) (lf 5534689831825006821388) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 62127843434513) (lf 6936768489915630878746) (lf 62127843434513) (lf 62127843434513)) (lf 8389533793)) (node (node (lf 711652314142883974) (lf 112161729380396) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1080961229026328744) (lf 7969840193544191967244) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 123709890977997) (lf 882793493264105504) (lf 123709890977997) (lf 123709890977997)) (lf 3211569)) (node (node (lf 85837127663781805736280084) (lf 13690830902) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 68723570745373) (lf 990869989521752078) (lf 68723570745373) (lf 68723570745373)) (node (lf 107598678076771388835266596) (lf 7969840217733447778360) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3391845))) (node (node (node (lf 319495) (lf 15033491552) (lf 319495) (lf 319495)) (node (lf 88858040197222780681601030) (lf 16912466044) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13758980235) (lf 747680006884605974) (lf 13758980235) (lf 13758980235)) (lf 7584161841)) (node (node (lf 113811198713999) (lf 123151745466396) (lf 113811198713999) (lf 113811198713999)) (node (lf 130303739076749) (lf 6493929530858903093260) (lf 130303739076749) (lf 130303739076749)) (node (lf 48934106587207) (lf 855768596964950042) (lf 48934106587207) (lf 48934106587207)) (lf 3244301)) (node (node (lf 10805780631) (lf 11677384750) (lf 10805780631) (lf 10805780631)) (node (lf 103916265447573) (lf 972854491634925580) (lf 103916265447573) (lf 103916265447573)) (node (lf 69825498701903) (lf 828752496758816804) (lf 69825498701903) (lf 69825498701903)) (lf 3506491)) (node (node (lf 34636696870935) (lf 1080987063388209206) (lf 34636696870935) (lf 34636696870935)) (node (lf 69823216705567) (lf 6936669407425293664276) (lf 69823216705567) (lf 69823216705567)) (node (lf 13282160193960214593576) (lf 882808887366418492) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3359091))) (node (node (node (lf 79791760605869320014184452) (lf 1089662) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 7046897705) (lf 113258154213454) (lf 7046897705) (lf 7046897705)) (node (lf 121509793849541) (lf 7969840199041750106134) (lf 121509793849541) (lf 121509793849541)) (lf 811059)) (node (node (lf 5436088337) (lf 86869874753566) (lf 5436088337) (lf 5436088337)) (node (lf 91277957943849737030778894) (lf 693631314737446924) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1549291054346862616) (lf 8560027928508030550048) (lf 1549291054346862616) (lf 1549291054346862616)) (lf 3227927)) (node (node (lf 120407194820755) (lf 1008901980485763118) (lf 120407194820755) (lf 120407194820755)) (node (lf 1515577) (lf 8117243010447808053262) (lf 1515577) (lf 1515577)) (node (lf 53332690051161) (lf 7969849215037097885734) (lf 53332690051161) (lf 53332690051161)) (lf 3391821)) (node (node (lf 105014166282383) (lf 1008908579568877626) (lf 105014166282383) (lf 105014166282383)) (node (lf 1613893) (lf 6789149498030877360148) (lf 1613893) (lf 1613893)) (node (lf 109412288176133264657432618) (lf 990896377935134782) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3383707)))) (node (node (node (node (lf 155659) (lf 11543085061) (lf 155659) (lf 155659)) (node (lf 88521290481808) (lf 13825458254) (lf 88521290481808) (lf 88521290481808)) (node (lf 113263121064070) (lf 8117423157731438084116) (lf 113263121064070) (lf 113263121064070)) (lf 16980517101)) (node (node (lf 11476770955) (lf 86867190202396) (lf 11476770955) (lf 11476770955)) (node (lf 12550774955) (lf 9298240000213807661152) (lf 12550774955) (lf 12550774955)) (node (lf 113813078204559) (lf 6493974574551758274586) (lf 113813078204559) (lf 113813078204559)) (lf 114852565098911132447113276)) (node (node (lf 10182836929063844724740) (lf 1008893184392740894) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 62125695688749) (lf 792710505600253964) (lf 62125695688749) (lf 62125695688749)) (node (lf 1810525) (lf 7010609512704666730528) (lf 1810525) (lf 1810525)) (lf 3309863)) (node (node (lf 51131384569883) (lf 138550545711156) (lf 51131384569883) (lf 51131384569883)) (node (lf 103366643761306) (lf 6936804512115580141582) (lf 103366643761306) (lf 103366643761306)) (node (lf 123709823844512) (lf 855780692532379696) (lf 123709823844512) (lf 123709823844512)) (lf 3293529))) (node (node (node (lf 1597603) (lf 13691297868) (lf 1597603) (lf 1597603)) (node (lf 99517413499043) (lf 131956428636256) (lf 99517413499043) (lf 99517413499043)) (node (lf 14564270277) (lf 6125039690877872898070) (lf 14564270277) (lf 14564270277)) (lf 7449927727)) (node (node (lf 918813498284261508) (lf 835612) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 103915728511147) (lf 6493920523659648335884) (lf 103915728511147) (lf 103915728511147)) (node (lf 101553901350691461298454544) (lf 8560081968405024210970) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3293443)) (node (node (lf 1253401) (lf 123156845821996) (lf 1253401) (lf 1253401)) (node (lf 1080961228892078224) (lf 7969849200743446724620) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 15101305037) (lf 891800693458386976) (lf 15101305037) (lf 15101305037)) (lf 3424567)) (node (node (lf 1302559) (lf 15033172022) (lf 1302559) (lf 1302559)) (node (lf 139100906021037) (lf 5903633724897170210836) (lf 139100906021037) (lf 139100906021037)) (node (lf 129757943210180) (lf 7969849224932702535736) (lf 129757943210180) (lf 129757943210180)) (lf 3359079))) (node (node (node (lf 1368199) (lf 835589) (lf 1368199) (lf 1368199)) (node (lf 92370185240710) (lf 8412724216084984234060) (lf 92370185240710) (lf 92370185240710)) (node (lf 14698504387) (lf 7010555464011580047382) (lf 14698504387) (lf 14698504387)) (lf 132507192074417)) (node (node (lf 7600842263877932630150) (lf 119855223881756) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8707655931444491223180) (lf 675616915288408076) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 52232641470535) (lf 990876586591518746) (lf 52232641470535) (lf 52232641470535)) (lf 3211535)) (node (node (lf 12416393365) (lf 837765196658720814) (lf 12416393365) (lf 12416393365)) (node (lf 103366442524820) (lf 5903624714399380570126) (lf 103366442524820) (lf 103366442524820)) (node (lf 69825364451415) (lf 846766896207855652) (lf 69825364451415) (lf 69825364451415)) (lf 3547567)) (node (node (lf 52231030431771) (lf 12482953274) (lf 52231030431771) (lf 52231030431771)) (node (lf 69823216607263) (lf 693635712783958036) (lf 69823216607263) (lf 69823216607263)) (node (lf 16175145161) (lf 990895278289190972) (lf 16175145161) (lf 16175145161)) (lf 3252619))) (node (node (node (lf 1646727) (lf 1008918475777507404) (lf 1646727) (lf 1646727)) (node (lf 15637749927) (lf 119855223881814) (lf 15637749927) (lf 15637749927)) (node (lf 121509793800333) (lf 855766397941694486) (lf 121509793800333) (lf 121509793800333)) (lf 8389566517)) (node (node (lf 11879456911) (lf 837756400565698590) (lf 11879456911) (lf 11879456911)) (node (lf 97318524477583) (lf 6936696424625011425292) (lf 97318524477583) (lf 97318524477583)) (node (lf 1777817) (lf 8117315077937450762272) (lf 1777817) (lf 1777817)) (lf 3375389)) (node (node (lf 120409073868947) (lf 8412724199592309817390) (lf 120409073868947) (lf 120409073868947)) (node (lf 1405154423445192728) (lf 7010456380421731205134) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 6510338137) (lf 91265773994022) (lf 6510338137) (lf 6510338137)) (lf 3359055)) (node (node (lf 105014031999119) (lf 113263388508236) (lf 105014031999119) (lf 105014031999119)) (node (lf 11953940561512800755716) (lf 792714903646765076) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1958091) (lf 1044942872669454404) (lf 1958091) (lf 1958091)) (lf 3506559)))) (node (node (node (node (lf 548883) (lf 1080958476085460999) (lf 548883) (lf 548883)) (node (lf 123156108083344) (lf 835670) (lf 123156108083344) (lf 123156108083344)) (node (lf 5436416071) (lf 972858889278717972) (lf 5436416071) (lf 5436416071)) (lf 15906676941)) (node (node (lf 13624270987) (lf 11543085084) (lf 13624270987) (lf 13624270987)) (node (lf 12550758563) (lf 855766399216762902) (lf 12550758563) (lf 12550758563)) (node (lf 1071970524325265550) (lf 7231844337501482516506) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 16980345020)) (node (node (lf 810731505810817156) (lf 1008893186406088734) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 97318524526761) (lf 8560081960708442816524) (lf 97318524526761) (lf 97318524526761)) (node (lf 68725718605901) (lf 846764697184600096) (lf 68725718605901) (lf 68725718605901)) (lf 3440941)) (node (node (lf 33537319477261) (lf 98964502921268) (lf 33537319477261) (lf 33537319477261)) (node (lf 33539064504349) (lf 7010609502809062080526) (lf 33539064504349) (lf 33539064504349)) (node (lf 123709823844512) (lf 990888681219424304) (lf 123709823844512) (lf 123709823844512)) (lf 3440987))) (node (node (node (lf 303109) (lf 704517) (lf 303109) (lf 303109)) (node (lf 125906229502117) (lf 131956697071716) (lf 125906229502117) (lf 125906229502117)) (node (lf 1663051) (lf 7010483406417541988374) (lf 1663051) (lf 1663051)) (lf 16175194319)) (node (node (lf 43432789811215) (lf 981896874993221660) (lf 43432789811215) (lf 43432789811215)) (node (lf 103915460059277) (lf 666609716033650700) (lf 103915460059277) (lf 103915460059277)) (node (lf 14832836757) (lf 828747000140202010) (lf 14832836757) (lf 14832836757)) (lf 3383707)) (node (node (lf 5972893719) (lf 138550008840236) (lf 5972893719) (lf 5972893719)) (node (lf 1482805) (lf 8117450174931155845132) (lf 1482805) (lf 1482805)) (node (lf 1135030266232520908) (lf 1044923081460154400) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 3227961)) (node (node (lf 52229017165851) (lf 1032246) (lf 52229017165851) (lf 52229017165851)) (node (lf 138551150198956) (lf 6936651393026784149524) (lf 138551150198956) (lf 138551150198956)) (node (lf 57731273252903) (lf 8117459206319666413624) (lf 57731273252903) (lf 57731273252903)) (lf 3506535))) (node (node (node (lf 204807) (lf 16107217008) (lf 204807) (lf 204807)) (node (lf 2751782949) (lf 1008919572671807566) (lf 2751782949) (lf 2751782949)) (node (lf 51132727140421) (lf 828744800177422358) (lf 51132727140421) (lf 51132727140421)) (lf 1085498367919587504)) (node (node (lf 1140973581) (lf 138546921832476) (lf 1140973581) (lf 1140973581)) (node (lf 1433647) (lf 5903651734897633214476) (lf 1433647) (lf 1433647)) (node (lf 12617996333166656897046) (lf 990876586725834778) (lf 12617996333166656897046) (lf 12617996333166656897046)) (lf 3326223)) (node (node (lf 7969822190145161576596) (lf 119858445107246) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 34638441930791) (lf 666610816484802574) (lf 34638441930791) (lf 34638441930791)) (node (lf 69825364451359) (lf 6936768496512700645414) (lf 69825364451359) (lf 69825364451359)) (lf 3260741)) (node (node (lf 52231030431759) (lf 12483084346) (lf 52231030431759) (lf 52231030431759)) (node (lf 105015844126878) (lf 7010483405318030360596) (lf 105015844126878) (lf 105015844126878)) (node (lf 893003) (lf 972880879913992252) (lf 893003) (lf 893003)) (lf 3375485))) (node (node (node (lf 1384593) (lf 113258758062158) (lf 1384593) (lf 1384593)) (node (lf 12416589993) (lf 123153758814294) (lf 12416589993) (lf 12416589993)) (node (lf 990904631520952460) (lf 8117450180428713984022) (lf 990904631520952460) (lf 990904631520952460)) (lf 1777849)) (node (node (lf 1204243) (lf 119857371365406) (lf 1204243) (lf 1204243)) (node (lf 96218744414351) (lf 720652911562194956) (lf 96218744414351) (lf 96218744414351)) (node (lf 52233044189211) (lf 6936768493214165762080) (lf 52233044189211) (lf 52233044189211)) (lf 3490079)) (node (node (lf 981886983952621714) (lf 1080959575597563950) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 101716906541208) (lf 6936696425724523053070) (lf 101716906541208) (lf 101716906541208)) (node (lf 6510338081) (lf 8117396151526836600880) (lf 6510338081) (lf 6510338081)) (lf 3490127)) (node (node (lf 855771900802154638) (lf 125358016593996) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 15369576645) (lf 6936804515414115024916) (lf 15369576645) (lf 15369576645)) (node (lf 1941613) (lf 108857960038470) (lf 1941613) (lf 1941613)) (lf 86863432089605)))) (node (node (node (node (lf 1204357) (lf 1008901983103090734) (lf 1204357) (lf 1204357)) (node (lf 11476967587) (lf 123159932829786) (lf 11476967587) (lf 11476967587)) (node (lf 5973286981) (lf 972858889681436692) (lf 5973286981) (lf 5973286981)) (lf 15906480301)) (node (node (lf 24740957921293) (lf 12482723868) (lf 24740957921293) (lf 24740957921293)) (node (lf 26941055082509) (lf 6789041407241773760524) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750412365) (lf 720660609083113498) (lf 53331750412365) (lf 53331750412365)) (lf 14093884496544365527102)) (node (node (lf 84023517438318590189256710) (lf 11543167020) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 132503030849681) (lf 828739303558807564) (lf 132503030849681) (lf 132503030849681)) (node (lf 53332555702301) (lf 7969849211738563002400) (lf 53332555702301) (lf 53332555702301)) (lf 3408175)) (node (node (lf 51129237020685) (lf 1008905281033994292) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723570860061) (lf 7969849201842958352398) (lf 68723570860061) (lf 68723570860061)) (node (lf 57731139018789) (lf 990888681353740336) (lf 57731139018789) (lf 57731139018789)) (lf 3318163))) (node (node (node (lf 1351813) (lf 14630821978) (lf 1351813) (lf 1351813)) (node (lf 8412526040113556504708) (lf 16912449638) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 6107521035) (lf 8117288050842128351254) (lf 6107521035) (lf 6107521035)) (lf 7584210993)) (node (node (lf 81605370651179753903570950) (lf 981897974504865820) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 103915728511117) (lf 5682272791614206427148) (lf 103915728511117) (lf 103915728511117)) (node (lf 14765719700) (lf 7969840201240773361690) (lf 14765719700) (lf 14765719700)) (lf 3260681)) (node (node (lf 3825475609) (lf 94566456410156) (lf 3825475609) (lf 3825475609)) (node (lf 31339638464533) (lf 990868890010124300) (lf 31339638464533) (lf 31339638464533)) (node (lf 53332690034719) (lf 1044923081460269088) (lf 53332690034719) (lf 53332690034719)) (lf 3359035)) (node (node (lf 34636831121423) (lf 123151745466422) (lf 34636831121423) (lf 34636831121423)) (node (lf 34638576148511) (lf 675621314274443284) (lf 34638576148511) (lf 34638576148511)) (node (lf 1908841) (lf 990893079400251448) (lf 1908841) (lf 1908841)) (lf 3539307))) (node (node (node (lf 335889) (lf 16912523388) (lf 335889) (lf 335889)) (node (lf 3288670245) (lf 9298140911126400680014) (lf 3288670245) (lf 3288670245)) (node (lf 100344827939109294114947140) (lf 7010609507207108591638) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 958563)) (node (node (lf 2214731789) (lf 95668115193886) (lf 2214731789) (lf 2214731789)) (node (lf 25841409253391) (lf 7010456379322219577356) (lf 25841409253391) (lf 25841409253391)) (node (lf 1549291054346977352) (lf 6936714450018637217824) (lf 1549291054346977352) (lf 1549291054346977352)) (lf 3293461)) (node (node (lf 50031738724379) (lf 131953073193006) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638307581975) (lf 6936651389728249266190) (lf 34638307581975) (lf 34638307581975)) (node (lf 69825364353055) (lf 7010609516003201613862) (lf 69825364353055) (lf 69825364353055)) (lf 3227975)) (node (node (lf 88521357615247) (lf 927843786276061242) (lf 88521357615247) (lf 88521357615247)) (node (lf 13356277955) (lf 720657310548230164) (lf 13356277955) (lf 13356277955)) (node (lf 909355) (lf 972881979022901310) (lf 909355) (lf 909355)) (lf 3473789))) (node (node (node (lf 1646761) (lf 123154362794070) (lf 1646761) (lf 1646761)) (node (lf 1400875) (lf 8855446081551400173658) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 990874387568263190) (lf 1695823) (lf 1695823)) (lf 1040507)) (node (node (lf 5570224147) (lf 131951999451166) (lf 5570224147) (lf 5570224147)) (node (lf 131404458745999) (lf 6789140486433576091660) (lf 131404458745999) (lf 131404458745999)) (node (lf 104576584816600607743361050) (lf 8117360113933724549152) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3277089)) (node (node (lf 18143888236557) (lf 837768495193604148) (lf 18143888236557) (lf 18143888236557)) (node (lf 94905178124558541550600218) (lf 8117288046444081840142) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332555735073) (lf 846773492338098224) (lf 53332555735073) (lf 53332555735073)) (lf 3293521)) (node (node (lf 18144022470673) (lf 13691240524) (lf 18144022470673) (lf 18144022470673)) (node (lf 47834057990211) (lf 828743701605318676) (lf 47834057990211) (lf 47834057990211)) (node (lf 7584194605) (lf 1044943972181196870) (lf 7584194605) (lf 7584194605)) (lf 1105948))))) (node (node (node (node (node (lf 90119) (lf 1134993976576671774) (lf 90119) (lf 90119)) (node (lf 10625756950164750401552) (lf 13825261646) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 927851487757353094) (lf 846758100114833428) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 8389500973) (lf 990910671586295896) (lf 8389500973) (lf 8389500973))) (node (node (lf 1812062219) (lf 131949851967493) (lf 1812062219) (lf 1812062219)) (node (lf 3959775243) (lf 1135026961321525338) (lf 3959775243) (lf 3959775243)) (node (lf 100949364644900102929465414) (lf 8560280124589605617686) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 8389566525)) (node (node (lf 1220629) (lf 8265069173412979130398) (lf 1220629) (lf 1220629)) (node (lf 8781505959783715618958) (lf 747674510265991180) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 120960977551514) (lf 8117396142730743578656) (lf 120960977551514) (lf 120960977551514)) (lf 3162407)) (node (node (lf 51129237069845) (lf 123157382692916) (lf 51129237069845) (lf 51129237069845)) (node (lf 104466222637226) (lf 792711605111881742) (lf 104466222637226) (lf 104466222637226)) (node (lf 6510223393) (lf 855780691592855600) (lf 6510223393) (lf 6510223393)) (lf 3211609))) (node (node (node (lf 1597579) (lf 12483338298) (lf 1597579) (lf 1597579)) (node (lf 88253503491431971867082756) (lf 14630764634) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13490512069) (lf 7010456384819777716246) (lf 13490512069) (lf 13490512069)) (lf 7584210991)) (node (node (lf 112711552835723) (lf 14630469660) (lf 112711552835723) (lf 112711552835723)) (node (lf 90673421238057828838834188) (lf 5682263784414951669772) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 62128917192781) (lf 792718202181648410) (lf 62128917192781) (lf 62128917192781)) (lf 211114689265776)) (node (node (lf 83573018345606) (lf 113261241024556) (lf 83573018345606) (lf 83573018345606)) (node (lf 8855234388183685070992) (lf 8117414146134136815628) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 139103322218715) (lf 7969876233336327274528) (lf 139103322218715) (lf 139103322218715)) (lf 3244337)) (node (node (lf 85837127663781805736280076) (lf 13825065014) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11658617006051033448476) (lf 78071634460686) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 130307766132933) (lf 8117414170323392626744) (lf 130307766132933) (lf 130307766132933)) (lf 3424613))) (node (node (node (lf 581639) (lf 15301640197) (lf 581639) (lf 581639)) (node (lf 88859811084653856798556166) (lf 8265123241897275113548) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13893198019) (lf 8117315072439892623382) (lf 13893198019) (lf 13893198019)) (lf 62129454063665)) (node (node (lf 113811198828687) (lf 8456421404) (lf 113811198828687) (lf 113811198828687)) (node (lf 130304812884109) (lf 6789077436038792790028) (lf 130304812884109) (lf 130304812884109)) (node (lf 52232775721031) (lf 7969849208440028119066) (lf 52232775721031) (lf 52232775721031)) (lf 3260685)) (node (node (lf 12416393367) (lf 1008901980485500974) (lf 12416393367) (lf 12416393367)) (node (lf 101716973625493) (lf 8560262104693537964044) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332689936415) (lf 8117396144929766834212) (lf 53332689936415) (lf 53332689936415)) (lf 3522875)) (node (node (lf 52228882915351) (lf 123153758814262) (lf 52228882915351) (lf 52228882915351)) (node (lf 34638307647519) (lf 7010456383720266088468) (lf 34638307647519) (lf 34638307647519)) (node (lf 16175145189) (lf 891816085681651772) (lf 16175145189) (lf 16175145189)) (lf 3391859))) (node (node (node (lf 1187975) (lf 1032199) (lf 1187975) (lf 1187975)) (node (lf 11342766245) (lf 1008926169741606998) (lf 11342766245) (lf 11342766245)) (node (lf 112713566560397) (lf 8117414151631694954518) (lf 112713566560397) (lf 112713566560397)) (lf 679987)) (node (node (lf 5436219409) (lf 102265185058846) (lf 5436219409) (lf 5436219409)) (node (lf 105015240155307) (lf 6051252709085342334988) (lf 105015240155307) (lf 105015240155307)) (node (lf 15101272265) (lf 6789149504627947126816) (lf 15101272265) (lf 15101272265)) (lf 3277079)) (node (node (lf 102815008776331) (lf 8265123225404600696878) (lf 102815008776331) (lf 102815008776331)) (node (lf 31339772813337) (lf 675618015739559950) (lf 31339772813337) (lf 31339772813337)) (node (lf 53332690051153) (lf 8117423167627042734118) (lf 53332690051153) (lf 53332690051153)) (lf 3457357)) (node (node (lf 87421577519247) (lf 1026922978078392378) (lf 87421577519247) (lf 87421577519247)) (node (lf 11953832472922519257092) (lf 7010510426915794632724) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1958125) (lf 1044939574134685758) (lf 1958125) (lf 1958125)) (lf 3408255)))) (node (node (node (node (lf 286731) (lf 11543814188) (lf 286731) (lf 286731)) (node (lf 1008894837821472912) (lf 14630469718) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 113263053914246) (lf 855765299369590804) (lf 113263053914246) (lf 113263053914246)) (lf 16175177933)) (node (node (lf 13624254603) (lf 981871586225405980) (lf 13624254603) (lf 13624254603)) (node (lf 11745452195) (lf 1080987064327864416) (lf 11745452195) (lf 11745452195)) (node (lf 131405532684431) (lf 6789122479731647971354) (lf 131405532684431) (lf 131405532684431)) (lf 139104127525053)) (node (node (lf 99516071190675) (lf 86869875015710) (lf 99516071190675) (lf 99516071190675)) (node (lf 11215841098488869093392) (lf 7969786150348663422988) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 53332555817037) (lf 846764696245076000) (lf 53332555817037) (lf 53332555817037)) (lf 3326247)) (node (node (lf 18143888187405) (lf 12080627764) (lf 18143888187405) (lf 18143888187405)) (node (lf 104466155389082) (lf 7305739393590442262542) (lf 104466155389082) (lf 104466155389082)) (node (lf 123709823844512) (lf 8117450194722365145136) (lf 123709823844512) (lf 123709823844512)) (lf 3342681))) (node (node (node (lf 7158066364012550996100) (lf 13690830855) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125905692565667) (lf 138553498501216) (lf 125905692565667) (lf 125905692565667)) (node (lf 15638012101) (lf 6493974572352735019030) (lf 15638012101) (lf 15638012101)) (lf 8523735119)) (node (node (lf 918828891447050372) (lf 16107044892) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 97318390292621) (lf 6789068428839538032652) (lf 97318390292621) (lf 97318390292621)) (node (lf 101553901350691461164236816) (lf 6936804518712649908250) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 3416479)) (node (node (lf 1677910037) (lf 125355869110316) (lf 1677910037) (lf 1677910037)) (node (lf 3691421747) (lf 8117423153333391573004) (lf 3691421747) (lf 3691421747)) (node (lf 16980386013) (lf 972865486348484640) (lf 16980386013) (lf 16980386013)) (lf 3522871)) (node (node (lf 18144022454295) (lf 835638) (lf 18144022454295) (lf 18144022454295)) (node (lf 139100905971885) (lf 6124994653782087483412) (lf 139100905971885) (lf 139100905971885)) (node (lf 129757943210148) (lf 8117423177522647384120) (lf 129757943210148) (lf 129757943210148)) (lf 3408231))) (node (node (node (lf 1630343) (lf 835591) (lf 1630343) (lf 1630343)) (node (lf 95668787273862) (lf 8855446073854818779212) (lf 95668787273862) (lf 95668787273862)) (node (lf 14698504331) (lf 8117360108436166410262) (lf 14698504331) (lf 14698504331)) (lf 132507057856689)) (node (node (lf 7600842271574581174406) (lf 1080987063388209180) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 8707709976289488486540) (lf 7969669056758351577100) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 47834326425623) (lf 84668704227354) (lf 47834326425623) (lf 47834326425623)) (lf 3244303)) (node (node (lf 14563877013) (lf 112161863598126) (lf 14563877013) (lf 14563877013)) (node (lf 101167217803412) (lf 6789068429939049660430) (lf 101167217803412) (lf 101167217803412)) (node (lf 52232909938719) (lf 8117450188125295378468) (lf 52232909938719) (lf 52232909938719)) (lf 3178821)) (node (node (lf 34636696838159) (lf 119859250413626) (lf 34636696838159) (lf 34636696838159)) (node (lf 105015911243935) (lf 6493974571253223391252) (lf 105015911243935) (lf 105015911243935)) (node (lf 16175145129) (lf 103360401899580) (lf 16175145129) (lf 16175145129)) (lf 3449251))) (node (node (node (lf 1187973) (lf 1026932871938015239) (lf 1187973) (lf 1187973)) (node (lf 11879653541) (lf 1026943867054456918) (lf 11879653541) (lf 11879653541)) (node (lf 130305886822541) (lf 7969849206241004863510) (lf 130305886822541) (lf 130305886822541)) (lf 7852564533)) (node (node (lf 10805715085) (lf 112160789856286) (lf 10805715085) (lf 10805715085)) (node (lf 105015240155279) (lf 7010483400919983849484) (lf 105015240155279) (lf 105015240155279)) (node (lf 15101272265) (lf 747685505382268960) (lf 15101272265) (lf 15101272265)) (lf 3490077)) (node (node (lf 120409073868939) (lf 1008901980888498222) (lf 120409073868939) (lf 120409073868939)) (node (lf 1405154423310975000) (lf 693632413309550606) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 53332690018337) (lf 972868785286086694) (lf 53332690018337) (lf 53332690018337)) (lf 3408207)) (node (node (lf 720663361889681550) (lf 13690912844) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 13758931139) (lf 8117360107336654782484) (lf 13758931139) (lf 13758931139)) (node (lf 1958059) (lf 972885277960503364) (lf 1958059) (lf 1958059)) (lf 3539327)))) (node (node (node (node (lf 548899) (lf 1135001672419213319) (lf 548899) (lf 548899)) (node (lf 1335331) (lf 16107044950) (lf 1335331) (lf 1335331)) (node (lf 5973286983) (lf 990873288056635412) (lf 5973286983) (lf 5973286983)) (lf 15906676909)) (node (node (lf 11476885643) (lf 11677319196) (lf 11476885643) (lf 11476885643)) (node (lf 12550758539) (lf 120952923603036) (lf 12550758539) (lf 12550758539)) (node (lf 130855776895118) (lf 720660608143589402) (lf 130855776895118) (lf 130855776895118)) (lf 139104060407996)) (node (node (lf 1237015) (lf 1080950780444147742) (lf 1237015) (lf 1237015)) (node (lf 97318524526737) (lf 828739302619283468) (lf 97318524526737) (lf 97318524526737)) (node (lf 51133398229021) (lf 7231979448788838760480) (lf 51133398229021) (lf 51133398229021)) (lf 3457325)) (node (node (lf 51129505521677) (lf 8265123228703135580212) (lf 51129505521677) (lf 51129505521677)) (node (lf 68723570860085) (lf 846754800640425998) (lf 68723570860085) (lf 68723570860085)) (node (lf 827491) (lf 96763332132912) (lf 827491) (lf 827491)) (lf 3473755))) (node (node (node (lf 565253) (lf 1089622) (lf 565253) (lf 565253)) (node (lf 6641602578041397330052) (lf 138553766936676) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5302231115) (lf 7231844335302459260950) (lf 5302231115) (lf 5302231115)) (lf 16175194287)) (node (node (lf 43433863553039) (lf 1008918473160097820) (lf 43433863553039) (lf 43433863553039)) (node (lf 103915728511141) (lf 7969660049559096819724) (lf 103915728511141) (lf 103915728511141)) (node (lf 14564237461) (lf 7010609509406131847194) (lf 14564237461) (lf 14564237461)) (lf 3178761)) (node (node (lf 2214797333) (lf 11543756844) (lf 2214797333) (lf 2214797333)) (node (lf 29140480991253) (lf 882782499087351820) (lf 29140480991253) (lf 29140480991253)) (node (lf 53332690034775) (lf 8117540257918819696672) (lf 53332690034775) (lf 53332690034775)) (lf 3277113)) (node (node (lf 18144022421519) (lf 927853678659469366) (lf 18144022421519) (lf 18144022421519)) (node (lf 138551150149804) (lf 7010438369321756573716) (lf 138551150149804) (lf 138551150149804)) (node (lf 13208364209916567371846) (lf 891813887597920312) (lf 13208364209916567371846) (lf 13208364209916567371846)) (lf 3309929))) (node (node (node (lf 335879) (lf 16107044871) (lf 335879) (lf 335879)) (node (lf 3288670247) (lf 1135020364117229646) (lf 3288670247) (lf 3288670247)) (node (lf 44535388872717) (lf 7969822184643240591382) (lf 44535388872717) (lf 44535388872717)) (lf 132507124990128)) (node (node (lf 2214731791) (lf 6862963501421172195358) (lf 2214731791) (lf 2214731791)) (node (lf 34637904994343) (lf 6493947545257412608012) (lf 34637904994343) (lf 34637904994343)) (node (lf 12617996332616565440534) (lf 6125057710773940551712) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 3178773)) (node (node (lf 1269787) (lf 123156980039726) (lf 1269787) (lf 1269787)) (node (lf 34638441930775) (lf 5682272792713718054926) (lf 34638441930775) (lf 34638441930775)) (node (lf 69825364418639) (lf 792724800190939174) (lf 69825364418639) (lf 69825364418639)) (lf 3342661)) (node (node (lf 86441664369572614550798358) (lf 131953878499386) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12819218590) (lf 720657309608706068) (lf 12819218590) (lf 12819218590)) (node (lf 892971) (lf 990895278423507004) (lf 892971) (lf 892971)) (lf 3391869))) (node (node (node (lf 1646737) (lf 1008919575289135182) (lf 1646737) (lf 1646737)) (node (lf 15637815465) (lf 131949851967574) (lf 15637815465) (lf 15637815465)) (node (lf 1062962225558880396) (lf 882787996645490710) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 15638143161)) (node (node (lf 1543675923) (lf 123155906297886) (lf 1543675923) (lf 1543675923)) (node (lf 105015105904783) (lf 7969714092754625363980) (lf 105015105904783) (lf 105015105904783)) (node (lf 104576584825608357357961290) (lf 7010555469509138186272) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3522847)) (node (node (lf 981886983952621706) (lf 1080959576537169966) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1531963) (lf 7010483402019495477262) (lf 1531963) (lf 1531963)) (node (lf 53332555800657) (lf 7010609521500759752752) (lf 53332555800657) (lf 53332555800657)) (lf 3211601)) (node (node (lf 855771350710796430) (lf 13691043916) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 15369609413) (lf 7010591491709087449108) (lf 15369609413) (lf 15369609413)) (node (lf 7584194661) (lf 8117540278809540624454) (lf 7584194661) (lf 7584194661)) (lf 229381)))) (node (node (node (node (lf 1138823) (lf 12080021509) (lf 1138823) (lf 1138823)) (node (lf 11476983971) (lf 125358956118106) (lf 11476983971) (lf 11476983971)) (node (lf 7047028805) (lf 990873288190951444) (lf 7047028805) (lf 7047028805)) (lf 1957999)) (node (node (lf 42334217805837) (lf 102263037575196) (lf 42334217805837) (lf 42334217805837)) (node (lf 33538393350157) (lf 639588118269378572) (lf 33538393350157) (lf 33538393350157)) (node (lf 62127843434573) (lf 6936714446720102334490) (lf 62127843434573) (lf 62127843434573)) (lf 8523849841)) (node (node (lf 84023517546404981246148614) (lf 1008900880973873196) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 132503030833321) (lf 7010609501709550452748) (lf 132503030833321) (lf 132503030833321)) (node (lf 68725987057693) (lf 8117423164328507850784) (lf 68725987057693) (lf 68725987057693)) (lf 3457327)) (node (node (lf 51131384569877) (lf 1135006070600597556) (lf 51131384569877) (lf 51131384569877)) (node (lf 33538661785629) (lf 855762000834707470) (lf 33538661785629) (lf 33538661785629)) (node (lf 107598678076773038304280644) (lf 1044931877553291312) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3342687))) (node (node (node (lf 1613957) (lf 14630469639) (lf 1613957) (lf 1613957)) (node (lf 8412526040113757855876) (lf 1032294) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 13893214411) (lf 720658410059857942) (lf 13893214411) (lf 13893214411)) (lf 62129722695761)) (node (node (lf 81605370723237347941498886) (lf 113256543404060) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 130304812916909) (lf 5903633720499123699724) (lf 130304812916909) (lf 130304812916909)) (node (lf 14497120404) (lf 8117414153830718210074) (lf 14497120404) (lf 14497120404)) (lf 3293449)) (node (node (lf 5972959257) (lf 981879285223211052) (lf 5972959257) (lf 5972959257)) (node (lf 33538661720085) (lf 76972122832908) (lf 33538661720085) (lf 33538661720085)) (node (lf 53332690001999) (lf 6936768495413189017636) (lf 53332690001999) (lf 53332690001999)) (lf 3391803)) (node (node (lf 52229017165839) (lf 1008926169741606966) (lf 52229017165839) (lf 52229017165839)) (node (lf 69823216705591) (lf 5903651739295679725588) (lf 69823216705591) (lf 69823216705591)) (node (lf 62129454243941) (lf 8117423179721670639676) (lf 62129454243941) (lf 62129454243941)) (lf 3285391))) (node (node (node (lf 598033) (lf 16912449543) (lf 598033) (lf 598033)) (node (lf 3825541157) (lf 981897976920883278) (lf 3825541157) (lf 3825541157)) (node (lf 100344827885064449117683724) (lf 7231970436092025864214) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 958547)) (node (node (lf 3288473613) (lf 98966650126366) (lf 3288473613) (lf 3288473613)) (node (lf 34637770743823) (lf 693631313797922828) (lf 34637770743823) (lf 34637770743823)) (node (lf 12691792317210438467608) (lf 7010501426313609642016) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3326229)) (node (node (lf 32437673615379) (lf 138550143057966) (lf 32437673615379) (lf 32437673615379)) (node (lf 11437260579666835947558) (lf 7010438366023221690382) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 105784551419033653416149022) (lf 846767994779959334) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3260743)) (node (node (lf 105014166282395) (lf 102263037804602) (lf 105014166282395) (lf 105014166282395)) (node (lf 13624713411) (lf 7010501419716539875348) (lf 13624713411) (lf 13624713411)) (node (lf 811083) (lf 990896377800818750) (lf 811083) (lf 811083)) (lf 3506557))) (node (node (node (lf 7379454317793767374980) (lf 1008926172224684122) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 3154485291) (lf 9298167939321234718810) (lf 3154485291) (lf 3154485291)) (node (lf 52232238784583) (lf 82469680971798) (lf 52232238784583) (lf 52232238784583)) (lf 1007707)) (node (node (lf 10134659219) (lf 138549069316126) (lf 10134659219) (lf 10134659219)) (node (lf 7010555477762724118670) (lf 7969732107153134878732) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 104576584825607806998102042) (lf 792721501656055840) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3195173)) (node (node (lf 33537319477275) (lf 112162266251316) (lf 33537319477275) (lf 33537319477275)) (node (lf 94905178115550791936065562) (lf 720654012013346830) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6510321697) (lf 7969840213335401267248) (lf 6510321697) (lf 6510321697)) (lf 3424599)) (node (node (lf 53328528793629) (lf 13825130574) (lf 53328528793629) (lf 53328528793629)) (node (lf 56630687948871) (lf 7010609506107596963860) (lf 56630687948871) (lf 56630687948871)) (node (lf 8389501029) (lf 990910671452045392) (lf 8389501029) (lf 8389501029)) (lf 131948911755271))))) (node (node (node (node (node (lf 286727) (lf 86870345105438) (lf 286727) (lf 286727)) (node (lf 123705863954585) (lf 131955220676686) (lf 123705863954585) (lf 123705863954585)) (node (lf 927851487757353094) (lf 855765298430066708) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 7315497005) (lf 1044956066809102428) (lf 7315497005) (lf 7315497005))) (node (node (lf 9597722763) (lf 131950456062064) (lf 9597722763) (lf 9597722763)) (node (lf 11745468587) (lf 1026943867188707424) (lf 11745468587) (lf 11745468587)) (node (lf 100949364644900102929465358) (lf 1044917583902130198) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 8389500989)) (node (node (lf 83417800140907063963435012) (lf 927828393113272350) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8781505959233624260750) (lf 6936768482219049484300) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 120960977551514) (lf 828750298675085344) (lf 120960977551514) (lf 120960977551514)) (lf 3227943)) (node (node (lf 33537051025421) (lf 12080431156) (lf 33537051025421) (lf 33537051025421)) (node (lf 104466222637210) (lf 7969786151448175050766) (lf 104466222637210) (lf 104466222637210)) (node (lf 123709890961569) (lf 7969849220534656024624) (lf 123709890961569) (lf 123709890961569)) (lf 3227993))) (node (node (node (lf 1335443) (lf 12483354682) (lf 1335443) (lf 1335443)) (node (lf 88255274378863047984037892) (lf 125359358771296) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14564270279) (lf 8117261029244364079126) (lf 14564270279) (lf 14564270279)) (lf 8523735143)) (node (node (lf 112711552868493) (lf 15033171996) (lf 112711552868493) (lf 112711552868493)) (node (lf 90673421238059478307602444) (lf 5903624713299868942348) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 101553310987325458780586000) (lf 8117360110635189665818) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 211114689265760)) (node (node (lf 86871620378758) (lf 11543429164) (lf 86871620378758) (lf 86871620378758)) (node (lf 1080961229026328720) (lf 846753702068322316) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14832853197) (lf 8117450185926272122912) (lf 14832853197) (lf 14832853197)) (lf 3309873)) (node (node (lf 85837127663780156267462668) (lf 704566) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 103916399665325) (lf 972855591146553358) (lf 103916399665325) (lf 103916399665325)) (node (lf 130307766132901) (lf 846777891324133432) (lf 130307766132901) (lf 130307766132901)) (lf 3457381))) (node (node (node (lf 1171591) (lf 15301910628) (lf 1171591) (lf 1171591)) (node (lf 88859811120685952419553286) (lf 8855419052257054507084) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14698537163) (lf 747680007824130070) (lf 14698537163) (lf 14698537163)) (lf 7583965233)) (node (node (lf 6420178585566483398790) (lf 1008926169741606940) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 6936768500368374268044) (lf 6936651388628737638412) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 52232775720983) (lf 8117423161029972967450) (lf 52232775720983) (lf 52232775720983)) (lf 3293453)) (node (node (lf 14563877015) (lf 102266258800686) (lf 14563877015) (lf 14563877015)) (node (lf 103915996881045) (lf 990868890144440332) (lf 103915996881045) (lf 103915996881045)) (node (lf 69825498701855) (lf 7010609514903689986084) (lf 69825498701855) (lf 69825498701855)) (lf 3309885)) (node (node (lf 34636696870927) (lf 112162668904506) (lf 34636696870927) (lf 34636696870927)) (node (lf 69823216672815) (lf 693635711844433940) (lf 69823216672815) (lf 69823216672815)) (node (lf 132506789388489) (lf 7969885255928744820796) (lf 132506789388489) (lf 132506789388489)) (lf 3424627))) (node (node (node (lf 1253511) (lf 1106046) (lf 1253511) (lf 1253511)) (node (lf 11879653543) (lf 1080983764853276758) (lf 11879653543) (lf 11879653543)) (node (lf 121509793849485) (lf 846759199626461206) (lf 121509793849485) (lf 121509793849485)) (lf 13651140117477859147826)) (node (node (lf 9731956877) (lf 8264979101420431556638) (lf 9731956877) (lf 9731956877)) (node (lf 97318524510351) (lf 6493974566855176880140) (lf 97318524510351) (lf 97318524510351)) (node (lf 1843417) (lf 7010510433512864399392) (lf 1843417) (lf 1843417)) (lf 3293463)) (node (node (lf 120407194820747) (lf 9298140893534214635566) (lf 120407194820747) (lf 120407194820747)) (node (lf 11511025036863824265240) (lf 5903651735997144842254) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 6510338141) (lf 855775194974240806) (lf 6510338141) (lf 6510338141)) (lf 3490125)) (node (node (lf 105014032031895) (lf 1080966173606936634) (lf 105014032031895) (lf 105014032031895)) (node (lf 97926681079912863791333380) (lf 6936768486617095995412) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1941707) (lf 891820483728162884) (lf 1941707) (lf 1941707)) (lf 3441023)))) (node (node (node (node (lf 548875) (lf 11543085063) (lf 548875) (lf 548875)) (node (lf 123156108132504) (lf 15033172054) (lf 123156108132504) (lf 123156108132504)) (node (lf 1646665) (lf 8117450179329202356244) (lf 1646665) (lf 1646665)) (lf 16175177901)) (node (node (lf 10403045515) (lf 86869874556956) (lf 10403045515) (lf 10403045515)) (node (lf 12550791339) (lf 125352782119012) (lf 12550791339) (lf 12550791339)) (node (lf 130855776895174) (lf 6936696432321592819738) (lf 130855776895174) (lf 130855776895174)) (lf 16980476124)) (node (node (lf 12147925139) (lf 8265123216608507674654) (lf 12147925139) (lf 12147925139)) (node (lf 91882494582086001678942224) (lf 8117360102938608271372) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 68725987057755) (lf 7969840204539308245024) (lf 68725987057755) (lf 68725987057755)) (lf 3375405)) (node (node (lf 33537319477269) (lf 981883680853770292) (lf 33537319477269) (lf 33537319477269)) (node (lf 1548349) (lf 828740402130911246) (lf 1548349) (lf 1548349)) (node (lf 15101296800) (lf 891809489551409200) (lf 15101296800) (lf 15101296800)) (lf 3359067))) (node (node (node (lf 106501) (lf 13825064965) (lf 106501) (lf 106501)) (node (lf 125906229436579) (lf 15033417824) (lf 125906229436579) (lf 125906229436579)) (node (lf 15638143177) (lf 6789122477532624715798) (lf 15638143177) (lf 15638143177)) (lf 8523735087)) (node (node (lf 918828891648401540) (lf 16912449564) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 103915460059301) (lf 6936642381429482881036) (lf 103915460059301) (lf 103915460059301)) (node (lf 6107619411) (lf 828746999200677914) (lf 6107619411) (lf 6107619411)) (lf 3514795)) (node (node (lf 2214797335) (lf 11543560236) (lf 2214797335) (lf 2214797335)) (node (lf 3959857203) (lf 855760901323079692) (lf 3959857203) (lf 3959857203)) (node (lf 139103322218701) (lf 990879885126402080) (lf 139103322218701) (lf 139103322218701)) (lf 3178809)) (node (node (lf 18144022454287) (lf 16107044918) (lf 18144022454287) (lf 18144022454287)) (node (lf 103916332548268) (lf 6493929535256949604372) (lf 103916332548268) (lf 103916332548268)) (node (lf 127558718357668) (lf 855785090578890808) (lf 127558718357668) (lf 127558718357668)) (lf 3424615))) (node (node (node (lf 57349) (lf 1106022) (lf 57349) (lf 57349)) (node (lf 95668720124038) (lf 9298167931624653324364) (lf 95668720124038) (lf 95668720124038)) (node (lf 8043708269824413548682) (lf 792716004097916950) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 132507124990184)) (node (node (lf 7600842271574514024582) (lf 1135030259721961500) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 8707709974640019669132) (lf 8117243009348296425484) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 52232641372183) (lf 1044919782925271066) (lf 52232641372183) (lf 52232641372183)) (lf 3260687)) (node (node (lf 12416458905) (lf 113261375242286) (lf 12416458905) (lf 12416458905)) (node (lf 103366241058964) (lf 666610815545278478) (lf 103366241058964) (lf 103366241058964)) (node (lf 69825364451407) (lf 990882084149657636) (lf 69825364451407) (lf 69825364451407)) (lf 3195205)) (node (node (lf 52228882882575) (lf 123157785346106) (lf 52228882882575) (lf 52228882882575)) (node (lf 12819316910) (lf 6789122476433113088020) (lf 12819316910) (lf 12819316910)) (node (lf 1080992018976014504) (lf 1044938474622943292) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3187075))) (node (node (node (lf 1253509) (lf 1080976068271767559) (lf 1253509) (lf 1253509)) (node (lf 12416524453) (lf 123152148201558) (lf 12416524453) (lf 12416524453)) (node (lf 130306960629901) (lf 8117423158830949711894) (lf 130306960629901) (lf 130306960629901)) (lf 1908953)) (node (node (lf 11879456909) (lf 113260301500446) (lf 11879456909) (lf 11879456909)) (node (lf 131404458762415) (lf 7231844329804901122060) (lf 131404458762415) (lf 131404458762415)) (node (lf 15101272217) (lf 8560036935707285307424) (lf 15101272217) (lf 15101272217)) (lf 3522845)) (node (node (lf 837756402512576650) (lf 8855446057362144362542) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12416622761) (lf 8117261024846317568014) (lf 12416622761) (lf 12416622761)) (node (lf 6510338129) (lf 990883183795601446) (lf 6510338129) (lf 6510338129)) (lf 3440975)) (node (node (lf 855771900802187414) (lf 119860458373196) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 125907840311491) (lf 792714904586289172) (lf 125907840311491) (lf 125907840311491)) (node (lf 1663147) (lf 990899676470018116) (lf 1663147) (lf 1663147)) (lf 3309953)))) (node (node (node (node (lf 77978150488493595035746308) (lf 11677319173) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2617548835) (lf 16912449622) (lf 2617548835) (lf 2617548835)) (node (lf 7047028807) (lf 81370169344020) (lf 7047028807) (lf 7047028807)) (lf 16980484301)) (node (node (lf 13624369291) (lf 12080021532) (lf 13624369291) (lf 13624369291)) (node (lf 1417261) (lf 5534662810227242549260) (lf 1417261) (lf 1417261)) (node (lf 130855776862350) (lf 7969714100451206758426) (lf 130855776862350) (lf 130855776862350)) (lf 8523735103)) (node (node (lf 47832447049751) (lf 95669054717996) (lf 47832447049751) (lf 47832447049751)) (node (lf 132503030849709) (lf 7969822179145682452492) (lf 132503030849709) (lf 132503030849709)) (node (lf 68725718605853) (lf 7305766425083811184672) (lf 68725718605853) (lf 68725718605853)) (lf 3506477)) (node (node (lf 51131384602653) (lf 981883683269722164) (lf 51131384602653) (lf 51131384602653)) (node (lf 33539064438813) (lf 846754801579950094) (lf 33539064438813) (lf 33539064438813)) (node (lf 843875) (lf 8117540266714912718896) (lf 843875) (lf 843875)) (lf 3490139))) (node (node (node (lf 1155205) (lf 1106006) (lf 1155205) (lf 1155205)) (node (lf 8412490009117514285188) (lf 15301853284) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 6107537483) (lf 720658409120333846) (lf 6107537483) (lf 6107537483)) (lf 16040714415)) (node (node (lf 43433863667727) (lf 1135019264605519900) (lf 43433863667727) (lf 43433863667727)) (node (lf 97318390243469) (lf 8117234002149041668108) (lf 97318390243469) (lf 97318390243469)) (node (lf 14832672917) (lf 7231970438291049119770) (lf 14832672917) (lf 14832672917)) (lf 3211529)) (node (node (lf 3825410069) (lf 981879282807259180) (lf 3825410069) (lf 3825410069)) (node (lf 33538930286629) (lf 7969885229540465754124) (lf 33538930286629) (lf 33538930286629)) (node (lf 53332690034767) (lf 972865486751203360) (lf 53332690034767) (lf 53332690034767)) (lf 3309881)) (node (node (lf 34636831121431) (lf 113255469662262) (lf 34636831121431) (lf 34636831121431)) (node (lf 1564735) (lf 675621313334919188) (lf 1564735) (lf 1564735)) (node (lf 13208364209916567371814) (lf 101161378644024) (lf 13208364209916567371814) (lf 13208364209916567371814)) (lf 3359083))) (node (node (node (lf 598023) (lf 16107233392) (lf 598023) (lf 598023)) (node (lf 3825541159) (lf 113258154082382) (lf 3825541159) (lf 3825541159)) (node (lf 51132727140365) (lf 8117396137233185439766) (lf 51132727140365) (lf 51132727140365)) (lf 132507124957360)) (node (node (lf 3288473615) (lf 94568603549726) (lf 3288473615) (lf 3288473615)) (node (lf 26941189316623) (lf 6789095450437302304780) (lf 26941189316623) (lf 26941189316623)) (node (lf 1777753) (lf 6493992592248802672672) (lf 1777753) (lf 1777753)) (lf 3195157)) (node (node (lf 32437673631771) (lf 125356003328046) (lf 32437673631771) (lf 32437673631771)) (node (lf 31339772698647) (lf 5903633721598635327502) (lf 31339772698647) (lf 31339772698647)) (node (lf 52232641437727) (lf 828753596270444582) (lf 52232641437727) (lf 52232641437727)) (lf 3162439)) (node (node (lf 86441664369572614550798350) (lf 138550948364346) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 105015844126878) (lf 7969714097152671875092) (lf 105015844126878) (lf 105015844126878)) (node (lf 909411) (lf 1044938474623057980) (lf 909411) (lf 909411)) (lf 3416479))) (node (node (node (lf 1384601) (lf 119855693643862) (lf 1384601) (lf 1384601)) (node (lf 15637881001) (lf 138546921832534) (lf 15637881001) (lf 15637881001)) (node (lf 1062970472097464460) (lf 8117459187627968741398) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 15571026104)) (node (node (lf 1812111379) (lf 125354929586206) (lf 1812111379) (lf 1812111379)) (node (lf 105015105872015) (lf 8117288045344570212364) (lf 105015105872015) (lf 105015105872015)) (node (lf 104576584825608357357961242) (lf 792721500716531744) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3211553)) (node (node (lf 981886983751221386) (lf 12080037940) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 94905178124558541550665770) (lf 720654011073822734) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6510321753) (lf 7231970450385677025328) (lf 6510321753) (lf 6510321753)) (lf 3244369)) (node (node (lf 1318945) (lf 131955086458956) (lf 1318945) (lf 1318945)) (node (lf 8412634141899923931268) (lf 828743700665794580) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8389533805) (lf 972886377472131142) (lf 8389533805) (lf 8389533805)) (lf 1089564)))) (node (node (node (node (lf 1204359) (lf 12080685108) (lf 1204359) (lf 1204359)) (node (lf 93469629776035) (lf 14630568026) (lf 93469629776035) (lf 93469629776035)) (node (lf 5973352521) (lf 5903651740395191353366) (lf 5973352521) (lf 5973352521)) (lf 7584211047)) (node (node (lf 80999653353768227677749252) (lf 13690830876) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 90671650296583557193433100) (lf 7969633027961332547596) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 62127843434569) (lf 8117306067439661121562) (lf 62127843434569) (lf 62127843434569)) (lf 8523849825)) (node (node (lf 84023517546408279848181766) (lf 102266124582956) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 132503030833297) (lf 7305757406889440149516) (lf 132503030833297) (lf 132503030833297)) (node (lf 68725718491165) (lf 855771896439357472) (lf 68725718491165) (lf 68725718491165)) (lf 3522863)) (node (node (lf 51131384569869) (lf 12482723894) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723570810925) (lf 8117459183229922230286) (lf 68723570810925) (lf 68723570810925)) (node (lf 107598678076773038304280612) (lf 7010609525898806263864) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3514795))) (node (node (node (lf 122887) (lf 14630838362) (lf 122887) (lf 122887)) (node (lf 1368103) (lf 138554572243056) (lf 1368103) (lf 1368103)) (node (lf 13758980291) (lf 8117306065240637866006) (lf 13758980291) (lf 13758980291)) (lf 7584194609)) (node (node (lf 96217938927759) (lf 113258154016796) (lf 96217938927759) (lf 96217938927759)) (node (lf 130304007577741) (lf 6051207673089068548108) (lf 130304007577741) (lf 130304007577741)) (node (lf 14765555860) (lf 846761398649716762) (lf 14765555860) (lf 14765555860)) (lf 3326217)) (node (node (lf 5973155865) (lf 8855446056262632734764) (lf 5973155865) (lf 5973155865)) (node (lf 64324987297813) (lf 1044912086343876620) (lf 64324987297813) (lf 64324987297813)) (node (lf 69825498701911) (lf 8117360116132747804708) (lf 69825498701911) (lf 69825498701911)) (lf 3440955)) (node (node (lf 52231030448159) (lf 119855223881782) (lf 52231030448159) (lf 52231030448159)) (node (lf 34638576082975) (lf 6493947549655459119124) (lf 34638576082975) (lf 34638576082975)) (node (lf 57731273498665) (lf 855787289602146364) (lf 57731273498665) (lf 57731273498665)) (lf 3408241))) (node (node (node (lf 598041) (lf 16912539772) (lf 598041) (lf 598041)) (node (lf 7046766629) (lf 8855446074954330406990) (lf 7046766629) (lf 7046766629)) (node (lf 100344827939109294114947084) (lf 7305757412386998288406) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 958515)) (node (node (lf 5435957261) (lf 10603642910) (lf 5435957261) (lf 5435957261)) (node (lf 34637770711055) (lf 7969687071156861091852) (lf 34637770711055) (lf 34637770711055)) (node (lf 1549291054346977304) (lf 8117306070738196004896) (lf 1549291054346977304) (lf 1549291054346977304)) (lf 3162391)) (node (node (lf 50031738740763) (lf 11677974574) (lf 50031738740763) (lf 50031738740763)) (node (lf 11437260579666835947542) (lf 7305586271203111387150) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 105785658228184424395685918) (lf 846767995719483430) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3342663)) (node (node (lf 88521357582479) (lf 981886981804605498) (lf 88521357582479) (lf 88521357582479)) (node (lf 13624729795) (lf 738671708118220820) (lf 13624729795) (lf 13624729795)) (node (lf 811051) (lf 104459913527358) (lf 811051) (lf 811051)) (lf 3539325))) (node (node (node (lf 1138699) (lf 1008926172358901850) (lf 1138699) (lf 1138699)) (node (lf 3959791659) (lf 1008926171754922074) (lf 3959791659) (lf 3959791659)) (node (lf 44535523106831) (lf 8117540252421261557782) (lf 44535523106831) (lf 44535523106831)) (lf 1007675)) (node (node (lf 10403094675) (lf 10604232734) (lf 10403094675) (lf 10403094675)) (node (lf 8781505959783715651750) (lf 8117306059743079727116) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 121510733373595) (lf 8560081971703559094304) (lf 121510733373595) (lf 121510733373595)) (lf 3227941)) (node (node (lf 51129505521691) (lf 113261777895476) (lf 51129505521691) (lf 51129505521691)) (node (lf 94905178124557991190806554) (lf 747675609777618958) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6510288977) (lf 8117414165925346115632) (lf 6510288977) (lf 6510288977)) (lf 3473751)) (node (node (lf 10625473221738958618640) (lf 119860592590926) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 98530627489893313900199942) (lf 846758099175309332) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7315693645) (lf 118753564754000) (lf 7315693645) (lf 7315693645)) (lf 10603446277))))))
set_option maxRecDepth 524288 in
private def p25539 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8f211cc03b047108ee01d823a87ef00f41fb4f458cf23d12784c6091e113c3e3078f0e9ea303947324f4f818e0244049c0930be13d3651f895d061624ca7a5cd531ae20d5c6244f498c4e16da203c3df080d3d1e04980c88543180411182a09e8b19f433d8a849e870c7c78c4ee1804a11247704f41965a302c0c68d1c9e7f05441094efb89da3bea79ec179031a2b82277c4ef0b213cee319843d09293ce651d83fd142d3cde79b8191032a2ae279bcc1d031a2d1a79acaed17a6066c68e4f33973a377c23f8dd89e632dc45a9818115413cbe64c8c3b03822dea796c01d003e05c2795c8fd145a07f44574f298c663b42793c5970c5609042db4f23826e399239dc039007a3c8a359c6b30e753c9618486508e2b1f0438a4f2389ce1302790c6330ca13c7e01c803b069d3c7631984969c270a047094f1b855617c278cc6330ca93c5e257854b09ed1dc63e087709e2b3c4c5758181191d3c4e0bc818d15b13c4633f828107720dda787c03700760c5c14382ca8e271e943e687129e1b17b432a4f0b8e3a1d02778cef100c51ebe3d787cd0edd3c262e285aa9e0f1a7c42047a78f821e9a782c4e709793c0e1e4899e9d8f189c2da46b98f961ae403144ab89563b1c0314f0191b60f0447246fd80c61bf41124eff84ae399277ec7830dbf1f3c36f4efb89de01f277cc6f904053b560a78ed49def0f8c28584b88f8b1f5c3e2866690e713244394ec584023b143714ef58f0a1b5e3e886d69de7106c2714ef18d821ada777c0f502353bb677685350a6e14e452b4eed9dda29842a48a729ddb152c2a78a529dd729642aa8a649dd329ac29e8a5c9dcf14fc2a18a509dcb28bc50d854b141d3b8e0a381209dc3102424c4edf94860f044ae472b8f9a1caa76ec66d0f8f1f343e386668f0f1f2c3c346c98f9e1b22762c7cb0df1296e52d8ec514d1296e2a5855514b53b6e4eb83bd13613b663d887408eff13443bf85b48eeb1dd4360c7d10d813b5e0a88ed581e201f2769c5c50c9d3b462e5864e9d9f28dc34f8a268dfb1bf435b4ecd8e7a1ca2765c4e30d77018c35d87889d8f3b1c35c4ec98f0e3b1e3e587768f2f00fc017808101a602e411486cd0dff1f2c37f41758a9612bc27b87970f3e1d0c3f5837b0bb61a6a0b9c175004205ca713c62f1c4d3b162a78a549d870c5c760c63506053afe1bd8eb909f93af612d82249d770f6c25c4eb98e8a1d2c3cc477d8f9a1df23b9c79f0ee538e633f815b0a2a38e275bc74b0e891ec63e087b09d6b19fc19883bb06ed3ace71687d29d6312bc29a84f49d5f19fc0af853b09f11dae3f1876a9ce7165c7394ead81d60322755c11706c13aa61fe85b49d4f182c3484e298a36181c04e8e289d4b05fc0c88bc49d4710f42384ea18882149c2834e9d9d3a0e2a37dc6fb1d3f1aec0314e9d8bde141a399c7cb0e651e2e3c587378f361cda269c4af09a51ace359870e9d3718343274e998c6a19523dcc7b90bc51f5630784471d151ab635687d49d2f0a3c2f84e95818a1252749c3f508e11e3e3f1878e9d2318cc3274e8f822e31c2746c10102510c9e060832086470c9c03983229d1718cc2f84e898892111401645b98b2e16e273dc43d1cf51ede35987b70bc51abe35787969d0f1f5c3c84e85812e05ac225802c9d07110c21f802c9c5738ac3c84e81805205c273fc5bd0b6d39e673c87e68ecb1f043b24e7d8bf6127421a809d08bd39ee30d8ce28e3f031414783cd06051ac6358871e9cf31f343d74e7785020b8273ac27d06160b82739c3fd0b711dfe3d887c10efd399e34d8e6705c139c62f187950f821ee2713c67d05020f040ad8e270d3539be294868e9cdb14b43474e6b89ea117c3c787e30ec1367632386411b3939a63c787e30fa51c763e0871c9ccf1c743e087e88247033c066802100e2048a732c36b00c61cd435dc7bd0d75398e1ed84069cc300ec13282190471397e0788212815300dc15d80a88def1b5c3e886f69cbb18d405780a90c1a023414885f09c9f10a47274e5b843208da72cc26704ca0b22671c28b0be1335666a8cef04a6338a66ac25904be3352727c04b1c9d395e07f81129cab09841b34e5381fe052c0894e51888217c2000c25b001a000414c82251c8339041864e4f849600ac2044e4d829e082a725c04d085201f2699c6430c8e34ca724c2c11c85391e07f83450225391672180ab0c360b22721c0370151390639186fd8fa21bf271fc265009608641254e3d801e0014000806307fe1ad43abc7cf0ead38ee33c85d309f20de43c7865f0d661f4c34545d38cf21cec3a186b30d5e1f4c3cb84f709f219742e9868a9c4b19fc21b815b1c4a1acc39d878f1c730df433284fa9c4b1bac3b08e25034938de30886909c6b19ec1e4869a9c6738cc34587d30d661cec3e183770bbe199a719c5d10baa199c1bb87c70f9a1cfa718c5210b1b139c2c64e2f8a4238720b3c6370931058e0b18167005938b63f1873a9c571ab43f24e29893610d422f4e158c0e3852713ce1706f538962c2845e9c4707bc17681ec9c431b8c3e586cc83ab045c0ea4e1f87de00b270ec4470a01386e1198e1987ea16c270bc7e50e7b1f5c39e4e15813a0a92709c32f06ed3846198837c8fc31f8c3f04211813a0692107c20f00e20842707c3df0819383629485009c1714f421a83fd0909382603880770655) (q (ReplayFast.packedGroup 6 0x39c0645033888e142245ac5130a2e22d2818c41f0b02038c255502f8a96389a3cdc08501751dee3cd877aa05b03ac1768e129bd7106c211841f1bd540ae35b879b0b8540a62128e66a04f085c1125025872e225a811d02307220e4c4495023923e0e7444d502185da03ac190501f8742224a80ec2e91f75406e34f8a3e9f470e2c7d18386a0330a2c1c4501798662b2480ac0ed015d404e0a18126a02303a4066500f8dae1b82806c08902e1402e07380aea01318bc34d500783822dd2802c3a90d2217a41c547e3893638a43f1876b0ec1400e36286d8a00301c41944fff886e11827fec62f12dd3fee3c786ea9ff318647fbc3ab0d213fd63ba80a29fe70f0c4ea4ff18c321a42722c62f1c89167e111866d0b3d3fbe2f0837e9fdb16543e34feb872a1f327f4c28705993f9e14383029fcb0a1c2f84fe382be0df27f0c4390c6212227efc1fd11593f7674485f09fb71c947ecc73306d93f061cd815b1f813f3633586051f9925ce31789729faf056c0ba4f918cd63e423c8c39b0ba61e427eac3e308c13f4e196866b1f953f463018f6c9f9f08cc2d64fcd873e1a2a7e5c5970f8d279e1dd89e69cd718c47354fc9852a0e2237dc6bd0fa507fe37d81fe9f8f0aa41a84eab86623aaa7e2c5ef05993f0e19883789f83174c1bc4fbf828e049a7dec0ed08e93eee134824c9f730e0c2f84fb7899237e27dac3ed09713ece0ab83789f63344c68f8c9b1f5f0e040b94fad8dae1ad27d5c3a90d293ea6197837c9f4f09fc1bd4fa58c6e17c27d1c28f07a93e8604880ce9f3f0a2c1c24f9d8116390a7cdc22b05913b862208ee09f33145427c47779c1a179c737474b8e961dda108c50d02b208427cbc6af09ed3e562978f689f270fdc25c4f9187421a2a031c3e50eaa018a7c7c6110d1d3e3614783069f171abc3334f89811e031a7c3c52b0b113e16080814502413e0e13983728f6710e425787ad0f663a1c3b9878109fa12240e084d49f0314b425d4f7f86060c14146824a9efb13447bdc77d0f253de639386b69eef0a3c1c24f759eda13e27b9c3c30e8a1e427b8c08f019d3dbe29585929edb39a4345411d823a3dae36f86aa9d2710f4309852b1d253da630b868e9d5b023c7564f67811e03227b2c10102dd3d8e21e848e9ec3139c33b4f5f8a1a3d7621b87bc9eb7149c280421183fa08427acc61307ea16aa7abc49b0fc53d3e1408f4e9eab18447364f4f87361a2c759837a9e9339c47774f3d8ee21e5278bc6170d213c4e30b85310d1d3bbe2578513086e13d2770c5230a013b5621c84f49d8f04040904ebf8d6e1c9c1884ebd8bfa1a2a758c28106fd1dbe3b7877d09a139d607580cc9cd709f43d244918bd61242733c3db0811397609d8e649c4b14547124e478cfe3afa722c67b1ccd38e633e8e6a9c6719e47194e13808e3d3a708c01d1dc11dfe2cb877e9c1710dc71c41758cfe05d23f8c0371cb91fbe01b8e448fc718a470547d78b2e3d223e8c1911e791f3e0c78f128f9b19fc70947cb80823bba3e4c5971d8d1f0e1398ed48f8319ec78b47bd8cfa3ac23ddc0331d791ee63128e748247012409147ab8296391a1bdc67f06f516762ca859c820f00c408345b58b2e16d2113c033044d08a60198228844b00cc11243e7806a0f9a1f2c03507c90fa601a83e8814700bc051409f805e027a050c02f01410476020811c8237010408d411f8082047a08cc0410231042e018810a817300fc05c40bd807e02f205dc03f0175091602182448487010c12143eb806a0faa123c043048d042601881088f4719fc7084401808a10021ffc04507fd100e02284028b6f165c2db47118fae1c423b1c7d70ec51e7e3eb87a28d7b1f8c35e47798fc61eaa3a9c7bd0ea51c263de87088e031ef438046c58f7a1b12367c7bd0d9d1d763de87788eb71ef43ae47518f961d42383c7cb0e0d1b8e3e586e28e971f2c3ad472d8e961cb238cc74b0e311bd63a586f48ddf1d2c37747818f3e1e023b3c79f0ecd1bce3cf86f28ddb1e7c37647a58f821ee23cec7cd0f491d263a4879c8eab1d243aa478d8e921e323dac7490fe11d7e3a4875e8f371e6c3da47478f361d1a393c79b0e4d1c2e3cd870a8e071e6c381474f8f361fba382c7d10e9d1afe3e787048ccf1f2433346bd8f86199a2f1c7bb0bc5018e35f80628d6f1af403146b58d6e018a355c6b500c5005e35580168e8b1d143a587ed0d3539fe30f85971cfd1e462a983c302be0de4332867b06f617842ed869b0fca1f5c3c884fc86ef19fc1bb437f8cfe0dfa1bcc67f06f10df633f837c8d1719e4345469b8cf61a6a27cc67d09f113f633e84fc89eb19f427a44f78cfa13da27dc67d09f5167e2ca859e8b4316542d045a38b2a168a203c04d080d3d1e0238f469e87183c7a14ee380923b8a756c0471d593d4e3068f189d870a1c76140a981de02a2731c04d1cc51c7e31b871e9d1b01247464e5b84ca396a729c0391ca5393e1358e4e9caf00e472b424980960922125c04b0495093e025824e88130134204440d809a1032202c04d0809102e026840a9c1f0134707424d8096093211bc03b046d02b601b80ac815700dc05541138072044a065c0470195033e02380ce824b01240924129809204a2093c049024d033602380cc818f011c06340c9808e0322057c037015d04860248120846b00ec11a423d8076) (ReplayFast.packedGroup 6 0x10a4217842d1af235ec6be8d770272016c62481010dba44d4651405b885e35f409c842d1aee10a46bc83d91af6103c03a80f30042132424b87570dbe448c02d847b08fe456a36ec031226200840808ca303022c1c87680ab1702114472543e997ce00c48988021003e0fa462481011946457c8b08cf30286459436e8181030a2c1c6bf8ff501da43b4055914308522e042288d7b1aee35e4725c0d922011b765f383e9189245948b1916119e6050c8af913101e6008400d912b21ae35dc0688e4b1af235ec36e80df08a2449a8b2c13922ad458e0139162a2c345846bd5163808644ba8b0c3e9189204046518be722ae1bde0718179026a03cc2c086f7036636028afd12b1aee10646bd43e987d235e4214915d805210228accd7b0b02138a895c0270b5244ac11c43e997ce04b40208031226203cc013802922b219bc6be83e91aee10b42d490f704720ccc085907f0db22c1c74f874d81be35ea1f4c4c9025a0104018913101e6008401383d922be415c19982390b320fa43a687050eae1b7c8ae86b4a2bf1324020913101e6008436a86d90eae1b7c74f915d87fe016c068847b0166456e0d5912ca2b310548abc66f1af945562678d80a2a720246794497825a01048988021085a35ec6bb904f092e2c1a8a8c47d1b0138867108118a29f05447fa5131804e44c46b882571aa60944125514d8562415405551318ce2360c01382512261452e0ed905aa2930814101910f831a443c5835147885210228a2c235214a08e28a1c181160e03b48a0c46b015544fe2638d80a27b0f94583913b88a244e607680aaa26f13146c0513582f233ca899c0ed1c8544c612c912f8496354a896c0c9170144ae338834aa253114422a912781562c1a892c0df08aa0282891c41307fd3b1609781ad1d8a046a890ccf3036623d288fc4b11aed44761b5911b8e6e1b9a88cc5e7093107660ec8ec6a22f10ac03e51158102034c05d51138b8a182432842018b0a0802888c4270809443e0d581b520b62e02886c08701ce02aa404c0e31af5201e404880700f9442e04487eea087011482151098036007c03e40198032007403e41ff808206b40ff5107808204b486b510587ba0fda881c7c50f5a16e2880c04507b2018a87fce09050e400287ec1b9218143ee1a18e52a1f3022c04685f08f17138c3c5836ca1ef16a41fb50f585be02e284fc265213d43ce23f80baa1e307043cd50d78062435a877c0310272107c86b50ed83be416a200c3d90b661002875c1e91f11028e0408455014542de30790b6a1d314b434950e781ce390a7fac03701da01f2254c41901b211540408ff5095141061d69040a1cb182474850e3891612342f842f185ce0bc42f84ef381ee061436e4497881e01d43a6849708a202aa02dc4c90235016602c805b06d61e2c77942a781ee0cec083429f853e17541534ee382023b8a870c2490046031a114c253042e08a2001c75b1d3e000c1ff4ef981c23be2048c09105ce032a37bc2010dee042286fc08501711f3e3e78aa502fa2aba86ec2c9059e03bc05550db939e0ef44d550d9825a03d408c50d79d3e1b6408450d581ce021c06350d38292084a37ec2170df9434607582ed0651433e00e80650155433604380caa197050c0f0820a83470de40d186ed0e853bf608d8efd09b9431e0a090c6a1931b2405c50c781fa044a862c6191cd9430e01080aaa18304bc08d50bf81c23afa85ec0c109293f7e7ef88faa17714d485cc4af09ed42de18f8654a16b18643474ef98d723be2859cf79061942c62aa890494a7156c52950af862e1952775ceed1dd542b618b8650a1571e6475b8378a15310e427c46bb8d7613723a5c74b094d429e2f285e90605429630a85aaa147051c09250a184d2092a84fc219046942760778e42a1370a4c1c250998b6209c42d55097829a395a84ac0ef08e9424e30680ed08ed42465be8c3d039a347a847c0e91f114236024804703e9421e843838a8a4711042918504a11705a4844c38d210f17bc284508581e23cfa841c4af09f942062208500a0ff12f423584baa0fb182c7e8c3a90d21196677785131fa1195e32c85e50cad3aa62cb8ea8a0f719042425079822e30f20a2c145024d1de63bc87d2a0ef1854166507581120e22839c26d064141c606e830d013e1b04391506f8f6e1c3a836c2090b2141ae3b88484a0d318242e285ad068a19da833c2210b61419613f8376a0c70fd478450618432092270dc61b1c3507561e481d489830d1c260505f8b5212f282ec1691d413f3e30a8fcea06f06240e09036a0b7021c0738e43015640d406386d3887a18dc3aa40138026002c23f80bb07fe1d7c369505981d2076c105505781ea042a23cc5e50bd611d2239c4790bce11ca82ac46f08ce17c2829c29307151b7620883d902121b741f250518c2a16b2386c5b3048a100c3af870ca09f00bc06f86aaa07f10b4306903e892f0f641f244918922125a826c045008231e2825c6b70e4e0c3a800c0772001004608c8011048541260a78212a08f10a42054f5b88823d6a7f2c5e50bd611da3aac61b1fc91b763aa86dca08b03b479f5043882e1ae2820c6190d2940f612e8033008204c474f4d17a07a345a81fc5a507ed40f668c84192052345281dc0f50211345e68b84131a3140e604480aaa06f020405d80a10d971b043655035810e))) (q (q (ReplayFast.packedGroup 6 0x6c0398021030a390c8a68d7e8fe70cec81382971c851e6e00d80f304d209943a9cd711a7a0cec08546f78dca1b6e3e586c58356016c679801b0d6b01dc039820a8b0309dc6c1405b808244c40798029025e016c65180ff17ce00c46bd80e3092e3a7c372880880b7016c6bd442b842e090a1f5cd790b66360a02dc041025e03cc0d690c10dca016c89880e31d8a16042bd8d7d1afe447c0ffc03508323a7a02dc01b00e644c4010802902f62c1c3628d77006a35ec07184971d3d006e6bd83eb19e6016c07e8c4901fe328c89880f3004200a4071849703fe2c1c21580351aee1ad4073801b1afa1604362913f1d891b160bf91411afd006e00f801b029a445a35ac42b006a35dc1f58cf300b603f462480ff194606b425b8d7f02fe07b43f9442b8052016c24b83eb19e6038c07e8c49025e03fc65181ad008244c407980270d561b2436f81190d6a35e42158b810f36437c23d82d3080a092403c8f4b021e0dca215c05b01fa31241f58cf3025e0104014849701c644c435586b51af203fc65181ff160e007c00d80e7085635f40a6842700f910ae079913100b603fc65180fd18920fac6798029092e04bc02080e30d5606b436f842a8d6b016c07e8c4901e60fac679812f01fe328c0d686df22aa046a24bc40f0d6907fe0bd802f01c604bc0ff43eb80b6007c01481491af60fac8848ff5160e125c35ac413081235e224bc0ff194603f462480e917020704041802f01a2010489886b51af211fc87984970d9a35fc35c8133096635f235ac0ff194603f462481c1005e010489880290d6a35f409986ab0d921e6c23d84048d6b03f462480ff194636042408497096635fa24bc457206d0fae03a805b0292084c1f58d7d00ea007c00d8efa87d7103c6bd805b01fa312407f8ca3084644fc07e8c49026603cc08d86e90f1a0faa211c1c51b010fae6c082018ad2138202dcd7b0dee392c36d81011946016c6c182011afa108c1f48be7006244c40798021004e1b1424b8181030a01d45838d7f227243b48a08451170235dc01f8e9f0d6a1b6438283eb02151b1636d86f70286392c02d8d83040235f421183e917ce44c40798021003e006c86b8109008a00fc00280090db235e45c086c50ea603a403e84251aee449489e46f78db6040465182011afa1bdc5f34e4b8db635ec07180df01b233cc58390ed170138f689b8d788ebf03646bd46f799e61bdc6bd46db9892016c6c182011afa108c1f48be7226235ec89f86da87d70fac19985990b3608e469e46db808200c46c0856909ba1aec3c180df01b21b7c779442ba27e046a100c0291c9608046bd420589063602100c2052262016c6c183e917ce00c436d8cf301c6410c37c81ab085631240808ca302f20802215c1ab008a016c6c1841717ce00c41f491310db633cc07186ab0dbe45543e54205808a44c402d8d83082e0fa45f386db19e6038c079820500e210ac6bb90d7032212c46bf442b97ce00c4022805b1b06105c89883e901c61ad438280210ebd08165f38031008a016c6c1841722620fa436d8cf301c61ad43828021040a44242158d770ebf0f6489483e7008a44c402d8d83082e0fa45f3803101c63a7c36c86ab0eae03cc01385990b3634f411c8333020e0634583905b170211fc12584011aa50816898805b1b060fa45f380310db633cc07190430df201d43af8561040a452462442058ac21b6c67983e917ce125c102475f8db633cc3af8c490202328c6c0857122411d7e5f383e90db633cc02d8d83082e038c022803122621aac36f875f022a009c339824b1e951d7e89880f30232443c88346db9b023bc46bc86db1892010402d8d831af610840a883e917ce00c489884cf08fa38f42158d7707b20ffc3ab875f0d56413c37480d91de72c1c3e58b810356416a71ec47d099e0104898801f00363fd403e8b0701a203a48278e3d17021b240e790f29de31b6c624804100b6360c6bd842102a20fa4898801f0036109c7fa807d160e0344074904f17021b240408d81039e120405d46db80521b6c725cd790e9b109c20446db80b6360c6bd842102a20fa45f3913101e6007c00d80450db635dc215849700fa034486b46db808a04046518421006244c436d8b070302020c06f8ef122491b6e0808ca302a200c4898802101da44ec8a88ef31afe161c10690ed03562e0406c90430d9a1e6a1f4cbe7027204dc168cd7d0ce635c202dcbe7003e1d3402d8135027233cc1688d7c80b7016c1f48d3d17ce44c407981090db61cdc7258d7d0cea449a725d16300b62f9c89880f31c96135c3a680d1004241fc05551279ae2440619d836c8e9b2f9c8b28b070e9a2f9c02d916301e644c486b840f005210246bc90fd882635ea725d0ef1af5202687e8d8085a310bc8a7405b97ce016c24b8c491c9633cc3378d7d10120b440968041006244c474f878922b1392e5f3805b092e3124725910922ae35ec068812d008200c4898841f1d3e1e242bf84e29c972f9c1f4805b092e31247258b07025a010469e8031226203cc0138151029e35f46b8833b02161b643809101204e44ba880d13101363a7c168c41f1af50b1e16385e905a1392e0968d3d226203cc010801f004e3fd40768e43029e1fbc14b8d71050e0cec08586d90e02409c1248d52892f007c0808ca302f206046798b0702863fd202dc075081e) (ReplayFast.packedGroup 6 0x11c0f9501f9cb20e3280dc47308ee00f47414fe981d60caa70fc22f1c3d3f062d8909904693e6e18b871e9d2b18dc74a4f75851e0f341c645e3886e178c3d28eb70f2a382a7b9c6af09f13d8e04480ac9e97183c32a4efb85123e6a060c0c109213bce0b490869de303f40904ecd88821412762c44d00593ae622585009d5308ac10f4e6d8c661252731ce5920a5396e2ff8595044609f41ce87b70e1e38520ebc2870c1e17c205bc62f0ab602dc0eb869a9cb3008c01381709c9710dc2898f749c7b0c2c13e906f054538e6056808b20e938862de8f269c330cbc1c890649bef165c881478b827e1e2a0ffc13103fd35e609e90308f6715443d94d77886e38e2153c1c1054d08a62ac82288027036400941d58ab207526bac5171f8135c62a98f728def0cc437b40a381b2028a62ec6a1203522d61c890249013143c45a439f873e407a3f9c42908090f9613883e48f97043c25e47ab885a43da3cdc26b04951d7e12990268eb318a47544757825a1f2a3a9c0390f551d4686487208e1b021c873426584ca4182382c0e721991c0e2128e628e0300ec72d46fb8c6e031418346f784fe0ef41bb46f5862e3fa2379c15b09f11b862a784f88dbb3ae41be44df9c561a6a26dc26d0469017e26d805f09bd1b6e02081330d711b6603d8075064218d419546d58c660ca2048c0eb0196024404946c58c66194c355c5e709290f962d48238801300d43a886b900120f92102c0ef040916d60758f888847108c62e841918c1160636c810a8847108c62f841318c113ce2f285ed0591125e04b80950be1108e1ed840f0811100e0158236880318cc21e860d0be10fe619883611d9a0dda1f5c5e10bb61dc43d884850c8216d21f4c60d087a3cec17883e781d6384a1b4cf91065a1bea182c305121a241c2a48910860b0c1452b855114d50c162ab854d14b90bf60a4820a85a3182c73642a7a1e203e47104279860a17b417e42698bd21a52114c1d50dea1fb471a405d80ba11c20ebc22903ad091e0748f6684531bcc3f5422781da08160448e4284032cbc0cd8c0c82131a7446640f3974e37fc23f8df680bb186c7218472803704b481d400380ba35f42738003189201746be801b01fa2f9c0808ca300e63cfc6798179114e15cc6c0405d80ba03cc71e405d80ba35e4079c01b00f6457202ed0fd00ba000c62480fd17ce0404651801b00e600840798179030a33cc6bf91431aee1b746bd40f38006312407e8be7003603cc6a982691ae2099469e804500ba00c40808ca300ee44c415386d91d3e1d7c5c08205024d03ce1138d7100ba000c62480fd17ce006c079810904e234f419d810b003604241388d3d0006312407e8be7044e35c419d8201170201cc0108045040a0324063863708f60fe403d80290daa1b643ab870107fe08a41ec85991aee3d8c1fb4109844e08045c0801b00e6008402282050192031c31b847b047e360c13c85b308061d6436b81090006312407e8be70202328c0c08809160d042602e8003189203f45f380f30211089e1008b810042006c0398045040a031c16980c908f644c413782771a7a360c10b870c840b01740018c4901fa2f9c0808ca3226203cc0ef8cf302f2454c86b4201840a011402e8003189203f45f380310202328c00d80732262008410084030b66360c13882771a7a35c43af8e9f0d6e1b6438182a70fe60604583420180063124022805d01fa2f9c01891310eae1d7c355405d8006312407e83e88007000c00d807b0052102402e41ff86d2446c08c405da2aa35e202dc6131c31005603b80730425000e6bd8003026204cc16840038082006c039913101e60084014805d17ce03fc6518497002a000c02d811b0dca1ba436f81ff0f1a413c6bb8b07228235fc25a8d7d0aea137202dc01b00e600840d581c12259000e00a802900ba2f9c24b80ff1946010400d8073226203cc010847b00b635dc362811b0dca1b7c3678e9f0006413c87880331af22c1c72180ab170234f4246848b08da0ac42f8405b802a01745f380ff1946010489880f303fe1b94211811a802b00a402e8be7092e03fc651801b00e644c4079802101be03645838b8120b6390c88681ab1b020a5c30d845102361b9c37086e90e061c143a4805b1aa609941358e591a7a360c14380cb08f613cc6bf91411aee166c1f38015044d016e07980d91702037c583805d17ce016c679905b0356046c37487490f1a1b9c38581e31aea3604014849701fe328c1ad824708f613cc6bf84b3040235f2123c01b00e60084721807b226200a486682d3050e091c3f78271080a0faa02ec05b19e6006c039807b226203cc014805d0802037c06c8b07170240d486681ab03c60b4c08d8d811aea1b9c37086e50e161b5c3ad879b1aa60d6c1218015080a35e423e91228803010436d86e10dca1b5c018913108023a7a2aec1ab0415100600d80f30842100202ec0310082006c89880f30dee017436d8e9f0dc2108436b84019b0609c413b875280bb016c67980df01b22c1c5c0805d2296328a02ec0d91702037c583805d0dee1c043ad847b003601cc07980210846046c37086e90dae1d246c084f31afe45046bb84010f36354a200c01b00e60084721829708f6157469e8271229a360c24684011af1157600d80732262008410b87f3044e35c42cd858089e71594279855c9013)) (q (ReplayFast.packedGroup 6 0x1f7428b815b0d16197c1be42e187723c441208f0b05c148be138823685270a4c1c6522da1f202a2915cb931a1606d462d52298f1e1f8427c85d90d35489e72c823a9ce718a473946e188721b82912c51f0c063e42742c3a71d093ac633283c10e8a3ac2911c3c30ab61a6a83dd07b0eb13c7e0f7808f03e53ba67768ee89d0b3c7c742522184b60c3439286ff0d72001c11246e380861b8a7f1c15f1fc6199427b4e859d0a426237ac60f0de9487e156909ca43b0e6c4584e859d0a421a90dc0eb05d64592123c1db048d29762a28a5c933f0f041e3899ea43318cc24752179cf21a6a90ac4471cd9484e04e8ad0a42318d418b91d0a41f17bc2458306a2630a04898520d8a76326a279c60f09e61952905c54d1ddd3ee61848e449ca318d47284e8587063ee4829822b1d09482632685f0a40f183474b44df8a96137c3e052058b8a195a7b2c08f1ec9480e047816e9da71824769520181e20caa8fec51523f947fe1a08676a3fb181c04e8d769c1b111c70651fb8a2e477a8fcc5210a0147de1848654a3eb054403e842709211c1e011802702ed1bf624a8445228d1b8e12986fc80231b8c3838010a3e7020405c46d5856a427a1f3c0eb07ce1b5406651f1857608128f7c1690a0547b60a48e569f5b04e407b8fac977f02b40578f631d464054010807102262efa8f5c267060d47a6574819b179d479e1d48692852b02b47b182950715479601091e380e2044a8f0c67d1ebe12bc7c54fa5851e3e928efc4af0a923b528eec52b0b1d476e03c8212a3b328947ad89faa3af1c9c18651d58a42140a854c5110a6e42a27ffc5151ffd130602d83f50981474e2a48658a3a3183432a51cf886e1e92873c18d21cd407e149901e8027104c009515b8c1a456a2cfc6010b3d4736023849086d319ac1b4445f886e143422f5167a2ce03ac0f94f379e6e34e45ed819b15f1464619891911e21472e1c98397131a290c1d68934a3931e4c3cc87c71d6e177c1be51578c22455a8e3ceb706f93c461988f10a38b0c5c1e751c387b60fda7f7c73d1d0e3fba8e0c5bb215b183c31a90aca37f18d43284fdd8c663f7277ec1331df9128e2518484a37b010c0208360a377063c5dc4fef9fde13f289bc603226d46e633f827f0bf61e928dbd1b7033e065c57651b79a3a064c59651b58fca1cf437b51b38a521a4a8d8c60f215f18d485751af879e07c252cd19d0a9e29627f3c6371fcd46b61438635062e0bfa8d5ceb70fda1d0c35784af0a961a6c2ec84fca353288c0ad88aea34f18d418051a58bde0c027d6cfad0215468e2948502a343056c832c51520c9467e3198e9aa33b18b42a7869aa33718b42aa869aa3330a1c18051978bce17ac32842b985520ae42f85077851641da0a0c1410249465613e830b220d3ace145832087d318cc1f4437786ee3acc34551938b2e18ac73846f7872e1bda8c8c2410e7e1cac1ae518f8fce1a6a8c6c02702dd462e03980bf1efd46263a2837ea1ef19fc13f843521ed461e1d483850bd23f4224bc49702ed1c4e38982a0a30b022489c51838f8e1e4c27a5181818a18dc74a85ef060545fe0588306a2fb06f45c9517b8736229a898c439226145e62f682cc8b5718242d551778c1e0b2a762ceb91d8a14028bac60f059944a62cb91289217152c4854e699cd23f328b9c28106f945c61338324875b18641d686908a0f02b47b1808d0a0d45be7518654a2db182c3474ef182823bc28b5c0c504f145a62ac8a64a16305a47ba45b9848216e2715c0c51e75294e52985592161294e529890a94b338ac76a4905920a15462a8855b0aa629622a8ca7f0aa229828b3c1f303de023c06549059226243c2a789049d2f18d474b41d78c6a075a8b2c2670641458e36c865687d30fa47a94e4782b6391a8b0c2750c9d45268a4838ca2bf1834887515b887a11d2525c60314953dae7b5811aa2b3066456945b18c2216c28abc03d007616c28aac0e91c25454e2208476a2a3165c31484390f49453631a83d4a29743e4056452382d2148a8a4c28b0769450e0af81571195450621086b8a27b44f468e513f83022bda89ec3811a2144ee31b8494a26f10d43d2513583822ea2898c6310f491c2612187090dc944be03d8248820f03dc08350c380e2430a00bc70b002d44b62238504a257027459251298c521eda893c5e106f5448e31b84470be144860ee820aa23f1e3c27d511782b624423d9c3fd0f661d62754c2891d51443e21e84769ca318347285107813a181c151510380ee01c419050fd98062c940c68d10a1ef181c3d250f384e60c82876cb731862073c68950e78332066c68843dd87ba113a866cb7b1876073c69c50c9a192319c0de8b5aa19306e40da8b96a183323468381c5185d2d2e5d58bdb039e2d2a84cc28b074e0e2a843c3a71f3d41d621c84fc88db0a3c1c4446588ca11b42f8506f996234140bd8b18a00340048135065886e13ea830d0f90155414e86e8089059d3cd621e8e949d4703bc05744718bca17ac2384bed8c2e3a8a134c26907152efe5f68bbf03223cd270fc6130b56387c2d65035a06a33ca740c0251d0140ee1e68f76a06f322c0c38ae6a06b2c1c0bd8ca29e8301d403c820a9e6b2efc0c28c8a994f3d0479a8191032a2ac25dfcbbf02fe2f325f6ccfb17da05e46534fe984da3fa2818ce09204f03c410550258092) (ReplayFast.packedGroup 6 0xde01c885b006e3c4c4154037a2ae109442385ff101a180401b881904fa1654429860b0c5e19ec38988410d1e142c25f883b106a10dc73887bc8e27109416888528bff455c21288471e2620ac2ff859510a600dc40c862f0cf63a9c7fc838f104a1fdc14085e3097e20ea380c3c10502391a212c039084a216a329cbe91612063467a44258d421094420403d89fe05da01ccf07007a00e478243778cd2169a037c3c11fd501b619685a480770ef41cc8376806f218c01d8425097e194c8ab88471e2601bc0368821106a20ac420883b0d423d7c42987991e1e182c75b880d04261fdc01b86f7044620947e8881e807700f401c88631e0a3c1c42d4037806e00ec41a882b10761fdc257809d23fa161457246538ca621e429c88768ca714fc2a5887c8c8b092c13c45a78a96196208ec041023912fe01c803d097d16962ca8edc897f14a425f448d97ae2bd40c08c96884b14b439d440795a6115464a43919d5e17847f143258c06392a187c1c9038230f217ccb7d038a2d5a161cc91200e30ca150c54120f1089685584f681972f6489f8c9880af186c1654055955e2f440bd8bc280a716543db870f054101462cf83910e25013e02691cc800f010c01f904d188e2d94065800700a22b4402a804f0c1a184c38080531882321c02b848d189d015e0759170809f032c826804f0c120be463e8043188e0154065804f0c121c04620805115a21154408886d0536166c627864d190d013e63e804f190e4a1402b404f809e01540288ad1000e032c01f8b650086311c13585a50b4e31d4620845510220a6c62780eb0649015e02a805115a2204c437809d0ff9013e02a805115a2010c623904d0e02014c6208c87250a220c437859b009e470c63a405580a22b440658043188e413430d860f0c2a014c6438055009e4a1443740558196185430d904d238631d463e904d0086311c065860f0c2a014c643861b00a22b44942845510dd01460658043188e4134028861b0586183c30a8c4100a6321c94284071105014e13584290b9d014601f870d16c9013e2128c7d08aa31d2003c03f16ca010c62382eb019617a471f8225000e0b1c07380870fdd001e11280cb058a2b4430c86150c360a5c0038043188e38fc620803f16ca0bac62782d3009e0014028805300ae015442a922120e22124426885d105a48943bc8e7e844b010c6238e3f188200fc5b282eb189e203c14d870d15a1001e0218c471c7e310401f8b6505d6313c16980cb0bce001c002805100aa18e40eb860d0c16402c568829b061e205439287230dfe1b04112809f06660e841da8c66880f166c17ccc7505e710948e140cb807e2d940218c47209a032c03a864505e60be406184070be11916065807300860934623448d85364a1440940cba09a010c6239289007e2d9406590e3043a123463e824904ce09ac6278653190e191442a40cb81960094011912f08094a2601f8b650086311c82682f305f2438c2f88e0f20994a1e0b08f74a50b190463e528385ae0c32940c95f24ff0f0c4a34f9d855a3e72527c4c7149d43ae1988fee87b30f641ff47098e12046274fc4171d3d3b2607590ea8f0f1e1c36644a7883e129c76484dca4fb095414e82d720e149ee23d854312091c2e38586d09dd7132445c4ee781da0bf262ecee71dd507660a181d88d971b2c04f4a4f838a232607c8efc916f03e408d48b38a2222ba404c8091166144428a8a4e91672024467850d116d1afe62e9148848704c41ab86bf0485146646485191165292628d851d149149e60ef80e9041949de0a480ed04251e1e3c384e2a4eb020c06e809ea1d70bb4875527381da44860a79120a4e303a4726472f829e409a35fc6bf0e5e0daa937c2c10e19090e12b83570485450e50e8223125135e623f8d78a22f03a417e49e9a286445c4474377866209fc1bb48d391a60e841c989e891a7234c1ca889ca4db10dc4fd526b80f201ec1b95269a4b22902926c14b2499499e92f8a2ea4bb290492e8a2ea43b276490e8a42a4cb03c4824526393b20ee44d9526181de0064721525f83fa23fa8b0d161064139960a1820a94c707f4458461f8c3e188c5314059827e106c02c8e64a4bb1a8c521525b80ea01cc2e7525992be0c2c49a52578a6a289292ac26d046d3d46074820a9bfb09847a84d359a6a16142c18dfc9a6b34d42bf8d2ea37f0c6c8df5253886e10e44f5525181e243ca38dc69f14451c46388871aa49f254c1858928a29328ac34e8a2c870f45241c346ab8bca1aaa2d9c5b319d949361a18372a4973d5c3d78758a493172c2e6807c9d8b05cc0b780231d89491e48f809d113549167008ba908fe37e269dc633009a011c21e8492864f3a5419345b39a7616cc69552439d72058c2815241884e428c014840494cf299c29f854b14f5299e538853914cd02de1e580b6a2ff02ac057860f21f13e9e1cb8fa6a24f08fc8bf4e3ba24e38ea7ccc4371f310b8631582e0a47f18141d1868a9d570eec755523d8872477c79e84889f93063458e40c7818e3e247e451ab835e2e727f7c54b095e46ac7f7837f0fca48ee2ed869aa0eb12bc83a513b887a44ea91ccb290d322cf2737c60b1cdd48de2ac869aa46b16ec3ac5233822e0fe270cce191c2e466a918c3931f53056c7d44e338cc2196c3318e329e171f6c3d3859e8cbf0e64302827f0e86)))) (q (q (ReplayFast.packedGroup 6 0x2ff2411cfc917f9207614083c106f5205e03883728b7318ac2dc480b81fe05c23facc050676352a3ddc871110e129444047a997a6064c558427784e209dc1a647518636030c43686548e4b14fc29c8a688533189c310897280030a64000400d81ae1c9439086ff0d921eec00680b88003035c12d82d9061a00043a8478181e20ad4839475b8a16202452284510eb6147c53e47738c8e039425646f38a221bca39dc59f1281175e2ec85d723051c5e4cf8943077a251a233c5e70bd6119c87c91388e1327dc185894c8023068429c8f968017095400886cd0172002c00687088dd70d6c26a461d87824022301c4370a2a13d222fc26d069109be0d087810ee60ff441241a18d3e09bc0d087f486ff0cc40ad837e834306848b6438982b6180a0d0c26f101606841c785390fd61b7438b867b0a6227d445583891ff241f449789870d36284c4d685db0c3a12bc7af832d220e1e4c2d28309222628c21c4c7eb0dba274c3d4860284df14e43f586a10dba28e20d0c80b0a721fac75386a10a161d0c27886911c6e17a42f986190c2e27dc49888ad013a1a6c317895b102e27541c492290dd61d8422f8585034a06841ce810513121cec81d834b04de398c11b438982aa05641c483cd11f5205e0ad8fa68c071fac3a1860290171a7c3fac5390fd61b7451d47a993a6056c455479d87561d9e8cf8f5304ea0c840758f3a8dbb189c34d4603a4760dea119c3a70465168e7af815b0db9124e21e909501d640a424945a18cfa473a289c1552065117622e882f005e00cc01887f50a2e168c42287670b4220a430185130ed21d9437787190fb6069c7c8815502b2056c40e87ff104642647ba880b102e09f415245a18fea168c42287670a2e1682289c6030a251d9e3fa838f07420e6c1d1881d1046202c119c2331c360a2c30a90532131168e28b802f006217f433485a30f521e7437687670fb2144c71e923f1f2220a41cd880b103a139c2958823213205540d0883983ee164a2d1c033006a17f42d145a18a561682419c5c51f9d20be41c884b09ce148425c8e2f0e061174419882f07fa1fd443085551dc220a440fc51f1bf1184e29084e7103e38c22d0c0350c260fd45998dc088bb212c42c845d218a202a22ecf95005e00d41688851105217ec2968f8f108a16843d4876708ba20bc71787f51ffe20e22fac60f1e8600dc74845a18bea16822fcc67721e6195a22ec02f006a10d42fc849d08b939e6103820900f91dfe31383fd0aaa1dfa0b3d1a502cd39262e290e48b7b0f1c73c4513805e00d421b851308c1168601980350b7a1682607c66506f92cce017803500620fd402d8b33181e0b041a38fc10046009c8f18e489df31c5414f45a38cd2168a72ac1c302620d54643911b1ca91dbe1fe86290a9210e4257876f090929f64048a4914f900de01b92489d8b00dc7624ee9806e490a76ec03723e93b6601b8fdc82c700dc0b14e1f806e387a76bc0371dad1f0e01b87c29d1300dc7444e83806e3a0a016c037005901f601b807c9d7b18bc26f4eaf83ba3abc17e8149041e409c03a807301d2139c834914d23a219542f48ebd04960c041ea4ebd805639641fb852109713abe0ee8eaf01d203c48a683d107aa0e0c1c08eb1869e38fc1804eaf9d5e44841a54eaf83ba0e041e84e7f80ce082a52aca570d3e295273cc2411c21392e0988fdb0621391e04b844e9c7b19a475e4e119ce639e48cd426b849a3eec135867689df081c2774c8782620462251c625094521560de88548077181401d424384ae090a63cc54924791b8e01986e298eb15847744c478cfa44c2620c39b2395204624e881097db0f2c93f405184fe0142524c51114912fa63178eb097af18b49114ae5887a42f2470c637241d1ece31487b2909b0ee48c84411837e21321ecc41107b1180621386008857094c215488381da412243ec52f17d921e629091ee8dab034c8f940078082001a311c1db211d05360a5814d0ced128e2fd8e3c86d319e41b4442f8c46128a050c679226d018e01b842f04ea3b5a007c3470da900261308ef8800b115400486c3014200140078062856f0adc102439f873e0e8c1d0891890ef02748fe8585034921be0d78b6290db179488c486390ce210c34f86a110be45b442b485b84aa3de49414855809a01240da885398f211fc63e484d808e0124424c1bb036e2d92423c04d008e34c45be847f1a5515e62be85791a6121067af8f3d1ead20ee17883e6906b467c7a982750c1a18cc21e915f01de39ec74b83209057104c20f8b36904b18b42a184af0872296426885750909208614e818724e9021e04391388f7311ec93d89050a6e24423adc8090a0a231a122c0eb1f12032421e82f0802f010c00b8244873f0e7c44b43ff8d9e1d6c05d800f07fd1c4613e830b0f721c4488347af8f5e121240fd1d523da12ea40cc0c50c6e0f347c648158aaa156c4844813806200bc5534811886a188c242480f811e384208fc36b2236047a406c025005205da3fecf5b02ed1fde48988e1077a239a3bcc1e71f09046e099811a8e770ea41a747138c320b1c166821b047116b630485c50b590f7e1ef91468c0345748514063806a115420c80628bff3c9c76c8f108bc709f41cb91070d663c4225fc68f0c320eba170c28105c100de01b8862884b090473940538cfa178a01cc60100a5) (q (ReplayFast.packedGroup 6 0x2fc228cca450a31202666981ad19051d6e0c8819702fe2f0a28cc8090a321d6a24ace591e5a05c4744849495cf2ca40c68c0695572b9c5838aab03262f9a573ccf315ce06645e650fd9d723a02005c13100152c1e0c6818f160d2b6687e8ad9164a05ec65e51718316067c56950fd82fa065c87e51699e8e1422855ce3f0699051e0a390aaa2b305e40c68adca2af12c47f24a7d87020eca463c8090a32231a524c89306162252522ca4914fa147c28b8a4485130a247745147830632620a0c185192903f607e814080170d5c005514185d20ca2022c041008944fe7768c269e37051c0804f15857a3c6a3e7c7d1179205ec55b40558f9e015478a915917792f0656b818d178144e647281fd139d2b660ca817f15b144de13a8c5ca1fb064c57050e795ee061c64c50d7959e06345dc40a7987634740e18c98814b0e4c1d089d680bb0294053805c9f93395c1c383b09f8b00740b74f0380ba02aa6acc5e71f89355e2f291789a9335646a48d57154e067c5ec4d599ab2064c0c78197156d356687e8191032a2aba6abc19d21ce2bda6a4caeb21ce2f42213c4270815350e0c08af297ff0f0c781461f8c42187a5efcf3914112d7e5ef8b5f17fe0cec6a44c53826e435a5efcb5f06720cdc5ef457b8ae215ec6ea4b5f9a862fdc19e8da0808b01145af4aa9806200cc0178aa8985b33d467e81d11859125604784948943128425289ea9887355c62983531885355e1aa835b1aad33de1aa835b1ab133961aa835b19c90b0e7e482c296ef33dc5bb5131837a2d527ddc495088b124422284089b63120c6d842c385863eec5b381cd183d30ae1a98c2aa25f06b40db81b91991308662c81b31841336612d826119b1431607290c4928f251c66e404b8096099c03e4d09807e2d8a607c573181d33be6848cee98bb011c62e4fc99f763f240dd81b716a933fe59c80d9153d2e1606980df17092c4e5898641161533de61b81cf1a612fc667b864119fd2fae5f8864117d5446e47283bd11fd446613682730699445646d895312a225643d9894ea12b4254421510197aa2edc0da8b4ea1e718e4872c6bf24b90a4614880930601438e24e8a00a18b035c5bb50ab80420492851ce3f069d423e025908ea12b1a8c42f4b5f807e2d7a365c6cb2229423e0168219069d42360de81b5177541e60da8ad09d3f011474f507392560c2c4aa410182020492834c1e71d192cfe3238b3e9cab03e472a4c198c8e3062826c71712bd263e29f85351195243e4c7890ea0171d5c807801a94bb14ec52e500795ea061c64b4fef95f2326c0c38d129ae73fbc6b9825b1a893fbe12e82611a7d342612c826319c933be67782571a11350619c833d1a813fae13191409fc709748804fdd85d6099c1244367a2360d9a3e7c05503261f3a7edc3f100593c560c18187154d015678a80549f93309464881b516d53eee7dd81c70362070c5ab4fbb858606bc0d68b5c80170b5c005430f85f20c3c0d681b316c9386e44d888902be22926a3cd471c350be67dd830f05f13eee5b38c1f039e326a7cbc8dd130a07f444b4f9598422ec40c08ac4800b10640024f8d91463d7c4524f858a722302286c89f0a1a22927bece8308e93de62578f7d23bd13de257854d09ed3dce09984c909c13cf610d82348f5723c447f854b11e516a604780950605100e2d484030f550c3e0d7830e9e3f056c7f74adb978a32440c68ada9e1f12bc2a586030f2a1d9438a809d0bf6152c6bb8fff0c8e0f8c833829e9e0f34746058179198d24e672986730975247648e8117127129b64e0811714d93bb608a8f2f035a06d45b74e1b993616146664d478ade15cc64a48eb93d223aa690ccb317960cec6504d1582fe05e460e496590a2377a49ec2410e21230e461854b118d24ee4b1854b12c924de49d85390a7e24da49dc93d0a6a24ea490c9211bbd333e25291fc995706040bd8bd298eb107c2714c5d81d601f253fcf1f02ed242e484890b122629cc2a68a7e93372ae458d833b1601265e4cb8b47157206145714997932e334c0cd8bca932f06040c48c1c932b42340fa81ef01d201f2004c13b00110e260ad83931ee60e224c9c4af23f921c62b08870932306640c98bda931f264429c853f131d26464ca854b1321243e4cd89970a6a264a485c8b922d2243a45cc5531215178e18585e29047152c2a788b88f531ea45768d0b03322f4a3d4c823031e1ea2607c5850b0637fa490c57f1bc124361e388948d671acc3d148d5964e30140c68d128fef1fdc1e1890c912323544908159112129ae53586470c86333a535cca50c8232aa488c6431b29212e1cb884a921b303c4e249099212151c2a0853b14d5242648489110a6a2432484c53f0a722422607c3bb13c525264a489e3138a0ee44b84949981e25241e389a0981f0f041de894496672ccc6e685731a192cce2b785851a25295e1e083b9077e238a529c15b0dc115162a2854114ad267e4b98907122614f4486497394a6151c2a1853f120121467768850928f34842cd8d14910f056c00848819102160c2c28dda9103346c2bf8d1890e349ec29c85471205006600c910902ed21b661481b516e12166316869a90a3317463a8a7e909709fc3038052908b1f9c36e441d8b361074815482f8e7a3a1c0ad86f309ee17846074269875209a2414c4e70b1120966a38d9f0676) (ReplayFast.packedGroup 6 0x1a8450a491182d23a72286c50d0a3614444f748b5a04622d448c490f8d42262241aca150d4228622ebc69321ca175c2be8835122234d474e8169121d34d651688a7074624aa488c5d7106a3a740b5816d02d215f43078eb9005a2444688890f941e28bc51688a711ea15644878dd49a2328b44538a9587422612488d09b1df608ac754901d069108b611685ac8513111c1448e8a851b0a3472848358afa175c5078a2f122220d46ea8555126f387450049118afa28b42eb88a7121f147c7ad89f0906b28b48bd89ce8afb15f469a47a586e23d1a392c39f115e24cc1ce898a87330e646c1891f0746275a1ccc89b11260e64457441d84be10722a1c5430a7e27f22bec5670af9175e2eb90e48d0f03f40f645d78e4a1a1c2eb8ee5141e286c5178a2d13e23bbc35787eb135628a436e83b7078e3ddc4aa47259222344434389110bae1c9470285831a711c96392885112121d6c1d083a3121e24dc84c828b0c1e0584829822b1db11a1e48885d71e8a20d44288e051a722a546ea85831402283c50d8a2f145a477c21c862d095e1a1c3ca8a590f4a0edc13d838494ef0ff46e44911a19243e434487250afb15dc2be8d368baf37442eb89d691671abc0d045d78bae374445991011a211c96392891114ed44065118a17243a46a47f648b38bae374445949118a6a244287cc5770afa343a459c8b314453fb676d90eb136137462eb8dd10d3e27626e8cfed21f234466e885831a2143e61cd869f11613fb628786858d3e28922ebc5d7141e286c4e78a2f21923bb47eb88a68baf432487990f91e8a283c50d89cf145e28b47728a2b13563bb4257868507320cc42eb892b0d3620cc3f38fed1d9d432686488a6a1f328b44e78395130943b65be81cd18793a2e3078e8aa1cf33246068181165d438e29990df0e1a3cea86fc5330962456a86bd0d71875436e83984b3118543364ea815b1441432650d8517145943166058cc703022cb2839d07317b62be40c08c9a998715cc6614a478a22146c52350bd967a305c0c08ccca0e741cc5e5817b157141ce0c6817915c506de641913519a5029e0539073036e06b46635073984e06c463744998c66126223cc60d08f1419e2f5864ea0af210c18e504d8d3e23fa806cba9035e334a161c2c310053f8e18c831b00f90c7e1d9831d863a0c7c03e4fc5877a26ba59acb3519e93eb61f18f09144d3e162f385eb0ca93dce34f8a0888f311e432a4f4786de01f2797c61120cd385e70b861c9e47008c8c647978baa3e42178cf4705e1085e10b87969ddb436c5174cc38ade34ba172c2e505de17c2601d0cd1806320c0da8ba8980f07245ba4b2999862ca40c08c0690db1c5c931904c861f106437141ff81ea07fa17cc30f05f221b40dc913090e321c447a4907830229aa482c1ab041d21c635088fe8f731ee44828871120d001606f80049c0743248764d9d84ce4502187c155061d345633e915099e304dc7f145458a8e151266cc4151ee500f604b803c99af18cc85e47518c6a1d4240ac54f102915e62b38578997b04b482b4ca381c24312201c2710805216e021885a983b00c47d643918a760e42601c1b9037a2d8a5ffc1b3037a2dba5f6cbff13652976482887114b90efe9408bed077e2762542d0f915092f46789910c979303840718d92975718e493486a120e5066e55e819b17552cd6576829b19b92a9e1aa835318892a96452850f115d2a165528e4292231c9454248bf9b3a2444701482399462b92229c4531c022d1c22a8dee88cb336466b825d19e1116622c8823117615544604459918a232c2a488be88af0bec17a846488a7115c59a84531679115e22b84591bd1263e2f285e905fd230e55388c302fe065457148c39936062457c4315916222942a588a286270c54189807c8eb71d6c468898f11891d6e461898f1f09062e3ad818b1936065c669418b82fa062c69c475b9a2632fc0bf8dd4833b2f440ce875b17b205f45e4475b8eb6062c5de419d97a206740c7914697a330745e8875b180530760ce8d1102f232f260cc13b025e315a006c00d06192b7656e8c19193606145ed4c199a2a06445e54add99a630740bc8d38954f2d1c669817b1a7112862508c188fa3437c36a8adc8197032c3e88aa715a6066c5de4aa7831206145534ec591621a8445347ef80623c8a10ec023043a1fba404cec5101206cc0dc8c269d8b326461d81c51a7137c65698abd038a2be26a1c0ff20192f567e28ec48907120c6f84ba38a1214ca160c3b307620b041a64b8581ba2e1225fc4bf0761120e2418ba297832f040bd817915592f1e5ea8bc722b232525eacbd522b205ec5594bd59a862f52699d10116ee06346994d83872e0e6c4994b5f8c8e2d7a699cacb036a2a72583cb07162606343e74cf38c82191c6c14a9981be039406c8a9895cf2b9c68c419d833a1d6c0c28c8e954b186c15985f08fa31f44065817f032a2a9223ac4b108e9328e2f585e501da455c7de4c19a1c627c260acb81194607046244bf198c22e540e08cb897cf0bb473a414182822f9a5f5cad921ce344259fc17b02fe2cea589cb130c862cfa463ca45118d1f3e5f5864318310b1605582c521f105063e7814117a92f3615d8ea28f9f2f345f340cb8f9e032a5f3cccb182a05e46974bcd832205fc5e3486fa27e3bb44378f2e97870e341d94b079a66))) (q (q (ReplayFast.packedGroup 6 0x12cc250877f12de0e3c02784e909d60c7c23783ab062604243209157092207a489b89491bc925ce18f8ee492df0c8c74a80c50889239e411831f08de030442888e721b603bc0a3818b1e262f320a3c531015644340a348e790a223344738f37096a11cc58e48e790a214c425991530efd23368f880ef1e2e40e2411c82321ca0c7c23780c109d613a446688e712de3b94461496f81de25bc01b831d233e3a8a4b7cd3b219d239e299896f21c5233627484eb1046439418f846f0182214482b88cd21b5208e8728639063e11bc06084eb09d2239c4b990df22be231c7728f371a722d1c25a9097005e064c06d8def10463c6c87d8347000e30643378d51083a381a4b9c20501de40e44b7cd3b0639239e27484eb21ca0c7c23780c110a2415c69a8205104629f48128f1b1fc6459a3fac7f51b4d208e4b984b3094117ce56d8cab15da05e4558451987620ecc115834c863f451c3bb8519063e229a28cc5090bce17ca258c66f0c9d0c7e0b4846f0a3213a42759147018212c470e831e896305a40aa846f1eb613a427591470a1612c47848843145a273c5138fe311ce19a44aa89491e9d0c7e4218a2d1046273c18f839b12e523565e78ae903023232411ca0f145e1554500477f967a305c0c68d308943208c46a446f914e1dfc25080c112de11bc56e88c317a21a1a237c77f1e2612848d180c109ae12cc839910d03da04545078a1b13e212bc237860292df12843bf91a31dc91dfe45390e5018212844b7899113263d4c32b84d70b761dfa4c9c53315ba230c8868686932343942508ee512df3e1428444a18942229a3bfca0f145e286c514877f140124fe4f889931255128679984a08be719bc83344a1818243943bb8f1309421a4c7f886910a1612cc7b185f315563b9446a8991141e286c51589f1095e203e3238d768943439478980c113323d8c25083a9212e19bc5838a2a89433c4c3bb84e9127e12cc07f868f02ee19bc2f2880f094124fe7b1893f071e25ba4ccc38f21ca1ddc7fc86190d1e25be2858a0f145e286c4e78eed1fad24fe7728f36919b1c3484e8147828e07b2411c99115f2063c55c451981de0232269c851118511be7bd84d28213233454689a1226102367ad90390156023428440c1818219d484281091dca195c23744a190a211be45f8a2a8213195c8a340c1a10a3ccc23781091e7e07748a084a10182208c3378f3f00e601d4822908502a21024814802900563b9487288bf114e40147fc8a4d133224fc8a2811321f1128623781dd210a04248a083cd0cde214445f8a71151a270c4b78a5f0b7a28e2084d08508de07740f18f3f208a04242148f850a12214423a84a10c6a0f3a250cf851e96195430585190a660ecc69a8dd488eb424c3068474821319bc23783cf1e7e01d40ee81e30212450425084451d29128626b84a1145504261e781e3076e3d6c89d88511e2622fc0848a8b13c2270c53d8d75866235d28a8cb9d1b5e362c6388d670017035c005511185b20b7c6aa446fa10a11bc799c66f0cad11be842846f21163b94799446f9e7e03a423780c100ea4114842911122a2455e4068408a2a3383487251118d5640cc77290e5114e1a3c25990bd1456191c3b7cca9162206045f7446f9e7e03a4842846f0ede422c4288f33945619bc45f4b1d88a627c23b7cf33228e2034888866f163912865078a01143612843b78a28a28f1ddc8724f3390a23ccc3bb90f288df3cfc0398075208a42140a88995228e422c42890e5200a431c33788bf08de23328a3cf3f01d242148a3866f22a1454e2508a2aa2a3490458e514790a23ccc8d190f2a283468c872513f8bce419a89ac8511ba944c64f08a7b1c4e25ba880cddf0c8e362a3bfc4af0efd43e604e899a9e672a34538855514bd2c7645f8a8d14be27844e183bd1e652a1665a8bfd03022c72483d0a71d3111be4838a2a858b11bc16280ae88df11bc54249078f9e241c5894c878bce17ac220906093cf279c6438d1ea1d73d1c64881d1183d40b6816860b0c320c8a838c08124f9314e13080d718a5303e2508a07093627da557c031005e2aba236c9f914463d7c50b40c788da031a2e4cc0f0b911b16362907903862d9280ec26120e1303e607901c8b93303c69b856f1a59171e2e485c700f9086e10d92549e7b160c79e46c5838e41e2214d08d08521b12846c6331f75279e64389e6a0f32e7466481c118e1414e0998139027e2ec2821d043036246aa821ccc903762dc2643cc87225e30a40df8c24a03b15fc2b58d309e8f07140e58c329e7b15fc64a4c87836206b463845438a86286429e8a0a95d70d5464346cb81021b2a539d08d16a5298657c90791541292e5ce8c71036a347a4d0ca67151924ee49d8970885310a424849739baa344c0ca8b26922725cc53989130aae2982473c5fd149523460ad90ea919f2bac0c48c8e8fef1fdc4f188e707922682084c8cf02122342674c3571ad92de60998b7898ab098c8214b79827e30ba06ac0d519f22de46818c39001633a25c3c13b025e31524f3cc9b038630f24ced09f1e7a1bea48ac61722a523a6474891491a7234c4bd839b133924564d789e7122923a64d783bd079223a2070cb17159a0d5c58140d59e8e038406a8b869e8f33e406b8b789e8b04c461c4ed98bd20c0274ecdbd032a342a008c4af0021394629f92569ba3) (ReplayFast.packedGroup 6 0x3fb205ac641016a27344e58517139247ec35787dd104e18d48d883b3073238f44e884fb0c123c244e989c722961c0c1fe9247163d0fbe49a8485146d02d605a83ef1432282c8fd86af0cbe46c449a40b587de02d227dc4e70c6a18348e88f6f1da20c6473c43ef87de145c27d89fd14a61abc32f91b1124d13ee0ad8517073618d43e086af0fba197c71e91b11da624b2258c925140612162e290ac87df19044ff8a0d02c6466c3f2873d0fd21ec44d486f7125242b491a8a1e82c70ef44d440a18142275c050803b0c82290c1f78a5b142e28240b186af0fd618744ae43ef94b629a44b3861d0fca3a1c1f742db85be3f8212cc6610cc60c4c27d40b58c822892050c03b07d6190431c84b10b82252c4ef89dd13b618c428b8549087247ec3ca86af0ee21ec43ee921d1c7a274c2cb83fd0eb239cc7f0848504b20b6c05a80a10b85170625889cb096219044e489cd095e145c38b8a58896319042588a190736282c2e0851702b615240b185d30d5e1f7432f8e3d12be056c8b98935146e0cbc419898c8b830e6c4df89691e221d043d88425150112c632084b113fa28342a7839b1c4e2542258c4b10c7a17044a9463d8736145c30fc7171fad17062aa839b1c4e18743f2873d1e2226a226ac31f1c4e260a268c4e71f0d12c61cd849f93fe40bc4a7442f936216f451d43eb87d628641f58a1707d6118205cc3fd0c52165c25785490872058c3ca87930ee21ec43be8489090a10bc3ac84d109aa18f424f85c10db6311c68a86cd050a02e21f5c4b1148600ec2588a410bee187c33c8641141628f42cb83fd144a145c2a491fb0bfe0fac3ca46418a4220a22d2cdc91b8e131c62f44b1896228fc01d84b113ae187c2d28a5b07de28ec5ef8a0914461e5421c87710f6241ea2d2ca090aaa28ec1fe8edb23361fa43b888111dc227e22cec4b30b21137e3758e7289630ddc01d839b09621a74510851709973f147eb44b18d3a14848fc8f5b1c1e281c2aa8a3913ee0ff440f44618d3a28521f7ca0902c6288a1bbc69d13a9058e2a48162818312bc28b815b01810c7e1c9846e845b131c2628c7682c317547b64109821e040a01dc03b114d030633583a10d160da43e985dd223d00ee51780c11e260584084831f0076030483e859d0cf645b42858a0f143624ac4c289f1135612bc21b8607013a0cb430187950f261d942d28fad08c105862ce8ee482130c7c01d80c10c163fda060c59d063e00ec77281611a6a03047ba892b145226ac4aa84df021209f41e382411f723d4a084c3771c92137a060c1610b3a0c7c0608155045a042469a8a0f143643243e086af20c61f742584109945a14cc69a8377021216b41a384ba845b05540b0859d145a283c50d90c91256261473487c082c31674772831f0076058484c8a2d0cf6283c50d8985135628a47ba84af0cd60cb44aa8fcb078e21120b0cee502c2421c1e681e9045a3cec26f422d8182231c29984ca82c305940b081551a2219045078843143643243e086af0fba12c41168f0907de00b2320cd11145a286c4c2832513e117fe21c8e7123bd0c9633583248b3b00ec0b490332162137e4aa8a0f140226ac2de8a288997421c84c83a7076e0f340aa81dd0bae21ec43f8ebd10350c7e01d84cb21ca0ea481d831f0b3a40148c38693141e286c0aa83b70a16137a2cec1692009132e51590e500763fe44c284cb1dca3c4c5078a1b095e24ac1ce89f10f9a145430186410f2a1e9c2cf8a270c223c3a265d0e50076113e0b491a286c716b42e291fe807700ec4e743138cfe47220b1c15b20e900ee517803b1dda1ddc0b1428d897e1a4a0b1ca0f1356234450d403b8626273c51690e501821e7c517828d1dda210c50789ab104600ec76786090b8a3c248df867707e61e9201dc6690bfa0cc451485970cfe00ec2dd859d089e1eb43f286bd0f92132c36e403b908642b40b1892b13e2147c01d428d945e28a450789ab12aa16f442682e114020d8c18486330cee444c2dd89490bfe17f42ce87ad0fca0a3454489711e4e2712146c7a1051a207436e893b0a963c9c4de481d92da29e42a5861c851b0a3422747a19376258c7938a6e889f1e843e9844e8bff25ac4e085ff150d113e2fe8669089d1e7e40e8a2f21ca283c3cf8eed126e208e7728822926f26ac4c291b1125600ec70c850b126d20765178955130a01bc2378eb71dca1f7c7ad922513e10a363f08e2d23360a348198155103a3f0c4a2428d92c23c444dc41638a4e3a841468fb502c5235611f8e728f3f19ac4c2459d8cd21e7c356844f8b3a3bdc345422f9782235202dc02b0c1208bc2f8805b089d239e1478eb2919b03fc6534823943628b44e78d7513551dee59f8af28b8710842e1877b09590dde50d8a0f145a27c41bb8a268f9b286c49f8a0e896328b471e8a26892f458c327446f8782385c3e6431f8c423ff2189ca2d0736273a084c92b1ec627c428f912a8183229c411831f08de03040848ea722da3c4c5e684b30626208c084846f0182125c319860b0961125e753860b0cde3c6c327863522ce051e1c083ce8213208c23788e7021213a485a896e82130424411831f08de0304259814706273b94839414781de051a084c8e710460c7c23780c1119a25cc0848f37212e03fc8208323018a18dc3558fab092d04264b9846f1046233447384e90182)) (q (ReplayFast.packedGroup 6 0xe867048267240201ea1b4c9b3147a388451b423f807600f402d8369148619ec50b898b136228ec1d083cd10323cd4845823f1c7e27e45118f77086e1454257854b076a13d43ca87930f6201b43eb84b114690e8651d89b10cf625740b28e2f144612bc2a583a10dba19b43f28a351d0e180c24444b18b764142244ce9313f10e8612083c70c4e165c196865f0f8a37dc39484cf06c10da601d805b007a0da406084890d3a11844c4854b074219ac32c86288913030434e8445144111267178a2086d3016c01d80c1131a290401e805b0892145c2fb8a3d1432165c257836913651126512844582d240ca1b1c36313650f761d0898c86c726340368a3685b73aec206405b80b6290c02d8a1705b600f4222805b06c618d47ba8155079a13c452d828f095e282421c862d09fa1e542448a3a86c7285c7ba815509e2296c2578a09087218b427e87950ee21ec451f8a3b1e7241ea16dc05b1486016c50b805b12ba10bc504416592ba0f1c4d8405b888a00f401d82db0892016c50c8f7502ca40ec1c783cd210e145c50591fb0f2a1abc3b287dd1c7a0d8c31a83cd09e20f74496860509f62a3a1eec6350c1217147848e971d360f721b1d03b071e145c71e83cd210e145c49a8a37148239f44fd84e70981016e01e8f7502aa40ec1c785170076016c4fe86e108c21abc3ee8e3d09ce0d8c508405b807a3dd40b2815520760e3c1e69287051e145c278854b0f821e5435787dd1c7a016c21c862d0b8618d42448a31109e18242e28f0909623a5a2e1c03d1eea145c81d838f02aa1f0435787dd1c7a1e64377869d007628cc27385c3098314ac26045c3807a0f3484389310076139c7ba815520760e3c28b89f7013a06940fb859080b720c43008a030c6a016a258ce1f07b9112601e82db079a12c422282db0892286450591b123f61abc3ee8517131a3e442fb8a40889300f416d83cd088a1124258c3b51eed112601d84b1089246c423044df8eda1ab491244498a2e47ec357869d0fba46c44c483a1244a38f44fb8449146512c64fe82970a96180490884b112fe27ac33483a10cb10b6e222803d05b6137c5058a1912be47ec3ca87b11366109451e45b7a3ba27ea26fc51709be27f42a785b712a2249c2fc84390a2e19f4302923f0b8619743ca8ed48bf3153c21c867d0fb61f4c3c784f50cc217fc49345b7a10e42641db81550dc21abc3f5919c89bf145c33e84af0a9616dc21c91fb14b21e543c986af076e1df43ee90870f6217e44a184df12b117e61e385f9123516de2a585170cfa253c300862f0b6e24941d1860504fa18f491f8e3d0cb6280c83189eb24a63d2231ec62f0fa61f8434d83c7134916de8439099076e05542db42db888a0b6c50c803b131a282c33583a123a602d22e8d063146d0b6e222803b0c7a0b6c4fe898112a2174426889ec8ba3153c91287d30fc2269c1e3885885b7145c257854b0cc6296416d8941078e25da16dd1fb0d5e1f743ca87b10ee212bc28b867d074217449128e3d065a268c8318a3107fa39cc16d89568cc725fc2a583a10cd6196426889ea8cbf18bc1e3832d1f96463a31ec4450076118430091fb0d5e1a743ee8989244a18a626889f68c031a7450345ff8c0a39aa2e8c7dd0cd63e442e886668bf318142e1c5c3247d137e1fe84de8b87196c73545c187420c92222c03d0076111443c8a22888b00f401d84450b8111de3068476888b111401e803b10f21a744ff8a0d1442170c26889ee8b87147c21a8555107e18b44d48a1f0b7a254c1479287079a40ec7ba8635071e059424487db1c7a287402dc05b1fb63c22244c3fd0ee21ec424491271ce5111601e803b088a170643c8a24888b00f401d869d10f227fc5068a21088a0f344a989a90b7a287a222c4d10aaa260c22289ef244a1f4c3f0919b13520f1c4a991b1076a38e4494809d164d13ee2a4867d0c5213ea2dbc9fd1d7a253a224c4e70a560fd425c4445871e0e847798982883b09fc883870f0f1e38b470543df886e212c1cb805287830c2c4a8425984fe471a01ec03d00760286296882880a7196c12c403d80a6275c01d80a100a600f21bbc4910c0207b20f9ca431dbe46a450b895d1d7a288a03dc1f3020207c201ec03d04120f0422e837709ce18dc79a80c51c5e3a5435584910bde112422283df2052418403d85b70b82288c03d84e702b612f433b926b249a0d1486e8d83240232dc5b48c23198232e464e8cbb153229ac01f81330839170607e84bc8b6f1c1c0ee824b11c100f61e084e700790fae71f9198807b031474a84910b1640a425e80fd03da03fc01e43c189a238bc8d48a43142e257451189f90782145475e4053814200ec02980c181820dde06286ab009e13bc2148f291fc5030602784ef09ce17d483680370bf1014e1bb8a4106ee27641bb921d014200ec2fb8e2f13662864512833102b612bc060898d00a6257c79a89fb23421e543cc86af06261ec475b865f0cd20df47e18935146e09ec2ed83b71f9e1bec2dd83eb1479014e7178a2502b6145c2fb82810c4a0ee47a78e330cd2014c51b8e9313f5121613f86b3220d0dde050803b0d3a0ddc71789af06620ef45108f1f14290fae11f85b6816b13444fd40a187d600ec32080a1016a290c24289d689f70ff42cb84af1daa31e42ff8795016209ec3d888d5060d12165118a1702b6) (ReplayFast.packedGroup 6 0xa4c1d78ea7146a275c4c5805112650a4e8cf85cd0c1a18cc7a98493087a3e94190423383e6088414480c105261a7c7a9898b142e0c5c29f895d063e08cc4eb42938c6610f47538f151ea508fe28e8511144508ce3198e7a844307cc789836283e70a2433d80c106fa18cc1f181f3044212243058ea70a1a28344c089ed124e20dc1c783af0a7210dc04e8a130c4e08cc4a883cd250e1c7c40c8fa51d120c2484f82930b5a055450884f904463be43ca4233886e396c7698a1084430f8c2448ea71ff246c450689ed071e272c4a88539086e056c5f4870083e70304144837d07c618cc33d81f30c163a9c286838f08b60ebc11084af04660a8c40c8fa5213e10cc2d687bd1eea1e4c3cc8155047e1bbc1e389f3134601b44be43c7895e14fc43b42a3922e25347af87950c9e1e9c2dd85c50e76255a119c60b0a7e0a8c49189f504fa08cc317869b0fd21ec44d18f27048216ec7928e4485473a9c1c7860b1ebe1e54357871503420f1c48d8607013a09f48fb82a284433a9c1f1845b075e182c319916f071e14fc4c189ef1252287c04e822108da254c40c909f160111b613e8e150e1e1f8436e83c71351088611085ad2285116e753838f0a1a14fc7fc91b104b2187c4e38f5f0d5e1c5c0d04259939a13544a941f381820a241be83e303e6116c25187250d3e11b44eb89330f3246a4197825889471c941da869f0ac2231c2998a2313f211b4499809d0d5e2c940d083b71c7107ce060828906fa0f8c25181f2873702944bc839b131507ce1d880c10ac2231c319869f1e86275c8bf86f503e5128e7cd83e30d3e288c236816511650f8e70683e309131a7c50b43e39c1a111c66b903302d240e429f83b107c60e6459384890d3e27e2244c09d0d3e24ca1f1c44703ae0f8c22dc69f13150f8e29f869f13ae0c7c4ae437d851203046e8837d0512030448783e30a1a1a844ea8a210726132a1f1c28901820d8c1be890f1ff2116c510893113ee0e747af8607013a10dc3ca87650e2a3ffc1f1848912b61c7c40c8309213e0a7c11185b1146512261ce867b0c5e09f472d8e151e5e28ca22dc6a101810df6706836381821584872428986fa0a24060898d143224d4512845b0c660d8c3058ea7075e12244fd843d240e1e72244cf5f0f2a193c3d385bb0b8a167c51b43638a6a12bc288867d126a26341ce8a430cd63f3432c87d913f617442cc836288b703041be8a250512122449a8a19095e14d45208ccf088b3c4c4fd43ef898a133c631437d81820a247068935131a0e741da8a431de614744ec8fcd065e09fc3e98e2d0a260df2144c0c1052e111414489d9131a28641c9832f08b628f42cb8e0d1e2628944fd85a323c20a0433683ef12bd116e22289d9131a0cbc1c9867f1432030452084a3144a1444257853502b6089441790bb076e1efc3ca87930f321d9475b837d22e617542ed85e112be03143698fe713f60c24252845b0c920f8c2dd90a506c5128e7068289888a0a22189c31321751266023804d09310a26060921d148627644c68a190a3a0cbc1448a2502b614d485d85d30d5e0df43ee8796851327644c6832f10ce290c90e844709460a240eb895f206605548b98eb70fbe489429389fa89470304244c56124b911167fc844507bb0f7452144458182111414585611486263450c8a250cd614d432c89fb08024972224c449105200ea11fc23f1235112605a852d007508061008de2831302b48f280ae82ff41bc0c4819502fe2b5a0c4c18919190e861d08bf91a0a063458c43a1a3d206440ca8aac8313062457440c1816a00f401d836901810dde81b817d03262b521b4c3a921d1030601d80b5018200f2196cde319920624597429981960e0465340c185a2128c244844907420c8c1bb84b10182257c48b895b12a225342fd809d0a9612bc28a880f1621030633e832306d20a642608437065a285451c89310a9612bc2cb827d0c0e0302260c9a3124627b44fa82330e12090413e854b1c890cb6196891b1eaa08fa258c4b112a50dde80a870d1ec60ddc2c843698cfa28f44c689fb126a29042cb839d06d112c64c18a25144224a44d48a1f13de0e741e3893c89470eac87444898c2e14bc43e910f20521c3424844498a4a05a4896432d861619f404e8a9116220da42a5839d130108fe33e8919124e248c496832d0a9612bc2ca866d1f16180a119c9fb078e268a060ce710c0502d601d805b018200f402d823f016a08cc1d083231e9a1124244803d00b600ec11f80b504660e8422483b71e9a285c51f89b114762574499824104fa39142a58a230a463bcc4fc838f0e2112268458a1702ca288c2a58d8a889302d45214369813a10dc2514233a10e08cc84c83b7079a05a45118a430532285c1b4854b242d0da651f89b1146a28ec710895c816b08fc01d805b016a030402d803d0912016c01d836907471a744ad43698c5e0da434e8461135e152c1e3869b0fca3a1c777862886d31a7422440b5847e00ec02d80c1007a122401d83690cf229044af89350bee18941d1827d1c5e289428b84b1016a1c3c38a87db0d16196c3db8e9324d902d68ca80b4896309f431285f7146e165471e87db0b4202d21b4c03b007a421c119909902d207740aa8a19144a29044af84af06d21eb474390650b6d0e861e680c50e3e0e8440c4489879a031438f8819210e))))) (q (q (q (ReplayFast.packedGroup 6 0x152c446471390b21b7445e47118c1e3a148a690868e1f0e045cb41218aa605647d84021a21a02b405782f9004201c4090470994a21564481470582b228920a9c11102a51c0608b8e8d1879101e2038c928df7056447546f7957a30dc22a8c348deb423c75446ef8ac202d2375ca7316951b8636988c50a9a232a369c5530ab22302178ce7501d60bc2365c0af1d4601cc36543c18782249a33fc9e70cfe43ac8978c248d97443405682790046092a362c1bf21d5071e36281c7039606fc0e98b66838f1b148218c9b038e2df2362c6c50d96301c64846cb836606f45b546c5a086347a094d10d02520be235ec889079222622edc5db165d1ace15f8ea28d5b0f244a146ab8c8e23ea094c127218604a234dc65b11611a5e4fd89f90d3a27da331c4190cc51a2e0aa86c48cff06cc7a3466d81a61b2a154c5671985086e154821a80b300d402c45498a923de2333c511110d198e22a80df224a1dd425646619d8a22b232fc8a51156222445187b31141197609c8eca8cb722b434e88ae8cb30144107442f885e285a188c647062110761cb841c82cf18dc0b346498c6a3dfa2fcd0c5165215d42fc426584ca0d32321c9150e0e406a31ec15902ae2732314c6e5023518964d2849b1345187e8078cbc8b37192c90442178b36085a243c41f090d132e2658d88847f08fc864437786ee40d2304c35511bd1806680835719cd17fe0ad88f287c73c4c1f145fb9726316c0e08cb48bf33314595818118110f8e7c78f92827b04f45c38f451a0509261f19007032605f456f421d843a09222efccf31b9e190c6bd45db981a063468f45c392ba257c34f89548b6f38dc38945b1963632cc0c08bfa8b470e041d743cd879a16661478ec08b2b09e4436453d87ea12f2244d0a7091114be6368b9b1b56358c0058d868a4b45442b5856f1bb512161cb8484891b2f1c2bf85850919148e2f48f0c8a273c4c0c444f581de13d227ec4fd032605f455d44fd957a061c60f44f9806a00cc6a644f584b2418226fccf7154e315a26ac6d71979132e584819519e90d6e5d88be306b62fd218fc31f17f513164368a8488e704dc0988bb2823f04c408f43938726261202ec4731d060172244c28709120b2a08fc355023d13065f58ad922e2233a1edc3db0fe512c6648818517a5128e30c86171ec5120e2518482832312c40cb8191176512c68dd8c64894711f42408b9e893f30f467e8d0719da002c5be4493892634b420d8d228927107c20c8d24891338fc13c413d827a2de21f1cd0f07c632ea219c4331861121e20a841b1bcd0d8e1b18d9e88df010401f8b5a88db0f3c0fa44639a1632d40bc8bfc88b71c148d743938726273a227ccbb16460604600443d985630ba19fcda118c235ec19f8b9488672ecc0c68ac687c705ec59143c7964232e40bd8d0c86fb35045ee833717e90d8e5c98c5b0016356a10ec21904390cfe0058d5c863f341c0c68b1a8627303c8a942dd81ae216a16dc07523b50a8e65e900f21b10a3614586191aae35642f8427b9ba61324633425981de3e7482a42258976118c25e41a98292397c32a40b980e6205a058c56f0afe36e202dd1031cbd014602d80b900a20296168803a80a302e4052805b00a227f42a18a191d4e0e3c50982251ff206a4493867b0c5a260421a849b1c52181c04e87610ed21f843b591290e321a6c243827b05ba0edc05889511d8218d41848307053e427c11185ad14210896753838f1302182c4e583af08de42bc4a840b9817211220d4cf1313d902e641a80a5889206a429e80b9131a18b405289830a220cd41fe898681730a8c22481a90a7a158402d805101720ebc8118ea71e2e303c6e640b980b63c4c0d481ab00b61124151828d017218b429e850d044a3a9c1c782db07fa0cd44f782592382492a16dc9f5143e274c21a84af0e0246c44ac42258d4228844fb8841147102e629e89d9144a218419783930a2212bc110815b0f32089475b83b71f5245cc2ea895f147a13ec05c863514810a36151805b0a520a32151c1a90892016c22782db1e2618b429e850d1ff20c4c110833505461e52189c9ef12521f8c50f42db889e289422282210f2a1d947148ff912690a8e1fe8765125e38a44fa41a980a202944ff8a0b0892150c4bf805b1e2627ac7af86af03421a84503860b1d4e0e3c50286970b2e06a449283ab139246c424f41a99ebe1e5430381a90b4218d413e894e814b016c29491a302d20a3202dc0a51316014402d80a50d3e2632110c51123bd0296028805b0a86158487282db014a1a7c5048a1713ae28ec5ef862d063e257411089f90546142c840823e8547285c19a8f5b144508867ab924b0eda16ec3b190ad1c5224ca052c0a51416286452189d9147a19ac151822123b10b6e028805b0a860b6c34f8a09142e2f7c3168313144608fc19ac43923be3de43ca857f20d50c4e0b4842f1eea257216dc05100b615848728a0b07ba28645218a3d0a3a0a8c4fd9063146e38f43e9878f23f6417451242a389be3d5a149c42705b50a2650583fd147905960b28a4284670e5c13f809d0c0e3892110c511095e0cbc0ad8312835312bc288839d1ebe02748fe87950f32161438a86ef0caa06a41849107053e177c19a833f23c107ce81188b512f103069278a2080a3030414481f3044218cc119869f1ea6467c76983090b76) (q (ReplayFast.packedGroup 6 0x18e434d479781423b123b1c76311411d6e319860d22c23d4a143c317050e45da3aace63047109a67858fcc807300e47a0826909ce1d440a483e387c6044a3a8c4e709751c4678989f68313230c0c48adc8e1f3efc77884ba807300e4388916d075201447ba88950e1e19ec16888a7075614c4452889f112622ac7c6843704fa181c8c947119d4e00e601c88b1200a0142387c3a90f6500e63878f750e2218841d5838f200a014433d88951492224c13e8897114a3b147898f55113e22a421b80388e23401402888ac8e1f401402888ad200a01448748ec48dd7440c81346b38a7222e2293c5271215190e0ac850b0f823e644f6460182b23e622fac79b0f2d030e01b80c30ea2393c3cb42a18c161f3432a4127824e0a822ebd2671935171e0a1807c89633c1c75284b08b1732440c18bd28abb139c7c043bf877e3c0447f455b8ac2299c541853514e9149e028875a8a3b1a7c47a404f809e1d52254c5210b11006600c871089330064321405d8032017221ec0190b8d104600c87a486d300642eb431d80323f8a161c0190639083600c85f4836b00648a740638032018a01bc019006d063600c8ee8816b006476e407d80323fd2033c0191dad019600c87c2809f0064741402d803200b2024c01900f9011e0238ce50c01011e21e8c32803f006425b810f1ef9007611f8aa48033012402387fb00a200642b083690079006600e87fb003e006405a8804803300642b08810809300744014047900e007e00c8856803b013c00e81ab00ce0194023820d003e01242e4887a8093155c2a08874803f019402380670ff606ac106801d058607f443d801f10e9011e00e81ab008e01240c682f90b161484796406b95a20704550404d999a191c654401f803a06ac0338065009a011c02480f30e3613245d08855041634aa00ec06b1eb606ac0338065003e0074023804902e2082c17c418d80ce01942ae406b809e06ac40784e700320194024804705f200743fd80ab10c612cc699818d0ab61eea00cc06500d61fec03381b50ac2006434080b5041507360e68c28836b019c032821300d700643408867102a01ac3fd81b5003a007c0b880190d021bba0dac1b50a1614043fd8019036a147c28e84411c6221aa0dace3103690b0e02680491a5630f469b884710e506d60da8867058601a20dac86700d618e403280470092300c27f84990d66156c04687fb003e00740d5816f009a011c024818d14c212dc29384a90e36211c20881b503261c3a254c7fb008e012443a886903fa02745be8d2909522dda2adc5470ab621d2359c4ff23f106363fd801f003a06ac0b780470092298437584a1031a0e0484844f583722dd2161c69f003101ae023804903da206a034c03b11e9006642f801f0586007400c816f10390066737806500ce01a4161806b0032011c02481ed0ff6019c03284f504250b0e3fd82c320fa0142161c2c31cde3cb2161c6b300ce0194105804700920b0a359c06700ca082c02380491d4e0e04359481d80ca019c105881b808e01243594819990207045d348179d0e420a40ac85f0d3e210a408d09510ad0476098811c900f219c3508842900b019c032806900d6201c34e88048823011c0248a4b0822211a3f1c7e31b1d203e0328e7e8907120c92247f3a18230840dc81ad19651f8e5c4847f1b291f8653f81ee8ac7364c2b18d948aeb15a42ba8d9a8ac7158c6c847b78a6a1eda3edc44b08190e561cd8395115d1f663179236872b0e6c3ec839511351f661cd88968523072c0e28c5a819332b40e28c508127024c14880c88f9b0bb481647c9993632fc0c7819317962b8c778905b05f10f7e28a83de8f7f107c827411d84ae0d5c08e46b7883e04fc35b47bda23a2baa3dcc33300a11d160a1927884c7098c74f458181ea40f419d858088fb11f45c88db708fe36d223ec745171a11f45c74745890236c238dc85316c91bce52e87b88ccf1c6c512466580a2225a1f1c02907c517860ad86670342199435786f30bc217648c4437f877a068435786f30bc217643a2837e8f6f056c28890b88f670144458430187aa453418047ad9cc246623d5d0731f5e12823a5c8af072a225a359c2f910050eee88d83c90776276227ac0510ac200f480280b488ab11542c28d07187a0d5c676445598fa36dc1ab8d6a84b313d412c86b287b3104c22a874b07b1187e30f87568f3b1e7405a450f933a427c136916a8723143c1c847a183ba4262049cfa10126033a3cfc281048248ca056c23b004602b23cec05104d200f21d1c95d074625d434e895e87ff036423f83fe8df727a444e86fb13bd15362a687aa8f2f148c180477da2320c822a6c54d144a1564506476d88c229d2362c4e70b2115362a9854d143119fe4f386c50cfd1dae1fe85488e131db43b54305860a1c2418288150a96154c480477585ca19520a2cef1028a0d2a2d2c60f19c5058e0b189cc87df12bc52c427b8b4a0fbc13d4771822e484a384c8150e1116f645088a30b7a22aa3b6c5590ab627f23b5ca190aae282a219c7a9086612823b4c3c513651d8e1fe88aa8ec346c4449473b921a226200dc41f09c63bd400d471f8dc21b4c44747198bd217b432743df82b60f7a1f8c3f1046d18f647f88fb0d3a23f2225c44b0a1110ce0e884328807100c1a645ff8c7a17fc47240219ec60082369c6d31116) (ReplayFast.packedGroup 6 0x3da4820886d0d960bd44ea8fc514810bd6349800f06060ea47b4904105d61a8418489b3126a27644fd8485094a02743bd400f8d260ea47b49041114e00ec10782f50fee3d8c0074303a0821a3c305801524023da42f485e70bca1a4c1d4835305d6140400a92010ab6291c1ad830310da378a1adc30f00110d4e820868f0c16005490082eb11590bd617a869307520cd41078f69179a15f47df91a30f6619fc44442f5841e1a3c305869307520cd417588e91fbe34742b38d1e85d71a4c1d4868f0c3217a42f28f691d8a0bd4175803b066b1fdc40142f59d8a1a3c30c8f691ec60bd435089fb126a129428d809d16750bd634786191ed23d8c7628693075217a42f282f5060616a4187803b02de1fdc466430f83b6083a17acf631d8a25245d584cb0076083a175c6a113f6276449a89b30a36178c004830312bd033606686331c250b5e6b38d8b05ae2e72164c2c91bbe15ac6ed42c98afe15bc6f042998a8e38d2148c5c920e6229a00ec561003909d61e08a1484db04c42c0425581be0f62122c3c50f3d063e0c78462846304fc2704203875a16da0f5c2991a91062e2ff8e1a82ff14e42f0417d8a720dfa029c5dd00a504e60f28f64820f04e40c1810682f7185c24c41798a6e0cd209dc0ed08e900fe01f8c52825f023c122410d89d213ac024400f801e329a081c3f3087a16aa073c35b01ce2f941ab8bb481cf0d541a98bac814f137c0bd406380c6162202ec37d104900d601a8c67197e070c6df4035852232d40e88c228013002482d80a68013029c02e870d006a0144004908701fa1e74073870d20820b02073c1df0ce615f202ec00903de029c386803500a2421c82080e704da084c8248149058100d6053905b014e017401a870d00124064073886d198e36f40c1810d1815036e1099049009f05241a5403581b6029c0ef870d221a186c028803501ce013c081810d8292157a06dc0a70e1a014482080e70c6a01742af820721c90176004819d01fa07ba01acefb05d63aa2004c0a70e1a416c0289099079e029c88680e70276416c0f1870d00a207ac76681ab0c36031417b82ed05ea115c754805d01b60b240ce818b068a08c40869109081e04bc01a8041001233aa01ac043001234141ab8386801305f46bf8dc11b9615ec6d28035001104be632817d1875036e053813b20b6078c88681eb08ae0bb417b82d300a206ac386829724de13e406d8043025e30ec63d8c8318e631340bc857108322ee4004834318ad04be0288333025e33ec6938d2f19be106407286e3026204b4682834317b104be0288333179204bc101825502fe39043af8d50840734fc6c9830f1b1905fe0bc804309f2014419981ab04aa39043af8d4f1a9a2f842b88419068600246a240db99d635bc06d8d688277029c82d81e31932334c66580db8ae21e72053c17f0842029c13a83f1193201442608343196204ec1a38c9f04ba2b8406d83330356080c7ec86f88843029c66983f1193215c466543f184ea03a40a4821304da05fa1c3c9a9134a153c4d9417f84ea445c13a80a719323bc466988090ae6163c47a40a784ea029c0bf83f1070e230c40482a900d10e1e2c7817f814e09d4074814903c6082a0bdcd6509be31bc1ab8dac814f029c13a8b2d02f634740a480e902fe082a1b3c89102b6055c46c417f9bc61e742b78ddc814f108426080a7097e0e342f4868f070d029e21084c104ea0ccc1a3834302fe160c053880704ba0d9c77885ae900f337c0bd8afe8b5f2b3c0bd8c3a814f3bc405345838842230c154879c884309d407481490842157e136821286cf03e41aa813106ce2baa210d11704e9104e374878d00bd0cde263899684eb032c13a8151097509d606580e9042615843ce820a83bf03a40ef8e6484db15843ce426785ee4382071c26d187e0a5c1338c4504e6315c15d8c65066e09d4642807708262ee409b8c7b08421b8c06c80e316c630ec0ed90d4882703fc1a4811287ff104c1ff408d81da02346a1449f893e160c6b68ba7190236640058db887e307ac778425180560fc20fdc6990abd06566068bcb03862eea007c8f51de2083c007809b813606540dc81bd1592416c5ae41959496416c597409b9a3e30cc57681cf20b62dd2007c20f1de2200c07f88f5114e00bc40d8041013612cc0ca8d1f1a2e346c0e78133098e2dd4047816f001e1aec06f8d18801f09440078d0121f61d4c338909b04963352007c00f04c2095c84d8c2d1fba339a0cac02f03f607e40c981b91b7e292c6f090fb1b5e16bc0ca826104ae362c6b382eb0b6916be20f8dde832b01044038e5c81373bc440d88f5114e026c0ca81b91bc5026e40188a7041e207487d8ef11036010401780ff11ea347c68b8d010b5e073c098800f1a362dd4263808f0d7605c406880dd01363e247b38c2d0c6e111c78a891c801f09740078cdc8b5f425c25a866f068e251c2d78a6c903b02648db8e9c903723d46388815941e156451748119706073c6c54803841e23d445388111de2200c2f948118cfe23d2007c26104ae33d40078ce6901f03943f78807822e1aea402cbb503022b22401d05b038d1fee82d90e68f9b07145da818120b62b223e1d0790b17162c0e481c516b9162e5b581cf1849063e2c5817d031e2f123e0ca2f079226aa3ddca9514591ece48488c28f4b08c402447978f2e))) (q (q (ReplayFast.packedGroup 6 0x2d8c63280811876027c44981f911ad027e6328b63189a0dd4281816d010230ec04381b501a6224a040c0d7000244cc5dc8acf03320204838809f188a1b1c3a383a506660cf484f8c3e836b140c0b68c6518ae06d4000913317720d2c56783390332225a0dacc3b1126140c632819302972b3c8408f6281a706443a98c3f0066096c63d8647217e107c20c814a814f300c444400d989a2d8c06b808700620a5c076927318ae04dc13086b5001a42cc16e82d3043a3112006c40f036a31fc20f8c7a8003052407f91ed060600340258001210e029c0b79027011e313416382170ea6315a000c00d18ca0c0c0a480d3189a00047a88303001a31940698c4d00962b3c14e8c6f16c60b6448b90a71eee1a541cc4217860631bc5b182d900962b3c0068c65053a0374130830d0e421b2436a81d319050006181804b159e0034632829d18de03748f683330356076c5b1800105b2085c61f40d3a3da03fc0a4902701e2076c06982cf070a40ec473925108bd0b3e1cc817722da1a5404a8323065617948f540d3a366422c1cc40a783b62d8c0d58303009631bc00680a7052e2b3c0698c4d058e0b6410bc7530daa315c368826123ad029e8f68303210e0a5c0ed8b63190606ac0258acf0292397c2b08c7b090200f4336404ba3da03fc11391850112421c3fe400da3da03fc0068acf044e461404483a70ff900368f6834318ae0d1c61f825d060631bc0a482170356076c0438b630102034c0068c4d01e2397c16782970096311405382df21ea1c2c215404b81e2012c8b284e505a631fc36a8c7b027e1b243df42cf8ac2034c04081ab06660b3c36186cd013e1b5487a82d3188a45941d3803c859f097401986ff0ebe3114025840f09ca1ae409f8c7e801b085c0ed8b6301a606ac8f6834318ae0d1c61f825d06660a6c167800c842f05248138c4d01ba47b41a38c3f05360d0c62b825d041631ec0748217059e0c32181c1dd1052083a167cb6305b231bc18182cf18c90c0e0ee80ff07022f52167cc5716c6034c63d8261053a0c4410bc7230d821c9c0178b63010e028c35b814b98e612d463f410389ce1962012c3bb11bd00162c88005004a019607880e908510096319814f006e082c89f8e95060500162c8814f000a162401280370416195c03280a50296040c10b4253877a226a081c03706ce15842908f050206117481488a308b218b420787f911561d8c45288a918f215246fd8df3182203642df865c842f053c10580a51141052e2c8814f004a082c45880a58ac2029437740258b2203c4012408780823422002c591000a00963388656800b0b440a584d104e603c40328037227e1c649268f8301fa0ccc1a28f4123f21bbc2c484b708620dac012808701560e64193845924360012055c60f059d00166af8d4b1b86374c6338b271b9a094c0998004804b39b422c840d004a00ac055824b042d0dae1c291210715085e0d5880d03ea0f3c8e282d30732357c6a58dc31bae2e5c5938253042d0d9e285882886b722c42de88948607195c327860f24a10bd631a90ad216e00da179cc610c8e312202cc0591cad07ae1118cda831322c429888af0a5604f20a0c3fd0f5e109209ec69f114d02b62e488a6807342d4228800f00a200e40fb80ad027a3d8c2898bbf22da1aac0a0413d807207dc056800f00a204f425d84e711ea15cc79b413d807207dc09e80ad001e16340c4405980ee01e402c418983ee114402888f50ae6062209ec03903ee02b40078051212e04f42be88f4827b003c84b8839007102b601c81fd03ee114400780ad1ec6144c5df81410c8e45b42c68a2a815b00e40fe81f7001e01447c7858d12562614513809d04461ddc50d851502b22bfc9138ae080b3173c0a64039815a146c22885150606027401c800f0d1e179c3058059027a14140658bbf0976050432384e714f504f6349800f097e01447b184bb09ce04f47718abc827b07ac49c89ab06aa0e8202cc68f0c161a4c0078f8f218e144c55e804105ea394c2d18e57212e2ba409e8aed00ee382457a8355047a119402c836b15de1ce4179878d19b22bc217ac00f0a26431c55e868f0bce014428286c511ea26f408b8a648073003c028820f05ea47b401c42f5801e0bd2181c0ad0a36003c181836723da0d6a1b3c303015a146c0078367212e164c4954367815a146c1adc55d12550c0e0568515234624a2056c00f00a202b4181820f0073003c34991a3007212fa181c0ad001e47b417ac0510ea2083a056c0ad013a003c17a83030d260e3c89e835b218e394c61d8d0506aa246a1adc68f0c1602b404e89310976139c49586a112690c0e0078051015a027404c80090196431c43788d685eb0bd400780510eee05ca17ac0ad013a003c0288c9923460d9a056c451001e45b405682f506050d4e00783e286072bdc5df86471a5d0bd60078051202a40c45878647167502b6228800f1f1e02b40078f8f131224c41118a32815b014405690150d6a08f457f40ad95ee02b466f42eb8c4235c2007c8290d1e182c330800f0d260ea4175803b07a10bae007868f0c16179c34983a91ed2410417a83b70a020baa17ac6a113f624d44ec82330a022892175ca2113aa05fc520400f8d1e182c330868f0c161a4c0078f6906060d4c1758bcd05e90d4e4fb8a151482146c29f8de286071a3c30586930752) (ReplayFast.packedGroup 6 0x47e1038889023e23c208acb39041e2cf4073c56b007500fe13080f90082131c01d8ab901ce136401f80d700a20ccc60e40af8c3e1ee4805405f80be081c057811502da229c2b58b4682db04540a18acf015e05b42638b4682db017c0a4811502862b3c02180510666187c55b411580be081c01d8577015d039e55081e3165d02be02f8207029205445a08ab5030a229c2b38b4280bf010c0aa814900be265c444405f808605240a880af01ce010c02f856b11e9017e02180f9098e046c374878d0ac2017a073c043028605240738888815f2d0455a81851111010e0a180af0356050c0a7814902a204ac0388077022a2a8c5668ac5152e00c4482856115962b440e58ac902262b0c13080e50c8e05b40218267158105b620f86bb0aae12aa08ac1ab038a070c08a820e8227044c8104115808206ac0a7814902a204ac03b856116862ae459e8b1b15422cbc018841f022a40845888261101d04560958077052e044c588826101ca191c75f4113a1a20bb430783e6815f07040e48ad080c3044c103888902aa01c405781430292018419b80e680c304ac0a4814f028601c405782071112044c08f841f0ac2045455c8b1b000e00c40b68061162209840728eca822b04ac0a4814f028601c405782071112044c08f841f02aa15842638f95154600c40b680611586098407288011d95044e103888900e202bc0a181490ac204ac0cc81150225066620f82071112055403880af0286053c0a48561025606647ca8aa301ce03dc0c18ac704621e1436b810b066614b41da4199883e15844644191883e293a0b6c889010a158408f816d15a22ae40c18b270a5a31d41da8785066613520b6c41f02cf036424087870175047e59e84c70225045620988b681cf2b3c0c28aa280c3050c1038077029e0524751815501ce06040308f310b622eec81087fb06aa065446f40e78286081c03b814f029205440fb85611d46055408a902101ce047c87381c315a1047e0e587cc822b3a8c0aa8a9d023e3cc2073cea300ee055481080e7165e047c59440e7a4363a8c0aa80e70b62182456840e7823e1a6462188e280c3050c1038077029e05240a892010ac23a8c0c0816702da01dc751818102ce18e4095815501ce131c45b811500c1039e017812b00ee2d245db8f952042486c06f841f175a039c0218efe82cf072c0e2880520422d2208fcea300ee047c20f81670396071480b9021152d059e751807702ce2a5c81088050d3223fa0b3c0771d46293c08fcacd153e0714810921b165603840b341158c7201dc08a8181023e05b65a890212436302407381678d32238a08fc0df0dca1d7420f84ad013a235a030c6e90f1a1b9c3a7815502ce06045fb8c13169e08c48108061023e2ca20b3ca9d204248e43544113976e060456540f38b1607440e981cb16a9021e23d8405090502065b781cf184d011601c89f68053014410580e901a23d0435a807d041e15840779027020602048f690c7022600a4013819108121174125819907620ed47e4828b07aa05b40b382f50596475418280450cee0f9405380f308fa04fc24380871d95066629683528323009c0288fa307a20644001824b0b2a17ec1b141918736080c0f940818206014410580e901a23d0435a807d01de409c0c886770102066471b8ea724b50206028820f0cee158480981f9036a018410282170102369c6288bf3098e03d40e78efc842f098412e82571a7a354c10c879a840b35f41308da283f311cc8298da2836b01441079013155e19dc0da81f9083e10542118dcd172a37140e78e4f067d07e62b0846f1d9506d6028820f1ba6184c2a641998e4a00341cd419181de040c02890271e82083c35a820b00fa15741d883b50c260a2c0c89205236245dc11c83d5203d064633b925b0c2a417c16540ef80a203ba0b6c5e51db1029e0538a0682d72e043238b9482971f3c58981990bbd03be35a837281c7195c34d408d85160e2c0068f9f03ba03b4145820f04160544939910b095203b41058151011a0d2c8c2853d01dd02c62bf80b119d2320205ccc831ade0d5c6dd400d8172139c00640b98296038c14583850716448407481dd0172355c163822b07aa42848cc414b8b220032071c28b22ea3e7c071828d0b2217248a48a2e81df1ad43aa40e385160b1c8ba90770cee09c41c581dd1e82173a069c69d131903264d88a4311fa285c3108228814f282434e8a0a813f132412a408784c2095c6aa408195362d340cc8b8a8067369c62881cf171500660648da6801b0a2c8ba828d21c90006281800101a63b240a5400181a6000400c8503122231940068c3b204e03c4107814f013e05ac56784d12071003600680198002140c1c1816d18ca0c0c61d801902d62b3c10280ef057e321c172803301de038c1944033856e30fc019820501de2d8c04386391d16166c63d8f03190a12d4381825f18fe35e463b40198a060c0c48880a6801b24440fb8191014d000628189110606029c63289110a0605ac5678001187602040c88f5b207201c472b8c7b003238742c7831280030004113800d1771052e281891118ca416c567814b02d7064c1818c3a82973194626891120b62b3c14e88931ab21402069c50302da05ac84d8eb90059027e62b8c6517720d2c19c88968103140c6268c6501020a740a540818a0605b44888375189a)) (q (ReplayFast.packedGroup 6 0x1584095820702921c7c5f78d951b32006c627423b8a5a139c290823b08521a6a11dc459208e36646278d8f0fc63baa118c51702b23db427b421d9e2627c210dcf13113d0866074824722d102460f68e23012104963a2849102864574092419183220b5a10bc8111895073634587c3039a2dc2108c1c503922d8a102cb9103823162101c41f0db507ee20a841b1be60f6c6f44189831214ca0fcc3cb0ed107ce356895e83d705541db805120763bcc0da8fd1075a1a4c83e84a30a160c8c01d801103d62aac2b58573096633e20f5cfd109461a4c0da84a1037312cc2e44011818249a40088274836b083c028900503ba461a0ccc1b9157504660fe920c8173112c284844d0059021e04386570cde021c2918385071641a404380b90a460e1408a907d0b223d2c32b85c907aa34d447a867102a6030c3848a29141e28048238a768173021c29183851e6604548a64087a0fa04640cc86c5022203f40da81eb0e3244fc1c28ec9017218cc177914d049a05a401d8851022a12cc25a84e9084e19cc23882c324c20f84463845508a6021c4da40b9836a07ac38c83851d9244fc0cc80fd20fa1b1408c85a501720434190903b0b9234d470188f4817307ac327860d0e320e140da907d0d8a0c6c05c836907aa05a429940b9863607ac327860d227e1c641c281b5033203f483e86c5096619cc1ea83491c7e05a466b803b10a2231c70080b90c4907ae0cc8111006e171418d81eb070a0f54337811483d7086c3388348836b0e2c2f687190ce23b4c10d834883330d3c0cc81b5071506661a78199070a06d62f68ed3043506660cc8673069506661a5907d0b22172401d85c90b221de476488f51c060f548d88d34832344445bf82d5171105b608c88e682cf0d6c44c411f9ca2283429c8a18823709441f0411984e6117a08ac5910b9200ea085c8b104a6226207bc73b116103be01b865681c305643e4405980a2083c71b86911d4e128c4858059094101e6028807913b205cc6208c8e815f26345128a2f00c214ec0ac81fd041e0e3c05780e113f60c9452183ab02e6326a070ca2f00c20e3c05781590a223c4c1d8828b01c21f4c3c790a91416100487240e1948638f42e890e4815f0e3c49a83b5088a021629d86011ff6084203cc98d1c6e398c51b8ff1126a08ec1ce81ea80c323c447f807900c223ec47c8627010a23cc2a680af095e03844778ed507fa1e540bc87b111ea1d642dd804281c301e403088fb07d223b407088fd05a223d410785c881c30214479806111f623fc2a6807911f2222425786030d5e1fac36e87950f621e4c33e869f11ea017c02188f70b76237c33487d706b23f2a057c88900c223ec04288f30a2e144447e82d111e901e627584e900c223ec03c88ef0c6602ba03cc8f100f23c4c476806111f60b4447a808511e6210447c40af80f23c4c476806111f62224753838f05a223d4305808511e623c47af87950e2a02bc32a88d706120c74883827d11b501e647e84e700f102be1618f4a80c318e431e80610a5a21c2042c0850c7a14a4030c0611e2623b2042c8ff1cde23f404285210a39021673788fd010a23bc47f80af09721c3c478870311be23e41fe869f11ea0d9c0028c771b660d5c1aa8e10815f139c28e40859c5e01e682688f480d3053c07740618072222202fc5c509ce010e0028676807f00fc1038060807f083c01f8043028605240a885611112017c0348ab51566064455c406982aa060c2278b2103222c9a02fcaa303062b1a01fc043028605440958077007e01842b0820700d2017c5668acb15a2107c0858079152e02140b3407995a220ec17883e70bde448c2a6405f82a2053c0a1803f00c2158402f8069040e01dc0218149025601e455a8b43006202bc2678b370216038441d848b05e1038659c8b1700822a7c67f80f709021b341538feb01c2393c5a2410b80ee053c0a880710bce17a415e832b0b3619da057c1550eae1b9437486cf0e9203dc08980af0bd20af43468bc281ef2ce454f8cff090243c2057c11305e22cac23d81fa80f3053c030856100f22c540c88b1a80f303e40a8814f028600fc030856100d2010c0a4812b00f22cf455c841f09c61e0c3c286df0dae2bac08c810b165e0d5c4cd878105d22c1203cc0f900c2158402184c70826046a034cac3161a2c2c0c88b1080c30184021815100d20452030c15116720664107403f82a2018459c80610086050c0a4811f00f200fc1078149029e2ab402180af029e131c58d403f84c201e407c8043029204ac10780f7007e046c373873706da0ccc02888a281ef0d543de4079825605240a7814300f22a8c5628abf01ee0cec67887310dae042a030c07902da018402180698afe01a2030c41f01ca0524554804302aa050c0a7812b040e22240308f9516362bec02080f9098e096c7b5416d80f2010c0a7814902a22c5c55a8afd067605b4103834d11b905b60a88143159a053c58b8149156a01e457e833b1caa2cac021820f03c62a7c0058b032156199203cc16d0286053c0a88079162e2b1420f857f149e2c6a03cc16d0086018403c4199807615bc5a1407982a2052455a80e50286053c03c8199083220ac7338b3083332b3402082610fde38fc070406184c2191c072841f0afe01a409582070ffe200475f84d1052e01820b6c043028605240a88b39022a) (ReplayFast.packedGroup 6 0x8dc38390bd016226ca024d16d0c1607cc05080370426125c08a81210091030e0f9817d0186440a03ac0fb1d4e0ea4050807500e601c412a8127063a317472f83cf00f5049e07d8ea707520954133860b010a3c640938e99079d049e03a840b01421ddc42881271bb1099e0388075076e21b431a831d231509563bb821b01f63a9c1d481730142083c04286fb04ce1bcc2eb408581f63a9c1d4808504aa099e133807100ea1ddc10d8ea7075205cc050820f22da182c3198f19063a48b41e983bf0be60cd4259888084cf07cc133817d07d2058a133cea7075209561e88ea707520094133417f83e605f47a9816282fb182c794863322da104402480370cee1944090c4b32231030e30581f302423ca4319831d01863c820b1c37102c504861b8812102c713ac0888677080612f2090c53122d9021605087770242287c50d80fb1d4e0ea44e682730436047c04289a9236a1b72090c0fb1d4e0ea48b6850b04360284090816302fa00ec0bf81a1138e272c3578f5c82fb18cc0f98e2b15ca1d6a0b1cea70752086c050803b02fe274c4e4826f1395048607d8ea707521c5c090860b1e520314846412184e603ec10d8ea70752028438b8eed024214e431a916d0c1607cc4e48531138e45bc04e849b167904868b6821b02fa26b431383df0a62268a07dc21b00a20184082821b00a2058c050820f0eee0954753838f01f60482139c27303e600e448c4273a0fa07cc050892b03e61ddc494827303e624d2139c21b03e6247c0be891a8437086c45142558eee00e44c1421b8072225c10d83b7230e042a10dc0a1114e22c412a81a10d5e3d7c10d42558eee22920f9c3ad03e601447fc81630142083c3bb8039130609744c0853504a909c63bb81730316325a0f9c3ad03e5099e3bb817301421bcc0c58cc884c70284189425d814200e44c242538ac615d46cb85651b3109169328656847b1a841d6893084471d8c45141f98a8a244a0f9c039112d06960fc81f283470e4c4534163814200e47cb412785122862012c3bb17da0092082c039131903ee1e4803912ed03861ea8fa507a1035e10780ac81ab21b41e78880815f127c2b9856b01a902160b18a2480f30ee419882810d621cb41718e7706ba0d8406b82611c9501b634f83750d024874169837510da1a7c4328861136601e40d586a3050219e478887410e7e1c743d88a3d0c56090442682e11e4e16e417183f904c2105c06b81312056098c334873500da0db203cca5706ea0b4c1eb869f0d0201e40308561243a083c5318d0a80f30e3c4d980611432091451e406d8e560cbc3158281048221341708fcb1e4e16e41fc82e3237a09841b280fb01ae133420b8f6a80b30cbc1e18378808b165c31385a0807300e47c78529008a00e47c7850b1c6e0284199806d00a2083c03080af02e6062c02c81fd04a50166050833300a2286c789825c808b01b4199805900f200e402280a100a2018450d81590aa63fe44958f8f0a1618441078f1313e200843218437013a181c57187951cb21d947ea8fc080f3016403680391ff2011471b838f0666014403086a11e2601e44fb8a21010a24c203cc051014201842a381fd1ff2083c2e285ad1e1201e450f909f205216ca02cc0390a523e3a022cf8f1c6e0284199805100b100e6199806d00a2028401c916d1d4e011402cc529015d0116199806d00a2018402c8547008a3fe401c8ea7071e182c7378f1300f228744949143143e27bc313809d135238d43f487a70eca1c542cf8e29053e16ec4ff83091e4101e6030854703fa3fe4753838f00f20214300892f0d5e189c3f58299123501e605080611e2639bc753838f041e268c1e4812080b300e48b680a1066601b40288061145e28a431385291e26242c50d826713e1011601c8ea7071e45b4050833300da01440308045145e28a44e786271ae214a450d4045866601b402880391d4e0ebc1c7916d00c207f402289d90a8e02841078e6f04a90116199805100c207f4022850b065e055c7d981a30e86041437681a5013201641e98635050e0c5c15087ac80b3028410785f30a5205ca022d1b1077d00e6050833300da01440308039148228ac02280591ff23fcc4ea817f0a52288202cc06d01420ccc028820f007228ac7ef8a3300c229042a389310446338411e8077135e049c50a40459ed2011201cc0a1066601b4028820f00c200e434980790a52242c02c80e1143501e601c80a1066601b4028820f00c207f48d986a100a20184382807882f320542a08547143100e6050833300da01440308f1302f228bc4f88621007214a450d855304cf180435787eb1c6a26aa0bccf1302f21a844fd41798142014401c85290d4202ba036c0a100da39bc330406d81423c4c44f88a704ce05e445088b1114a19ec19988a31f1a12bc3c986af03421a841db88ad0d7a03dc0628ec30a1e16b444c806d1151099e2858f690a1905e645288b1114618b423d80a1114e1d8c0bc425f9a8e28aa12ec0a111ea27c451789cf0f8210dc359838880f30284057807884ab05cc0c58c9a84a7151c64d42519d221bf478e423b8c6a1dd2031c58f1f0a018c89f42098ab2154c506420780c207f450d412b944a1a7451140e393b21a744eb401b8a5a1b1400d81430d3603bc1049012803714b434d852109ce14b4362801b01c603bc074823a8037)))) (q (q (q (ReplayFast.packedGroup 6 0x3c1da40c3801e262a060c00f0a6502f66f880bd0366066205ecad1035a2b8a05cc00f0761004e2648012816302c405c81ab028a19fa058c0b1017a06fc0e58c8e817b342c0d98cb48173071c0d5905b0cfe3bc402a800f0e961c9480c889a816336fc65f81b11a2502a600780e313a9022e00780a90576022c5e140a1a1363c8a04fc1231ee219fa04cc5230116487a009c3ff002618a203ac00f025501268439099074e07740434039801e2952010d09900720124858820f1d4201840108075001e3cac0308179041e3a8404281fd20e627c450789ab12563bc43b84085827a22c203ad09900723a8402490b1041e3e8c030802102f20a3c1c690330fb634ac03a8ef120e6088a03ac2d305f2042461e82f7017233b410a821f04860d043f9404980920f548444049801e3a8401d90330b86012434f842f141101262a18a1913f6282c4d98a3d093610d431881408073003c84c850b031214cc01c8f750076012400790e50ece3dcc50540498022418c00780490cce003c11086af0fba01d45218a37126a19a491f4075801e1a7c0b281a08093003c50b869f143100e600785330312083c008850b07d2018401c8159023228045078a2f0f820fba01cc00f14461a1450d4011a1ca003e01c800f200a00e400791e7001e00e41d4821b014201240f981eb1e260a54008877712163a343d584b3021e12dc405808f00ea34a461e80110eee02844858d370072003c0f983a91e260a5457c808f16fa3a047e88085081a34ac2e48d3108fe027a042c5e50eee125203ac039001e07cc10d83a91e260a5400880611c06064c53040498072461c007401180ea003e050800f002a0b6c05880110286076403e80fd0109004604c8011001e0124050801503e6480443680c1061e02f413c40c181620264050800f002a0b6c10781f303ea26543868149010902f6050800f002a1ddc383824a81630264008800f0092028400a81f32402083c8c0886c8133003c05082db041e078c04c83cf0c6e3eea04cc21b0142003c00a82db0162052403e877710a2083c0ee803900923c4c1318099199a2cf41a181871b99026600780a101620f3c16981490426034400a82db00fa083c0f0877710a2001c0f181dd007606ac02481f3240202641318d9518fa2e9459e8db70fa23804017813104c21b3425984b70d7237fc0fd8dea81630284007820f03ba07cc0429015208a41fa042c0a10eee214410d8049217a265c298826280a7334460d818116850046007821b0142083c024801503e60b6c3bb801110a225941318053010a02c41138531040102c60fa85c721cd021610d80a1001e005416d80390292043c03e853102f60cb2029c0a10436083c0f9870d01d2076c86990e68023003c10d80a1041e00ec024801503e6480416d8777024a46040298d8b01821444008815503ea2654386814921cd014e050800f041e021401d400f8072014c00740998eee1432029c053096602c2029c05303e602642988f62813302c43bb8053101a142c05e874d1e3602640b9866f0ce606ac01c834d1c7e030c0628490818700e4199821b0eee0284428831f0efe161422a8cef187a07fc5ed40bd8132014c0aa8049043607cc3bb832310da0f3c008865281631ddc029811502e50266050877700a600ec0b940858eee047a029c053014200ec05083d10669014e0428053043602c404c8bc70ade436a04cc0b1091a086a042c1b9001e00e2029c099017a1a84029821b0eee28944ec815b010902f601c800f00a6086c0f98777014224ac4e78a1b083a14c44f8409980a6012410d877701424334515808599161614652405383e600e402480a1024e07cc04280c3013218fc323863b0e1a328c1858053020902663bb80a114361a84512405384360e5c13f81f30072003c285870d0132056c0298a6b192a2db409087410e861c548dc86ed054a10ec21c81a7017a1b343998cf10ce232ba090c21b02b607cc3868fa7076e06ec0f880608187086c02487770142433412f4085810a04140908137071e07cc3bb80a100761a8449a80c3144904de024821b03e61ddc0508931144228ac11987108243012410d81f30eee028478b812112622884515823313ed048601c804903e602840908127925608f449a41218c8e086c1cb83c6820b012405089d501f7273c35089d88187086c0ad827f14321edc3cc8eb70f4626ca042c0a103e6086c042806103fa24ac0248a2b22721ddc103863b07be0872042c21b0eee062c01c8ad3018603ec14d8c89068e0d040658bbd045e142c09b826100c20e3c01c833300921ddc340836d0e721ed40428a2113aa1a9450a83c302e90216030838f020a1a8404241058eee028434089cf0d4e0bac50d40fb83e602843bb818b1256086c0f9877700c2046449440c383e6028410d87770316323c569829d00aa130425982711e7a24aa058c1f31e263a8a01cc25d009200e44878104810b086c3bb80a11216497c0b986fb193501d610d80a10369012607d807522da142c0428777009205fc05884d7144a28f4505876b143102c6050877701f63a9c03a804902fe214412a803b0752182c32a863510da0f3c490404981f601d412a81f30eee028406188510092440c31a87f101f60dc403b821b0142095401d8ea70752021430581f30eee193c769866f022a05240a190ab069a) (ReplayFast.packedGroup 6 0xb5e16a8061020b1f0416a8061008a062c28b84f10a4e041216ac051008900068d38000835b06b4000406580ca0002168c4f3000107ee0fd8000846708cc000425184a20002116c22d000101260248000859f3c84000426784ce000204cc09900010b1e31c900080c7018c000405f80be0002052c0a50001003e31c800e83eb18e40fa42c386020002002c0050001021e043800081df03bc000404380860002055c0ab00010b063248000819b033400042bf8c7240c215ed17700010ade2fa8000850f0a1c00042b58b4a000211dc23b00010aa68468000854f486400042a59cda0002150d1b100010a7e23b80008533471400042978b32000214ac3cd00010a362918000835306a4000413b82760002144c90700010a1621480008507465c00042819f0a00020bec17d000109fe3ea800084fb3a2c000427988f2000213ac2c3000109ce31c8d9c84e318e47f4426f8c724802134d2050001098e724800084bf4534000425da40e000212bceaf000100de01b800084ab47440004249a35a0002122c3e90001090e8af80008483485400041d783ae000211ec401000108be8898000845318e487f421fa0c60002103d03f000107ce761800083c30c6c00041d58c9a00020ddc64b000106ce31a8000836318cc000419f8c1e00020ccc60d0001065e18b800083270c64000417b8c9e00020b7c6570001057e0af85610331057e44a81e1014a25520aec66b0bee08c200ec17f003a229a099cc4f195207045c4412b9cb208e2082c15f020904a60e88206811747c4045412187961f62082c5d306f6175471d40a9876e165200bc1ab025100060008a408023056428b85530f2100060d8812b0002041400889af02b2118411e8120802301840088561089206c2000ca210022184c0088017015206ac51085210e1e00041d3893102ba04cc28389af020a06c40fa809d0a3e2b3c08b876c82bb02a40d580011442148427384bb068612e433b842d0b9e1ad42c840019442148400b8e2f052626bc05481ab0e1e057408b8001020a003c3448c5f07fa28e20aec76d020902a6030801702de288200bc011135e05ec4748a21020a0f440d980a90a4238bc27384b90e1e003c381876d0662041433c811718da31a46378a9307f6130c1fe86890d061f1c3e2873f0fce1ca475a8fc31e222f5c755835f05060a140ae8885002d05ee02281b5002105be43c8010802f095c00b40b7847a02da099cf5907ea19bc25c852b002104862ac81d504521bc42ec8816820f04840838b97037636fa090cd0b16e6074c6894107837e45f202ec05d06a2225a05ec0bd034a018205ec0bd004a0a3c1c68a2f00c2083c45889b3045e286205ec061079226ac030869f07920482058c8212006041a050d117071e416c05884c121fa023c07f802d02de0284764800d0b1e042c0bd40b1a22e02c404780ff096605bc2c885c9071e07cc04380108163445c0cb838f20b6067c6a380bd03263fbc64a80df096e12cc24984070b22092447a8133098e02c426e84a70f1211ec3ae8be70ee60dda05ecd471de202f42ce88f4833f445c778905b030e02f40304197a22e0e3c778905b09fa087c04780ff02de067c55e8197159e12cc2c88acd0ada23d40df8ac91d9200340bd42279d9200320cfcef120b613f40c9819f187612cc61c8591011e03fc0b8821f186e15a47ad84b70dee27c210fcad1032630f2085c2a9021507e60fc899e8423112402240b589ce02d2106c045007a0f4205ac675048a0042032c065016906de15a834c835b17342e585c509a21b1407888e705fa166c8828f0482cf087c08c410b8af234e42c28e00810315047474079844e06c2022c045114501be0db8211010101b60368c9916f6072469c406d97fe4032022c89b0212042c44a828100de224c302806d114e0114717816680df22c4037853f0aaa156445388a1111206b4277820c80df0a5c458810b112a18bc44d81090c3a1f943f6873d00de1a744558899048201e2085c1b10216042444d91b11126090c13f8605008b0c5445288b10212134444f8eef115601143ca4243916204f4084410b9162042409e81b11162226c268889f021622ac2cb86271c5e22848cd82430fd10946002867506de13b40338656848743dc3b0423f800a06c20d7cd0b03562e4c91581af1d8e32d2049c98f012508f60fb86c484670e040438e56845f15040fe8700845b183c85b8e1304a108061008f710719089e75780868447088c63f822d1905088e1118e05099e37d2111c22d1f6d08863d09086843f289c4c282691255087610e80f10cde195c2738010843b139c869421b93e2049434f89fa842b0a74041901c840f073c27a4201851e3e820ffc2b5018907ee1e8920707a9009e01180270de9029e33c8fd2801f003c05341f5801e1a5a064c00f019107ce00787ba803b003c00e41f1801e2e8a0f5c00f0729078600783a28373003c1ee41b5801e1bba0d9c00f0c7906c6007869a835b003c32d41a7801e1c920d0c00f0735066600785c28317003c4694189801e14620bfc00f047d05f600790de82f7003c69a4175801e0e620b2c00f0581056e0078bc2828b003c4634141801e291209bc00f21e504ae00786be824f003c1d94125801e27e2091c00f10b9048600789b08233003c5164109801e22ba082c00f147d038e0078a22818b)) (q (ReplayFast.packedGroup 6 0x1763208084809322c409e8641114622943cb804500ba224c024889709a222c4257854b113e3bbc3c98899014e22aa02ec64106ce017430288b10f2e228c45288a1095e29641db80f7036613ec455405d8c820c543cb84d11162011413188a3114a227c4548eef0cd21abc2d387eb071e40ec44a80f72011016634e80c8806701847468e02803b00740198011213647b47bb8f9f24a21bac26d805101ee0172019c01d01e200cc0b68384806700cc07880da8067013c2b08210806319040b9401d83ba083c3208e811cb2409c0a886b51e823b24018826f0dd6010c26881b3003a0aa4723403183ba3d047648033058e00c41778fba8067065c1ea403183ba083c3208e8101e2448476490cb00c200cc813815105fa3d041398305080a2e5c6e48d5f1ba63014633827b082a00c407a811d06ae02cc4db40538292409a026d11904ee05ba01fc5170a3e27ba01ac0370ced007615b81d50475006e07980d28033001c164803a802f03a400b848f0126404200bc5e70bde0bfc8aa4007809a018400381c50396007435a8029002e416c0ef911701d2082c01f8797030220145db81130c8e2eba00bc01d003200a4030804d000e07140e480ad00e6005c81382c702920bbc3cb8b4904b2006a00cc007009a018400c912d0e1100a600e8061009a001c00c806d01ad006e0c08a968033018437082090e09005e5b0864716b1001e00e90130032001c0308017006a0284039401980c20134003807320b6006400e8181222e065200ccad103862cba00bc01d00c2001c03980e920b601341c780c7008a061c02f400780a6013400e80170d6a001c1c7801920b603a488b92710226082c01f81870052006c14e80b111260ccc00680108037006c1b38d9a8053061c1c78bfb17de0a7410a889305a600341e94019800e013400e80610032060c0c380588033001c1c78fa30089001e00e8f41000e014c26b804d002e15840308019005208fc3cb82050cee011422e82a9208e228438d81c1010606b45c4405980d63b9c03340298032007435a8f41000e014c02680170ac20184014806b01da3b9c03e8e4d20a6019c1028031030a01bc23380e518ce2d9463e82c5083e036402c813304c23b2a072c46701da15840e08b97058a020c5c4805985de0aec88140298032007402984d7009a005c2b08061005e06040338149204e00a40998b8506660394102834300b20012072c007027e09841b680830e6e1adc63e406796a607045dd4019803a1ad40038053009a005c2b0806120b603a488b92710226082c829803f005e00642d881810ede2eec06e8261217a107c03340198032028600b801d01d2082c3cb84d1020a058c0624019803a013482d80e9041600fc0299271222e1ad4089800700c2360400c8c6704c203e40898d8101ba30148778dcc8107098409f81c1174a107c07280678d76045c6fe405f8306028455c4053803a1ad47a0805300ce19bc45f816e80a7013400e810700be046c778805280bf37fc026801d020e2d0c0418f41002e158411f87970cee134402f86630b7637b48ea9029220a0a9c32f411b809a007403081071902014c0e09117174d041e35a8f4100c201f482d81431031018e031829e809b041c00e86b51e82005c666804d06ce1344669858700be010c0028cd11966107c22e8123204e06ec0a1814904b230a457180df17963c1413683f72052441465082b90235048e666858719a2107c09f8561050232a428480e504c23b2c3c587f9024620f42e0882c809b041c0268107003a0afc813872f0452052409483d1004a3322094d0990716030c0ff8d20820f005c8ea854c81af090438440ada0260072036d033043100763628017803a416c10781071de2005c036890b20e501b60838fbf01ad007610781071f7e02b400e8061041e071c00b81071f7e03041078ef100da41fc839406d802e041c7df80c1041e3bc403084bd20fe0894234848d01c2154200ec017041e018400e806c820f04dc030820f002e041c03082f901720f540fd82ed0501041e06081451011005e284820f088e005c03080b905f22f9c09b8280802f3efc778844708820184809801703f20a4207dc135025a30ca079c0fb02522d740de8c3280e703cc0e6400b80e2040407680e901e201cc10781ab0076049c0c48489049621b48a8856f18d635845cc8d85001636a2069c0d3149503361c083a7033e0a2c82d81070bd6055c06685b51ee201cc11782bd04fe04aa0abc197050e09241178e6082730e0482d8226820f0a2c13e81d70401013e397804f204d04160cf82a10199034e42490ec8187034c06140b98cfe07bc030401185aa004405c820f02e6148402281050173055c05c82d5002201140d08061020e480c09c905b01fe10ca0abc2d507a104660cd90d681f704a40df81d316ad00460ab80fb03d602e459980110231055e36280fb81f60b5410785610419041608182d50b12083a07dc1eb008a0b5403080b90052050c01a4059982a191c5f840118022286c4e782d5008a068c4c28a2f00c2055c02c8eb70fbe48947ad821a802303ec34f804505aa018407d8011139d03ee16a806102b203ec351810482b305844bd804503160b54030815913c614ec19289c70cd6087c4f285fd046227720b0c98d008a062c28b82d500c2056433582d70a76174c91881610721) (ReplayFast.packedGroup 6 0x1282006c00300023b2412f822f0502023c1c0808701fe08cc0b8814d0a0216ec285805d02cd002600080610d8a000c00680191de2395c038801b020a002200cc061001a00040018019018a0334746801a80331b140068f9f000201840d380bd0f52022482d8e4300e206ba009c045194d003684386c5001302f403080010d8a000c746801b013600240cc812f05020122004c0011d1a018410d809d123624ac0408926800f0a841ea4001800600340018001033e00240038013003210fc1f68fbd1e7e12f200cc001000e083c028822100420f3c0008007041e0144110802110da006400180310046004c01b846b047a0024015401980260004003820f00a208840188009003200b4013822b00da062493280568033004c00380030002067c2218fbd1e7e0062016c013000e083c0288003005a1f2c8428f3f050204ea01bcea10025008e0098ecd006e008c0008007041e0144110800900cd00de0188003002608f4003820f00a20004110802100120f3c436802b90a2439a011c0230002001c10780510006067c018800900560b32011c007041e014400492650696001c9328001041e014400481b680270004003820f00a2088401083cf10da004c84280188027000c01180130181008e011803702820004003820f00a208840108009079e21b4862403780460004003820f00a20884010800900060f3c436803b0bf24214140850480470004003820f00a2088400a82db004201f4886814308d9008600182a10001001e00080370006067c01880070be2008414040078002001c0289099000617ac0d981f1004500de000800700a242640188003047a00dc0d9845b007900de00182550043000c000800700a242640cb80208047002443683cf09610086000800900060a6401e886d0116063a000c00900060004011800700a2029409380370042032a01bc00700a200040938f750006029402d803102b6078c00a8023001200dc0328281004214244288996806f000c00380a500a200040938009004212ea011c0070012000c02880a5006e40548998883004600541a6821f046d00de00180a50076042c0008003014a00fc02840018012016402a819d0e1a00c401b838b000e000c031836f06e201ac07790a30002099c1e7818e80d7096436c926080c700241a5803680b3016401b8009005600c41c58063000606cc02c8037006200241a59265209203a47584059836a001a01bc051000d00c60048003006200dc04c8054806f00dc0628003013200c400480cb0d8a00dc01fc021024d00de01885ef0bda000c15a81d7006e0acc01ec009079e21b42f94037800600c40048055055a0ac416840318012000c0038051014a00c401b803f007900de01b80318006001c05280310012001c0288003014a016401e406380120f3c0ba84c480b349941a5403fa4ca3f1a01ec003051900de00182ab051900c60938003051e016c146400980060024006c0a5000d002600380310a1217ac2f38051022240cc001800d0012008407e803d012200dc141403d83da02e405f83ce80630144004810f01820034001802101fa1f840f683cf1c460bec12a400d8012000c0a482db002a397c03e8031001a0302018c1491cbe000c009c2810a11003e001867102dd003625b8278801300240069277036a0024773800c8013001c0da80fd001207b40034009801a44340048ea102fd0036009800f000600341218ecd09a5004e2c7800f80060034031800d000606647f281a8801b001c007800d0d0d003e0da800d0076052472f8503001e01440d5800300260a144289135168e061c66940138006087407e81491cbe0d1c1a18d730426094c14280d110a22d1c6418e011c0a2ea46a8802f0536080c00986c31bf2028c3818dee801f140c01f80e30a2a0492006c0090a0606d40a24003826e19040018017036a001c0aa8e811cb203fc6a1802d011e1b1427381f7029247b481385891e820164039852b001a07d42048935092202740078305093a2cf2001c003026e005e01885610079000e09b806f026e158422481370c82001c35a8e59002e01a40358623048e18dc24a80751eee04e476481a7046a000c5af80c280eb005c0fb838f000e055409b864100e901ae00b800702aa04dc0fb864100d60e3c03ac0750186016403080c902ba2862035c01700d204dc32080071cb207640aa86b500c207dc035801d00b206e2035c08d034e08d4179806b0185005e09b8641000e3a047a080790c4649c4123863706960d342048e3f1f5e0e9c138801680f33d0435a80730696013c1b8807d0ce2052a039c1370c8201d40038e5903b21ad40308faf074e0afc32281a52202154c92c821680df1644273813680db005416d807d0292019a005c1dd016a002c79f402b81da41241a540278056009a035c7f5039e05aa033c88302c9017e0be8850806300c4003405d8b9212cc085404980c2006c09b825d048a027a022cf37037e074408c4029821222c409e8797008a0d9c02482a1005206c4116404580ba22943cb836709a2011402f828f009222c402e86d31146227c77786af0fba1fac03388a904c61af43894067808a38f41c7839f071601e41c2405f912a134402f88a30092018445881210fca3a1c905889e80bf01744524029916201240308895079601743cb88a30052055475e80b71175))) (q (q (ReplayFast.packedGroup 5 0x3a008c00d0002002c0018069029e02d4002905902d201341288e5f05820a140af826b001f21440c84005816a000c002820e801b00040a4800b000600340da816903b6005472f8295050a057c428824d03210036000814900160874001805320b2083c1428297000a3d84320826b0b760c140c891148017000400180110016003400c825700950036000800d002e004400180130032076412b830f002a397c109800f002e006c01d81ab00060b04133824d0a49004e009800b000612cc28085e70bd619bc0bd4019802e006c01d805d0015004e000800b01fe05dc047809700060a9400c80170006000400580ff02ee025c009829f0282023c03f800d003606ac080803b10a22d1c6dd8e0119062ea401780df02620a4c2418df9007202ec11186cd0cde31547034019802e000c000800b01fe05dc04b8013053e0504047809521f61d4c0558175054a44d2009c0010e0e002c00b8011000603040cc801e8017005c005801b001a000c3398671022a397c0b7400b8016004400981270695002e001800b0036006401d800d004200d40018267110100860108001001a04040d581e9015d008685580108033002c00d800d0022000400181d904ae0c3c00a8e5f007606ac008834b0006049c0c481f3049621b4292400b8036000400c800b0032059400d80190076000400681010312049c0d580110666000c010802309fe075c43683cf0bb62b9c1278571008e30cc1518bd28047006c00c802100020034093800300be13a413a8023028e07a40d983eb050d008e00680110006176c13387a50699008600d80190076062479b818d023d006e107800680330d2c008400d80220dc4006812706960444008400d801a00441b88111002706dc1a5400d802e13ac0068007000601dc000803b002607940f382c101a9004e008837102a5003600883710002000c0ec825702a20524187820f215600441b881ab015214bc07391508013000c337816e800f001c1e880070002002407f92031de2006c0304009800e0f440048007000205cc03086c50006006c82d801309fe003400c87f70ce2176c3d481f9024e008c0cf82ce80330034000800702e60184004801b20b6004c27f801103fa204c00c809b0f522f4c61983410082337401180fb185a037412d8020804700040018ead0b6a0b9c13e81268043337468b800120b600441998f2300060c2459a904b0dc60b4c1278ce68033001c012400d8002001c0b980610012006c82d801309fe0044047800306960d3409381d7055e09fc06740099d1a0002003c0030012001c001800100120e0404381a700661b1400080090702416c030800d02f2) (ReplayFast.packedGroup 3 0x340ee8641041d004e0018001001a0774005800f07060b0c35a83811cc6092a008c001001a0774107800f0006040c8f682470c820a040708e8102de081c25e400f8016000400681dd00060f541c0804f003a065c0d3400d80160004001800d0022003c0788013061e083c00a80510442239c190834d036638fc1834013801e002c00180a5204e05440d68042801f0044006800b0002000c0b7800f002609a400c9087002e0d3200cc0010006003c268918504d2004c35a828d00160e14062819f0596190480f8238802f48bc3208e58802706d4007c00305020044006800b00020c3c10782a5051201440b4815f04ca)) (q (ReplayFast.packedGroup 2 0x140008051000d0006002800b000600041d380868003000c00680090002064c0f08005021a0452000c00d0016000c2248001000a021c1c0910300f603ac02e877c80130034002800902290036003800580160004001800d03ba0e041c18005001e00441a58349222e38fc1614011802a004400940158002) (ReplayFast.packedGroup 0 0x52))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25539 : (runProg 6 (evenMask 217) (s25539,get4 s25539 0) p25539).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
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
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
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
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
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
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h32 h64 h78 h96 h104 h106 h111 h123 h124
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u127 := (R u124 (R u123 (R u121 Z3026 121) 123) 124)
  have u115 := (R u124 (R u123 (R u121 Z3027 121) 123) 124)
  have u107 := (R u124 (R u123 (R u121 Z3028 121) 123) 124)
  have u91 := (R u124 (R u123 (R u121 Z3029 121) 123) 124)
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s25539 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4071 u32 32) u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z780,(R (R Z5601 u32 32) u96 96),Z780,Z780⟩,⟨Z1788,Z7132,Z1788,Z1788⟩,⟨(R u53 Z2760 53),(R (R Z7837 u104 104) u111 111),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4672 u127 127),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u53 Z1038 53),(R (R Z5831 u115 115) u127 127),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1986,(R Z7284 u111 111),Z1986,Z1986⟩,Z3158⟩,⟨⟨(R u65 Z424 65),(R Z5003 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1178,(R Z6803 u111 111),Z1178,Z1178⟩,⟨(R (R (R Z2342 u105 105) u111 111) u125 125),Z7435,(R (R (R Z2342 u105 105) u111 111) u125 125),(R (R (R Z2342 u105 105) u111 111) u125 125)⟩,Z3493⟩,⟨⟨Z657,(R (R (R Z5343 u32 32) u96 96) u107 107),Z657,Z657⟩,⟨Z1476,Z6972,Z1476,Z1476⟩,⟨Z2472,(R Z7649 u111 111),Z2472,Z2472⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4318 u32 32) u91 91) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z864,(R (R Z5628 u32 32) u96 96),Z864,Z864⟩,⟨(R u4 Z1837 4),Z7177,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u53 Z2808 53)⟩,⟨⟨Z250,(R (R (R Z4827 u32 32) u78 78) u96 96),Z250,Z250⟩,⟨Z1098,(R Z6728 u111 111),Z1098,Z1098⟩,⟨Z2038,(R Z7317 u111 111),Z2038,Z2038⟩,(R u64 Z3272 64)⟩,⟨⟨(R Z540 u91 91),Z5107,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R Z1229 u96 96),(R Z6842 u104 104),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u106 Z2375 106),Z7459,(R u106 Z2375 106),(R u106 Z2375 106)⟩,Z3545⟩,⟨⟨Z674,(R Z5424 u91 91),Z674,Z674⟩,⟨Z1519,(R Z7019 u111 111),Z1519,Z1519⟩,⟨Z2583,(R Z7691 u104 104),Z2583,Z2583⟩,Z3775⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4442 u32 32) u96 96),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z935,(R (R (R Z5649 u32 32) u96 96) u127 127),Z935,Z935⟩,⟨(R u117 Z1905 117),(R Z7212 u111 111),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u64 Z2876 64)⟩,⟨⟨Z316,(R (R Z4868 u78 78) u107 107),Z316,Z316⟩,⟨Z1119,Z6751,Z1119,Z1119⟩,⟨(R (R u106 Z2188 106) u122 122),Z7360,(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,Z3373⟩,⟨⟨(R u68 Z574 68),(R (R Z5195 u32 32) u96 96),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1325,Z6874,Z1325,Z1325⟩,⟨Z2408,Z7513,Z2408,Z2408⟩,Z3594⟩,⟨⟨Z716,(R Z5488 u91 91),Z716,Z716⟩,⟨Z1568,Z7057,Z1568,Z1568⟩,⟨Z2673,Z7744,Z2673,Z2673⟩,Z3830⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R (R Z4465 u32 32) u96 96) u127 127),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u4 Z987 4),(R Z5737 u127 127),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1949,(R Z7251 u104 104),Z1949,Z1949⟩,(R u57 Z2926 57)⟩,⟨⟨(R u4 Z351 4),(R Z4959 u91 91),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1151,Z6775,Z1151,Z1151⟩,⟨(R Z2267 u60 60),(R Z7408 u111 111),(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3424⟩,⟨⟨Z637,Z5261,Z637,Z637⟩,⟨(R Z1367 u59 59),(R Z6911 u104 104),(R Z1367 u59 59),(R Z1367 u59 59)⟩,⟨Z2454,(R Z7599 u104 104),Z2454,Z2454⟩,Z3671⟩,⟨⟨Z737,Z5568,Z737,Z737⟩,⟨(R (R Z1706 u105 105) u113 113),Z7091,(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,⟨(R u53 Z2735 53),(R Z7788 u111 111),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4120 u127 127),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z793,(R (R Z5606 u32 32) u96 96),Z793,Z793⟩,⟨(R (R Z1815 u107 107) u115 115),Z7140,(R (R Z1815 u107 107) u115 115),(R (R Z1815 u107 107) u115 115)⟩,(R u117 Z2780 117)⟩,⟨⟨(R u65 Z206 65),(R (R (R Z4738 u32 32) u78 78) u96 96),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u117 Z1056 117),(R (R Z5846 u115 115) u127 127),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2003,Z7293,Z2003,Z2003⟩,(R u64 Z3174 64)⟩,⟨⟨(R Z462 u42 42),(R Z5021 u107 107),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1182,Z6820,Z1182,Z1182⟩,⟨(R (R (R Z2347 u105 105) u111 111) u125 125),Z7442,(R (R (R Z2347 u105 105) u111 111) u125 125),(R (R (R Z2347 u105 105) u111 111) u125 125)⟩,Z3503⟩,⟨⟨Z661,(R (R Z5348 u32 32) u96 96),Z661,Z661⟩,⟨(R Z1497 u125 125),(R Z6979 u111 111),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R (R Z2501 u104 104) u111 111) u128 128),Z7656,(R (R (R Z2501 u104 104) u111 111) u128 128),(R (R (R Z2501 u104 104) u111 111) u128 128)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4421 u32 32) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z888,(R (R (R Z5633 u32 32) u96 96) u115 115),Z888,Z888⟩,⟨(R u68 Z1854 68),(R Z7185 u111 111),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u53 Z2818 53)⟩,⟨⟨(R Z275 u78 78),(R (R (R Z4832 u32 32) u78 78) u96 96),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1103,Z6734,Z1103,Z1103⟩,⟨Z2053,(R Z7340 u111 111),Z2053,Z2053⟩,(R u64 (R (R Z3289 u32 32) u60 60) 64)⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R (R Z5119 u32 32) u96 96),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨(R Z1233 u96 96),(R Z6850 u104 104),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u106 Z2380 106),(R Z7465 u111 111),(R u106 Z2380 106),(R u106 Z2380 106)⟩,Z3574⟩,⟨⟨Z678,(R (R (R Z5435 u32 32) u91 91) u96 96),Z678,Z678⟩,⟨Z1533,(R Z7031 u111 111),Z1533,Z1533⟩,⟨Z2602,(R Z7699 u104 104),Z2602,Z2602⟩,Z3782⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4447 u32 32) u96 96),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z966 u115 115),Z5685,(R Z966 u115 115),(R Z966 u115 115)⟩,⟨(R u117 Z1913 117),Z7228,(R u117 Z1913 117),(R u117 Z1913 117)⟩,Z2882⟩,⟨⟨Z329,(R Z4881 u78 78),Z329,Z329⟩,⟨Z1124,Z6755,Z1124,Z1124⟩,⟨Z2198,(R Z7367 u111 111),Z2198,Z2198⟩,Z3382⟩,⟨⟨(R u68 Z583 68),Z5228,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R Z1336 u89 89) u122 122),Z6884,(R (R Z1336 u89 89) u122 122),(R (R Z1336 u89 89) u122 122)⟩,⟨Z2412,(R Z7525 u104 104),Z2412,Z2412⟩,Z3613⟩,⟨⟨Z720,(R (R Z5510 u32 32) u96 96),Z720,Z720⟩,⟨Z1572,Z7064,Z1572,Z1572⟩,⟨Z2705,(R Z7751 u111 111),Z2705,Z2705⟩,Z3840⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4472,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u68 Z1004 68),(R Z5794 u107 107),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1967,Z7258,Z1967,Z1967⟩,(R u57 Z2951 57)⟩,⟨⟨(R u68 Z365 68),Z4975,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1160,Z6782,Z1160,Z1160⟩,⟨(R u124 (R u106 Z2282 106) 124),Z7418,(R u124 (R u106 Z2282 106) 124),(R u124 (R u106 Z2282 106) 124)⟩,Z3430⟩,⟨⟨Z641,(R Z5291 u127 127),Z641,Z641⟩,⟨(R Z1418 u60 60),Z6922,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2459,(R Z7619 u104 104),Z2459,Z2459⟩,Z3679⟩,⟨⟨Z745,(R Z5586 u127 127),Z745,Z745⟩,⟨(R Z1736 u42 42),Z7109,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u117 Z2741 117),(R (R Z7805 u104 104) u111 111),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4143,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z808 u78 78) u96 96),(R (R (R Z5619 u32 32) u96 96) u107 107),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨(R u4 Z1822 4),(R Z7155 u111 111),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u117 Z2784 117)⟩,⟨⟨(R u65 Z213 65),(R Z4754 u78 78),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u117 Z1065 117),Z5981,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R (R Z2025 u104 104) u111 111),Z7298,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨(R u106 Z482 106),(R Z5035 u127 127),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R Z1208 u32 32),(R Z6826 u111 111),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2352,Z7449,Z2352,Z2352⟩,Z3528⟩,⟨⟨Z665,(R Z5383 u107 107),Z665,Z665⟩,⟨Z1505,(R Z6989 u111 111),Z1505,Z1505⟩,⟨(R (R (R Z2505 u104 104) u111 111) u128 128),(R Z7673 u104 104),(R (R (R Z2505 u104 104) u111 111) u128 128),(R (R (R Z2505 u104 104) u111 111) u128 128)⟩,Z3735⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4428 u32 32) u96 96),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z901,(R (R (R Z5638 u32 32) u96 96) u115 115),Z901,Z901⟩,⟨(R Z1865 u104 104),Z7192,(R Z1865 u104 104),(R Z1865 u104 104)⟩,(R u53 Z2822 53)⟩,⟨⟨Z281,(R (R (R (R Z4837 u32 32) u78 78) u96 96) u127 127),Z281,Z281⟩,⟨Z1108,Z6739,Z1108,Z1108⟩,⟨(R u106 Z2173 106),Z7349,(R u106 Z2173 106),(R u106 Z2173 106)⟩,Z3339⟩,⟨⟨(R u4 Z554 4),(R (R Z5123 u32 32) u96 96),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u57 Z1248 57),Z6858,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u106 Z2391 106),(R (R Z7476 u104 104) u111 111),(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3582⟩,⟨⟨Z708,(R (R (R Z5441 u32 32) u91 91) u96 96),Z708,Z708⟩,⟨(R (R Z1549 u78 78) u96 96),Z7042,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R (R Z2611 u113 113) u122 122),(R Z7712 u104 104),(R (R Z2611 u113 113) u122 122),(R (R Z2611 u113 113) u122 122)⟩,Z3789⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R Z4453 u32 32) u96 96),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z970,(R Z5717 u107 107),Z970,Z970⟩,⟨Z1924,Z7238,Z1924,Z1924⟩,(R Z2907 u128 128)⟩,⟨⟨Z334,(R (R Z4888 u78 78) u127 127),Z334,Z334⟩,⟨Z1128,(R Z6761 u111 111),Z1128,Z1128⟩,⟨(R Z2210 u59 59),(R Z7389 u111 111),(R Z2210 u59 59),(R Z2210 u59 59)⟩,Z3388⟩,⟨⟨(R u68 Z590 68),(R (R (R Z5238 u32 32) u96 96) u107 107),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1340 u122 122),Z6896,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2416,(R Z7561 u111 111),Z2416,Z2416⟩,Z3635⟩,⟨⟨Z724,(R (R Z5515 u32 32) u96 96),Z724,Z724⟩,⟨(R (R (R Z1602 u91 91) u96 96) u127 127),Z7072,(R (R (R Z1602 u91 91) u96 96) u127 127),(R (R (R Z1602 u91 91) u96 96) u127 127)⟩,⟨(R u53 Z2722 53),Z7759,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3868⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4512 u127 127),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u68 Z1012 68),(R Z5798 u107 107),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1971 u104 104),(R Z7262 u111 111),(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u124 (R u123 Z3087 123) 124)⟩,⟨⟨(R u68 Z377 68),(R (R (R Z4982 u32 32) u96 96) u107 107),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1165,Z6786,Z1165,Z1165⟩,⟨Z2295,Z7423,Z2295,Z2295⟩,Z3462⟩,⟨⟨(R Z647 u78 78),(R Z5297 u127 127),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u124 Z1436 124),(R Z6929 u111 111),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2463,Z7633,Z2463,Z2463⟩,Z3684⟩,⟨⟨(R Z755 u111 111),(R (R Z5591 u32 32) u96 96),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R u106 Z1746 106),Z7116,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R (R u117 (R Z2752 u113 113) 117) u125 125),(R Z7819 u104 104),(R (R u117 (R Z2752 u113 113) 117) u125 125),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩,Z3892⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4202 u32 32) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z840 65),(R (R (R (R Z5624 u32 32) u96 96) u107 107) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1831 4),(R Z7161 u104 104),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u117 Z2788 117)⟩,⟨⟨Z228,(R (R (R (R Z4800 u32 32) u78 78) u91 91) u96 96),Z228,Z228⟩,⟨Z1087,Z6719,Z1087,Z1087⟩,⟨(R Z2029 u111 111),Z7303,(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R u64 Z3221 64)⟩,⟨⟨Z514,(R (R Z5075 u32 32) u96 96),Z514,Z514⟩,⟨Z1215,Z6835,Z1215,Z1215⟩,⟨Z2362,(R Z7455 u104 104),Z2362,Z2362⟩,Z3534⟩,⟨⟨Z669,Z5399,Z669,Z669⟩,⟨Z1509,(R Z7003 u104 104),Z1509,Z1509⟩,⟨Z2560,(R Z7679 u111 111),Z2560,Z2560⟩,Z3741⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4437 u32 32) u96 96),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z914,(R (R (R Z5643 u32 32) u96 96) u115 115),Z914,Z914⟩,⟨(R u53 Z1885 53),Z7197,(R u53 Z1885 53),(R u53 Z1885 53)⟩,Z2859⟩,⟨⟨Z302,(R (R Z4850 u78 78) u107 107),Z302,Z302⟩,⟨Z1115,(R Z6745 u111 111),Z1115,Z1115⟩,⟨(R (R u106 (R Z2183 u105 105) 106) u122 122),(R Z7356 u104 104),(R (R u106 (R Z2183 u105 105) 106) u122 122),(R (R u106 (R Z2183 u105 105) 106) u122 122)⟩,Z3353⟩,⟨⟨(R u4 Z561 4),(R Z5158 u107 107),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1300,(R Z6869 u104 104),Z1300,Z1300⟩,⟨Z2404,(R Z7483 u111 111),Z2404,Z2404⟩,Z3587⟩,⟨⟨Z712,(R Z5457 u91 91),Z712,Z712⟩,⟨Z1564,Z7049,Z1564,Z1564⟩,⟨(R Z2639 u59 59),(R Z7724 u111 111),(R Z2639 u59 59),(R Z2639 u59 59)⟩,Z3806⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4461 u32 32) u96 96),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u4 Z980 4),Z5725,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1942,(R Z7245 u111 111),Z1942,Z1942⟩,(R (R Z2911 u104 104) u128 128)⟩,⟨⟨(R u4 Z341 4),Z4913,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1137,Z6769,Z1137,Z1137⟩,⟨Z2247,Z7400,Z2247,Z2247⟩,Z3417⟩,⟨⟨Z603,(R (R (R Z5242 u32 32) u96 96) u115 115),Z603,Z603⟩,⟨Z1352,Z6905,Z1352,Z1352⟩,⟨Z2420,Z7584,Z2420,Z2420⟩,Z3644⟩,⟨⟨Z732,(R (R (R Z5520 u32 32) u96 96) u127 127),Z732,Z732⟩,⟨(R u1 Z1663 1),Z7078,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2728 53),(R Z7779 u111 111),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3876⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4594 u107 107),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1018,(R Z5818 u115 115),Z1018,Z1018⟩,⟨(R Z1976 u104 104),(R Z7275 u111 111),(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4986 u32 32) u96 96) u115 115),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1174,(R Z6790 u111 111),Z1174,Z1174⟩,⟨Z2319,Z7429,Z2319,Z2319⟩,Z3471⟩,⟨⟨Z653,(R (R Z5327 u32 32) u96 96),Z653,Z653⟩,⟨Z1470,Z6941,Z1470,Z1470⟩,⟨(R u64 Z2468 64),Z7645,(R u64 Z2468 64),(R u64 Z2468 64)⟩,Z3692⟩,⟨⟨Z759,(R (R Z5596 u32 32) u96 96),Z759,Z759⟩,⟨Z1765,Z7124,Z1765,Z1765⟩,⟨(R u53 Z2756 53),(R Z7827 u111 111),(R u53 Z2756 53),(R u53 Z2756 53)⟩,(R (R (R Z3999 u32 32) u78 78) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4072 u32 32) u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z783 u32 32),(R (R Z5602 u32 32) u96 96),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1790,Z7133,Z1790,Z1790⟩,⟨(R u53 Z2761 53),(R (R Z7840 u104 104) u111 111),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u1 Z180 1),Z4679,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u53 Z1041 53),(R Z5834 u127 127),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1995,(R Z7287 u111 111),Z1995,Z1995⟩,(R u64 Z3170 64)⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z5004,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,⟨Z1179,Z6813,Z1179,Z1179⟩,⟨(R (R (R Z2344 u105 105) u111 111) u125 125),Z7439,(R (R (R Z2344 u105 105) u111 111) u125 125),(R (R (R Z2344 u105 105) u111 111) u125 125)⟩,Z3495⟩,⟨⟨Z658,(R (R Z5344 u32 32) u96 96),Z658,Z658⟩,⟨Z1487,Z6973,Z1487,Z1487⟩,⟨(R u64 Z2473 64),Z7650,(R u64 Z2473 64),(R u64 Z2473 64)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4369 u32 32) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z882,(R (R Z5630 u32 32) u96 96),Z882,Z882⟩,⟨(R u4 Z1838 4),Z7178,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u53 Z2809 53)⟩,⟨⟨Z251,(R (R (R (R Z4829 u32 32) u78 78) u96 96) u107 107),Z251,Z251⟩,⟨Z1100,Z6731,Z1100,Z1100⟩,⟨Z2040,Z7333,Z2040,Z2040⟩,(R u64 Z3278 64)⟩,⟨⟨(R Z541 u107 107),(R (R Z5115 u32 32) u96 96),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R Z1230 u96 96),Z6843,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2376,(R Z7462 u104 104),Z2376,Z2376⟩,Z3546⟩,⟨⟨Z675,(R (R (R Z5431 u32 32) u91 91) u96 96),Z675,Z675⟩,⟨Z1520,(R Z7023 u104 104),Z1520,Z1520⟩,⟨Z2585,Z7692,Z2585,Z2585⟩,Z3776⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4444 u32 32) u96 96),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z938,(R (R (R Z5652 u32 32) u96 96) u127 127),Z938,Z938⟩,⟨(R u117 Z1907 117),(R Z7221 u104 104),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u64 Z2877 64)⟩,⟨⟨Z317,(R (R Z4869 u78 78) u107 107),Z317,Z317⟩,⟨Z1121,Z6752,Z1121,Z1121⟩,⟨Z2191,(R Z7364 u104 104),Z2191,Z2191⟩,Z3375⟩,⟨⟨(R u68 Z577 68),(R (R (R Z5209 u32 32) u91 91) u96 96),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1326,(R Z6875 u111 111),Z1326,Z1326⟩,⟨Z2409,(R Z7516 u104 104),Z2409,Z2409⟩,Z3595⟩,⟨⟨Z717,(R Z5490 u91 91),Z717,Z717⟩,⟨Z1569,Z7058,Z1569,Z1569⟩,⟨(R Z2692 u60 60),(R Z7745 u111 111),(R Z2692 u60 60),(R Z2692 u60 60)⟩,Z3833⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R (R Z4466 u32 32) u96 96) u127 127),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u4 Z990 4),(R (R Z5746 u115 115) u127 127),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1955,Z7252,Z1955,Z1955⟩,(R u57 Z2927 57)⟩,⟨⟨(R u4 Z352 4),(R (R Z4965 u91 91) u127 127),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1155,(R Z6776 u111 111),Z1155,Z1155⟩,⟨(R (R Z2268 u42 42) u60 60),Z7409,(R (R Z2268 u42 42) u60 60),(R (R Z2268 u42 42) u60 60)⟩,Z3425⟩,⟨⟨Z638,(R Z5278 u107 107),Z638,Z638⟩,⟨Z1394,Z6913,Z1394,Z1394⟩,⟨Z2455,Z7600,Z2455,Z2455⟩,Z3672⟩,⟨⟨Z739,(R Z5571 u127 127),Z739,Z739⟩,⟨Z1712,Z7096,Z1712,Z1712⟩,⟨(R u53 Z2736 53),(R Z7791 u111 111),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4137 u32 32) u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z805 u78 78) u96 96),(R (R (R Z5607 u32 32) u96 96) u127 127),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R (R Z1816 u107 107) u115 115),Z7141,(R (R Z1816 u107 107) u115 115),(R (R Z1816 u107 107) u115 115)⟩,(R u117 Z2781 117)⟩,⟨⟨(R u65 Z207 65),(R (R Z4742 u78 78) u107 107),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u117 Z1058 117),Z5848,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2016,Z7295,Z2016,Z2016⟩,Z3183⟩,⟨⟨(R Z464 u42 42),(R Z5022 u107 107),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1186,(R Z6823 u104 104),Z1186,Z1186⟩,⟨Z2348,Z7444,Z2348,Z2348⟩,Z3505⟩,⟨⟨Z662,(R (R Z5350 u32 32) u96 96),Z662,Z662⟩,⟨(R (R Z1498 u89 89) u125 125),Z6982,(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,⟨(R (R Z2502 u104 104) u111 111),(R Z7657 u111 111),(R (R Z2502 u104 104) u111 111),(R (R Z2502 u104 104) u111 111)⟩,Z3730⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4422 u32 32) u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z895,(R (R Z5634 u32 32) u96 96),Z895,Z895⟩,⟨(R u68 Z1859 68),Z7189,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u53 Z2819 53)⟩,⟨⟨(R Z276 u78 78),(R (R (R (R Z4833 u32 32) u78 78) u96 96) u115 115),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1104,Z6736,Z1104,Z1104⟩,⟨Z2055,Z7341,Z2055,Z2055⟩,Z3325⟩,⟨⟨Z546,(R (R Z5120 u32 32) u96 96),Z546,Z546⟩,⟨(R Z1234 u96 96),Z6851,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u106 Z2385 106),(R Z7471 u111 111),(R u106 Z2385 106),(R u106 Z2385 106)⟩,Z3575⟩,⟨⟨Z705,(R (R (R Z5436 u32 32) u91 91) u96 96),Z705,Z705⟩,⟨Z1535,Z7038,Z1535,Z1535⟩,⟨(R (R Z2607 u113 113) u122 122),Z7700,(R (R Z2607 u113 113) u122 122),(R (R Z2607 u113 113) u122 122)⟩,Z3784⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R (R Z4449 u32 32) u96 96) u115 115),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R (R Z967 u91 91) u115 115),Z5687,(R (R Z967 u91 91) u115 115),(R (R Z967 u91 91) u115 115)⟩,⟨(R u117 Z1914 117),Z7229,(R u117 Z1914 117),(R u117 Z1914 117)⟩,Z2892⟩,⟨⟨Z330,(R (R Z4882 u78 78) u127 127),Z330,Z330⟩,⟨Z1125,(R Z6758 u104 104),Z1125,Z1125⟩,⟨Z2200,(R Z7384 u104 104),Z2200,Z2200⟩,Z3384⟩,⟨⟨(R u68 Z586 68),(R Z5234 u127 127),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R Z1337 u89 89) u122 122),Z6886,(R (R Z1337 u89 89) u122 122),(R (R Z1337 u89 89) u122 122)⟩,⟨Z2413,(R Z7528 u111 111),Z2413,Z2413⟩,Z3620⟩,⟨⟨Z721,(R (R (R Z5512 u32 32) u96 96) u107 107),Z721,Z721⟩,⟨Z1573,(R Z7065 u111 111),Z1573,Z1573⟩,⟨(R u124 Z2709 124),(R Z7755 u104 104),(R u124 Z2709 124),(R u124 Z2709 124)⟩,Z3854⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4488,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u68 Z1006 68),(R (R Z5795 u107 107) u127 127),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1968,(R Z7259 u104 104),Z1968,Z1968⟩,(R u57 Z2953 57)⟩,⟨⟨(R u68 Z366 68),(R Z4978 u127 127),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1161,Z6783,Z1161,Z1161⟩,⟨(R u124 (R u106 Z2284 106) 124),Z7419,(R u124 (R u106 Z2284 106) 124),(R u124 (R u106 Z2284 106) 124)⟩,Z3451⟩,⟨⟨Z644,Z5292,Z644,Z644⟩,⟨(R (R Z1419 u32 32) u60 60),Z6923,(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨(R u64 Z2460 64),(R (R Z7620 u104 104) u111 111),(R u64 Z2460 64),(R u64 Z2460 64)⟩,Z3680⟩,⟨⟨Z748,(R (R Z5587 u32 32) u96 96),Z748,Z748⟩,⟨(R Z1738 u42 42),(R Z7112 u104 104),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u117 Z2744 117),(R Z7806 u104 104),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4175,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z810 u78 78) u96 96),(R (R (R (R Z5620 u32 32) u96 96) u107 107) u115 115),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u4 Z1825 4),(R Z7158 u104 104),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u117 Z2785 117)⟩,⟨⟨(R u65 Z214 65),(R (R (R Z4755 u32 32) u78 78) u96 96),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u117 Z1067 117),Z6197,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2026 u104 104),Z7299,(R Z2026 u104 104),(R Z2026 u104 104)⟩,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨(R Z487 u78 78),(R Z5041 u127 127),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1209,Z6827,Z1209,Z1209⟩,⟨Z2356,(R Z7450 u111 111),Z2356,Z2356⟩,Z3530⟩,⟨⟨Z666,(R (R Z5389 u107 107) u127 127),Z666,Z666⟩,⟨Z1506,Z6992,Z1506,Z1506⟩,⟨(R (R Z2506 u104 104) u128 128),(R Z7674 u104 104),(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,Z3737⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R (R Z4433 u32 32) u96 96) u107 107),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z908,(R (R Z5639 u32 32) u96 96),Z908,Z908⟩,⟨Z1871,Z7193,Z1871,Z1871⟩,(R u117 Z2835 117)⟩,⟨⟨Z290,(R Z4841 u78 78),Z290,Z290⟩,⟨Z1110,(R Z6742 u104 104),Z1110,Z1110⟩,⟨(R u106 Z2175 106),(R Z7350 u111 111),(R u106 Z2175 106),(R u106 Z2175 106)⟩,Z3341⟩,⟨⟨(R u4 Z555 4),(R (R Z5125 u32 32) u96 96),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1288,Z6859,Z1288,Z1288⟩,⟨(R Z2398 u78 78),(R Z7477 u104 104),(R Z2398 u78 78),(R Z2398 u78 78)⟩,Z3583⟩,⟨⟨Z709,(R (R (R (R Z5442 u32 32) u91 91) u96 96) u127 127),Z709,Z709⟩,⟨(R (R Z1550 u78 78) u96 96),Z7043,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2623,Z7714,Z2623,Z2623⟩,Z3791⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z4454 u32 32) u96 96),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u4 Z973 4),(R Z5718 u107 107),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1935,(R Z7242 u104 104),Z1935,Z1935⟩,(R Z2908 u104 104)⟩,⟨⟨(R u4 Z335 4),(R (R Z4903 u78 78) u127 127),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1129,Z6764,Z1129,Z1129⟩,⟨(R Z2212 u59 59),(R Z7392 u111 111),(R Z2212 u59 59),(R Z2212 u59 59)⟩,Z3390⟩,⟨⟨Z595,(R (R Z5239 u32 32) u96 96),Z595,Z595⟩,⟨Z1346,(R Z6898 u111 111),Z1346,Z1346⟩,⟨Z2417,Z7568,Z2417,Z2417⟩,Z3637⟩,⟨⟨Z725,(R (R (R Z5516 u32 32) u96 96) u115 115),Z725,Z725⟩,⟨(R (R Z1603 u96 96) u127 127),Z7073,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R u53 Z2724 53),(R Z7760 u111 111),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3873⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4520 u107 107),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u68 Z1013 68),(R (R Z5801 u107 107) u127 127),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1972 u104 104),Z7268,(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u124 (R u123 Z3088 123) 124)⟩,⟨⟨Z387,(R (R Z4983 u32 32) u96 96),Z387,Z387⟩,⟨Z1167,(R Z6787 u104 104),Z1167,Z1167⟩,⟨Z2299,Z7424,Z2299,Z2299⟩,Z3465⟩,⟨⟨(R Z648 u78 78),(R Z5303 u115 115),(R Z648 u78 78),(R Z648 u78 78)⟩,⟨(R (R Z1441 u91 91) u96 96),Z6936,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u64 Z2464 64),Z7639,(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3686⟩,⟨⟨(R Z756 u111 111),(R (R Z5592 u32 32) u96 96),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R u106 Z1752 106),Z7118,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2753,(R (R Z7820 u104 104) u111 111),Z2753,Z2753⟩,(R Z3973 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4228,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z843 65),(R (R Z5625 u32 32) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1833 4),(R Z7164 u111 111),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u117 Z2789 117)⟩,⟨⟨Z242,(R (R (R Z4813 u32 32) u78 78) u96 96),Z242,Z242⟩,⟨Z1088,Z6720,Z1088,Z1088⟩,⟨Z2032,(R Z7304 u111 111),Z2032,Z2032⟩,(R Z3237 u59 59)⟩,⟨⟨Z515,(R (R (R Z5089 u32 32) u91 91) u96 96),Z515,Z515⟩,⟨Z1218,(R Z6836 u111 111),Z1218,Z1218⟩,⟨Z2363,Z7456,Z2363,Z2363⟩,Z3538⟩,⟨⟨Z670,(R Z5402 u127 127),Z670,Z670⟩,⟨Z1510,Z7004,Z1510,Z1510⟩,⟨Z2576,(R Z7682 u111 111),Z2576,Z2576⟩,Z3756⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4438 u32 32) u96 96),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z915,(R (R (R Z5645 u32 32) u96 96) u115 115),Z915,Z915⟩,⟨(R u53 Z1891 53),Z7198,(R u53 Z1891 53),(R u53 Z1891 53)⟩,(R u64 Z2868 64)⟩,⟨⟨Z303,(R Z4851 u78 78),Z303,Z303⟩,⟨Z1116,Z6748,Z1116,Z1116⟩,⟨(R (R u106 (R Z2185 u105 105) 106) u122 122),Z7357,(R (R u106 (R Z2185 u105 105) 106) u122 122),(R (R u106 (R Z2185 u105 105) 106) u122 122)⟩,Z3355⟩,⟨⟨(R u4 Z563 4),(R (R Z5164 u107 107) u127 127),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1302,(R Z6870 u104 104),Z1302,Z1302⟩,⟨Z2405,(R Z7486 u111 111),Z2405,Z2405⟩,Z3589⟩,⟨⟨Z713,(R (R Z5474 u91 91) u107 107),Z713,Z713⟩,⟨Z1565,(R Z7050 u111 111),Z1565,Z1565⟩,⟨Z2666,(R Z7727 u111 111),Z2666,Z2666⟩,Z3809⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4462 u32 32) u96 96),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u4 Z982 4),Z5730,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1945,Z7248,Z1945,Z1945⟩,(R u57 Z2916 57)⟩,⟨⟨(R u4 Z345 4),(R (R Z4924 u32 32) u96 96),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1141,Z6770,Z1141,Z1141⟩,⟨(R (R Z2263 u42 42) u60 60),Z7401,(R (R Z2263 u42 42) u60 60),(R (R Z2263 u42 42) u60 60)⟩,Z3418⟩,⟨⟨Z609,(R (R Z5243 u32 32) u96 96),Z609,Z609⟩,⟨Z1358,Z6907,Z1358,Z1358⟩,⟨Z2421,Z7588,Z2421,Z2421⟩,Z3645⟩,⟨⟨Z733,(R Z5541 u127 127),Z733,Z733⟩,⟨(R u65 Z1689 65),(R Z7079 u111 111),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2729 53),(R Z7782 u104 104),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3877⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4596 u107 107),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1023,Z5819,Z1023,Z1023⟩,⟨Z1977,(R Z7279 u104 104),Z1977,Z1977⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u1 Z402 1),(R (R Z4987 u32 32) u96 96),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1175,Z6795,Z1175,Z1175⟩,⟨Z2320,Z7430,Z2320,Z2320⟩,Z3472⟩,⟨⟨Z654,(R Z5339 u127 127),Z654,Z654⟩,⟨Z1471,Z6942,Z1471,Z1471⟩,⟨Z2469,(R Z7646 u104 104),Z2469,Z2469⟩,Z3694⟩,⟨⟨Z760,(R (R (R Z5597 u32 32) u96 96) u127 127),Z760,Z760⟩,⟨Z1776,(R Z7125 u111 111),Z1776,Z1776⟩,⟨(R u53 Z2757 53),(R Z7830 u111 111),(R u53 Z2757 53),(R u53 Z2757 53)⟩,(R (R (R Z4000 u32 32) u78 78) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4116,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z784 u32 32),(R (R (R Z5603 u32 32) u96 96) u115 115),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R Z1813 u107 107),(R Z7134 u111 111),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u53 Z2762 53),(R Z7843 u111 111),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4717 u127 127),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u53 Z1043 53),(R Z5837 u127 127),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1998,Z7288,Z1998,Z1998⟩,(R u64 Z3171 64)⟩,⟨⟨Z440,Z5005,Z440,Z440⟩,⟨Z1180,(R Z6815 u111 111),Z1180,Z1180⟩,⟨(R (R Z2345 u111 111) u125 125),Z7440,(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩,Z3498⟩,⟨⟨Z659,(R (R Z5345 u32 32) u96 96),Z659,Z659⟩,⟨(R (R Z1495 u89 89) u125 125),(R Z6976 u104 104),(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,⟨(R u64 Z2474 64),(R Z7654 u104 104),(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4370 u32 32) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z885,(R (R (R Z5631 u32 32) u96 96) u127 127),Z885,Z885⟩,⟨(R u68 Z1848 68),Z7179,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u53 Z2810 53)⟩,⟨⟨Z264,(R (R (R Z4830 u32 32) u78 78) u96 96),Z264,Z264⟩,⟨Z1101,Z6732,Z1101,Z1101⟩,⟨Z2044,(R Z7337 u104 104),Z2044,Z2044⟩,(R u64 (R (R Z3286 u32 32) u60 60) 64)⟩,⟨⟨(R (R Z543 u91 91) u107 107),(R (R Z5116 u32 32) u96 96),(R (R Z543 u91 91) u107 107),(R (R Z543 u91 91) u107 107)⟩,⟨Z1231,Z6844,Z1231,Z1231⟩,⟨Z2377,Z7463,Z2377,Z2377⟩,Z3547⟩,⟨⟨Z676,(R (R (R Z5432 u32 32) u91 91) u96 96),Z676,Z676⟩,⟨(R Z1521 u32 32),(R (R Z7024 u104 104) u111 111),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨Z2598,Z7693,Z2598,Z2598⟩,Z3778⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4445 u32 32) u96 96),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z940,Z5680,Z940,Z940⟩,⟨(R u117 Z1909 117),Z7223,(R u117 Z1909 117),(R u117 Z1909 117)⟩,Z2878⟩,⟨⟨Z327,(R (R (R Z4875 u78 78) u107 107) u127 127),Z327,Z327⟩,⟨Z1122,Z6753,Z1122,Z1122⟩,⟨Z2194,Z7365,Z2194,Z2194⟩,Z3376⟩,⟨⟨(R u68 Z580 68),(R Z5215 u91 91),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1328,Z6876,Z1328,Z1328⟩,⟨Z2410,Z7518,Z2410,Z2410⟩,Z3596⟩,⟨⟨Z718,(R (R Z5493 u91 91) u127 127),Z718,Z718⟩,⟨Z1570,Z7059,Z1570,Z1570⟩,⟨(R u124 Z2703 124),(R Z7748 u104 104),(R u124 Z2703 124),(R u124 Z2703 124)⟩,Z3835⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R (R Z4467 u32 32) u96 96) u127 127),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u68 Z999 68),(R Z5789 u107 107),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1957,Z7253,Z1957,Z1957⟩,(R u57 Z2928 57)⟩,⟨⟨(R u4 Z353 4),(R (R Z4966 u32 32) u96 96),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1157,Z6779,Z1157,Z1157⟩,⟨(R u106 Z2279 106),Z7412,(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3427⟩,⟨⟨Z639,Z5285,Z639,Z639⟩,⟨Z1397,(R Z6914 u111 111),Z1397,Z1397⟩,⟨Z2456,Z7601,Z2456,Z2456⟩,Z3675⟩,⟨⟨Z742,(R Z5576 u127 127),Z742,Z742⟩,⟨(R Z1734 u42 42),Z7098,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u117 Z2737 117),(R Z7794 u111 111),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4138 u32 32) u96 96),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z806 u78 78),(R (R (R Z5617 u32 32) u96 96) u107 107),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R (R Z1817 u107 107) u115 115),(R Z7142 u111 111),(R (R Z1817 u107 107) u115 115),(R (R Z1817 u107 107) u115 115)⟩,(R u117 Z2782 117)⟩,⟨⟨(R u65 Z208 65),(R Z4743 u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u117 Z1062 117),(R Z5849 u127 127),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2022,Z7296,Z2022,Z2022⟩,Z3204⟩,⟨⟨Z469,(R (R Z5028 u107 107) u127 127),Z469,Z469⟩,⟨(R Z1203 u32 32),Z6824,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2350,(R Z7447 u104 104),Z2350,Z2350⟩,Z3506⟩,⟨⟨Z663,(R (R (R Z5351 u32 32) u96 96) u127 127),Z663,Z663⟩,⟨(R (R Z1499 u89 89) u125 125),Z6985,(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,⟨(R (R Z2503 u111 111) u128 128),Z7663,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4423 u32 32) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z897,(R (R Z5636 u32 32) u96 96),Z897,Z897⟩,⟨(R u68 Z1860 68),Z7190,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u53 Z2820 53)⟩,⟨⟨(R Z279 u78 78),(R (R (R Z4834 u32 32) u78 78) u96 96),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1105,Z6737,Z1105,Z1105⟩,⟨Z2056,Z7343,Z2056,Z2056⟩,Z3331⟩,⟨⟨(R u4 Z548 4),(R (R Z5121 u32 32) u96 96),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u57 Z1239 57),Z6852,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u106 Z2386 106),(R Z7474 u104 104),(R u106 Z2386 106),(R u106 Z2386 106)⟩,Z3579⟩,⟨⟨Z706,(R (R (R (R Z5438 u32 32) u91 91) u96 96) u115 115),Z706,Z706⟩,⟨Z1544,Z7040,Z1544,Z1544⟩,⟨(R (R Z2608 u113 113) u122 122),Z7701,(R (R Z2608 u113 113) u122 122),(R (R Z2608 u113 113) u122 122)⟩,Z3786⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R (R Z4451 u32 32) u96 96) u115 115),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R (R Z968 u91 91) u115 115),Z5689,(R (R Z968 u91 91) u115 115),(R (R Z968 u91 91) u115 115)⟩,⟨(R u117 Z1917 117),Z7234,(R u117 Z1917 117),(R u117 Z1917 117)⟩,Z2898⟩,⟨⟨Z332,(R Z4885 u78 78),Z332,Z332⟩,⟨Z1126,Z6759,Z1126,Z1126⟩,⟨Z2204,(R (R Z7385 u104 104) u111 111),Z2204,Z2204⟩,Z3385⟩,⟨⟨(R u68 Z587 68),(R (R Z5235 u32 32) u96 96),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R Z1338 u89 89) u122 122),Z6890,(R (R Z1338 u89 89) u122 122),(R (R Z1338 u89 89) u122 122)⟩,⟨Z2414,Z7542,Z2414,Z2414⟩,Z3632⟩,⟨⟨Z722,(R (R Z5513 u32 32) u96 96),Z722,Z722⟩,⟨Z1593,Z7070,Z1593,Z1593⟩,⟨(R u124 Z2710 124),(R (R Z7756 u104 104) u111 111),(R u124 Z2710 124),(R u124 Z2710 124)⟩,Z3861⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4491,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u68 Z1008 68),(R Z5796 u107 107),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1969,Z7260,Z1969,Z1969⟩,(R u57 Z2955 57)⟩,⟨⟨(R u68 Z371 68),(R (R Z4979 u32 32) u96 96),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1163,Z6784,Z1163,Z1163⟩,⟨(R u124 Z2285 124),(R Z7420 u111 111),(R u124 Z2285 124),(R u124 Z2285 124)⟩,Z3456⟩,⟨⟨Z645,(R Z5293 u115 115),Z645,Z645⟩,⟨(R (R Z1420 u32 32) u60 60),(R Z6926 u104 104),(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨Z2461,(R Z7624 u111 111),Z2461,Z2461⟩,Z3682⟩,⟨⟨(R Z753 u111 111),(R (R (R Z5589 u32 32) u96 96) u107 107),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R u106 Z1743 106),Z7114,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u117 Z2745 117),(R Z7809 u111 111),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4183,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z811,(R (R (R Z5621 u32 32) u96 96) u107 107),Z811,Z811⟩,⟨(R u4 Z1827 4),(R Z7159 u104 104),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u117 Z2786 117)⟩,⟨⟨(R u65 Z218 65),(R (R (R Z4771 u32 32) u78 78) u96 96),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u117 Z1069 117),(R Z6689 u111 111),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R (R Z2027 u104 104) u111 111),(R Z7301 u104 104),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨Z493,(R Z5053 u127 127),Z493,Z493⟩,⟨Z1211,(R Z6833 u104 104),Z1211,Z1211⟩,⟨Z2357,Z7453,Z2357,Z2357⟩,Z3531⟩,⟨⟨Z667,Z5390,Z667,Z667⟩,⟨Z1507,(R Z6995 u104 104),Z1507,Z1507⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7675 u104 104) u111 111),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3738⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R (R Z4434 u32 32) u96 96) u107 107),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z911,(R (R Z5641 u32 32) u96 96),Z911,Z911⟩,⟨(R u53 Z1874 53),Z7194,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u117 Z2836 117)⟩,⟨⟨Z291,(R Z4842 u78 78),Z291,Z291⟩,⟨Z1113,Z6743,Z1113,Z1113⟩,⟨(R u106 Z2177 106),Z7353,(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z3351⟩,⟨⟨(R u4 Z557 4),(R (R (R Z5126 u32 32) u96 96) u127 127),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1296,(R Z6860 u111 111),Z1296,Z1296⟩,⟨Z2402,Z7479,Z2402,Z2402⟩,Z3585⟩,⟨⟨Z710,(R Z5443 u91 91),Z710,Z710⟩,⟨(R (R Z1552 u78 78) u96 96),Z7044,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R Z2634 u59 59),(R Z7715 u111 111),(R Z2634 u59 59),(R Z2634 u59 59)⟩,Z3799⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R Z4455 u32 32) u96 96),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u4 Z976 4),(R Z5723 u107 107),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1937,Z7243,Z1937,Z1937⟩,(R (R Z2909 u104 104) u128 128)⟩,⟨⟨(R u4 Z339 4),Z4907,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1134,Z6767,Z1134,Z1134⟩,⟨(R Z2215 u59 59),Z7398,(R Z2215 u59 59),(R Z2215 u59 59)⟩,Z3412⟩,⟨⟨Z599,(R (R Z5240 u32 32) u96 96),Z599,Z599⟩,⟨Z1347,Z6901,Z1347,Z1347⟩,⟨Z2418,(R Z7575 u111 111),Z2418,Z2418⟩,Z3641⟩,⟨⟨Z728,(R (R Z5517 u32 32) u96 96),Z728,Z728⟩,⟨(R (R (R Z1604 u91 91) u96 96) u127 127),(R Z7076 u104 104),(R (R (R Z1604 u91 91) u96 96) u127 127),(R (R (R Z1604 u91 91) u96 96) u127 127)⟩,⟨(R u53 Z2725 53),(R Z7763 u111 111),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3874⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4528,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u68 Z1015 68),(R (R Z5813 u107 107) u127 127),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1973 u104 104),(R Z7269 u111 111),(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u124 Z3098 124)⟩,⟨⟨(R u1 Z389 1),(R (R Z4984 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1169,Z6788,Z1169,Z1169⟩,⟨Z2316,Z7425,Z2316,Z2316⟩,Z3467⟩,⟨⟨(R Z649 u78 78),(R Z5309 u127 127),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1447,Z6937,Z1447,Z1447⟩,⟨Z2465,Z7643,Z2465,Z2465⟩,Z3690⟩,⟨⟨(R Z757 u111 111),(R (R (R Z5593 u32 32) u96 96) u115 115),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R u106 Z1755 106),Z7119,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u53 Z2754 53),Z7823,(R u53 Z2754 53),(R u53 Z2754 53)⟩,(R (R (R Z3997 u32 32) u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4261 u32 32) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z849 65),(R (R Z5626 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1834 4),(R Z7167 u111 111),(R u4 Z1834 4),(R u4 Z1834 4)⟩,Z2806⟩,⟨⟨Z248,(R (R Z4825 u78 78) u127 127),Z248,Z248⟩,⟨Z1090,(R Z6725 u104 104),Z1090,Z1090⟩,⟨Z2033,Z7310,Z2033,Z2033⟩,(R u64 Z3266 64)⟩,⟨⟨Z517,(R Z5095 u91 91),Z517,Z517⟩,⟨Z1221,Z6839,Z1221,Z1221⟩,⟨Z2364,Z7457,Z2364,Z2364⟩,Z3540⟩,⟨⟨Z671,(R Z5417 u127 127),Z671,Z671⟩,⟨Z1517,(R Z7006 u111 111),Z1517,Z1517⟩,⟨Z2581,(R Z7685 u111 111),Z2581,Z2581⟩,Z3757⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4439 u32 32) u96 96),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z916,(R (R (R (R Z5646 u32 32) u96 96) u115 115) u127 127),Z916,Z916⟩,⟨(R u117 Z1900 117),(R Z7199 u111 111),(R u117 Z1900 117),(R u117 Z1900 117)⟩,Z2871⟩,⟨⟨Z304,(R (R Z4854 u78 78) u115 115),Z304,Z304⟩,⟨Z1117,Z6749,Z1117,Z1117⟩,⟨(R (R u106 (R Z2186 u105 105) 106) u122 122),Z7358,(R (R u106 (R Z2186 u105 105) 106) u122 122),(R (R u106 (R Z2186 u105 105) 106) u122 122)⟩,Z3357⟩,⟨⟨(R u4 Z564 4),(R Z5171 u127 127),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1305,(R (R Z6871 u104 104) u111 111),Z1305,Z1305⟩,⟨Z2406,Z7502,Z2406,Z2406⟩,Z3591⟩,⟨⟨Z714,(R Z5481 u91 91),Z714,Z714⟩,⟨Z1566,Z7053,Z1566,Z1566⟩,⟨Z2667,Z7737,Z2667,Z2667⟩,Z3823⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4463 u32 32) u96 96),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u4 Z984 4),(R Z5731 u127 127),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1947,Z7249,Z1947,Z1947⟩,(R u57 Z2917 57)⟩,⟨⟨(R u4 Z346 4),(R (R Z4939 u32 32) u96 96),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1143,(R Z6773 u104 104),Z1143,Z1143⟩,⟨(R Z2264 u42 42),Z7402,(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3420⟩,⟨⟨Z611,(R (R Z5245 u32 32) u96 96),Z611,Z611⟩,⟨(R Z1363 u59 59),Z6908,(R Z1363 u59 59),(R Z1363 u59 59)⟩,⟨Z2423,(R Z7591 u104 104),Z2423,Z2423⟩,Z3647⟩,⟨⟨Z734,(R (R Z5558 u107 107) u127 127),Z734,Z734⟩,⟨(R u65 Z1692 65),Z7086,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2731 53),(R Z7783 u104 104),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3878⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4622,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u53 Z1027 53),Z5821,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1982,(R (R Z7280 u104 104) u111 111),Z1982,Z1982⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u65 Z415 65),(R (R Z4989 u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1176,Z6801,Z1176,Z1176⟩,⟨Z2321,(R Z7431 u111 111),Z2321,Z2321⟩,Z3489⟩,⟨⟨Z655,(R (R Z5340 u32 32) u96 96),Z655,Z655⟩,⟨Z1472,(R Z6943 u111 111),Z1472,Z1472⟩,⟨(R u64 Z2470 64),Z7647,(R u64 Z2470 64),(R u64 Z2470 64)⟩,Z3719⟩,⟨⟨Z762,(R (R (R Z5599 u32 32) u96 96) u107 107),Z762,Z762⟩,⟨Z1782,Z7128,Z1782,Z1782⟩,⟨(R u53 Z2758 53),(R Z7833 u104 104),(R u53 Z2758 53),(R u53 Z2758 53)⟩,(R Z4035 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4118 u127 127),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z791,(R (R Z5604 u32 32) u96 96),Z791,Z791⟩,⟨(R Z1814 u115 115),(R Z7139 u104 104),(R Z1814 u115 115),(R Z1814 u115 115)⟩,⟨(R u53 Z2763 53),(R Z7849 u111 111),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4720 u127 127),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u117 Z1053 117),(R Z5838 u115 115),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2001,(R Z7290 u111 111),Z2001,Z2001⟩,(R u64 Z3173 64)⟩,⟨⟨Z461,(R Z5011 u127 127),Z461,Z461⟩,⟨Z1181,Z6819,Z1181,Z1181⟩,⟨(R (R Z2346 u105 105) u125 125),(R Z7441 u111 111),(R (R Z2346 u105 105) u125 125),(R (R Z2346 u105 105) u125 125)⟩,Z3501⟩,⟨⟨Z660,(R (R (R Z5347 u32 32) u96 96) u115 115),Z660,Z660⟩,⟨(R (R Z1496 u89 89) u125 125),Z6977,(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,⟨Z2493,Z7655,Z2493,Z2493⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4372 u32 32) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z887,(R (R Z5632 u32 32) u96 96),Z887,Z887⟩,⟨(R u68 Z1853 68),Z7184,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u53 Z2817 53)⟩,⟨⟨Z270,(R (R (R Z4831 u32 32) u78 78) u96 96),Z270,Z270⟩,⟨Z1102,Z6733,Z1102,Z1102⟩,⟨Z2052,Z7339,Z2052,Z2052⟩,(R u64 (R (R Z3287 u32 32) u60 60) 64)⟩,⟨⟨(R (R Z544 u91 91) u107 107),(R (R (R Z5118 u32 32) u96 96) u107 107),(R (R Z544 u91 91) u107 107),(R (R Z544 u91 91) u107 107)⟩,⟨(R Z1232 u96 96),(R Z6845 u111 111),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u106 Z2379 106),Z7464,(R u106 Z2379 106),(R u106 Z2379 106)⟩,Z3550⟩,⟨⟨Z677,(R (R (R (R Z5434 u32 32) u91 91) u96 96) u107 107),Z677,Z677⟩,⟨Z1531,(R Z7028 u111 111),Z1531,Z1531⟩,⟨Z2599,(R Z7694 u111 111),Z2599,Z2599⟩,Z3780⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4446 u32 32) u96 96),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z942,Z5683,Z942,Z942⟩,⟨(R u117 Z1911 117),(R Z7224 u111 111),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u64 Z2879 64)⟩,⟨⟨Z328,(R Z4876 u78 78),Z328,Z328⟩,⟨Z1123,Z6754,Z1123,Z1123⟩,⟨Z2196,Z7366,Z2196,Z2196⟩,Z3378⟩,⟨⟨(R u68 Z581 68),(R (R Z5222 u32 32) u96 96),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1331,(R Z6878 u111 111),Z1331,Z1331⟩,⟨Z2411,Z7522,Z2411,Z2411⟩,Z3603⟩,⟨⟨Z719,(R (R Z5509 u32 32) u96 96),Z719,Z719⟩,⟨Z1571,(R Z7062 u104 104),Z1571,Z1571⟩,⟨Z2704,Z7749,Z2704,Z2704⟩,Z3837⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R (R Z4468 u32 32) u96 96) u127 127),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u68 Z1002 68),(R Z5792 u107 107),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1959,(R Z7254 u111 111),Z1959,Z1959⟩,(R (R u57 Z2929 57) u59 59)⟩,⟨⟨(R u68 Z361 68),Z4972,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1158,Z6781,Z1158,Z1158⟩,⟨(R u124 (R u106 Z2280 106) 124),Z7414,(R u124 (R u106 Z2280 106) 124),(R u124 (R u106 Z2280 106) 124)⟩,Z3428⟩,⟨⟨Z640,Z5290,Z640,Z640⟩,⟨(R Z1415 u32 32),Z6917,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u64 Z2457 64),(R Z7602 u111 111),(R u64 Z2457 64),(R u64 Z2457 64)⟩,Z3677⟩,⟨⟨Z743,(R Z5583 u127 127),Z743,Z743⟩,⟨Z1735,Z7108,Z1735,Z1735⟩,⟨(R u117 Z2740 117),(R Z7797 u104 104),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4139 u32 32) u96 96),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z807 u78 78) u96 96),(R (R (R Z5618 u32 32) u96 96) u107 107),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨Z1818,Z7148,Z1818,Z1818⟩,(R u117 Z2783 117)⟩,⟨⟨(R u65 Z212 65),(R (R Z4750 u78 78) u127 127),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u117 Z1064 117),(R (R Z5856 u115 115) u127 127),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R (R Z2024 u104 104) u111 111),Z7297,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨(R u106 Z476 106),Z5029,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1205,Z6825,Z1205,Z1205⟩,⟨Z2351,Z7448,Z2351,Z2351⟩,Z3527⟩,⟨⟨Z664,(R Z5382 u107 107),Z664,Z664⟩,⟨Z1500,(R Z6986 u104 104),Z1500,Z1500⟩,⟨(R (R (R Z2504 u104 104) u111 111) u128 128),(R Z7670 u111 111),(R (R (R Z2504 u104 104) u111 111) u128 128),(R (R (R Z2504 u104 104) u111 111) u128 128)⟩,Z3733⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4425 u32 32) u96 96),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z899,(R (R (R Z5637 u32 32) u96 96) u127 127),Z899,Z899⟩,⟨(R u68 Z1864 68),Z7191,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u53 Z2821 53)⟩,⟨⟨(R Z280 u78 78),(R (R (R Z4836 u32 32) u78 78) u96 96),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1107,Z6738,Z1107,Z1107⟩,⟨(R u57 Z2095 57),(R Z7347 u104 104),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3337⟩,⟨⟨(R u4 Z551 4),(R (R (R Z5122 u32 32) u96 96) u115 115),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u57 Z1242 57),(R Z6853 u111 111),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2388,(R Z7475 u104 104),Z2388,Z2388⟩,Z3581⟩,⟨⟨Z707,(R (R (R Z5439 u32 32) u91 91) u96 96),Z707,Z707⟩,⟨(R (R Z1547 u78 78) u96 96),Z7041,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R (R Z2610 u113 113) u122 122),(R Z7702 u111 111),(R (R Z2610 u113 113) u122 122),(R (R Z2610 u113 113) u122 122)⟩,Z3787⟩⟩,⟨⟨⟨(R u4 Z143 4),(R (R (R Z4452 u32 32) u96 96) u115 115),(R u4 Z143 4),(R u4 Z143 4)⟩,⟨(R (R Z969 u91 91) u115 115),Z5691,(R (R Z969 u91 91) u115 115),(R (R Z969 u91 91) u115 115)⟩,⟨Z1919,(R Z7235 u111 111),Z1919,Z1919⟩,(R (R Z2906 u104 104) u128 128)⟩,⟨⟨Z333,(R Z4887 u78 78),Z333,Z333⟩,⟨Z1127,Z6760,Z1127,Z1127⟩,⟨Z2207,(R Z7386 u104 104),Z2207,Z2207⟩,Z3386⟩,⟨⟨(R u68 Z589 68),(R (R Z5236 u32 32) u96 96),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R Z1339 u89 89) u122 122),(R Z6895 u104 104),(R (R Z1339 u89 89) u122 122),(R (R Z1339 u89 89) u122 122)⟩,⟨Z2415,(R Z7553 u104 104),Z2415,Z2415⟩,Z3633⟩,⟨⟨Z723,(R (R Z5514 u32 32) u96 96),Z723,Z723⟩,⟨(R (R (R Z1601 u91 91) u96 96) u127 127),Z7071,(R (R (R Z1601 u91 91) u96 96) u127 127),(R (R (R Z1601 u91 91) u96 96) u127 127)⟩,⟨(R Z2715 u115 115),(R Z7757 u104 104),(R Z2715 u115 115),(R Z2715 u115 115)⟩,Z3866⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4499,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u68 Z1010 68),(R (R Z5797 u107 107) u115 115),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1970,Z7261,Z1970,Z1970⟩,(R u124 (R u123 Z3086 123) 124)⟩,⟨⟨(R u68 Z372 68),(R (R Z4980 u32 32) u96 96),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1164,Z6785,Z1164,Z1164⟩,⟨(R u124 Z2287 124),Z7421,(R u124 Z2287 124),(R u124 Z2287 124)⟩,Z3458⟩,⟨⟨(R Z646 u78 78),Z5294,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u124 Z1435 124),Z6928,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u64 Z2462 64),(R Z7627 u111 111),(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3683⟩,⟨⟨(R Z754 u111 111),(R (R Z5590 u32 32) u96 96),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1744,(R Z7115 u111 111),Z1744,Z1744⟩,⟨(R u117 Z2751 117),(R Z7812 u111 111),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3891⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4201 u32 32) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z814 1),(R (R (R Z5623 u32 32) u96 96) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1828 4),(R (R Z7160 u104 104) u111 111),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u117 Z2787 117)⟩,⟨⟨(R u65 Z219 65),(R (R (R Z4786 u32 32) u78 78) u96 96),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1076,Z6714,Z1076,Z1076⟩,⟨(R (R Z2028 u104 104) u111 111),Z7302,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,(R u64 Z3220 64)⟩,⟨⟨Z512,(R (R Z5060 u32 32) u96 96),Z512,Z512⟩,⟨Z1212,Z6834,Z1212,Z1212⟩,⟨Z2358,Z7454,Z2358,Z2358⟩,Z3533⟩,⟨⟨Z668,(R Z5396 u127 127),Z668,Z668⟩,⟨Z1508,(R Z6998 u111 111),Z1508,Z1508⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7678,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3739⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R (R Z4436 u32 32) u96 96) u107 107),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z913,(R (R (R Z5642 u32 32) u96 96) u127 127),Z913,Z913⟩,⟨(R u53 Z1879 53),(R Z7196 u104 104),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u117 Z2848 117)⟩,⟨⟨Z301,(R Z4847 u78 78),Z301,Z301⟩,⟨Z1114,Z6744,Z1114,Z1114⟩,⟨(R u106 Z2180 106),Z7354,(R u106 Z2180 106),(R u106 Z2180 106)⟩,Z3352⟩,⟨⟨(R u4 Z560 4),(R Z5157 u107 107),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1299,Z6864,Z1299,Z1299⟩,⟨Z2403,(R Z7480 u111 111),Z2403,Z2403⟩,Z3586⟩,⟨⟨Z711,(R (R Z5455 u91 91) u107 107),Z711,Z711⟩,⟨Z1553,(R Z7047 u104 104),Z1553,Z1553⟩,⟨(R Z2635 u59 59),(R (R Z7720 u104 104) u111 111),(R Z2635 u59 59),(R Z2635 u59 59)⟩,Z3801⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R Z4456 u32 32) u96 96),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u4 Z978 4),(R (R Z5724 u107 107) u127 127),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1939,Z7244,Z1939,Z1939⟩,(R (R Z2910 u104 104) u128 128)⟩,⟨⟨(R u4 Z340 4),(R (R Z4908 u32 32) u96 96),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1135,Z6768,Z1135,Z1135⟩,⟨Z2242,Z7399,Z2242,Z2242⟩,Z3413⟩,⟨⟨Z602,(R (R Z5241 u32 32) u96 96),Z602,Z602⟩,⟨Z1349,Z6902,Z1349,Z1349⟩,⟨Z2419,(R Z7582 u104 104),Z2419,Z2419⟩,Z3642⟩,⟨⟨Z729,(R (R Z5519 u32 32) u96 96),Z729,Z729⟩,⟨(R (R Z1605 u91 91) u127 127),Z7077,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R u53 Z2726 53),(R Z7766 u111 111),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3875⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4590 u107 107),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u68 Z1016 68),(R (R Z5816 u107 107) u127 127),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1974 u104 104),Z7274,(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R (R u124 (R Z3104 u122 122) 124) u128 128)⟩,⟨⟨(R u1 Z392 1),(R (R Z4985 u32 32) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1172,Z6789,Z1172,Z1172⟩,⟨Z2318,(R Z7428 u104 104),Z2318,Z2318⟩,Z3470⟩,⟨⟨(R Z650 u78 78),(R (R (R Z5314 u32 32) u91 91) u96 96),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1469,(R Z6940 u104 104),Z1469,Z1469⟩,⟨(R u64 Z2466 64),Z7644,(R u64 Z2466 64),(R u64 Z2466 64)⟩,Z3691⟩,⟨⟨Z758,(R (R Z5594 u32 32) u96 96),Z758,Z758⟩,⟨Z1761,(R Z7122 u104 104),Z1761,Z1761⟩,⟨(R u53 Z2755 53),(R Z7824 u111 111),(R u53 Z2755 53),(R u53 Z2755 53)⟩,(R (R (R Z3998 u32 32) u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4262 u32 32) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z859 u89 89) u113 113),(R (R (R Z5627 u32 32) u96 96) u115 115),(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,⟨(R u4 Z1836 4),Z7173,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u53 Z2807 53)⟩,⟨⟨Z249,(R (R (R Z4826 u32 32) u78 78) u96 96),Z249,Z249⟩,⟨Z1097,Z6726,Z1097,Z1097⟩,⟨Z2036,Z7316,Z2036,Z2036⟩,(R u64 Z3267 64)⟩,⟨⟨Z518,(R (R Z5102 u32 32) u96 96),Z518,Z518⟩,⟨Z1224,Z6841,Z1224,Z1224⟩,⟨Z2368,(R Z7458 u111 111),Z2368,Z2368⟩,Z3543⟩,⟨⟨Z672,(R (R (R Z5418 u32 32) u91 91) u96 96),Z672,Z672⟩,⟨Z1518,Z7018,Z1518,Z1518⟩,⟨Z2582,Z7688,Z2582,Z2582⟩,Z3763⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4440 u32 32) u96 96),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z917,(R (R Z5648 u32 32) u96 96),Z917,Z917⟩,⟨(R u117 Z1903 117),Z7211,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u64 Z2874 64)⟩,⟨⟨Z315,(R (R Z4858 u78 78) u127 127),Z315,Z315⟩,⟨Z1118,Z6750,Z1118,Z1118⟩,⟨(R (R u106 (R Z2187 u105 105) 106) u122 122),(R Z7359 u111 111),(R (R u106 (R Z2187 u105 105) 106) u122 122),(R (R u106 (R Z2187 u105 105) 106) u122 122)⟩,Z3359⟩,⟨⟨(R u4 Z566 4),Z5174,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1308,(R Z6872 u104 104),Z1308,Z1308⟩,⟨Z2407,Z7508,Z2407,Z2407⟩,Z3593⟩,⟨⟨Z715,(R (R Z5487 u91 91) u127 127),Z715,Z715⟩,⟨Z1567,Z7056,Z1567,Z1567⟩,⟨Z2670,(R Z7738 u111 111),Z2670,Z2670⟩,Z3827⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4464 u32 32) u96 96),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u4 Z986 4),Z5734,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1948,Z7250,Z1948,Z1948⟩,(R u57 Z2918 57)⟩,⟨⟨(R u4 Z347 4),(R (R (R Z4953 u32 32) u91 91) u96 96),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1146,Z6774,Z1146,Z1146⟩,⟨(R (R Z2265 u42 42) u60 60),Z7407,(R (R Z2265 u42 42) u60 60),(R (R Z2265 u42 42) u60 60)⟩,Z3422⟩,⟨⟨Z615,(R (R (R Z5246 u32 32) u96 96) u127 127),Z615,Z615⟩,⟨(R Z1364 u59 59),Z6910,(R Z1364 u59 59),(R Z1364 u59 59)⟩,⟨Z2426,(R Z7594 u111 111),Z2426,Z2426⟩,Z3651⟩,⟨⟨Z736,(R Z5565 u127 127),Z736,Z736⟩,⟨(R u65 Z1698 65),(R Z7089 u104 104),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2732 53),(R (R Z7784 u104 104) u111 111),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3879⟩⟩,⟨⟨⟨Z175,Z4624,Z175,Z175⟩,⟨(R u53 Z1032 53),(R Z5822 u127 127),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1984,Z7283,Z1984,Z1984⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4990 u32 32) u96 96) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1177,Z6802,Z1177,Z1177⟩,⟨Z2330,Z7432,Z2330,Z2330⟩,Z3491⟩,⟨⟨Z656,(R (R Z5341 u32 32) u96 96),Z656,Z656⟩,⟨Z1473,(R Z6968 u111 111),Z1473,Z1473⟩,⟨(R u64 Z2471 64),Z7648,(R u64 Z2471 64),(R u64 Z2471 64)⟩,Z3721⟩,⟨⟨(R Z779 u32 32),(R (R Z5600 u32 32) u96 96),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1787,(R Z7131 u104 104),Z1787,Z1787⟩,⟨(R u53 Z2759 53),(R (R Z7834 u104 104) u111 111),(R u53 Z2759 53),(R u53 Z2759 53)⟩,(R (R Z4069 u32 32) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25539 ok25539)
