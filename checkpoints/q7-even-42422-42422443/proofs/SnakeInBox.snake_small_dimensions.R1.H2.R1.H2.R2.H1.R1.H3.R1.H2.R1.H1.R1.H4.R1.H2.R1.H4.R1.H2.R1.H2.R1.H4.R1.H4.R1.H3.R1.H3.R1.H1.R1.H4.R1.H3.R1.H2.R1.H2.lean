import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s25680 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 94560953008133) (lf 90117) (lf 90117)) (node (lf 3825541159) (lf 98964502642716) (lf 3825541159) (lf 3825541159)) (node (lf 62128917192781) (lf 927853681880711244) (lf 62128917192781) (lf 62128917192781)) (node (lf 13577312605488510795824) (lf 84671790792716) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1812062219) (lf 1026915281966759980) (lf 1812062219) (lf 1812062219)) (node (lf 16174686381) (lf 138546786975774) (lf 16174686381) (lf 16174686381)) (node (lf 136904298930391) (lf 1135039055815114842) (lf 136904298930391) (lf 136904298930391)) (node (lf 2039929) (lf 6789122476433113088020) (lf 2039929) (lf 2039929))) (node (node (lf 12013756563) (lf 8926511162) (lf 12013756563) (lf 12013756563)) (node (lf 11585104750433446215706) (lf 136347898544158) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 123709823844512) (lf 1022438071625023508) (lf 123709823844512) (lf 123709823844512)) (node (lf 3227927) (lf 91270202834976) (lf 3227927) (lf 3227927))) (node (node (lf 51129505521685) (lf 1035953265466703877) (lf 51129505521685) (lf 51129505521685)) (node (lf 5436416071) (lf 918833286070501428) (lf 5436416071) (lf 5436416071)) (node (lf 9150666052578913616040) (lf 1022435873809694758) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3211609))) (node (node (node (lf 1335435) (lf 125351036682245) (lf 1335435) (lf 1335435)) (node (lf 15637815465) (lf 113255738097692) (lf 15637815465) (lf 15637815465)) (node (lf 14564352149) (lf 8486529206778466173004) (lf 14564352149) (lf 14564352149)) (node (lf 679987) (lf 101164465455116) (lf 679987) (lf 679987))) (node (node (lf 112709673787531) (lf 117656670355502) (lf 112709673787531) (lf 112709673787531)) (node (lf 33538661720085) (lf 136347495383070) (lf 33538661720085) (lf 33538661720085)) (node (lf 53332555816989) (lf 1080989263351119972) (lf 53332555816989) (lf 53332555816989)) (node (lf 1121531562716496056) (lf 990873288056635412) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 10256777031044749778950) (lf 963883579015348302) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 16980091053) (lf 94564040261676) (lf 16980091053) (lf 16980091053)) (node (lf 107598678076771388835266596) (lf 15234940950) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3227941) (lf 91270471270436) (lf 3227941) (lf 3227941))) (node (node (lf 2214846479) (lf 1117019160351539302) (lf 2214846479) (lf 2214846479)) (node (lf 1663051) (lf 9150593965840568942644) (lf 1663051) (lf 1663051)) (node (lf 1958091) (lf 124806918438968) (lf 1958091) (lf 1958091)) (lf 3514795))) (node (node (node (lf 122887) (lf 8925855774) (lf 122887) (lf 122887)) (node (lf 90673421238059478307651596) (lf 138546787336220) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1098999269451923604) (lf 1026933971449757774) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 1728691) (lf 6936651389728249266190) (lf 1728691) (lf 1728691))) (node (node (lf 113259362508934) (lf 98962086723589) (lf 113259362508934) (lf 113259362508934)) (node (lf 9002857884217955877012) (lf 1117005965339246622) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8523620443) (lf 124803965648908) (lf 8523620443) (lf 8523620443)) (node (lf 1139548161054703804) (lf 10066984982) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 12416393367) (lf 1008923973201428566) (lf 12416393367) (lf 12416393367)) (node (lf 13624713411) (lf 8265069181109560524844) (lf 13624713411) (lf 13624713411)) (node (lf 131407277777095) (lf 1022438072027676698) (lf 131407277777095) (lf 131407277777095)) (node (lf 3178809) (lf 103365904662576) (lf 3178809) (lf 3178809))) (node (node (lf 15100813465) (lf 3892559900) (lf 15100813465) (lf 15100813465)) (node (lf 100344827939109294114947084) (lf 112156226453562) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8389501005) (lf 1022435875957178438) (lf 8389501005) (lf 8389501005)) (lf 3408241))) (node (node (node (lf 1253511) (lf 8455962631) (lf 1253511) (lf 1253511)) (node (lf 8707709976289488486564) (lf 1135039055815114780) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1108004270018969750) (lf 8855446079352376918102) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 2007269) (lf 108861181181966) (lf 2007269) (lf 2007269))) (node (node (lf 11879456909) (lf 98964973010996) (lf 11879456909) (lf 11879456909)) (node (lf 1515577) (lf 1026943867054456862) (lf 1515577) (lf 1515577)) (node (lf 8523538463) (lf 124804099866638) (lf 8523538463) (lf 8523538463)) (node (lf 3260685) (lf 101165404979226) (lf 3260685) (lf 3260685))) (node (node (lf 1269906) (lf 131948912263173) (lf 1269906) (lf 1269906)) (node (lf 56630687899719) (lf 9298239971626505338924) (lf 56630687899719) (lf 56630687899719)) (node (lf 128108608659657) (lf 1022408385884373028) (lf 128108608659657) (lf 128108608659657)) (node (lf 3342661) (lf 107764756545596) (lf 3342661) (lf 3342661))) (node (node (lf 99517413531813) (lf 963864884028997660) (lf 99517413531813) (lf 99517413531813)) (node (lf 5436465223) (lf 1026943867054456890) (lf 5436465223) (lf 5436465223)) (node (lf 7584211023) (lf 16846127196) (lf 7584211023) (lf 7584211023)) (lf 3416479)))) (node (node (node (node (lf 286727) (lf 98959536390149) (lf 286727) (lf 286727)) (node (lf 7046766629) (lf 131948912001052) (lf 7046766629) (lf 7046766629)) (node (lf 101553901283135817486237712) (lf 1026932871938129996) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1085498367919587504) (lf 8117288045344570212364) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 13624254603) (lf 1116987273641295877) (lf 13624254603) (lf 13624254603)) (node (lf 1080961228892078224) (lf 963869282075574302) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 16711950553) (lf 8486529217773582450784) (lf 16711950553) (lf 16711950553)) (node (lf 13872496543863466164280) (lf 87970862596116) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 83417800140907063963435012) (lf 112159112249420) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 33539064504365) (lf 94566456082476) (lf 33539064504365) (lf 33539064504365)) (node (lf 123709823844512) (lf 1022401787874983958) (lf 123709823844512) (lf 123709823844512)) (node (lf 3277083) (lf 6936804522011184791584) (lf 3277083) (lf 3277083))) (node (node (lf 33537050976269) (lf 1080989263820882020) (lf 33537050976269) (lf 33537050976269)) (node (lf 5973286981) (lf 7896134304032744914996) (lf 5973286981) (lf 5973286981)) (node (lf 909355) (lf 16845684774) (lf 909355) (lf 909355)) (lf 3342681))) (node (node (node (lf 1597603) (lf 126452897726492) (lf 1597603) (lf 1597603)) (node (lf 3959791659) (lf 1080977167783411740) (lf 3959791659) (lf 3959791659)) (node (lf 16443482329) (lf 8855473095452583051340) (lf 16443482329) (lf 16443482329)) (node (lf 2007267) (lf 103363488743436) (lf 2007267) (lf 2007267))) (node (node (lf 918813498284261508) (lf 131950321729582) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 101716973740181) (lf 963882476215304222) (lf 101716973740181) (lf 101716973740181)) (node (lf 68725987057741) (lf 1117019159881777254) (lf 68725987057741) (lf 68725987057741)) (node (lf 1040507) (lf 5903651740395191353366) (lf 1040507) (lf 1040507))) (node (node (lf 1677910037) (lf 1008919575154917454) (lf 1677910037) (lf 1677910037)) (node (lf 1548465) (lf 94566456180780) (lf 1548465) (lf 1548465)) (node (lf 128108474179749) (lf 1022407285701640218) (lf 128108474179749) (lf 128108474179749)) (node (lf 3309863) (lf 103365099356196) (lf 3309863) (lf 3309863))) (node (node (lf 2080563215) (lf 126452293746693) (lf 2080563215) (lf 2080563215)) (node (lf 13758980291) (lf 8855464075059188760628) (lf 13758980291) (lf 13758980291)) (node (lf 2056395) (lf 15235219512) (lf 2056395) (lf 2056395)) (lf 3457381))) (node (node (node (lf 1171591) (lf 8925954078) (lf 1171591) (lf 1171591)) (node (lf 103915460059301) (lf 1080987063388209180) (lf 103915460059301) (lf 103915460059301)) (node (lf 5973401623) (lf 113258154115150) (lf 5973401623) (lf 5973401623)) (node (lf 8121131109) (lf 84671925010446) (lf 8121131109) (lf 8121131109))) (node (node (lf 3288473615) (lf 1008905281637974068) (lf 3288473615) (lf 3288473615)) (node (lf 1515687) (lf 1008923970718318622) (lf 1515687) (lf 1515687)) (node (lf 6510272543) (lf 15234859020) (lf 6510272543) (lf 6510272543)) (node (lf 1720444884832141422) (lf 6493974574551758274586) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 14563877013) (lf 1035945571099918422) (lf 14563877013) (lf 14563877013)) (node (lf 1613893) (lf 1008900880974168108) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266394278) (lf 1022407286104293408) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3309881) (lf 8560181059691454447664) (lf 3309881) (lf 3309881))) (node (node (lf 11208532131) (lf 6040043548) (lf 11208532131) (lf 11208532131)) (node (lf 121509793849485) (lf 112158642372666) (lf 121509793849485) (lf 121509793849485)) (node (lf 16980517101) (lf 16845946950) (lf 16980517101) (lf 16980517101)) (lf 3359091))) (node (node (node (lf 1253509) (lf 94561892663301) (lf 1253509) (lf 1253509)) (node (lf 8707709976289488437388) (lf 918828887084204062) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 66526426882121) (lf 1135024762298269782) (lf 66526426882121) (lf 66526426882121)) (node (lf 8523817079) (lf 127552879132686) (lf 8523817079) (lf 8523817079))) (node (node (lf 1543675923) (lf 6040272901) (lf 1543675923) (lf 1543675923)) (node (lf 11511308765289616048152) (lf 1135030259721961502) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 6510321753) (lf 16845488142) (lf 6510321753) (lf 6510321753)) (node (lf 3244303) (lf 103364428267546) (lf 3244303) (lf 3244303))) (node (node (lf 18143888236565) (lf 138546787336197) (lf 18143888236565) (lf 18143888236565)) (node (lf 98531217821732469624815622) (lf 98964502642734) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136904835915977) (lf 1022424878559035428) (lf 136904835915977) (lf 136904835915977)) (node (lf 3260743) (lf 120958896275516) (lf 3260743) (lf 3260743))) (node (node (lf 8412490009117514285188) (lf 1135001672419213340) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5302181903) (lf 1080989262411497530) (lf 5302181903) (lf 5302181903)) (node (lf 8523735119) (lf 5682263784414951669772) (lf 8523735119) (lf 8523735119)) (lf 3539325)))) (node (node (node (node (lf 548883) (lf 8925954076) (lf 548883) (lf 548883)) (node (lf 11342766245) (lf 112156226453532) (lf 11342766245) (lf 11342766245)) (node (lf 6107619411) (lf 1135019264605634636) (lf 6107619411) (lf 6107619411)) (node (lf 974965) (lf 738667310071709708) (lf 974965) (lf 974965))) (node (node (lf 11476885643) (lf 94566456066053) (lf 11476885643) (lf 11476885643)) (node (lf 12148170915) (lf 1116991671687872542) (lf 12148170915) (lf 12148170915)) (node (lf 9150593986187843141784) (lf 8855473106447699329120) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 136905641238745) (lf 91269397528596) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10268876947) (lf 1035940071326973957) (lf 10268876947) (lf 10268876947)) (node (lf 68723570860077) (lf 810742496966901804) (lf 68723570860077) (lf 68723570860077)) (node (lf 1892579) (lf 1022408384944848918) (lf 1892579) (lf 1892579)) (node (lf 3490077) (lf 107762877497376) (lf 3490077) (lf 3490077))) (node (node (lf 85837127663781805736280076) (lf 1117018059967332359) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 7047159881) (lf 963869282344288308) (lf 7047159881) (lf 7047159881)) (node (lf 109412288176133264657432618) (lf 1022438073504071728) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3539291))) (node (node (node (lf 172037) (lf 136348368306204) (lf 172037) (lf 172037)) (node (lf 26941055131685) (lf 117653784674332) (lf 26941055131685) (lf 26941055131685)) (node (lf 16443449493) (lf 963883575995449422) (lf 16443449493) (lf 16443449493)) (node (lf 2023651) (lf 9395896332) (lf 2023651) (lf 2023651))) (node (node (lf 1171471) (lf 98959939239941) (lf 1171471) (lf 1171471)) (node (lf 103916265447589) (lf 1080976068271767582) (lf 103916265447589) (lf 103916265447589)) (node (lf 12839366271999406604316) (lf 1022399588180606988) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 2072701) (lf 6936696430122569564182) (lf 2072701) (lf 2072701))) (node (node (lf 2214797333) (lf 1026933973798649934) (lf 2214797333) (lf 2214797333)) (node (lf 1450145) (lf 8265060173910305767468) (lf 1450145) (lf 1450145)) (node (lf 9003056068993060733092) (lf 846761398985261082) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3506477) (lf 120957285662756) (lf 3506477) (lf 3506477))) (node (node (lf 53328528777241) (lf 1135043453861691397) (lf 53328528777241) (lf 53328528777241)) (node (lf 1679437) (lf 8855473082258443518004) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 1022435875286089788) (lf 1941613) (lf 1941613)) (lf 3408231))) (node (node (node (lf 204817) (lf 123154228576286) (lf 204817) (lf 204817)) (node (lf 97318390243469) (lf 1035953265466703900) (lf 97318390243469) (lf 97318390243469)) (node (lf 119311441748119) (lf 1135020364251758670) (lf 119311441748119) (lf 119311441748119)) (node (lf 7852564533) (lf 87970459942926) (lf 7852564533) (lf 7852564533))) (node (node (lf 5435957261) (lf 1035926877187244037) (lf 5435957261) (lf 5435957261)) (node (lf 16577405079) (lf 117656200593438) (lf 16577405079) (lf 16577405079)) (node (lf 6107619407) (lf 1022401787338113038) (lf 6107619407) (lf 6107619407)) (node (lf 3211529) (lf 8117288053041151606810) (lf 3211529) (lf 3211529))) (node (node (lf 1269787) (lf 1117010364392734806) (lf 1269787) (lf 1269787)) (node (lf 11953940559313576148996) (lf 1116987273641672748) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 66527500755045) (lf 1022420480244023328) (lf 66527500755045) (lf 66527500755045)) (node (lf 3440955) (lf 118759067680816) (lf 3440955) (lf 3440955))) (node (node (lf 29140078370853) (lf 131948911771676) (lf 29140078370853) (lf 29140078370853)) (node (lf 1062970472097464516) (lf 117656200593466) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 15906676941) (lf 1859664) (lf 15906676941) (lf 15906676941)) (lf 3375481))) (node (node (node (lf 1384593) (lf 963864887183458348) (lf 1384593) (lf 1384593)) (node (lf 62125695688749) (lf 1026915279751708702) (lf 62125695688749) (lf 62125695688749)) (node (lf 12691900403601495359512) (lf 1135030259721961562) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 8523800663) (lf 5903651739295679725588) (lf 8523800663) (lf 8523800663))) (node (node (lf 5570224147) (lf 125353251864634) (lf 5570224147) (lf 5570224147)) (node (lf 2039993) (lf 125352782102558) (lf 2039993) (lf 2039993)) (node (lf 6510288929) (lf 1022407285298987028) (lf 6510288929) (lf 6510288929)) (node (lf 3178773) (lf 8117540254620284813338) (lf 3178773) (lf 3178773))) (node (node (lf 15944730714125) (lf 1026943867054456837) (lf 15944730714125) (lf 15944730714125)) (node (lf 127008023109831) (lf 98962086772788) (lf 127008023109831) (lf 127008023109831)) (node (lf 136904835899593) (lf 1022438072698765348) (lf 136904835899593) (lf 136904835899593)) (node (lf 3457357) (lf 127556503011396) (lf 3457357) (lf 3457357))) (node (node (lf 1368103) (lf 8456093724) (lf 1368103) (lf 1368103)) (node (lf 130855776895118) (lf 1135039055815114810) (lf 130855776895118) (lf 130855776895118)) (node (lf 16040911055) (lf 666609716033650700) (lf 16040911055) (lf 16040911055)) (lf 3441023)))) (node (node (node (node (lf 1597573) (lf 117656804573212) (lf 1597573) (lf 1597573)) (node (lf 11879653541) (lf 1117004865827602460) (lf 11879653541) (lf 11879653541)) (node (lf 14430134467) (lf 8855446073854818779212) (lf 14430134467) (lf 14430134467)) (node (lf 974947) (lf 7231916387398939181068) (lf 974947) (lf 974947))) (node (node (lf 42334217805837) (lf 3892690949) (lf 42334217805837) (lf 42334217805837)) (node (lf 1482805) (lf 6040272926) (lf 1482805) (lf 1482805)) (node (lf 104576584816600607743361050) (lf 1080987064327864416) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1121531563521933528) (lf 8117414150532183326740) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1237015) (lf 1117004865827602437) (lf 1237015) (lf 1237015)) (node (lf 68723570810909) (lf 9297969755648862617644) (lf 68723570810909) (lf 68723570810909)) (node (lf 57731139018789) (lf 124804636737558) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244321) (lf 10738073632) (lf 3244321) (lf 3244321))) (node (node (lf 18144022454287) (lf 125353252077668) (lf 18144022454287) (lf 18144022454287)) (node (lf 14564270277) (lf 1116991671688183860) (lf 14564270277) (lf 14564270277)) (node (lf 1941707) (lf 11812167728) (lf 1941707) (lf 1941707)) (lf 3244383))) (node (node (node (lf 1220741) (lf 8455946245) (lf 1220741) (lf 1220741)) (node (lf 59926672416781) (lf 125351037190172) (lf 59926672416781) (lf 59926672416781)) (node (lf 1098999269854691524) (lf 8855401038958056620110) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 2056403) (lf 127552744914956) (lf 2056403) (lf 2056403))) (node (node (lf 81605370723245044590043142) (lf 927840488210939956) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 6936804533563976614036) (lf 963883575726948382) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16980353229) (lf 1022408384273760268) (lf 16980353229) (lf 16980353229)) (node (lf 14020088513050138345532) (lf 96767089967126) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 5972959257) (lf 1135020364721520718) (lf 5972959257) (lf 5972959257)) (node (lf 12416589985) (lf 9298077842039919706156) (lf 12416589985) (lf 12416589985)) (node (lf 108203214782563847118798918) (lf 124804905173018) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3375413) (lf 107763280150566) (lf 3375413) (lf 3375413))) (node (node (lf 10625756950164884652056) (lf 138547391611004) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 51132727140365) (lf 9298239976024551850036) (lf 51132727140365) (lf 51132727140365)) (node (lf 7584194605) (lf 16845865020) (lf 7584194605) (lf 7584194605)) (lf 3457387))) (node (node (node (lf 598057) (lf 126450682544135) (lf 598057) (lf 598057)) (node (lf 130304812884133) (lf 1080990361923141660) (lf 130304812884133) (lf 130304812884133)) (node (lf 1108004270019068102) (lf 1117010363385856086) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 16712114357) (lf 96766553096206) (lf 16712114357) (lf 16712114357))) (node (node (lf 9731956877) (lf 1116991671687872517) (lf 9731956877) (lf 9731956877)) (node (lf 1368215) (lf 131948912263198) (lf 1368215) (lf 1368215)) (node (lf 6107553823) (lf 1022408384407977998) (lf 6107553823) (lf 6107553823)) (node (lf 3326217) (lf 90170288537626) (lf 3326217) (lf 3326217))) (node (node (lf 50031738740763) (lf 123154228576346) (lf 50031738740763) (lf 50031738740763)) (node (lf 125907840344261) (lf 9298167914032467279916) (lf 125907840344261) (lf 125907840344261)) (node (lf 66528037642341) (lf 1022438072430329888) (lf 66528037642341) (lf 66528037642341)) (node (lf 3350935) (lf 107764488110136) (lf 3350935) (lf 3350935))) (node (node (lf 88253503491431971867082756) (lf 810742494416699420) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8707854107422429315212) (lf 131948912263226) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906480301) (lf 15235481688) (lf 15906480301) (lf 15906480301)) (lf 3187075))) (node (node (node (lf 1646761) (lf 1008900880973791237) (lf 1646761) (lf 1646761)) (node (lf 11216124826914660876304) (lf 113254932529182) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14564384969) (lf 1117018059967332442) (lf 14564384969) (lf 14564384969)) (node (lf 2040055) (lf 8117261028144852451348) (lf 2040055) (lf 2040055))) (node (node (lf 14161191059) (lf 136347495383045) (lf 14161191059) (lf 14161191059)) (node (lf 16711622825) (lf 1117024657037197342) (lf 16711622825) (lf 16711622825)) (node (lf 53332555735073) (lf 1022420479438716948) (lf 53332555735073) (lf 53332555735073)) (node (lf 3293461) (lf 6493992592248802672672) (lf 3293461) (lf 3293461))) (node (node (lf 51129237069837) (lf 1080987064797626464) (lf 51129237069837) (lf 51129237069837)) (node (lf 8486466157489772093574) (lf 1135006070465839156) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 9150666052579048063144) (lf 1022413883576811558) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3244369) (lf 14764703824) (lf 3244369) (lf 3244369))) (node (node (lf 1035920284480454790) (lf 1008905279020367900) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 53331750412365) (lf 7896134317226884448332) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856716849) (lf 5903651734897633214476) (lf 62129856716849) (lf 62129856716849)) (lf 125353386082309))))) (node (node (node (node (node (lf 155653) (lf 94566925828124) (lf 155653) (lf 155653)) (node (lf 7046766631) (lf 113254932627484) (lf 7046766631) (lf 7046766631)) (node (lf 62127843418129) (lf 963882476483821644) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507057856689) (lf 6493974566855176880140) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 9597722763) (lf 1035922479140667397) (lf 9597722763) (lf 9597722763)) (node (lf 132503030833297) (lf 8456093726) (lf 132503030833297) (lf 132503030833297)) (node (lf 123709622509721) (lf 131949851967578) (lf 123709622509721) (lf 123709622509721)) (node (lf 66528306077785) (lf 6936696429023057936404) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14161240211) (lf 927853682350473292) (lf 14161240211) (lf 14161240211)) (node (lf 94905178115550791936065562) (lf 138546921832478) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 123709823844512) (lf 1044959918052671508) (lf 123709823844512) (lf 123709823844512)) (node (lf 3277079) (lf 792721500716531744) (lf 3277079) (lf 3277079))) (node (node (lf 33537319477261) (lf 1035953267547095140) (lf 33537319477261) (lf 33537319477261)) (node (lf 5973286983) (lf 8265060178308352278580) (lf 5973286983) (lf 5973286983)) (node (lf 909421) (lf 1022438072832983078) (lf 909421) (lf 909421)) (lf 3227993))) (node (node (node (lf 1597579) (lf 125353251864604) (lf 1597579) (lf 1597579)) (node (lf 15637881001) (lf 1008919572671741980) (lf 15637881001) (lf 15637881001)) (node (lf 14832787605) (lf 8855464088253328293964) (lf 14832787605) (lf 14832787605)) (node (lf 111830139851395718072385586) (lf 7231970430594467725324) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 112711552835723) (lf 8926216238) (lf 112711552835723) (lf 112711552835723)) (node (lf 93089501971846011145191444) (lf 138546787074078) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 68725718605901) (lf 1117018060370149476) (lf 68725718605901) (lf 68725718605901)) (node (lf 1121530463204868280) (lf 9932767252) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 14429642899) (lf 113255738097669) (lf 14429642899) (lf 14429642899)) (node (lf 139100905971885) (lf 1080958476085575724) (lf 139100905971885) (lf 139100905971885)) (node (lf 130307766132933) (lf 16845553686) (lf 130307766132933) (lf 130307766132933)) (node (lf 3260709) (lf 96768029491236) (lf 3260709) (lf 3260709))) (node (node (lf 17044242358287) (lf 1117019159478976519) (lf 17044242358287) (lf 17044242358287)) (node (lf 5302231115) (lf 9298167918430513791028) (lf 5302231115) (lf 5302231115)) (node (lf 1958059) (lf 1022435875017654328) (lf 1958059) (lf 1958059)) (lf 3375461))) (node (node (node (lf 188423) (lf 98959536406533) (lf 188423) (lf 188423)) (node (lf 90673421238057828838834188) (lf 8456454172) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1098999269854576788) (lf 1080977167783510094) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 9224480056518695862450) (lf 82472901722126) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1187857) (lf 98964972716084) (lf 1187857) (lf 1187857)) (node (lf 9002857885867424645268) (lf 1135020364117164062) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510305311) (lf 1022435872064864268) (lf 6510305311) (lf 6510305311)) (node (lf 1139548161054572732) (lf 118757322850326) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 14563877015) (lf 1008923973335646294) (lf 14563877015) (lf 14563877015)) (node (lf 13624729795) (lf 963864884297777196) (lf 13624729795) (lf 13624729795)) (node (lf 131407277777063) (lf 1044959918455324698) (lf 131407277777063) (lf 131407277777063)) (node (lf 3211577) (lf 882802289357127728) (lf 3211577) (lf 3211577))) (node (node (lf 15100813457) (lf 112155286552604) (lf 15100813457) (lf 15100813457)) (node (lf 100344827939107644646129676) (lf 1008918473160097850) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8389500973) (lf 1022438074980466758) (lf 8389500973) (lf 8389500973)) (lf 3441009))) (node (node (node (lf 1384583) (lf 94566925844524) (lf 1384583) (lf 1384583)) (node (lf 8707655931444491223180) (lf 131949851967516) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1108003719927611542) (lf 9298167937122211463254) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16443547829) (lf 9530114062) (lf 16443547829) (lf 16443547829))) (node (node (lf 11879587985) (lf 112155286781957) (lf 11879587985) (lf 11879587985)) (node (lf 1405154423310975000) (lf 1035951066443415582) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 8523472927) (lf 1022435872199081998) (lf 8523472927) (lf 8523472927)) (node (lf 3326221) (lf 846761397710192666) (lf 3326221) (lf 3326221))) (node (node (lf 1269898) (lf 131950321729626) (lf 1269898) (lf 1269898)) (node (lf 56630687948871) (lf 1080958477025542188) (lf 56630687948871) (lf 56630687948871)) (node (lf 128108608659625) (lf 1022413883442593828) (lf 128108608659625) (lf 128108608659625)) (node (lf 3162439) (lf 108864268189756) (lf 3162439) (lf 3162439))) (node (node (lf 125905692598437) (lf 1008900880973791260) (lf 125905692598437) (lf 125905692598437)) (node (lf 44535523106831) (lf 1080987063388209210) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584210991) (lf 15571116136) (lf 7584210991) (lf 7584210991)) (lf 3441021)))) (node (node (node (node (lf 155659) (lf 98964972404764) (lf 155659) (lf 155659)) (node (lf 3825606697) (lf 138546787074076) (lf 3825606697) (lf 3825606697)) (node (lf 101553901350691461298454544) (lf 1035940071327088716) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 132507124990128) (lf 87970325725196) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 10403045515) (lf 1116987274514333740) (lf 10403045515) (lf 10403045515)) (node (lf 1466419) (lf 98962086723614) (lf 1466419) (lf 1466419)) (node (lf 15101272217) (lf 8855464099248444571744) (lf 15101272217) (lf 15101272217)) (node (lf 136905775456473) (lf 6936714443421567451156) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10182728842672787832836) (lf 1008918475643289676) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 33539064504349) (lf 810742494819418156) (lf 33539064504349) (lf 33539064504349)) (node (lf 827491) (lf 1130488178931875862) (lf 827491) (lf 827491)) (node (lf 3375389) (lf 101165807632416) (lf 3375389) (lf 3375389))) (node (node (lf 51129237020685) (lf 1080989262411497479) (lf 51129237020685) (lf 51129237020685)) (node (lf 7047028805) (lf 927840485325258804) (lf 7047028805) (lf 7047028805)) (node (lf 811083) (lf 1022418282294476848) (lf 811083) (lf 811083)) (lf 3359067))) (node (node (node (lf 7158066364012550996100) (lf 131948911755269) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3959808043) (lf 1117005965339246620) (lf 3959808043) (lf 3959808043)) (node (lf 14832836757) (lf 9150621000632472748108) (lf 14832836757) (lf 14832836757)) (node (lf 2007251) (lf 8117450174931155845132) (lf 2007251) (lf 2007251))) (node (node (lf 7527046280383705464964) (lf 136348368306222) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 103915996995749) (lf 112156226453534) (lf 103915996995749) (lf 103915996995749)) (node (lf 53332555702301) (lf 1117024657439916144) (lf 53332555702301) (lf 53332555702301)) (node (lf 1007707) (lf 6936669408524805292054) (lf 1007707) (lf 1007707))) (node (node (lf 2214797335) (lf 1008919575289135182) (lf 2214797335) (lf 2214797335)) (node (lf 1548449) (lf 7600977387255553949740) (lf 1548449) (lf 1548449)) (node (lf 9003074085041039229124) (lf 1022408385213284378) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3375405) (lf 107763145932836) (lf 3375405) (lf 3375405))) (node (node (lf 1318945) (lf 1135039055815114757) (lf 1318945) (lf 1318945)) (node (lf 13758980235) (lf 9150611980239078457396) (lf 13758980235) (lf 13758980235)) (node (lf 2056363) (lf 16845832248) (lf 2056363) (lf 2056363)) (lf 3506533))) (node (node (node (lf 1237127) (lf 113258757996574) (lf 1237127) (lf 1237127)) (node (lf 95119232770189) (lf 1117015860944044060) (lf 95119232770189) (lf 95119232770189)) (node (lf 65426915254343) (lf 8855446074954330406990) (lf 65426915254343) (lf 65426915254343)) (node (lf 8121131061) (lf 6493974567954688507918) (lf 8121131061) (lf 8121131061))) (node (node (lf 5435957263) (lf 1026919677798285317) (lf 5435957263) (lf 5435957263)) (node (lf 1515671) (lf 1080981565829988382) (lf 1515671) (lf 1515671)) (node (lf 8523620431) (lf 16845471756) (lf 8523620431) (lf 8523620431)) (node (lf 3416479) (lf 6936696432321592819738) (lf 3416479) (lf 3416479))) (node (node (lf 12416458905) (lf 1080981567239487574) (lf 12416458905) (lf 12416458905)) (node (lf 55530505183301) (lf 1026915279752085548) (lf 55530505183301) (lf 55530505183301)) (node (lf 9076870067985174806694) (lf 1022408385615937568) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3326265) (lf 108863462883376) (lf 3326265) (lf 3326265))) (node (node (lf 11476967587) (lf 123151745007644) (lf 11476967587) (lf 11476967587)) (node (lf 121509793800333) (lf 963883575726948410) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175177933) (lf 124809065988176) (lf 16175177933) (lf 16175177933)) (lf 3424627))) (node (node (node (lf 1384581) (lf 94566925942828) (lf 1384581) (lf 1384581)) (node (lf 26941189316623) (lf 963864884028997662) (lf 26941189316623) (lf 26941189316623)) (node (lf 12691900407449987498056) (lf 1026943867054456922) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 8121147495) (lf 5903633724897170210836) (lf 8121147495) (lf 8121147495))) (node (node (lf 1812111379) (lf 8926216250) (lf 1812111379) (lf 1812111379)) (node (lf 1515701) (lf 123153758814238) (lf 1515701) (lf 1515701)) (node (lf 6510321745) (lf 1022399588717477908) (lf 6510321745) (lf 6510321745)) (node (lf 3260687) (lf 8117450182627737239578) (lf 3260687) (lf 3260687))) (node (node (lf 18143888236557) (lf 138547391594586) (lf 18143888236557) (lf 18143888236557)) (node (lf 98531217821735768226848774) (lf 1117015860944044078) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 136905372803301) (lf 1022425978070679588) (lf 136905372803301) (lf 136905372803301)) (node (lf 3342663) (lf 127555966140476) (lf 3342663) (lf 3342663))) (node (node (lf 8412526037914533249156) (lf 94566456066076) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 130855776895174) (lf 1135032458745249850) (lf 130855776895174) (lf 130855776895174)) (node (lf 8523735087) (lf 5903624713299868942348) (lf 8523735087) (lf 8523735087)) (lf 3359103)))) (node (node (node (node (lf 1138821) (lf 112155286536197) (lf 1138821) (lf 1138821)) (node (lf 11879653543) (lf 1008918473160097820) (lf 11879653543) (lf 11879653543)) (node (lf 1761491) (lf 112158642487372) (lf 1761491) (lf 1761491)) (node (lf 958563) (lf 8117306059743079727116) (lf 958563) (lf 958563))) (node (node (lf 13624369291) (lf 94566926499884) (lf 13624369291) (lf 13624369291)) (node (lf 12148170899) (lf 1135006070465789982) (lf 12148170899) (lf 12148170899)) (node (lf 6241869851) (lf 9150621011627589025888) (lf 6241869851) (lf 6241869851)) (node (lf 136905641238713) (lf 8117360107336654782484) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12147925139) (lf 1035940073407561804) (lf 12147925139) (lf 12147925139)) (node (lf 68723570860061) (lf 8264952087519248678956) (lf 68723570860061) (lf 68723570860061)) (node (lf 1859779) (lf 1022418280549646358) (lf 1859779) (lf 1859779)) (node (lf 3522845) (lf 108862389141536) (lf 3522845) (lf 3522845))) (node (node (lf 85837127663780156267462668) (lf 1135032458745249797) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 13490512069) (lf 1008905279020679220) (lf 13490512069) (lf 13490512069)) (node (lf 1958125) (lf 1044959919931719728) (lf 1958125) (lf 1958125)) (lf 3178845))) (node (node (node (lf 303109) (lf 136347495137287) (lf 303109) (lf 303109)) (node (lf 33538393350181) (lf 1008923970718318620) (lf 33538393350181) (lf 33538393350181)) (node (lf 14832672917) (lf 8265105228598277226574) (lf 14832672917) (lf 14832672917)) (node (lf 2023635) (lf 118756651761676) (lf 2023635) (lf 2023635))) (node (node (lf 43433863667727) (lf 98964972453940) (lf 43433863667727) (lf 43433863667727)) (node (lf 103916265447573) (lf 1117004865827602462) (lf 103916265447573) (lf 103916265447573)) (node (lf 15101305037) (lf 1022401787203895308) (lf 15101305037) (lf 15101305037)) (node (lf 14020088513050675347548) (lf 87970996813846) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 3825410069) (lf 1035941170838618117) (lf 3825410069) (lf 3825410069)) (node (lf 12685090993) (lf 8486421102795223040044) (lf 12685090993) (lf 12685090993)) (node (lf 9003074083391570215076) (lf 1022420479841370138) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3522861) (lf 96768163708966) (lf 3522861) (lf 3522861))) (node (node (lf 53328528777233) (lf 1135043454465704056) (lf 53328528777233) (lf 53328528777233)) (node (lf 42336231399437) (lf 9150620987438333214772) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584194661) (lf 1022438074309378108) (lf 7584194661) (lf 7584194661)) (lf 3457383))) (node (node (node (lf 335889) (lf 123151745007623) (lf 335889) (lf 335889)) (node (lf 130304007577765) (lf 1080989262411497500) (lf 130304007577765) (lf 130304007577765)) (node (lf 135804250415303) (lf 1008923970718351446) (lf 135804250415303) (lf 135804250415303)) (node (lf 16980582645) (lf 90169483231246) (lf 16980582645) (lf 16980582645))) (node (node (lf 3288604689) (lf 1035926879402246196) (lf 3288604689) (lf 3288604689)) (node (lf 1466535) (lf 123151745499166) (lf 1466535) (lf 1466535)) (node (lf 8523571287) (lf 1130488178395004942) (lf 8523571287) (lf 8523571287)) (node (lf 3227913) (lf 87971265249306) (lf 3227913) (lf 3227913))) (node (node (lf 32437673631771) (lf 1135024762768031830) (lf 32437673631771) (lf 32437673631771)) (node (lf 11953940561512800755716) (lf 94566456442924) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 57731273498665) (lf 1022425977802244128) (lf 57731273498665) (lf 57731273498665)) (node (lf 3473723) (lf 120958090969136) (lf 3473723) (lf 3473723))) (node (node (lf 55528357437477) (lf 136347495153692) (lf 55528357437477) (lf 55528357437477)) (node (lf 990904631520952460) (lf 123151745499194) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 15906676909) (lf 2056272) (lf 15906676909) (lf 15906676909)) (lf 3408249))) (node (node (node (lf 1646737) (lf 94564040146949) (lf 1646737) (lf 1646737)) (node (lf 62125695688745) (lf 1035922479140667422) (lf 62125695688745) (lf 62125695688745)) (node (lf 103972048137830297584074776) (lf 123153758814298) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 7986798679) (lf 6493947549655459119124) (lf 7986798679) (lf 7986798679))) (node (node (lf 10134659219) (lf 125353386082362) (lf 10134659219) (lf 10134659219)) (node (lf 16711622837) (lf 1080990361923141662) (lf 16711622837) (lf 16711622837)) (node (lf 6510223393) (lf 1022408384810631188) (lf 6510223393) (lf 6510223393)) (node (lf 3195157) (lf 118757591285786) (lf 3195157) (lf 3195157))) (node (node (lf 33537051025429) (lf 1026943869269082208) (lf 33537051025429) (lf 33537051025429)) (node (lf 7896134315035445444742) (lf 1008905279020417076) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136905372803273) (lf 1044959919126413348) (lf 136905372803273) (lf 136905372803273)) (node (lf 3490125) (lf 13288210502) (lf 3490125) (lf 3490125))) (node (node (lf 10847144904496058220550) (lf 98959939239964) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 130855776862350) (lf 131949851967546) (lf 130855776862350) (lf 130855776862350)) (node (lf 131957436235982) (lf 8117234002149041668108) (lf 131957436235982) (lf 131957436235982)) (lf 3473791)))) (node (node (node (node (lf 1138823) (lf 6040027141) (lf 1138823) (lf 1138823)) (node (lf 12416524453) (lf 1135019264605519900) (lf 12416524453) (lf 12416524453)) (node (lf 14430134419) (lf 9150593979034708475980) (lf 14430134419) (lf 14430134419)) (node (lf 974899) (lf 792710505600253964) (lf 974899) (lf 974899))) (node (node (lf 80999653353768227677749252) (lf 8925954094) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 33538930286629) (lf 123151745237022) (lf 33538930286629) (lf 33538930286629)) (node (lf 1810525) (lf 1117015861346893920) (lf 1810525) (lf 1810525)) (node (lf 1121531563521933496) (lf 103364025614356) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10256524826167014998022) (lf 1117004866700378188) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 68723570745373) (lf 810742499382820908) (lf 68723570745373) (lf 68723570745373)) (node (lf 107598678076773038304280644) (lf 1022435872735952918) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3277089) (lf 118757993938976) (lf 3277089) (lf 3277089))) (node (node (lf 2214846491) (lf 125353386295396) (lf 2214846491) (lf 2214846491)) (node (lf 15638012101) (lf 1135006070466101300) (lf 15638012101) (lf 15638012101)) (node (lf 1941675) (lf 16845766704) (lf 1941675) (lf 1941675)) (lf 3277151))) (node (node (node (lf 1351813) (lf 8926511132) (lf 1351813) (lf 1351813)) (node (lf 33538124849165) (lf 126450683035676) (lf 33538124849165) (lf 33538124849165)) (node (lf 990910679371776148) (lf 9298122896727891165262) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 2056371) (lf 6936642382528994508814) (lf 2056371) (lf 2056371))) (node (node (lf 113809185431691) (lf 927840488345157684) (lf 113809185431691) (lf 113809185431691)) (node (lf 9002857885867424759972) (lf 113255738097694) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 138553499295948) (lf 1022418279878557708) (lf 138553499295948) (lf 138553499295948)) (node (lf 114852565098911132447113276) (lf 101165136543766) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 5973155865) (lf 117653784674309) (lf 5973155865) (lf 5973155865)) (node (lf 103366442483872) (lf 918828890439909420) (lf 103366442483872) (lf 103366442483872)) (node (lf 108203214782563847118798886) (lf 137999044706330) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3424565) (lf 11140726822) (lf 3424565) (lf 3424565))) (node (node (lf 10625756950164884652048) (lf 94560953024540) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 51132458639373) (lf 1080962875072053300) (lf 51132458639373) (lf 51132458639373)) (node (lf 8389501029) (lf 15235317828) (lf 8389501029) (lf 8389501029)) (lf 3539307))) (node (node (node (lf 79791760605869320014184452) (lf 136347495153669) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 130303739076749) (lf 1117019159478976540) (lf 130303739076749) (lf 130303739076749)) (node (lf 972895731106496662) (lf 1135024762163773526) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 16980549861) (lf 101164599672846) (lf 16980549861) (lf 16980549861))) (node (node (lf 10805715087) (lf 1116991672560844852) (lf 10805715087) (lf 10805715087)) (node (lf 2023591) (lf 136347495645214) (lf 2023591) (lf 2023591)) (node (lf 8523571231) (lf 1022413881966198798) (lf 8523571231) (lf 8523571231)) (node (lf 3178765) (lf 91269800181786) (lf 3178765) (lf 3178765))) (node (node (lf 85232590831888008332066826) (lf 125351037190149) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15369609413) (lf 1008900882987483180) (lf 15369609413) (lf 15369609413)) (node (lf 66527500738601) (lf 1044959918857977888) (lf 66527500738601) (lf 66527500738601)) (node (lf 3547567) (lf 12348686392) (lf 3547567) (lf 3547567))) (node (node (lf 88255274414891845003001860) (lf 94561892663324) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1062970472097415308) (lf 136347495645242) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1957999) (lf 16846094424) (lf 1957999) (lf 1957999)) (lf 3219847))) (node (node (node (lf 7379454317793767374980) (lf 1008900883457245228) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11879686313) (lf 6040174622) (lf 11879686313) (lf 11879686313)) (node (lf 16711885015) (lf 125352782102618) (lf 16711885015) (lf 16711885015)) (node (lf 16577781975) (lf 84672327663636) (lf 16577781975) (lf 16577781975))) (node (node (lf 10403111059) (lf 136348368306234) (lf 10403111059) (lf 10403111059)) (node (lf 16711622809) (lf 1135039055815114782) (lf 16711622809) (lf 16711622809)) (node (lf 53332287299617) (lf 1022425976996937748) (lf 53332287299617) (lf 53332287299617)) (node (lf 3326229) (lf 6789140497428692369440) (lf 3326229) (lf 3326229))) (node (node (lf 51131384569883) (lf 1080987064931844192) (lf 51131384569883) (lf 51131384569883)) (node (lf 8486466157489704943750) (lf 98964502691892) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8855486620552901755048) (lf 1022420480646676518) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3260753) (lf 15570108496) (lf 3260753) (lf 3260753))) (node (node (lf 1384489) (lf 1026919677798285340) (lf 1384489) (lf 1384489)) (node (lf 62127843434573) (lf 927853679464792140) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129454063665) (lf 6936669403027247153164) (lf 62129454063665) (lf 62129454063665)) (lf 126452897726469))))) (node (node (node (node (node (lf 548869) (lf 8925855772) (lf 548869) (lf 548869)) (node (lf 3288670245) (lf 6040272924) (lf 3288670245) (lf 3288670245)) (node (lf 62128917192777) (lf 963882478899740748) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507124990184) (lf 6936696424625011425292) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 10403029131) (lf 1035922481221517356) (lf 10403029131) (lf 10403029131)) (node (lf 16174686377) (lf 98959939239966) (lf 16174686377) (lf 16174686377)) (node (lf 136903762043033) (lf 136347898544218) (lf 136903762043033) (lf 136903762043033)) (node (lf 66527500640313) (lf 720657309608706068) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 7748434236364146507923) (lf 963882479369502796) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11585104749883086422042) (lf 963864884029014060) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15101296800) (lf 15234924564) (lf 15101296800) (lf 15101296800)) (node (lf 3293463) (lf 8117360113933724549152) (lf 3293463) (lf 3293463))) (node (node (lf 51129505521677) (lf 1035953267681312868) (lf 51129505521677) (lf 51129505521677)) (node (lf 7047028807) (lf 8486421107193269551156) (lf 7047028807) (lf 7047028807)) (node (lf 893003) (lf 1044959919260631078) (lf 893003) (lf 893003)) (lf 3277145))) (node (node (node (lf 1335443) (lf 125353386082332) (lf 1335443) (lf 1335443)) (node (lf 1400875) (lf 1026933971449659420) (lf 1400875) (lf 1400875)) (node (lf 14161584277) (lf 9150611993433217990732) (lf 14161584277) (lf 14161584277)) (node (lf 2023669) (lf 846753701128798220) (lf 2023669) (lf 2023669))) (node (node (lf 112711552868493) (lf 125353251864622) (lf 112711552868493) (lf 112711552868493)) (node (lf 93091568025198314593337380) (lf 8456192030) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 51133398229021) (lf 1135032458879664228) (lf 51133398229021) (lf 51133398229021)) (node (lf 2056315) (lf 120956211920916) (lf 2056315) (lf 2056315))) (node (node (lf 963853893275631750) (lf 113258623877198) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 138551150149804) (lf 1116987273641410604) (lf 138551150149804) (lf 138551150149804)) (node (lf 130307766132901) (lf 1022405086678351898) (lf 130307766132901) (lf 130307766132901)) (node (lf 3309861) (lf 101166076067876) (lf 3309861) (lf 3309861))) (node (node (lf 2080595991) (lf 1135033558256893957) (lf 2080595991) (lf 2080595991)) (node (lf 6107537483) (lf 1008905281033994292) (lf 6107537483) (lf 6107537483)) (node (lf 1859787) (lf 1022438074040942648) (lf 1859787) (lf 1859787)) (lf 3391845))) (node (node (node (lf 319495) (lf 98964972404766) (lf 319495) (lf 319495)) (node (lf 90673421238059478307602444) (lf 1026943867054456860) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1761367) (lf 1117005965339344974) (lf 1761367) (lf 1761367)) (node (lf 2007157) (lf 5903651735997144842254) (lf 2007157) (lf 2007157))) (node (node (lf 1140973581) (lf 98965106933812) (lf 1140973581) (lf 1140973581)) (node (lf 1515699) (lf 113258154016798) (lf 1515699) (lf 1515699)) (node (lf 6510272591) (lf 1022438071088152588) (lf 6510272591) (lf 6510272591)) (node (lf 1139548160517701820) (lf 120956346138646) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 10805780629) (lf 1026938371845161046) (lf 10805780629) (lf 10805780629)) (node (lf 14161600707) (lf 8855401020266358947884) (lf 14161600707) (lf 14161600707)) (node (lf 128108608413863) (lf 15234973722) (lf 128108608413863) (lf 128108608413863)) (node (lf 3227961) (lf 8117450194722365145136) (lf 3227961) (lf 3227961))) (node (node (lf 123156108083344) (lf 113254932398108) (lf 123156108083344) (lf 123156108083344)) (node (lf 100344827939109294114897932) (lf 1026932871938015290) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7315497005) (lf 1044959921408114758) (lf 7315497005) (lf 7315497005)) (lf 3457393))) (node (node (node (lf 1646727) (lf 810742494416699397) (lf 1646727) (lf 1646727)) (node (lf 8707709976289488486540) (lf 138546921832476) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1777753) (lf 1008923972731666518) (lf 1777753) (lf 1777753)) (node (lf 2007221) (lf 118756785979406) (lf 2007221) (lf 2007221))) (node (node (lf 792721505079378060) (lf 112159112134714) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 11511308765289616048152) (lf 1080987063388209182) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 12913153246644708950046) (lf 1044959917650018318) (lf 12913153246644708950046) (lf 12913153246644708950046)) (node (lf 3162383) (lf 7969840201240773361690) (lf 3162383) (lf 3162383))) (node (node (lf 10403070090) (lf 136347495645189) (lf 10403070090) (lf 10403070090)) (node (lf 98530627489893313900199942) (lf 9298276000423524368428) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136905372803303) (lf 1022418281489170468) (lf 136905372803303) (lf 136905372803303)) (node (lf 3211591) (lf 12617121852) (lf 3211591) (lf 3211591))) (node (node (lf 125906229502117) (lf 1026915279751708700) (lf 125906229502117) (lf 125906229502117)) (node (lf 7449747535) (lf 1117015860944044090) (lf 7449747535) (lf 7449747535)) (node (lf 8523735143) (lf 16846225512) (lf 8523735143) (lf 8523735143)) (lf 3473789)))) (node (node (node (node (lf 548875) (lf 98965106622492) (lf 548875) (lf 548875)) (node (lf 7046832169) (lf 8456192028) (lf 7046832169) (lf 7046832169)) (node (lf 101553901350691461164236816) (lf 1080976068271882316) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 132507124957360) (lf 6936714439023520940044) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 11476787339) (lf 1135001672419213317) (lf 11476787339) (lf 11476787339)) (node (lf 3959857203) (lf 1008905279020367902) (lf 3959857203) (lf 3959857203)) (node (lf 16711885001) (lf 9150612004428334268512) (lf 16711885001) (lf 16711885001)) (node (lf 136905775456441) (lf 8560027921910960783380) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10182836929063844724740) (lf 1026932871938015237) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 68723570860085) (lf 7600869300864496861228) (lf 68723570860085) (lf 68723570860085)) (node (lf 843875) (lf 1022405086409916438) (lf 843875) (lf 843875)) (node (lf 3440925) (lf 8117414157129253093408) (lf 3440925) (lf 3440925))) (node (node (lf 51131384569877) (lf 1117018059967332357) (lf 51131384569877) (lf 51131384569877)) (node (lf 5973352521) (lf 8265069185507607035956) (lf 5973352521) (lf 5973352521)) (node (lf 811051) (lf 1022425978875985968) (lf 811051) (lf 811051)) (lf 3440987))) (node (node (node (lf 1089541) (lf 131950321729564) (lf 1089541) (lf 1089541)) (node (lf 11611234443) (lf 1135020364117164060) (lf 11611234443) (lf 11611234443)) (node (lf 16443449541) (lf 1080976069211586636) (lf 16443449541) (lf 16443449541)) (node (lf 2007219) (lf 107761535320076) (lf 2007219) (lf 2007219))) (node (node (lf 918828891447050372) (lf 138547391594542) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 103915996995733) (lf 1008918473160097822) (lf 103915996995733) (lf 103915996995733)) (node (lf 68725987057693) (lf 1135039055949430896) (lf 68725987057693) (lf 68725987057693)) (node (lf 1007675) (lf 84672461881366) (lf 1007675) (lf 1007675))) (node (node (lf 3825410071) (lf 1026933971449659397) (lf 3825410071) (lf 3825410071)) (node (lf 1515697) (lf 7896125292435443646508) (lf 1515697) (lf 1515697)) (node (lf 9003074085041039229092) (lf 1022413882771505178) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3440941) (lf 11006509092) (lf 3440941) (lf 3440941))) (node (node (lf 53328528793629) (lf 1135039056419192944) (lf 53328528793629) (lf 53328528793629)) (node (lf 13893198019) (lf 9298185932829023305780) (lf 13893198019) (lf 13893198019)) (node (lf 1663147) (lf 1022425979681292348) (lf 1663147) (lf 1663147)) (lf 3539301))) (node (node (node (lf 1368199) (lf 9060433950) (lf 1368199) (lf 1368199)) (node (lf 103915460059277) (lf 1135030259721961500) (lf 103915460059277) (lf 103915460059277)) (node (lf 48934106488855) (lf 1008919574685155406) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389566565) (lf 6936696425724523053070) (lf 8389566565) (lf 8389566565))) (node (node (lf 2214731789) (lf 1026919680013271092) (lf 2214731789) (lf 2214731789)) (node (lf 2023609) (lf 1117010363385823262) (lf 2023609) (lf 2023609)) (node (lf 6510207007) (lf 1022398488803180558) (lf 6510207007) (lf 6510207007)) (node (lf 3383707) (lf 7231844337501482516506) (lf 3383707) (lf 3383707))) (node (node (lf 14563942553) (lf 1117010363385823237) (lf 14563942553) (lf 14563942553)) (node (lf 11953832472922519257092) (lf 1035922479141044268) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1908841) (lf 1022413883174158368) (lf 1908841) (lf 1908841)) (node (lf 3359035) (lf 990888681219424304) (lf 3359035) (lf 3359035))) (node (node (lf 12013838499) (lf 125351036698652) (lf 12013838499) (lf 12013838499)) (node (lf 130305886822541) (lf 117653784674362) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175177901) (lf 124809334456400) (lf 16175177901) (lf 16175177901)) (lf 3473779))) (node (node (node (lf 1646725) (lf 918828887084204037) (lf 1646725) (lf 1646725)) (node (lf 11142328842871013457958) (lf 94564040146974) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 12691792317210438467608) (lf 1080987063388209242) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 8121147479) (lf 6789077440436839301140) (lf 8121147479) (lf 8121147479))) (node (node (lf 1812127763) (lf 123151745236997) (lf 1812127763) (lf 1812127763)) (node (lf 16711622837) (lf 1080989262411497502) (lf 16711622837) (lf 16711622837)) (node (lf 6510321697) (lf 1022401787740766228) (lf 6510321697) (lf 6510321697)) (node (lf 3293455) (lf 990876586591518746) (lf 3293455) (lf 3293455))) (node (node (lf 33537319477275) (lf 138547525812314) (lf 33537319477275) (lf 33537319477275)) (node (lf 118211393167559) (lf 123153758814254) (lf 118211393167559) (lf 118211393167559)) (node (lf 132506789388489) (lf 124805576261668) (lf 132506789388489) (lf 132506789388489)) (node (lf 3375437) (lf 13153992772) (lf 3375437) (lf 3375437))) (node (node (lf 8412526040113556504708) (lf 113254932529180) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 113813011087502) (lf 125352782102586) (lf 113813011087502) (lf 113813011087502)) (node (lf 16175194343) (lf 6493920523659648335884) (lf 16175194343) (lf 16175194343)) (lf 3383707)))) (node (node (node (node (lf 1204357) (lf 113254932381701) (lf 1204357) (lf 1204357)) (node (lf 12416524455) (lf 1026932871938015260) (lf 12416524455) (lf 12416524455)) (node (lf 1728707) (lf 8412724216084984234060) (lf 1728707) (lf 1728707)) (node (lf 958547) (lf 90169349013516) (lf 958547) (lf 958547))) (node (node (lf 7453250302387237781643) (lf 94567060717612) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1466531) (lf 98964502642718) (lf 1466531) (lf 1466531)) (node (lf 51133398212635) (lf 1035951068054077536) (lf 51133398212635) (lf 51133398212635)) (node (lf 136905641107641) (lf 96766955749396) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 12147957909) (lf 1080976068271767557) (lf 12147957909) (lf 12147957909)) (node (lf 33538661785629) (lf 8412526040109193527340) (lf 33538661785629) (lf 33538661785629)) (node (lf 1859747) (lf 1022420479572934678) (lf 1859747) (lf 1859747)) (node (lf 3178785) (lf 990879885126402080) (lf 3178785) (lf 3178785))) (node (node (lf 85837127663781805736230924) (lf 1135032459349426276) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 14564270279) (lf 1026919677798596660) (lf 14564270279) (lf 14564270279)) (node (lf 1941731) (lf 11811971120) (lf 1941731) (lf 1941731)) (lf 3244381))) (node (node (node (lf 565253) (lf 138546786828293) (lf 565253) (lf 565253)) (node (lf 26941055082509) (lf 117656200593436) (lf 26941055082509) (lf 26941055082509)) (node (lf 16443482261) (lf 8412679181188222074958) (lf 16443482261) (lf 16443482261)) (node (lf 2023603) (lf 8560280119092047478796) (lf 2023603) (lf 2023603))) (node (node (lf 81604190059559036492267526) (lf 918833285130780677) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 101716973625493) (lf 1135019264605519902) (lf 101716973625493) (lf 101716973625493)) (node (lf 16980386013) (lf 1022405085738827788) (lf 16980386013) (lf 16980386013)) (node (lf 14020088513050675347516) (lf 90170020102166) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 5972893717) (lf 1080977169192976462) (lf 5972893717) (lf 5972893717)) (node (lf 12685090977) (lf 8855355984270085161004) (lf 12685090977) (lf 12685090977)) (node (lf 1892455) (lf 1130506870898262042) (lf 1892455) (lf 1892455)) (node (lf 3457327) (lf 101166210285606) (lf 3457327) (lf 3457327))) (node (node (lf 10625473221738958618640) (lf 136347898544133) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 51132727140421) (lf 1035926878798266420) (lf 51132727140421) (lf 51132727140421)) (node (lf 8389533805) (lf 1044959920737026108) (lf 8389533805) (lf 8389533805)) (lf 3359083))) (node (node (node (lf 335897) (lf 123154362794014) (lf 335897) (lf 335897)) (node (lf 103915728511117) (lf 1117018059967332380) (lf 103915728511117) (lf 103915728511117)) (node (lf 119311441649815) (lf 1026938369496268886) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712114405) (lf 91268994875406) (lf 16712114405) (lf 16712114405))) (node (node (lf 5436088337) (lf 1080962874132037637) (lf 5436088337) (lf 5436088337)) (node (lf 1466519) (lf 125351037190174) (lf 1466519) (lf 1466519)) (node (lf 6107619359) (lf 1022405085873045518) (lf 6107619359) (lf 6107619359)) (node (lf 3260681) (lf 6936714446720102334490) (lf 3260681) (lf 3260681))) (node (node (lf 50029859676187) (lf 117656670683222) (lf 50029859676187) (lf 50029859676187)) (node (lf 125907840311491) (lf 8486511174787770613804) (lf 125907840311491) (lf 125907840311491)) (node (lf 66528037642343) (lf 124805307826208) (lf 66528037642343) (lf 66528037642343)) (node (lf 3506491) (lf 127555160834096) (lf 3506491) (lf 3506491))) (node (node (lf 55528894308389) (lf 138546786844700) (lf 55528894308389) (lf 55528894308389)) (node (lf 1062962225558880396) (lf 125351037190202) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16980484301) (lf 1022438076188426328) (lf 16980484301) (lf 16980484301)) (lf 3424633))) (node (node (node (lf 1384601) (lf 94566926204972) (lf 1384601) (lf 1384601)) (node (lf 11215841098488869093392) (lf 1135001672419213342) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12691900407449987383320) (lf 1035953265466703962) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 16712130791) (lf 6936669407425293664276) (lf 16712130791) (lf 16712130791))) (node (node (lf 10403094675) (lf 131948912001029) (lf 10403094675) (lf 10403094675)) (node (lf 136901614280873) (lf 1117019159478976542) (lf 136901614280873) (lf 136901614280873)) (node (lf 53332555800657) (lf 1022413882368851988) (lf 53332555800657) (lf 53332555800657)) (node (lf 3227925) (lf 120956614574106) (lf 3227925) (lf 3227925))) (node (node (lf 51129237069845) (lf 1026943869403299936) (lf 51129237069845) (lf 51129237069845)) (node (lf 8486430125394151096454) (lf 1026919677798334516) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136905372803241) (lf 15235055652) (lf 136905372803241) (lf 136905372803241)) (node (lf 3178833) (lf 127556637229126) (lf 3178833) (lf 3178833))) (node (node (lf 15503532199) (lf 918833285130780700) (lf 15503532199) (lf 15503532199)) (node (lf 1071970524325265550) (lf 1135043453861691450) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1974385) (lf 81373255860236) (lf 1974385) (lf 1974385)) (lf 8925855751)))) (node (node (node (node (lf 1204359) (lf 8926216220) (lf 1204359) (lf 1204359)) (node (lf 15637749925) (lf 112158642372636) (lf 15637749925) (lf 15637749925)) (node (lf 14832836819) (lf 9298167931624653324364) (lf 14832836819) (lf 14832836819)) (node (lf 811091) (lf 8117360102938608271372) (lf 811091) (lf 811091))) (node (node (lf 81000833945388945089052676) (lf 112159112134702) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 33538930286613) (lf 126450682773534) (lf 33538930286613) (lf 33538930286613)) (node (lf 53332555817037) (lf 1135030259856408672) (lf 53332555817037) (lf 53332555817037)) (node (lf 1121531563521802424) (lf 8117450179329202356244) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 84023517438318590189256710) (lf 1135019265209892940) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12685058221) (lf 918828887084318764) (lf 12685058221) (lf 12685058221)) (node (lf 107598678076773038304280612) (lf 1022438071759241238) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3326241) (lf 120957017227296) (lf 3326241) (lf 3326241))) (node (node (lf 18144022421519) (lf 1080990361923141637) (lf 18144022421519) (lf 18144022421519)) (node (lf 15638143177) (lf 98964502954036) (lf 15638143177) (lf 15638143177)) (node (lf 1958115) (lf 1022420481854636088) (lf 1958115) (lf 1958115)) (lf 3318163))) (node (node (node (lf 1613957) (lf 8455946247) (lf 1613957) (lf 1613957)) (node (lf 90671650296583557193433100) (lf 131948912263196) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1098999269854691476) (lf 963883578411368526) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 1859795) (lf 81373390077966) (lf 1859795) (lf 1859795))) (node (node (lf 79174434898054) (lf 963869285229969460) (lf 79174434898054) (lf 79174434898054)) (node (lf 9002857885867424759956) (lf 1008919572671741982) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510305367) (lf 1022420478901846028) (lf 6510305367) (lf 6510305367)) (node (lf 139104127525053) (lf 103364159832086) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10268893333) (lf 117656670388310) (lf 10268893333) (lf 10268893333)) (node (lf 4765294659) (lf 7896134299634698403884) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563297027211302) (lf 1022435873004388378) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3473717) (lf 127554489745446) (lf 3473717) (lf 3473717))) (node (node (lf 10625756950164884619280) (lf 3087253532) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 100344827939109294114947140) (lf 1116991672091082804) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315693645) (lf 16845930564) (lf 7315693645) (lf 7315693645)) (lf 3285391))) (node (node (node (lf 1106053) (lf 138547391594526) (lf 1106053) (lf 1106053)) (node (lf 130304812884109) (lf 126452293746716) (lf 130304812884109) (lf 130304812884109)) (node (lf 1108004270019068054) (lf 117656200626262) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 2072821) (lf 103363622961166) (lf 2072821) (lf 2072821))) (node (node (lf 11879456911) (lf 1135006070465789957) (lf 11879456911) (lf 11879456911)) (node (lf 2023575) (lf 138546787336222) (lf 2023575) (lf 2023575)) (node (lf 8523538511) (lf 1022418280012775438) (lf 8523538511) (lf 8523538511)) (node (lf 3195149) (lf 8117360110635189665818) (lf 3195149) (lf 3195149))) (node (node (lf 10403070090) (lf 125353251864666) (lf 10403070090) (lf 10403070090)) (node (lf 8412634141899923931268) (lf 9298185928430976794668) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 132506789404901) (lf 15235022880) (lf 132506789404901) (lf 132506789404901)) (node (lf 3195205) (lf 118759604551736) (lf 3195205) (lf 3195205))) (node (node (lf 125905692565667) (lf 918828887084204060) (lf 125905692565667) (lf 125905692565667)) (node (lf 1695823) (lf 138546787336250) (lf 1695823) (lf 1695823)) (node (lf 7584211047) (lf 1044959922884509788) (lf 7584211047) (lf 7584211047)) (lf 3375485))) (node (node (node (lf 1006739467) (lf 1008900883591462956) (lf 1006739467) (lf 1006739467)) (node (lf 132503030833321) (lf 123151745138718) (lf 132503030833321) (lf 132503030833321)) (node (lf 14564384921) (lf 1080990361923141722) (lf 14564384921) (lf 14564384921)) (node (lf 2023655) (lf 6051252713483388846100) (lf 2023655) (lf 2023655))) (node (node (lf 12013723795) (lf 138546787074053) (lf 12013723795) (lf 12013723795)) (node (lf 11585104750433446281258) (lf 131949851967518) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 123709890961569) (lf 124804502519828) (lf 123709890961569) (lf 123709890961569)) (node (lf 3162391) (lf 6936714450018637217824) (lf 3162391) (lf 3162391))) (node (node (lf 18143888187405) (lf 1135030260460388448) (lf 18143888187405) (lf 18143888187405)) (node (lf 1646665) (lf 7600977391653600460852) (lf 1646665) (lf 1646665)) (node (lf 9150634525732254580904) (lf 1022425978204897318) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3342673) (lf 120960775323736) (lf 3342673) (lf 3342673))) (node (node (lf 2751782949) (lf 1080962874132037660) (lf 2751782949) (lf 2751782949)) (node (lf 62128917192783) (lf 8265069198701746569292) (lf 62128917192783) (lf 62128917192783)) (node (lf 13577312605488510992464) (lf 693631313797922828) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 131950455947269))))) (node (node (node (node (node (lf 155655) (lf 9060073500) (lf 155655) (lf 155655)) (node (lf 3825541157) (lf 123151745237020) (lf 3825541157) (lf 3825541157)) (node (lf 101553310987325458780586000) (lf 1008918473160212556) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1085498367919587504) (lf 720652911562194956) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 11476770955) (lf 1080958477495304236) (lf 11476770955) (lf 11476770955)) (node (lf 16174686353) (lf 918833285130780702) (lf 16174686353) (lf 16174686353)) (node (lf 15101272265) (lf 138546921832538) (lf 15101272265) (lf 15101272265)) (node (lf 13872496543863466164312) (lf 8117288049742616723476) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1220629) (lf 112156226453509) (lf 1220629) (lf 1220629)) (node (lf 1548349) (lf 94564040163372) (lf 1548349) (lf 1548349)) (node (lf 15101264032) (lf 16845537300) (lf 15101264032) (lf 15101264032)) (node (lf 3162395) (lf 96767761055776) (lf 3162395) (lf 3162395))) (node (node (lf 51131384602653) (lf 1080989262411497477) (lf 51131384602653) (lf 51131384602653)) (node (lf 5436416069) (lf 918833288486420532) (lf 5436416069) (lf 5436416069)) (node (lf 892971) (lf 15235072038) (lf 892971) (lf 892971)) (lf 3293529))) (node (node (node (lf 1597587) (lf 126450682527749) (lf 1597587) (lf 1597587)) (node (lf 3154485291) (lf 1035941170838618140) (lf 3154485291) (lf 3154485291)) (node (lf 14832836805) (lf 1026932873683042380) (lf 14832836805) (lf 14832836805)) (node (lf 2056437) (lf 8117414146134136815628) (lf 2056437) (lf 2056437))) (node (node (lf 774698310208405636) (lf 126450682675205) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 93091568025196665124454420) (lf 927853678659469342) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 68725718605853) (lf 1080990362862747750) (lf 68725718605853) (lf 68725718605853)) (node (lf 1024123) (lf 127553281785876) (lf 1024123) (lf 1024123))) (node (node (lf 1253401) (lf 113258758094926) (lf 1253401) (lf 1253401)) (node (lf 1548473) (lf 1135001672419328044) (lf 1548473) (lf 1548473)) (node (lf 134705812644005) (lf 1130491477735243802) (lf 134705812644005) (lf 134705812644005)) (node (lf 3162407) (lf 846766895268331556) (lf 3162407) (lf 3162407))) (node (node (lf 2080595983) (lf 1135033558861054054) (lf 2080595983) (lf 2080595983)) (node (lf 13893214411) (lf 8486529193584326639668) (lf 13893214411) (lf 13893214411)) (node (lf 1859755) (lf 1044959920468590648) (lf 1859755) (lf 1859755)) (lf 3424613))) (node (node (node (lf 581639) (lf 3892559877) (lf 581639) (lf 581639)) (node (lf 97318390292645) (lf 1035951066443415580) (lf 97318390292645) (lf 97318390292645)) (node (lf 5973401671) (lf 1135020364117262414) (lf 5973401671) (lf 5973401671)) (node (lf 8389599349) (lf 6936669404126758780942) (lf 8389599349) (lf 8389599349))) (node (node (lf 2214731791) (lf 1008905279020367877) (lf 2214731791) (lf 2214731791)) (node (lf 12416606359) (lf 117653784674334) (lf 12416606359) (lf 12416606359)) (node (lf 8523620439) (lf 1044959917515800588) (lf 8523620439) (lf 8523620439)) (node (lf 9335178535360133824700) (lf 127553416003606) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12416393365) (lf 1035945570965700694) (lf 12416393365) (lf 12416393365)) (node (lf 8338874188302428700867) (lf 963864886713696300) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870068535266394310) (lf 16845586458) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3277113) (lf 107763951239216) (lf 3277113) (lf 3277113))) (node (node (lf 2617548835) (lf 117653515780124) (lf 2617548835) (lf 2617548835)) (node (lf 112713566560397) (lf 1080976068271767610) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175177957) (lf 15235334214) (lf 16175177957) (lf 16175177957)) (lf 3482023))) (node (node (node (lf 1187973) (lf 810742499852582956) (lf 1187973) (lf 1187973)) (node (lf 8707709974640019669132) (lf 94561892663326) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 66526963769431) (lf 1080981566769725526) (lf 66526963769431) (lf 66526963769431)) (node (lf 2023543) (lf 120955809267726) (lf 2023543) (lf 2023543))) (node (node (lf 1204243) (lf 117653516009477) (lf 1204243) (lf 1204243)) (node (lf 1405189058262794264) (lf 1117015860944044062) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 1843297) (lf 15234875406) (lf 1843297) (lf 1843297)) (node (lf 3211535) (lf 8117414153830718210074) (lf 3211535) (lf 3211535))) (node (node (lf 10403070090) (lf 136348368306266) (lf 10403070090) (lf 10403070090)) (node (lf 98531217785703672605851654) (lf 1135001672554086444) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132506789404841) (lf 1022420480512458788) (lf 132506789404841) (lf 132506789404841)) (node (lf 3227975) (lf 118759872987196) (lf 3227975) (lf 3227975))) (node (node (lf 6641602578041397330052) (lf 1080958476085461020) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5436465167) (lf 123153758814266) (lf 5436465167) (lf 5436465167)) (node (lf 7449927759) (lf 78074720927756) (lf 7449927759) (lf 7449927759)) (lf 3506557)))) (node (node (node (node (lf 286739) (lf 3892543493) (lf 286739) (lf 286739)) (node (lf 7046897705) (lf 927853678659469340) (lf 7046897705) (lf 7046897705)) (node (lf 1728595) (lf 1117004865827717196) (lf 1728595) (lf 1728595)) (node (lf 132506990739632) (lf 7231862344203410636812) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 13624270987) (lf 1135001673023848492) (lf 13624270987) (lf 13624270987)) (node (lf 1482931) (lf 1080962874132037662) (lf 1482931) (lf 1482931)) (node (lf 16711884953) (lf 1026943868799320160) (lf 16711884953) (lf 16711884953)) (node (lf 136905775325369) (lf 90169885884436) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10182836931263069331460) (lf 1026932874152804428) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 33539064438813) (lf 7896017206044386557996) (lf 33539064438813) (lf 33539064438813)) (node (lf 1876195) (lf 1022407285433204758) (lf 1876195) (lf 1876195)) (node (lf 3473693) (lf 103364830920736) (lf 3473693) (lf 3473693))) (node (node (lf 51131384569869) (lf 1117018060839911524) (lf 51131384569869) (lf 51131384569869)) (node (lf 7047094345) (lf 8486430114392524308532) (lf 7047094345) (lf 7047094345)) (node (lf 614443) (lf 124806381568048) (lf 614443) (lf 614443)) (lf 3473755))) (node (node (node (lf 106501) (lf 136347495137285) (lf 106501) (lf 106501)) (node (lf 1417261) (lf 113258154016796) (lf 1417261) (lf 1417261)) (node (lf 14564237461) (lf 1117004866230616140) (lf 14564237461) (lf 14564237461)) (node (lf 2056439) (lf 108861046964236) (lf 2056439) (lf 2056439))) (node (node (lf 918828891648401540) (lf 8926511150) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 99517816152213) (lf 1035940071326973982) (lf 99517816152213) (lf 99517816152213)) (node (lf 68725718491165) (lf 1022398488668962828) (lf 68725718491165) (lf 68725718491165)) (node (lf 2072827) (lf 6789122477532624715798) (lf 2072827) (lf 2072827))) (node (node (lf 5972893719) (lf 1026933973664432206) (lf 5972893719) (lf 5972893719)) (node (lf 1515681) (lf 918828888023990316) (lf 1515681) (lf 1515681)) (node (lf 8707908163813707907236) (lf 1022418280818081818) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3457325) (lf 118758262374436) (lf 3457325) (lf 3457325))) (node (node (lf 53328528793617) (lf 131950321844336) (lf 53328528793617) (lf 53328528793617)) (node (lf 13893197963) (lf 1026919679543509044) (lf 13893197963) (lf 13893197963)) (node (lf 9224444023323630321834) (lf 124807186874428) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3359079))) (node (node (node (lf 1630343) (lf 123151745007621) (lf 1630343) (lf 1630343)) (node (lf 103915728511141) (lf 123153758814236) (lf 103915728511141) (lf 103915728511141)) (node (lf 5839052823) (lf 1080977168723214414) (lf 5839052823) (lf 5839052823)) (node (lf 8389566517) (lf 720654011073822734) (lf 8389566517) (lf 8389566517))) (node (node (lf 3288473613) (lf 1026919680147488820) (lf 3288473613) (lf 3288473613)) (node (lf 12416508055) (lf 1135024762163740702) (lf 12416508055) (lf 12416508055)) (node (lf 8523620383) (lf 1022399588314824718) (lf 8523620383) (lf 8523620383)) (node (lf 3178761) (lf 720660608143589402) (lf 3178761) (lf 3178761))) (node (node (lf 14564139161) (lf 1117010364258517078) (lf 14564139161) (lf 14564139161)) (node (lf 97926681079912863791333380) (lf 1080958476085837868) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129454243941) (lf 1022418281220735008) (lf 62129454243941) (lf 62129454243941)) (node (lf 3391803) (lf 11811815472) (lf 3391803) (lf 3391803))) (node (node (lf 1351717) (lf 126450682544156) (lf 1351717) (lf 1351717)) (node (lf 130306960629901) (lf 1008923970718318650) (lf 130306960629901) (lf 130306960629901)) (node (lf 16980484325) (lf 127558583386192) (lf 16980484325) (lf 16980484325)) (lf 3252619))) (node (node (node (lf 1253521) (lf 927836090164428844) (lf 1253521) (lf 1253521)) (node (lf 1450033) (lf 1008900880973791262) (lf 1450033) (lf 1450033)) (node (lf 12691900407449987498008) (lf 1117015860944044122) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 8523800679) (lf 82473304375316) (lf 8523800679) (lf 8523800679))) (node (node (lf 3422740499) (lf 125351036928005) (lf 3422740499) (lf 3422740499)) (node (lf 1515689) (lf 1117018059967332382) (lf 1515689) (lf 1515689)) (node (lf 6510288977) (lf 1022405086275698708) (lf 6510288977) (lf 6510288977)) (node (lf 3326223) (lf 10335420442) (lf 3326223) (lf 3326223))) (node (node (lf 51129505521691) (lf 8926511194) (lf 51129505521691) (lf 51129505521691)) (node (lf 118211393151171) (lf 131949851967534) (lf 118211393151171) (lf 118211393151171)) (node (lf 132506789388457) (lf 1022435873675477028) (lf 132506789388457) (lf 132506789388457)) (node (lf 3440973) (lf 120959433146436) (lf 3440973) (lf 3440973))) (node (node (lf 8412526040113757855876) (lf 6040174620) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1071970524325265550) (lf 126452293746746) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16175194319) (lf 6936642381429482881036) (lf 16175194319) (lf 16175194319)) (lf 3408255)))) (node (node (node (node (lf 1335429) (lf 113258757996572) (lf 1335429) (lf 1335429)) (node (lf 15637749927) (lf 1035940071326973980) (lf 15637749927) (lf 15637749927)) (node (lf 1728659) (lf 8486511192379956658252) (lf 1728659) (lf 1728659)) (node (lf 958515) (lf 91268860657676) (lf 958515) (lf 958515))) (node (node (lf 42333143965709) (lf 98964972404782) (lf 42333143965709) (lf 42333143965709)) (node (lf 1466515) (lf 112155286781982) (lf 1466515) (lf 1466515)) (node (lf 6107521051) (lf 9150666047623862812768) (lf 6107521051) (lf 6107521051)) (node (lf 136904835801273) (lf 101165002326036) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 810731505810817156) (lf 1080976069681348684) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 68723570810925) (lf 8855247897879028072492) (lf 68723570810925) (lf 68723570810925)) (node (lf 1876069) (lf 1022425977131155478) (lf 1876069) (lf 1876069)) (node (lf 3211553) (lf 1044923081460154400) (lf 3211553) (lf 3211553))) (node (node (lf 18144022454295) (lf 1135032459483644004) (lf 18144022454295) (lf 18144022454295)) (node (lf 15638012103) (lf 1080962874132348980) (lf 15638012103) (lf 15638012103)) (node (lf 2056429) (lf 15235153968) (lf 2056429) (lf 2056429)) (lf 3342685))) (node (node (node (lf 1155205) (lf 138547391594524) (lf 1155205) (lf 1155205)) (node (lf 33538393350157) (lf 123151745499164) (lf 33538393350157) (lf 33538393350157)) (node (lf 16443285653) (lf 8486466157483194499150) (lf 16443285653) (lf 16443285653)) (node (lf 2056419) (lf 120955675049996) (lf 2056419) (lf 2056419))) (node (node (lf 81605370651179753903570950) (lf 918833288956182580) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 103915996881045) (lf 112158642372638) (lf 103915996881045) (lf 103915996881045)) (node (lf 139103322218701) (lf 1022407284762116108) (lf 139103322218701) (lf 139103322218701)) (node (lf 14020088513050675216444) (lf 91269531746326) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 3825475609) (lf 1117005966212005966) (lf 3825475609) (lf 3825475609)) (node (lf 12685025441) (lf 9150503889449974857772) (lf 12685025441) (lf 12685025441)) (node (lf 57731273252903) (lf 1022425977399590938) (lf 57731273252903) (lf 57731273252903)) (node (lf 3309873) (lf 103365233573926) (lf 3309873) (lf 3309873))) (node (node (lf 87046200935750735069642768) (lf 136348368355448) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 44535388872717) (lf 9150666023434607001652) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584194637) (lf 15235252284) (lf 7584194637) (lf 7584194637)) (lf 3391851))) (node (node (node (lf 598041) (lf 126450682544133) (lf 598041) (lf 598041)) (node (lf 103915460010125) (lf 125352782102556) (lf 103915460010125) (lf 103915460010125)) (node (lf 135804250415255) (lf 1080981565830021206) (lf 135804250415255) (lf 135804250415255)) (node (lf 2040053) (lf 792711605111881742) (lf 2040053) (lf 2040053))) (node (node (lf 5436219409) (lf 1080962875541815348) (lf 5436219409) (lf 5436219409)) (node (lf 12013854871) (lf 126450683035678) (lf 12013854871) (lf 12013854871)) (node (lf 8523571279) (lf 1022407284896333838) (lf 8523571279) (lf 8523571279)) (node (lf 3293449) (lf 8117306067439661121562) (lf 3293449) (lf 3293449))) (node (node (lf 50031738724379) (lf 123151745499141) (lf 50031738724379) (lf 50031738724379)) (node (lf 13758963909) (lf 9150593961442522431532) (lf 13758963909) (lf 13758963909)) (node (lf 66527500754985) (lf 1022435873407041568) (lf 66527500754985) (lf 66527500754985)) (node (lf 3522875) (lf 103366441533496) (lf 3522875) (lf 3522875))) (node (node (lf 55528894341157) (lf 8455962652) (lf 55528894341157) (lf 55528894341157)) (node (lf 1062970472097464460) (lf 126450683035706) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16980484269) (lf 1044959922616074328) (lf 16980484269) (lf 16980484269)) (lf 3449251))) (node (node (node (lf 1646745) (lf 94567060422700) (lf 1646745) (lf 1646745)) (node (lf 11216124826914795094032) (lf 94566456066078) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 15101272279) (lf 1080989262411497562) (lf 15101272279) (lf 15101272279)) (node (lf 16712130775) (lf 693635711844433940) (lf 16712130775) (lf 16712130775))) (node (node (lf 12013707411) (lf 131950321729594) (lf 12013707411) (lf 12013707411)) (node (lf 136901614280857) (lf 126452293746718) (lf 136901614280857) (lf 136901614280857)) (node (lf 53332555800609) (lf 1022418280415428628) (lf 53332555800609) (lf 53332555800609)) (node (lf 3277077) (lf 127553684439066) (lf 3277077) (lf 3277077))) (node (node (lf 33537051025421) (lf 1035951066443415557) (lf 33537051025421) (lf 33537051025421)) (node (lf 8486466154191170060422) (lf 1080962874132086836) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9150666052579048063176) (lf 16845668388) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3211601) (lf 14496235600) (lf 3211601) (lf 3211601))) (node (node (lf 15503515811) (lf 98962086723612) (lf 15503515811) (lf 15503515811)) (node (lf 44535523156041) (lf 138546921832506) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129856913457) (lf 82472767504396) (lf 62129856913457) (lf 62129856913457)) (lf 113258757996549)))) (node (node (node (node (lf 1204363) (lf 123151744991239) (lf 1204363) (lf 1204363)) (node (lf 12416589993) (lf 963883575726948380) (lf 12416589993) (lf 12416589993)) (node (lf 14564352197) (lf 1008918475173527628) (lf 14564352197) (lf 14564352197)) (node (lf 811059) (lf 96766418878476) (lf 811059) (lf 811059))) (node (node (lf 81000834017446539126980612) (lf 113258623778862) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 31339638464533) (lf 131948912001054) (lf 31339638464533) (lf 31339638464533)) (node (lf 68725987057755) (lf 1035953267077333092) (lf 68725987057755) (lf 68725987057755)) (node (lf 9187586568371679461560) (lf 107762072190996) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10256777027746147745798) (lf 112159112544332) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 16980091061) (lf 963864884029112364) (lf 16980091061) (lf 16980091061)) (node (lf 107598382910851810972958756) (lf 1044959918186889238) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3195173) (lf 127554087092256) (lf 3195173) (lf 3195173))) (node (node (lf 2214846487) (lf 1117019159478976517) (lf 2214846487) (lf 2214846487)) (node (lf 1044953874296258756) (lf 8412724202890844700724) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 2056431) (lf 1022425979412856888) (lf 2056431) (lf 2056431)) (lf 3342687))) (node (node (node (lf 1105927) (lf 94560953024517) (lf 1105927) (lf 1105927)) (node (lf 90673421238059478307651620) (lf 136347495645212) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1098997070428668052) (lf 1008919572671840334) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 1859763) (lf 5903633721598635327502) (lf 1859763) (lf 1859763))) (node (node (lf 927820697673220230) (lf 963869285364187188) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 9002839869819446395028) (lf 1035941170838618142) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510305359) (lf 1022425976460066828) (lf 6510305359) (lf 6510305359)) (node (lf 1139548161054703836) (lf 107762206408726) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10805780631) (lf 117653784674311) (lf 10805780631) (lf 10805780631)) (node (lf 13356277955) (lf 927836087278747692) (lf 13356277955) (lf 13356277955)) (node (lf 135805726957799) (lf 1130522264061280282) (lf 135805726957799) (lf 135805726957799)) (node (lf 3522869) (lf 101166881374256) (lf 3522869) (lf 3522869))) (node (node (lf 10625756950164750401552) (lf 98959536406556) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 100344237589254090412032012) (lf 1135006070600597556) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7315693613) (lf 124807857963078) (lf 7315693613) (lf 7315693613)) (lf 3375473))) (node (node (node (lf 1187975) (lf 8455962629) (lf 1187975) (lf 1187975)) (node (lf 6936768500368374268044) (lf 1117024657037197340) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 9076770979996205891734) (lf 8412724221582542372950) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16980549813) (lf 107761669537806) (lf 16980549813) (lf 16980549813))) (node (node (lf 10805715085) (lf 1135006071070359604) (lf 10805715085) (lf 10805715085)) (node (lf 1107986675349635222) (lf 8456454174) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 5839118367) (lf 1022425976594284558) (lf 5839118367) (lf 5839118367)) (node (lf 3244301) (lf 96767358402586) (lf 3244301) (lf 3244301))) (node (node (lf 10403070090) (lf 126450683035653) (lf 10403070090) (lf 10403070090)) (node (lf 1630279) (lf 1026915281496997932) (lf 1630279) (lf 1630279)) (node (lf 136904835916005) (lf 16845635616) (lf 136904835916005) (lf 136904835916005)) (node (lf 3227973) (lf 120958627840056) (lf 3227973) (lf 3227973))) (node (node (lf 125906229436579) (lf 927836086473162780) (lf 125906229436579) (lf 125906229436579)) (node (lf 5436465227) (lf 8456454202) (lf 5436465227) (lf 5436465227)) (node (lf 8523751535) (lf 15235514460) (lf 8523751535) (lf 8523751535)) (lf 3391869))) (node (node (node (lf 1812045835) (lf 1026915279751708677) (lf 1812045835) (lf 1812045835)) (node (lf 11879686289) (lf 136347495284766) (lf 11879686289) (lf 11879686289)) (node (lf 123709622509769) (lf 1117024657037197402) (lf 123709622509769) (lf 123709622509769)) (node (lf 2023639) (lf 6493974571253223391252) (lf 2023639) (lf 2023639))) (node (node (lf 14161207443) (lf 138547391594554) (lf 14161207443) (lf 14161207443)) (node (lf 11585104750433446281242) (lf 1135043453861691422) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 15101296856) (lf 1022435872601735188) (lf 15101296856) (lf 15101296856)) (node (lf 3211543) (lf 90170691190816) (lf 3211543) (lf 3211543))) (node (node (lf 33537319477269) (lf 123154228822112) (lf 33537319477269) (lf 33537319477269)) (node (lf 4899528773) (lf 7896125296833490157620) (lf 4899528773) (lf 4899528773)) (node (lf 9150666052579047833768) (lf 124805710479398) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3178841) (lf 127558113624156) (lf 3178841) (lf 3178841))) (node (node (lf 3288670247) (lf 1135006070465789980) (lf 3288670247) (lf 3288670247)) (node (lf 62127843418185) (lf 9298086866831360507980) (lf 62127843418185) (lf 62127843418185)) (node (lf 13577312605488510992432) (lf 8117261023746805940236) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 9059942428))))))
set_option maxRecDepth 524288 in
private def p25680 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x50c0a48d231a0e010c0188fa11b920e04820828103de35dc1038fd0a04f016c81381d8a08319342dd850b057e0af40e783070a3a1ad47d2c7a70fae1f8a7d0c377005218ec31781f905bd1e0e6e986270c5e40fc6af80d50d02376c1c6813909f6102c3bc87cf0f0611d2239c6270c5e233c47985750b3e182c817903f0aca17d434083dd1ba6357c06a90430d3a376c09c84fb08e60de482080dd1f4111ce6e98ddb071a0f7431c862f088a11cc3c187cf0ef210347d2904108be03740a0807a9f4b0ec41ba8fcf004636f41db8fa51995410e6e99043090a01ec06e83e719d1410e6e983dd06f20f846e4503f9336265c34e503d8efe1bf63ec86fc932f052c4cb502f8b3e16a4024804f07de40bc34b903d207e41066e98dc907c633a281fc6390096013c317845f1242376c2268dc8a07b012c691503b836e2d765ae8700a0731e04379c7db0de540de58d830d165140d63c187cf20671c640df5031826e3f42376c7370f3a1bb2817c04d009618bc31d82dea05303a408e501ba03612f425f84c11879406e80d8c4d09a2319280dc4d309ae30ca80bcc3f09ba314a809cc5d098a31227e5c4c7099630c24b6c59f12da182a36ecfcb0db9318e32887cb8fae1f2c3114c5f8f9e1e0a5d6c7150dcb1f643724b758f062d763e78718962b2c548098c5a962b134c26e8c4692db25b4317862713cb0bc434e496d91e615d44b68489193a321c2d4859f097e12f46288c6907d60fc424280dd1f6125b6244896c92fb1f6c36e496d91e615d446785a90b3e25f4638896d0996131c6238c5b07e2121406e807a92fb233c260897d090a134c631497d92fa40424cdc14d132f038c03d49758096013416f493186220c3443348f38c4e18bc178869a829f167c0a7856b0c09053e0a788cf8b3e0bee2b98604829f0bec0a7893111e625d46dc8287119d23ce2cf860a919f0bcc46782f911e20c3446648cf91e60c3446742fb829e24c431786270d3615cc17d4975932a265c80842fb9b7225d417d8309061a266c5ae49758b3e40a430542fb8c76167c31382fb057a00e44f2899712e92796188831313ca266e2cf82810c150bee5d6831313f5053e498863b0c5e189c0a7856b1b720bec34e8dab029a052415e8d07053a2eb45ba833b06220a0458a414f8c5e189c34c814f0d3524c6317862705e21a744cd8931029a357a498c99b0c4e18bc178869b0ae615d480b8d5f0b52167c3058dd32036038c03d8fb1009237241f78ce907c624c24cdc2f1202e266c817862f0c4e1a74244847b18d6134c62f502f89e6374a816c6dd0fb61bfa815c48f0d39266e317862705e21a7424790170c4e18bc178869b0ae6266c4cc859f12eb4044305497392e625d403d502991e623c480850278e3e1b42812c4750dab016c36a8784a047016c206901da03a1b4a810c38d027213ec23a840d203f1e0c80ec7cf0ef1406e6e985a9007a00dc1ea8dbd19960edc48747218f9e1c8280cc999133601ea80bc62f0b3e189c2b5860706661a6a80ac14f00f5058e23d845c82c3058c00f8160a027135c61d5011850e0a1403d444384520c44180443b887618ac2214fd98d5e3f627d3c6ad02ae12947d347578eb61d5a3d9c7c70f651fae3f5874d0d931aa4364861b05f9403e7ce87dca01b0d8c29c46c18b921b02805c3a707a140261cd807a8e0f1f6438350078e36401636a805aa0071c643a2c7cf0e893ff610e857e8f0f1e1c3a4c79d0e911f7e23b8ffc8d9b1b3439547b98f721642365c6cb0fbd400636687dd0d693ffe1ad83d09ffb104c22e4ffb8c5a190421e478b8fda1e2a7fcc07300ee07127fbc5ef0c09118620a84170055116e230863308b50eb61d783ad00553fd6354866f0bca1b2229ec50d0a793fce28885f106e219ec2a54ff18a2214540fc47b58d9a1ed42c84fef8d7616443ee87ed0f690eae3b987a10e610ea61d583a900553fb6289851500553fae3f287718f8e1dc27f4c4b70baa1b127f3c5ff1fcb1f7c3f087c09fc7177c7f0c6a90d913f7e287865b0b9e14b27eecfd50fd51ede3db85909fb70a041304fd9896a197435f4fd78f163f563f687dc8e6b1f1c39a4fd38cf20bc434f4fd185ce016c3a386d58f7a1b527e7c33f06e9150e026854303f10b0e01d8211039207aa15cc2b90c5a0b0a053c03704aa029a7e6c6f31f971f6c38b4fc9819a06d207bc0f901ee190a7e3c67f02493f1601c828f052e045a78bc391071a3c5a7e1c039028e01ea7e0c1c903d13efe33282bc9f7b013c1a183a706e53eee6a983811aa93ee61c983d09f6f17c41d385ae80030034000834c9df308341048ef8842b013410a807a9f6b03d408b4fb381ea051c08b4fb1809e0e5c03d4faf9e3e17ec78c4fad865a3c1a7d5c2571f5300dc053471f8fb61c7a3b1c7d90ec53e9e181862109313e9607080a89f471abc2e7865b0d810be617c8fa185f601ea7cfc72d0ede3e2c2c783c29f3b1fb43a64c7d9f3a31f27c5c5c51f153e762608ca69f0b142c32885bf1f093e6e35785d70cba0c843604f998a1e14aa7cbc2f305791b0e35786c29f2b07947c9c50f06b614ca7c8c64f0b860c5c35a4f8f8cae1a727c6c7ef0e9f1f843a74f8b8132090a7c4c28d05f93e1e35786c09f0b075c2904f838dca1f643ba47b78fc21eda7c0c6ab02b20c022bcc7ed0fd515de2bb80790af1) (q (ReplayFast.packedGroup 6 0x12dc84750b5882610e2154c0f70552045a859c35f07d542c618c86baa15f0d343b0805aa15b173c32d86bea1573c6c789844d1d650d662e883591f3142a604580bca14f194c7d3839d0d39429632b848d0d39428e36587d2a14312cc27f509f83860be284ec2230af5426e0a38116a133075c3ec506b8ba241aa84bc0f7022d1cde78f8f1b0d0a3c2a13bc6d70e6e09da84ac4b30a11424e259835b082611dc33084389fff0e9c2e884b31ffd42462e88ffea11f175435f508d811602fa845c3a707d542261468304a10f12a4842c5c10d6541f62e8866120d70d6c7cc50298b9e3f62810c5d51f0d40362ea84b90d7d3fbe353822b06263fba800c20b1fa13eb610c81ee9f4f194c34d4f89844215ea6fdc27f04f601ea13cc6d70e6e09e24cbc4670d0d1fb611583048fc3037406043ed8b420fb23edc33f06ed1f66328906a8faf011c83e408f8092023a3eac3a51f4d1f3e06a90208f9b19cc80647c982fe37ea3e3c6ad1f111f1602190288e3b143438e47bd8b9a40023ddc21f132d110e35684428f5f0cbc7d647a5810a0572180c6ad0601146e285851a821300c408445398a1a14e20edc03303b5076601981d8869f00d41a7434d806a0d321a8c03506a1027e017809e813700bc04d409d805e027208fc043023d0476021811c8243010c090411b8086046a086c031021902d602080b4816f010405b40b9808202e20f9c04503e5043e018810e86a700d41a9410b8062042a1b3c04706cd0da6023836886cb011c1b2436b808e0daa29dc50d0a751e863f087a48db31fb436c477b8fda1eba391c7bd0e451b863de86e08dd71ef437547698f7a1dea3b3c7bd0ed11d7e3e7875e8e031f3c38046f58f9e1bd23adc7cf0ecd1cfe3ad873e8e671d6c39947138eb61c4a3b9c7a10ee51c463d087108f731f1c3dc47a78f8e1f123cfc7d70fa91cee3eb873a8f3b1f5c3d347598eb21e7a3cbc7590f2d1d863ac87608f131d643c4477d8eb21df23b5c7590ed51cde3ce87368e531e7439447258f3a1c923aec7db0eb91c9e3ec87268c471f3431146d98f92188a2c8c7bb0b21016e36c805a8daf1b5c02d46d18da2016a367c6cf00b50bf635682fc860b1ab418242ff8d5a0bfa181c6ad06051ace35386b28d771a9c35d46b98d4e1ae224cc6ab09311476285851c8a3f142c28f45218a16148283bc04920ed0a0e2e68282a083144482050838b96414a831c5cb20c5053e357814e8d831abc3604fc780963f1a2a1c2130a85029e07080a69f9f013c7e74fe98d5e3fa27e0c2111f813ece01c8fb29f6b00e47da5081810a3eaa0fcc04d03f10dde027837686f7013c1bd4375809e0dd21b9c04f06e50de6027837883d300ec0f440ad806e02b2054c03701510d1e2898346822f00e408b454b8a22152a092c04b0249030602480c0817b012405e40bf809202fa055c037015502be01b80ae8a5b143c29645318a1e14c22a4c5110a91151e288854683cf00ec0f341ef807607ba0f5c03b03d507b601d81ec86bb00f41ae4f918d4e3e42297c50f0a5d14ce28785328d8f1abc36346c58d5e1b1235fc6af0d7d14ae2e3852a9fe301347f8507f846e08cc70a507d81ae0e04242408f817a023404785ae8833106420d802aa0f7169c2d280951fd941e631486310d3141de04780bea0eb16fc0eb823ea0e7013c22d502b8cae40aa141c28320a541c674b81691dc141be33b865708f61a72467c413087d1a8e32b88ce8d431a8431286a2a0db17bc833c3a707e1419600d801d02bd413632b848d0d310bee2f782fa802f23cc00b485d84561faa00bc85d002e412e01b803b060e400449888b3062e21aa800c28104d1005e01e852b2002170c00b8897119a22cc113864d11c21fae2f5874d8d4e1faa00bc6a7007a14ac00b88a511e23e243a687ed0fba3e4200bc6790c9e170c35381d7002e226c146822905fa1d343f6865720d5017601c803d20c9005e0eb801300ce017405e82f1002e00ec035904b1e5207e41949050a09700ec729906706523c841358f228d9b1b343a65001806e00ec800904b10cd4006826864f0d4e00f4295886310d622047c485bb200141ae28587a30e721474152854d05c21a6a834c64d0b761ad635386b4a0bb144482e472f8f8e1cba833c03900763ca474d829f1ead4196244843aa0c700dc01e83daa0c305c469246b78d4e1ada7c4c22b1f11417e74481711c1541762b286752081416e82881f104de09b282cce8920af382c0b88ed2a0ab075c79450538bde182a828c5650bda181a7eac1d71e451fae35a8fd50fd5413e6fd8e0502e23b2a6fdc16902fa37ea800d0010e99413601b803b20970a048228262a0930a943d4c7a90f8e1cf2823c7a70fae1cb2479c65911e5217642e89b909b625aa822c5a30c1523ce01c803b051e23ca821c1fd1b0941062f68548a05f0bc433c869a8a57143c32a856b0a55407643784d710e93e8623d84588f071f1c3d4414f829e00e401b803d0c7216a431383d5119e1e0c48f896d921213044854783806e00f43c148f385e20afa467c489087d1e0e6e98dbd076e332a38ec5e50a711b4e3e786d300b51a963be81b70eb21c72242c40b08e7407402d414f88e6189c31788cf11e615d42cf860b029e25b4817903f0aca153428b86a50c7617d43408dd31abe03543c186971b5604dc143807b090a) (ReplayFast.packedGroup 6 0x345c1f08447186234242498d1ca42f1c443aa4a55823a40f42364a5394aa294c2aa855914a12ede2a78bb6a42b031480252138f0a11d2908cfb500c2296a907c16b241d477e09e91dea41f033403f819701361b740db520d8e2a1bf408d51ef8a1e14548f74a478a1e144452385511489482e6d286851ba948266458c890ab23242645c5510aaa322a39ccf9d0e71481e6978d29053e33b2902c0470086345a901c0a92403007c08b51ff9bc637643428da894a7143c2888a590aa2294a8fed1fd09f613e46ea51fd9b9a13dc6e551fb8606163c24c51eb8a1e145410e81ea901b202c406807a900f2014403807a94bf37646e884fb1ab925d6318863f12e9296e01c91ea94ab143c2888a5514be153c52d51f98fde1d3c17f51f78a1e144403280630af547d66ee8d5b02de06048f68d431a0601847da51f3a3e633140be8d00a3e706040c28caea3db37740b791eca3e33e247d351ef843607aa80bd01b202d353e6a78d49053e33ba8f6cd431bba06040c28d03198e47ae07a80851fd947a6287851123cf01dc03a857aa3cb177c3348fe0979f134c2608bcea3c72f342638bd29f8f010c7e38e42a3c31b54236447185ce1e1c23851df81e6045a7e3c04505b2395216bcfc705ad47760e481e6a01b197480651db81c23ea28ecc533043a3e62706ced51c1a05c474551918c9246428ebc5cb23ab037c1eb51d381b642a28e8c4770a0d473e21f83cb08791c263758708a21f104c88751cd8cba1b02307d0110c1b183c2c9860ca397172c30247cd8a1a1f328e4c13f02493f5e7eb8498a38f1acc851d0a30d0d471629c868706be119422c477b8ef61f724f7c7e50f4e17f24dec9bd13dd470e1b8867b08b126f626d89bca0671b4c81951c18ab21a1a7dbc5111f6d46fe32b900c8fe31fc43cf86869f2719847c941e58cc607948dec31d05751f4e3e9851ca3771f4c34351b989721b128dbcfe10b120bf28dac6890f3e1f0a8d9c5c91fb146c62ae85ed0c0946be3da872a8f571dcc3d551ad843a07ba8d5c439087618cc20b909b0d39105631984150d3246a61cd835ca34f0c7c36151a584520bf28d1c5d521f114ae1ad852aa34319f4321519f8cba1b0a8cec26104ce09fc0544f958bb23e528cdc635057546368c687f2a3330d6c2e88533056e11028cbc2f30d411f463e887f0a32b156428e87d30d11464e2098490a323156428d47d38f421f4a8c7c54f0a3546363d385fea317193c18686b498fb0d6c22040ff98fa324207ec0fd01fe1a46348868b0c85448e1bb83731f7a448a8c4c0ff01fa190a8c3c08301b202f28c2c13d022e19947e38fc50c85460e0a1845502494606074810c87b7164c2d083d487a70f6c2cc83d2879f0f3c1e485ae8d4b03543528406a2ff04248bec2e30e921be28bdc5d30a5945e606a8779080e0f7405f5177819a00bc02180e90da21bcc8bac17d021545ce4be875d013e0d4c117851703dd45c60758169021540d602c805500a640d423645238736172c29143f38ba2172c17243ed87da0fca3b0c34d0ec21b8a8b7c57f00ea12428b6c5930b420f5a8b5c14d09210d3e2a7834ea2d31a5c2bf4fe78b6a3f9a394c3850da51c962cc85ad04c11b1e32f86c685cb088c1ce86970b01076e0e3805100a61ca43a4872503e60b942a881da8c471ecc31145238a460d728b3c701023d04060808642a2cb03a40855163821644943e25161851e190a8afc2af022d457629381eaa2b70424005809aa2b30b44163864285af0b5c3215119a232042a8abc0eb02e2042a8aac0850151454e4be86e6a2a30424892811ca27744ec37446db82b61c1c36d40bf8106036405f46c98af23e74364514f8c7e18c416f514d8d5a45343dc87530fe61b228a6c6190c3e452e7f08f8d9f1a0bf28a4c21903d53f9e7f386b2a28f128c2538a12a28b0674095913d01da1ba4380811ca01300f48045143871a13ec06a84848fa31e7c34446d98db21f428a0c0ed023544fe06480c71e0544f604080b69c9703540658e4aa2771c0408d5139871a373a89bcdc11b0214dc6eb47db87261f6a89ac79f0fe144ce0e381d8a26309440f4512f807a00dc1ea512d81320652895c0df015d44a606d80c0a24f17c40fb854aa24b1bcc37f51238be216ba890c08b02bd447e06c80aea23b0824802511b8c8e1ada88cc6e10ded445e1d283c2a22b19e487251138b821ae2888c0fb02493e061158f80a21f1994321510d8bae442e1908f86a21317c433d83710a8d441e1ce8580a20b075c328851ca2070bac880c28f1f7d43fe18687c6a1e719e487950fd8cbe3e1a87dc2f10ca61a7287cc65f063e3e1a87bc5870d7143d6178906e85db0a3c17682baa1e7195c4f250f1875a16ba877c31314c543b61d390c18be24302875c6631f3143a62e186b2a1cf19dc87250b18c9e42c2872c65905e61a72871c54d0a913e563308f94a1c30c6486fc64f0d6d401e80381b4a1bb191c8434f978cb23e5a86dc5ad04c9436606f83d4977343645dc830b17e1436618c831316ed435e038807503894356039835ca1a7054c17f425984b216ba868c6f30da1433e0f290cd8ba614ca865c28d060543261148300a18f16ec32686b2a18b021c7d450c38e220642860c37107d541ae2af906aa17f1d6c3bc50bd9fba1ad285dc1cd03cd42e619f8372a16f1ad480782fea11f))) (q (q (ReplayFast.packedGroup 6 0x1d4c3c783050c4212628d7c271044e46bc12051b5a36a17fa89ad13523c94aa639987e8a17b42f47f05291a316403c87f50d3851a0c2c86951a5851a0c248d2526384424aea003c131000d0ba609d82e888e304ec238525f8262497a930c12b24c142be068929086ff0dfc857441f808e498a20ac41f082945fe099917ea28704e48a151e3871a4be289dc1a3227540ee076903aa3433fc48d0519989da4aa25e7cbcf23c545de0959176a30b03cc8c246638cc646628b7c39d22dd180e1108602a5ef0e4497b52ef82664bba8dec2eb23794b2606592c8a503032c940528381964a0a93ec0cb24f9486e09c921aa41f04ac9075175826245d28b4c22322d1451e24f9146886f087421b5301872e4c0297dc21d25f5457610e915ca50b0e6c942513383fa44ca8c8c5b3232149062ca9240a48b05ac92247cd8bce1f328d8c5c72361449e33e9126a2630864898513f819644fa725c0d71c9541ae32a906a8f8b04a43e2471d8cde1c72985c21303f149ce04192729f8f01047e350cf8cc6433a8dcc5d5237142e61c990b8829f165c0a74fcf87263f3a7e0c03b1f814bae14992eaa6133e7417e50fd8ada0d62191c32321f9160e2c185872295079614782eb03c94c1e2b58655205d405610f901488df08640f3446b88d6015c23753058cc214c295dd0110afd10de1cd92ba884b109421b8642a607010c09786d2a1d7079c87581e88c07180c1298288a60315141ba52ff87ce06a405c52fd8b320fc297dc52903d54be627783e7080d4bde09d868508e94bd607092daa5e7037485452f19f06101a977c29f021d37a60cc8de88127164c2d182608123024c04885aea5db028401552eb852200aa974c02903d14b9e2f783a70b9616ba1dec5c1074a128c1de52e581ba023a8dec28f2379423e329908ea5c718ac319869c89bf137c5688ac5187b134456f44df89be30f426c8c5c89bf137c26a8c48a27749fc076913aa5c31b9437e80b70016046a96bd2d707a1463e2d9918ea11b036c84652df86160bfa96ec0df25b702147d452d98b96088480483d0a5af17647d483d2a08703a4821516582524592948d28b07c24a428b8c22f03d9040e1b9917106ed04060818100a5ab0ee40c592d380fa4b4a7c9c5d11f254b4e062809ca5a3092c2d752a7867a4a9a272c4eb09261392967c703023d4b3601a838720094b2e1ca807aa59302049404c8b991603fa963c04720654b161d88406a587401438d81b6a5830a7c93442698e06046a12fc25f0b3609a295fc67d0af949ae0b4926aa57b053493751a1804a07e414b91a0a57714a42be52b982e24aaa95bc39706ed4ad61e580a8a567037c05452b181be3ea2957c62505a20af2956c0d1076e0272955c07f01394aa6098819f24c14a463bc87770eb625f494892a787020d9281dc12b032e40ec08e52a5825a083c932c11b05ce1d2438250438252499482152a380fa031405b52a1a312049294fc1b520060b9a94ec2d505ba190a94dc39506e54a6638b81bea4c303a493042cd8106036405442c5859a0b143215297843a3ec294ac4070ef21dd43af86e5069a003405b5293884210c48ac5291801a0272394c0470e514a3e00a801d00f54a36009801b00f54a2e1c083e1080d456e4be915aa5130eec04e434186820d72943c00b013942be023833d215d45c62f885489f6704c48b8478785663eca043c087011216ba003c031037e1c5c38c86f30da6001c08542e988ea1e1c17452858a520d72941c3e7034202da8eec21123b94a061f180b6a4ff068c89e524d8062493293ec07d076e027a93dc4b5233d49e60a19110a4ef271493ac9c909ae275a939c0d91f5149c62098462a4df00dc06f807a8ecb0dfc19e8365069a1d743b24b758b8e3fda122c20105c508f611e85870489149e0db8b7508d90b0e29382c2a4db1b5c3a482e2a23b00cc097804307224472935c12b01da065c81d811aa07304d4085903908d949a610382e2a4cf104c23d8657087d458e09480e9034a05d48b15265a24a042a931c767200a00141b252618302497e0db8fcd021537a604080b48f931f246f4816d1bdd4926924818302da32ca92ec44d1a3d1e863d087b0a4b7022c7f65145818e451292bcd3d09f634e2920c5a724ad36769208d651b3a0a8467b5259818e3382885c5d70c52442a92bc2672292099292ac5fb1aa9494e31e8629069210fa5c7c537171d042614e813302114946094904381d2046a5d5c54f18552ea62878511174f2e9c5d58555175135866b090431ae5493e09c813119fd493680286f70215492e04180bca41b48340da52499a6605ac65e5247807600dc1335245819a490e03f809aa293143c28a9148976f12e41ae4bb3976e2eca920d24119f20a6c6785241853a0a7c6b34d618412080c6b04d69806a00cc6b45027838e409a91fc0cd01aa330291eca471495456e379915a942f285c2a88a14a45f48bc65e817d19f148be0bf922ea477006c02f80a8a473294c6a1523784c248d615a91eea467373c27d8dd6a463098417591eea45f060c6574d799af2364c0ff8d849af308341018d78a45b13cc2788dcaa45733fc27d8cfca4531c0c08e52279aaa05a469c52258f721d4c181522394a6378a910c26b19c9487e2fd8d90a43b060468e4a538a1e1444529521b825604c468d91df19fd48662ce85a507d6) (ReplayFast.packedGroup 6 0x292c5d0830d0c9e5022525c1e50b6a326c5f28c8d0c9a292c189940990ba2daa8dbc28d236d501e25186ba95cf326c63784db15cd50162a5854906864aea9cfc21d03d14be6042802a8d8b0c8436245838b064e7c97c86b4a807199401d8039057d404e80d9012a01f396c75d819d1e15110e1888443201e41a2a00c5771ed5265e3368996a673178499c53ff872e0dd29fec22702a60c3c18051c58cd647129fdcf470a323c8a624c4cd189144d63349134a7f30d7c9fbc5510e3944d689a91c0a673156499c53f58bde0faa9f9c243019e08fa120c0d701a20902801c137037e400c17153f18626292a9f7c0e122a94e9e1b893a72182449c09183aca54f1dc438747238e461d1a85bc31302a642f430d90b6a17f4a9c85f928a8a7b011c022853c8a731ecc29c477b8cd616d42aa91c68a7716d429d877b0d653e3e2448f8ea7db120487d53eb87d64de61ca837697df0d2421c4bd785024de213bc277041608343444a9d97de2a7426d8bd6a7d319e434f53e786421b029f2c47b21f5058e2098162a04f07f481340b580fa02d29f1c25525e94f8632986bea7bf0e6401e804901ba40529eec3a50b8a02641e08387222d4f6e0a28fb4a1a304d407590d09ce702b405793151d2644ac00f806f022e39ca7cfc0990b8a3e7a9ecc01f261b01bc08b4fa5a61a3e9486353d787120e341de53c98956055c9e484f30321445e2529116a7ab295400191e0a7a7172c30553d181d249329e7c3a50f713f7e7ef91dd0a914e2e287938aa64705f499140298ba200a28f1c0cb23c54bfe06592fe8a7b19bc29e53cd8b960402882c5bf220945a61ce9168a1f719e487d50f98b9243e29e5c0710b014f261d2849d078141262df910503ae41229e3c55d20f91e36185830f163516363c687910f961d5c2c68302a34f172c30292d90c151b1e2ea86c68cbf197c8d353c58b9e4d52366c6cd1f151b1e18f86c6a78717841fe85fca78317742fe46d98a161b648e0515181d245429d3c67b274d4efe7d286b2a77b0cfc1ae53bb819a401a992c5e9264943c62f790f094ab04bc52a53b18cca10e421e835727614b7e0ab92dea5f7072497d53b98502173482953b78d5a17ac11587b8a76b1ab411485b90f714ece0a98ad8a38319248e053b1822a01ea9d7c47709fd0c8e2eb8322a75b4eb458b830b13cd4eb6184830f13f94eae2708c5aa753117433d8fcea1a3434408651c3882611dc8e14edd82ae129476e458b82ae162a9d3c37108c54e962f791caa187430c3aa4247848e094c2d753a382ee382a9d0c5550e394e7e2c190bca73b08ac9cc539b82ae2b4a9ccc2fd201e1aea362c5d70d8944be2e5912ea72f16d4359539580de0a229c9c2351c6d052e0a581c4a6fb00f401b83d883774df48f241b9837201440dd51bb8ab246ec8c853918d5a08a4992c3a326494e3e2aa8538a71b0a04841532b861e08a42dc932aa71714442bb8de2a71316cc1389105208e41d2959c08525654e1e14682a6a70b075c88287a98f520a9a39cc28d0452075c1818739054d3a2e0eb83151d15485e90b8192a7070a34334914b8bd608ac8a551f982a647e47f053818b921b129bfc3030f473e743d1537d8fde1d3c8d2537b96ba04829bcc5cd04c914f62f2853c8fd70c4411485c30fd54dde2698ac8a63b1564644452d83ce4c74296537584260a229b9cf671ed61a147ab53719d26182a9b7c03b00720b029b6c29526314c3e09e930ea6d7138462953698bde18229b3c5eb1fc14d962bc91e4a08319f48205363842207e29b0c5df0b6a42f29aed35d26c2138c26d8c3ea6c331cc26c8c4ca6bf39740d08f0ea6bb2bac56984d71579027e03e80c5013d4d6e72e81a91d794d662e5816682030e9c1ea4091812204026fcc1891bf14d5e2e78532a6ab00f401d85328837048c20d8104a6a71adc39fc73f0fd14cae9958302a6a305640a98a42a69f17441ea534d8caa4c629a5c38f0da5151e33a8546a6930134027854aa32b17748ca5347874a0f029a2c1c903f114ee2ee85550cd614ea9a1cbad036d4d062aa866b0d1119660c982a70e761c32176c65905d94cfe335853886ab14342f387b8805300a41aa93188b1f12642c78300a3f71e2c7ce91faa67b1de4945533b81aa40ea99cc3fb0bf9162e24c858b0f954cde0ab8adea1c71cd43d3826d0bfe07c487153358da645e2999c5990b5a099a998c03b006e097a997c15302b22902996c3990a01059e1d383d6820304040b3532b8c3e1ee2994c0990b8a0902055c0e101554c9e74c8e2702fa3c32992c5c50f714c8e0c4818b1e1939060cf81a11c8146562aa85fe9e0b16cc8ca4edd874a1262043c08701513a4e07080ae9cff164c2d083d09ce73a4c73981811cfd3b2602d877d080d39fe73981751d9139ce739816f1cfd3a4e7828e9302d23b72990c1430249327e2aa8c9ea63f313c64184d118cd46be04c91ae8a5b15fc2964f99a3b215fc7cc531da63201e41cd81e70a594c6e2dc8240a63314cc8ec81e68b230e942c887b90eae1e3c3ea53179c523ba498ac08501594c4e14085cd0c15466e312919aa62315342ff530f81e60492986c5bb0c9a1472984c5b30ab21e0c3d39191076a17f23e8c7d123c948963569224a31b177c2d991e50ab2463297cc7dd0b124c2282dd05b20b94aee1cb8372860b1aa42f5822b0f72)) (q (ReplayFast.packedGroup 6 0x144428a828503f1071e3a389750f8602cc31e863f0a1e18a415d826102460a141408287038e2d7c5b3889316362c2459485bb1b3a08ac186813d16d636d4808849b20120e7421c41c7816609841408747038e18a43a3863f05762efc5bd83111b6d09862d386290e8e18fc15d850f0b2a09845b481c7177e2ebc5bd8a950886054c50041c78a1e2db45fb81b1038d2db62878f91062e1f746b38f9d03ae46945f64b6996be2d9c58d8b09165216ec94847478166143c28a8747016616742ca860701661674287851526264e7a52ec31d067520f66e184f91b7d20e6288851308aa0dda3e1c54d036602ca3a3c219050207a20d9c59d0b2a18120d7c4b306b9048e28885152616453a059c6290166048c2a6902f193d048e6f181af0532488409180b3243e47ac0d991df1b390b9e0d88b67038f0c246b341b38a22143c2bb8307065618c414c91eb23be353c7c7850f0366442c0e382e7035a323c5b6938916b50b9e4f58a57271227c20e3ca8315e24e2453b41b3960629940d68c9c835f06cc0e392210c7e18a417381af05790b9e31f850f0a2a18a418e939f035e0afa0e3c5110a1e15dc09180b30b2a18a45df910b21f62c6c5bd90a71f0e1afc114830708560cac54a8a0116d24ff4138875319ea3534397817d263506ce314902f271506c665281d716cd06be90f85110a1e15dc87a930e8247048c91093bf243e3f4c31886290d3a3e3c23d8a4f17ce2bac93c81531a89048e9e393bf0a9a3f4c3409221016616d4287851109ce06bc1ce851d1b5215ec7c48d8703f6087486b8d97008a35d46ae812301a600cc0e38137060e3f441739069080a1d043f287270f4e4f040f941af8166139c9e39221277e329c8f4854d1fa61a045f785b50a22368c0e28d57026e06c452e883d1072275c2ee81af0f8617f42ff8405200106c627381c51aae19342da8511095a06b48638af70fca17743c187a71fce146c10584e70a2207146ab81b1035a06cc173886115ee1d1c2ee92cd0bf94f1e9df8ca723d2143c52b93c7191e2bc40e281ad1ab94f1e7e992210c623e3a9dfcfd30c5240ba7e9cfd30165488605982f11fa7327c9c54bef88ca3f4c5f784650c6218a434e9220a4ab4efc28d52218a22143c2bb84651fa6378a90fcca9229d3f4e05986290a9a3f4c64f4bef85e24e2a3e1c7c10d961f0c3ce863d0c521934863851b09362fba152c28d061a0a928c1d21f1bb943be6ba8d97046a3322824cd751b520a7c6824ca9842e3fc2653c50f0a2201cc038857a9947144428993fe993f144464f85590a9e32a264fc50f0a22327c6514c4f8bf6365a127c50f0a2a093c5ddc21903d12dbe6ad92551a990bbe31e862905db0e6421e42df801645d2059c50f1942144465385a70b2a145417680b317e60b7c19d82ef05d62dbc0f5922085bf0b7c2878ca10a22329c3188629065a43ba5b7c2e105e20bac57c8bbb0c921544184828d20910b7e288850f0aee0bb405982f10247144428785770c6218a419d869d073a3e22059c511194e18c42ce85a50c7e143c2898629278e15dc8f482f116de2bf428e869d05be0e742bd807127e2460c0918c67256e02cc1fa8c4ea3072bf42ce85a5024a460c24083f51932133462753f195fa02f400f8125090232642618c82a78f0c9c9e3525b81f6496a9e3c50f1942144465386310c5243be34d8af90aa2378a176c32b05d91476318850f0a2218a42bb82170d3a0e742bd42ed83564f1c2878ca10c7e18a49f88bf315f250242a682ed221632b42dd864d28160aec0e7851d0f3a1f8c8779068a81718c42d3850f0b2a14448f58261214a3e22176c54d0a1e328428a8b63273e16fc1768bbb0ca236741468309020e4e12a04c1ab278e4fc457c86310c521a6a9f8cbf30a1e32842888ca70b2a18a434085510aee36d47c390ef19594f1e2878ca10a22329c2d3859505e20bac2bb8af923de2eec2a88d731ab6075c19a8339244309845b140b38a22144c1ee80b306c60dec66f4d85a44236129c4c22727114ed6199860aa7274e4c76981791c154e4e0b781851c014df6209845ea68f3c742798f789efb3c747be84fb1ef14bf67a78f2d046a38c296fc59325f94b2e01c803700763a3c70a817d1dfd25ae49c84d712d54a5e01b803b1e624e4c7a9521788f61a628f8c5c10c8e15544f790848aeb15cc2ba807aa197398c1f48f728ef7191c3bd50c98bde013c02483a707dd429e1788679214e47c22a3c5650a8d1cfe18c90e10e7e0a9a861c03b252d402e025804f08c53e362ec900a852b19fc14a86429937013c9654c978b5a166c9be4c85992e2b6c2678c84992f13042618b0099270c3c04c90c318fd323614692de98ff0c3c8644c6f863e49ea57cccab15f2136c63f4c1b862208a43a6c5eb0e992f9625190849743485c1814b6b851a193c9cc43c58616055c86543bf878a16141df4b578a22143c2be4a4b8b82128c9a344959496170460d85bb191a170c5ab8f9517422dac5f2830d051a292c2dd8c8d0b82306c24a8c971936452c33793c71925292e5f293f11936292c2f58b6a9497326c5f2874d04562daa24acc9b149612545ab474d8e9a502430b8f8c892b2f9418882290bbe16d4a0587f30fde1d3c36586b90d6a184c30b93b506061254637540b97ca0c4411485df0b6a50267f086110e99292e64d85b517ca) (ReplayFast.packedGroup 6 0x41ec07380f3186a139c2ca85a507ae18a435f8c331bbe05e46588cbf1986068c2268a54986b18f4318845f0b2a16941eb86290d7e30cc6ef8179143632c465f8cc3089a314a619cd371a72350428dc3e30a35071e2d2850f0b2a144c0e34bfb807a18f4287851300ee01d4030806f029a2fec1ae43f58b4a167405883f50b4a143c2ca85130726071a235c0b11b7616742d2851108d62ffe1f88fce88d702142354bfba7621d6631e862906ae10f40a2928f022d146e28d8bff094e2fea28dc4a5095e311a235c5a51b76167405883ef1876037c318863d0a3610bc0a2843308b230cc7dd83b10152007c08b91e3251636ec287851306ba0e6c0d392c90dd21bbc62f875908d6375424984eb241230fa235c50f0a22111c27784e5186a30dc23585511bb9478e6df8dc11b8613bc904921e9f7718f431884590b4a167405883ef265a36fc6e08fbb1f06478a996d2212517372c6e68447092630c2910c1a701964b24377877d23c64a2c2758dd4986718f431884590b4a167405883ef1a7a34dc69c8d41088e13ac27f8c328a3736ec2d2859d01620fbc61d850f0a26146c90c839906ba0ec49108ced1a8206341958d32a443377c0d3817519fa33ec06584eb07024bc496452198c5218f421e451b8c6218f46dd80df0936109c1e58459015e442c6e38dd91a8a341422381730a353eee065927f261e486261dcc3b1ba1311634e8b14987714441ee8fcf07c6371a58ac59d0a1e165428885770f86182a042c0b11b7616742d2851124423eec1f88fcf242618c499693370c7a14446dd859d0b4a02c404283f11f9e118c86a80df01524b748858c3b016619c42888dbb1f9e4b040a684650c6218f423185a50b3a143c58a84d326a2310449384890c9a469c62291bb188530ee2ce85a501620fc46188c3b094e34740d48ab8a65b36ec2d2850f0b2a144c99682ef038d4d4605986310c7a14447e78463202f406c7e5cfcb202d4cb60588dbb0b3a169428883f11f9e484c6dd84270a223f3c31e863108b2444496092cf1795495632685bb24a94b3e6e884ef1bb12f2e6dd8427093630cc6d68c3b0a360c4c5e552c1a582111c2248d16a58337042278d1aa22304fc888451b8b3a143c2ca8511186a30dc61d85bb0c9a1aec3f287830a3615342a785510c0a41e457c4fbba44202c46dd86310b3a169431e851107e235547e780cb07ce354c7dd84271aae297c22c84470a0e30ca86ac50f0a2602141e590d525693eee2888fcf1aa633bc6aa8d59031606342758cb51aa24f8c96093371a1a113c99685111f9e3eec6a98cef0c7a18a421e8489259d4cde0259336a58318c431e92c11256118c99bc0fb20c14c6e0a681c4a617037c0e2503f81c618c431482210f8640fc03081c506723e3a967c50f01d204a4289835d07624b3c6aa850f0a221da420f840903f615f45b74cf58c7a143c2898629073633d2910cdbb0866377c910906514b54be626980b2a583405c05952218b4a126c6dd842f0162167428785950a22144c1f883d71f9e0d7403b8fb52426482490f84e909d6372a90fcbfd094a30fa909c3e707d236fa904d20917f612bc6378c46a413165425284a71fb22ffa8a9d153013547a6226903aa39f18c431e804b009e117a8a7d11d2425451e2878511241130760798fec9437451c60e8a1a942f143c2888a16a29313e40c28a12983b12842528c1c9437451c526849d1435450e14c91de942329042548a10982312ac2568c1098a7314c51884ad18b544e631e86290871022e024808aa14f036c0e250618a2a144c01b92f8a06f084c7f850318e321d14800c1332581181e03e809a857b1bcc7d9424f8c7e18a412782bd229109862ce859504c232a4303451d8c6218a428e869a9fcf15442a78af89fb706746684cd599aa3f4e0cb8199199d335668681a319a9022e01c85150a26022c07a802a9f134d4499b89d697ef1c540da4bbf97ee2efc5bd831314012fde7c4831906162fda7c4ca65061a28326d8d1df0fbd36b62ca8fd89b5314dc6df4d4b9a96354a6cbc3dd1f9d361e10f85a50c7a165431483d7087a03847e14d7b9af60e441c78dca9af744e46eb45379b9e14dc6bf4d4b9a9614dc6ad4b699bc6361c29b8dc696cf378c6dd85191ae91b0611186310a1e1444314909d207e2db20d8c1b116ce27ac1898b28836306c45fb831b141906c6188830f14c902ce05981b10c522da436047338e66090a221c44320611e8e88287a3234935a6070928d1f51358e1c6840c912b224c44a85749a9f0e743e14baf975e35260be816b19d91f0e1108b5685cf169428785950a262edc0e3c3d706b906c60e381b1044602cc2fa859d0a1e165428882f105d615f465291ef072e0e746b487c31ac60b9c6a78d671b5e36c46d680470c1632a419c8d7b1aa207f41f091428f8716742ca93b485cf071c1758bbf23de02cc2878d6305cd06c60e380b3036216742ca83330c0d06c60e387c30166143c6da8d4923de35cc6b18d4f03622efa6a7cd4f206d358e2d385951fb5353e18b831116f5352617581c6994b143c2888223194933d68e7835c994b0e6c2be4c9f996a353411a8d48993b3424668819d1a492fbe10b81f8975f418467742e785ce2fda5b6c59d0b2a182a0e3c1c701662da62ce859512eb0ca430547479b16359411a8cba8887081c1058d6284c3)))) (q (q (ReplayFast.packedGroup 6 0x36ec1cd835d076200f42888515086e314c5ab857b0d0217d461b804b01e64bb48044c5383f608746548d6c886f0e0c02380850272143c2898dbb07360d741d8851118a617d420687cf0ef21a0462f857d086e11b40fd8445089a1b4c98780331a1d314e1c180470272143c288857b0aee07ec10e868108ea1dfc3c28c5f0dca40148bc8c3b0066335a495c50f0a2636ec1cd835d19ea02148fe81ab1256296c6298d3c995300cc8194c53810a37540b781ab0a02313e2498a3698770664964492b9b96012402791f72192338c6e083e30a1224aa61bc7cf1a7236fc8f48d1898572ea46638cc3198a32dc09c84f7041247825ffc1390256346a5fdc5fb19b60f8c6c64bcb808e01146be4bb387724b4a5d8c139026e368a5d4c033005e32da5b7c041010a36ec2888199036e1c5438d86e5227a0f747e78b69200a00cc6b692c91ad52da60fd8ff11ac12c560cc93431bd128ae06a9258944f333467d8cfd144b0f8c3524a03806200cc67849ed9a86373c68f933b102b375c92e8dc48f77143c2888c291856156461047599a7a350c3428d2e8dc714445d488151fce15645d846c18866093a0d9c3cb0599021604281b31ab90fd615b91ea836736ec318859d0a1e165428886290d8206cc1fa839b162a1a7484e83390c150fd636087ba836736ec0d986e30d8216746dd86310b4a18f4287851309660d741c9845907d6371c6e88dd907c20fd20d7c50f0a260e6c0d746e38d8213fc3dd839b0a1e144c1ae86e30c6218a458a87590d39205e6278de28dc716942ca91d4836736ec0d986c1884e10bc176859d0b4a165428883d7081211dc3ed83eb0dc5102606f931a836736ec0d986c108111d66287851307360d741118ca505e61d62360c50f0a260e6c1ae803d0c6214443148b150d3a427436090c9102d20562888bb317511eee2ca859d0c0a41e46f192cf0eeb451c5734721872606ba0d9c3dd0b4a16540d9842f084e0bb41eb86e3817e339a0d9c6310a1e144431481b308122c5434e909d06722db2204c59d0b2a10220d9c51107ba3f3c1cd81b31b9e0f846e246738c0a488a042c673010906ce318862903661a6452946738a2236ec1ee8fcf2425154e0d98a5285df373c1f18dc485cf04a48a841c787ba132c9ae40b196d22522042c0851b76071c058851b1aa508562ce85a507e102c60588dbb0b3a16942888bff016216742d2850f07de28942d2859d01620fbc2878dbb042a0e6c01e86310a22205c2a9857d0d8240ac6dd839b0a1e14442bd88170a260d742a685a5201249bc8eb82e709360bba2a9c221042e36346be826b13d90856058859d0b4a2f2c1f78dc50b3a143c2ca8511144e085451244098c0a41e491141c7810a02c46dd859d0b4a143c288835f038e355420483ef1b9e289c512854f036628a2235c12927a11026058835f081216742d283ef13d910261cd803d195235fc135903f1b1d0bbe92a8a2c838f071c2d2835f0b3a02c41f780851b76377c318863d084e116451092f9143d09e66ea844d1a39071e1af8381010a36ec13c81c705dd0bb631e850f0a2618a4176835c838f126c2d2835f0b3a02c41f78dbb0a1e16542888513144a289c0e383d706ba283c1cd83b9198e08562a786051451071e6dd849b0b4a0d7c2ce80b107de0e04065804101be10245108463042a126c24f81c6842b2fec40b835724de07ec1d888150a22289c2878a250c7a18a451184070ef21b4c10a8ced087a04cc2448d2f145632942a88d42842b10bc10a8d3c88c7283c05784a3221628b210ac0df007a0ec41ab840724de1de40fd87210da64c0c09d8d091a5e477c91a87bb042a0a641598d291a5a34ac69982332265102606f85a506be167405883ef102e126c31e862925ba4cdc52d9155221628b421e850f144a19346dd849b17f6205c2888a270c6216742d2863d08ca118c5108a1f093e19cc5118489234e28ac8dd8a2885df16942ce80b107de032c020850f0a22144c69282ef266e34345128a27102e296c8308cef01ce04a4235839906ba0ec48b2924d0dee07ec2a987691ab610242fa857a88d7126c90c42ef8936032c2d2850f0b2a144c1eb8cb506ba01f41dc809d07321b8c6ab877d09ea101a13cc5a506be167405883ef04f20bbc24f8a2085df126c2d2835f0b3a02c41f781c684f316941af859d01620fbc13c82ef145a36b451142ef8946288213cc5a506be167405883ef0702032c20387750dca4b2450181591441071e2ca86290d7e28b2042cdbb010a071c69282ef1aaa09e46ac817519de10bc23583b10a3648846a9451b81622f2a235cd55016216742d2850f0a260d740398393015e0fbc6a9910b0a3509e66aa80cb0082143c289842708660f2c6ab8cf519de0d7478b81351ab600c40b980731aa202bc117825704aa353477c8b6f04f10bbe6928cb5175e05e42198d58838f02146dd846b038e10cc1774c35a3fe2be4619cde3189e3742177cdbb0162071c5e582ef186a16942ce83ef186636ec2138c3b02e2330c61b8cc0987736ec2138cfd19fe30de1f183f4986b2f2c21386310c7a1162619ccbf02e233ea5e5c59d0b4a14445ff42ef9b76071c69c80b11a6e0f8c17743f5888e13bc5e542ef9a6e16946dd859d07de34e42138d3d0c6218f42778459088e2f2a0e3c0b1007a14441fa8fcf038e01941be839905de) (q (ReplayFast.packedGroup 6 0x375466183b90a124522045c085022203546dd850f0a26165405385a507ae0d741c9839b06fa01dc17691fd0272022c236878518be1c6413e82b305d206140b78187197e32cc65e80471f6a0adc61542e9998a370c017816b0306011c6a08db3200a1e1c1078da4856703540df427d810a03546dd850f0a2616542d283d706ba0e6c032803d23da06fa045c085022236ec28785130b2a029c2d283d706ba0e4c1cd837d00f20bb4222808b261e2052045c5950b4a0f5c31886290116083c104812704fa1a7c6d281850772285c50c427da46a35846b5844d059e343a093ccb7246a32ea045c5950b4a0f5c09391fd0a1e1454045802f175248d40f58cbb05321a141744127808e48146e18cbf024e477c0c291971065022e09c80d50b2a16941eb91fd200a1b443c2897d08ea022c093844d04fa492422f82b323be348213ed1fd0356142452341279b8632fc0c283b9142d022e04584471b8632fc66f8185176504466dd850f0a26165405385a507ae0d741c9839b06fa0bb404291fd1b9633046e78dbf027200bc06680470222111c8f04111841e08246d092351ad9029e0428dbb007a18f43148127018603540698a2b1b9a363c02480831fda029c6d7818705de10f46e78049007a020c7f682cd0c6218a4088835704fa361c34f8a5285df33d411081112011049e31e8629024e10f2134c1991449087e10f8d4102d2340210fc16f030233b20a8cdcd030233f2093c151010a16742d2812701164cdc52d804f239e48ec1f783b1043e09a4672881505de2482134c04f266e2ffc6bd91fd04d2118c280877d0f1210346e58dbf1a3211342364501807e143c28085510aae1fe402d4501807e143c28889850ff6156c02d44638a1e14442ac8555130909a6027933717fe35ec8fe82690efa1e2423a8dcb19c637041f1840684d316942ce804f07de013401f933717fe35ec8fe85950a2209a43048d7900b61fdc3fe87fb17f636a2134d33717fe143c28a913127c63584280805b030e00cc6b3421fa39e013c026850f0a2220a44128819226e36a440a85510a9e1f3a093c1271b7605446bd808523fa1b5491a821f2436477c08b80e704fa09a465486810eb2118c6a147599af602143ac892b18be11d468d8d6f008600cc10486d292571c640db81971fa6346416683b122f109a6042921b1af647f40d58dbb007a47d4231816f1baa35c468e911d032e09a2231c5111a7a34a468480330412010c8f08445089a1f6c69b421f8daa0214159821f19b605bc0b68db2843f165436a92350c7a16946dd81511af602148fe803d0b3a27b4304821f01c2307458a813917fe372c6ea804b12563f0c9d880830726338c1f78dc107c6118c5104b158b3a16546dd860901c2087c91a808516de40dc6b08b1500920b341ab8fc2962b335c58a8cd8983b350c69e8d290272082458a90371a552c560198c1c93db054458a89ed1a8530760229032962b1b5491a8151010a47f43ac89eda32e294a495c04b18391d666dd8d7b010a00f428a85131bae27b409c804b01e62dbc015808319c91b566dd81511af602148fe803d0c62143c28885150a2618a434f8bb112561b543ac8ca914a6012c0798d430056020c6728b1516de44c46c993631b091d660428bb11af6167431f850f0b2a145431485f50c1244c415d80a704aa020c74983b1186e313c62946d5925605446dd8085007a167431f850f0b2a145431486d50bea182489882bb014e095400d8e9323da0ec422f8c3702de37343e78dd48dab021436a816f1bbd1b564958085176218c40a886290d3e35ec8fe8d431a7a34e46a08d2f0eb2061c1078af91a6617ec15b8d2d1a52029c019808319a2010436a92f6925702145d8863102a218a434f81271b7635ec8fe850f0a2a477c08b827d195224ac65881ed04ae336e6a081871a6532a6654923884fb007c01e859d0b4e143c2ca85150c1209f4053913123b60d5c8ce4cb1810a2ec40a88d7b23fa143c28a892b02de05b40f682571b6532a652989ec84fb007c00e859d0b2a18248ed80e104fa01ea4f6c0851b76144468f89ed207611143ed41279b7605446bd808523fa00f431e850f0a2a144c314807700ea0184037812706ba4ec421e81110762477c84d921103d600ac041892b189e350c629cb6f19c9313e31886290d3e35ec0428a530bea30dc5b78ce119c6337434287ce986f34f469c87590f9d24ae04281ab1b7600f48fa845f0a0205bc69e8d29229e3422280cdd51ae2453c68e445f8eb205bc90541519b7618c41cd8cf502a201d40a3902b16ad0fd6328938482a3143c2898dbb07360d741d88cf5010a47f40d58511125604e40a8804f1f9e1f6c52d83dd0a02111413c8dcd1a7205bc6274279871a101c80f846c82a3021449581390a1e144c6dd839b06ba0ec467a91fd02a236fc6e1838d086e018c0fd8217043a296c6be8d6b1a6e0114019816f20650546495850f0a2636ec1cd835d076233d404291fd035618c431e815104f210dc69c933714b6117c68c844d0a12250a13cc383008e04e403181fb043a296c694803323c21114226930f1a1105464958383008e021409c850f0a2636ec1cd835d076233d48fe815102de05b46e68db307ea35c4019843703f64784222930f04f110de287851116ae15ec34085f50f9d05460a88383008e021409c850f0a26) (ReplayFast.packedGroup 6 0x33ac0918085025636ec002842f19fa109c68084f901c2022c17683b1073200f49ef9015199a013c0ce8cfb0702289a045cdbb000a109c217808523e601549f1808b1a02061c67c408b9b7600142138085030205fc6d940559b760014213842f043e0212002c0851b76143c289808b000a0e6c1ae843307620f2c02a8221024e044421b8cff02fa330a093cdbb011600141cd850f010a06ac52f8513176e06bc2a6849b024d01566dd80050736143c288805516da4272093ca4524aa293202acdbb000a0e6c02a4111998205f467e40558c6218a462240058a22145400281fb00aa375c10181f91b010156002811100aa0b2428785151af244c46b04055800a049c101827d022202140a08d7f09f601520a0c00503f63fc202ac14100aa014c0fd850f0a2a33cc6bc8cb91ac234440be91ef03d20a64117915b241e1c5c69581b7033a4bcc66c414180aa014c0fd850f0a2a0b3c6798cb91ac247bc0f48299045e05f40a0412784fa001402a805303f60444042850f0a2a48cc6818b6923de07a414c82b1045e36d40bf8127198e05068ad9298824f09f46818085011604440028dbb24662da48f782b11b6a05fc28785150a260f2c898835d1af20e4c81a82cf1029016e0b5903a800b36ec0458433000a33fc042924f0222016c1048dbb0116372c06a8d7b05de34f409390d51985049e00280851af633fc08891770596346a02dc2e9010a36ec04580051b96035408882e11af6143c28885131f9e0e4c1ee835d086612cc1d883cb249e33fc2038cc3024e05f43bc881f0da500166dd808b010a0acc042800509f604446dd8d7b0366082409c850f0a26050401886d100b625f4379876b05be0d74039835705de495c1b4915519810da66df917522ee004468c8369059e36a216fcdbb0116021427d83b1079633040be82df0139050604280051b76022c219922a800b04446dd808b1af606cc1048141010a04e41708005076210cc1b5841f024e4784225844719f5112e104813905c2049c81291e1089605f42238cbe88971a042a9441f811636ec6bd81110366144c2878005076210cc1b5841f06ba01dc03982090282021409c82e10b3a169486a82cd01520fbc00f844b00620bbc8f08d37088a11340928d08889704e42878cfb19da33341f18c3b0dd21bbc62f86d30efa11b423a8033125a102c22586831e09107e104808502720d5c67e803123c10dae0428a2b059a48fa002cdbb01160214159808b1b7635ec0a081b3000a0dac20f843319f5107e21983e119f90dae0458dbb1af604440a081b30412021409c803100b61b4c3be871906d633241e591e1204a0d5c340840d0bea15543dd436b810a05f40df42bd82d64aaa093c031006600bc0938cae84132f2c1679204800b021409c8dbb007a143c10482bd06ae101c3bc877d0dea317c23a8501000a10cc67d80311f66016c69b8041240a496c66f40058eb61ca400283670aa225c4259890c86af111c6df42ef82d2117a15ecdbb010a0ace0618a2b247e020c95a4209827211b43bf8763041203540698dbf1b1e0dac81b8536841311b43c28279083e36fa0d9cdbb0116021428785110a263f3c1c987db07ba0d74222843307620f2c25982e9247e04e423682790f12330467e802f02fa207c02d4141810a04e46dd850f0a22144c6e7923301aa05047e783930fb60f741ae8445076209e20a0c085027236ec04592330366331c6e780d51af63714023802f0da21bcc088843323c2340c222881522ea050407381248367371402380851b76022c6e780d5246604e46bd84331a0600c40d941119b76022c6bd80850a1e144c5d88209056604446eb8dcf198e48cc06a84330796340c1ae80310726371402381b3a3c21b4440a86f3266e3ecc6a141119b76022c10482b3010a2ec46bd850f0a2610cc0888da31b4232ec67b84fb01aa0f2c018835d0726367c02391e10da211343798d131f664cdc69741119b76022c219811104120acc31886290d3e02145d88d7b0366022c6dd8433010a0d5c6e58cff1986035486a82ef0da20af492b4357811636ec219808503561a141ab84fb245633041e590d5059a489c92b8a2b08bf03ac9264357811636ec219808505de2b9c06a8a2b09660b3466041118c6218a434f859d0a1e16542888031140633fc12786850c1204420d9cdbb0116082415986310c521a7c2ce850f0b2a144402081b30d0a26444d186051fcd06ce66181b319c50bbe04580851b761b4402d86f30f124bdc67f8cc31f66435469e420985de083410782091b161b046b242ef9b4e082c1038d930d8235ca159c2e9010a03346dd808b1af60acc1778433000e340a177c0851b7605f42198d028567022c0428dbb05660bbc0be843319ed0bbe6dd808b05660ba404280cd005e18c4314869f176235ec17792c71b3d0ace17480850c6218a434f8bb11b76022c6bd82b306ae10cc67f4357810a03340178dbb0a1e144c3428ae70e4210cc812804719f50ace1748085019a00bc31886290d3e2ec46dd808b1af605f417782b30d0a20cc81942b385663702177c50f0a260e4c1ae84b324790ba691680848567083c042817d019a00bc2878515008e1ca436886df0de645d408792ef00160a646b79171013509f66dd8433011504464cf8fe71319029e0d081b68117029c04281ab0b4a16541eb81110116))) (q (q (ReplayFast.packedGroup 6 0xec01e82ee8d0712d402e41f183e2417232dc64d210d140632d85011281196e263857b89a625622adcf910d6a0c444594557807200f42098477087d154e3248039007a10ec24d84b51212247426985bb0d66241426b87e50826240c3d9843f2386189448993f908b114de2c0851d806e00f471c8f71076e3dea28dc669007200f432390dd0fc61e7c343899708ca10fc2098501898224f223ac40113dd11ce260895c88e315342ac85511296442407f446b926e135c4b342b3806e00f49e682b288c701a401c803d00da10ec8c9844088bf00ec01e86610897171c299444792fe00f401c9267097a255221bc50b18c5107e2da86b8881b069471f436b9df60a8478443698c4a18cc22043638c8210fa1abc31502ae1ce2177c65521990bb66f78e8302d639d2174c8f1043e23fa16fc90509a62422164c50b0f6a1cac83a42b3856625642658924857f22e426b88c28567130426b89288563253c47988bc84fb026441d4269807200f423b843a843f196c9e24213851e0baca0142098cca0a3c9b741fd83fa136c271892683fb212c26b884c83f303749ba41db87264ef20d9c02f008248520d7c07100ea48047d4415181964b320a0c19702564832093cb5d0369048e21084310c85046626d8a0482231a14238408b800a0d2489c4085889203b40d28a5480ab05140e2403fa4a60012003c74305c500160038dbb000a109c6ef4007810a13b401f8dbb000a109c21782ed0b4a16541eb8123028206bc0038dcf1b2604441058da6800f06bc01f8055000e083c1068d8a80ab36ec288838f070a049c6df8719009e04647e7400780aa048c0458007010901560a081230b2a36ec0028427085e0bb42d283d7010a022c0988031007e0ec402a815103024cdc1c78d9123063474106840d008611ca0d7c59d0b2a00fc0a08609024636ec0028427085e0bb42d283d7010a022c0988031076214440d781b303f204441c7877503b611dc0c087db230608248114111811636ec0028427010a37740888181008e0e040fe41f9807e144428a81fb03f235e20fec085011604c4177846b1a864cdc68f41db835e16742ca803f028218245294111811636ec0028427073202146ee8dc5107204420d9c1af000a16742ca803f028218246dd8427085e02140a88a531b9d06be6e885111b76001423d87db0b2a12242ce803f0282182440b8c61192225ec5248085011604c4018803f1b760014213803d030247b46c88dc3041a0d8c3eb4141800a36ec0a086971949050609185951b760014213842f05da16941eb8085011604c401883990a1e14440d78577194e15ec23d851d03f608743ed8bcb0366050402a818125b636946b88d831b8608bc14f8381204d0506042808b026206fc003871707021bcc0a041b3811636846b69031024d06be01f8b6c8283022c6dd8005084e02146e18d6b1b3e060497741278246021404581311b760014213842f02a206fa091c03f010a03540698d8e82331bd42ca8dbb000a109c21782ed0b4a0f5c042808b02620e6401e859d0a221f6c41c844507e2020c7f680e702164874042808b0262459a01fcdbb000a109c21782ed0b4a165401f83d68223466468f408b9b7600142178d04807f00fc04284f31ba100fe01f93e301c2145428791311b7600142178399010a00f431e863f011603545158cfd1ada34e40248083206e4f7c7d98fed1afe368437c8105053e050c03d822103b6373a045c03f27c636ec0458005084e10bc17683b1010a044467e8ced023233340cc81230dde1b943be8715036e015c203851b07c633ea091c085033236ec002842f0a2230ec89e8d9719f5046628a850f226236ec002842f022233c467e803f27c6280c21382ed07620e64042803d0c7a18fc0248083206e4f7c7f68cf319ee041402281fd026e20e467d838126690446070924b007e4f8c07085150a1e44c46dd808b000a0e64042803d0222405408c8123024e342428a850f226236ec002842f01c200f41cc9015007e4f8c9038d390c7e18a415f859d0b4a14440a1883900f60fbc11082131a5634dc6a183e3171d049e075819924bd048e04281311b7600141cc8cdd19a2338466b8ccf040e20e466f804707020bba08cc0850232048a088c0850262012c02781410222048e074925f1fa63f6a088cdbb000a109c21782ed0762021468b8ccf1a120e04134403f81c2145428791311b76022c0028399085e021401e859d0b4a18fc31482c10222049c9ef90151456012c02783ef007e05040918d17199e343c68a83e3054222ea091c0850262048c8b24141810a28ac6dd8005084e37346708d19033a498201fc5a50b3a013c1f7804d007e012c0428a2b026236ec002842f0c5218fc16084270a2220f40a08d6d1b5e338468c82a1033a45444698363117505066dd8005084e021427c83811ae234746c181fd08d5049e042812709e6021408881310a2a143c8988dbb000a10bc6ce808b021e1be43a48da124d235b2093cdbb000a04440458085026214542879131085e367408786f90e92049c02980d505c63682093cdbb000a04440458085026214542879131085e367408781238de64a62088cdbb000a10bc28a850f2262280c070808b084e0e64042803d1a0233f427c80d50222012c0a18839202a01ec67d8cf703f6011c1c08137206504466dd8005085e) (ReplayFast.packedGroup 6 0x4e00c80170026084c46f80150026006441b8017006e00ec01e8e15013224749e6896a802b075c164401383e2005c01c803721f2082411c82351c5237d4009829f064e3882009c037002a004c40588b3108a05740a98e008473005c0f8820921f20174113803700763854794823905be202c19592ca85bf087c02e85eb02ca208c40882df051a1b2415f86530cce1f620b2c0370076385401c8e8f002a004c0b881651db10b7e02e8811270620c2104c037007641fa0f8c01703e208241848315102109b601c803b1e4a0a8474b420983e20c1c10488b303e20c1c104801700d2019c035806d061e20320f8c01903e209b4164c45f13290afe146914a84db00640f8821311be005c01d81d704da0ca4791426d80763ca20f8c05d0bd6005c1138213043e006415f88cd05d24694146875322961cd4334866f04da263c0f88982857f1aa402e85eb002e089c1098037007600f42df82bf05be0acc0eb82c91c2a0ecc79542b380ba089c2f5880b11660acc99442bf802e1aa402e85eb044e084c2e48037007a4f3415f85bf006e00f416483a107a90b7e02e82270bd622dc472907505671b2439540178032005c8e6803700761ef444742698b92194c7c34017803209a444785cd0566005c4d942b380320ac647f82778cd20c1c02e801922960a3418e88de84d30c8487c85c9060e01742f5886710d608ac14687c722961d4c334866f0e6a222c82d888480bb017400c88ad063e082402ec05d1152006445691cd112e0064456821f114a09a443181d700d2019c01b803b00d601b470a900d100e026444e426980320c84456405d912e0064456821f114a1aa4034806700d601b42ef85b300ba075c431880704d20c84033806d00d601a440385d71146087c452850b2372491c44e82250b22226a134c30b113508fe190933080bb228c0348067002a004c01d806b00da226c403816502ae3b62016c6532219006600c8039007a00b411f805d0fba15e4134890b098e241493391e5123509a6016826912b2136c428426984d2193400c85b504ee0ac426088eb06262172158c4c1103909de26088a284d300ec7c9802d00d2019c035806d08e625ca02ec03d007208fc00c805d0936431c9cb864704d200ec48d8f93131d08fe02e849b003216d401b803b007a08fc20082771e5a38c415887e521ba421c32d86b90eb2263c11d90cf11150ac600c823f080209dc01e8f6d00763cb42ef805d09360ac42da87a70bfa153428c930523ca263a158c4010b6a00ec01e87f30fde1e9c36585fd0c02196c35c854d04de0c1c9829331114a09c4440423f805a00e401e823f092a499c2bd8940847f017424d80190c8e4e5c9b287dc80bb00b400c85f500d2019c035806d047e09dc23186610b021474152805d15cd0a9625484011ef109de01c803d04d300b49338500847f00b44b68037007a0f4a02ec55912e500b6016823f0aae017411f8557005a12cc16f423f805a195c330823f096610a448d8553121d08fe016826900bb00dc01e83d305bd00b600c802d00ba19149cb8be504ed017601680190b6a08fc269805d272e09de257881c80bb191c326896712ba0174177881d093621d418d86b8847f155c01c803d127a128c5f286b90c8e193c183894f117a08fc9b7402d805a09dc2ab82a50562134c10988c2854b1f742bc91e5003109de3ee85790032199432b91e511b500b601684db10821f7426d8f9d21fe2122016c7dd1f3a228c87f88ea803300b413b88d70c9e22a400c85c1105a0c6442e88f684ef00b433282770aae252c269896284ef00b44798af90cca006401d803d12f2146c2a69305099626242638471126908fe32086a2805b117c15982130a8e00642e0802d04ee21ac11f88f084ef24c442e423f8a1617ac2e086a9044e156c3f587e511661e0c39787b9062e075c7c283b3048500b600c85c1005a1fd444b8863114a226c23583171f22075c114828d0fca1f8c3c1872f0e761e7c7c29105047e4fcc15282a70696083c09982771fa10ace10985cd0032170415985470d6a412c42e46b5806e00ec35a83070f791ad62a382b30bd6173400c85c10d6242f433486710d6a005c4a746b5807200f493388fa8a8f1934327876285670acc00c446b807200f433486711156499c45042b3912e193c2e685c1006e00ec140904b1136098c1468225100a12bc9cc40198566084c3908019116e117c48785bb113a4a444724019806e00f49e6901d003216ec01b803d279a01a4033806b00da117c3b5892f099625ca00cc037007a4f3415f80370076193c00c87390fde1b2c35a8307266644ba00cc037007a4f3401c86690ce219bc2359267003201b41b989470bda151a390c2130566245c46b888700763e4c4c485bb0a161ca2377c22b0e990ace10982b288d700dc01e891b279a11aa159c6ef0eb21c8422f82b30ed6246c487855308ee0b7a159c2b312d91dae25990628eb3191c32788da8ddf1d64326864f0dde1d8e22f88cc8eb300e401e875924ce19e4178894b1f1e131c4bc47598d62005c2e5889d0fd6239239cc037007a4d9c7f0889d0bd24f3444f4729915217ac3548037007a176447b822b21fe0c345b5875309361ee41d083d88e4322a43f588f68ddf262448b86550d811b56447821f11011b0601d803d0ba214ca34fc5df0bfd1a1e2e493e085df)) (q (ReplayFast.packedGroup 6 0x151e70e8e1b076a386211bc2370466384229dce29046a3ca208dc12d023514be1f3852e8a6f4444298c413230914be27581a9080e3e0c9514069871a01a213ec14d04f90506076814086af19441ab40198452006201bc28d006d14762d993388a37139c80943f58b7e0fd20a8c04102a114062508c10892b1684a0242958a2a0a52239c4a527b911c6323853a85bf03ac16f441b81ba02f205ac0c501690a5e14b841a88d719948de42bb8cca0aea160c6650581118e332915c88bf1ab499544478d524c9220ac62b08290886009839d0442266a053d28309e62eb405342c38cca0b0a1efc1a9025203a42278277245101a6277806887b3004c1ad841708c20ea405183d887673f1409143a19d8a068c733421f882611ec10f4365895e4212177d08b07da461c8b642e985aa190a16fc17302110b2604080c703361bc437986e50e0e1c5c89e815b097e029a158c28f05610af61ee81c726ba12fc56f42b3943628da158c67f221d09f67fc849084ef1bac3b380b7001a0d92136c0cd01aa38c211fc4130cee3e8211cc07300e215fa112c4dd09c62b1a10fc6570879084e06682bc841319dc32b921683e33a6c0be8e2882cb194c2a6854f0d3219d454e406d8bae097c13281cb03d501ae009807b202a088434d4069826a11240d4846d207a1f12009c213002500de327830d2739005632793968027004c4578901045600544dc8165061a0a3401b89af0b6a20ec036918a80cf16d4948403ba34a075c7ce87d8806f004c01b845f133100de034816500ce00540098901064a08ac1468015002626e42dd8651060e00dc01d85cd050220ec131806b0d7601b63ee8f9d0606055c4b7406b802a004c4dc849b095e325c48f4069802622ba033c165002601a4033806b00da07c422f901883e300dc01d87bd0026224c00a89b9062e41520b2c01311c105767a08e1f04763c8a00ac013002a403448f401580260594470815d136e087c4cc8037007607c44d780151126075c13e8e1483e3087c035806d0bea156429b4165802605744db821f133201ac03690f9234616044d7891f0ab214720aec01312de111c341821f02ba004c035806900ce01b480c415d843e01a4033806b00da05744558807236616040b2900d113905968d988a90ab2228c01b84a51fb212d42eb8e350132218a0aed1b302ba004c2858cab0b66178c4b386ab106240347ec927b1236175c18383a5235e222a0aec013236626bc32e927b18de1564886830711c24e24449405d8bae3f6201ec6ab0b2100e62e4860a80330c3c0eb86cd23490056140823e8027005401c802d0032084c46d88fb00260c2c418401380ba005401c802d00320c842eb924711f6087c4c7801315f216cc2d18225266209bc10988db0bd60afc3e386670cde1d4c87189a0807300641098015002601742f5803d007205740f88887111616cc0b2886b04560afc8a686710cde0e84438888527da21ec26590c110dd05960b2801903e2222c02e8013042600e40ae829b047105960f88165100507c602e8013042600e40ae8015007a089c2df81d704120b7a0aec8d704e2219a01cc013002a084c033806b051200e401b803b02ba219c7918e951c3e08ec40582b3031622dc25c929682bb019c009806b0512006401c803b02ba222c7918e95053e0bc479f415d80ba004c00a8213007a019c035828900763f5201ec06700d60a2410f8039006e00ec4c48881119a09c47918e951c3e00f414f8f411e7e0cd4411817d1e0d00f601c803704760a846f6401980d6004c0368015043e1a042c086690426017400c80390076057401e826f04e208fc36a886b10ce19242ac82bf0fa20a6c14e8e8c82bb19a4009805d11ee235c15f830b105900f600a821f0cd2084c02e8019231a0ba446682bf0616208a00ac2130032237c0ae80150026019c01d806b007a0a24791403d803207c44d9815d002626b402e85eb006e00ec01e918d23ca26543f985d30f4e14bc2a685ff0b6e247447f83d504ee4cca0f8c015007200ec0f8826d1d1d07c602e8067002601ac0f88289003226b417789950b6605742f5867911fe08ac15f87c7229a1b2433787530f7e269c87186010be20f7c49c426d853a08e6178826c83e3057400a803b1e45057600c8013135a017401c803d04de09c44479331060e0ac200ac019002626b402e8039007a005413782c8802b006400a801900ba057411588fe82bb006400989ad03e2057444782ef132a16cc01c803d04720ecc3df869f0a323a7c150829f1ec20ccc7ac43b380ba17ac00c82f111fe1b2414d826c8473006400989ad03e2057444782ef132a16cc02e85eb007200ec01e8e9527f60a842ff88ff0d921efa0aec1f10032004c4d6805d0bd61aa40338037007a01ac11782270b72075c14489951e8e387c6ca865502ba1b043e0891d07661eda0f8c019002626b402e85eb007200ec01e89b30cd2118c74a823903e2223c10988df0c960a7c0eb91b5132a153498241f1803207c44d944638032004c4d68463231a2652231c067002601ac1448669003226b402e803b007a174c86785330a5e237c322854d11fe0afc14d87d0859309c44479331063a0c1c46f82b191fe09dc15f89b30ce2499c4a942398032004c4d685b9111e07c6158933082bb00ec01e93550a6216c4988401787723d0a00ac21311bd) (ReplayFast.packedGroup 6 0x129477a457585f241ba2b5c28d172515a623d847715cd15960b581408a3f03a408442b39436301c1d882b3095e15d220cc0d125710fd698487f287874ab41db8760877f03b40d1815a87570a3c15d43478cea157c32a869a8667055c63f43039f4600b432986af05e643947d3841d08560c0c32143238cea15a4826430385720a449cf42a784d2172415342ff8c420bfa153c6750aca41441998fa685470e945f284a31fad0846108934483eb07d42b3904083ef19f42f893491fe607dc1518419075e4302151c67d0be24d24320423d8d564f3a113c117004a079a0d6c461068d0656191823d05460c1c0178031044e0c741538303101e22c447683ab21621f9c3888195035a211a1d5c5bb0b6a23bc98388f4860708f41518227063a0a9c18383ab1012193c9a98302875708f41518227063a0a9c183803300620eac0ab8153077e2304327873e877f0a3442143ab805e00c40c9870f0e1a1c4c3c1873b0fd21a6418188cb21ee090c30b86bb260e16d446a42a7860e00bc0198031106a23f446e828d077e064c386873b054e17544b44243805e00c45d0422785460c1c017803300620c943328227106a23f44468229075626ac2dc82430e621c440c983bf82ae25a21d5c229205e00bc01980350a9a15ac4c985bf0a3e411c1214227844e21e444884cf107d089e1d58229044e22621d5c5c3005e00cc34186b88607193c1fa42a3860e00bc0198031005a0c7c8df82a30d0e4f8485685b10b0e16141d5822904861cb4398879d0e221dcc0c98157077e0c0c48343bf806a231c7c2897086070c0c32843ab91c623b447a83bf11dd0a8e32986af060e00d4002803300621af41d588e911c6203c458886911da3e7c39d84bd11ce19dc209906f0c860b8414582a2875700bc01a80310756196446088b510ca055c2e28193254e445a1d5c02f006600d440d881310020e942e2822904860eac1e14659851a00bc01980310d46196443946a3805e00cc01a80310d461c347cf819302ae241a351c229051a00cc01a80310f3a1cec7c282a7054617541708957120e256c8378f8b12761cc43b984c50606248c3518650877f0efc3d58303805e00d418146a38ad63fda34fc4a322251a6601980350b761aa2226cdf71c6611347174683a552090a32cc1570baa1962328c02f006a245441589610b8a445a1dfc5b3077d1856070828886af15ac5ba43238a420d5c11e898d0ca226d44a683231362424c48c85c10c2a1db42bc8ff48ca3259426a885a8c2b25940178035074a128c1e143578a420d5a295c55b0a11148624490f287eb00cc018830d270d0d5e11e8323136216ec35a879d0fc641a411e8323136223e4189882e864700bc019803506ae40a44c68323123212dc3638fe90d8a236418388891f0a23e42df87ad04521cca191c35712ca40a44c685bd0cba49ec637910d060e20bc191888886af0d5c1fa902912b50fd61ab83f5005a143425a91b31fb249ec85685b1060e23bc43f8987104208a42ee803c87eb423c814890c86af00b484783570b7a16fc4364357805a00bc01a835707ea200443991170ede1e748d98c6f0a550fd61ab803124f60c1c18f86150646230447491b3051a0fd44b04323806600d42528f9f0f3a0c8c29085d51161185628b91b30b090d5e016908f1026241c436927b00620c7c45a835711c5161e019803110ca21fc4348651051a1ea419143f58a9e0fd22c2c0311056203c40488210a9e0a341fa452b864623541dfc033006a153c28f423d847a257a181c401077d08f6181823d134a14ac8dc8911094a209a295c23d134a1a64181823d134a161432889810b9e3f642954585860e00cc0188585054e0a3454e45858e7a1e0c2c289810606126c11e90ad13491616181823d134a0c8c2d9899d236614ae41384a112ed0c0e1818826864700cc01a86510a410c0e1818a9d047a2694187830b11060c8c4684303805e00c429585870b0a2a740ab81930e161e2c7ce84990c420c0a2eac6170c2a00bc0188157032647ec385452b8a56185401780350baa24441d283c30eda1e2c76e8a9c8bab191411e89a50baa46e425c86831302194434cc31f11a11a0e017803500620d6c7c98e2b1d3a095c15b9319004200949868faa8a5708f44d2802f006600d4018852b03261c3c3c187710a42445c4c08911237212e41ad8f931c563a7477582b71f6a01bc840452b82aa215a11ec9a912be08f426b8932847b00bc01a86a3047a24442e0869912bd08f64af83a70d461b0444185c3047a126c84889810d6a1e743f1869e847b1b0444185c30d461a0c4ce802f006600d49d290830a9a09bc11e872d0e5e1e743f2851f0d762604323852b133d1b06341938d13391a8e35188268d6b00cc01a86a98c9a1482351c31315391a0e2fa8a9d12be26742da86a30d061d5c3f4869e8d470c4c41346838d06229a34fd0690d72260424f84a312ee3ffc488469989460e9435c8feb07851a0e7c088568cdf0a748bf4575943614046384013802615d232dc0131935190600993a68c1f004c30745ff80264ec22dbc01321e1164600992ea8af7004c9314419802610622adc013213d155e0098dfa8aa7004c80843ad80260eb21d4c0130751118600984608a8f004c7d8402b802600aa03dc01300f50be600982f8802f151c00b8f4d076e3d1200bc3bb002d))))) (q (q (q (ReplayFast.packedGroup 6 0xafe80681d107360d040ed93e50a360fac2c982bf27c10cce06e807a86073a2473d8df50aca39ba180c2a713964e6c54d42a7854e281c0aa8bd2854f054c0ac8a36848709a42b98aeb18ca135463940fd891e03f4092423d8b26152a0e8c2bf215906567858f5d09f63d6a0c9c529235905961d385f107dd00f63c787910ee21cbc3ab83c1265217e422f403b809a085c03d402d9f46004c0ca8333007600f493d802d18d631dc2008a39062a3d92016c03d066600ec0ca81610606004c0168193003205945ec4193807a0ccc01d86531f0e16c40098a3d140a0a9c1808675147500f601d802d16a600f45a484cf14d900f601d802d16a629b427093ed168500ee7d1823d00762fb401d823d007a06541d2833302c2194c7c385b10d86126c7d18013051a0c2411491a50ea61d543b8872f0e22295c04c815719263e2c23983a326520f046988243244a064c09881d101ae0f942fc898b090900ee11e803d0d560ccc0ca86531f0e16c4223828d234a006401d87510cce19dc21b84111469111e11e8a0d007a0ccc11e81610606004c016816517e508f601e823d066605841818fa3002600b493d844709822f82223c44702ca13045f14165862a075c7d181651ed646b479441658ca63e1c2c98fa320421b0c2a681650a9e10ac54e85bd0cea3f042a444478982281a11ec333032a194c7c385b11f464084009802d051a0c2411491a50ea61cbc93d84470a1600643d1803b20ea08f433a85f70bca2962223c4470132055c98b44478982291201ec03d005a130426d84d3088e4fb45354447805a29ba01ec02d1652004c0168b63005a3e8c2c3850b032a0c0c3298f870b62132422389eb007a08ac58444c9805a178c5844333860600b41998b1116360c0c016927b09822c4a199c01306060ccc5cb819524f62e4c4fb840116e20c3c7b24333832a058418186531f0e16c4361849b1f46004c016927b0baa13245d28a0108020e9404c83c10eda3e741998b7a8993177c2608b9f13f213245b945d596ee27f49d681571dd106560ca90fa8b7b0c540eb8e8b1daa38340b4912b1df906561818653204206542de8b80832b175493d83030ca640840ca8b868bab0c0c329902124f6065423d84d316fd16f693d819486030a3401dc3090075071e27381c6846f08dc18045738ae64dac569457389b64dda181c6530d863e1c2ca86790605146620083f91451132e5248a1307f6288a264c50b05f9111e3c689ea847708ec28c8586888701cc03c828882c719dc0b1435594ce2c840aa89da868f3b7c77785fb1ded0c0679382351c490bf6187864084d309a426784c909863172134c26915be12f45684269898e1304563426189e613c47bb41cd806a00cc0178e0e832b00b40ca87ef0e9e07348d28a6921a627720e6c02d163a06543f98783053200b4329867905e240bc2a69105178a143c0e6419584c2065413490f518090a9e2a787a284d312f460941cda15a173c32986af0d3a3e9c20e84270d224d340e6853284c3307c0cac269032a004c01682a7051a0c248d28f9d05fa30642dc82611fea305a130c2990ca619d42f8909904c2305217ec0130ca60bf42608c0c84c319d413042fda34a3e74184828d0b723f8c7fa84c10cce302c84c82f1068e3022153cbc309822f02134c26917fa307c26b8c0684d309a41538c00857f109c87d42a7898e43d45fc4269899612fc60942618abe3f7a0cac02d166200b459d84c1165d004e87d91b30baa153431082bf04c21e8c0ca80c3005a123c00988950d3221f2130c1950186175417891b30d450656134832b0652175434586210a2e00b487c91ad0ae60a9c2e486870ca20bc434182bf0d5a1a0424d8195060e194c35785bd0d5208a418091b320de10741bc844706aa1d4c17e828b0c861674002826117964dc41a58c9f08861d1a223cb8d171612f45c443a38e2219621aac5bf0a160e8c223835517690c0635482bf045217542a686830ca243e41538b7d170a0c043a987b30f9a2dfc2408b8309962e1a180d0f90ca209a44fa82bf060e0c040a98a868d5300b487c82f10d062c348d9906f1626131458745bd8baa1884016854d054e19441788683057e1e8c35a87b1236641bc35487530d7216f435d8b3f168212f459e46bb87461aec5a684bf16a91aee35687cd06aa08ac58246b996562ccc3e68b2c8d6b1d3c354c269060e0afc3e385d50a9a18843d1802d05e21a0c8d9906f0d52278c4f084c513bd1aa66468b0683fb07f426f451ba036146a351c48f21f2004c464906f118a12f445f4699805a123c00984c110ed1a0e2e482690bde25d2328c4b90d0d071e0e384c1099e2aea28dcfcb0a3631ca310d3070c42295c0168587057e194419987550e221d4c3b8862104d20c1c34385c90d063f6464746838cb212e46134659813217149e4465198f618860168587057e1a1c15386210ca2196425c8c088cb30a9c15f802d0b0e09a4310865104520c1c87c85c918ea2e5428685e5234a1d4c39793912652310413790528ca319448d984c11911194613483070d0e14342f284c10c8212e48d98c148c8308a42e2803c8c4308a487c8a5113f614342f2900d234a28e450a87530b8a08f22eac653205d0afe15f91b321ea2f9c5ef84bd17a10afe8d990f5179d0a4618582be83d30a440f4458796be2d2c26d8a708b0b) (q (ReplayFast.packedGroup 6 0x1f4e3e98ed3034a3aca3e9c19b0fa51fee9c98f1d1c6e05ac77a47f9975630923fbc39d1f3215da3ecc1a1033e390a3c3c7c10fb11d6e3ad8f068a7713243c3853b13891f0629d90ca8f7b1ef43e08e888f7b06043de453383ba14ca3fac0cb01ae39623f9c0d30d211fae75981a91ca11f665618ac10ef62afa3e4c0cf01a23d3a0f8c1f11e1d1e8e3e487588a9741642a587a31cf51f5e10382011e411f4e0cf8eac8fa33bd475281711c6d1f367208f0e8cfb19f478f47c98f2205f43c647c79c163c741dc8f188f83061c74d47bd831a3c3a3ddc0c7019a379a3dcc17d1c3d1b1e3638f188f6f06343aa81751d951ea62fd8f6c89931ea42648ea502de39ea3b7c16902fe3ba23b0c759068e1d840b4876e8f6b10bc1e947b199aa32723d6c15d13751ea6264816903023bd2264c4c91da50c0e18187a920ad1eae0b881731c511ea618181690f4705f470046b99d8e3ae42fd8ec08d431ae435047879e321e1c77747518ea212bc3a884a515b91dae15283a187423bd2392c7250ed51e763ac834702de1d9a035c0e100d50a964ea89c3054a272a3cac02326f11e4e21882ac8f23387c71c85fb1c611e3e032806109211e363c68e94893b272c4e4849d13851e3675385fb1d451e1e3488ea28f0b092485d47679ef23d4c2fd8f7e8e4b1d9c3928e848efb0954749440d881a1df4724819d1d591d9e3b3876a8efb06640cb8e428ee70374035476d8eda3c623b7ce950bf63a9a3b6cec102823bba3b5ceed1d4205a478a4767830205bc73b476385663a9478e81691de91d861a3875902d23a8a3adce9502d23b7a3accfaf1e0d1d1e15987468eab06040c3816f1ce91d4e1d39090892b3e4c24a90908ea32ad42538aaa8e9b05841764495a3ba1252389c7130e9a37c40b58e768e9b05a40be8dfc8e273b3c70381710e250ae62ca85a507a107a67df81e905711d1e50d8a11146d1cb60b98ed08e4b05d476745918b223efa364c72507e1164e364872d07f62af22b2c381071e3d22176c59305da15946fc8e708e7f2ebc65a8d49195e05a465945018ef62b8a156c123055a1cd2159c50105651cf64e1840113951b8612f826501ed099e2ca85a704cd09962ca85a704c903de0a480f722be048a054d2d701511b062cc90da8a331b8428c86c11bd6063c74346e18dc2060c0bf81871be51b869938181030a37ba360c18d2646382228cce0526463a0a265c5590aaa30821fec6c10dc109662fa84cb0a320ff450742498492096239dc1690d211cd60a490968b6716cc39a473980e2030239ac6490fa64702399c66122f5096e12d92d0835b299c1868a74821f0a74087402b835a00aa14fc29f1cfa3a0414d8e828d231a447e68fb28e6304dc94f46cb873a3ff2202c6cb08091b863708e6b025a3a02396c6c915591b2e06986ca880b1b2c06b80cf1c0d0ffe20283ff15591cae2bf8577043a4d5a387c03501aa1c3a35cc0d30d711a8635086b88d8304c4360472982564dec0da472181d6497a350c0d70d411c4e742842b1e291c3e1c3903286d7076c19f9122853f0dac14e829f1df91c360ce90428def034406a8e0a8d6b1ad457346bb81aa1aea370c133026204a475746d58dee1b8495c46cf81aa3d3a199c04906651b363668f7b070a3dca366c38f07023dd2365c6cb019a035470d46cb9c06034478146c988020ff455344b1892612c2363ce63033a3b02360c137025639b235dc0c71cc51ae689f8e4b1cad1ad62aa931c8d530e74248455f87360cfc0ed855f06e91a8e2cb85a907ad1a860648e4e8d33013c1c9807a8d2304c40da4687a2a64a8a341c0e9023d19f6763819d1cd10f0e05b86e517ed043e099917d021d09a613483c2898f131c25e8a428cb3067c329c491088a1f1489291648ca30e5422a85f782861242134c5f704d117e637e92508bef374c35784e70bee17e425d83b1088a13bc6ed8455084e37246de83e10ec9190623d93e88c430ce415d913104a2008495845f789ce374c2fc86390c5e11742f185f7038917e62758de08bef16a42cb86af0976109c86c45e38c7218bc09f814d08b917562618c488787374c2798d5e867b0e1c19e83c287f3034436786d30dca1b7c95183f9013902ae12880aa8b873cd40ff8f3e8b7b083c9a5459385da060c3e445738ab21e8a2b2c17302ee37aa176d04f05d90ba622882e88a9705ac0b48df4881b152c0d3840c8a9739140d48ea887bf0e041f083de87770eec2a58e37076a38b22a5c3b707723dba1ddcf6d1c620eec7bc45499cb20f8c7a5453b87ce0f847304531840e082c791415d82ba41fc29d4527898228c2284cf1d031e382a264cf1d02ea3a22239c6650a2219f48b0445f8b86306a1b3c0f50f490d3e19e875b0ebe0d3c1b34447825a03a414e810c80030ed41c380d1080e1de43bb875f12fa0004944415b89621e543c9875f0e0e0d34006815a8497092c0e5c1cb03cd10f629492e9250910de298930e878304e429343418392150c026839b0a523f0412383a90681074603a9394805b02647098e11076a383a009c02d063e0f0425a848903a2004c35083350a11105677784f31da50fbe0ab8a9e87cb3e2455243c1a7ca090a1d1ca3309a628da15fd2e3087d074632984b5091246aa009d00d005a0c7c009865303a246a420a802705e20afc25a84891f1e10f433a91e7022d) (ReplayFast.packedGroup 6 0xd3e2fc87148607439431a8f9685ef0c6c58542f586220c5c4f942e985d23df211ec2f704790ba627484ed1e350b961a5925485af16642d0860a85931dd49c54089a4e602b404483f0855b016c1ed8090852f307c04c8b5a82bf172435f40398bde00e200ec39d0c19006e00e801b0092012c0af873f0f621ffa0d7c4cf035d09c62e59368847b0bd403d4213a25638da0d7c4c115b105961568e9681cb01243b9403b865200ea069c42f077502ee23c847d251902e60638140813f4d1c27584ed1e3100ee01d8c330bea027c01d84270c521654288847b0fed00ee19581610075016e2cb85a907a900ee2fa80d3073a027c01d847b09361194214842700b60b3405c845308ae19ec1f6840d0e561e1a05cc5f501a60e7404f803b00b6109c209842908f612ec138834f2795016e04f8427085217d4069803b08f60dfc02d80b9230e103205cc5f501a611ec04f8429084e0dfc01d9187057a0dc40b2405ba1da084a01dc09f084e11f4209842901a60e7421585f505d2016c17291690cf60d3c1758297035e02e41b88ff3224e013401d83ad005602ec07240b9813e126c22287d30b261c4c05c41af884e0f6c1f98f93064a4d241ea81dd0751016e174809f084e11f4209842901a60e7423d842b093617d4222823d035e19ec1c5834f0b021dac39c840d00b506be202839d0bea11142bf81fb06061db43e983fd080a0e7416482d707fe06ba1c5c23d0976027a02dc2c90b26016c38986a486ff15dc2e887f6847b027c1d882e908560ff4202844506061f4c11e42e988ae027c214842b05d2332c6a38d5f0ffa341c06681710d210d3e35786bd06420c7c9b6864285af02e4200823c85933b4c7448eb320be194a02dceb91dbe387c74a805b1e9d0ab60be8e2084b31ee474a423d880a02e411e81b50e2a1c5c37e897d055a39bc12c8df4855b1f1475684191bed02e62028ec11e3202e477742a5874e41da11ece891c163b4c11e8eb284eb066c0d08cd284270af422b87fd05d1034e04f842b01a609d4166840902c21e343ac8131068e20443b0875501d60b2439e8e6281a7027c13a847b04261944215844508121d640b0881101a509d604f879108561e340b0834702e22062109c6b90426027c1e5847b0936119422284090eb2067c13a8ae709722ba416b850084eb1d640cf812b008613cc8c38f4f1ef63db4350820d071600d480287030f8a10ac3c6421388f6027c35c847908fa10ac195878d0eb21e8c32c40d38d9a1e3409880310762084c1e587a901a63d3c3998f551e960354279834f2679034e1d880d304ea3dec7ba84f307c242fa13ac3b1041a17ec1bf8f7284271b343c6813100621e4420287a304ea084c7a7873309e6159213acf7b1eea13cc8574213841a17ec1098f7284b31c5438b86fd12fa4a1c08e4127825606d205cc12b01da049c08e405b80b61f1420080b8847b1f1481692b8835f213c40940c990c214f442c409f8bea027c288850f186611ec2bb409f82c217d423d8763035e0e7411e931b047219ec04f82ad04b1027e2fa876308f606bc98d90d7220e036c1ce823d08261024396809f0e8e19441f680c884b309d43c9409f888a1d1c04f423da15a435c2c041af82c211ec3b1847d08260a942fa81af08ae194411e8259102e0ab405f84c90d421f0429d8a23145a288424f87f8835f111423d8763054a0e742fa8415035e0ab41668747101d0ab6218842f07a218bc33d82ad0ba215da0d7d0ad0d8a0c7c0d78580882b1f4c26489cb13924d1c2498414885b1f643f542a58ec611ec2fa841308fa127422b86510f3a08f42168161054910b622b83d30d4610b4174449d82c21fec3e989cb139212749a34819901a1fca3cec1610ff51d8e19587670eb213b40b0879c85af442415e4259859a0fb40b087471bc23de421b876304b108f635790ad0cba1afc8c482d7047a15da152c7470ff20a9240bc7530ed5205607d87a48f3b1e7440889ca9027214c961480f881a3c747628f791dea399c2c983dd22891a0e37e86828ed7441c2bb82171fe5027e04f87d10ed5027e1d883a1101e38dc7a9809f1ccd20463ac819b068d203e75287c51d8913362668a2309b228da266c4c3099a2882406c80d149e136c51b480d8986133c52142ad885e0ab433d87f6857b0af49ae81c71589127624e849f201a2752053c0d5014d016e066805a901716d49e1422589ae0892404c12923011a0e0948682900f0514985443d843a10f2402c12f27a9200e01890d08db3192436c48018bba47c23fecd5f0336351a3fccf1d03363bd23f9c9c913ae13044e546ed9e023adc0ce8e548bab4d740e385d484eb1d1c6f04271a01a0c840574213808e401a064cf790fa2096205cd02d042502d606480b90dda09d204fc6ff0e0625f4375809f04e202d23d4cf710f523d1a1dfc081077d1ede069820b0e611d561a38fb30f191a9678c8ea30fe63bba2b2c5650d491cce7a783e11e951b5606886d48e5b198463e44cb89961fe22b1c1db0ac61f6a293c5130a2216942ce93ea898f0b347c6927283c7078c39943a38746293c2638a3487470e8c26385268a33146439687551d0e05b473c47558eaa05ec738472d8a321edc0bf872c8a33146474187551d3114663db8f0d02d23b9a1e8c2b9055a165c2d483d083d308640f441efa5ea14620f4c1e903dd))) (q (q (ReplayFast.packedGroup 6 0xb246e884f31ab905a66f1880b000a0d2431f850f0a222d9c16082a1174d00fe01f842b042a167401f84fd1016165410d8d4f0c0a05a424e922282d3202c6a784fd0b3a1654302880b02d2488a10ac03f085600fc2ca82150b3a202c31f850f0a2a086c8988d4f05821814371832d0437085401f84fd0b3a1654305833b101614442878577186618a47c3863f04c6086c16083d11b6d098e01f821509fa165419d85a724610856194803f02fa30cc2ce85950c1602cc23b85270c2505f6405859d0a1e165428880798c1615da01fc4b50a0e00fc03c833104c501e601f8507102e01e4198859d1016143c2ca85110c16204c2bb817c80f318fc132924106723efa01fc5070c7e143c40d803f00f2477c1cf8621103901e640d863f007e18f4283813f0c6200141a485950a221454289837b256249cc00f8215024a11641ba8ca300f243ac1608db705ee19ca1bdc59d101618fc287851506f64c4c310833922621b8a1bdc5a70b2a48c4409403f8a0e18f4318845d103600fc1cf814506f50e7e259912a86f7202c00283490b3a143c2888513262615dc40e8557073e461c10a837a903b169c2ca92371025206e2838817866a0cdc40942639016167428785950a22182c409857704c519ce405859d0b2a19ca409c80b0b3a143c2ca85110c1615dc61a4267876a374211dc267000a143c6db8de3199208ec6ba42a19b6e34141508d7482fb086c0be4263a46a05f62d3859504c600141a4850f02f9086e00283490b2a145410d90ea902306740de480b901602cc408847b0a4e405a408c4891015203e55c84d7158d202e318862913c90bae17583aa82fb2d9c877858680c701940318b5682d33574682816902fa35149f18cc8900b14c493647ff815e152a3b6c6470ed91dce09681371d6517ee1e187608bb312ec2ec87728b8717ec2e147f99cde067471e449da45e32d46a8818919dd0fce1f9849c8b27164c779476f82ae2a8234dc69b0ede1fe474447878f0e39323fdc31906262a12223c6f3088d01d603880752405157e2af8aa08fa3038c02a47bb86620ca417644539a9e00fa0b6c453097505ae0b6816a8b1b18942c6461f82c2152a2c5c4610fed0ace15987d082cf17640b384330201157e0ab8ada879f00fc1e7414b81be052a250caf915962bec5478a9f0b162b62229d3cd08664d6211fc453094212b456e4183882649c432d845c82ff499c2af823e80db3e8c036416d82da4e8c769416d82da060c700416582fe1eec0b293e31ead061e7858f57030e3d7a0c6c61f0ffe063c0c68df48fd71fec3f5817b031a39ea3ffce2903163a6a3fdcee91d3605d47b4416582ca3c2a0bfcf0b02fe3a5a3ddd0711e151b8e9c590490dc51dbe3b781731da517e63dd85f91c151fe60b68e7a8fef0d6c330843e8fd73a9477a81731ed1060674a8f0703023d4a3eccd071a8e05a46af44b7896e14122cdc59b20891f562f792df0c151ef680687628a8b15145f74441882611023dcd1df02c51ec634292a48f530edc13c46c9871a0212315c3d31cfe131c833461d8c4a18ac22e45f38086201218ac0211f51024e04986c885ef187418a82f68a8315042f947a3885611723c6c38d23c11e1e71d81691c8d1dd69338fcf047d1dce21983d48edb15549cb8fe51015057e32e815e85ef0c4c17b47558cba4f9a30ec3150c3a2de218ac31506160c6459345718eaa2d4a1acc6550ae20d623b5ce930a951d8e05693d9015d1d6601086cc811317bc939906d01111d5604c8c128e73026452547338c8e4e5a1ebc5cb07ad16e604c84a51c6d12663c58f9d0fa900f62dc822902ae1a8c25283a5013200f217ec3a505fa0c3c24c45b38ab216ca182c157074a129424c83048c271ccc39c44998c2612620b5cf0f1c5205ac774461f9c6e3da40c48ea48c3b0c2c1878b188b1b18cc21f458b8c8e19b4253828d0b16438224cc61d0c32187c2c684988e7f3f7488d473d8cd24d9a39ccc5709ae30e22c5c7dd0f161f8c3538411094e162a1ecc5d907b11cce26984dd18851cae1898b708b1f0a342c642ff85fe163a366c5d10d991c4e08981048e1318d434e46cd86b6198498c46b581964bc489e46ad8ab24412352cf6708923af22c6c6ad0b191a3634694008d47104476e46a18c8e428c88d469b9d363c3c0b48ee8893b38a424e8f6887b71ef41ed8f688b433ba4787876f02de3a6c2158f688b3316642d0860489a3312c63084d118d91a4e2cf85a907e11a4631a869a8d1b2b9c35a8c8a8d0f31cc0ab8be68cb33b2c0d28eb08ca3031489d45fb8402082c79945f98f76031472845d395ba2a641868a8a8a7b076c0f1869883cf086c0f342618ba6098429e45d384c23c6a2b7c56f0ada01ea2c9c4f11da50e2e33c838a8b0309a41e745658d261a34321453d89de3c62055c0ab04a200842374317877e1c2493f41ad835a0c2418b8aa28a1301f4343445395d2129c569441988321424229453b8ed2358a299c0e914a9142620c831906362c4a280c5d30a6512760c28f0e88af0c4c377445393f20c5c4f1441996b2293418a8ba2882b2a6c5758ae914de117c53e44058c6610e21ffca0b13fe0c244f443fd9412298418889e687e714240c181871c6d0f6e3de8f1d02fe3a921e8cbb913fa29841868a08878701cc9e543ad96460c5c5bb438b8cca45821bfc0c70785) (ReplayFast.packedGroup 6 0x3b7c1b38e1e8af715ec0cf8eb88af706840cd8e591dbe03ec890457181d640e22b6c2d90b8514466cd8139026e04ac0988f511e7e3ae42888e948ad3461c72c417b9ea63b7c0bd84df86563d0224ac44904f1088e1118546857b175415e448b81a612d427f44838386070403d42f785fe135455b42c585ee0b1223fc48b090e154a239d02b214a154a20ec04b20e505fe340856902fd0ffe859871c85ff0bfc60243378c8e19a49b042ff9552136c60142f3937a27c211dc23b05fd07b6179833682fb16bc1fc8afc81a70ffc25a865d0d7e175c3618307201a40a48d9848908ee119418f816102fa10740f680d317822cbc6048c0f0ae62e02069c46508ee122425a9029201a197436183070d7e175c1ff831f236605f40b0841d03da11cc2b880d288e7119423b8489096a40a4806865d0d860c1c35f85d707fe0c7c8d9817d02c210740f684730132034e71b8e0102ea034c6fa447396a244d42c341ed82c207b423985b91652134c58f4473952e136c5e4441d8efa1d8c057912b0bf507b60ab858503da136c2698aa883db1aac5c38c05185e309c14684110cda1b620bec161083a05f45b184d3168905f60aa817d16ee2f1c5f484a50132075c76b8dff03da0084056417d95f211cc57e8acb15622bb4547817d08221a8c324858e88e7136c77a84a5185910765ec8c0d169e2e5c00c8c7687c70f8c51e43ff88ee099a1f1ca6309b627421b5cfff09660e9c17783f125be3ee42cf85a306d639fa1ebc47709290bd625983a707ae12cc1d385cb0bde432482991cb01c24b6424581c121290b1617a83fe84ef032c1f18276855311fc24185528547141c23b80fe8437191c8e341f59f1228341548bde83df4a6c7b140ff8b6e141c2bd84b3085210ac20e81f50936099c358816105461a6c3ec854b09be0c1c10d81ef01fe0c920fac48b090e154c0fa87d5044907d624584870aa60b5c30786b1044a17bc2b6905327ea4c4c2cb81f500e215f41628473064907d603d80bd03ea1e522dbc507085210740b087d30ffa02ca2cac5950fa5100e2698a8887f3100c1fc45af8806137e56584e109a62b62201c4db09c2315a112c4df080608922bdc4890a0d15b62e38b750aba414c2b6857a8b4f04c496143efa76e18647f1415582aa0fba2d2c1550edd16769b287be85931e7c1644595a15210b219bc28114b90896112833682ff08240bf911523bd160626c8a2e876705540ab8aa2800b00141d94565800a16021c5c00507150ab600282ac8a6f00143c9452f800a4a82043c005010d149e002878486d700141b5425b800a096a124c005049103de00280f68a33001439a4341800a0d0207ec00501f910de0028436856300141584515800a14da123c005048d144e0029158824700140914511800a4a4a048c0050121143e00285b68a1300149724425800a1092265c00525cd1286002910e893b00148c44495800a448a047c005011d11c600285ae88a70014321444b89b60dd213ac2751a4d100e26f84db09ae134c55c41ff83fe2bda1bac4d715850cee33281df08950ae62698aca84cf0ae413342fd82ae0bf211dc31306362c920f7c1ef0fba15e4151823b0942479415fc2bf15b507be88981ee82cf059c57e42c5800a0b1419d426584ca0dd21fccc8309aa319a1f2c72320010f3e18990b70c22185c8fc439f82aa4cbc5ee42ed85da0b343c3437b8bca15448e242a18542271c26989c885eb0bd44ed830d13b10a8e5688b0316022b7c55b84110c8e0aa4151437598d2135464343379862138455d42ff97ea0c3c5b242c182ae0bfa0ffc647272e1f8c3cf87e50f4e16d43bd8471100246549a0804503fe100c160424f8cd6093a164c67f23890b0609d878c857f134c566426384c62c0a154c15507c9051e00281470552159215cc2a1146a135452142a189b6138451842679392271c26989d684cb136c9d5426395ba134c567424f8bba4e3a11dc31d2205086e3b0869b0efa152a10ac6590336067c75541efa2362aca0bec6690ce22b320b4c6690d11059e55b83fb158903fe0578473047102ce002929c816318b4384408b8256204201ec30f007901361dc804c80f302940b34065818a1422020c04107f1018e3a98494809b0344297403f83de1462000c18b0001006e32b82be800b00fc00d800506920ae201fc04d000a16742ca803f00c61814133806480c7202c031406590164e2c40585110a1e132c6118fe71851018e2ce850f0b2a14446a78078809b006c6ef403f8116006e40586310c7a00fc032801b009a13f4805916a803700fc00d80b2809b00fc8e7880b00c6013c026804b0a2202c2059c80b00c6013c026804b0c6218f4287851120161e3c9608951128625144a485512466352a058d2c10161006e01f8507085612cc91d801a807f02cc07f803f0fa205a401f821482d305a4059803f101618c42ce85a50c7a1f0c1cb845907d6146a0b4c42b01ff03fc2ca86291f0e02cc19b821a81ff05a407f821b01660ce41278337047505a613280b281ff086c059850f0a2a44c419b80ff0b3a1654302816881ff02cc131880b0b3a169c31b8d4f079d02ce01f880b0b3a143c2ca851102fa182461980b315f203fc6f191470982154463b421b807e086c13282158b3a1654302821484cb202c2294263807e12ea10dc03f0b3a165430582159016)) (q (ReplayFast.packedGroup 6 0x6ce2e88f9883132e645de84db1521061622d861d08264ea485a40ef85ba03ba0bdcf0b03363b820bac4370a3211720b7c0db00a9052e209867f08a5047635785c90a1d045e10a8ecb086e068417640eb94fa272c08b8ae915360c4c07585b50dde2baa08bc01315ce2bac33486af13962a6c56984d315920ac4546829114f9041e25282fc81e30f9c72e40eb95d601b6572806d01d617341409051048603c423d90e70f721dd2078c5cd10aa0a0c17d857481d701b457287551536272c574831301d62b9c5748647139608fc35b40eb93962a6c574831301d62a340f28ae10b761bbc53e40eb8fba3e742bc8ae715d2272c54d83130cd246da036ca9b082a40345378aad0b8a272c1878ad3060a29f2034c2af08490106312840480230e3409d86d6801b16649fa400180223c1c0758eb9000200340d28ede801b004478380eb1d7200040d491d31cb100060088f0701d63ae40788f51025e010c00081071d2a051440380551c3e030c06d8f4f005e39641c6800d1e820cd479f804127b6045c76f802701ce194408d87b107ba15243818f552602170c0d9404185320adc402400d8002004478381071d2a201c70f8307008205dc00640418002004478381071d2a201c70f805501b6396403e80f11ea23d3c1c6802f01d63ae409789cb00d2010427a8f5300da0ad479f85c3041e07247aa816f0dce25f408e406d80223c1c0008145100e435c11386c100da1762083c0111e0e00040788f5101d63ae40ba8f410296387c0c489cb020e0a741978f3e820f041c4df82e70606119c4e9414b82ea3d040088f07000203ac75c814b1e7e03a408d84470dfd05d6008832b1e0d05be03e92810a8a3d2a078c0111e0e03ac75c8001029a03c47a9816f1e7e07147a780db01be396470f842b1d2a03a408d87030dd60f9c951416f8002004478380f11ea610ac74a814d01d63ae47fc814b066a387c7a0818905e2194a078c0f109d63d3a078cf4f09360044783814d000207144e580df1c3e0ee40c58aad0f6a3a52077c2d50245004600686cf0af60004008816f139600442768f52802300447a8842b1d2a15ec39d406984be1eb2008c1ab002211142248eb9261e05d4278857b0002272a008c4f108ca15ec0008ac900223d2c22d838302f61b3c1e0401189e200042bd835f139600042bd84f1159211942888d991b2a05bc0bd8eb900d2058c5738423086611747a386670cf60e245758ae308da29543c0801101de03c43ae835127ee192431140699d2a09648c3806882f706ac6cd843702eb1d6c40a825882e3450c171412b82564502034ce5900d23d3a075c32b02c23b7c0c28e9503563d043d78f3f05be1be43a4813305c20a742b682e2800305c428280eb1ea211dc0008eb902e23d4c8888edf02f63a540ba826683ab2e442708b9c82f700049878eb882e7119427f417181d63d4423b80eb1ea213f47a780011d7210ac74a92790eb6139c78380d50af61c8476f40eb80023ae46cd84650a0e05ec222843700023ae48888edf1e9e0e342738e95026a03ac0b88e1f01be461c7e38e590fea0f9c0d3913d0d6a1ba41d886f5015e05cc085417180023ae48888edf02e2099a0bdc0011d7211942838f4f1b3605ec28a88151c3e1f248e98e95026a00c40008eb909ce3f1c16582d90b861e320bdc17b00023ae46cd84371dbe3d3c1c684e70ae23a520bdc0011d7211942838f4f071a139c0bd91871cb21fd41f388151dbe02040d380b70dd2317c197846d02763cfa0b9ce95065e00c409a8f3f02e63d0412b85310da505ee0008eb908ca141c70f817b09bd06166cd843682f7366c0bb81891dbe145474a400180023d3a03fc42b0a090006000807e823b4ab42198f4680030004282842b0a0d02a61a781b680ff3a540008f0701aa139c935800d82c23b7a000c4e71e9e000476f80ed001a13f47a881a508920e3452a400d801a13fa02bc6df18be11b2028c023068602a2006c00d1d2a3d4c0008edf01da3d3c27381a5092601fc70f80df030a3d2c02b8051088a05ec08e82cc82f73d4c76f84931cb21fd40bd8316823b0e547de8083085e02a202bcf4f07ce15a2028c1a501da13943cc879b0e021da4375811d00ae014493f84071cb20ec41664185834a03b41c083e1089e13943cc879b0e021da413b811d1cb2014496282cc801b3d4c27f812900023b7c076817502161bec3cb86f10e0e3d3c273814d034a124c8b184b100fe0efc222844f07620ed470f8e591e96447c7a380df0d32158c29e40019e9e00047a391d31cb21fd4006818503aa3a5427f83df1e9611dc85c41d5801a00040ea8f46830b00340008f47030a3a540eac42f09fd06160068f531e9e474c72c80011e8e366c09480e90b1e387c95983c7079a0fc41f684ff0b460e4c19f83d6801b474c72c80011e8e3d3c27384fd08663d4474a81a908920e3429940018b0a3a540948f4f030a139c2db800d230e387c3e480011ea613f424a8f50801b3d3c2c28e95025216dc0c28387006a010c27387f5080e3b243bc877703f61bd43af880906a60d3414c851703aa0034791917303d6387c01287a48b6f0f7484683e71cb1163e0c5911925a916167a78185070e139c0c08e590fea06a41f39294830b0ec41db92b31c3d060607a912080ff1f240bc807f07721b6c04e416f9ea606ac0c0816f030a) (ReplayFast.packedGroup 6 0x18606284ef07ce1ea202bc0471ec2013c7b38389000a3af47748085009e039c7b3404f88ee009402780271cb9013e2158f69008e3d840278ee91eca0e1c0028ebd009a0d9c714404f88563da40028ebd034a3d9423b84eb01d5011e2178433008e001422d861d1ece00947b486c309d2201c0b1818506e21d1c1ad93590d19011e21984fe804b3c3c02b80051d7a3c3c0cf80eb00fe141c0028ebd1e1e067c0754005800a01840128db9008e141c05b4047800a009401ac50710310016085806101e602840128f0f009e00142fb81b9006a01fc74d40358e2e1bcc05080251e1e3ecc07d4005821601840798143004a3c3c6dc837d07320e541ce8f611ec63d947b58035008e035404092c3026e04c47ab80051d35013e24686790216018407980a1004a3c3c6dc80a7059e0b1c34b804f0d2a3cdc7b580c30206048c02282031ec63a6c1c280310b4d029e33c8681021603cc0128f0f1eae04dc3db8f410cae03cc0a180251e1e03940358f651cba38a403e80a68103083c1018080821702840128f0f033603ee93c8ee881e7028401292790b41036609c80d504f102860128f0f1eca13cc0508db9103202de05b935f01d502de21b91870e99028601291d080c3009478784f31ec9015e27684f11ed210ac7b340259b7210dc01280571d36461c8e987ab1dd100967b28fc71cba032c0128f671d3604d40188f65071a13bc030844505960cc47ab800104164782040c0d91ead015e0128061088a3d9c7b2838d09de3a6c02b85711dd1015e0128f671d3604d47b2838d09de018422280fb0f4a38a48e980571eca03440128f67026a00c41c684ef00c211147e38e5d00fa4ab47b082cb01424782030c0251ece4c3c74d8135006247248888ee91eca0e340798fc71cba02040d380cb07ce02dc37486d305960182079d30f1d3644447748267230e1eaa073c4ef1ec9009601284fd01ce444498787eb04cd039e23b80258812039c7b48db9004a114421480b281cf38a40e58e9b004a11540c5805d2636133406d83ec804b04fc09291111dd204fc6dc80f31d3610240f68025004f036c98d40259c52009c72e81a7004a4a8c1ee83e903dd00967148e5d018a1eac01286e90dce039c4be8f5724860ce411781e702b9039e37a80e70266042a030cf570402082c107820701423cdc7a08f6b1e5201847b04103872a1a5c34782cf0a260d14081400585a20012050cf57040e028479441cb9b7210da0d9c0d51ec903e603d934e81433d5c6dc82010416083c79b8f4101423daa06cc2cf1e6d028697d83410526044c7df406f84a614949cf406180de018419c8f5680df0b0c10c8db901f24682030c2211ece04ec170801f004e0bb48ee82511eca38a474d83b700c2058477440618daa455a014c35b005202249e64029a0fa089c330835b005218e421f839d0b3e17448ec83a70afe123c02f810101b20fc2014c061005201dc037907d0ba219841ad91d9014215fc11e8227091e006a050d3cd218a132a030c02900ee089c2e8866106b647647ff907d1f26072c265857f24ce090a014c2270ba219841ad91d920fa3e4c080927300c2092c01486cd099600847d4823924ce4adc1f6406186b61744080927320fa01841cb83ec80c30d6c2e881011f26077c33091d900be0284030838b0ba2040404481b2844f1744330835b23b2089c87e93cd06d635a4829422786b61d4c2158f930ba219848ec810106d6089c83e8381222a08e21c0d27321860fb21b5c06f022a1d647d44357876210f21a9c083083501a61cd83ab00d208742948679257d0d4627e931a869f104c21b87a2869b20344e5417f82fe1f7a19acfe50a390c8e6fb8de7033a382a182c36b0449075618281d515150c1626d840285cf0a840d78c6c8543130426d80ea851f0a348fc422d83ee090a104c22d075e11c20f6c28f0cca4c3c957852e82e71204283414f85620bfa02ec9d705e6053c4dd805d13aa117c4e0414f85e6270402e89d504121f747ce85790fca275c0a789d10b6a0fbc9b3861b0fda125c4e4414f93ae01744ea82090fba15e44e0873d13a619e47ce90ff137e0c7488181ed21ca053c0a2800480bb206425a801300ba46cc4e8405d93a6017485689cc80bb275c33482a1137e01744dd81d702e616ca150cc6f103108263f9820913a2272415089c305ea49da150c9d717ca135c3268647138a27341ab89d2841308244e690c709360a844e782e713a6122427f42e79392128c4e1849b0c9a275c93b862b05de0d241af918f0f424e82150c9c90946270c4eb927721da0a8210fc4890cea0c8c1738f8e841314844e98647139249d45f289c51ffe270a0a3c6770412104c32b906f028e087a024c04908e50c0e024847e85fb0124241411d80920472151c04905450aa602482a881ff012407f42fb8092162a17cc0490add08f6024823c85db01242c8406b809201aa015c04900550b9e024852a856b01241ec42af80924af2110c04904410a4602485fe850701242ad42598092155a0fec0490aa501ee02483a880c30124230405f809201ea027c04905f1012e7618eb309f63b02024c049009e0fb4025884b009e01243e0404b80c2017c0278049009607141f6825903f909de334858284b311dc20e404ba0ca0124025840c847f138c26c8c8683d719a43f891e483cb2b6456d855915a9)))) (q (q (q (ReplayFast.packedGroup 6 0x320c2618afc81f703ec8068c272052403460f8c13201a130c55b40fb81f640345e440fba01a03ec8d98c1f156e130c60940fb81ea403450e8c2d01fa2e1c55b815301f63e6c59d40fda01a304c637900d0d5e307c25e814e81f70a34356822906124dfa07ac013091603ce6428ae6813f027c28280ea81af0a8406b84b50032403455940d783122bfc253831921c21f743c58f9d05822a82046c29d220202b2024c0d705ee304a01fc303103200361948049050a0cc4140808d007e05240fe839d050e196c24380f5001a146a024c32900920234198850305d22b9c1408287270200fc1218413065a03cc8ef841901d6187422d845d26e61f3485a833f0c5e148c04740f3811a0cc4281824308260a04142828705223a4c1f9408d811a03ca07ac47d08f207f2046c2810662022407a808d057a141c15182a904c503d614080fb01ea03ce07983310c3d03ee0798331050212dc0b0876a81eb022415e40f3866210ac283808d01d60cc42158260811b05840798331011a103407a91df086610dc87c85970b3e16a42d5827509760a9c2b283d481eb0cc4194869a811b03cc1439187017a1f84010801f011a04740b687ba81e70cc4181850681e303c462184bd187103c626284bf18ad03a6132826281a703a406980f1087503a6195843b08ee1fac07492b3031903c686b8ff9055e0f4c0b082b281d318ac11240d3887619740698441002609f206bc2ff09c2134c55540cf81ae033c71840e7896a0062011c243158e039c1fc80232366316a073cac701ce008c13240e798ba090c009927b179a3164190831f01ca06ec0ea402384ce2b1c62e802302fa177c2da83cf1799008e49d893f044a0f7412185ef01ce4c4c17a8331004e039404482ff05ae31549fa81db0045039e07f850481cb039407384db09c22d0a073cb5309aa2d1a072ca7714da134c53540d989860172060d06b005102b650089f709b60172013c1c103860cc417c860c804718342a6864d0b7e139c2fa80010776126c1518fa521d2495427e81c10386073c0e98235046608c43f2834b04464bf47198e210e5e090409d848480331b141d8865f003206ac011801903561e72011d3150f7a132200cc0270956129400c848b18e500660af8013004e0ec432f90ad02c2006405787bd015a037c739872500e60f0c0118faf076a0d740188ecc803300648cf830702be004c01384a50cbe42b40608a6d15162b540f2809903ae38e48d68e14818319a425280c1169e2c8458885df051d030625280c118ee2e540dd8bd4818302640b080c100623802060c6690bbe0fd47f140198026009c252865f215a06245ed8b51003231e2013c0c102c202640138ef481830ec41098f1c80b30c9402c408f818217bc04740d185e219e487a8f8f0485032e074866e818b18b434840b789f60362034c069220102d611682bc809f013c1fe40a185560282054c1970255029e29b86e0814318ec293408b88f603f2042c48d091e017a024c2f10cf20122040caa5061a2c0a03fc62d06c501860b087ea80b30b1400240578abe16940a98bda80a3161c187831b17d5013e0278313061e2d82027cb2306362fc2026c6690e7e4d9a023c33f00a100961cf8024806305549d98bd8804f0d540ab815314d900961d98adc800b009c7b380e7004e00143528031004e3d9c0028ebd004a3a6c094846d0d061dfa018c0271ece0e347b24027800a3af40128e9b0252009c273804f1e1e06cc02380a9006201640238027009e3c3c0d984e7000a3af40128e9b025207c434d8f65037a1c5438d86e50dfa1da43e28445009a0b349f78e5d00020f9c97f82730815013627383b1080e0f741124031804e013c78781b309ce001475e80251d3604a40188043009a39747b280570da61c64045404d809a3d9402bc047004e013c78781b309ce001475e80251d3604a41c38f610152013c012842707b501360238027009e3c3c0d984e7000a3af40128e9b025200c4021804d2585011e023804f800a3af4027935b034a474c774404f80ba009c7b284fd029a139c0028ebd004a3a6c094803100861fac0c680df230e4acc96e8e5d076208bc06583df07ce3d8c1ca865b04b207ec0008ec9016a0e3c1358f6b042e3cda013cf65000a3af40138f0f033e13cc0754027804e3d940028ebd004a3a6c07481291cba4d6c06583e701d613cc2758f0f1ed2053498583511c52435c071807d25461ba437384270dea25f47b0810d24fa0e1c1db829922e60572026c025230e07c2023cf0f000a067c75e40259eca0134215804f1cba032c0128ee9000a3af40d180471ed2124c27583e7062e03ac182919f0ea1013e026842b1ed213ac0128ee90926001475e81a501da10bc7b08387076a056c0bc91871c5101367b384ef1ece0e340028ebd004a02147744025809e3da40128047028a0014275804d0d4a13fc56481c501b64d6a026c3671c52013c7b480f5000a3af42178f61070e01348908e5c809f10ac00286a5004a051402781c501b639742198f61100e38a40028ebd08563d9c0978060809f001475e802508563d9c09784331ec2060425986a51cba4acc0308e28808f001475e8445008e3d840278f67025e015c1b38e291eca034403f84e7030203c43d4407f804a051402b8047009e3d941b38e29000a3af47b3812f1ec211140e280db1cba) (ReplayFast.packedGroup 6 0x86401c415d8ff23a2208cc1191ca104e6195800500c3461c1838061030205aa030c061230e04e40b780170302139c7198e010d9238c209cc16f002e0604273833100c2010c0178177065e3b8477787c900023bcc09d820b08921e32030c437230e06046fb81771d59011e1738c83008e2bf200bc4fd08ee005c133832b00c1038e09c81b70a761c6a069c0e301b61f5200ec09f09fe0cc416b860d003a0bf402e856708ee034a097c12f0a422b6c580805d094e00349d782a3004e183416b8aef0a9a431c26b87e502861ecc2f791c307fe2bd2097c12f0a422c02097c521057d03d609780f502862a649dc8a6d15be117c53d40f581ea2b1c26e8ade81eb059c09785c115b60ec40ae91c30c8e4ebc2098adf15ae126c07a85e50d662b543f287e30aa21ecc16440f5804e03d20aec16715be2b6c334812f0c8e050c56f85e900ba05741b24167825e2aac17a8167054614120b3c16706624f4c2598e7e82cf059c19893d282cf050c2f691291f9e1f020aac30b0205025e879847b01d10096012805c8027004c03fcad909ae2bf2009c01300fe004c2da85e107ba11dc273844502aa059c55b8adf094601747bb8dd3030a1f943b887a7077a292c9eb85fd0c020d2404b854d04de083446785f3086e1ae20aac3dd09ce055433b817e82ab004c01e84d702ea055419b407f8c8a195c330803d031201fc26b8aaa80ff00f42da83fb09ae079403f4189956e2b7c57884a3066a4212009c3dd002505ce0c48477082619dc22c836d050605ca0c4c6771f1d05f6259821e82f3050c0be8c3d02f1061620f8313154905f60bc84dd028505e64078ad082872b140a1817901d5050e0a1847702fa2ae20a1c14321422a9a0a1c14301a22b043238ac5157619a45f287dd0af24d9c53c417d888a08920bcc4c1157505d6158817500ba05840188d4682eb16d402e81751532115c53d417580ba177c01e86470cd2129c9cb815d8fba15e47f040c581620e74062414f959612f456c40d389fa005c06987db27ea089208cce6509f6398a07dc201200503de222826681e3053c07983a081cb017408c8a0c81bf11d484340a7814e049205fc66106b6140415a8438814f017426d813081274df48ef87f6807b00f457c408786260172041cbd9051a2e5a039cad909462ac2038d0c724aa1f943b2853880db0a4c38940478986326200bc01700e6051402381c30921011e244842b002e037c21783d30862038c33c83bb008e01260a78de0808f029c29b80f7000a05744ee8b1d062603ea00bc04909fa005c217805d008e0f4c1dd806c808f005c024805d085e13f40238071017e1f0450f84d51441011e1ca804706ee0dcc31584c70d264b7c2f8808680e3131c1f64049802e0e8a016c0f109a1005e02a84fd0662005c016842f010500b61988305002f005c215807100a9005e195814526360d44217848700be024c2cd8bd70c1a08740248017005a0392049c14526360d44243805f091210bc19580930a9a08740ba8178805b026401682370466389c1da8e2282f3097c1dd815d166905d612f84650776057459b80fb1676191c0f5409386a20cac0be87670f22063c0024083854a0f4c04192d680eb13bc0754071a75e0b3427f8505090e44ac19882af00ea078418e80930449004e009807081d3004c0744059802601620b6c01303610096009802480a3004c028415f802608ea0adc0130589055e0098bbe82ab004c2e9415380260f42027c013009d053e0098746829b004c0d6414380262b0a09ac013150104ce0098afe8263004c520412f80262b72095c01317b904a60098b02824b004c532411d80262a8a08bc01315f504360098cac8217004c640410780260c92081c013152503f60098b9a81f7004c59c40818026020454a40f58026474425d40f3802612ea073cd5f1a46067467440d7893a4c82009c48b002500de2e084a9006d01fe2ef859d0bf9008e27084db004501c6038823f188e112c628407195ba0dd4581406d943a138417f403d81e600f40c48c6f15fe16d46378aa115fe01741898b010dde29fa01ec05d16020a6406b8ada807712cc9d7403984a2185200cc28d0c961f2a009c01900da071c121816101ce004c07a803d03ee00e401d867f0bea0c84357865d08260a54229817508b201fc7fd836f06da1af425c8bb70a5a01c486b87fe807300f400c806d035e071c006803881eb006403684c1003201b407a84cf153103d600c806d01ce00f407a830b000903d62678a8a80db03d400c803d00da03ec636800d09c600e461f40fb8542006207ac01901ea19a42ef803d01ce03f407d830b05422e4a07ec2a117a503ee07584db0ad647e2073c6af01b30ac4121403d8916206200cc019007a173c7ec8818807b006450680f5007a02b406c80e713d60c8493d881881cf15cc52b40d981ce00648d98a4301b20d32073c01914c500f66378819003303ec07380fd01f62f9c32e8c73003232642e4800d27ce2d6c08385db0c15006607e8c7317ce03ec00c8b5b020e00f42ee85e118ca32540fb8c4c803303f40b081f501d62f9c00c80fb07621abc19081170616090c1588ba4803306ac08180fb0032126c07e83b117ce19748868c730d0e2d6c14b8229061e064424c870a8207039c07d40fd81fa139c0068039057903f607d80fd080207d40b08eee81fb)) (q (ReplayFast.packedGroup 6 0x10dc0468e8880230684004400f9abe0664005c1611a8d00260b2800305b239540068329000a33a4100810f086e38f2001c331001209fc2ca8011000e00241288281045e0cc40b28773001a0ca400280210bf2000c6af8e0b1ca200bc03e806501360f7436f86f50e02147c0908e89088a002c78f800f2156150495d8343048d003e1ce81668017010c2de8f188007010c128822f000a049c38a87170dfa1c9c379851f0016332c6f38df50e52046c9708003001e0f740198e1703920b4c16d8039041e38e4231854508a6108422640399996401c3988469024638ca019c445040207cc803853506c20df41bc8e2e8043001c0048251004209b4003800904a20cc401086f71e3100869798011000e0024128822f001a059419880211c163b4c0769243205a046a010c02102823802010c12700171c5c4be87150dfa026c005811a8023001c0048251045e0cc40b28773001a3acc6fb80cd004206d438b897d0136491403e8ead25e6390a004c00704320044691804b00120cc4216400982ca00440198eb7040201141988eb3001237dc066802f0ee6001c10c800d065200140da93bb0e2e0df44be86f30072390c03e837f25a60fdc7604039a5e60ccc75682df1cde052401a40338662004475980091bee033469181650ee6001c0068329065a07248ee8299004206d438b871912fa1d14171820f1d8e01a403785431d823afc28483b725a6390a010c331085a03742ca4011800e00340b2833100660044029820f004208447e082db028200e401f92f303f2157477b403fa3ba19940e4867d081a039c0378543012100e6006805c804305940088201041e014c0198009000e00341988f3d1c2e3cec01086ed1caa049c03e871712fa4ab404e83571e7100860b280110402083c79e8d89000e086406e82890c06023a008c00700723eb414c803300120cc40b28773001a0b8c3a087450dfa1c640548011024e3f242fc92f31c01004619881650ee6001c01c8fad05320b8c3a48bbb00420cb419481e90066010c0048219001a06740288289017a00fc2fc83231cca00bc00886c680a30cc406180dd200602ac36340398066010c004833102ca1dcc0038219001a0ca4002803903a2110c14483330186032c028819d06461b1c0ae802f00d606fc055c11909f210ac733406b8ee61c6438d85bd259a19f42948e5e80a3049c38c8745029a0b8a01cc5c70066002419881650ee6003401c85f900a20b8c80187450e3206d40ce803f0231014619480050532056a01cc287000e0594979805105c60a6401c846e80a31d0437e80a91a8e023a019c009066205943b980070432357c019804b81ba0a2402585c7011d012e06e8bbb0073008405e40338662382c6af8007001a0594194832d1ca201f478c8033041e080478f8f01039247742a280691e260cf478840338662382c2fc8f191ca201f40218007001a0594194800501963a240198f1f00720e341c38f1b085e3c4201cc02f0da249b44be8299255a064c788403386623c647058e510bf200bc0068165065a15341c785bd1fa21b7c39b92d308561f1a004c0070072461c0198fc700120cc40b28773001a014472180c71d8246c41088eb70402012c801870f05323afc1ad80aa80970cc401f804a80a3001c004800d02ca00cc97a80390662103401f86bb02823bbc01c85f50662014414c8ef30b2602ac1d880e280a31aec8d8814104223b6c2c980fa8067038418a8bba80130cc40b28773000e3acc01c91870066394497a8ed3081a03b408d87050e9200247d68fc105320914780400982ca046c3818007065a0cc400492650e6e14a478881511e3100ce003803f0071002610782011e3e3c042ae8210800f001c194800505d6056a003c165065200140068007001200cc028829b08d602b2028c05101aa3cb2028d2f3015d00ce0048165000e04dc117800d06520014198806b08d600cc75a8e5300a206740638367036a1b74062406b80120594003822f001a02e2019c29b0159002616c8165000e04dc117800d065200143eb800900d6043c747400982ca1f5c003813704fe09ec1178329000a04f402f837d001205c43a587891aee4c3c16a80ef088a052c797843508da13dc7984009826e00cc14d82e30e861c7c0ec9133001249b406380cd1caa0d4c70b4007845e05941948005065a0cc46af8eff0536081c08482d505b20b7478080b1024644cc78d871f0276001a084c16506623acc0968eff040e0ca4002829b045e003417187410e861bf438f81d9001e03dc08f40c59ca6181c70a40b986520014198813701720a6c10382e30e821d0c37e871f03b2003c8bf815d023639ba05cceb51ca61c34747406b85360b8c3a186f30e3e01aa058ceff1e023a2414f83e5226502be75a81411db101ae0ec9133001e042474840519dfe3ad472980b91db100360588329066205840b591870d360014035800d08d6477c20687fb02aa0472006c0e1001a09bc0578f9300a102c6194833102c205ac006803880d70ca4198816102d6461c34d800d000a0cb4837930f081a025c3fd80390cae045415d919b01620314035405182da013c0af918d00a10596194832d066236ac0bd8165030e10dc2158181032a141c075417b865a0cc402e8f0b02f606840bf41819d763c2c807819725e63b820bfd2f31cb5059e0a482588073) (ReplayFast.packedGroup 6 0xbca000c01500160094430805d00322adc257801300060344000800d000e191c00e8be505461f9c00f80270356005c388854d15e23e94102803314ee44ac04c831b03ae44b40678e3303220b944014033804a004c00a800b003201740688007003a0a8c0138af1156e12bc2858647001a0e942e0803d154a176c7f78a8280270174005802500322adc25781850fba1e2c0098ad115be1a8c5524013801601740128019156e12bc42f801509ce1114009814302e6470c0ff80068033017400c800b004a00540198adf094e06143f2878302f23ffc57884b305de18ac1a487db232205f4580403380320054259805d004a002c8498adf15e2129c01b81850fca1e0c01983492322051c580403388ee42d4020843b0cca36c2012c015006a19a401280330936002c39987dd0af23f8a01ac521000d00ce00a809f0053005c27f4025802a00740018015004a007c2a6803b005216c4022803100a200fc00580d1000e19a43238001001a139c24d82a309a61acc10d805d008e0fac0e081c30fca1f8c067835f03b6151c86187710f661e7c0e681fb006a1c740b480c9155e29cc09d878d0e71009600a80d1001a135c0a14019802a12cc00e4015809a2b7c026801501d612f45688269056100560268015016a2bda00ac02501d6002c0268adf093e2a54068808121be00642088ad1081e2c043278015006615342a8907d15e10056075800b009a2b7c24f8a95002a034404090df0fba3e743f1879f0fca1ecc552801908222b4433f840f1602000c327804300ba15341e28589238900960268a95004a2a92019c7e30f3e1f943d9867f0286179c8e24025809a00940754019809a0344580866b01d6002c56f849f0a1a2a543538aa501020064019401581d6013456f84bd009a03ac0058adf093e016c58082f115a200542a6854f15e219543204015809a2b44075800b152a2b7c24f805b009a03ac005864f0bba16d406f8ab715be127c00a87e50f4e17f458086790f0601d423d81f502c234fc02f834f1de1017e209847b009a499c3fb8349231e2bc202dc0eb0016013454a80150fca1ecc2ee85b50c9e19ac3b6877b0aaa093c232846701be0d7c5688ab700e2104c33f809315e1013602682a115310136075800b00b6017425684c114f601340688ada80b7021c0054037894e3782012c00b156e00dc541400b8252016c04b81330cd23f8408e80250fde1d3c074867f00be04d43f690890516040c00584a080bf08ac09a405b825217ac09a403f800600c401f40598b82501a006c0f50019004e2fa8012803b0074006405381a60032028d3b90019009e013800c809f0cec006404b8b360032023c0890019011616b800c808709c4006403fa7a6003201ed313001900ee829800c807317d42bf40358ace0032018c5ef001900be2f6800c805b172c00640298b8e0032010c5f50aed007e306800c801f083c0074007800e00f2008c41700d9003e1c88110801b00441f1800d094e008400f800f17e61f743c58f9d05810086006802106260f8a010cbf3003f007c26d8010803f2bf40238011003e00ec15c401f95fa00440068073156201fc0a180470a422be432384d3210a2b2c3f287e3082611dc8e1867f02ea1ecc3cf84590a0e2bcc1af836d0bca4cfc1bd82fd00b215340f18aec801f004400690690d3e30b40078ca0802300445ec800d003e0ac40b08ad9147a0c4c0188d3506561ff200fcc83001a2e5c041864f061a2b642678c6d0a4209dc57c40118b5e320a007c0110052003c010801f1f26077415a872c804300a401080111f2641f41ad802d09660da421d848900c61b2a016c02d001f00840078011006a3ffc1d3802900423e4c83e821d0ba219840ee803f00ee15fc2f8815304ce058401780310072096c104824905f645ac3a640398c7218ec01c403f9f2607747ff907d06b6174435482fb0146040201ac0291f2641f410e835b0ba20d6406081dd006a123c3fb82fb082e028c07c403580be02940804029804200447c9907d043a0d6c2e883b1006a00a401f8681018201e4042805f028a040412b836702a6099c0188ecb1dca1f3c771403f806a41f47c9821d005215fc2f883a70042003c0a9802f02c200fa017c62f04920012007c00d005e003a01fc02123be00d483e8f93043a00a42bf85f100223ffc1d3866100f2017c0a982670292051405f8031084600e40508215029e03aa01ccd4708a500a601a802106b641f47c985d10ac20404014825702a6001201ac0110c264c7a019c7e321bd00be1d6830d06222c5a010cf931f2a013c0198f95005e008401a83c924e600e401485f107e100e601784b3005b004401640359f26077c1ad85d10cc20ab407c805b0526105c24e8104805f3e4c0ef80350e5a105c01740359f26077c089802f80f64242010c0210b5a42447ca835b20fa126c027802f1f2600ce15b8004805f199c2a6800d0b1a119434586a115f100867c981df00220d6c01083a700f6044c00f8368804318cc317801106b641f47c985d108e214fc01082b70cc61634259868b22dd00867ca804f0009007e259802c8023424c023400f820e0012006c1170216136c086400981fe03a2003c12f0265000e006805d0662001c10c80030012106c007800d0069003e00f80dd01764c82004c165066200440018329000a0034004800f065a))) (q (q (ReplayFast.packedGroup 4 0xc31c862f065e005c0e1832b08b20eac8618ddb1b56003c6f2400980021ff400491d1000d002600180010fa6001c283866505ba035a003c00301b216a42cf800704d20c0469d8243057a11141ee869307d6115469f80091a4e02dc1d880f30091001e000800d21ae001c31782690602342c0d4824319a6178c06d8182800f00347fc833121ae000400580070022058c1214011816a00e2005c00b001a000c008880722050046006800b065e0cc4025801f008a3fe486b800300220004881805502de014c04a8013005a03c2009c00308e200bc068857d056201a402783790055002e195800c801304fc8534007868e069435c400382c2001c002801d0012002c00980030002041c126825704ba095400c80f31f260f2c00a9187081a477c1938761003600847db82bc8037022c00d40158016005200ec007000a0024083803d00620af2004c00b0032002400591d08033002c00980030002461c20691df099100563fe80008027000c005854b0016477c006c7d30001002e1958005000f055c001800109b6001c39580fc800f0c64185812a80070394056828d01a2029c327830d000628fc13b8a428007039405680a7061a193c001828d0002056417987ed0eae1fa402c84db143a00fc2c040038002000c09884db0249000e05680e500ce) (ReplayFast.packedGroup 2 0x99a007c00b000239240d480b31d59001e003800300120cac002800d0016000421b8ead069e06a413380611c9100361959102800f002401480068017351c00580030012001c0fa863b0c7218bc3138001002e07040e1832f06561a7415d80571bb636ac011868508b2430c6f2400b8012001c13385e301ee)) (q (ReplayFast.packedGroup 1 0x10dc006400180120cac0018001000e06940d3800b1c8600148c38df702ee0ac41334007800e18cc312800f0c6a0024195832f0016000c7df867f0272) (ReplayFast.packedGroup 0 0x2c2002c00480030002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25680 : (runProg 6 (evenMask 217) (s25680,get4 s25680 0) p25680).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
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
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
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
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4049 := (m.poolC true [14, 21] [1] 0 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4065 := (m.poolC true [14, 28] [1] 0 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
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
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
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
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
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
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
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
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h47 h64 h78 h91 h95 h96 h104 h106 h109 h128
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u31 := (R u95 Z1553 95)
  have u93 := (R u96 (R u95 (R u91 Z1580 91) 95) 96)
  have u87 := (R u96 (R u95 (R u91 Z1584 91) 95) 96)
  have u79 := (R u96 (R u95 (R u91 Z1585 91) 95) 96)
  have u127 := (R u96 (R u95 (R u91 Z1586 91) 95) 96)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s25680 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3977 u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u4 Z978 4),(R (R Z4798 u78 78) u127 127),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2044,(R Z5662 u127 127),Z2044,Z2044⟩,⟨(R Z2883 u64 64),(R (R Z6778 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u1 Z186 1),Z4166,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u96 Z1223 96),(R (R Z4935 u79 79) u87 87),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2274,(R Z5833 u109 109),Z2274,Z2274⟩,⟨Z3052,Z7071,Z3052,Z3052⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4418 u93 93) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1471 u31 31),(R (R Z5055 u79 79) u127 127),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R (R Z2502 u104 104) u111 111),Z6154,(R (R Z2502 u104 104) u111 111),(R (R Z2502 u104 104) u111 111)⟩,⟨Z3425,(R (R Z7422 u64 64) u128 128),Z3425,Z3425⟩⟩,⟨⟨Z665,Z4673,Z665,Z665⟩,⟨(R u4 Z1825 4),(R Z5355 u109 109),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2718,Z6430,Z2718,Z2718⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4025 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1015 68),(R (R Z4851 u78 78) u109 109),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u106 Z2166 106),Z5693,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u57 Z2928 57),(R (R Z6838 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z258,(R Z4218 u87 87),Z258,Z258⟩,⟨Z1305,(R (R Z4976 u79 79) u93 93),Z1305,Z1305⟩,⟨Z2352,(R Z5859 u127 127),Z2352,Z2352⟩,⟨(R Z3103 u128 128),(R Z7159 u104 104),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R Z518 u27 27),Z4520,(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u96 Z1541 96),(R (R Z5107 u93 93) u109 109),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2585,(R (R Z6230 u64 64) u128 128),Z2585,Z2585⟩,⟨Z3491,(R (R Z7500 u64 64) u128 128),Z3491,Z3491⟩⟩,⟨⟨(R u47 Z714 47),Z4698,(R u47 Z714 47),(R u47 Z714 47)⟩,⟨Z1871,Z5400,Z1871,Z1871⟩,⟨(R u117 Z2744 117),(R Z6510 u104 104),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3763⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4054 u79 79) u87 87),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1100,(R (R Z4881 u78 78) u109 109),Z1100,Z1100⟩,⟨(R u106 Z2187 106),(R Z5726 u109 109),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u121 Z2944 121),Z6907,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R Z332 u79 79) u87 87),(R Z4281 u109 109),(R (R Z332 u79 79) u87 87),(R (R Z332 u79 79) u87 87)⟩,⟨Z1339,(R Z5009 u79 79),Z1339,Z1339⟩,⟨(R u47 Z2404 47),(R Z6006 u104 104),(R u47 Z2404 47),(R u47 Z2404 47)⟩,⟨(R Z3206 u128 128),(R (R (R Z7282 u64 64) u104 104) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u68 Z580 68),Z4594,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u65 Z1692 65),Z5141,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2645,Z6278,Z2645,Z2645⟩,⟨Z3581,(R (R Z7651 u64 64) u128 128),Z3581,Z3581⟩⟩,⟨⟨(R u96 Z803 96),(R (R (R Z4737 u78 78) u79 79) u93 93),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1948,(R (R Z5524 u93 93) u109 109),Z1948,Z1948⟩,⟨(R u53 Z2761 53),Z6634,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3827⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4119 u79 79) u127 127),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1124,(R Z4899 u78 78),Z1124,Z1124⟩,⟨(R Z2240 u111 111),Z5798,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u121 (R u106 Z2980 106) 121),(R (R Z7021 u64 64) u128 128),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4310 u127 127),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1394,(R Z5036 u79 79),Z1394,Z1394⟩,⟨(R u47 Z2420 47),(R Z6078 u104 104),(R u47 Z2420 47),(R u47 Z2420 47)⟩,⟨Z3376,(R (R Z7352 u64 64) u128 128),Z3376,Z3376⟩⟩,⟨⟨(R (R (R (R Z648 u78 78) u79 79) u93 93) u109 109),(R Z4633 u109 109),(R (R (R (R Z648 u78 78) u79 79) u93 93) u109 109),(R (R (R (R Z648 u78 78) u79 79) u93 93) u109 109)⟩,⟨Z1773,Z5188,Z1773,Z1773⟩,⟨Z2695,Z6350,Z2695,Z2695⟩,⟨Z3641,(R (R Z7747 u64 64) u128 128),Z3641,Z3641⟩⟩,⟨⟨Z901,(R Z4759 u78 78),Z901,Z901⟩,⟨(R u47 Z1982 47),(R Z5566 u93 93),(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u53 Z2809 53),(R (R Z6700 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z3985 u78 78),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u4 Z986 4),(R (R Z4822 u78 78) u93 93),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2053,(R Z5681 u109 109),Z2053,Z2053⟩,⟨(R Z2908 u104 104),Z6789,(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R u65 Z208 65),Z4177,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1231 u87 87),(R Z4943 u79 79),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨(R u106 Z2280 106),Z5838,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R Z3074 u64 64),(R (R Z7081 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z461,(R Z4482 u109 109),Z461,Z461⟩,⟨Z1505,(R (R Z5072 u87 87) u127 127),Z1505,Z1505⟩,⟨(R (R Z2506 u104 104) u128 128),Z6170,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,⟨Z3446,Z7434,Z3446,Z3446⟩⟩,⟨⟨Z669,Z4678,Z669,Z669⟩,⟨(R u4 Z1833 4),Z5364,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2729 53),(R (R Z6448 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4032 u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u53 Z1032 53),(R Z4855 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u106 Z2174 106),Z5698,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u121 Z2932 121),(R (R Z6847 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4238 u87 87),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1317,(R Z4993 u79 79),Z1317,Z1317⟩,⟨Z2362,(R Z5867 u127 127),Z2362,Z2362⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7173,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4526,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u96 (R u95 Z1634 95) 96),(R (R Z5114 u93 93) u127 127),(R u96 (R u95 Z1634 95) 96),(R u96 (R u95 Z1634 95) 96)⟩,⟨Z2602,Z6238,Z2602,Z2602⟩,⟨Z3505,(R (R Z7530 u64 64) u128 128),Z3505,Z3505⟩⟩,⟨⟨(R u47 Z723 47),(R Z4705 u127 127),(R u47 Z723 47),(R u47 Z723 47)⟩,⟨(R u117 Z1903 117),Z5404,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2749 117),(R (R Z6530 u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3780⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4066 u79 79) u93 93),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1107,(R Z4885 u78 78),Z1107,Z1107⟩,⟨(R u47 Z2196 47),(R (R Z5731 u109 109) u127 127),(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u57 Z2948 57),(R (R Z6931 u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z340 4),Z4288,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u95 (R u91 Z1372 91) 95),(R Z5022 u79 79),(R u95 (R u91 Z1372 91) 95),(R u95 (R u91 Z1372 91) 95)⟩,⟨(R u47 Z2408 47),(R (R Z6026 u64 64) u128 128),(R u47 Z2408 47),(R u47 Z2408 47)⟩,⟨(R (R Z3233 u31 31) u64 64),Z7295,(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨(R u68 Z587 68),Z4604,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1712,(R Z5165 u109 109),Z1712,Z1712⟩,⟨Z2661,Z6294,Z2661,Z2661⟩,⟨Z3586,Z7671,Z3586,Z3586⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4743 u78 78) u79 79) u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1959,(R (R Z5531 u93 93) u127 127),Z1959,Z1959⟩,⟨(R u117 Z2781 117),(R (R Z6652 u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3833⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4133 u93 93),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1128,(R Z4909 u79 79),Z1128,Z1128⟩,⟨Z2250,(R Z5816 u127 127),Z2250,Z2250⟩,⟨(R u57 Z3000 57),(R (R Z7036 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4389 u93 93) u109 109),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1420 u32 32),(R Z5040 u79 79),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u47 Z2455 47),(R (R Z6100 u64 64) u128 128),(R u47 Z2455 47),(R u47 Z2455 47)⟩,⟨Z3385,(R (R Z7361 u64 64) u128 128),Z3385,Z3385⟩⟩,⟨⟨Z653,(R Z4641 u109 109),Z653,Z653⟩,⟨Z1789,(R (R Z5207 u87 87) u127 127),Z1789,Z1789⟩,⟨Z2700,Z6370,Z2700,Z2700⟩,⟨Z3647,(R (R Z7765 u64 64) u128 128),Z3647,Z3647⟩⟩,⟨⟨Z913,(R Z4766 u78 78),Z913,Z913⟩,⟨(R u47 Z1995 47),(R Z5573 u93 93),(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u53 Z2820 53),Z6732,(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3994 u78 78) u93 93),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u68 Z999 68),(R (R Z4841 u78 78) u109 109),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u57 Z2095 57),(R Z5685 u109 109),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2914 57),(R Z6800 u104 104),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4185 u127 127),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u121 Z1270 121),(R Z4949 u79 79),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2293,Z5843,Z2293,Z2293⟩,⟨Z3092,(R (R Z7106 u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨(R u106 Z470 106),Z4493,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1509,(R Z5080 u109 109),Z1509,Z1509⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6182,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3456,(R (R Z7467 u64 64) u128 128),Z3456,Z3456⟩⟩,⟨⟨Z676,Z4683,Z676,Z676⟩,⟨(R u4 Z1838 4),(R Z5382 u109 109),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2736 53),Z6478,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3741⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4038 u78 78),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1077,(R (R Z4868 u78 78) u109 109),Z1077,Z1077⟩,⟨(R u106 Z2178 106),(R Z5717 u109 109),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u121 Z2936 121),(R (R (R Z6873 u64 64) u104 104) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z281,(R Z4257 u93 93),Z281,Z281⟩,⟨Z1325,(R Z4998 u79 79),Z1325,Z1325⟩,⟨(R Z2370 u42 42),Z5962,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3158,Z7192,Z3158,Z3158⟩⟩,⟨⟨(R u4 Z557 4),Z4532,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u96 (R u95 Z1640 95) 96),Z5131,(R u96 (R u95 Z1640 95) 96),(R u96 (R u95 Z1640 95) 96)⟩,⟨Z2610,Z6253,Z2610,Z2610⟩,⟨Z3533,(R (R Z7563 u64 64) u128 128),Z3533,Z3533⟩⟩,⟨⟨Z771,Z4721,Z771,Z771⟩,⟨Z1924,Z5408,Z1924,Z1924⟩,⟨Z2753,Z6550,Z2753,Z2753⟩,Z3786⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4094 u79 79),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1114,(R Z4889 u78 78),Z1114,Z1114⟩,⟨Z2219,(R Z5752 u127 127),Z2219,Z2219⟩,⟨(R u57 Z2955 57),(R (R Z6945 u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z347 4),Z4293,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u91 Z1377 91),(R (R Z5028 u79 79) u127 127),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u47 Z2412 47),Z6038,(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨Z3352,Z7303,Z3352,Z3352⟩⟩,⟨⟨Z599,Z4612,Z599,Z599⟩,⟨(R Z1736 u42 42),(R Z5169 u109 109),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2668,Z6310,Z2668,Z2668⟩,⟨Z3593,(R (R Z7681 u64 64) u128 128),Z3593,Z3593⟩⟩,⟨⟨Z875,(R (R Z4747 u78 78) u79 79),Z875,Z875⟩,⟨(R Z1971 u104 104),(R (R Z5558 u93 93) u127 127),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u117 Z2785 117),(R (R (R Z6670 u64 64) u104 104) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3858⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4154,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1186,(R Z4915 u79 79),Z1186,Z1186⟩,⟨(R Z2266 u42 42),(R Z5821 u109 109),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u57 Z3011 57),Z7053,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4398 u93 93),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u96 (R u91 Z1427 91) 96),(R (R Z5046 u79 79) u127 127),(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨(R u47 Z2461 47),Z6114,(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨Z3412,Z7388,Z3412,Z3412⟩⟩,⟨⟨Z657,Z4649,Z657,Z657⟩,⟨Z1808,(R (R Z5332 u93 93) u109 109),Z1808,Z1808⟩,⟨Z2706,Z6386,Z2706,Z2706⟩,⟨Z3675,(R (R Z7817 u64 64) u128 128),Z3675,Z3675⟩⟩,⟨⟨Z917,(R (R (R Z4783 u78 78) u87 87) u127 127),Z917,Z917⟩,⟨(R (R Z2027 u104 104) u111 111),(R Z5582 u93 93),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u117 Z2844 117),(R Z6742 u104 104),(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4016 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1008 68),(R Z4846 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u121 Z2123 121),Z5689,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2920 57),Z6821,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z248,(R (R Z4197 u87 87) u93 93),Z248,Z248⟩,⟨Z1288,(R (R (R Z4971 u79 79) u93 93) u109 109),Z1288,Z1288⟩,⟨Z2320,(R Z5849 u127 127),Z2320,Z2320⟩,⟨(R Z3099 u128 128),Z7133,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z493,Z4501,Z493,Z493⟩,⟨Z1519,Z5086,Z1519,Z1519⟩,⟨Z2576,(R Z6210 u104 104),Z2576,Z2576⟩,⟨Z3471,(R (R (R Z7478 u64 64) u104 104) u128 128),Z3471,Z3471⟩⟩,⟨⟨Z707,(R Z4690 u127 127),Z707,Z707⟩,⟨(R u68 Z1859 68),(R Z5394 u109 109),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2740 117),(R (R Z6491 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3753⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4045 u78 78) u127 127),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1092,(R (R Z4877 u78 78) u109 109),Z1092,Z1092⟩,⟨(R u106 Z2183 106),Z5721,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u121 Z2940 121),(R (R Z6883 u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z306,Z4270,Z306,Z306⟩,⟨Z1335,(R Z5003 u79 79),Z1335,Z1335⟩,⟨(R u106 Z2391 106),Z5978,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R Z3182 u64 64),(R (R Z7237 u64 64) u128 128),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u4 Z564 4),Z4546,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 Z1649 96),Z5136,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2634,(R Z6270 u104 104),Z2634,Z2634⟩,⟨Z3563,(R (R Z7611 u64 64) u128 128),Z3563,Z3563⟩⟩,⟨⟨(R Z781 u32 32),(R Z4730 u127 127),(R Z781 u32 32),(R Z781 u32 32)⟩,⟨Z1939,Z5413,Z1939,Z1939⟩,⟨(R u53 Z2757 53),(R (R Z6568 u64 64) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3806⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4103 u79 79),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1120,(R Z4894 u78 78),Z1120,Z1120⟩,⟨(R Z2236 u111 111),(R Z5793 u109 109),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u121 Z2976 121),(R (R Z6981 u64 64) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u68 Z361 68),Z4301,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u95 (R u91 Z1384 91) 95),(R (R Z5032 u79 79) u109 109),(R u95 (R u91 Z1384 91) 95),(R u95 (R u91 Z1384 91) 95)⟩,⟨(R u47 Z2416 47),Z6050,(R u47 Z2416 47),(R u47 Z2416 47)⟩,⟨Z3359,(R (R Z7319 u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨Z615,(R Z4622 u109 109),Z615,Z615⟩,⟨Z1750,Z5176,Z1750,Z1750⟩,⟨Z2677,Z6334,Z2677,Z2677⟩,⟨Z3613,(R (R Z7711 u64 64) u128 128),Z3613,Z3613⟩⟩,⟨⟨Z885,(R Z4752 u78 78),Z885,Z885⟩,⟨Z1975,(R (R Z5562 u93 93) u109 109),Z1975,Z1975⟩,⟨(R u117 Z2789 117),(R (R Z6686 u64 64) u128 128),(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3866⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4161,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1208 u32 32),(R (R Z4926 u79 79) u87 87),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u106 Z2270 106),(R Z5825 u109 109),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7064,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4409 u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 Z1438 96),(R Z5051 u79 79),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2469,Z6130,Z2469,Z2469⟩,⟨Z3418,Z7399,Z3418,Z3418⟩⟩,⟨⟨Z661,Z4658,Z661,Z661⟩,⟨Z1816,(R Z5338 u93 93),Z1816,Z1816⟩,⟨Z2714,Z6402,Z2714,Z2714⟩,⟨Z3691,(R (R (R Z7839 u64 64) u104 104) u128 128),Z3691,Z3691⟩⟩,⟨⟨(R Z966 u87 87),(R Z4792 u78 78),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z2032,Z5654,Z2032,Z2032⟩,⟨Z2869,Z6764,Z2869,Z2869⟩,Z3950⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3978 u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u4 Z980 4),(R (R Z4815 u78 78) u93 93),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2046,(R Z5672 u109 109),Z2046,Z2046⟩,⟨Z2898,Z6781,Z2898,Z2898⟩⟩,⟨⟨(R u65 Z202 65),Z4169,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1224,(R (R (R Z4936 u79 79) u87 87) u127 127),Z1224,Z1224⟩,⟨Z2275,(R (R Z5834 u109 109) u127 127),Z2275,Z2275⟩,⟨Z3066,Z7072,Z3066,Z3066⟩⟩,⟨⟨(R u65 Z431 65),Z4470,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1472,(R (R Z5056 u79 79) u127 127),Z1472,Z1472⟩,⟨(R (R Z2503 u111 111) u128 128),Z6162,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,⟨Z3427,(R Z7428 u104 104),Z3427,Z3427⟩⟩,⟨⟨Z666,Z4674,Z666,Z666⟩,⟨(R u4 Z1827 4),Z5356,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2721 53),Z6434,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4026 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1016 68),(R Z4852 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u106 Z2169 106),Z5694,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u57 Z2929 57),Z6840,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z264,(R (R Z4222 u87 87) u109 109),Z264,Z264⟩,⟨Z1309,(R (R Z4977 u79 79) u93 93),Z1309,Z1309⟩,⟨Z2356,(R Z5861 u127 127),Z2356,Z2356⟩,⟨(R Z3104 u128 128),(R (R (R Z7162 u64 64) u104 104) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u91 Z535 91),(R Z4521 u109 109),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1544,(R Z5111 u93 93),Z1544,Z1544⟩,⟨Z2598,(R (R Z6232 u64 64) u128 128),Z2598,Z2598⟩,⟨Z3493,(R (R Z7511 u64 64) u128 128),Z3493,Z3493⟩⟩,⟨⟨Z716,Z4699,Z716,Z716⟩,⟨(R u53 Z1874 53),Z5401,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2745 117),Z6514,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3775⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4057 u79 79),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1101,(R (R (R Z4882 u78 78) u109 109) u127 127),Z1101,Z1101⟩,⟨(R u106 Z2188 106),(R Z5728 u109 109),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u121 Z2945 121),(R (R Z6916 u64 64) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z334,(R Z4282 u109 109),Z334,Z334⟩,⟨Z1340,(R Z5010 u79 79),Z1340,Z1340⟩,⟨(R u47 Z2405 47),Z6010,(R u47 Z2405 47),(R u47 Z2405 47)⟩,⟨(R Z3207 u128 128),(R (R Z7286 u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u68 Z581 68),Z4596,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u65 Z1698 65),(R Z5157 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2646,Z6286,Z2646,Z2646⟩,⟨Z3582,(R Z7661 u104 104),Z3582,Z3582⟩⟩,⟨⟨(R u96 Z804 96),(R (R Z4739 u78 78) u79 79),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1949,(R Z5525 u93 93),Z1949,Z1949⟩,⟨(R u53 Z2762 53),Z6638,(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3828⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4122 u87 87),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1125,(R (R Z4900 u78 78) u127 127),Z1125,Z1125⟩,⟨(R Z2241 u111 111),Z5800,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u121 Z2981 121),(R (R (R Z7026 u64 64) u104 104) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4373 u93 93),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R (R Z1415 u27 27) u32 32),(R Z5037 u79 79),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R u47 Z2421 47),Z6082,(R u47 Z2421 47),(R u47 Z2421 47)⟩,⟨Z3380,(R Z7356 u104 104),Z3380,Z3380⟩⟩,⟨⟨(R (R (R (R Z649 u78 78) u79 79) u93 93) u109 109),(R Z4634 u109 109),(R (R (R (R Z649 u78 78) u79 79) u93 93) u109 109),(R (R (R (R Z649 u78 78) u79 79) u93 93) u109 109)⟩,⟨Z1782,(R Z5189 u127 127),Z1782,Z1782⟩,⟨Z2696,Z6354,Z2696,Z2696⟩,⟨Z3642,(R (R Z7753 u64 64) u128 128),Z3642,Z3642⟩⟩,⟨⟨Z903,(R Z4761 u78 78),Z903,Z903⟩,⟨Z1984,(R Z5568 u93 93),Z1984,Z1984⟩,⟨(R u53 Z2810 53),(R (R Z6710 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3986 u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z987 4),(R (R Z4824 u78 78) u93 93),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2055,(R Z5682 u109 109),Z2055,Z2055⟩,⟨(R (R Z2909 u104 104) u128 128),(R (R Z6792 u64 64) u128 128),(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨(R u65 Z212 65),Z4178,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1235,(R (R Z4944 u79 79) u109 109),Z1235,Z1235⟩,⟨(R u106 Z2281 106),Z5839,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3086,Z7085,Z3086,Z3086⟩⟩,⟨⟨(R Z462 u42 42),Z4486,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1506,(R Z5074 u93 93),Z1506,Z1506⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6172,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3451,(R (R Z7443 u64 64) u128 128),Z3451,Z3451⟩⟩,⟨⟨Z670,Z4679,Z670,Z670⟩,⟨(R u4 Z1834 4),(R Z5365 u109 109),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2731 53),Z6450,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4033 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u53 Z1038 53),(R Z4856 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u106 Z2175 106),Z5699,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u121 Z2933 121),Z6859,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z277,(R Z4242 u87 87),Z277,Z277⟩,⟨Z1319,(R (R Z4994 u79 79) u109 109),Z1319,Z1319⟩,⟨Z2363,(R Z5870 u127 127),Z2363,Z2363⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7178,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4528,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u96 (R u95 Z1635 95) 96),Z5127,(R u96 (R u95 Z1635 95) 96),(R u96 (R u95 Z1635 95) 96)⟩,⟨Z2607,Z6242,Z2607,Z2607⟩,⟨Z3527,(R (R Z7545 u64 64) u128 128),Z3527,Z3527⟩⟩,⟨⟨Z758,Z4713,Z758,Z758⟩,⟨(R u117 Z1907 117),Z5405,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2750 117),(R (R Z6532 u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3782⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4080 u79 79),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1108,(R Z4886 u78 78),Z1108,Z1108⟩,⟨Z2197,Z5734,Z2197,Z2197⟩,⟨(R u57 Z2950 57),Z6934,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u4 Z341 4),Z4289,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u95 (R u91 Z1373 91) 95),(R Z5025 u79 79),(R u95 (R u91 Z1373 91) 95),(R u95 (R u91 Z1373 91) 95)⟩,⟨(R u47 Z2409 47),(R (R Z6028 u64 64) u128 128),(R u47 Z2409 47),(R u47 Z2409 47)⟩,⟨Z3331,Z7297,Z3331,Z3331⟩⟩,⟨⟨(R u68 Z589 68),Z4606,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1724,(R Z5166 u109 109),Z1724,Z1724⟩,⟨Z2665,Z6298,Z2665,Z2665⟩,⟨Z3587,(R (R Z7672 u64 64) u128 128),Z3587,Z3587⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4744 u78 78) u79 79),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1968,(R Z5533 u93 93),Z1968,Z1968⟩,⟨(R u117 Z2782 117),(R Z6654 u104 104),(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3837⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4134 u93 93),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1135,(R Z4912 u79 79),Z1135,Z1135⟩,⟨(R Z2263 u42 42),(R Z5817 u109 109),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u57 Z3001 57),Z7038,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4390 u93 93) u109 109),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u96 (R u91 Z1421 91) 96),(R (R Z5041 u79 79) u127 127),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨(R u47 Z2456 47),Z6102,(R u47 Z2456 47),(R u47 Z2456 47)⟩,⟨Z3386,Z7373,Z3386,Z3386⟩⟩,⟨⟨Z654,(R Z4642 u109 109),Z654,Z654⟩,⟨Z1790,(R Z5295 u87 87),Z1790,Z1790⟩,⟨Z2703,Z6374,Z2703,Z2703⟩,⟨Z3651,(R (R Z7768 u64 64) u128 128),Z3651,Z3651⟩⟩,⟨⟨Z914,(R (R Z4767 u78 78) u127 127),Z914,Z914⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z5575 u93 93),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u53 Z2821 53),Z6733,(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4001 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1002 68),(R Z4842 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R (R Z5686 u109 109) u127 127),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z2916 57),Z6802,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4186 u127 127),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u121 Z1271 121),(R Z4950 u79 79),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u47 Z2299 47),Z5844,(R u47 Z2299 47),(R u47 Z2299 47)⟩,⟨Z3093,Z7114,Z3093,Z3093⟩⟩,⟨⟨(R u106 Z476 106),Z4494,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1510,Z5081,Z1510,Z1510⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6190,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3458,(R (R Z7473 u64 64) u128 128),Z3458,Z3458⟩⟩,⟨⟨Z677,Z4685,Z677,Z677⟩,⟨(R u68 Z1848 68),(R Z5390 u109 109),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2737 117),Z6486,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3742⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4039 u78 78),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1087,(R Z4869 u78 78),Z1087,Z1087⟩,⟨(R u106 Z2180 106),Z5718,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u121 Z2937 121),(R (R Z6877 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z301,(R Z4258 u93 93),Z301,Z301⟩,⟨Z1326,(R Z4999 u79 79),Z1326,Z1326⟩,⟨(R u106 Z2385 106),Z5966,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R Z3179 u64 64),(R (R Z7201 u64 64) u128 128),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u4 Z560 4),Z4533,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 Z1643 96),Z5133,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2611,Z6254,Z2611,Z2611⟩,⟨Z3534,(R (R Z7577 u64 64) u128 128),Z3534,Z3534⟩⟩,⟨⟨Z773,Z4722,Z773,Z773⟩,⟨Z1931,Z5409,Z1931,Z1931⟩,⟨(R u53 Z2754 53),Z6554,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3789⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4095 u79 79),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1115,(R Z4890 u78 78),Z1115,Z1115⟩,⟨Z2223,(R Z5789 u109 109),Z2223,Z2223⟩,⟨(R u121 Z2973 121),(R (R Z6958 u64 64) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u4 Z351 4),Z4296,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u95 (R u91 Z1378 91) 95),(R (R Z5029 u79 79) u109 109),(R u95 (R u91 Z1378 91) 95),(R u95 (R u91 Z1378 91) 95)⟩,⟨(R u47 Z2413 47),Z6040,(R u47 Z2413 47),(R u47 Z2413 47)⟩,⟨Z3353,(R (R Z7306 u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨Z602,Z4614,Z602,Z602⟩,⟨(R Z1738 u42 42),(R (R Z5171 u109 109) u127 127),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2670,Z6322,Z2670,Z2670⟩,⟨Z3594,(R (R Z7684 u64 64) u128 128),Z3594,Z3594⟩⟩,⟨⟨Z877,(R (R Z4748 u78 78) u79 79),Z877,Z877⟩,⟨(R Z1972 u104 104),(R (R Z5559 u93 93) u109 109),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u117 Z2786 117),(R (R (R Z6672 u64 64) u104 104) u128 128),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3859⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4157 u109 109),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1189,(R Z4916 u79 79),Z1189,Z1189⟩,⟨Z2267,(R (R Z5822 u109 109) u127 127),Z2267,Z2267⟩,⟨(R u57 Z3013 57),Z7056,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4400 u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 Z1433 96),(R Z5047 u79 79),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u47 Z2463 47),Z6118,(R u47 Z2463 47),(R u47 Z2463 47)⟩,⟨Z3413,(R (R Z7391 u64 64) u128 128),Z3413,Z3413⟩⟩,⟨⟨Z658,Z4650,Z658,Z658⟩,⟨Z1813,(R Z5333 u93 93),Z1813,Z1813⟩,⟨Z2709,Z6394,Z2709,Z2709⟩,⟨Z3677,(R (R (R Z7822 u64 64) u104 104) u128 128),Z3677,Z3677⟩⟩,⟨⟨(R Z941 u27 27),(R (R Z4785 u78 78) u93 93),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R (R Z2028 u104 104) u111 111),(R (R Z5583 u93 93) u127 127),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R (R Z2857 u87 87) u127 127),Z6744,(R (R Z2857 u87 87) u127 127),(R (R Z2857 u87 87) u127 127)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4017 u78 78) u109 109),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1010 68),(R Z4847 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u121 Z2125 121),Z5690,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2922 57),(R Z6823 u104 104),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z249,(R (R Z4198 u87 87) u93 93),Z249,Z249⟩,⟨Z1299,(R (R Z4972 u79 79) u93 93),Z1299,Z1299⟩,⟨Z2348,(R Z5851 u127 127),Z2348,Z2348⟩,⟨(R Z3100 u128 128),(R (R Z7136 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R Z514 u27 27),Z4502,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1520,(R Z5087 u127 127),Z1520,Z1520⟩,⟨Z2581,Z6214,Z2581,Z2581⟩,⟨Z3472,(R (R Z7482 u64 64) u128 128),Z3472,Z3472⟩⟩,⟨⟨(R u47 Z709 47),(R Z4692 u127 127),(R u47 Z709 47),(R u47 Z709 47)⟩,⟨(R u68 Z1860 68),(R Z5395 u109 109),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2741 117),(R (R Z6492 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3754⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4046 u78 78) u127 127),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1093,(R (R Z4878 u78 78) u109 109),Z1093,Z1093⟩,⟨(R u106 Z2184 106),Z5723,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u121 Z2941 121),Z6891,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z311,Z4272,Z311,Z311⟩,⟨Z1336,(R (R Z5004 u79 79) u109 109),Z1336,Z1336⟩,⟨(R (R Z2398 u78 78) u109 109),Z5986,(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨Z3183,(R (R Z7247 u64 64) u128 128),Z3183,Z3183⟩⟩,⟨⟨(R u4 Z566 4),(R Z4589 u109 109),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z5137 u127 127),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2635,(R Z6272 u104 104),Z2635,Z2635⟩,⟨Z3566,(R (R (R Z7622 u64 64) u104 104) u128 128),Z3566,Z3566⟩⟩,⟨⟨(R Z782 u32 32),(R (R Z4733 u78 78) u79 79),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1942,(R Z5414 u127 127),Z1942,Z1942⟩,⟨(R u53 Z2758 53),(R (R Z6626 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3809⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4109 u79 79),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1121,(R Z4895 u78 78),Z1121,Z1121⟩,⟨(R Z2237 u111 111),(R Z5794 u109 109),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u121 Z2977 121),(R (R Z6991 u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u68 Z365 68),Z4302,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u95 (R u91 Z1385 91) 95),(R (R Z5033 u79 79) u109 109),(R u95 (R u91 Z1385 91) 95),(R u95 (R u91 Z1385 91) 95)⟩,⟨(R u47 Z2417 47),Z6054,(R u47 Z2417 47),(R u47 Z2417 47)⟩,⟨Z3372,(R (R Z7331 u64 64) u128 128),Z3372,Z3372⟩⟩,⟨⟨Z621,(R Z4625 u109 109),Z621,Z621⟩,⟨(R u106 Z1755 106),(R Z5177 u127 127),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2681,Z6342,Z2681,Z2681⟩,⟨Z3620,(R (R (R Z7722 u64 64) u104 104) u128 128),Z3620,Z3620⟩⟩,⟨⟨Z888,(R (R Z4754 u78 78) u93 93),Z888,Z888⟩,⟨(R Z1976 u104 104),(R (R Z5563 u93 93) u109 109),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2806,(R (R Z6688 u64 64) u128 128),Z2806,Z2806⟩,Z3868⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4162,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u96 Z1219 96),(R (R (R Z4929 u79 79) u87 87) u109 109),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u106 Z2271 106),(R (R Z5827 u109 109) u127 127),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u121 Z3039 121),(R (R Z7067 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4410 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 Z1439 96),(R Z5052 u79 79),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2472,Z6142,Z2472,Z2472⟩,⟨Z3420,Z7400,Z3420,Z3420⟩⟩,⟨⟨Z662,Z4660,Z662,Z662⟩,⟨Z1817,(R (R Z5339 u93 93) u127 127),Z1817,Z1817⟩,⟨Z2715,Z6410,Z2715,Z2715⟩,⟨Z3692,(R (R (R Z7842 u64 64) u104 104) u128 128),Z3692,Z3692⟩⟩,⟨⟨Z970,(R Z4793 u78 78),Z970,Z970⟩,⟨Z2033,(R Z5655 u109 109),Z2033,Z2033⟩,⟨Z2878,Z6769,Z2878,Z2878⟩,Z3954⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z3982 u78 78) u87 87),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u4 Z982 4),(R (R (R Z4818 u78 78) u93 93) u109 109),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2047,(R Z5679 u127 127),Z2047,Z2047⟩,⟨(R (R Z2906 u104 104) u128 128),Z6783,(R (R Z2906 u104 104) u128 128),(R (R Z2906 u104 104) u128 128)⟩⟩,⟨⟨(R u65 Z206 65),Z4170,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u96 Z1226 96),(R (R Z4938 u79 79) u93 93),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2278,(R (R Z5836 u109 109) u127 127),Z2278,Z2278⟩,⟨Z3072,(R Z7076 u104 104),Z3072,Z3072⟩⟩,⟨⟨Z436,Z4478,Z436,Z436⟩,⟨(R Z1473 u31 31),(R Z5064 u87 87),(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨(R (R (R Z2504 u104 104) u111 111) u128 128),(R (R Z6166 u64 64) u128 128),(R (R (R Z2504 u104 104) u111 111) u128 128),(R (R (R Z2504 u104 104) u111 111) u128 128)⟩,⟨Z3428,Z7430,Z3428,Z3428⟩⟩,⟨⟨Z667,Z4676,Z667,Z667⟩,⟨(R u4 Z1828 4),Z5358,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2724 53),Z6442,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4028 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1023,(R Z4853 u78 78),Z1023,Z1023⟩,⟨(R u106 Z2171 106),Z5695,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u121 Z2930 121),(R Z6842 u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z270,(R Z4230 u87 87),Z270,Z270⟩,⟨Z1310,(R (R (R Z4978 u79 79) u93 93) u127 127),Z1310,Z1310⟩,⟨Z2357,(R Z5862 u127 127),Z2357,Z2357⟩,⟨Z3105,(R (R Z7169 u64 64) u128 128),Z3105,Z3105⟩⟩,⟨⟨(R Z541 u79 79),(R Z4522 u109 109),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R (R Z1551 u78 78) u93 93),(R Z5112 u93 93),(R (R Z1551 u78 78) u93 93),(R (R Z1551 u78 78) u93 93)⟩,⟨Z2599,Z6234,Z2599,Z2599⟩,⟨Z3495,(R (R Z7521 u64 64) u128 128),Z3495,Z3495⟩⟩,⟨⟨(R u47 Z718 47),Z4701,(R u47 Z718 47),(R u47 Z718 47)⟩,⟨(R u53 Z1879 53),(R Z5402 u127 127),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2747 117),Z6518,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3776⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4058 u79 79),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1102,(R Z4883 u78 78),Z1102,Z1102⟩,⟨Z2189,(R Z5729 u109 109),Z2189,Z2189⟩,⟨Z2946,Z6917,Z2946,Z2946⟩⟩,⟨⟨(R u4 Z335 4),(R Z4284 u109 109),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u95 (R u91 Z1368 91) 95),(R (R Z5011 u79 79) u127 127),(R u95 (R u91 Z1368 91) 95),(R u95 (R u91 Z1368 91) 95)⟩,⟨(R u47 Z2406 47),Z6014,(R u47 Z2406 47),(R u47 Z2406 47)⟩,⟨(R Z3208 u128 128),(R (R Z7289 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u68 Z583 68),Z4600,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u65 Z1700 65),Z5161,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2649,(R (R Z6290 u64 64) u128 128),Z2649,Z2649⟩,⟨Z3583,Z7663,Z3583,Z3583⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R Z4740 u78 78) u79 79),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1950,(R Z5526 u93 93),Z1950,Z1950⟩,⟨(R u53 Z2763 53),Z6646,(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3829⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4125,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1126,(R (R Z4903 u78 78) u127 127),Z1126,Z1126⟩,⟨Z2242,(R Z5801 u127 127),Z2242,Z2242⟩,⟨(R u121 (R u106 Z2982 106) 121),(R (R Z7030 u64 64) u128 128),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R Z384 u104 104),(R Z4374 u93 93),(R Z384 u104 104),(R Z384 u104 104)⟩,⟨(R Z1418 u27 27),(R Z5038 u79 79),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R u47 Z2423 47),Z6094,(R u47 Z2423 47),(R u47 Z2423 47)⟩,⟨Z3382,Z7357,Z3382,Z3382⟩⟩,⟨⟨(R (R (R Z650 u78 78) u93 93) u109 109),(R Z4637 u109 109),(R (R (R Z650 u78 78) u93 93) u109 109),(R (R (R Z650 u78 78) u93 93) u109 109)⟩,⟨Z1787,Z5190,Z1787,Z1787⟩,⟨Z2697,Z6358,Z2697,Z2697⟩,⟨Z3644,(R (R (R Z7758 u64 64) u104 104) u128 128),Z3644,Z3644⟩⟩,⟨⟨Z908,(R Z4762 u78 78),Z908,Z908⟩,⟨(R u47 Z1985 47),(R Z5569 u93 93),(R u47 Z1985 47),(R u47 Z1985 47)⟩,⟨(R u53 Z2817 53),(R (R Z6712 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3988 u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z989 4),(R (R (R Z4825 u78 78) u93 93) u127 127),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2056,(R Z5683 u109 109),Z2056,Z2056⟩,⟨(R (R Z2910 u104 104) u128 128),Z6796,(R (R Z2910 u104 104) u128 128),(R (R Z2910 u104 104) u128 128)⟩⟩,⟨⟨(R u65 Z213 65),Z4181,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u57 Z1242 57),(R Z4945 u79 79),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 Z2282 106),Z5840,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3087,Z7093,Z3087,Z3087⟩⟩,⟨⟨(R Z464 u42 42),Z4489,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1507,Z5077,Z1507,Z1507⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6174,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3454,Z7449,Z3454,Z3454⟩⟩,⟨⟨Z671,Z4681,Z671,Z671⟩,⟨(R u4 Z1836 4),Z5366,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2732 53),Z6466,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3737⟩⟩,⟨⟨⟨Z35,(R Z4034 u78 78),Z35,Z35⟩,⟨(R u117 Z1059 117),(R Z4857 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u106 Z2176 106),(R Z5704 u127 127),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z2934 121),(R (R Z6862 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4246 u87 87),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1320,(R Z4995 u79 79),Z1320,Z1320⟩,⟨Z2364,(R Z5871 u127 127),Z2364,Z2364⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7187 u64 64) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4529,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 (R u95 Z1637 95) 96),Z5129,(R u96 (R u95 Z1637 95) 96),(R u96 (R u95 Z1637 95) 96)⟩,⟨Z2608,Z6246,Z2608,Z2608⟩,⟨Z3530,(R (R (R Z7556 u64 64) u104 104) u128 128),Z3530,Z3530⟩⟩,⟨⟨Z762,Z4714,Z762,Z762⟩,⟨(R u117 Z1909 117),Z5406,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2751 117),Z6542,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3783⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4092 u79 79) u109 109),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1110,(R Z4887 u78 78),Z1110,Z1110⟩,⟨Z2198,(R Z5737 u127 127),Z2198,Z2198⟩,⟨(R u57 Z2951 57),Z6936,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z345 4),Z4290,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u95 (R u91 Z1374 91) 95),(R Z5026 u79 79),(R u95 (R u91 Z1374 91) 95),(R u95 (R u91 Z1374 91) 95)⟩,⟨(R u47 Z2410 47),Z6030,(R u47 Z2410 47),(R u47 Z2410 47)⟩,⟨Z3341,Z7299,Z3341,Z3341⟩⟩,⟨⟨(R u68 Z590 68),Z4609,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1734 u42 42),(R Z5167 u109 109),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2666,Z6302,Z2666,Z2666⟩,⟨Z3589,(R Z7674 u104 104),Z3589,Z3589⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4745 u78 78) u79 79),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1969,(R (R Z5551 u93 93) u109 109),Z1969,Z1969⟩,⟨(R u117 Z2783 117),(R Z6658 u104 104),(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3839⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4141,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1151 u31 31),(R (R Z4913 u79 79) u109 109),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R Z2264 u42 42),(R Z5819 u109 109),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u57 Z3002 57),Z7042,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4393 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1424 91),(R Z5043 u79 79),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u47 Z2458 47),Z6106,(R u47 Z2458 47),(R u47 Z2458 47)⟩,⟨Z3388,(R Z7384 u104 104),Z3388,Z3388⟩⟩,⟨⟨Z655,(R Z4644 u109 109),Z655,Z655⟩,⟨Z1796,(R (R Z5297 u87 87) u127 127),Z1796,Z1796⟩,⟨Z2704,(R Z6378 u104 104),Z2704,Z2704⟩,⟨Z3671,(R (R (R Z7807 u64 64) u104 104) u128 128),Z3671,Z3671⟩⟩,⟨⟨Z915,(R (R Z4773 u78 78) u87 87),Z915,Z915⟩,⟨(R (R Z2025 u104 104) u111 111),(R (R Z5576 u93 93) u127 127),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R u117 Z2833 117),Z6736,(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4005 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1004 68),(R Z4843 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5687,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z2917 57),(R (R Z6805 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z225,(R Z4188 u127 127),Z225,Z225⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z4951 u79 79) u127 127),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2304,(R Z5846 u127 127),Z2304,Z2304⟩,⟨Z3094,(R (R Z7117 u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨(R u106 Z482 106),Z4497,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1517,Z5082,Z1517,Z1517⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6194,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3469,(R Z7475 u104 104),Z3469,Z3469⟩⟩,⟨⟨Z678,Z4686,Z678,Z678⟩,⟨(R u68 Z1853 68),(R Z5391 u109 109),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2738 117),(R (R Z6489 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3745⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4041 u78 78),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1088,(R (R Z4875 u78 78) u127 127),Z1088,Z1088⟩,⟨(R u106 Z2181 106),Z5719,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u121 Z2938 121),Z6879,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z302,Z4265,Z302,Z302⟩,⟨Z1328,(R Z5000 u79 79),Z1328,Z1328⟩,⟨(R u106 Z2386 106),Z5970,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R Z3180 u64 64),(R (R Z7214 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u4 Z561 4),Z4538,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u96 Z1644 96),Z5134,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2613,Z6256,Z2613,Z2613⟩,⟨Z3540,(R (R Z7587 u64 64) u128 128),Z3540,Z3540⟩⟩,⟨⟨(R Z779 u32 32),(R Z4725 u127 127),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1935,(R Z5411 u127 127),Z1935,Z1935⟩,⟨(R u53 Z2755 53),Z6562,(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3801⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4096 u79 79),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1116,(R Z4891 u78 78),Z1116,Z1116⟩,⟨Z2224,(R Z5790 u109 109),Z2224,Z2224⟩,⟨(R u121 Z2974 121),(R (R Z6970 u64 64) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u4 Z352 4),Z4297,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u95 (R u91 Z1379 91) 95),(R (R Z5030 u79 79) u109 109),(R u95 (R u91 Z1379 91) 95),(R u95 (R u91 Z1379 91) 95)⟩,⟨(R u47 Z2414 47),Z6042,(R u47 Z2414 47),(R u47 Z2414 47)⟩,⟨Z3355,Z7310,Z3355,Z3355⟩⟩,⟨⟨Z603,(R Z4618 u127 127),Z603,Z603⟩,⟨Z1744,Z5173,Z1744,Z1744⟩,⟨Z2671,(R Z6326 u104 104),Z2671,Z2671⟩,⟨Z3595,(R (R Z7687 u64 64) u128 128),Z3595,Z3595⟩⟩,⟨⟨Z879,(R (R Z4749 u78 78) u79 79),Z879,Z879⟩,⟨(R Z1973 u104 104),(R (R Z5560 u93 93) u109 109),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u117 Z2787 117),Z6674,(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3860⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4158 u109 109),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1203 u32 32),(R Z4919 u79 79),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2268 u42 42),(R Z5823 u109 109),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u121 Z3027 121),Z7058,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4405 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1435,(R Z5048 u79 79),Z1435,Z1435⟩,⟨Z2465,Z6122,Z2465,Z2465⟩,⟨Z3415,(R (R Z7394 u64 64) u128 128),Z3415,Z3415⟩⟩,⟨⟨Z659,Z4652,Z659,Z659⟩,⟨Z1814,(R Z5334 u93 93),Z1814,Z1814⟩,⟨Z2710,(R (R Z6398 u64 64) u128 128),Z2710,Z2710⟩,⟨Z3689,(R (R Z7832 u64 64) u128 128),Z3689,Z3689⟩⟩,⟨⟨(R u91 Z952 91),(R Z4787 u78 78),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R Z2029 u111 111),(R Z5584 u93 93),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2859,(R (R Z6747 u64 64) u128 128),Z2859,Z2859⟩,(R Z3907 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4018 u78 78) u109 109),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1012 68),(R (R Z4848 u78 78) u127 127),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u106 Z2163 106),Z5691,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u57 Z2926 57),Z6825,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z250,(R Z4206 u87 87),Z250,Z250⟩,⟨Z1300,(R (R Z4974 u79 79) u93 93),Z1300,Z1300⟩,⟨Z2350,(R Z5852 u127 127),Z2350,Z2350⟩,⟨(R Z3101 u128 128),Z7148,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z515,Z4506,Z515,Z515⟩,⟨(R u96 Z1537 96),(R Z5103 u93 93),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2582,Z6218,Z2582,Z2582⟩,⟨Z3475,(R (R Z7485 u64 64) u128 128),Z3475,Z3475⟩⟩,⟨⟨Z710,Z4693,Z710,Z710⟩,⟨(R u68 Z1864 68),(R (R Z5396 u109 109) u127 127),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2742 117),Z6494,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3756⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4047 u78 78) u127 127),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1097,(R (R Z4879 u78 78) u109 109),Z1097,Z1097⟩,⟨(R u106 Z2185 106),(R Z5724 u127 127),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u121 Z2942 121),(R (R Z6900 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z4278,(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨Z1337,(R Z5005 u79 79),Z1337,Z1337⟩,⟨(R u47 Z2402 47),Z5990,(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨Z3204,(R (R Z7256 u64 64) u128 128),Z3204,Z3204⟩⟩,⟨⟨(R u68 Z574 68),(R Z4590 u109 109),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u1 Z1663 1),Z5139,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2639,Z6274,Z2639,Z2639⟩,⟨Z3568,(R (R Z7632 u64 64) u128 128),Z3568,Z3568⟩⟩,⟨⟨(R Z783 u32 32),(R (R (R Z4734 u78 78) u79 79) u87 87),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1945,(R Z5416 u127 127),Z1945,Z1945⟩,⟨(R u53 Z2759 53),(R (R Z6628 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3823⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4114 u79 79),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1122,(R (R Z4897 u78 78) u127 127),Z1122,Z1122⟩,⟨(R Z2238 u111 111),(R (R Z5795 u109 109) u127 127),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R (R Z7000 u64 64) u128 128),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u68 Z366 68),Z4305,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u95 (R u91 Z1386 91) 95),(R (R Z5034 u79 79) u109 109),(R u95 (R u91 Z1386 91) 95),(R u95 (R u91 Z1386 91) 95)⟩,⟨(R u47 Z2418 47),Z6058,(R u47 Z2418 47),(R u47 Z2418 47)⟩,⟨Z3373,Z7339,Z3373,Z3373⟩⟩,⟨⟨(R (R (R Z646 u78 78) u79 79) u93 93),(R Z4626 u109 109),(R (R (R Z646 u78 78) u79 79) u93 93),(R (R (R Z646 u78 78) u79 79) u93 93)⟩,⟨Z1761,Z5181,Z1761,Z1761⟩,⟨Z2693,(R (R Z6346 u64 64) u128 128),Z2693,Z2693⟩,⟨Z3633,(R (R Z7726 u64 64) u128 128),Z3633,Z3633⟩⟩,⟨⟨Z897,(R Z4756 u78 78),Z897,Z897⟩,⟨Z1977,(R (R Z5564 u93 93) u109 109),Z1977,Z1977⟩,⟨(R u53 Z2807 53),Z6694,(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4164,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1221,(R (R Z4930 u79 79) u87 87),Z1221,Z1221⟩,⟨(R u106 Z2272 106),(R Z5828 u109 109),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7068,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4413 u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1469 u31 31),(R (R Z5053 u79 79) u127 127),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2493,(R Z6146 u104 104),Z2493,Z2493⟩,⟨Z3422,Z7401,Z3422,Z3422⟩⟩,⟨⟨Z663,Z4668,Z663,Z663⟩,⟨Z1818,Z5352,Z1818,Z1818⟩,⟨Z2716,Z6422,Z2716,Z2716⟩,⟨Z3696,(R (R Z7845 u64 64) u128 128),Z3696,Z3696⟩⟩,⟨⟨(R u4 Z973 4),(R Z4795 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2038,Z5656,Z2038,Z2038⟩,⟨(R Z2880 u64 64),(R Z6773 u104 104),(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z3958⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3984 u78 78) u87 87),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z984 4),(R (R Z4819 u78 78) u93 93),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2052,(R Z5680 u109 109),Z2052,Z2052⟩,⟨(R Z2907 u128 128),(R Z6787 u104 104),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u65 Z207 65),Z4174,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u96 Z1228 96),(R Z4940 u79 79),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u106 Z2279 106),(R (R Z5837 u109 109) u127 127),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R Z3073 u64 64),Z7078,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z440,(R Z4481 u109 109),Z440,Z440⟩,⟨Z1500,(R (R Z5065 u87 87) u109 109),Z1500,Z1500⟩,⟨(R (R (R Z2505 u104 104) u111 111) u128 128),(R (R Z6168 u64 64) u128 128),(R (R (R Z2505 u104 104) u111 111) u128 128),(R (R (R Z2505 u104 104) u111 111) u128 128)⟩,⟨Z3441,(R (R Z7433 u64 64) u128 128),Z3441,Z3441⟩⟩,⟨⟨Z668,Z4677,Z668,Z668⟩,⟨(R u4 Z1831 4),(R Z5362 u127 127),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2725 53),(R (R Z6446 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3730⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4029 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u53 Z1027 53),(R Z4854 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u106 Z2173 106),(R Z5697 u127 127),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z2931 121),Z6844,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4233 u87 87),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1313,(R Z4991 u79 79),Z1313,Z1313⟩,⟨Z2358,(R Z5865 u127 127),Z2358,Z2358⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7172 u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z546,(R Z4524 u109 109),Z546,Z546⟩,⟨(R u96 (R u95 Z1633 95) 96),(R Z5113 u93 93),(R u96 (R u95 Z1633 95) 96),(R u96 (R u95 Z1633 95) 96)⟩,⟨Z2601,Z6236,Z2601,Z2601⟩,⟨Z3498,(R Z7525 u104 104),Z3498,Z3498⟩⟩,⟨⟨(R u47 Z720 47),Z4702,(R u47 Z720 47),(R u47 Z720 47)⟩,⟨(R u117 Z1900 117),Z5403,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2748 117),Z6526,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3778⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4065 u79 79) u93 93),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1103,(R Z4884 u78 78),Z1103,Z1103⟩,⟨(R u47 Z2194 47),(R Z5730 u109 109),(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R u57 Z2947 57),Z6922,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z339 4),Z4285,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u91 Z1370 91),(R (R Z5021 u79 79) u109 109),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u47 Z2407 47),Z6022,(R u47 Z2407 47),(R u47 Z2407 47)⟩,⟨Z3209,(R (R Z7292 u64 64) u128 128),Z3209,Z3209⟩⟩,⟨⟨(R u68 Z586 68),Z4602,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1706,(R Z5164 u127 127),Z1706,Z1706⟩,⟨Z2660,(R (R Z6292 u64 64) u128 128),Z2660,Z2660⟩,⟨Z3585,(R (R Z7666 u64 64) u128 128),Z3585,Z3585⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4742 u78 78) u79 79),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1957,(R Z5528 u93 93),Z1957,Z1957⟩,⟨(R u117 Z2780 117),(R (R Z6650 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3830⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4126,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1127,(R (R Z4907 u79 79) u93 93),Z1127,Z1127⟩,⟨Z2248,(R Z5813 u127 127),Z2248,Z2248⟩,⟨Z2999,(R (R Z7033 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨Z387,(R Z4385 u93 93),Z387,Z387⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z5039 u79 79),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2454,(R (R Z6098 u64 64) u128 128),Z2454,Z2454⟩,⟨Z3384,Z7358,Z3384,Z3384⟩⟩,⟨⟨(R (R (R Z651 u79 79) u93 93) u109 109),(R Z4638 u109 109),(R (R (R Z651 u79 79) u93 93) u109 109),(R (R (R Z651 u79 79) u93 93) u109 109)⟩,⟨Z1788,(R Z5192 u127 127),Z1788,Z1788⟩,⟨Z2699,Z6362,Z2699,Z2699⟩,⟨Z3645,(R (R Z7762 u64 64) u128 128),Z3645,Z3645⟩⟩,⟨⟨Z911,(R Z4764 u78 78),Z911,Z911⟩,⟨(R u47 Z1986 47),(R (R Z5571 u93 93) u127 127),(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u53 Z2818 53),(R (R Z6730 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3993 u78 78) u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z990 4),(R Z4838 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2083,(R Z5684 u109 109),Z2083,Z2083⟩,⟨(R (R Z2911 u104 104) u128 128),Z6798,(R (R Z2911 u104 104) u128 128),(R (R Z2911 u104 104) u128 128)⟩⟩,⟨⟨(R u65 Z214 65),Z4182,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z4948 u79 79),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u106 Z2284 106),(R Z5842 u127 127),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3088,(R (R Z7094 u64 64) u128 128),Z3088,Z3088⟩⟩,⟨⟨(R Z466 u42 42),Z4490,(R Z466 u42 42),(R Z466 u42 42)⟩,⟨Z1508,Z5079,Z1508,Z1508⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6178,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3455,(R (R Z7452 u64 64) u128 128),Z3455,Z3455⟩⟩,⟨⟨Z672,Z4682,Z672,Z672⟩,⟨(R u4 Z1837 4),Z5368,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2735 53),(R Z6470 u104 104),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3738⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4037 u78 78),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1076,(R (R Z4858 u78 78) u127 127),Z1076,Z1076⟩,⟨(R u106 Z2177 106),(R Z5706 u127 127),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 Z2935 121),(R (R Z6868 u64 64) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z280 u78 78),(R (R Z4250 u87 87) u127 127),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1322,(R Z4997 u79 79),Z1322,Z1322⟩,⟨Z2368,Z5958,Z2368,Z2368⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7191,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4530,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u96 (R u95 Z1638 95) 96),(R Z5130 u109 109),(R u96 (R u95 Z1638 95) 96),(R u96 (R u95 Z1638 95) 96)⟩,⟨Z2609,Z6250,Z2609,Z2609⟩,⟨Z3531,(R (R Z7560 u64 64) u128 128),Z3531,Z3531⟩⟩,⟨⟨Z767,(R Z4718 u127 127),Z767,Z767⟩,⟨(R u117 Z1913 117),(R Z5407 u127 127),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2752 117),(R Z6546 u104 104),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3784⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4093 u79 79),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1113,(R (R Z4888 u78 78) u127 127),Z1113,Z1113⟩,⟨(R u47 Z2207 47),(R Z5749 u127 127),(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R u57 Z2953 57),(R Z6940 u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z346 4),Z4292,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u91 Z1375 91),(R Z5027 u79 79),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u47 Z2411 47),Z6034,(R u47 Z2411 47),(R u47 Z2411 47)⟩,⟨Z3351,(R Z7301 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u68 Z592 68),Z4610,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1735,(R Z5168 u109 109),Z1735,Z1735⟩,⟨Z2667,Z6306,Z2667,Z2667⟩,⟨Z3591,(R (R (R Z7677 u64 64) u104 104) u128 128),Z3591,Z3591⟩⟩,⟨⟨Z864,(R (R Z4746 u78 78) u79 79),Z864,Z864⟩,⟨Z1970,(R Z5552 u93 93),Z1970,Z1970⟩,⟨(R u117 Z2784 117),(R Z6666 u104 104),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3854⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4146,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1182,(R Z4914 u79 79),Z1182,Z1182⟩,⟨(R Z2265 u42 42),(R Z5820 u109 109),(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨(R u57 Z3010 57),(R (R Z7052 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4397 u93 93),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u96 (R u91 Z1425 91) 96),(R Z5044 u79 79),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨(R u47 Z2459 47),Z6110,(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨Z3390,(R (R (R Z7387 u64 64) u104 104) u128 128),Z3390,Z3390⟩⟩,⟨⟨Z656,(R (R Z4646 u109 109) u127 127),Z656,Z656⟩,⟨Z1802,(R (R Z5309 u87 87) u127 127),Z1802,Z1802⟩,⟨Z2705,Z6382,Z2705,Z2705⟩,⟨Z3674,(R (R Z7814 u64 64) u128 128),Z3674,Z3674⟩⟩,⟨⟨Z916,(R (R (R Z4776 u78 78) u87 87) u109 109),Z916,Z916⟩,⟨(R Z2026 u104 104),(R (R Z5580 u93 93) u127 127),(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u117 Z2835 117),Z6738,(R u117 Z2835 117),(R u117 Z2835 117)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4008 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1006 68),(R Z4844 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5688,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z2918 57),(R (R Z6817 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z243,(R Z4190 u87 87),Z243,Z243⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z4967 u79 79) u93 93),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u47 Z2310 47),Z5847,(R u47 Z2310 47),(R u47 Z2310 47)⟩,⟨Z3098,(R (R Z7127 u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨(R Z487 u78 78),Z4498,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1518,Z5084,Z1518,Z1518⟩,⟨Z2560,Z6206,Z2560,Z2560⟩,⟨Z3470,(R Z7477 u104 104),Z3470,Z3470⟩⟩,⟨⟨Z706,Z4688,Z706,Z706⟩,⟨(R u68 Z1854 68),(R Z5393 u109 109),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2739 117),(R (R Z6490 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3749⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4042 u78 78),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1090,(R (R Z4876 u78 78) u109 109),Z1090,Z1090⟩,⟨(R u106 Z2182 106),Z5720,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 Z2939 121),(R (R Z6880 u64 64) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z303,Z4266,Z303,Z303⟩,⟨Z1331,(R (R Z5001 u79 79) u127 127),Z1331,Z1331⟩,⟨Z2388,Z5974,Z2388,Z2388⟩,⟨(R Z3181 u64 64),(R (R Z7226 u64 64) u128 128),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u4 Z563 4),Z4542,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u96 Z1646 96),Z5135,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2623,Z6266,Z2623,Z2623⟩,⟨Z3550,(R (R Z7596 u64 64) u128 128),Z3550,Z3550⟩⟩,⟨⟨Z780,(R Z4726 u127 127),Z780,Z780⟩,⟨Z1937,Z5412,Z1937,Z1937⟩,⟨(R u53 Z2756 53),(R (R Z6566 u64 64) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3803⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4101 u79 79),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1119,(R (R Z4893 u78 78) u127 127),Z1119,Z1119⟩,⟨Z2225,(R Z5792 u109 109),Z2225,Z2225⟩,⟨(R u121 (R u106 Z2975 106) 121),(R Z6976 u104 104),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u4 Z353 4),Z4298,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u91 Z1381 91),(R (R Z5031 u79 79) u109 109),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u47 Z2415 47),Z6046,(R u47 Z2415 47),(R u47 Z2415 47)⟩,⟨Z3357,Z7316,Z3357,Z3357⟩⟩,⟨⟨Z609,(R Z4621 u109 109),Z609,Z609⟩,⟨(R u106 Z1749 106),Z5175,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2675,Z6330,Z2675,Z2675⟩,⟨Z3596,(R (R Z7696 u64 64) u128 128),Z3596,Z3596⟩⟩,⟨⟨Z882,(R (R (R Z4750 u78 78) u79 79) u127 127),Z882,Z882⟩,⟨(R Z1974 u104 104),(R (R Z5561 u93 93) u109 109),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u117 Z2788 117),Z6682,(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3861⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4160 u109 109),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1207 u32 32),(R (R Z4920 u79 79) u127 127),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u106 Z2269 106),(R Z5824 u109 109),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u121 Z3028 121),(R Z7062 u104 104),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4406 u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1436,(R (R Z5050 u79 79) u127 127),Z1436,Z1436⟩,⟨Z2467,Z6126,Z2467,Z2467⟩,⟨Z3417,(R (R Z7397 u64 64) u128 128),Z3417,Z3417⟩⟩,⟨⟨Z660,Z4653,Z660,Z660⟩,⟨Z1815,(R Z5336 u93 93),Z1815,Z1815⟩,⟨Z2713,(R (R Z6400 u64 64) u128 128),Z2713,Z2713⟩,⟨Z3690,(R (R (R Z7836 u64 64) u104 104) u128 128),Z3690,Z3690⟩⟩,⟨⟨(R u91 Z958 91),(R (R Z4791 u78 78) u109 109),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z2031,(R (R Z5586 u93 93) u127 127),Z2031,Z2031⟩,⟨Z2866,(R (R Z6763 u64 64) u128 128),Z2866,Z2866⟩,Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4023 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1013 68),(R Z4850 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u106 Z2164 106),(R Z5692 u127 127),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z2927 57),(R (R Z6828 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z251,(R Z4210 u87 87),Z251,Z251⟩,⟨Z1302,(R (R Z4975 u79 79) u93 93),Z1302,Z1302⟩,⟨Z2351,(R Z5856 u127 127),Z2351,Z2351⟩,⟨Z3102,(R (R Z7151 u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨(R Z517 u27 27),(R Z4510 u127 127),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u96 Z1539 96),(R Z5106 u93 93),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2583,Z6226,Z2583,Z2583⟩,⟨Z3489,(R (R Z7488 u64 64) u128 128),Z3489,Z3489⟩⟩,⟨⟨(R u47 Z712 47),Z4697,(R u47 Z712 47),(R u47 Z712 47)⟩,⟨(R Z1865 u104 104),Z5397,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u117 Z2743 117),Z6506,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3757⟩⟩,⟨⟨⟨Z88,(R Z4049 u79 79),Z88,Z88⟩,⟨Z1098,(R (R Z4880 u78 78) u109 109),Z1098,Z1098⟩,⟨(R u106 Z2186 106),(R Z5725 u109 109),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u121 Z2943 121),Z6902,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z329 u79 79),Z4280,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1338,(R Z5007 u79 79),Z1338,Z1338⟩,⟨(R u47 Z2403 47),Z6002,(R u47 Z2403 47),(R u47 Z2403 47)⟩,⟨(R Z3205 u128 128),(R (R Z7271 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4591 u109 109),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u65 Z1689 65),(R Z5140 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2644,Z6276,Z2644,Z2644⟩,⟨Z3570,(R (R Z7642 u64 64) u128 128),Z3570,Z3570⟩⟩,⟨⟨(R Z784 u32 32),(R (R Z4735 u78 78) u79 79),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1946,(R Z5417 u127 127),Z1946,Z1946⟩,⟨(R u53 Z2760 53),(R Z6630 u104 104),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3826⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4117 u79 79) u127 127),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1123,(R Z4898 u78 78),Z1123,Z1123⟩,⟨Z2239,Z5796,Z2239,Z2239⟩,⟨(R u121 Z2979 121),(R (R Z7015 u64 64) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u68 Z371 68),Z4306,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u91 Z1391 91),(R (R (R Z5035 u79 79) u109 109) u127 127),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u47 Z2419 47),Z6074,(R u47 Z2419 47),(R u47 Z2419 47)⟩,⟨Z3375,(R (R Z7342 u64 64) u128 128),Z3375,Z3375⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R Z4629 u109 109),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨Z1765,(R Z5182 u127 127),Z1765,Z1765⟩,⟨Z2694,(R (R Z6348 u64 64) u128 128),Z2694,Z2694⟩,⟨Z3635,(R (R Z7729 u64 64) u128 128),Z3635,Z3635⟩⟩,⟨⟨Z899,(R Z4757 u78 78),Z899,Z899⟩,⟨(R u47 Z1979 47),(R (R (R Z5565 u93 93) u109 109) u127 127),(R u47 Z1979 47),(R u47 Z1979 47)⟩,⟨(R u53 Z2808 53),(R (R Z6698 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4165,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u96 Z1222 96),(R (R Z4934 u79 79) u87 87),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2273,(R Z5832 u109 109),Z2273,Z2273⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7070,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4414 u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1470 u31 31),(R Z5054 u79 79),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R (R (R Z2501 u104 104) u111 111) u128 128),Z6150,(R (R (R Z2501 u104 104) u111 111) u128 128),(R (R (R Z2501 u104 104) u111 111) u128 128)⟩,⟨Z3424,(R (R Z7410 u64 64) u128 128),Z3424,Z3424⟩⟩,⟨⟨Z664,(R Z4670 u127 127),Z664,Z664⟩,⟨(R u4 Z1822 4),Z5354,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2717,(R Z6426 u104 104),Z2717,Z2717⟩,⟨Z3725,(R (R Z7851 u64 64) u128 128),Z3725,Z3725⟩⟩,⟨⟨(R u4 Z976 4),(R Z4797 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2042,Z5661,Z2042,Z2042⟩,⟨(R Z2881 u64 64),Z6775,(R Z2881 u64 64),(R Z2881 u64 64)⟩,(R (R Z3976 u78 78) u79 79)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25680 ok25680)
