import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s26287 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3473717) (lf 286725) (lf 286725)) (node (lf 88255274414891845003001860) (lf 9150512888952648220702) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 140200551866543) (lf 1022420479438716948) (lf 140200551866543) (lf 140200551866543)) (node (lf 1908841) (lf 972858889681436692) (lf 1908841) (lf 1908841))) (node (node (lf 122891) (lf 3441003) (lf 122891) (lf 122891)) (node (lf 11745452171) (lf 117659824472116) (lf 11745452171) (lf 11745452171)) (node (lf 14698520779) (lf 124805710594086) (lf 14698520779) (lf 14698520779)) (node (lf 16175177901) (lf 7969822198936891752496) (lf 16175177901) (lf 16175177901))) (node (node (lf 12013723795) (lf 1144009971924451374) (lf 12013723795) (lf 12013723795)) (node (lf 797232803100295312) (lf 131955086458956) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14698569875) (lf 1044959922884509788) (lf 14698569875) (lf 14698569875)) (lf 16712114405)) (node (node (lf 6241361941) (lf 1035922479140667420) (lf 6241361941) (lf 6241361941)) (node (lf 1515577) (lf 9372062999808240975958) (lf 1515577) (lf 1515577)) (node (lf 137453719216330) (lf 8117234003248553295886) (lf 137453719216330) (lf 137453719216330)) (lf 3260675))) (node (node (node (lf 1335435) (lf 3227973) (lf 1335435) (lf 1335435)) (node (lf 88858040197222780681601030) (lf 9150620975343705309214) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14161600707) (lf 1022424877619511318) (lf 14161600707) (lf 14161600707)) (node (lf 136905372803301) (lf 7305757412386998288406) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 95117487743115) (lf 3391869) (lf 95117487743115) (lf 95117487743115)) (node (lf 103915728511141) (lf 9150666023434607001652) (lf 103915728511141) (lf 103915728511141)) (node (lf 100344827939107644646129676) (lf 846777891659677752) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8523735119) (lf 855787289602146364) (lf 8523735119) (lf 8523735119))) (node (node (lf 84023517546404981246148614) (lf 12483354682) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12550856883) (lf 138552827412566) (lf 12550856883) (lf 12550856883)) (node (lf 990910679371776148) (lf 8559955859918876213260) (lf 990910679371776148) (lf 990910679371776148)) (lf 7986798679)) (node (node (lf 2214846487) (lf 15301640220) (lf 2214846487) (lf 2214846487)) (node (lf 833265998702641304) (lf 124805710831654) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 16980353229) (lf 8560009904213916385294) (lf 16980353229) (lf 16980353229)) (lf 3293453))) (node (node (node (lf 188423) (lf 3490127) (lf 188423) (lf 188423)) (node (lf 2751782949) (lf 136350985551916) (lf 2751782949) (lf 2751782949)) (node (lf 127007486189767) (lf 1022424878290599968) (lf 127007486189767) (lf 127007486189767)) (node (lf 909355) (lf 828750298675085344) (lf 909355) (lf 909355))) (node (node (lf 96217938911371) (lf 98965106622492) (lf 96217938911371) (lf 96217938911371)) (node (lf 25841409253391) (lf 9150611981338590085174) (lf 25841409253391) (lf 25841409253391)) (node (lf 13893165199) (lf 1022425979681292348) (lf 13893165199) (lf 13893165199)) (lf 16175194345)) (node (node (lf 2214797335) (lf 16644104312) (lf 2214797335) (lf 2214797335)) (node (lf 103915996995733) (lf 139653412798566) (lf 103915996995733) (lf 103915996995733)) (node (lf 119311441649815) (lf 6936714439023520940044) (lf 119311441649815) (lf 119311441649815)) (lf 136904768684216)) (node (node (lf 52231030431767) (lf 1080989262411497500) (lf 52231030431767) (lf 52231030431767)) (node (lf 33539064504365) (lf 1022438071088152588) (lf 33539064504365) (lf 33539064504365)) (node (lf 1777825) (lf 990869989656068110) (lf 1777825) (lf 1777825)) (lf 3277079))) (node (node (node (lf 1384583) (lf 3514795) (lf 1384583) (lf 1384583)) (node (lf 15637749925) (lf 125356003328046) (lf 15637749925) (lf 15637749925)) (node (lf 13490512069) (lf 1022438072698765348) (lf 13490512069) (lf 13490512069)) (node (lf 1663147) (lf 6936723459416915230756) (lf 1663147) (lf 1663147))) (node (node (lf 10805715087) (lf 11543814188) (lf 10805715087) (lf 10805715087)) (node (lf 8781442908838841073806) (lf 9371873833230728282170) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1679505) (lf 1022425980218163268) (lf 1679505) (lf 1679505)) (lf 2007251)) (node (node (lf 12416458905) (lf 1026940570868416602) (lf 12416458905) (lf 12416458905)) (node (lf 34638307680295) (lf 9150548944137946316878) (lf 34638307680295) (lf 34638307680295)) (node (lf 16711885015) (lf 846753702068322316) (lf 16711885015) (lf 16711885015)) (lf 1139548161054572732)) (node (node (lf 1297054836503805968) (lf 112160789856286) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 138551150198964) (lf 1022420479036063758) (lf 138551150198964) (lf 138551150198964)) (node (lf 130307497435301) (lf 6936768486617095995412) (lf 130307497435301) (lf 130307497435301)) (lf 3227943)))) (node (node (node (node (lf 286731) (lf 3178809) (lf 286731) (lf 286731)) (node (lf 125906229436579) (lf 8412679154799943008286) (lf 125906229436579) (lf 125906229436579)) (node (lf 140200551833759) (lf 1022438071625023508) (lf 140200551833759) (lf 140200551833759)) (node (lf 57731273498665) (lf 6789122477532624715798) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 11476787339) (lf 3457393) (lf 11476787339) (lf 11476787339)) (node (lf 24741897609229) (lf 131953475846196) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893197963) (lf 846773493613166640) (lf 13893197963) (lf 13893197963)) (node (lf 16980484301) (lf 8117423173124600873008) (lf 16980484301) (lf 16980484301))) (node (node (lf 29139004465171) (lf 981883683739484212) (lf 29139004465171) (lf 29139004465171)) (node (lf 1080961229026295952) (lf 117661569302606) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 14832787653) (lf 6124958620587021942796) (lf 14832787653) (lf 14832787653)) (lf 2072821)) (node (node (lf 18143888187405) (lf 1035923578652311580) (lf 18143888187405) (lf 18143888187405)) (node (lf 11511025036863824265240) (lf 9371981937213971415130) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 68725718605901) (lf 6789077437138304417806) (lf 68725718605901) (lf 68725718605901)) (lf 3514795))) (node (node (node (lf 1597603) (lf 3227975) (lf 1597603) (lf 1597603)) (node (lf 100617059377319) (lf 95669054717996) (lf 100617059377319) (lf 100617059377319)) (node (lf 11953832472922519257092) (lf 1022438071759241238) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 136904835899561) (lf 855766398881218582) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 918813498284261508) (lf 3506557) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 103915460010125) (lf 112162400469046) (lf 103915460010125) (lf 103915460010125)) (node (lf 13758931085) (lf 1022425979412856888) (lf 13758931085) (lf 13758931085)) (node (lf 17114734831) (lf 972880879913992252) (lf 17114734831) (lf 17114734831))) (node (node (lf 118208171548823) (lf 13825515598) (lf 118208171548823) (lf 118208171548823)) (node (lf 12550824083) (lf 131956025983066) (lf 12550824083) (lf 12550824083)) (node (lf 1098999269854576788) (lf 7969669056758351577100) (lf 1098999269854576788) (lf 1098999269854576788)) (lf 8121032793)) (node (node (lf 18144022421519) (lf 16912449564) (lf 18144022421519) (lf 18144022421519)) (node (lf 1116994424628641944) (lf 1022405085738827788) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 69825364451407) (lf 8560027918612425900046) (lf 69825364451407) (lf 69825364451407)) (lf 3244303))) (node (node (node (lf 1237127) (lf 3227993) (lf 1237127) (lf 1237127)) (node (lf 3288670245) (lf 98967723868206) (lf 3288670245) (lf 3288670245)) (node (lf 7896134315035445444742) (lf 1130524463487221792) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1958125) (lf 8560136014899087638560) (lf 1958125) (lf 1958125))) (node (node (lf 7600770206283894702214) (lf 117656804573212) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 91277957943850287122137102) (lf 113262180548666) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1071970524325265550) (lf 1130524465366270012) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 16175145137)) (node (node (lf 3825410069) (lf 17046741118) (lf 3825410069) (lf 3825410069)) (node (lf 101716973625493) (lf 138555109113976) (lf 101716973625493) (lf 101716973625493)) (node (lf 972895731106496662) (lf 6936768482219049484300) (lf 972895731106496662) (lf 972895731106496662)) (lf 1007707)) (node (node (lf 105014031999119) (lf 1117024657037197340) (lf 105014031999119) (lf 105014031999119)) (node (lf 68723570860077) (lf 137998105296908) (lf 68723570860077) (lf 68723570860077)) (node (lf 843875) (lf 675621314274443284) (lf 843875) (lf 843875)) (lf 3244315))) (node (node (node (lf 1384581) (lf 3457381) (lf 1384581) (lf 1384581)) (node (lf 8560118009301034123428) (lf 138550143057966) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1646789) (lf 1022413883576811558) (lf 1646789) (lf 1646789)) (node (lf 8389533805) (lf 792723700679311396) (lf 8389533805) (lf 8389533805))) (node (node (lf 11879456909) (lf 819750798753185838) (lf 11879456909) (lf 11879456909)) (node (lf 1450033) (lf 9150566947541339553850) (lf 1450033) (lf 1450033)) (node (lf 1080977173958426768) (lf 1044959921273897028) (lf 1080977173958426768) (lf 1080977173958426768)) (lf 2056371)) (node (node (lf 3959676957) (lf 1035953267681312868) (lf 3959676957) (lf 3959676957)) (node (lf 93696104703966975552176150) (lf 9298140911126400680014) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 136903762043033) (lf 855760901323079692) (lf 136903762043033) (lf 136903762043033)) (lf 8523604031)) (node (node (lf 2617548835) (lf 125354929586206) (lf 2617548835) (lf 2617548835)) (node (lf 34638576148527) (lf 1130512367651176462) (lf 34638576148527) (lf 34638576148527)) (node (lf 9003056068993060733092) (lf 6936804515414115024916) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3391789)))) (node (node (node (node (lf 1138821) (lf 3359035) (lf 1138821) (lf 1138821)) (node (lf 6641602578041397330052) (lf 8412697169198452523038) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1144019321196298398) (lf 1022405086409916438) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 108807751488355205487591464) (lf 720658410059857942) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 42333143932939) (lf 3424627) (lf 42333143932939) (lf 42333143932939)) (node (lf 33538124849165) (lf 9371927873127721943092) (lf 33538124849165) (lf 33538124849165)) (node (lf 1679437) (lf 1130512369932877872) (lf 1679437) (lf 1679437)) (node (lf 1957999) (lf 8560280138883256778800) (lf 1957999) (lf 1957999))) (node (node (lf 10182836931263069331460) (lf 12214902838) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 3959857203) (lf 131955220676686) (lf 3959857203) (lf 3959857203)) (node (lf 16443482329) (lf 5534689831825006821388) (lf 16443482329) (lf 16443482329)) (lf 2007221)) (node (node (lf 51129505521677) (lf 1116991671687872540) (lf 51129505521677) (lf 51129505521677)) (node (lf 11511308765289616048152) (lf 9298194966416557129828) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1567303803656044572) (lf 675618015739559950) (lf 1567303803656044572) (lf 1567303803656044572)) (lf 3227913))) (node (node (node (lf 303109) (lf 3375437) (lf 303109) (lf 303109)) (node (lf 127005875298467) (lf 9150422824656682041388) (lf 127005875298467) (lf 127005875298467)) (node (lf 15369609413) (lf 1044959918186889238) (lf 15369609413) (lf 15369609413)) (node (lf 9150666052579048063144) (lf 6936714450018637217824) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 25840603766799) (lf 3408255) (lf 25840603766799) (lf 25840603766799)) (node (lf 8707709976289488486540) (lf 131953610063926) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1695823) (lf 1022438074040942648) (lf 1695823) (lf 1695823)) (node (lf 16040911055) (lf 8117540274411494113342) (lf 16040911055) (lf 16040911055))) (node (node (lf 118209782210711) (lf 14630838362) (lf 118209782210711) (lf 118209782210711)) (node (lf 31339638464533) (lf 126459138850916) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106488855) (lf 6493974566855176880140) (lf 48934106488855) (lf 48934106488855)) (lf 113643491687329514818043960)) (node (node (lf 52229017165839) (lf 981897974504865820) (lf 52229017165839) (lf 52229017165839)) (node (lf 105016045559987) (lf 792710506875322380) (lf 105016045559987) (lf 105016045559987)) (node (lf 52232641437727) (lf 6936804512115580141582) (lf 52232641437727) (lf 52232641437727)) (lf 3195157))) (node (node (node (lf 204817) (lf 3359067) (lf 204817) (lf 204817)) (node (lf 7046832169) (lf 102266258800686) (lf 7046832169) (lf 7046832169)) (node (lf 8486466157489704943750) (lf 1022408385884373028) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1941675) (lf 8117450185926272122912) (lf 1941675) (lf 1941675))) (node (node (lf 1187857) (lf 126452897726492) (lf 1187857) (lf 1187857)) (node (lf 105015240155303) (lf 126456320278586) (lf 105015240155303) (lf 105015240155303)) (node (lf 1695945) (lf 1130531062436134972) (lf 1695945) (lf 1695945)) (lf 958515)) (node (node (lf 5973155865) (lf 1135019265344110668) (lf 5973155865) (lf 5973155865)) (node (lf 9002857885867424759956) (lf 9150621000632472748108) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1549304248486510664) (lf 6936804511016068513804) (lf 1549304248486510664) (lf 1549304248486510664)) (lf 2056411)) (node (node (lf 104464343359630) (lf 8412526032412612132894) (lf 104464343359630) (lf 104464343359630)) (node (lf 68723570810909) (lf 1130485979371716622) (lf 68723570810909) (lf 68723570810909)) (node (lf 1859747) (lf 7010483405318030360596) (lf 1859747) (lf 1859747)) (lf 3211553))) (node (node (node (lf 1646737) (lf 3408231) (lf 1646737) (lf 1646737)) (node (lf 3154468899) (lf 9371927869829187059758) (lf 3154468899) (lf 3154468899)) (node (lf 1908937) (lf 1022421580158320678) (lf 1908937) (lf 1908937)) (node (lf 7315693645) (lf 846766896207855652) (lf 7315693645) (lf 7315693645))) (node (node (lf 1450129) (lf 927837189810274350) (lf 1450129) (lf 1450129)) (node (lf 11216124826914660876304) (lf 9371972912422530613306) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1761491) (lf 138001997611078) (lf 1761491) (lf 1761491)) (lf 1126034062429536434)) (node (node (lf 6107389963) (lf 1144050653720461432) (lf 6107389963) (lf 6107389963)) (node (lf 105015777091735) (lf 9371981930616901648462) (lf 105015777091735) (lf 105015777091735)) (node (lf 16711884953) (lf 8117540246923703418892) (lf 16711884953) (lf 16711884953)) (lf 17114808510)) (node (node (lf 12013838499) (lf 138549069316126) (lf 12013838499) (lf 12013838499)) (node (lf 69823216672815) (lf 137998239514638) (lf 69823216672815) (lf 69823216672815)) (node (lf 108203214782563847118798918) (lf 7969840197942238478356) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3408175)))) (node (node (node (node (lf 1138823) (lf 3522875) (lf 1138823) (lf 1138823)) (node (lf 8412526040113757855876) (lf 9371927861033094037534) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 5570617411) (lf 1022413882503069718) (lf 5570617411) (lf 5570617411)) (node (lf 136905372803303) (lf 6936804516513626652694) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 81000833945388945089052676) (lf 3449251) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 90673421238057828838834188) (lf 9371972909123995729972) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 51132458639373) (lf 96763667791920) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584210991) (lf 8560136028093227171896) (lf 7584210991) (lf 7584210991))) (node (node (lf 1237015) (lf 1035927978913873974) (lf 1237015) (lf 1237015)) (node (lf 12282405043) (lf 119861129461846) (lf 12282405043) (lf 12282405043)) (node (lf 14832672917) (lf 6936642381429482881036) (lf 14832672917) (lf 14832672917)) (lf 8121147447)) (node (node (lf 51131384569877) (lf 13690830876) (lf 51131384569877) (lf 51131384569877)) (node (lf 136901614297257) (lf 9372063007504822370404) (lf 136901614297257) (lf 136901614297257)) (node (lf 16980353243) (lf 6936696425724523053070) (lf 16980353243) (lf 16980353243)) (lf 3178765))) (node (node (node (lf 1351813) (lf 3359055) (lf 1351813) (lf 1351813)) (node (lf 8486322021408760414342) (lf 119858310889516) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 98530627489893313900199942) (lf 1022418281220735008) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9150666052578913616040) (lf 8117360113933724549152) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 81605370723237347941498886) (lf 3539327) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 34637904994343) (lf 8486466144289054965814) (lf 34637904994343) (lf 34637904994343)) (node (lf 12322920488879339945998) (lf 1044959920468590648) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16040714415) (lf 990910671586295896) (lf 16040714415) (lf 16040714415))) (node (node (lf 7896026205551489900678) (lf 15436144742) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 93091568025198314593222676) (lf 139653278580836) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 103367511432038939215151126) (lf 8117288045344570212364) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 136905574121688)) (node (node (lf 4228112399) (lf 981902372551442460) (lf 4228112399) (lf 4228112399)) (node (lf 1126004373065261226) (lf 1022421578413490188) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 12913288357382309134366) (lf 846754801579950094) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 3326229))) (node (node (node (lf 79791760605869320014184452) (lf 3490139) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12416524455) (lf 112161863598126) (lf 12416524455) (lf 12416524455)) (node (lf 7047028807) (lf 1022421580024102948) (lf 7047028807) (lf 7047028807)) (node (lf 1958059) (lf 8117540257918819696672) (lf 1958059) (lf 1958059))) (node (node (lf 2214731789) (lf 10604290078) (lf 2214731789) (lf 2214731789)) (node (lf 105015105872015) (lf 139650460008506) (lf 105015105872015) (lf 105015105872015)) (node (lf 16174932113) (lf 1022438074443595838) (lf 16174932113) (lf 16174932113)) (lf 811059)) (node (node (lf 14563877015) (lf 1117010364392734806) (lf 14563877015) (lf 14563877015)) (node (lf 1499191) (lf 9372081008709192351820) (lf 1499191) (lf 1499191)) (node (lf 12691900403601495359512) (lf 7010609501709550452748) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 8389369917)) (node (node (lf 10625473221738958618640) (lf 8855274911780210950174) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 139100906021037) (lf 1022408384407977998) (lf 139100906021037) (lf 139100906021037)) (node (lf 107598678076773038304280612) (lf 8560009907512451268628) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3260709))) (node (node (node (lf 7379454317793767374980) (lf 3539303) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12550774955) (lf 9150404814656219037748) (lf 12550774955) (lf 12550774955)) (node (lf 6107537483) (lf 1130512369261789222) (lf 6107537483) (lf 6107537483)) (node (lf 7315497005) (lf 6936804525309719674918) (lf 7315497005) (lf 7315497005))) (node (node (lf 188435) (lf 1035923580867362862) (lf 188435) (lf 188435)) (node (lf 132503030849705) (lf 117661435084876) (lf 132503030849705) (lf 132503030849705)) (node (lf 14698602707) (lf 138003205570648) (lf 14698602707) (lf 14698602707)) (lf 8389566565)) (node (node (lf 4093911069) (lf 10603446300) (lf 4093911069) (lf 4093911069)) (node (lf 855785096552530086) (lf 9298140915524447191126) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 52232909905995) (lf 5534689832924518449166) (lf 52232909905995) (lf 52232909905995)) (lf 8523849841)) (node (node (lf 1351717) (lf 7896134291938117009438) (lf 1351717) (lf 1351717)) (node (lf 105015911309487) (lf 1022407285298987028) (lf 105015911309487) (lf 105015911309487)) (node (lf 1071984270166999238) (lf 8117423157731438084116) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3260721))))) (node (node (node (node (node (lf 90119) (lf 3424567) (lf 90119) (lf 90119)) (node (lf 88255274414894044227608580) (lf 9298086841542593069086) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 140200551866527) (lf 1022424877485293588) (lf 140200551866527) (lf 140200551866527)) (node (lf 62129454243941) (lf 990873288190951444) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 9597722763) (lf 3457387) (lf 9597722763) (lf 9597722763)) (node (lf 12550758563) (lf 119858847760436) (lf 12550758563) (lf 12550758563)) (node (lf 13758980235) (lf 137999850127398) (lf 13758980235) (lf 13758980235)) (node (lf 16980484325) (lf 828759094768107568) (lf 16980484325) (lf 16980484325))) (node (node (lf 14161207443) (lf 12080685108) (lf 14161207443) (lf 14161207443)) (node (lf 1080961229026328744) (lf 136353133035596) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14832836819) (lf 127558583386206) (lf 14832836819) (lf 14832836819)) (lf 2040053)) (node (node (lf 4093878285) (lf 1116987273641295900) (lf 4093878285) (lf 4093878285)) (node (lf 31339772813353) (lf 9372081014206750490710) (lf 31339772813353) (lf 31339772813353)) (node (lf 1126020867820241098) (lf 666610816484802574) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3326211))) (node (node (node (lf 1597579) (lf 3293509) (lf 1597579) (lf 1597579)) (node (lf 88859811084653856798556166) (lf 9298239963929923944478) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14161633475) (lf 1022425977131155478) (lf 14161633475) (lf 14161633475)) (node (lf 132506789388489) (lf 7969840199041750106134) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 112711552835723) (lf 3416479) (lf 112711552835723) (lf 112711552835723)) (node (lf 97318390243469) (lf 9372062981116543303732) (lf 97318390243469) (lf 97318390243469)) (node (lf 13758980237) (lf 1022420481854636088) (lf 13758980237) (lf 13758980237)) (node (lf 8523735087) (lf 882808887366418492) (lf 8523735087) (lf 8523735087))) (node (node (lf 84023517546408279781031942) (lf 1135009369739460666) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12282388643) (lf 139652339056726) (lf 12282388643) (lf 12282388643)) (node (lf 1098999269854691476) (lf 6124994649384040972300) (lf 1098999269854691476) (lf 1098999269854691476)) (lf 7986798647)) (node (node (lf 2214846479) (lf 15435874332) (lf 2214846479) (lf 2214846479)) (node (lf 1116994424628740264) (lf 1022395190134030348) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 52232909938767) (lf 6125057700878335901710) (lf 52232909938767) (lf 52232909938767)) (lf 3326221))) (node (node (node (lf 319495) (lf 3424599) (lf 319495) (lf 319495)) (node (lf 3288670247) (lf 138550008840236) (lf 3288670247) (lf 3288670247)) (node (lf 118211393151171) (lf 1022425977802244128) (lf 118211393151171) (lf 118211393151171)) (node (lf 811051) (lf 7969840204539308245024) (lf 811051) (lf 811051))) (node (node (lf 113810124955787) (lf 102263507337244) (lf 113810124955787) (lf 113810124955787)) (node (lf 34637770743823) (lf 9150620988537844842550) (lf 34637770743823) (lf 34637770743823)) (node (lf 16040714383) (lf 1130512370738184252) (lf 16040714383) (lf 16040714383)) (lf 16175194289)) (node (node (lf 3825410071) (lf 16912523388) (lf 3825410071) (lf 3825410071)) (node (lf 99517816152213) (lf 136355548954736) (lf 99517816152213) (lf 99517816152213)) (node (lf 118211661586583) (lf 8117306059743079727116) (lf 118211661586583) (lf 118211661586583)) (lf 2056315)) (node (node (lf 88521357582479) (lf 1117018059967332380) (lf 88521357582479) (lf 88521357582479)) (node (lf 33539064504349) (lf 1130524462145044492) (lf 33539064504349) (lf 33539064504349)) (node (lf 14765719712) (lf 1044913185855619086) (lf 14765719712) (lf 14765719712)) (lf 3293463))) (node (node (node (lf 1646727) (lf 3375461) (lf 1646727) (lf 1646727)) (node (lf 12416589993) (lf 126455514972206) (lf 12416589993) (lf 12416589993)) (node (lf 1646791) (lf 1130524463755657252) (lf 1646791) (lf 1646791)) (node (lf 9224444023323630321834) (lf 7010510435711887654948) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 11879456911) (lf 11543830572) (lf 11879456911) (lf 11879456911)) (node (lf 8781505959783715651726) (lf 9150548933142830039098) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16174915729) (lf 1022435875822960708) (lf 16174915729) (lf 16174915729)) (lf 2007219)) (node (node (lf 14563942553) (lf 1035947770123173978) (lf 14563942553) (lf 14563942553)) (node (lf 30239992635415) (lf 9298122896727891165262) (lf 30239992635415) (lf 30239992635415)) (node (lf 14564384969) (lf 8560136003903971360780) (lf 14564384969) (lf 14564384969)) (lf 1139548160517701820)) (node (node (lf 10805829785) (lf 113260301500446) (lf 10805829785) (lf 10805829785)) (node (lf 138551150198956) (lf 1022421578547707918) (lf 138551150198956) (lf 138551150198956)) (node (lf 9003074085041039229124) (lf 7010555462912068419604) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3260711)))) (node (node (node (node (lf 548875) (lf 3227961) (lf 548875) (lf 548875)) (node (lf 99517413531813) (lf 8855401012569777553438) (lf 99517413531813) (lf 99517413531813)) (node (lf 140200551768223) (lf 1130524462681915412) (lf 140200551768223) (lf 140200551768223)) (node (lf 66528037642343) (lf 6936696430122569564182) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 13624270987) (lf 3482023) (lf 13624270987) (lf 13624270987)) (node (lf 33538393350181) (lf 136351522422836) (lf 33538393350181) (lf 33538393350181)) (node (lf 14698504387) (lf 1022420481317765168) (lf 14698504387) (lf 14698504387)) (node (lf 16980484269) (lf 855780692532379696) (lf 16980484269) (lf 16980484269))) (node (node (lf 29139004497941) (lf 1026919680013271092) (lf 29139004497941) (lf 29139004497941)) (node (lf 1080961228892078224) (lf 119860592590926) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 14832787605) (lf 6493893502061884063756) (lf 14832787605) (lf 14832787605)) (lf 16980549813)) (node (node (lf 33537319477269) (lf 1080959575597105180) (lf 33537319477269) (lf 33537319477269)) (node (lf 11511308765289750364184) (lf 9372063002007264231514) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 51133398229021) (lf 6936651389728249266190) (lf 51133398229021) (lf 51133398229021)) (lf 3383707))) (node (node (node (lf 7158066364012550996100) (lf 3260743) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127005338443943) (lf 98967589650476) (lf 127005338443943) (lf 127005338443943)) (node (lf 97926681079912863791333380) (lf 1130524462816133142) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 136905372803273) (lf 972859989193064470) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 918828891447050372) (lf 3539325) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 6936768500368374268044) (lf 113261912113206) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14832738445) (lf 1130512370469748792) (lf 14832738445) (lf 14832738445)) (node (lf 16175194319) (lf 990895278423507004) (lf 16175194319) (lf 16175194319))) (node (node (lf 100615985488019) (lf 14362386518) (lf 100615985488019) (lf 100615985488019)) (node (lf 1482805) (lf 136354072559706) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 8117243009348296425484) (lf 1761367) (lf 1761367)) (lf 8121032761)) (node (node (lf 34636831121431) (lf 17046683676) (lf 34636831121431) (lf 34636831121431)) (node (lf 1116994424494424216) (lf 1130491476795719692) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 52232909873183) (lf 747675609777618958) (lf 52232909873183) (lf 52232909873183)) (lf 3260687))) (node (node (node (lf 1368199) (lf 3277145) (lf 1368199) (lf 1368199)) (node (lf 3825541157) (lf 8412526041208705155118) (lf 3825541157) (lf 3825541157)) (node (lf 8486430125394151096454) (lf 124805307940896) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1941731) (lf 8117423164328507850784) (lf 1941731) (lf 1941731))) (node (node (lf 7600842263877932630150) (lf 125351036682247) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 91277957943849737030778894) (lf 117660227125306) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 13893214409) (lf 124807186989116) (lf 13893214409) (lf 13893214409)) (lf 1085498367919587504)) (node (node (lf 5972893717) (lf 17046683655) (lf 5972893717) (lf 5972893717)) (node (lf 103915996881045) (lf 139654620758136) (lf 103915996881045) (lf 103915996881045)) (node (lf 118761685827734) (lf 7010555458514021908492) (lf 118761685827734) (lf 118761685827734)) (lf 1007675)) (node (node (lf 855771900802154638) (lf 94568603549726) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 68723570860061) (lf 1044959917515800588) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876195) (lf 6493974571253223391252) (lf 1876195) (lf 1876195)) (lf 3277083))) (node (node (node (lf 1646725) (lf 3506533) (lf 1646725) (lf 1646725)) (node (lf 1400875) (lf 139649654702126) (lf 1400875) (lf 1400875)) (node (lf 14564270277) (lf 1022418281623388198) (lf 14564270277) (lf 14564270277)) (node (lf 7584194637) (lf 8560081973902582349860) (lf 7584194637) (lf 7584194637))) (node (node (lf 1187981) (lf 11678031918) (lf 1187981) (lf 1187981)) (node (lf 62125695688749) (lf 9298140900131284402234) (lf 62125695688749) (lf 62125695688749)) (node (lf 1728595) (lf 1022435875957178438) (lf 1728595) (lf 1728595)) (lf 1859795)) (node (node (lf 6107160605) (lf 1117018060839911524) (lf 6107160605) (lf 6107160605)) (node (lf 93696104730988573316399126) (lf 9371927887421373104206) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1777865) (lf 8117450174931155845132) (lf 1777865) (lf 1777865)) (lf 115457101795695841518534718)) (node (node (lf 2885984291) (lf 126454441230366) (lf 2885984291) (lf 2885984291)) (node (lf 34638576148511) (lf 1022435872199081998) (lf 34638576148511) (lf 34638576148511)) (node (lf 9003074083391570215076) (lf 8117396136133673811988) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3440941)))) (node (node (node (node (lf 1204357) (lf 3391803) (lf 1204357) (lf 1204357)) (node (lf 8412490009117514285188) (lf 8855419026968287068190) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1144019321196232862) (lf 1022407285433204758) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 108807751488355205353373736) (lf 8560009908611962896406) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 42333143965709) (lf 3506547) (lf 42333143965709) (lf 42333143965709)) (node (lf 59926403915789) (lf 8486529193584326639668) (lf 59926403915789) (lf 59926403915789)) (node (lf 51132458688581) (lf 1022435874480783408) (lf 51132458688581) (lf 51132458688581)) (node (lf 7584211047) (lf 7969840217733447778360) (lf 7584211047) (lf 7584211047))) (node (node (lf 12147925139) (lf 12214919222) (lf 12147925139) (lf 12147925139)) (node (lf 3557187619) (lf 136353267253326) (lf 3557187619) (lf 3557187619)) (node (lf 14832836757) (lf 5903624713299868942348) (lf 14832836757) (lf 14832836757)) (lf 8523817079)) (node (node (lf 51131384602653) (lf 12214255644) (lf 51131384602653) (lf 51131384602653)) (node (lf 101717107974313) (lf 9298240002412830916708) (lf 101717107974313) (lf 101717107974313)) (node (lf 1810651) (lf 8559964868217642598414) (lf 1810651) (lf 1810651)) (lf 3260681))) (node (node (node (lf 565253) (lf 3440973) (lf 565253) (lf 565253)) (node (lf 127005875364007) (lf 112161729380396) (lf 127005875364007) (lf 127005875364007)) (node (lf 8412634141899923931268) (lf 1022407286104293408) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8855486620552901755048) (lf 8117306070738196004896) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 43433863667727) (lf 3441023) (lf 43433863667727) (lf 43433863667727)) (node (lf 8707709974640019669132) (lf 136351656640566) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 43435743043599) (lf 1130524465097834552) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040911023) (lf 990896377935134782) (lf 16040911023) (lf 16040911023))) (node (node (lf 6715326495144419672198) (lf 15301910628) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 33538661720085) (lf 131956697071716) (lf 33538661720085) (lf 33538661720085)) (node (lf 47834326425623) (lf 6789122472035066576908) (lf 47834326425623) (lf 47834326425623)) (lf 136905641238713)) (node (node (lf 2080563215) (lf 1026933971449659420) (lf 2080563215) (lf 2080563215)) (node (lf 103916399648939) (lf 1022413881831981068) (lf 103916399648939) (lf 103916399648939)) (node (lf 69825364418591) (lf 8117396132835138928654) (lf 69825364418591) (lf 69825364418591)) (lf 3227925))) (node (node (node (lf 335889) (lf 3391835) (lf 335889) (lf 335889)) (node (lf 7046897705) (lf 7600896323561772761134) (lf 7046897705) (lf 7046897705)) (node (lf 1646665) (lf 1022413883442593828) (lf 1646665) (lf 1646665)) (node (lf 1958115) (lf 8560172043696106668064) (lf 1958115) (lf 1958115))) (node (node (lf 1140973581) (lf 131948911755271) (lf 1140973581) (lf 1140973581)) (node (lf 97318524477583) (lf 131953878499386) (lf 97318524477583) (lf 97318524477583)) (node (lf 16174932169) (lf 1022424880303865918) (lf 16174932169) (lf 16174932169)) (lf 974947)) (node (node (lf 10268893333) (lf 963883579015348302) (lf 10268893333) (lf 10268893333)) (node (lf 9002839869819446395028) (lf 9298239989218691383372) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1549287205854838808) (lf 7969822179145682452492) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 2056379)) (node (node (lf 104464276177038) (lf 100066161770526) (lf 104464276177038) (lf 104464276177038)) (node (lf 68723570745373) (lf 1022405085873045518) (lf 68723570745373) (lf 68723570745373)) (node (lf 1876069) (lf 7969714097152671875092) (lf 1876069) (lf 1876069)) (lf 3244321))) (node (node (node (lf 1384601) (lf 3424615) (lf 1384601) (lf 1384601)) (node (lf 3959808043) (lf 8855473078959908634670) (lf 3959808043) (lf 3959808043)) (node (lf 15638143177) (lf 1130507971215212582) (lf 15638143177) (lf 15638143177)) (node (lf 7315693613) (lf 8117423166527531106340) (lf 7315693613) (lf 7315693613))) (node (node (lf 1204243) (lf 963865986695086126) (lf 1204243) (lf 1204243)) (node (lf 97318524526761) (lf 9298239979323086733370) (lf 97318524526761) (lf 97318524526761)) (node (lf 1794259) (lf 1044959921408114758) (lf 1794259) (lf 1794259)) (lf 2007157)) (node (node (lf 10404368998033204068362) (lf 1144052852877934716) (lf 10404368998033204068362) (lf 10404368998033204068362)) (node (lf 101717107859607) (lf 9372062995410194464846) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711884953) (lf 972854491634925580) (lf 16711884953) (lf 16711884953)) (lf 140204511707326)) (node (node (lf 11476983971) (lf 139648580960286) (lf 11476983971) (lf 11476983971)) (node (lf 69823216672799) (lf 1044959917650018318) (lf 69823216672799) (lf 69823216672799)) (node (lf 108203214782563847118798886) (lf 8117414150532183326740) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3457327)))) (node (node (node (node (lf 1204359) (lf 3309887) (lf 1204359) (lf 1204359)) (node (lf 1368103) (lf 8486529181489698734110) (lf 1368103) (lf 1368103)) (node (lf 13356277955) (lf 1130500273559961622) (lf 13356277955) (lf 13356277955)) (node (lf 132506789404841) (lf 8117396137233185439766) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 81000834017446539126980612) (lf 3187075) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103915728511147) (lf 8855473082258443518004) (lf 103915728511147) (lf 103915728511147)) (node (lf 12249124504285601153092) (lf 124806381682736) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 8523735143) (lf 8117423177522647384120) (lf 8523735143) (lf 8523735143))) (node (node (lf 47832447049751) (lf 1135007170716205110) (lf 47832447049751) (lf 47832447049751)) (node (lf 12550840499) (lf 125358687682646) (lf 12550840499) (lf 12550840499)) (node (lf 16443482261) (lf 7969660049559096819724) (lf 16443482261) (lf 16443482261)) (lf 8523800679)) (node (node (lf 51131384569869) (lf 13825064988) (lf 51131384569869) (lf 51131384569869)) (node (lf 136901614297241) (lf 9298240003512342544486) (lf 136901614297241) (lf 136901614297241)) (node (lf 1810637) (lf 7010483402019495477262) (lf 1810637) (lf 1810637)) (lf 3195149))) (node (node (node (lf 1613957) (lf 3408207) (lf 1613957) (lf 1613957)) (node (lf 8486322024707362447494) (lf 125355869110316) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 98531217785703672605851654) (lf 1022420480244023328) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 909421) (lf 792721501656055840) (lf 909421) (lf 909421))) (node (node (lf 81605370723245044522893318) (lf 95666437472284) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 26941189316623) (lf 9150548930943806783542) (lf 26941189316623) (lf 26941189316623)) (node (lf 100949364644899552838074382) (lf 1022421581634715708) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1974385) (lf 1044956066809102428) (lf 1974385) (lf 1974385))) (node (node (lf 7896026205551422750854) (lf 16107217008) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 103916265447603) (lf 131956831289446) (lf 103916265447603) (lf 103916265447603)) (node (lf 103367511432038389123694614) (lf 720652912501719052) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 136905574121656)) (node (node (lf 6375596047) (lf 1135024762163740700) (lf 6375596047) (lf 6375596047)) (node (lf 1126003273486450858) (lf 1022424876948422668) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1810649) (lf 8117423154432903200782) (lf 1810649) (lf 1810649)) (lf 3162391))) (node (node (node (lf 1106053) (lf 3342685) (lf 1106053) (lf 1106053)) (node (lf 15637749927) (lf 113261375242286) (lf 15637749927) (lf 15637749927)) (node (lf 5973286981) (lf 1022424878559035428) (lf 5973286981) (lf 5973286981)) (node (lf 1859787) (lf 990879885260718112) (lf 1859787) (lf 1859787))) (node (node (lf 3288473613) (lf 10604306462) (lf 3288473613) (lf 3288473613)) (node (lf 131404458745999) (lf 9150503897146556252218) (lf 131404458745999) (lf 131404458745999)) (node (lf 1679561) (lf 1130524465500487742) (lf 1679561) (lf 1679561)) (lf 111830139851395718072385586)) (node (node (lf 10805780629) (lf 1135024762902249558) (lf 10805780629) (lf 10805780629)) (node (lf 34638441930791) (lf 8043744299713359953998) (lf 34638441930791) (lf 34638441930791)) (node (lf 1549304248486395928) (lf 7305757406889440149516) (lf 1549304248486395928) (lf 1549304248486395928)) (lf 114852565098911132447113276)) (node (node (lf 1297054836638056472) (lf 9150422816960100646942) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 139100905971885) (lf 1130494775464869902) (lf 139100905971885) (lf 139100905971885)) (node (lf 107598678076771388835266596) (lf 6936714443421567451156) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3309861))) (node (node (node (lf 1138699) (lf 3309929) (lf 1138699) (lf 1138699)) (node (lf 11611234443) (lf 102266661453876) (lf 11611234443) (lf 11611234443)) (node (lf 6107553867) (lf 1022435873809694758) (lf 6107553867) (lf 6107553867)) (node (lf 16175177957) (lf 7010591501604692099110) (lf 16175177957) (lf 16175177957))) (node (node (lf 10134659219) (lf 1080959577006932014) (lf 10134659219) (lf 10134659219)) (node (lf 132503030849681) (lf 119860458373196) (lf 132503030849681) (lf 132503030849681)) (node (lf 14430134467) (lf 1044959922616074328) (lf 14430134467) (lf 14430134467)) (lf 8389566517)) (node (node (lf 6241394717) (lf 981871586225405980) (lf 6241394717) (lf 6241394717)) (node (lf 855785096552530070) (lf 9371927891819419615318) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 104576584825608357357961290) (lf 5903624714399380570126) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 8523817073)) (node (node (lf 55528894275619) (lf 8043708244528061857822) (lf 55528894275619) (lf 55528894275619)) (node (lf 105015911309471) (lf 1022408384810631188) (lf 105015911309471) (lf 105015911309471)) (node (lf 1071984270166999206) (lf 855765299369590804) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3309873))))) (node (node (node (node (node (lf 548871) (lf 3473719) (lf 548871) (lf 548871)) (node (lf 99517413499043) (lf 9371873817837565493278) (lf 99517413499043) (lf 99517413499043)) (node (lf 105015642808479) (lf 1022425976996937748) (lf 105015642808479) (lf 105015642808479)) (node (lf 66527500755045) (lf 8560280123490093989908) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 11476770955) (lf 3539307) (lf 11476770955) (lf 11476770955)) (node (lf 12550758539) (lf 125356405981236) (lf 12550758539) (lf 12550758539)) (node (lf 13893198019) (lf 1044959919260631078) (lf 13893198019) (lf 13893198019)) (node (lf 15906676941) (lf 8117414165925346115632) (lf 15906676941) (lf 15906676941))) (node (node (lf 945853788350218387) (lf 12080701492) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 8855234388183685070992) (lf 138552156323916) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14564352197) (lf 5534662810227242549260) (lf 14564352197) (lf 14564352197)) (lf 16712114357)) (node (node (lf 6241361933) (lf 11677319196) (lf 6241361933) (lf 6241361933)) (node (lf 31339772813337) (lf 8486529214475047567450) (lf 31339772813337) (lf 31339772813337)) (node (lf 137453652033738) (lf 5903633721598635327502) (lf 137453652033738) (lf 137453652033738)) (lf 3416479))) (node (node (node (lf 1335443) (lf 3342661) (lf 1335443) (lf 1335443)) (node (lf 88859811120682653817520134) (lf 9372062969021915398174) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1613893) (lf 1130512368188047382) (lf 1613893) (lf 1613893)) (node (lf 132506789388457) (lf 846759199626461206) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 112711552868493) (lf 3441021) (lf 112711552868493) (lf 112711552868493)) (node (lf 103915728511117) (lf 102266795671606) (lf 103915728511117) (lf 103915728511117)) (node (lf 112713566560397) (lf 1022421581366280248) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449731119) (lf 7969885255928744820796) (lf 7449731119) (lf 7449731119))) (node (node (lf 118207768879251) (lf 13691297868) (lf 118207768879251) (lf 118207768879251)) (node (lf 12282388627) (lf 125358956118106) (lf 12282388627) (lf 12282388627)) (node (lf 1098997070428668052) (lf 6789077436038792790028) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 7986667575)) (node (node (lf 4228128799) (lf 16107044892) (lf 4228128799) (lf 4228128799)) (node (lf 1116994424628740248) (lf 1022398488668962828) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 69825364451415) (lf 7010501416418004992014) (lf 69825364451415) (lf 69825364451415)) (lf 3162383))) (node (node (node (lf 581639) (lf 3178841) (lf 581639) (lf 581639)) (node (lf 3825541159) (lf 139649520484396) (lf 3825541159) (lf 3825541159)) (node (lf 127007486173379) (lf 1022435873407041568) (lf 127007486173379) (lf 127007486173379)) (node (lf 614443) (lf 8117414157129253093408) (lf 614443) (lf 614443))) (node (node (lf 113811198828687) (lf 1089564) (lf 113811198828687) (lf 113811198828687)) (node (lf 34637770711055) (lf 9372026953419035902006) (lf 34637770711055) (lf 34637770711055)) (node (lf 113813078204559) (lf 1022435875286089788) (lf 113813078204559) (lf 113813078204559)) (lf 16175177961)) (node (node (lf 5972893719) (lf 16912539772) (lf 5972893719) (lf 5972893719)) (node (lf 103916265447589) (lf 138554572243056) (lf 103916265447589) (lf 103916265447589)) (node (lf 118761685926086) (lf 738667311011233804) (lf 118761685926086) (lf 118761685926086)) (lf 1024123)) (node (node (lf 105014166282391) (lf 1080990361923141660) (lf 105014166282391) (lf 105014166282391)) (node (lf 68723570860085) (lf 76972458491916) (lf 68723570860085) (lf 68723570860085)) (node (lf 1859683) (lf 6789077440436839301140) (lf 1859683) (lf 1859683)) (lf 3326231))) (node (node (node (lf 1187973) (lf 3391845) (lf 1187973) (lf 1187973)) (node (lf 15637815465) (lf 131953073193006) (lf 15637815465) (lf 15637815465)) (node (lf 14564270279) (lf 124805576376356) (lf 14564270279) (lf 14564270279)) (node (lf 1941613) (lf 6936768495413189017636) (lf 1941613) (lf 1941613))) (node (node (lf 1187983) (lf 1116987274514333740) (lf 1187983) (lf 1187983)) (node (lf 8781505959783715618958) (lf 9298122885732774887482) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1974473) (lf 1022438074846249028) (lf 1974473) (lf 1974473)) (lf 2056419)) (node (node (lf 14564139161) (lf 1117012563281772634) (lf 14564139161) (lf 14564139161)) (node (lf 34638307581975) (lf 9371909873022863589454) (lf 34638307581975) (lf 34638307581975)) (node (lf 16711885015) (lf 7231979437793722482700) (lf 16711885015) (lf 16711885015)) (lf 9335178535360133824700)) (node (node (lf 10805829777) (lf 117658348077086) (lf 10805829777) (lf 10805829777)) (node (lf 138551150149804) (lf 1022424877082640398) (lf 138551150149804) (lf 138551150149804)) (node (lf 9003074085041039229092) (lf 8117360107336654782484) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3309863)))) (node (node (node (node (lf 548899) (lf 3277113) (lf 548899) (lf 548899)) (node (lf 125905692598437) (lf 9150548917749667250206) (lf 125905692598437) (lf 125905692598437)) (node (lf 860289795624386718) (lf 124804502634516) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 66528037642341) (lf 7010483406417541988374) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 909820592747806859) (lf 3359091) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 26941055082509) (lf 138550545711156) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698504331) (lf 1022424879364341808) (lf 14698504331) (lf 14698504331)) (node (lf 15906480301) (lf 8560145030894435418160) (lf 15906480301) (lf 15906480301))) (node (node (lf 83417800140907063963435012) (lf 1116991672560844852) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1466419) (lf 125358150811726) (lf 1466419) (lf 1466419)) (node (lf 14161584277) (lf 6936615359831718608908) (lf 14161584277) (lf 14161584277)) (lf 2007269)) (node (node (lf 51129505521685) (lf 12080021532) (lf 51129505521685) (lf 51129505521685)) (node (lf 94300641405253634983526424) (lf 9372081016405773746266) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 68725718605853) (lf 7010438366023221690382) (lf 68725718605853) (lf 68725718605853)) (lf 3178761))) (node (node (node (lf 106501) (lf 3293511) (lf 106501) (lf 106501)) (node (lf 127005875314855) (lf 100067101294636) (lf 127005875314855) (lf 127005875314855)) (node (lf 13758931139) (lf 124804636852246) (lf 13758931139) (lf 13758931139)) (node (lf 136905372803241) (lf 990874387702579222) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 918828891648401540) (lf 3359103) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8707709976289488486564) (lf 117659958689846) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15906480269) (lf 972878681226281016) (lf 15906480269) (lf 15906480269)) (node (lf 16175194287) (lf 8560280145480326545468) (lf 16175194287) (lf 16175194287))) (node (node (lf 118208171532435) (lf 14362402902) (lf 118208171532435) (lf 118208171532435)) (node (lf 33538930286629) (lf 138553095848026) (lf 33538930286629) (lf 33538930286629)) (node (lf 52232775721031) (lf 675616916227932172) (lf 52232775721031) (lf 52232775721031)) (lf 8120901689)) (node (node (lf 52229017165847) (lf 1144026463994478620) (lf 52229017165847) (lf 52229017165847)) (node (lf 4228358203) (lf 1022407284762116108) (lf 4228358203) (lf 4228358203)) (node (lf 69825364451359) (lf 792711606051405838) (lf 69825364451359) (lf 69825364451359)) (lf 3293455))) (node (node (node (lf 1630343) (lf 3293529) (lf 1630343) (lf 1630343)) (node (lf 7046766629) (lf 100067235512366) (lf 7046766629) (lf 7046766629)) (node (lf 8486466154191170060422) (lf 137999447474208) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2056429) (lf 855771896439357472) (lf 2056429) (lf 2056429))) (node (node (lf 7600842271574581174406) (lf 125353386082332) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 97318524510375) (lf 119859250413626) (lf 97318524510375) (lf 97318524510375)) (node (lf 1695949) (lf 138001326522428) (lf 1695949) (lf 1695949)) (lf 958563)) (node (node (lf 3825475609) (lf 17046757502) (lf 3825475609) (lf 3825475609)) (node (lf 6936804533563976614036) (lf 139654889193596) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 118211594469526) (lf 8117360102938608271372) (lf 118211594469526) (lf 118211594469526)) (lf 2072827)) (node (node (lf 87971601760398) (lf 95668115193886) (lf 87971601760398) (lf 87971601760398)) (node (lf 33538661785629) (lf 1022398488803180558) (lf 33538661785629) (lf 33538661785629)) (node (lf 1892579) (lf 6789122476433113088020) (lf 1892579) (lf 1892579)) (lf 3473693))) (node (node (node (lf 1253521) (lf 3539301) (lf 1253521) (lf 1253521)) (node (lf 3154485291) (lf 8486430111093989425198) (lf 3154485291) (lf 3154485291)) (node (lf 15638012101) (lf 1022420480646676518) (lf 15638012101) (lf 15638012101)) (node (lf 7584194605) (lf 6936804524210208047140) (lf 7584194605) (lf 7584194605))) (node (node (lf 11879587985) (lf 11678048302) (lf 11879587985) (lf 11879587985)) (node (lf 11215841098488869093392) (lf 9371927876426256826426) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6107619411) (lf 1022438074980466758) (lf 6107619411) (lf 6107619411)) (lf 1859763)) (node (node (lf 6107389981) (lf 1144040758250029158) (lf 6107389981) (lf 6107389981)) (node (lf 105015777091763) (lf 8486529207877977800782) (lf 105015777091763) (lf 105015777091763)) (node (lf 2040025) (lf 8117459182130410602508) (lf 2040025) (lf 2040025)) (lf 17114808558)) (node (node (lf 87650737709102135901454371) (lf 131951999451166) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 69823216705591) (lf 1022438071222370318) (lf 69823216705591) (lf 69823216705591)) (node (lf 1892455) (lf 828743701605318676) (lf 1892455) (lf 1892455)) (lf 3457325)))) (node (node (node (node (lf 1335429) (lf 3440955) (lf 1335429) (lf 1335429)) (node (lf 8412526037914533249156) (lf 9150566932148176764958) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1144019320927797406) (lf 1022408384944848918) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 132506789404901) (lf 6936714444521079078934) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 42334217805837) (lf 3252619) (lf 42334217805837) (lf 42334217805837)) (node (lf 90673421238059478307651620) (lf 8855464075059188760628) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 42336231399437) (lf 1022438073504071728) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523751535) (lf 8117414170323392626744) (lf 8523751535) (lf 8523751535))) (node (node (lf 12147957909) (lf 963870384875814966) (lf 12147957909) (lf 12147957909)) (node (lf 3557187603) (lf 138552290541646) (lf 3557187603) (lf 3557187603)) (node (lf 14564237461) (lf 6493920523659648335884) (lf 14564237461) (lf 14564237461)) (lf 8121147495)) (node (node (lf 33537050976269) (lf 12482723868) (lf 33537050976269) (lf 33537050976269)) (node (lf 101717107974297) (lf 9372026978707803340900) (lf 101717107974297) (lf 101717107974297)) (node (lf 14832853197) (lf 6493974567954688507918) (lf 14832853197) (lf 14832853197)) (lf 3293449))) (node (node (node (lf 1155205) (lf 3457357) (lf 1155205) (lf 1155205)) (node (lf 6715398561535624495238) (lf 113261241024556) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1630279) (lf 1022408385615937568) (lf 1630279) (lf 1630279)) (node (lf 9150634525732254580904) (lf 8117315077937450762272) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 81604190059559036492267526) (lf 3473791) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 8707709976289488437388) (lf 138550679928886) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 52232104501263) (lf 124806918553656) (lf 52232104501263) (lf 52232104501263)) (node (lf 17114718415) (lf 8560280146579838173246) (lf 17114718415) (lf 17114718415))) (node (node (lf 7895918115861830975622) (lf 15301927012) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 93091568025198314593337380) (lf 136354743648356) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 52232641372183) (lf 6936696424625011425292) (lf 52232641372183) (lf 52232641372183)) (lf 136905641107641)) (node (node (lf 4228112407) (lf 1035941170838618140) (lf 4228112407) (lf 4228112407)) (node (lf 9224227824150620029098) (lf 1022418279878557708) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 69825364353055) (lf 828740403070435342) (lf 69825364353055) (lf 69825364353055)) (lf 3277077))) (node (node (node (lf 598033) (lf 3440987) (lf 598033) (lf 598033)) (node (lf 11342766245) (lf 9297996778346138517550) (lf 11342766245) (lf 11342766245)) (node (lf 4899528773) (lf 1022418281489170468) (lf 4899528773) (lf 4899528773)) (node (lf 2056431) (lf 8117459193125526880288) (lf 2056431) (lf 2056431))) (node (node (lf 2214731791) (lf 136348368306204) (lf 2214731791) (lf 2214731791)) (node (lf 105015240155279) (lf 136351925076026) (lf 105015240155279) (lf 105015240155279)) (node (lf 1974479) (lf 1022425979815510078) (lf 1974479) (lf 1974479)) (lf 974899)) (node (node (lf 10805780631) (lf 981902375571374166) (lf 10805780631) (lf 10805780631)) (node (lf 9002857884217955877012) (lf 9372026965513663807564) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1549304248486510616) (lf 8117396131735627300876) (lf 1549304248486510616) (lf 1549304248486510616)) (lf 2072701)) (node (node (lf 1318945) (lf 8412535039611866890270) (lf 1318945) (lf 1318945)) (node (lf 103916399665325) (lf 1130491476929937422) (lf 103916399665325) (lf 103916399665325)) (node (lf 57731139018789) (lf 8117288049742616723476) (lf 57731139018789) (lf 57731139018789)) (lf 3277089))) (node (node (node (lf 1646745) (lf 3457383) (lf 1646745) (lf 1646745)) (node (lf 11745468587) (lf 100067638165556) (lf 11745468587) (lf 11745468587)) (node (lf 1663051) (lf 1022424878693253158) (lf 1663051) (lf 1663051)) (node (lf 8389501005) (lf 990882084283973668) (lf 8389501005) (lf 8389501005))) (node (node (lf 1543675923) (lf 981880385204600878) (lf 1543675923) (lf 1543675923)) (node (lf 97318524526737) (lf 9372062984415078187066) (lf 97318524526737) (lf 97318524526737)) (node (lf 1728707) (lf 1022438076188426328) (lf 1728707) (lf 1728707)) (lf 8389599349)) (node (node (lf 2214830101) (lf 810734797835190300) (lf 2214830101) (lf 2214830101)) (node (lf 105015642841239) (lf 9372081009808703979598) (lf 105015642841239) (lf 105015642841239)) (node (lf 1794139) (lf 990868890144440332) (lf 1794139) (lf 1794139)) (lf 140204511707326)) (node (node (lf 12013854883) (lf 8855355976573503766558) (lf 12013854883) (lf 12013854883)) (node (lf 69823216607263) (lf 1022399588717477908) (lf 69823216607263) (lf 69823216607263)) (node (lf 108203214782563297027211302) (lf 846758100114833428) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3178801)))) (node (node (node (node (lf 1335431) (lf 3350935) (lf 1335431) (lf 1335431)) (node (lf 56628003266595) (lf 9150611968144450551838) (lf 56628003266595) (lf 56628003266595)) (node (lf 13624713411) (lf 1022418280549646358) (lf 13624713411) (lf 13624713411)) (node (lf 136904835915977) (lf 828744801116946454) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 81000834017453136196747268) (lf 3219847) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 95119232770189) (lf 9150620987438333214772) (lf 95119232770189) (lf 95119232770189)) (node (lf 12249124496039062568972) (lf 138000521216048) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7449927759) (lf 990893079400251448) (lf 7449927759) (lf 7449927759))) (node (node (lf 84022336846697872777953286) (lf 1144014369970962486) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12148170915) (lf 131955757547606) (lf 12148170915) (lf 12148170915)) (node (lf 16443285653) (lf 8117234002149041668108) (lf 16443285653) (lf 16443285653)) (lf 8523800663)) (node (node (lf 85837127663781805736230924) (lf 14362001436) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 136901614280873) (lf 9298276032309361573990) (lf 136901614280873) (lf 136901614280873)) (node (lf 2072797) (lf 8117288046444081840142) (lf 2072797) (lf 2072797)) (lf 3244301))) (node (node (node (lf 1105927) (lf 3440975) (lf 1105927) (lf 1105927)) (node (lf 8486322024707295297670) (lf 126455380754476) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 98531217821732469624815622) (lf 1130506871300915232) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 893027) (lf 6936804522011184791584) (lf 893027) (lf 893027))) (node (node (lf 96216999387275) (lf 95666571690012) (lf 96216999387275) (lf 96216999387275)) (node (lf 34637904994319) (lf 9150566945342316298294) (lf 34637904994319) (lf 34637904994319)) (node (lf 13893197967) (lf 1022424880169648188) (lf 13893197967) (lf 13893197967)) (lf 7584161841)) (node (node (lf 1253401) (lf 16107233392) (lf 1253401) (lf 1253401)) (node (lf 101716973740197) (lf 136354877866086) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441748167) (lf 8560009903114404757516) (lf 119311441748167) (lf 119311441748167)) (lf 136905573990584)) (node (node (lf 6375858207) (lf 1144031961552699420) (lf 6375858207) (lf 6375858207)) (node (lf 1126004372998078634) (lf 1022425976460066828) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 14832836769) (lf 855762000834707470) (lf 14832836769) (lf 14832836769)) (lf 3211543))) (node (node (node (lf 1187975) (lf 3318163) (lf 1187975) (lf 1187975)) (node (lf 11879653541) (lf 117659421818926) (lf 11879653541) (lf 11879653541)) (node (lf 7047028805) (lf 1022425978070679588) (lf 7047028805) (lf 7047028805)) (node (lf 1859755) (lf 8560280130087163756576) (lf 1859755) (lf 1859755))) (node (node (lf 3288604689) (lf 783720902088310828) (lf 3288604689) (lf 3288604689)) (node (lf 7010555477762724118670) (lf 9371864826031473524794) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16174915785) (lf 124807321206846) (lf 16174915785) (lf 16174915785)) (lf 2056437)) (node (node (lf 12416393365) (lf 1144031962157006934) (lf 12416393365) (lf 12416393365)) (node (lf 34638441930775) (lf 8412679181188222074958) (lf 34638441930775) (lf 34638441930775)) (node (lf 1777879) (lf 7969840193544191967244) (lf 1777879) (lf 1777879)) (lf 1139548161054703836)) (node (node (lf 1297054836638056464) (lf 9297996769550045495326) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 103916332548268) (lf 1022413881966198798) (lf 103916332548268) (lf 103916332548268)) (node (lf 134705812644005) (lf 7010510426915794632724) (lf 134705812644005) (lf 134705812644005)) (lf 3162407))) (node (node (node (lf 1006739467) (lf 3359083) (lf 1006739467) (lf 1006739467)) (node (lf 11745452195) (lf 112162266251316) (lf 11745452195) (lf 11745452195)) (node (lf 13893214411) (lf 1022438072832983078) (lf 13893214411) (lf 13893214411)) (node (lf 16980517101) (lf 7231979452087373643814) (lf 16980517101) (lf 16980517101))) (node (node (lf 12013707411) (lf 1116988374025961518) (lf 12013707411) (lf 12013707411)) (node (lf 132503030833321) (lf 125358016593996) (lf 132503030833321) (lf 132503030833321)) (node (lf 14430134419) (lf 124809334472796) (lf 14430134419) (lf 14430134419)) (lf 7852564533)) (node (node (lf 1946329101) (lf 1144001175226662940) (lf 1946329101) (lf 1946329101)) (node (lf 828762948696850582) (lf 9150611998930776129622) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1126020867820241098) (lf 6493920524759159963662) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 8389599345)) (node (node (lf 55528894341157) (lf 8486430102297896402974) (lf 55528894341157) (lf 55528894341157)) (node (lf 140200551866551) (lf 1022413882368851988) (lf 140200551866551) (lf 140200551866551)) (node (lf 1044962122311188646) (lf 8117459186528457113620) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3375413))))) (node (node (node (node (node (lf 155659) (lf 3522871) (lf 155659) (lf 155659)) (node (lf 125905692565667) (lf 8043744273325080887326) (lf 125905692565667) (lf 125905692565667)) (node (lf 140200551833775) (lf 1022435872601735188) (lf 140200551833775) (lf 140200551833775)) (node (lf 57731273498697) (lf 6493974572352735019030) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 13624254603) (lf 3285391) (lf 13624254603) (lf 13624254603)) (node (lf 1417261) (lf 126455917625396) (lf 1417261) (lf 1417261)) (node (lf 14698537163) (lf 1022418282294476848) (lf 14698537163) (lf 14698537163)) (node (lf 15906676909) (lf 846773493277622320) (lf 15906676909) (lf 15906676909))) (node (node (lf 1220629) (lf 963869285229969460) (lf 1220629) (lf 1220629)) (node (lf 1080961229026328720) (lf 139651667968076) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14564352149) (lf 5903597691702104670220) (lf 14564352149) (lf 14564352149)) (lf 16980549861)) (node (node (lf 6241624093) (lf 1026916379263352860) (lf 6241624093) (lf 6241624093)) (node (lf 66524279136309) (lf 9150621008329054142554) (lf 66524279136309) (lf 66524279136309)) (node (lf 1810525) (lf 6493929531958414721038) (lf 1810525) (lf 1810525)) (lf 3482023))) (node (node (node (lf 1597587) (lf 3211591) (lf 1597587) (lf 1597587)) (node (lf 88859811120685952419553286) (lf 9372080983420424912926) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 55530505183301) (lf 1022435872735952918) (lf 55530505183301) (lf 55530505183301)) (node (lf 136904835899593) (lf 8117423158830949711894) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 774698310208405636) (lf 3473789) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 130304812916909) (lf 9297996782744185028662) (lf 130304812916909) (lf 130304812916909)) (node (lf 14832738501) (lf 1022424879901212728) (lf 14832738501) (lf 14832738501)) (node (lf 16175194343) (lf 891816086621175868) (lf 16175194343) (lf 16175194343))) (node (node (lf 100615985504407) (lf 13691314252) (lf 100615985504407) (lf 100615985504407)) (node (lf 12550824099) (lf 126458467762266) (lf 12550824099) (lf 12550824099)) (node (lf 1098999269451923604) (lf 7305586270103599759372) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 2039929)) (node (node (lf 6375612447) (lf 16643981340) (lf 6375612447) (lf 6375612447)) (node (lf 9150418326558640242840) (lf 1022399588180606988) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 52232909938719) (lf 7305649321597894688782) (lf 52232909938719) (lf 52232909938719)) (lf 3211535))) (node (node (node (lf 1171591) (lf 3211609) (lf 1171591) (lf 1171591)) (node (lf 7046766631) (lf 9372026947921477763116) (lf 7046766631) (lf 7046766631)) (node (lf 127008023044291) (lf 1022438072430329888) (lf 127008023044291) (lf 127008023044291)) (node (lf 109412288176133264657432618) (lf 846764697184600096) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 6420178585566483398790) (lf 1105948) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 91277957943850287122169894) (lf 112162668904506) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 131405532684431) (lf 1130522266342981692) (lf 131405532684431) (lf 131405532684431)) (lf 16175177905)) (node (node (lf 2214797333) (lf 17046683653) (lf 2214797333) (lf 2214797333)) (node (lf 103916265447573) (lf 139654083887216) (lf 103916265447573) (lf 103916265447573)) (node (lf 118761685926038) (lf 8117315066942334484492) (lf 118761685926038) (lf 118761685926038)) (lf 1040507)) (node (node (lf 105014166282383) (lf 1117019159478976540) (lf 105014166282383) (lf 105014166282383)) (node (lf 33539064438813) (lf 124803965763596) (lf 33539064438813) (lf 33539064438813)) (node (lf 827491) (lf 8117243013746342936596) (lf 827491) (lf 827491)) (lf 3162395))) (node (node (node (lf 1253509) (lf 3424613) (lf 1253509) (lf 1253509)) (node (lf 15637881001) (lf 136351119769646) (lf 15637881001) (lf 15637881001)) (node (lf 15638012103) (lf 1044959919126413348) (lf 15638012103) (lf 15638012103)) (node (lf 7584194661) (lf 7010555471708161441828) (lf 7584194661) (lf 7584194661))) (node (node (lf 10805715085) (lf 810743599364210734) (lf 10805715085) (lf 10805715085)) (node (lf 8781505959233624260750) (lf 9371909862027747311674) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1974417) (lf 124807723860036) (lf 1974417) (lf 1974417)) (lf 2056403)) (node (node (lf 7969822190145161576596) (lf 1035953267547095140) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 93696104730989123407855654) (lf 9150566958536455831630) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 136903762043081) (lf 8117423153333391573004) (lf 136903762043081) (lf 136903762043081)) (lf 2089087)) (node (node (lf 88521290481808) (lf 119857371365406) (lf 88521290481808) (lf 88521290481808)) (node (lf 1564735) (lf 1022425976594284558) (lf 1564735) (lf 1564735)) (node (lf 8707908163813707907236) (lf 792714904586289172) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3375405)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309881) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125906229502117) (lf 9371909846634584522782) (lf 125906229502117) (lf 125906229502117)) (node (lf 1144019321196298414) (lf 1044959918052671508) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 108807751456828358694338600) (lf 8117288050842128351254) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1155085) (lf 3391859) (lf 1155085) (lf 1155085)) (node (lf 33538393350157) (lf 139650057355316) (lf 33538393350157) (lf 33538393350157)) (node (lf 8043708269824413548682) (lf 1022425978875985968) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9298240007367613317292) (lf 990888681353740336) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10182728842672787832836) (lf 1144013270325116980) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 3691421747) (lf 126457662455886) (lf 3691421747) (lf 3691421747)) (node (lf 14832836805) (lf 639588119208902668) (lf 14832836805) (lf 14832836805)) (lf 16443547829)) (node (node (lf 33537319477261) (lf 1035926877187244060) (lf 33537319477261) (lf 33537319477261)) (node (lf 11511308765289750265880) (lf 9150621013826612281444) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 68725718491165) (lf 8117243010447808053262) (lf 68725718491165) (lf 68725718491165)) (lf 3211529))) (node (node (node (lf 172037) (lf 3342663) (lf 172037) (lf 172037)) (node (lf 127005338427555) (lf 102266124582956) (lf 127005338427555) (lf 127005338427555)) (node (lf 13758963909) (lf 137998776385558) (lf 13758963909) (lf 13758963909)) (node (lf 9150666052579048063176) (lf 1044917583902130198) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1171471) (lf 3383707) (lf 1171471) (lf 1171471)) (node (lf 8707655931444491223180) (lf 119858981978166) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707854107422429315212) (lf 1022435875017654328) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114718439) (lf 8117459209618201296958) (lf 17114718439) (lf 17114718439))) (node (node (lf 118209782145171) (lf 14630821978) (lf 118209782145171) (lf 118209782145171)) (node (lf 33538930286613) (lf 139652607492186) (lf 33538930286613) (lf 33538930286613)) (node (lf 52232775720983) (lf 6125039685380314759180) (lf 52232775720983) (lf 52232775720983)) (lf 66527500640313)) (node (node (lf 34636831121423) (lf 963883575726948380) (lf 34636831121423) (lf 34636831121423)) (node (lf 94905178124558541550665770) (lf 1022408384273760268) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 69825364418639) (lf 8560081961807954444302) (lf 69825364418639) (lf 69825364418639)) (lf 3178773))) (node (node (node (lf 139271) (lf 3342681) (lf 139271) (lf 139271)) (node (lf 3825606697) (lf 8486322024702932336686) (lf 3825606697) (lf 3825606697)) (node (lf 8486466157489772093574) (lf 1044959918857977888) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1941707) (lf 7305793446681575456800) (lf 1941707) (lf 1941707))) (node (node (lf 7600842271574514024582) (lf 126450682527751) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 97318524510351) (lf 125356808634426) (lf 97318524510351) (lf 97318524510351)) (node (lf 16174932173) (lf 1044959920737026108) (lf 16174932173) (lf 16174932173)) (lf 958547)) (node (node (lf 5972959257) (lf 1117004866700378188) (lf 5972959257) (lf 5972959257)) (node (lf 9002857885867424759972) (lf 9371927886321861476428) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1777753) (lf 792710506539778060) (lf 1777753) (lf 1777753)) (lf 2089211)) (node (node (lf 104464343359638) (lf 98966650126366) (lf 104464343359638) (lf 104464343359638)) (node (lf 68723570810925) (lf 1022399588314824718) (lf 68723570810925) (lf 68723570810925)) (node (lf 1859779) (lf 6936696429023057936404) (lf 1859779) (lf 1859779)) (lf 3178785))) (node (node (node (lf 1384593) (lf 3359079) (lf 1384593) (lf 1384593)) (node (lf 3959791659) (lf 9298086850338686091310) (lf 3959791659) (lf 3959791659)) (node (lf 1777865) (lf 1130506871703568422) (lf 1777865) (lf 1777865)) (node (lf 8389501029) (lf 7010609514903689986084) (lf 8389501029) (lf 8389501029))) (node (node (lf 1319057) (lf 918829990421299246) (lf 1319057) (lf 1319057)) (node (lf 11216124826914795094032) (lf 8486529196882861523002) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 6107586627) (lf 124807858077766) (lf 6107586627) (lf 6107586627)) (lf 1728691)) (node (node (lf 6107389983) (lf 1144046255808168048) (lf 6107389983) (lf 6107389983)) (node (lf 105015777091751) (lf 9150611994532729618510) (lf 105015777091751) (lf 105015777091751)) (node (lf 1777817) (lf 891789698342109196) (lf 1777817) (lf 1777817)) (lf 140204511707326)) (node (node (lf 11208532131) (lf 136350046027806) (lf 11208532131) (lf 11208532131)) (node (lf 69823216705583) (lf 124804099981326) (lf 69823216705583) (lf 69823216705583)) (node (lf 57731273252903) (lf 7010609506107596963860) (lf 57731273252903) (lf 57731273252903)) (lf 3522861)))) (node (node (node (node (lf 1597573) (lf 3473723) (lf 1597573) (lf 1597573)) (node (lf 8412526040113556504708) (lf 9298140884738121613342) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4765294659) (lf 1130494776001740822) (lf 4765294659) (lf 4765294659)) (node (lf 136904835916005) (lf 792716004097916950) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 80999653353768227677749252) (lf 3424633) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 90673421238059478307651596) (lf 9150611980239078457396) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 51132458688525) (lf 1130524464560963632) (lf 51132458688525) (lf 51132458688525)) (node (lf 7584211023) (lf 846777891324133432) (lf 7584211023) (lf 7584211023))) (node (node (lf 810731505810817156) (lf 981884783385329718) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3959873587) (lf 139651802185806) (lf 3959873587) (lf 3959873587)) (node (lf 16443449493) (lf 6789068428839538032652) (lf 16443449493) (lf 16443449493)) (lf 8121147479)) (node (node (lf 51129237020685) (lf 1144016568389681180) (lf 51129237020685) (lf 51129237020685)) (node (lf 136901614297269) (lf 9298276031209849946212) (lf 136901614297269) (lf 136901614297269)) (node (lf 16980353243) (lf 6789122473134578204686) (lf 16980353243) (lf 16980353243)) (lf 3326217))) (node (node (node (lf 1220741) (lf 3490125) (lf 1220741) (lf 1220741)) (node (lf 8486285992611741450374) (lf 117659287601196) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 56630687948871) (lf 1022413883174158368) (lf 56630687948871) (lf 56630687948871)) (node (lf 9150666052579047833768) (lf 6936768493214165762080) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 81605370651179753903570950) (lf 3506559) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 1433647) (lf 139650191573046) (lf 1433647) (lf 1433647)) (node (lf 12322920488879339946054) (lf 138001058086968) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 17114718383) (lf 990900775981645894) (lf 17114718383) (lf 17114718383))) (node (node (lf 7896026202252887867526) (lf 15436128358) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 93091568025198314593337364) (lf 138553766936676) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103367511432038939215151174) (lf 7969714092754625363980) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 136904835801273)) (node (node (lf 6375596055) (lf 1144027563506122780) (lf 6375596055) (lf 6375596055)) (node (lf 1126004373065261234) (lf 1022420478901846028) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 12913288357382577635358) (lf 8117414147233648443406) (lf 12913288357382577635358) (lf 12913288357382577635358)) (lf 3293461))) (node (node (node (lf 598041) (lf 3473755) (lf 598041) (lf 598041)) (node (lf 11879653543) (lf 9371783754641110941742) (lf 11879653543) (lf 11879653543)) (node (lf 5973286983) (lf 1022420480512458788) (lf 5973286983) (lf 5973286983)) (node (lf 1958091) (lf 8560181050895361425440) (lf 1958091) (lf 1958091))) (node (node (lf 3288473615) (lf 136347495137287) (lf 3288473615) (lf 3288473615)) (node (lf 105015105904783) (lf 138550948364346) (lf 105015105904783) (lf 105015105904783)) (node (lf 1695889) (lf 1022435875420307518) (lf 1695889) (lf 1695889)) (lf 811091)) (node (node (lf 12416393367) (lf 1026938371710943318) (lf 12416393367) (lf 12416393367)) (node (lf 9002857885867424645268) (lf 9298276018015710412876) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12691900403601495359512) (lf 828739303558807564) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 8389566557)) (node (node (lf 10625473221738958618640) (lf 102265185058846) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 139100906021045) (lf 1022407284896333838) (lf 139100906021045) (lf 139100906021045)) (node (lf 107598678076773038304280644) (lf 720657310548230164) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3522851))) (node (node (node (lf 1646761) (lf 3506535) (lf 1646761) (lf 1646761)) (node (lf 11611234467) (lf 8043600170231632674868) (lf 11611234467) (lf 11611234467)) (node (lf 5302231115) (lf 1022425978204897318) (lf 5302231115) (lf 5302231115)) (node (lf 8389500973) (lf 8560081975002093977638) (lf 8389500973) (lf 8389500973))) (node (node (lf 172051) (lf 981880385338818606) (lf 172051) (lf 172051)) (node (lf 132503030849709) (lf 113263388508236) (lf 132503030849709) (lf 132503030849709)) (node (lf 1728659) (lf 124809066037336) (lf 1728659) (lf 1728659)) (lf 8121131109)) (node (node (lf 2214830093) (lf 837756396002066460) (lf 2214830093) (lf 2214830093)) (node (lf 105015642742935) (lf 9150566962934502342742) (lf 105015642742935) (lf 105015642742935)) (node (lf 6376104027) (lf 8560280119092047478796) (lf 6376104027) (lf 6376104027)) (lf 8523849849)) (node (node (lf 8338730055520019054755) (lf 9150503881753393463326) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 11732696719070832541726) (lf 1022405086275698708) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 131407143297191) (lf 8560136008302017871892) (lf 131407143297191) (lf 131407143297191)) (lf 3211569)))) (node (node (node (node (lf 1204363) (lf 3547567) (lf 1204363) (lf 1204363)) (node (lf 56628540203047) (lf 8855473070163815612446) (lf 56628540203047) (lf 56628540203047)) (node (lf 13624729795) (lf 1022420479572934678) (lf 13624729795) (lf 13624729795)) (node (lf 136904835915945) (lf 7010609507207108591638) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 81000834017453136398098436) (lf 3375485) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 103915460059277) (lf 9371981916323250487348) (lf 103915460059277) (lf 103915460059277)) (node (lf 12249124504285601153036) (lf 1044959919931719728) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7449927727) (lf 8117423179721670639676) (lf 7449927727) (lf 7449927727))) (node (node (lf 84023517438318590189256710) (lf 12483338298) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12148170899) (lf 136353804124246) (lf 12148170899) (lf 12148170899)) (node (lf 1098999269854691524) (lf 666609716973174796) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 8523800631)) (node (node (lf 1302559) (lf 14630469660) (lf 1302559) (lf 1302559)) (node (lf 136901614280857) (lf 9298276037806919712880) (lf 136901614280857) (lf 136901614280857)) (node (lf 16980353229) (lf 720654012013346830) (lf 16980353229) (lf 16980353229)) (lf 3260685))) (node (node (node (lf 122887) (lf 3457359) (lf 122887) (lf 122887)) (node (lf 1384489) (lf 131952938975276) (lf 1384489) (lf 1384489)) (node (lf 98531217821735768226848774) (lf 1022421579755667488) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 892971) (lf 8117396142730743578656) (lf 892971) (lf 892971))) (node (node (lf 113810124972175) (lf 98964972404764) (lf 113810124972175) (lf 113810124972175)) (node (lf 34637770743847) (lf 8486529194683838267446) (lf 34637770743847) (lf 34637770743847)) (node (lf 16040714439) (lf 1130511271226540092) (lf 16040714439) (lf 16040714439)) (lf 13577312605488510992432)) (node (node (lf 1677910037) (lf 16644087928) (lf 1677910037) (lf 1677910037)) (node (lf 101716973740181) (lf 138553901154406) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311441748119) (lf 6493992581253686394892) (lf 119311441748119) (lf 119311441748119)) (lf 1121530463204868280)) (node (node (lf 52228882882575) (lf 1144034160575987740) (lf 52228882882575) (lf 52228882882575)) (node (lf 1548349) (lf 1022435872064864268) (lf 1548349) (lf 1548349)) (node (lf 1810593) (lf 972855591146553358) (lf 1810593) (lf 1810593)) (lf 3227927))) (node (node (node (lf 1253511) (lf 3342687) (lf 1253511) (lf 1253511)) (node (lf 12416524453) (lf 119858445107246) (lf 12416524453) (lf 12416524453)) (node (lf 7047159881) (lf 1022435873675477028) (lf 7047159881) (lf 7047159881)) (node (lf 2056363) (lf 1044923081460269088) (lf 2056363) (lf 2056363))) (node (node (lf 9731956877) (lf 810742499852582956) (lf 9731956877) (lf 9731956877)) (node (lf 8781505959783715651750) (lf 9298086856935755857978) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1974477) (lf 1044959920871243838) (lf 1974477) (lf 1974477)) (lf 2007267)) (node (node (lf 14563877013) (lf 1026940570734198874) (lf 14563877013) (lf 14563877013)) (node (lf 31339772698647) (lf 8855401038958056620110) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564384969) (lf 8117414146134136815628) (lf 14564384969) (lf 14564384969)) (lf 1139548161054703804)) (node (node (lf 1297054836638023696) (lf 9371783745845017919518) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 1135011022429913260) (lf 1022418280012775438) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 128108474179749) (lf 8117315071340380995604) (lf 128108474179749) (lf 128108474179749)) (lf 3211559))) (node (node (node (lf 106507) (lf 3391851) (lf 106507) (lf 106507)) (node (lf 12550791339) (lf 113261777895476) (lf 12550791339) (lf 12550791339)) (node (lf 13758980291) (lf 1130524463889874982) (lf 13758980291) (lf 13758980291)) (node (lf 16175177933) (lf 8117423167627042734118) (lf 16175177933) (lf 16175177933))) (node (node (lf 14161191059) (lf 1144009971790233646) (lf 14161191059) (lf 14161191059)) (node (lf 132503030833297) (lf 126457528238156) (lf 132503030833297) (lf 132503030833297)) (node (lf 14698569923) (lf 138003474006108) (lf 14698569923) (lf 14698569923)) (lf 16980582645)) (node (node (lf 4093878293) (lf 11543085084) (lf 4093878293) (lf 4093878293)) (node (lf 855784546461073558) (lf 9372026971011221946454) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 137453719216338) (lf 6789068429939049660430) (lf 137453719216338) (lf 137453719216338)) (lf 3195139)) (node (node (lf 88253503491431971867082756) (lf 8855364983772758523934) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 105015911243935) (lf 1022418280415428628) (lf 105015911243935) (lf 105015911243935)) (node (lf 1071983720075411622) (lf 8117540251321749930004) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3424565))))))
set_option maxRecDepth 524288 in
private def p26287 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1492661cc6f170608e40148b3f0dce112c2a48b210ea60f7c56b8a43162a2a3421b83c11985334645c873718e618643168fa319a233e27c9c6fd1f1f226444886da99f32514678c4e700f1334632f875300be0e7c0ab839b18de2e0c11c81ef07c20ab23d2c89b0f492e0e3a786e70cbe19543a982e105be10440628547089e2e0c67c8c2f19e214c45904b838ea21d3c5bc8b8d16ea168c5c14b7999a23e4c5bc4cd18b4a16bc5b44c738d9222e2637cf9f167e29a410f8ab496372b5c1f68ab4950b22743cd48ed81da01e2471c94500f122e636e88198ada1ce22bcc74f129a1c6c34d875112621d4c490874311da0fbc13988e3072e24141e28311075e205c40a88191116226440f8883112222e432386db0af21daa471c74f129a1d4c49088ed07de103c489821f18e5212e7d186e50caa1d4c36e8f8f150a212c31086cb0bc61cec2f2826301e200ec03c8f09009a17ec4a2892112722c6c1e483c511c6083c4824b1b99a231bc2f78cc290973e8c32a8b1b1096098c31686ca9f471b743158fa188de1ce2425ca8510953336077807896373e847c786dd0e7a1d443a78b39164a159458d85a519993e867d08753159d3e8659b83cb13412a167d0862115093e8636e873902ca1cea542cf8f166e1d3c59c87510ea63e841cf8a85164a2b3c26a83c5161a16a46664fa18dba25862b9873c92bf25844af807896bb16942d48b5c9f1f1b747c78f978ada1cf27c7cfa11f2e18ac1338f8f10953e863a98fa09f3f1d3c3a9840f1f3d3e861cf83e09f3f08ec639484b9266139c49a80788f2701643c9884a9f3b0d1c1f04f9b85fe01e27cbcf8f0caa1b2c49989351f2d3e3e37286550ea61b743108f8f0d96179415083de9f33039403c4f9784c61b7436484e509ce1ce47cac16500f13e4e2d48b629f2333fc3b48cda9f1f1b9438286210e760d142f24f8d85ee14a635682e28a43148437085289f170ca4193847e8edf1d3c357876e8b331d442cc4f378e9a3cda421c89910853af62798ebc90ff191c43f84b6908321844204f8982ca098c07880789f0f20147c2c88b10e93ce63a583ed1e713e0e772889e9073227c45788389e7f172479f4f8181c603227bfc65b0dd6160a7bec4370be13dee33e875e9ef3098c1d54ec588da01e2761c7531d860eec7628f51864e0ca47a847c791361f1a7bbc7d51eeb1e4c02c4ec38ea6198414182851d853dce3e9880b912a202a43fc87f114620ea407c85d101d3dc62ae8f669edf220c3234f6d87f6079a450c6a90ed91e163c288a09ed702546ba4f3386423cca7b4c27f0cc510063a984010d6e1dd27b3c4f10a8d3d9637186ef0a45214645788508ee71aa43b94f638e12148a79dc75306423cea7b0c75306420fec1db4f5f8ea63d7a183c4f509ee00aa181c30700de0c0a7afc4030ee53d763a984030ee13d6e3a98ec89eb304c41bf4485891212140154f578b9217d2203c4070edd3d5612d82550bc921f62e685d1046d1e2e3c5887d0c8d3d4e32382c710fe228c3f848598eb6191c44f88af10f91e263c4885890a7228c4294f51891a122c015447f890611fc0154ee39dc6214a7a7cf43116520d62e785d100551d8e44588348b3f167c3b14f4d88ee025424f4f4b8d1a3c2a7a4c5cd0c9e1c342f24f478b961c1c34185e49e8b031413f83ff05c53cce098837a8f0f3ccc45644b38b92204c40b87850f0e1fc44388883059617d425986469e8722644394f4184da0bac16343a5874a191a79fc4370be93cbe3b58f2f058d3cf632388571116220a79dc3fb07693ce618b83ae8b331c242cc875c9e6f1674384875c906315ec24f8851115e20c279ac8511e6722bc44f4f3191161fca797c7f3111622d2796c0cf019a007c03681349e5708d435982389e530e3c02c880d0f27221c3c94f278836112a792c03904aa07bc10a435786e20e821a6c34d0dc60d5a791c04b04ae0b4411a40a7806a0a940534f218f623c7e44e87d089f313e42bf4f1d81fe03f43784f1b86360ed278cc31906f53c5e01b8319064a045a25fc463097e13a278ac6ef0a893c4e01b815d00f117de2e685f70cc53c460f782129e1f1c441a84f0d809a107c23e84489caf172c2e784329ca7095c12a82ac9c9f393c72b84551ca5393e22c845d1c9d3c2e3a982790cc53c26025825900f13c1e20686b708213c1624086629e0705840f34f01809a119c03c4eff854a0c2a77ec2a91df13bee1d483a10e0a0d5277cc035014d3bce0258ef29def095402581ef04713bd61688ef09de708e400a80789de3012c12b823a89b7136c03c4eef8e8e1c7c1f9876a9ddb11c403c46439dda1d6c44f878b102222341d786430db53bb631e863f0db60ebc448889910293bae2c98ee98ada170a773c4f30afb164c3a8857c90671fac4198ecf0c8a1282772c8af10213b8e3c288b09d833b042c24ee1888600aa767c6791d9d176e2e386fd0ce6176a76fc1310a8d3b7618d83549db7172c2f147638d121d8a76cc46b0e713b5e10580788afb121c2be4ed58ea23b2a769c5cb086217aa768c8a310253b3e04a82989d9b0c441d745db83fa176a765c4871d9313e42c243a5914621fa1d1c3a500e60e8a763c8af11593b162c186ef07753b0e2c18ec189fe14040154ebf8b9a1acc11985fe88a3107c2284ebd8b3215f2318c437096d18be31780770c61) (q (ReplayFast.packedGroup 6 0x39b470a835f1cc11fb613f8da91e6117d644587ec85971ab430c85fb05a23ea215cc56d0a41005e4a18745007630bc01b803905721b7c2e686ed002e17d449988eb123e24dc16589030cde1be4668835506a624441df838107d20c5c10f87230eb60d9c40188a48beb005c15c8943007630bc2b986fb0e8a24cc475891f0cde0f14165875b113e22bc4088da507ce0fbc7cf42cb8dd61b7c01b803b0b0e149a00bc05b00d20ae443e85cd00ca00d401c88eb126e005c4818cd110de0f54488830111c2087c6348baf051a314200bc2b90b9a24dc475805b00d221f4033803700720cac00b89110742087c6358bfb0662314215cc943007630bc01b805b002a00e40348573057221a43b382cb126623ac48f89030b8e1a8c13983ef19a208d4488840f08ea1c7c18b8937043e39f473185d50be621c443a88a31116204c4028f3906ce0efc1c0834c859721a43a2803b185e019402d801500d224cc47589030b8e19bc37c86a319a221bc11a8911077e0f5423a871f07e20c0447088c5126e09b46b2821f0eb6229c44f888b115e1fcc43a88ad059617d42f9876b096a180449486ab0d9521be01b80390e0a3b72164cdcb02fa34c215cc943007630bc02d801500d20ae411a847510de37744998cab122223ac49b821f07e21c7c02d8069002a08d41644cab806a00e41df83cf11c209e415942c98cde171c49b88eb0df60cac01c82c919562382164c6a30e8a00d401c8279055e0ba44628d650eb6229c44f888b115e1fcc43a88ad059217d43b584b509aa24a26eec76700ce0cac03483a100b6005411a80370072103c475891f122224dc1f7821f1cf637741988e629b4b09cc7664cab83fa0f9473044758c3231ca15cc03b185e21bc00b8933128619bc37d874511d6247c1f783c504e60c441d78811115e227c3ad8d651189005e43782b9128600ec617806500d215cc23a83011f5224cc034806506021bec19588e103fa23ac00b83f511b20f947b0486f8ae621a6450894888eb21a47b642b9807630bc499894306560194034857308ea0c047d482b907be00dc01a803911c20f3c0fe8e311a82376c0c488c48573019403483010cde171c37d832b06423e944a488e1079e07f447589370d4609b438d801707ce3c7c32c86cb0c0217644318867115e226443787eb0be60ae414a401791d601a402d8015046e19bc3a28065002200e400b8e671cc60aec6d284d50195005e49b871b11d61a8c034805b002a08dc2e3806500220fec06388d9002e18042ec8863115e22b4765876a802f24dc02d8017007201ac36586ab1252112c0598caa9f5318647d3c6a70d953e961fe87729f3f1dcc4a44ecb8b5a16d42d9892f12523b2c4954d658b1e220e26f892488eb250c33785c70df61d1401a803b0ae63e7c3b9894911d61a8c7b6891f078a09cc18883ef075e204440b88af1116227c441875b0c8e161c23a84af124a125c2498d64907320e425b483f911620fa7cfc8190c3224dc40c860107ce250c33785c70df61d1401a803b11d61a7c7d2891f078a09cc1888f9f075d3e9601a803904f21b241574fa382ea05f469a4f9f9022205c457888b10c6227c44185d70eb6191c2c3849308ea12bc492453d8a7a1bc240cc703103133463828cd09f2f1d2c13983e9075d3db61908279077921a603380651ed9200619a886911162002798c32107f23c7e1f283b49b5300d401c82f704ea0aba6d3c2951b47219c44c87ea99f33cc440b4cd1806e00e418c839706a5330e0fe8c56996f090464248f191e20162167c2cf05aa0ef2655cda31b5217bc6d34c9d80b223c404f4c9185ee0f92641c06500d20c0263cc659055d31ce35385fa98df159439c4c2f8b9630ba439c873113220f2617c7010c42178a612c5610a89306e44588688ae715cc01b803b0dce1b7460bc56d0a492fa63a7875305aa104a3c8c8950f2201625edc15700f12f461688236911f053c22d888e91db15842a348e3908a1eee44d87ba91733e1442b488f8ab22126424889510971f4c0ef474382c223b232ac5870a3d15e6451888f0db515ce42588e30df219bc45c86190c5a18042e38fa30cbe195436e86c90ae61cf427385790dba1cf437c866f0ba6171c3a186e70cbe1d4c03c8f13073e149429184250b0e129c2eb843310ce00a444c8215114a1d6c1df82ad12ab255451783c5145525561e483cf14f5254e42387b1913a1ec22bcc04700960b842bc893891e32a143c748e98fa607822b9c4e70e6e1b24316865f0caa15cc26a856512363c04024804700960b845ed88e9183630bc5e88c25057612d447848e9808e23a45f4895317e123a65ed80490dd2012c1be86550cbe011c170895512a632dc4748c9c92a714d44a9495580921ba4025837d0caa197c02382e1192223a465549538ea21d3c4a9895d0b5225525edc04b008e01245ed8c1718f2320c5c1c535096a254a474c35f057623a24b9c0f5023d238e36e88e31f2d248e0ac81328f373c7c3cd491b8ae633c2471c65518e622e43168fa30cbe238c1f3891b12460e6c03c80e505c61d3c3a98ad7169a0fbc53449238e9e1d4c58d8b4c92370f9c3a786e90ea60124025897312460dfc1f6891a9007226440148e391721cdc63986190c5a212c7d18cd109ce238c02f839f02ba055c1cd8c6f170608e40148cc30ba61b9c36e84cf0866) (ReplayFast.packedGroup 6 0x1db27d2c6b70ee93e7e342870d1f1b10c476d4f818d063cda7bfcf3d1e813df607280cc9edf20fc42b45a18d1216843ae4f4189da162423c857a9e6316542c14f2f8cae1db242cc74504e60f2c42c4f2d8dfe1cea77fc2650c653b0623d857a9cfb1e3c3f282f09bbb152c2a284fd02653276337875a97a3099431b49738d6a1db241ec83d108614da48dc0e3019922be136887a9147106c22643a5874a21c244ec14d1e510b2e37e82ca89671a94259489b805a327244cc7471e5d20c63a488308c871d143214897808e3cc244ac5cb1bb9224e272891a911b1d4476045e38b96178a445c7211ef922262e48e7c880f1d3c20342cf8ea60b3a443c04112e522160258bd08e87098c3a1435782ae0d5a440c6991e8121960248f2c90c303a477f45d78b8e175a086c02f021917c62e485f0840300c410041ff806207fa215c033085510a60198428813700b404d409d805a027204bc02d012d02660168098813f00b404f41218082048208fc041023d048e0208122823b010408e40b5807e02d205cc03f017102de01f80b6817700fc05d42238086088a112c043044908860218220822300bc08842038062080a113c043044d043e017810e8877011421d443d808a10f221cc045087110fe022843e8be717242f947e991461fa2415c8a310c91e5e45787968f03221c3c047e3910e1f8a3ecc8870fb11e7e443879e8ff3221c3fc47ab910e1eaa414c8871055208644a88208fc322543f047bf912a1efa3d9c8950f65207e44a882883db207c0f64807903e201a3f7c81f0fdd20de430883690f7222c7b748679116222242fc899112d1ffe44c87fe90bb2264433481d903a217a42dc81d10b5209640e8824909f2074427482f903a20ba40dc85d10f51fee42e881a8fcb21743fd47dd90ba1f923edc85d0fb51dfe44e877e8faf226c3ee46db91261b6a3cbc88d0db5191e44286468f2b220432341ed8fae07b202cc79700b11e3e3ca80588f1b1e3c02c47838f1a0162007c783001d1e063c0800e8eff1dfc00743af8e960eba3adc7450eb51dae3a3876a8af71d242bd45d98b8e1762736c0471cd9248e02489229ef7011c7c04c738b9a31ca2b9c74d0ae53db613a8f8c8ee71d3c3b94f618e9a3dea450c74f11413cae0258f2a814f03a40534f558b963d52793c04d1e4d3d1635c8f448b3f1d342cf4ec98ea23b2227cc75109f13c6e3a98f1a9e2309547884235809608d211bc04b046d08e60258238847b012c11e444d809a1132225c04d089511260268448889f01342274451809a11423b8c74f0ee11db63a7876c8eeb1d3c3ba423b809608ea109c039042516063a885808aff1d442bf43bd8ea60ef22c2c7510b09160e3a885829d7b1d4475e47618e9a1d82055c035015502a601a80a883ef17440fb4117806e045a065c0470195033e02380ce8bff17342ff4135809204d209bc049026d04ee024813a8273012409c40cd808e0332063c047018d032602380c8815b00d40564133809204ca2f2c5cb0bc917a62e585e88bfb17342fe45fb8b9a17ea2fcc5cd0bf1084601c8210843300e410c42158072085210bc039042d10ce01d8432876b1d4c1da43b78ea60eda1dcc75307710eee3a983ba8bcf172c2f345eb8b9617aa3b2c74d0ec91d7e3a6875e8ebb1d343ae4e7b808e39ea70ac7451c29007601c801c985f19ec6174da98d0236a27acc7511efd21f6025887c9caf00ec72b4f31818e022404586629e3f2d1453482eb1485108622685cf08421bc2779c6f1020a3b2a76cc65d050a0a0c3788ecd89f613f40154ecb8cba196c04688349cfb1a6c2f94e7b81ca12f47364e6f8dbe1ce2736c08b0191399e023804b05c111d62e6823308e9398e38086210e71398633981fd052938c619083fb1eb138563a48747171937762e8865d042a0aba4b0c70312c121d61cd88748bc71c0476c85e29bb7151c6d2c6e10e7935963818d418ac21cf2655c4f10a49305e3818c1689131224061808c915b05640ab873c91231ce439d81650741142638185090de121d61cc807890df2cfc21b8b2090d318b41cc873a803b018400e821490270124025837e9023383c0d98d9c900b1c0c7d047fd8736049c1bd47f38b921a7c391821f0be50ae601b803b05711fb6370853f0e790b2e2e388630ffa176419a860107021cea02dc5cd08e9005e4a18745007630bc01b8573002e36a402d8933120623842e3866f0df21c1466889110596247c13783c9062e1fb43b989490e3e3ce44088815115e226444f88910eb61b6c2c384eb0a4d1fb618b8da911c20f24137803b185e24cc37c85c70e8a00dc1f383af102a226444888a112921c7c36d84eb182d0b2e6688911007630bc49986f90cde1d1413f831b10de0efc4628d650eb6227c45788ad077a10044a483ff11b23b2c777869b126e1734165405b802e36a44a1803b185e00dc01a8039065624cc47083cf03fa016c1ef8ddb1a8205f4462405b802e016c200894880b70cac00b8da9128623841e7803b185e24cc0fe805b07ca00e473787691ce1016e033832b00d215cc00b803b185e24cc6d488e103fa1fb41d0891100ca004c02d803900d60ffc09987f30b9a31546098ef306be31423f9c01707fe15cc4a1832b007630bc4998da911c207f43f6801300ce016c0998069074224441e78065007201ac1658ef307ca))) (q (q (ReplayFast.packedGroup 6 0x2fe2886c32f0662315a885c24d048e3142884c0330062316a883c17902ea3002882c02f0066300a881c0e305aa0c22806c36f2019440600c805d015143fe1a490dca1fb010c01f8bd8a1f7020c06550f9a1f2327c1218c84a1f309441238c68a1ef05d462050f58d763efa879c06f00da0eaa878c17b19f927062e589c0980f05040a38c2721c2301a877c5bf0eb943b60aa90eb838a079a44ac065112943a62bb8c28a1cf047c47185529387180c59e49c19386270430689a09543180c55050e182a64382872c7a50169438e3cd81d8a1c303ec08b50df8d163cda86ec5cb0ba20c5286dc4c1089543660a0811ea1af037473e50d5808a010461150d38152007c08b50d18dd6151a4e2c9c50e521cac65749c599721cb467d49c18b9617344e286051381433e2e585d104c2085272bd0af1cad230640d878e917f22fc4608078917722ec45e8078894f129c866c4690865272637685cd0ba20dec1be8405046d271e6338c0f066232e24e1c5cb0b9a270c4e48603138d432e2e585cd00c6018431950c9a18e2f040c48c08a18f06340c88ba4a18b05ec68050c38f22212a860c16500f2098c12f82ae9f431b7c2388fa0862b097c10a43138d923efa138cc3918660cc45fb421d99de33dc2988c2c83f70bdc36541ed84e208740fd831303d904260848315066d42fe13383a0a17b172c2e690bb80ea01cc319489580de03b40738894a1731b7c3ae50b78ca61db285ac6b50ee91e4e3c9855285c7192432882e2a1671c442a1833f1ac9150e2a186f0a163096411c41ef83de0842857c7090b41292e37d86f9149542b610a8f2504c217ea855c32705060ed2738c5eb04c23b6a363cd611ce20a3474346c38d8e1b0c33141d38092011c0e950a79ea2429a854d0a50775429e85283bc9ea31bbc7a850a58cc20a0c142888ca1471bfc80f50a18b9a406a84fc67d202b0f5c80a501b89e2406a79acf410b123cd2445c5c911153d8637f8f60a13b055c09c4f519ea21612474c79111d1426e34382b0a13312047644ed38e1a3b4a84bc0db05da025c54287f6a12b0c841da486b8f161f9a41bc83710d5424e28f852109ee3edc39e509189ea1ce42368432a11f14841a3873ca11b20fc25b508b8e9e422618c86f0a10f09bc1d74fdb886230ba78cc6ef20fe3f6c1dd427b856a0ac4102827b005521e61cb8f18900f1fcc10f8879100e0daa842c135081204da841c62d002e01e20ffc33103fd420609b810382060404378447d8106037c77c80a920a2031c23e86b9201541fe1938283077541f60868389101e1eda83dc5ef044541e634385e48007000c04c50778312027a362c6c50d82198a83ac189021d41ce07b8175021d41c638785eaa0df20bc3e2506d820e1492835c2650e81113e233844e8d6f1adc2058774a0171a348055069950a0272833c4590f21419618c8378a0c71acc11985faa0c3193c33082aca0bf1a2c3858764a0bb128c2568662a0b71304065505981ea043a2eec5dd0429415e03e80b701322a143d3505580fa02e2829c4ab01511f2607c8173023e1efc3e450518106037c064504f8dda0df281ec08501d602a2770cecd207a15140968ee0a09b097410a504b84be084a762c03b1d8941265468a4307822b5a823c15d068e0eaa822c081016d410e6758c7b0bde33ea820c3710271184e3c7881b0c2540fe2dc881d0f8940f6766854691471184451503b83d207fa151c2a3042540e616a80e3060140de1e8897ea06b1d4c18d870507761974378503184f240c480f501d8ea64072819c279077140c637183ba833b02540ce50238642408a817c155027140b607080cca057037c05650298d461daa813c70b07ae0c6c3af8651077540963cf87b4a0470fe413f83bc894311e425050218dfe1ce280fc68b07b21d7a1bfc23306fd407619086f0a0231c14808501b8e221bc244cc6a3113140660fe86fd0bb1405e1878f8e8dab1b543b550158e161d7a203c6b7080d404e38a8f8ea0230e5c39e500f84ea0ac2806c27505c5402e13a8662a01311ec35284baa00f1c1439e4485890a198a802ced9077517f638085fc9fff1bec33b8ffe94e71a8c53948258df62092801c30f0df63ff2777c6a11ddd3cd633a8f34a003054c0994f879f0e0d9a7ffc3cf0eb53ff62e487231f1d3fee18d83b6915f1a944574ff9850a0ee27fbc797113d3dde7bb81d69feb1e443d44ff388f602cc35284b89fe3056409c4fef8a46148438684329fdb13cc7984feb89e2148a7f4c31b06a13f9e0aa8132841f083c34385ea9fcb0c6c3784fe3877609fc20a4fe18112033a7efc2791e353f761418fdb850a0c1a7ecc0851df13f5e0b080789e6312047984f8d8c2e3e327eacebd0c9e16627e6c6af0ed93d5639c85f90a9e10d429b45fd8c2e17e42fe86490d663d547e682349fa713cc28f4fd18d6617e27e7c0e505c53f360f785e49f97106c2244fc989e2147a05ec281017a0b8a7e3cf1d067e045a412c3d10eb50166214882500b1189e34187070eb9178e31385e29f8b09fc1734fc38f121b6a42cc47710b13f066ee802708953efe13386329f7b16742914fbb85c60b9413e82389f7314dc42188549f6f057408b4fb584fe0ed2165c1fd05953e363428f8c9f673c7408b4fb18f1e1f941774f359e6a1d6a3c1c7bb0f053ebe3868eda9f5b1a243ae4fab8d6e) (ReplayFast.packedGroup 6 0x473e11087e38fc61f0238ac077046d1c3e38786448be71a4c30587150be5473603f80d902ee3c72790c0f7028e3c828e5c6850bcd470e2e491c2a393121c2c0437f880a0dfa8e3c7810f8147162e4869d10f50c96192802a943305b450c51c38e423e3a8e0c6af0bf546fe72f8da1037e384a80bc039006a0aaa782c67f1e093fce38c90169c13025433c82969b7301cc03683009b3319e443d4d979b32382c0df8e46883b10742474d8b9b2e38940d88d8a9b2f06b40d48db89b1336247208e09037e365a6c4cff31c3a06c46c451bd9c8206dc70451bb84f20c6c1ea83ba9fbf0f547ef4d878362361a5cfc27f07712e6e5cf8b930c0a2e6a8dcc60d173946de1de86590ee937966f2817d1a9946d671f81771aa946ce89a80a8a3631e5c43151af81d202b28d5c26307511d963b283baa35346ac8d442098c2e17ea0fbc20903ed45d61fc91749fc73f8c1db51ad80e201d40f351ab830205ec6e551a99c7205d46f251a79bd646960be8d54888f0134223802aa347056409a51a181da079a5c0c26506152dce5c58b730b462e028cdc09510d539c673886371db546661d48352a31b0c841fd83bc8bb309fc1ff83bc8aff03ec09a45018d5a0bdc34086cb055a18040fc866f0df2176227fc57f0b021404246802a891713fc245858289b7138426d4ecf8d0209e415646718ce2171c0fe826d079a1e2c3f38ecea2571ab413a82f70d020b7c79282ac9ca709e43408e52a25309d434086628893119c224486b85d609b4435829684ef008413b911c810b02ac04283b899e313946784f878e46087c7c390878c061fca1e0c3110782421a841c62b210540163a99004a123092c89545578296155a847c247225114162829090a0fb052483e47058e0a423a76cc7531db110860268420906311e4418482188be20828b1c24722c544ce0409132900f1c8c403500f862e403a8c1c145233510a622f8428a2ef05248c64ccd8092333204dc0db013510ee22e843aa25b05148964c07829e301a0f6c5c703d941d60a39074a0af034c82b507b848e41ea0ffc24b03fd40de1e79036a2930f5c8bb45dd84c217728a3c0df228d0cf612f833ca21b054c8a4425588da095281dc241207522563258894a1cb05dc8865065872e4192445c69d111540c61ec9030a0ab034c82a42a384ba0a8a820c15720813e363808f8c9ddf16d477748898e362222443c13f110d221612b888490c3098c43047f581ae0bbc87287f4a1f7037c8cc4ef981063be27e5c0df21f5083e387820e8c9b11847e545738c9a15ca793c4611e4d3c4601c8f10a01f09bc1f683ae9fe706a40d68db4863f0c7c8c14f9585ee403a2aac5ab1fe515461318f9480af154402b8554a33f03ac056519d8a1a1474378519b8a6203e409051998106414435c80c6a32f01040a287908bcb1c042f251958d560c228c9c5650a95464607b814b0302043a410c25302a21e42214c1510e5e156a002c03310421e440028428a31f196433084c8a31b0cc4088518ba2d21e6e3cd81e0a31303c418551878ff21f52776c2651dd94616386916ea29703ac8a55183863a00aa7f2c0290425126e33a84790b12126a666c155199919163a98fe48c831914320908ca303038c44b517f88ee126a8bec6ff0b413fde412830f1fed1fb62a587ed0a8945ee2e785cd0dd615145b2c463089528165b28a0f140a168c50c4b65a2f62d942d58b7aa2f716c42d38b6aa2f3056c0f34ebb9d721ca43968ebb04ce3a72172c67d1e6d0b76172865905b9418e30b9062a2ef3c6c38587658ca21d928bac3211f69416609f9058a2e7428408b517182ae0dc4099516f8cf617928b6d15b023945a603e9168a2d718bc769c6851da5458e1629162a2d3034c04c516780e601bc0f35165a0ba02a2871c01b0026057c23780789e3b438c04c47358e6a3c724a9c463098211222abc10f12a6155a829c0eb20a5458e2f78226a2c3138c21942b586b21c9c1c642ab8556194415a4f21821a3c840eb515f80fe02628aec26700f1456e40787c2a2b301f406980b6a2af188433d86caa2ab040c09a515382ca3c228a8c3750de1453e3e881e0a29b020c06f80a8a29712a4054514981f6072409a436d86da1bc28a3d05107fe43ea4bdc577037606144bd514589e615fa8a1c04520cd4506009801b00f10066008801900f144fe24c8098a27b045c3818f1c867b0cf410a513b84ce18d289cc1ad21b144de35885faa0e7051c8395135810a021c33142558bbe10ca0f7c25503dd3c8e1bb8f22a26706cc15d80b4a26306cc8225111805e444221dc4170bde10ea897c59d20bf1c243b04ef981be3be2263c03501ce01e225ec4bd0986198a1edc3db20bd131626284c70cc544b6298811e81370a3404d4a97848a2a5a895c80f071144a602184590bde1e3c3ee8224a24f09040f48200a24b13c42b087030a49430e06e90c29ddb03c477651238066116c7ba5121810202d288fc17502f2346288ec2ad056603a4054511b8a6230c283bc0d920ed44661cb90dca22f0124025904ea22b0cb462a8ca306662ffa889ce530471442e09f80f502392a5e1ad8388952b182c5984a938b9617345498a970c162a5265bd10b196e319a888cf750f6a043a887c0df0106031a886c0d9209b01fc04b4c018b9617448264aa182da2b5254ecaa115390cb68868c01065a)) (q (ReplayFast.packedGroup 6 0xdc1a9409181222ada7f9c71100d200e401b806723313e561fe87709f133f344f54f738c1a181459d4f4d8c0a222a7a4c46708953a062e38e809e571a047ca4d998e96366276fcad91d9f0f2c4d54ec387de0fc45524ebd8eee27c2740c673115d294e35086a314a539e60a681e11ee60e226d8c27323a91b563a386a108ee21ec40b88b50daa0eba3e6c7630f9928863018a209aa71de45a148598b1e2162656c0f109d1328633f91f497271dec5c948ed8c16180c5cb48c18ada217e381873c90673df46c8480180ea01cc398c6330e811846460861088cb119422645e38cf618848ab8e630bc63e2439d430b81da0c2a38cd02520b11bde238915c8ba7162c33c8095106117162438ebc89df1634049449f89e61612242c55d06d313c476f42cd89e223b20f9c25703e60b3411a433780fa02d20f7c2a103dd0cd60719181232a0332160c103026509de235803b008e038c2a841f9812a19e44194109874a1fca048c091169a04247c08b3883d7007c03681168217087c5a04109935602445a6925515b204249218a8f061e0b9437b85d30e124854085901f1489042e1e68800821302445a69255204e2b62048c9ab2416024492a8ad9021246ec52241098212135458b410989be2c1c2c786f50cea0f4c3ad88a70ec63d32049c4ed0b463b02048d25924aa2b643aa827707ca2a3c1e8830f24860d6439383a30dea137c58386750eb6229c45287630ffe0cdc19a81f905822cbc23c81090122024c24f41098d020c3c37a874524aa2b6427692511fe6404c58b85c70b8a2d043558b390c2a3d2478540918e32490c92a8ad90dea0d6439383a3151e09dc3aa83e509be2c1c1e886750eb6229c3b188a510be0c3c3ff8337066a042c1608b2f090a0424401894b128e2c8c2ae80910f2609041b4816b21cd024638c924324aa2b6437a83590e4e0e8c54782770eaa0f9426f8b0707a219d43ad88a70ec6229442f830f0ffe0cdc19a810b05822cbc2428109050e1aec3a2894b128e1cc4656824d1fee13543c68e7d09de2c5c74082f7054a29ac6a991d5012207ac3bf44858dea1214398845d0935121622d849a858309e434085931dce2c5c16082a523490b0623b81f9055e023c24f4277951e0f44187924306b21c9c1d186f524aa2b64761925d1d2a291413b859b160d09de13c868107a23a546508ca30e8a1d4c4a68949092219d43ad88a7114a1ffc19a81f90b263b3c88e82b304ee2cbc17b82fd003e020c89a8f2b14d612146d88e790582475458b525d8cee0f441878ec31ffe3a5445388a50ec61ffc19a81f903fa166c2c98b39160e2cbc386867b0bd6025421284a09d8725344a485870b1a3b0c597525b82da2cba92ad22124aa26aa92cc58f24af137c583525582da494e9148b2e8943162c25052518b463cd227ac52109ea10ca927c0f52221493623c887a9e8f3d1c0f785faa4970f1454751f58ea647d2215c45d08553c163a88f04a267035c899521b8e3a486a387c5cb0e1d492632e918ca03319cc80c433d83e20cf27fbc6fb1fed2006339901903fa2002905c77d168d077618b81dd1f2d165e2cb92471e5e482a923c6490ed9491632b8582a4870e1c5474fad843e12ca385c70b1f5948fe03a923e8b431c2c2d046838d0647a2920c0ab091a3b2291fc06d09d148f61c38a489f2f0c5c7cb5215967218345a350618d0244a413a8da905ee399c365921520c148ee13983aea473106c21941fb8d021ab40fd44858d561212873c14521cd48ce388851f0a4610bc91952378cae12ba102c20504ed3b8e90e85a91dc548d6024812919e148ce08a8078a4631c243af522f84ea1ab417b82dea4431ddc910922da45248ae596816d135148a62c99144a44f3c9c29252258aba170a911c6270eba19f459952219faa1dec1728b2902da269290fc5af1631487635085a90ed5486e35085af0ed529be3518a6ea43309d417052178c9e195c3654a6f8d4229ba90ac26119e1426e13c909a826f054c09b5213816616d46de5211879a483e13682eb1c1147fe8ff876ca41b09e41804f8384e63e0a905d20b0eb9481e080813a9f070ebc7c1875aa02b1a9c80a520584c63c4a807c4712275205601d8035095d0d9e1e3900e83bb087c40a880306cd076e0ed805103b93eee081813a85bb0b7412d8fbaa02b19ec9034d9984e648122f9c74b04de11dc6cc4293843e17ca144c289052621ea78dc3d71e36194480a4da38cce0bac80c8da31cc13b367668548a4171b842c152098e161d82772cee510c5481e30a86caa40b1a9423b878aa3ab11ec8ea52038cb20ac2900c68105610c96333887a86470c8c192450184ea14028ffc6571d9147f63b891fb9e0e1db28fcc67d0eb937c60ba8df0a3ef00e401b83548aff054c2bf4f538b921a7c10f8f529dc73b8c76051f58d5a3da2894c6ad225147ce233854a89f7151c2a584fb089547c67e581cca3df10243b851ed88121dca8f0d1e1077946de20191b68a73046429c51eb8d5e17e28e3d1c7023d47a601d80390bd53c860ba8f2089fb04bc27e8104a027172480951e7a26a02aa8f2c65b0de1478e1fd90a6a3c309e41f251df82de05a44df51dd877a0ee418d83e48857175421551db91e245a28ecc17d1a71475e18d85d89b8306cc6e048598cea1a9442c51d58d4a21ea8e9c04b009a17fa8e8c661055d) (ReplayFast.packedGroup 6 0x26ac947837b209e431c4f9924913920f8c93e823f04b60a1c65c8c4f193e43140a685190956435c6748427160d431e94789ab1e462e64863816915b14a3e9478f599eb227ca947c949222e09ec37686df0b2a0d4c07d883513562d342e58b390df219bc2e68b410bae26b41df8b990dd619743258ecd02620f8c56c8b23055e028c583858f0eb6229c7c2888b162e05b42be8b2e9eb326ac0b58b2f0b263d622cac27b1e46175c4d68b990cba192c54783e107ca492415789f3218e438413889ab02ea05ec0b581a318122cbc5e685952299431e37685cd0ba20dec82783f9046e096c810cc4f034230c24d6c6ed0b961b7c1a78b39251e2d322ebc27b2502175c36f86ed069e438488a8a8e8baf4a04791827b173247844d682a505fa40841ea90e10bae2a3a4e3c17d17ed175e13889c71356431c37585cb0dbe2ce45a6866f0df220944538c1b0bae10942928c1708e61122810c6ed23c226b413d902120260f824d6c3e325023c8c13d91171732478437686df204649241f289ad06a5425612b887c935b03ec641865d0dda172c2e783bd212a4a447659039123601dc13284cf189e2f2c6808433218a33a424c89aca5233be43648c4f17e643140d1897ca12b03ec84a84ab235d42566418ecb09aa246a791d1e10b9a1744948929704ae08dc17b8f2320460f8a791d1e125224a5c2e685d104ae08dc17b92811e460554076827b222e2e6432e86ed0dbe0d3c84a894900f22d344aa8ccf194647942398cc50e5a2d2a94bd291250205543768379038a4682948d11723c21bb40779297252243b41be52918c96194c36584710b96173436f929104b6058c39e8634a52f445c376837b06f20554948c6530b96192c2e686cb08e203bc12d90830c694a2e64a8c61051a2f02802cc8718aa0a345da4c538496093c629427ba3c2194c325827b1802433c365427b8072445c8f086ed0b96174436f929704f64a0412e821305ee21f41bc928b02624014209427ba522478413d826122e94a5e8f086530b96192c2e882a1252e0c9c365529785424a448f086530c961b2c1059174a52b22b49405291a5224a4e36f873ca523478401c91170dbe21a44494cc3849e03741784b998dbe1804661873b17314a3e32e864b055a2a3c3ffc7ff14894a3625484329f37172c2e8803904ba3e6c10945418b9a173c2a0844ca517174494091170dda172c36f8c0105420a8c1a880fb221a3b2a308c5ef0c214a2662885d518e92e662e58b990b9a4a1a836c15503cd408688b86ed05ee0bf4152887d24fa0de276bd1e104f7194c32586ca814320d432585cf04f6028476b4cc38c024784329864b20421b2a3ffc3cf19850ce645287ff0df21bac36f83cf03fa41b419c52858076458232ac6eb0dbe19528b0c5cb0b9e11a48b08874a0434a142e69287250a172c5ccc5cd20422e62943cb410c0a2d2a942d1e10c96253400b92839f4203c443a52818dda17342e8837b110a413a93ec65d0dda192c157927d05ee0df4209812b03923b2a93ec65d0c960abc17b82fd10f949de018824b11d12dc6349869716e1499639e862ea3c347845a3864b24ee0e5c79b9264a4ef47845a3927d21be499493b927f8ada39ba93bd27723c149f654790dd24da172c59c85cd148a07f493a8c66a4f72a3c0fe8c66a4f307f452252778b96173493ac4711f7d47868f085cd0b962304317527384b621f2938c5cb0b9a49be038806f0c653d262e685cf1e9147863258f3723c149b62e585cd1672180c5a0526b94d60bac52251e1a3c238c2934c0fb1d950a862e585d10542499e12e8212a4cb2d2c3be8b4c912b2254781526383ce0de40e2837ca4c311ac2915075800e41d292ec73d08e63bfa921c4b10199478636f873a9b4709b46d1517588e21122810cb410c0a2ce27dec4f10aba2a8e3848fbc95332a8c54c8605153d3e662b290209e67194432c86ca9c632d345a3877d1695378e23886369aa7379c3b48de28fe31ddc6a943ab88f219c2118c3fb0fe238c479982591f3208c41d54f99a4920c843a9901a9d9b0a148c64da988f211ec57b44fd88de3e62223c46300f108c61fd8f3302ba05946d48e3104b20c844098131077a478427e82850462111c76647f1a49245d23f4c7e90fe1485652f82eb147147862ec8283046d46568f083b6a2eb13c48ca4da987f604c492186b722ea48543aa925d10f20f946d4894924bf1de449d525da42a490c35b894924b31ddc49f5215a48645d471883fb1e66096490a806707560f5c4a148bf879e0f4c45f524387f600547188f3304b208dc3b78067064248541d5871123ee0f5c49f89490eee250a90ac03700764492905c34707414796315862d00f147565178095132913fe24584fe8bf318642fc51a59eda02bc25c519995a62b5c3be8ad48a9b0124026854ca32b1c0c80e500181f6400240ac6610ca220528c0ce9f1ace06546fc48b991721b62163c69f058d457633b83d30eb53dbe23d80931ede12ea8abcff9018d44760d18dbc9e7f118c2264cf98c02222a36cc7211e7d16163a891e50b091b4e38d876a83bb1c8c0ee43258b8e0c92321c6d70d9a1b4c36c8642889317342e58634883f17fc2fd841f08910b1e1f48f97043e33e4163432784c2084a141c32705060ef279fc69d1e7d407e2c78675104921fe34e84370b9221fa809c7110072)))) (q (q (ReplayFast.packedGroup 6 0x2e62299c27b12b910669388b80870b174486f85cb042e0e141c18c58870b0064325838514d626ac1ff89f302d61664597438583da437c1ee432d8b9a174412d823883db006448e81ed065a32ea1c1ca8f24f22ce2196c65d0dda0eec1ca8ca3083209ec32986eb0cba1bb42e686df0706307c1969013069e0d4477b900101f6067c0e281c9106a161461d8be1070a01ec0a680d505c202d452b8a710f4a05b43e781d6865b0cb454743858dda172c2e886df20260d3c1a882a324d10e0e1968395194609ec37685cb0b9a174436f835f18da08e477b825b069e333c39d8a98865b0e54651827b0b9a17441958383070a0cb46368239047a0b6477a8ef700e6096c5f08c8b222a333c2998c1f010206cc93687f48a6703ec299432d872a328c1c38385065609ec2e585d106be307c34f853300e6054c10a832c8d3f0cac1ca8ca30b9617342e885cf0dbe03ec19690cf042a333c03b85ef1982112c2268541025a3b5439f8a25171605bc57a45338266067c0e281c918762f8406a91210f4a1f3c0eb8117220d1066024804b216107b60f6836b21be2a3c52283cd13550dae5478b4d07a226aa0f6c3950dda172c2e886df069e25b419390df1391042e60a8c310bde308a00cc27b0b9a174415b823d0032103c4808c70803309ec15b865d0dda0ef420a8019077617342e8823d072a172c36f8b39129a25244ae810b13560dac61a80ed038e2f6404081ed1b720c0c8f2873a86d70a840ba817b02ee2fec63e8baf0a3203a415292891b720c0c8f28c8480330adc13d85cd120225244a685cd0ba209ec15b823d18d20e5432986ed0b96192c2e786df167225743f9802b00f607b452290210d961cf423983270c5a31440fe828d151e2ebc1a980eb02be00620f6c5cd16821c8c34f89471296172c59c85d104f60adc11e8c71082a067c5d0839518d6437c8dd90c5169a2a3c45388a511561be418781ed070a3e14401836b1ffa3d5c07c85330832471a415c479160d1fce13d895d0b9a2d042e58b390ba20adc11e8c69072a1bb436f873b0e7a18043f9887110561e148628a4520420c9c80c862d18a22a3c1468353175e03ac87150c58b962ce432d86eb21be46ec5a689ab151e19bc41285870b1a160c59750b1983e0d7c63643a980ea01dc1d45021a4d62d1a791cf2318853e762588f269e93116422b8cfa894f172c2e784a69e4730d42f78c4e9dcb117422f8ce29dbf05749054ed78b9a17448584ecf8896338262ecce10baa31726d3c6df11220e8a5a5c5c11cdd0e561ca896d84f6024493f8b4a92bb02445a54901821629aa1cac5cb0b9a0e5493a489d95b23b3c5a6462b8dd6305a1cac3130729042e0858ab6872b0e5431587370b9a09ec2e8826704721bac2e585cf09be135427384331e92369c480889c923b17345a0490184f61734024891d12da2404868821f12ba31ec60a853118ed369e2e585cf072a18ac32984df08661bac13384e70cba399c44ecf13182d195626791468c6b194c32e82fb01ca0b82189c5cb0b9a11c418944e382ae45048b8442795b20fa455b43c184f62ada1cac5cd0b96099c13d863500ea0ea219cc7ef053109ee13d91e10ca6192c19c894d12920e5436592831e590e564a4894d0672478436f8869072a0e6c6784395a3c209ec19c86550c56395c86f8a45128e252c4a4894d0b962ce42e886df10d2084c39383590e7a0f041ca8159199a2a3c8f281fd01a2138c62d8c5518662c1c2138c5311390f068f0864b04f61b7c19c875d0e7a180486f8a450b962ce42e8886904261bb41bd904f07ce49cc1fc8ad907822e6454743c1a0323b941e04655a3c20ce431586010b962ce413d90df148a19cc4a4894d0ba21b7c43482130c961d7c1df8da7151e19548f288752529369e32586df0eba1bb41cb90111733144c1a949c788e609923ffc177138d099613284488baf172c2e89266867309ec86f85cb0ba22d2c59c83391dae0c9c522864b0dbe45d43ae8267072a2a3c0fe8c550e5a16ec62f439584f6192c8f0909f13562b642cc925a867303c419c85cd0b962ce4943827b21be29144a4894d0dda192c36f83950ebe1d74150846f18ce154428981fd06a62a3a1cac3390b9a172c59c9287169609ec86f8a4512922534375864b0dbe1d7c4e282a104c6411c63381fd151e0e5403c84690a490ce6132917484f71bac2e585cd0dbe09ec2eb826706721ffc31a89ad208e11cc29247ff929225342eb827b23c20e6c27391e48cab0ba417f82fb148a29ac0fe901904da369a19cc949169a25342e58b390bae09ec8f08b9922320e5c1cd91e5151e0ce417f87fe867309ec5cc8397151e175c39b8949129a478488c8b4d0b962ce41c0865d0c960ab48b08a45067219547ff4b9984f6175c44ac26722e9175e5a6889504f62e642e58b39148a175c86e927a8baf253413d85d723c1225613d91e1129a3c8c92485d704f626ac5cc8edf181e22540ba8c4e9e4709ec8f0894d1e46175e1c983950bad3c8e56c8b9924960f846674edf9e4609ec76f8b99068e437463385cb16722a3c0fe8a45249227cc44a90e120413c8e13d8f9d1dbf2e6466789c9969a197437683bb1dbd26b62e585cd04ce11b431a45d7929233c22cacba9186e0a34619427b84f61bb436f859506a6251c4a589490b962ce479185d7135a445c5cc91e10d76) (q (ReplayFast.packedGroup 6 0x334c17780d101b6037406b8bbb18822f9404181c5018d0bbe63a8243071a18d466981570a66010c3fb802f05de2464489878d028e052c6208ce3038a1662489c5cb0b9a114c5c5891319d1246631a8cd318ea010c01785cb0b9a24643c68453171625f689d8ce89233055c0a390eb18810bbe63a8243071a18d466985330fee00bc32982ef19d22e2c1328147188207143b6841485df49c435d82ee871b18d466981570a6631d415b838d191a0aec5f281c90266007c07280c6871b18d4669853304c60d5c19590b7056e10540cf838d18822e4c7904913a1ea0bba31ac3e70c691f5e487878c8a67194c3eb83710a66334a487c243048e2036646831319d11f5e1ac87bd184204fc07a81210c0f339c232c52b0b9a173c297853519c6119467043c1833e0f045f280e30342111e7818c408783067c0d48c4102c24682132c043048e1e32110c043008231d41b98c20811b0234076822106b20d7c6108155071a079a110c26504410e360e281c319a60f045f2422181da0e0410d86ed0dbe08841ad838d0e76498c559438d98b60e0437686df02c6056c0aa873f18060d4c827833114f10d6e2e585cd08e22e62110c0ed048a0e0410d80430b96174401c825d05460d445dd815b005a08841ad838d1e52114c5c08079209e244a1c6c0d317ca011c776435b87021b7c674873b0bde24642238ce0844303b41c085cd0dbe088439d890f12724792110c5cd1679023612280430b96174454c80370c0e0234132835b14e23104076815b12fa28941c68c21101220343dd87d7044200040f48f7518b609741518bbb01a62f9402384fd00f2338c231918319c129c6046835b04ca181c12280430b9617441c78809101a1f5c110800103d23dd462d80d905462eea512ca9902a60124046835b04ca00dc12280ed12fa0e34776880919d21f5c110822703d217bc62d8ce104ba111a1adc13d029a050c6208c2101da194c673876d00321da4538408d8c0e2a6401b82450086196c32e85cb0ba20d641af835b1842334c02480fb200220d4512819f039202346208be5054605345c9912122123fd2303ca990702086c2e585cd0dbe09945c08c21209e0d7c5f08ce90e762b043038ac297c3114c5d0c5cb0b9a2e625c0c0370092054c5c58eed19d12a661c085cb0b9a0d4454c835f18422e042298b8b19d22e663648efe97030e041a88a9906be30841ad8cd3170231045c98c0318b60cc40a49105048a010c7ba880d172f09941c84b9381aa03645f28bbb03920b5404180d1018d2e2e2298ee508b215046704b8187020d4454c835b19a60d7c61080ed21d90d4637686df05420d446004a99980605241228c5b03d20cc411087d710120e224bec32b1802316c1988c0303d203b40f390e1022e067c61080f306be050c45587e3023909964be872704ca11cc3968ce292331734031804d222e24641328ce10bde33a2538d0eb19a528961ac835f06b630846698155038a04ca50cc2a5060527261548ef892fb1cac674496d8106029a4a3c5cb0b9a18bc13286bb05de3232480c42119c122ae122835f0441200e66986358ca614ce673877508331da400c43c18b9a174415b82c5047a31d21dacb2503fa28e21cac0d501ba2f721c2c7f117262e5a1c1c25b22e90dae302860316850b7e35e8b4284f724040d081a3179d07b660c80fb17f900661c2827b083200641f3853306d629ac0f683850782194c32e86ed05be27cc1f58ad9076a32444a3436b8a6607b400c83e704f629ac1b586530cba173477b8c0105bd0dae1c281ed06d60f0400c827b0cba172c32585cd0ba20e541ad863518ae31b488983828c6b07b431a838507c10e561c281ed06d618d41ca83e1194518d6299894b14d514ce1e0801907ce1974376853283db0f0400c83e70cba1bb40f6853387d20ef456c41ed94d60e1400c83e704f6194c32e85cd03da3bdc16f85330bad07b61c2801907ce09ec329865d03da18d445582de8c6b0e14299c2f7128d07b61c2827b03da106619687f3100507b61ca86ed0dbe0d3c1c2801907ce194c32e82df03da0b9a1c2c3c100320f9c1ca827b0ca6197437685cb0ba21b7c86f863515b20fa42999013129a2574535873b065a0c9c16f82e706a6106407183848a67174486f85cb042e14cc00c46358ba2437c2e5801907ce3c6c10b85338dbe0f041ca827b12ba0e0c39d860118aa319c1ad832d18a10e1636f873b0e7a057c8f241ed859e0f8a00cc27b156e09ec4ae801914d614cc1c281ed129a251c32582f704f61fcc31a86df072a1cec39e82a10dda420c0af835307c9251e1ca8e31121f172c2e686df24ba1cea3f9c5cd0ba2095c11c45338a661bb456c86eb0dbe1614597816d135514ce13d85330dda0e543f9890f0cba194c733838503da252c54789f307aa26ac522896d1006194c32e86ed0b96174436f832d064e49c485e82e106a6079c77c9001128d25b613d895d072a1b7c401873d0c5a224a4a5c6ed0bb1243e809890e928f16540d08177174d24760709178920330440d98bd291570cb4401c3950ca6192c36f873b0d9638c23f9c32b070a07b429988030fe63d62401c32b070a07b432e86ed077a0f823f9c3ff07c11c8e334866f17291a7e8ef8a1912f916662b281388a6700645354385870a437c1ca86ed0b96192c2e886df0eba14cc39d873d064e) (ReplayFast.packedGroup 6 0x194c05784c90b96173c23081d68c6b11940064633a46610be37586df085e148c0ad9141022d181e3f88b7888cb172c2e7846925190f0667e8ced0a6a30a21c6c5c10a45087610e838d0a5a14bc611438d99d614d461342418b96173c23484a70866311c25481971751075e2668432811b172c2e784690866145467a85cd1e4e45ec67684b50a5a194c32586df21de137c3b68b6316be1de400c400d811a00345f281d719ca17342e78ce7071a31040bd846f048212c425a8ece848303540dd90450f4a09021c6c5c103ad003604686eb0cb60034601858303ae3394329864b0dbe1704620876d0eba339c00c8577034e1da4669838d184207248868a170aca1ddc50a438d83ae17046208ce7034e0234672817b01f2119489c82b58f7609063e781da83af0f04046c1d70119088607c90e683af075c3298ce7034e0ad46718221071a1db400c876919a6090442485cb0b9a015c2a987270e5a1ca4229897d194d090606e8b931919088667382b5034e075c61082210f8a213c6738c2108ca338c2e585cd04821564393872d0e52329c8078ce883af00340eb8c028b331bac024804d0a9114ce07c811e89c70af43fa444d81f620d2223c64b217110862a0851e87831bac36f851e871b14ac2968ce1062717342e78f3e856b00342898c02844303e4232811e83af053c2898ce2801b003487b85bf001a0604672408d8b7e310200ec25705a621f2006c00d194e0524083802f0dda173436f822101ee00741958353021a0d443d787b50f6e32343d287f9101e02345f2803f01ae3dd4229907d07220d643938ef718ea44cc15d8c21128e2e2c674408d81ca03dc0068ca702920074195810d0f6e203c08386ed0dbe0d4c11085cd20fa0d6477b8c75152e0d7c6698c21039202348368c40811b03dc0068ca7003a0cac08386ed0dbe0d4c0a4810d0f621f441a881d6803b03dc0068ca70292007408687b10fa2023462082b503af323406e81d7034e339a15ac00d01ee329c0a4801d021a1edc4078221172d02360068ca7029217342e8808d0626316c07b800d194e052400e810d0f6a1e7c64682b517760a3418042b5820e1bac36f82b5233e12ac29342b58626316c07b800d194e052400e810d0f6e203c3da87d9044217341438203207631d44c7838d19d20e0c15a832c871b003465381490c0a0e42189c0f7001a329c0a4801d021a1edc4078221219e33a43958390860301fc06d8096803b003465382210292041c01786eb0dda1b942e585cd0ba2173c36f8331065e316c65e803906a20854867801d042e3c941548c8d00ee33a41438c751776036c021904d0f3a1e448a18b8b19c2436c779408d811a31d44428802844703bc83642218b96173411f8253049e33a464686c908e218ca058c251228500360068a8504422eec0be80b1191a088c189830119d1088e1118c41001a08845dd817d01ee1ec41c6810c860300345428221177605f4058830119190e360a585c119c502c606d80b120990c061118c41065618040b08b4b1ef1088e1108bbb02fa03dc00687b1150a051c87283c1021a0a1c0588cbd0656323413180f106260c02110c0f7044200343d88421188243dc0a3810d0656437462d838d04460924126880c871b17342e7845300aa111c1778ce917161164610838d19c21f0422587ab096213048988be4888f03ac01a8ce31dca090422b8ce902ae33841338f008443010c1108ed718e9108600687b10b8216fc671919119c90f0607b800d0f6205fc086832b0666437462d422381d603dc00687b1188243dc0a3810d0656437462d8333197a088c646826306260a94180c3011b4e408c1ee4223805e31040a380dd21ee339c0d38f768383038478140b18b961744143828d2096316a006c7bd001a3b5c1b9836f06b230840e08cd2801b003463a8223184204fc487802f00861ef41c6878d01a203d41e082b701a21ef4413846f08c611c46718ce119d244b429885ef033e02c421f924317c9003663a8223184204fc487802f00861ef41c6878d01a21ef4111838d184231d43ef8827078211bc231847119c63384674853120f617bc006843c878331d41118c21027e243c01780430f7a0e343c680f50dda1b942e686df089a338c868842119c244b40cf83c1191a0374223444d98ea088c610813f121e00bc02187bd071a1e3430388870782323406e85c118810e3661085cd0b9e114c12082ef19d21164670844b089a13042958ce717ca06fc44342ef84ce1cdc8ba424188a61bb437285cd0dbe338c22b90d11201070688581c119cd088e29981570c6a334c1778c8d01e2088c5dd859917ca072416a80c7003e04ca111c7a70c6a334c1c682ef191a138c03580f104c6055c29991ab009231d43ef81070dda172c2e882a318b63bec0f4824110c2088c8f28ce90bde118c67045998f4e18d4669838d05de3234271845302ae14cc8d58c75008600bc0698337033e04e42b38ce302961f5a271c0f104c6055c02484e300f2067c0e281c9006a31045f28bbb17260cda177c6530cba0ba417782e101ca14cc0ab863519a6197432982e905de0b840e481390266007c48c8c7504860e3402187f7005e1664620814712261e322ccc1570a6618d4669865d0ca60ba417782e1039204cc00f80c90b3204e248cc0d101ba03246208599898217046ee42ef8c6a))) (q (q (ReplayFast.packedGroup 6 0x1b7c291803b0dda172c2e88359021e0b7c1be80bd21c203ec0a983270e6e0282132c32d0706043c94941af8dd61b7c00684690a46172c2e78433092218d45df807501b2457c5428595005a33ec0d78429208631ec1328bbf0cba192c2e68c0705be0d1c87f82b3198a317c1488980835f18d45df8595085233ec675804500ea036401685cb0b9e0034234843309221bac36f85230076012c0d78beb01ca0074649807f04a202641c2879d21c21d0c91941af81b200b42e685d122d21e743cc87a50e8608dc11c82b7066e06bc0d48cd706ee309a3a1c23f04b20b7c8a145958b96173c00684690866124403a85cd1e4e05242588beb19ee11360d8905686df194c32e85cd0ba2096411b82391e120dbc0788fce871b05ec0ba8c0885db0124226410f88da172c2e68fbf250a26b205ec5cb0b9a317c14680bd195e330c1c786bb0e4e18ba05ec5cb0b9a3efc35d82f0816b461c176407d80ea03542e6800d21a2228c214838d21aa1194120807d17962efc5d38bbd175a14c4126879280fb0034232824100ea03542e585cf08d210cc248803b0ca617342e8807d22d21e743cc87910f4a08fc65b810f009608e415b802b00f202d407880bd0352314c1b78c1c8b232efc5d38bbd0a620684110436b8b9a003423490d1114610a486a85cb0b9e10cc24886eb0dbe148c23280750076174487f824106d6011c072802b1e2601ec11f8263070a10be06e80d917650e161c6838488533d24675845f19e50e360a78141184d0e167ba878d0faa2a140ec809903422e9a1b5c24121aa2fcc5f58bd717462f3c5f3845f029e093406c842e808701140218c7685bf053c138c14d195d0906018802d1759043e11f887d196d02de67d911b19e502762e68a93021e0dac3068a9a80eb01d400686eb0b96173c36f80b717a6011c23484a708ca03942198c47175212441c68c4f013a09041438271188a148c87f8c39030a01fc2c8842884e30904627803b0ca6197432586df0a2a430461c873b06a21cac61b86cb05bd090662786530b96192c2e886df0426175c12f8c370d9630e439d81ff8d7a0e1204ec38d189e11a407284650dda1b7c61987430a2a2fdc120809d0b2a09dc61c873b04e20d4c3958990813b14545fb85cb0b9e10cc2488ba900761e8c3da879f0fb2027c04e80db001230dc0ff827718711e8e5fb80470cba192c2e6905922ee304461c854102b243047848f2313011d0e1c68c4f0b96173c234843308ca2ea42538c471cde137c0c289c08b2341a4423438d88ca2ea42e585cf08d210cc24884a7188e2e8461b80db071a061482687a310b616442bb8c4a8e6f0d2c867438d8b96174414383270b290e163958b42816f170405b414989823c9a05bc00d0e6e02da087c5cd153a2a4a05bce6f001a194c37585cb0b9e11a42198e57099a137c798917b0eda00642e585cd070a1fc45bc8cf71a061ca41b58b9c80eb003403a80b7021e00340a486eb094e1b7c1c646e587da0062319c07d0fe905260068465015e00ec0a4804924d1052600685150b9a12c479386eb0a92172c2e784690866194c32586df043a43bc26f863324fe1db400c87f11375043e2e684b11e4e310c25a8c4a816f01d400680b7021e172c2e78c4308c210cc24884651752312c0dd9056821f00342e585cd0b9e11a4219810f099a137c31989b5136649fc1b58cf2821f172c2e784690866035e2e680d3899a3c9a05bc075001a034c39b86eb0dbe129c1c6815b016e172c2e784690866124482b819f017303bc0f340b788ca2f2c05b80b9176502ee09f924e8173035c2348465007602e45d381b322621ea43d987bf0dc902e6040825101ae1164077803f015e012466681551d9603cc07d8ba5222205245da8f0904be2ebc5d682bb03d202e483d87dd0f5902de2328bcb08d202bc01d80810f4e02ec02880b70f521ecc3df86e5174e0124765874301f62ed40a48ba4817711943d384a7178211a42e585cf0866173405d82b7212a2ebc2f782c51772043c0e284cd13f9043e3d38081174e2f1c2bb85350f9102ee23280af00761e9c04080bb0f521ecc3df86e5174e012476580f301f6043c5d247a783762f1a372d05901f22e9489686e48e6f172c2e7846d0c6610ca372c515177d18ce2e585cd0dbe137c2e0843f8c5e3efc39e40d38b9617342e78469094e11942198ba9092200b403e80d30132415c3ce8799033e1e9405c82b7087e49cc61a82bb173230da21fc7b3103e00fc62784590c66311428a8bf720b2304421f8c390292094c3c8443f887e0dce1b98ed6887f313c22c84351e4630d421f82c50a56410461f463388b21f8401f86eb0dbe153c4108523187243fc619824d232e304407d900122e20d641b98c3f22c630d20ebc6eb0b96173c36f926108650236073917880eb003403a846517521ffc0c28519188d01d631a800d094e11a42e085cd03ae3c9c37580af00761b7c291807500c208fc76580f301f60232217c5310f2502360468185174e2ef45df81b30a62115c873408d807e33b45e08cf5185200b40698457036605143c1912c80eb1bac36f85230b96173c21980ef00ea17340eb8f2700763334217807921a218cc0468cfc8c67012c0c38185176e2e9c5de8bbf175e0d1c2988bb5222e0d7c48a407580761bac2e585cf00ea01cc02f806d02c618cc21941d78cb6) (ReplayFast.packedGroup 6 0x364016846b1742303c05b804508b223a201ec0750c6a003400d8515000e2e9406c802d08d6143c0eb8ba1181e03c405b8491007609dc2a88bcd009200f4026916917ea30143ce814120cd001e006801b08d6143c28a81d70c6a2e8403a86ed0dbe001c06c80d517962e8c13b835106a62ed45d6833109be15b404e4007816e001c03a81470f3501f6006801b0a1e145406b81d6800f003400d850f0a2a075c31a85cd0132001c03e80d3177901f603a800d0036143c28a81d7092201f204cc00d003611ac287851503ae18d45d0849100ea01f45e54007808a01d40a3802f001a006c287851503ae18d407880b7092211ac01d8459017a02ec3c691110f62001c088809906562e9c6008049175a15448bb8bb4817b003400d863501e211ac01d8253049a091c05e8bb522a62eba05ec00d003611ac287851503ae2e8405b849100ea45a483b82870bae32dc00e8bd680fb0364839902500f902de006801b0a1e14541c6807480370034253801a814341d404c407d82ee457a00dc01b00ea05dc00d863500ea05ec5e0401b801a11a400d85cb0b9a1b7c21f800d08d2172c2e784df0865006e2e585cf001a11a421984e1003601d4050814f0b96173c00684690866124436f86350b9a174405b842f00fa08e476b823f0e7e0cb405e90d1114610a486a8336817b01d431a85cb0b9e0034234843301421b7c00d807d1dae1cfc19685cd1dee09042e88239047e01cc11e80b7085e053c24886eb0a4600ec07d82ed026601ec06080990566076203ec0b701421bac36f800d08d2148c2e585cf086618d403a85cd00fa2f2c5d9810f065a117c02381490e7e1644789839d21c101f687c80750c6a10bc00d80a1029e172c2e7800d08d210cc24886eb0dbe148c2e6802d00f902de00d80a10c6a172c2e687f3025e0124026859911a22334464810b016e14c430480bd177904be00d87f30dd61b7c00684690a46172c2e784330c6a00ec16f80bd065a481439f40bd80361fcc03a80a1029e172c2e7800d08d210cc24886eb0dbe148c2e6802d01b201f603e90d1114610a4021826480fb01d406c814f001a00ec07d815305da04cc03d819f1e39006e37586df001a11a429185cb0b9e10cc31a807500761bb42e685d1017a06bc00d84e104860cb406c807d025e221412b8f1300f2054c1bd412f85d2327a03ec00d007611a42e585cf086602f410a801b00ea02840a786350b9a090c196802d00fa0524159812f03b30764478407d80ea18d42e585cf001a11a421980a1017a00ec00d8243065a00b410a814f0852010c1b787910f3a04ba00dc0bd0dd61b7c29180490036017c88b836b21fe01f2097c0bd06b201d4050814f0b96173c00684690866124431a803b0b9a090c19683790132228c03d90d1025e20d210ac6eb0dbe148c2e585d1047e32dc87c90ff042a4a0402480f124650de6016809922d200245f98bd9211e2f9a16fc6eb0b96174416f436f817a01d4050814f0b96173c00684690866124437586350076174402380e504860cb406c833705bf08fc65b92330429090e36f836e835f02f403a80a1029e172c2e7800d08d210cc24886eb0dbe148c31a803b0b9a037412181af008e03940a4842905be010c19b832d06df21d439f42df817a173400681af029210a437586df08d2148c121807501ba02840a785cb0b9e10cc248863500760b7c1968337008a232c46788d70c0a33ca19bc02d04cb1e443ce915e835f1bac36f800d08d2148c05e824300ea0374050814f0b96173c21984910c6a00ec0d782b305be0cb40ec8264865b2f2c174c4df13810b7e36f873f07360dba159c5cb0b9e11a421985cd008a00fc46588cf17ce2fcc3018f27099e234a0ecc45f03b22fca132c02d0b961e4444d879d050e0a348b48f1117ad090e1288249049e319c87f8cb883b3172c2e7800d08d210cc24880750b9a10a422f8f270962113468141af80ea037417480bd0142053c2e585cf001a11a421984910c6a43e487e810f005a06bc6428bd908be476a0d7c0750c6a172c2e7800d08d210cc05080bd021e00b487e82e921f203740a78491035e2fcc22f88e8835f00b42e6916905761e743cc87910f4a10a47ce9054821f197432982e905c2172c2e68bcb17462ebc15d89871312180c26f898a817b01d405086eb0dbe003423485230b96173c21986350ca619742e68ba1085e06bc12182e1017a2ebc5d18bb3057622f408784df24c902f60068469174201d40a785cb0b9e10cc24880bd17ba45a454287d103b206c464d4243835e1bac36f85230dda17340238149021e0df41bc8545221906be0258264817b01d40a785cb0b9e00342348433092202f48c58bd8817b1974329800d08d22e841708243017a0aec4c240bd86b2172c2e7800d08d210cc03a86ed017a043c5ef837d21c20cac73c40bd89be432a050c5cb0b9e0034234843309221bac36f85230c6a01d4329865d177e03648af879d0f421e6440587e50f4a06bc5d08c9305662fac05e80a10096399c45e82bb18f502f606c832d18f60aec19b819f035202f2159c00d08d206bc37586df0a46172c2e78433092218d45df807501b2457c3d087e50f3a202c02380e501420acc1c2813d05be099c7624385a39a01d2159c19f034202f68008c26814300342348ba11926099463d824300ea18d45df80d90dd6)) (q (ReplayFast.packedGroup 6 0x2f9c003800d06b62fcc2e885cb05462f5c2ea85cd0dbe2f642f7809f0e722e3a04fc35b0e522fca029cbeb17e6172c2e686df0e7e2f7c3978b8e80a30354004803d17ce001c006835b17e617442e582a317ae175401a80d10b9a11bc0298bcf00a22f642f789690aa24a045ef835f157d014e2378075000e0354004803d17ce105c006835b17e617442e582a317ae175401a805501a2173402481590aa201e45ef825717b217bc5b68053104610ac24884e9114220b45f780190b5e10f2029c1e900aa014c3ee87db1036089489383870c1d01d6004803d0ca6196c264405180961fcc2a89280807b001c006835b01aa00245f985d10b960a8c5eb85d501a201341898463007a034406a800d0012001c1ad8bf30ba2172c1518bd70baa0c4c2318075095614ac028805500a6109437586df0a822fac292855302a603ec08b884d233e0cac3ed8287040501d60268007084a1bac36f8421007b2fbc01a81d50dd6172c5e78547035a15449408bdf0fe62f641af81cd13a900be260809880371bac2934009808e00d40418835001a00741ad85d10b960a8c02780d10dda006c0178f7b01960adc16a82cf00ea026401e80090d6e319420c8c58807b03cc003865b0dd617346098c151846042c82981e9082e41ec5688583007a1f7a04cc5cd0b9e2d92004c00700ea175404180d1005e032c0068f7b008e00d441a801d0dd61bb42e585cd0dbe0bb409685850d6e0c4c00c8099001230345fd809f180900260418f7b01a2032c35b80190dda1b7c3758585000e17540cf8047006a20d4079801d0b961734004833312da332c6368cc1013f2d742f78b848133029c883400980a2014c2e5810d0f5e1ed43e387d9224e0804640800916ba05ca03ac00d0106034401780cb05aa3dec1ad8cdf0d6e1064681402f8036011c01a8083106a03cc006835b0ba2172c15180d10ca612c4260802f00ea30c404e87750832337a03ac5d1001a172c151835b0106011c01a883501e6006c25884c1005e069c2e8800d0b960a8c1ad8083008e00d441a80f3003612c4260802f0dda1b7c3758585003a014c0688007084a194c32e85cd013202743ba83bd00ea006406382b7013e4a242ea8c5d087631642f7882d15a21f741f68226813f13040238035010620d437585cb142216945048545024a133427e82f3205502760e482d5018d026600385cb0b9a304c08590530baa43a45c24075818a174400685cb05460d6c0418047006a20d4079801b0962130401786ed0dbe1bac2c281d50ca619743ba81cf077a006409580750ed2335203ac047006a020c41a80f3001a00742e885cb0546013c03a876918e101d600384170b9a17bc21d8ad1104e00f462c83ef07da293a01ec0070066172c2e681e90baa1dfc0b88b84805f1bb436f86eb0b0a003400e804f01a2001c019865d0b9617346408c65185a33bc68181e9005e105c2ea85ef0876286c5c2882703921dfc1de817115dd00be0cf81a5018e0b5466e401b834200340418047006a20d42e885cb054603cc829802f003a014402a80d1000e01d406584b1098200f46408c77082e14d400d811e807b1bac3768119020a03cc006805101a200f486c811d043a0d7c8718263196a14d4654407d882e10e203ac5d1001a172c1518083008e00d441a80f30dd61bb408c810520a600bc16a803d01e6003400e804700a2034486c811d0a560c4c03a836506be3354652912d04c6057427e8cd680eb03cc6388c7706ba44b46358c7b04c6438a01ec17b056900be006801d00a2014c0688c6118fa07a40d0802f01960adc16a8cd906ca473c08e402f8232014402a8007096213041e08ced023e105c00dc7c1105210e2006c0dd072a10bc041800d20a63252006c0dd085e0e54023817b001a00bc01a8083106a03cc00d8c9a805f06b464d401b83b61f3c3dd90d90a5614d41898c8e801b011c01a8083106a07b464d8175034e41cc3d887d103b5001e03a803d028e00bc003800d0036143c28a81d70922119421790c9013a01f404f87d10fa602645d980b11779027e03a800d0036145428784652192001c217803d028e078204ec075001a006c28a850f08ca4324003842f007a051c04f809d229e01d4006801b0a2a143c8648007085e00f40a381d709221ec404c8111176a0cac19890cf1759027603a800d0036145428784652192001c217803d028e075c248809c813f01d4006801b0a2a143c23290c9000e10bc01e814703ae1244177809d9796453c04cca850f62028201ec00d0036173401e855d114500f6006801b0a2a301403a8007001a006c28a8bfd01ba143c0eb84910b96174423290c9174a00f460782ef17fe05340f087d1150a027c143828d064e2fe201ec00d0036145428781d701322ffc270803c81331164003800d003614545fe825108ca2e9401680750a1e432402280dd029a23a201ec007001a006c28a8bfd08ca2e9403a850f219211ac01d865d0c9617340b28f0917f617bc01e8bcd008e13f4860825f17f20a344c0403d801a006c28a846b02ca00ec7848bfb0bde2e9403a850f2192001c5fe81d70922194c32e85cd015e45a415d82e10f3a23e43f0807920f6097c0f48bf8800f003400d851508d600ec0788ba1000e303c03e8c05007a094c1238bff22a62fea01ec075000e003400d8515007a2ffc0a68635174a) (ReplayFast.packedGroup 6 0x8d41ea803511d62384462891111b20bac49d805b021a24dc04a821f1a1234bc0d48d22814f01ac0698711006e00e476e83d51906019c03280111eba031c0f3897311d6231446c892901663654050c037006a342c0c48d7c80d702844a18201124a041447080d311d6240c1e7810500d6180408580d300ca01a40ec8309024a028400a803903da0bac499860303fa24dc73286af23821dd41ef83fd046901ae0ec893b029204bc100890303b20284034806b1286249408288e1079e05cc05386170efa24fa082c0d300ca01a40ec8309014204141f09016825f07841f380d300ca01a40ec83090402240c0508035007207b44a189250cd2042c499812f11c2041434682af123e205418885870429078606988eb002a01a406981250ede08dc03281d90612080400881e1019600d401c81ed04a20bac492824311c109466d78e8d058a39da121c7750d1a31e2120c1d9044b24ec050877d1285085637d83c51f05080e175893a8403019403581d903c2124427441ed83b224ea0f0c01712e625220edc0a112850436050810d12490766450812483af3f3449b41af81a623ac47082eb035d072e3ae868b07b906be06988eb126e247c4888273058d05ce06988eb1266240c4708da3127505c601b8035059104be0698065007201a414382eb03fa0c147354125802e2522050c12f0141043e10f86d88143049405080d300ce0194034806b021e23f445d82e50c7205c485788ee82e3034c17288fb0c1a005c47f859711ea00d42c58f370b3a1a2c6bb809511b9043e172810f0b8e2d0c3338699002e25c42cb89650e9223548578f37225e253c34583bf08f2466c472410f802e231485789490b2e01a403580a105ca18e40698065125e249449d83090b16183479b859d1d221a2c17588e0816319cc0584017802e250c08782e51275043e00b89430ef604bc49f410b807200ec8e5410581a6019401a803900d21a3413c8309055d005e92f8173002e4964082803b006e44943888c17021e1bbc8fb8933125e24ac1df86f90215005e3bb817301a600dc01d8171020a005c0e588e711ba23f41e78703224a043c0d740178eaa1a0400b925883971ddc0338065006e00ec034806b0396237c4868703224a043c48388bf021624220e5c8e10d461ddc3a3806700ca00dc01d806900d609b41e781cb12d61c0c892810f12ae042c4af41cb879e19d42e381fd03ae176c0ec8fff114e17d40e5887a83b3124c24c83390c8d075e1e7867510c621b442e878b0fde229414c84971ffd072e24a829882e31be437d8170835f23cc08588f483571a9c2fc41739106497a0b8c1051215052606988ea81e70c3c079410d8cfe005a069c10d025e0434381803b006e44940a480d300ce00e403482b90ada305c087859b0dde369477d83bf1286497c4958925125e30bc08586f912650526086856d02e2034c0a48943021a1c0c39c89330c42497a0b8c0d30292250c0868703007600dc8928cd10df20ae4087859b125e2314495892512060f440854149825e04320a3c4ed0ba504be2ce82b8825b186439c4125814224ca086c0d3127e1ddc0868942821f00dc01d84f30b26149a086c2e5127e24ec3bd80d28217169479a4105807200ec386867b0bd503ce2e38f9281af0a3c73440d39292034c35b88d881ab374c0be8d3681a723142008169123d02f60dd81b31c2102ee6cf81b71b0902de8ec8dd4816b34640bb8dce8163171c3c587e71cc1029e01c803b0d0a47a42f387010c6d02863838682813f012c02386610cae0b9a04ec0b503bd01d6230923880ab032c01180210112022c2fb87150895014e19485d880a3141c28b86f0809f1b842c992450ed9006e00d8006807b2a343bb8a8a805f0a941f2401b884a1b7c00d400f800e109437586df0a4900362df8007084a1bac36f85c10a3d002602a800701b20354006800917460d6c00e8bcb175e00bc5de84170bde003c5d380f9034200f421e906f21b100f60178bbd0a6a2f1a007c00901b2003406a8ba3003a2ebc1ad8bcb005e2ef42f78047000e1bac32e86ed0b961734007803702a600f45db83bb15a20eb45dc81c9221a15145e384fd034e097450d85d5175900f600480d9001a03545d1801d175e0d6c5e5802f177a17bc00385cb0b9a0a845d685d51661003e06c8009001a03545d1801d175e0d6c5e5802f177a17bc02380d1000e194c32e86ed0b96173401e82a1175a17540078967013a20d45dc83bd034a2b4450d812b0eea1b9455f400f8012036400680d5174600745d78bad03d2001c1ad8bcb174a03dc0ba802f177a17bc20b804f00aa00cc00f807b00a22ee40d2800f0f0220bc3e5843b087a05cc2d18bc680a3001c1ad8bcb175a17545d286ed0b961b7c0e49171178e2ed41a981a70662274201ecba502ea00745d7835b1796197437686df176e0eec01e801f00a22ee40e49171178e0d441a79115034e25d2028c5cd075a069456889770bde030c04c8bbc807b00745d7835b1796011c2e6809d17720eb40d288c315a225dc41a85ef025a0c4c5de40098ba200342e582a301aa001c2e686df06b600245f98bd70baa00f45f3807500a22fac04f87f3110a2f8c05083730e7e2f7c02981a50e5e2dbc50e843702622df2050cbe317d62f9c0ea86eb0b962f3c2a485310356072c504409f81aa00240288beb007a))))) (q (q (q (ReplayFast.packedGroup 6 0x185c22546e79c621fc43bd8b488dcb1acc8e946d3880e3fc207ac0f5024106c60d881a91c5d1b262508a6a8d8f1a1c3808eda8d6b05540b18546865f30e45fb8f0f18760cbc0bf898c8d27060c69b43438e220d0c37846859c6a091471f4683829a49da33fc2d304ae08d2339d15b071100ae7fc802a8ce302d40c7911e8cc305fc0c18d12816b3e8c05a40bd817602f40d081a71b21191e4ca89790c8b05bc4cf40bb817a02ea31cc1c72059025e38c80968c6b18bc2338f271ce1184e2768fb90125107e380841e8c1f1c442e690888c130d3c7a545df8b8615660b080ef03ad00ee376803a898b05142988558854f27944f985a513cd0a6e14d82a7098909562ef8fe504a9136e26d857e8c0712a4075846902b6452c8cf910100f2008c10690cc89b7136c80045ff81e21b2423884e88aaf14c407a8556817b068c05e45fd8c8221fa165c797059508e672581751bf107d60fa8238804f009c86645f98232068440845f782da27622f8c69f13bd17be0bd81751c05179e10f81708bcb369429245e38e3e1c6c38e8ab88bbb1bfc2ce856d2125175e2eb8d750302347a2ebc17d030a380a025c04b04b601e2107c14d041d1756351867083e307c410b45cf8d321a5c3498a6c8523135c2688078851701d40a440d78d8e035c14582911a9d035e06b8d448b3316942d489ae8b2b0fc44c24591a3e61ce22bcc6171e8d154e47b891703ba258a2a8c6a10ed6486c230871f157111762ea845d0c25152616b8e7b0cc5150618791b08a7703cc42a450f8ca20ee21dbc71106360f5c3b2431da0ca3c441db4213863a084a282c59d1dd113fe38883970e7513f6378851f084a001a27bc437211a215a1dbc319072e07b2194c329076d08ce130826703d904ae119812a89c31a6c34a8a72853b03ac14e913522c900b601680db1ee91376020918308ae1e0a26dc1e121c1129e0a2855911c600d2250cec3149a0fb4528444596020bac52c437f8b961c0437843238d0e1792140c319056509f61b2853a82571ac42ff8445018a1014173828104fa0c8c015812b06fd125e1f79028892b11e42c5857a89270974159447f8c2e1c0439d40158dfe18647d491d31e5a1ce42378165002911ae30e880488cb06ac30c84350e72153c29b44618d361b4a22fd2471e6d1166116861b18e511363a4924c8423045c0128210840f159473140a3840e028c28f443f81d613a221ec58f1d6d10ee23484e8887319e4250436383c6079403c42ed89da16bc21b871b0e8a486c1768ee311661d5c4218ffd06c614ea193c3f1064d10be41b85da88571ad47af423b847608f403b8029089510a639084370d3a168c23d84ed107a12da008c01109fd108600890a4883f00442f14419802248ca20bc01124690c8e008832287eb00448f143df8022429a1e0c01109b50eb600890a8872b0044678438d8022333218fc011063d0e16008855086f30044776437380223f721b7c0111e310dae0088f5086af0044770435580223b621a9c01110e90d460088892869f004423f430780220c1a19cc01111190cde0088f0886670044780402b802200aa03cc01100f10cc62d78a04865b16244cf4327843e0bb2182c6f919390c063a786f085db1b647a7921a85d3171c37e830f0af10b8637586e70dc23eea16fc1430239099634c8264802f036400b421586220852167c5a31edd0b263a48db0858f195c20f41dd87d207720b9c0e502e501f622a807c85831c447f442b98e22191215ac71121150ace388834e85471c441aa429989e2153214ac7110bb909de0ae815f0e810996336886a84a31d147fb424387ea484a120c6e10a090896335917e83df0d2c0f7420f849e430a0d7c1af07a60f4451540a3802210c427b830708fe028c25742039e2e0142100c1a31b1d07ce278856101a507b6388835283c30c6480d405b8cfe06ac02d85cd0ae63ea426e81f31e1a1b0a0edc61b1f4d076614781830601075e00886f6835f40dc4c64173898203220b8c26d05d622043f48e08829313c4612407180e201bc31b412f8e2e1a5c21b860b0be2049643984b6821b004439c8da504ce3f5a085c0c50d720ffc7e241058b5e16d450340d38e06148a053c14d03bd028683185fc80d711dc34b84b680d303bc8bc40678e0631ba032c66d04da0bac14a403b80221ba47c58f688073039482d403786e20d5c38882c0806b051408f401782ee1e6c8724015802203c477685510e75004e008804917b500460088241127d0046009806b002e034c668801103da25244758911062e0fa400a83811f0e075a00ac01101a623ac0358cd11222005c4a481ed002600dc01c834d077e3e5c40b8f85210e075a008c011123d004e008891f00d600ec009820f1265004e03580390076004c8388932802723840098933127e19ec112401383b60f240358cd100221c4401c803b126617a433d8617035e24ea008c017129201ac0698711006e00e476e83d519060c6c032801100260ff400a88eb118a42d48db80cb1252236401a80b3014100d6035806500ce1c4401b80391dba079c00a80d307aa320c0b8401580260ff40358711006e00e476e83d501a60052009c06b0e2200dc01c8edd07aa034c0538013080600563b988eb04062382009c0a700ce004c099806b00ca1c4401b80391dba079c00880d3018e0c6c7f98069002a) (q (ReplayFast.packedGroup 6 0x5d40bb8d1e8c1f370471642dd8d5a0b7436545ef8e7e06840d28e2681b3036471c80db1a71036606e80d91a9917a6555838714fd0bfe32d8ec885f70bf41f242f985f20bec03c42fd85fa0bfc03c4317873a01e2188c317062229da2ccc2bd0c65144e923875c898b06ec6cd448d9d923b5424680ca884f128421386c8896b12d462681bb17a912d60d181a717e112be07281cc817702ec028433189620cc2256cd8b1b2d02ee37180ba85e71c9c17942d184ae0b4209fc4570989005633e8014820b16a408240f5827e03d212ac26104a90636314818c8953099c6f144a38d5a4182241ccff034e3122214cc0b02ea312214fcef9053e12f21bbc9a70ef626aa194cdfd02fa35b2191c4b51d5d0bd68e48e6d0b0102ee37486ed01750bce3bd895c843308642cc89b10b5e26e210cc9bd137e168c4db421796e6085c2d485a516c1085e5b385af16ed084e07d860f21c1064e0c9817b030a34ea108c99f0b4a2672106c2f505e601e20d4c1a9041a061c0bc8dd4841b05fc0d4c1a91b9e05ec6f941a9830205d47224199833217bc0c08dd68333380c0ba8e5a832735d40bb8e5a831f05e40bd8cc8816f02dc3c181850302344a0c6c20d0645062e333866d147504de109821881cf039c0d3819281cf383c0db8e5a80e305a40b58aea803725cc00d405992aa412200dc01b01ce04dc02c85c100e2063435d8fcd0ada06a47cf90af20a2062a0c6c7a100b104de2bf91ef01f5039e00d85130a2a1aec02c879f0efe1db2038c6b723e1016609b80590ada006c35d8fcd0c6e039c03890510afe1c6209bc0590d7611bc21f40e780b201c4046801a80e3016400d86b723de3f2c07d87a680b3006c073856d1f9a1aec02c86370b8215fc7cf90af1f9a04da02cc01b01ce15fc289856d1f9a153c35d85c100e206343138fd50f3601640058217085101c6239807109d1063600d85130b82039c2bf85170a2a15b40af8fcd08de04dc35d84e900de3f3434385e904220d2c0c74137801604dc33840e781ce19243ba84030036144c2b68fcd0d76063431b86890d1a17041f1818f835a066435e818e831b006c8f780fb0d7617043ce40e78036144c8f780fb0d6e145435d85c1039a03943cd80cb090612ba00dc5bb01ce006c35b86d280371aec373801b0b8228642b687a3215e3f3431b8f9f0f21006e073815900921b9c7e6854f0d761e8c2b6863708de170407584a9094612b403c8faf0b0213343b89085003e006c7f8904106ee09a477e878d0651006e073856d0f461dc400d87970e221704201879903191e8e37386bb08de25cc21f41a988e62f42073c9730f5a06a407387a90f4602f20d4c97308de1b9c2b680e701d61eb43d48fcd0d764144274863703511eb64b9846f0dce03ac3d4854f0d7613a47e68fed0853278c4f389eb08522792073c6e701ce058c3d481e6831b42bc0d686bb1f9a18dc0c68f9f00151eae1f183e1055207b23d4c5c10d6e1b9c4b991f08f4f17040e6418b8ce2002c0c54719a15e06a433846e78b821aec2b68fcd0dce18dc8578f9f0b363f340d6800b0e3106a60d486bd0317062c8df46e792e61b9a3d1c6611f4a246a373c6e70f431aec3cfc56b195904de10b81368dcf25cc35d856d0b7611bc2e0854f09d21aec7e680710dce4514194479d839a1e6e2b580e509d11e660e5870907c1072e0e583e08f2f1d3c0ac810321091b9e8d486bd0e3106a637381a91b0e385a10ac9a9131a261410a89948f2705dc0ba8d16878f0f1c1e58a428f2306b43c6c00b031918de239863704c245aa3c1c17b016d1e060be818102fe357a158c68d05611dfe32492368e871bfc3b0466185aa246a0d6c1ad134d17e61a687431c8908060bc81751bed06c63be8a00835b1df44d440b78cc202da0cdc5f9040220420cad1dd07c5064e0d08e2c8323171c128418f831e06440c9877e832334c40cd8e38831f3a1471b81911a9106260ca81891a2a063c6f041959c6e34c40ca8dca831706c40d68d92831306240c58d48869b05e40bd81771abd0a1614280ca8427084c78743299346267c4cd8429133900ae85583290055084e109834c8eff063c6a6476f92fe0bac4c24671861227ba197c6ed220e0cba09bce13036e397a07dc0fb026d0c263be89f085a30b4418441ad835a370a330c17502ee347205ac6710cc202d23b2c17502ee348205dc0bb00a11a1e3438e7081770d0405d4757934e26341c389928e87060c69c473f9c1e06d472543c387860f4456b473b86960aba0fac25703e906660cc873b1ac6064c6bb473b831e064475641999a7a39240cd8e5c831b06640c6818b032638120c6cead031a37da0ccce491bb2066472e47378c92480a38cc7190e3737640be8d3c8177057c7d940598176016469e8e5d1b4225ec72f471982ea38140c681911a411c5634a8b708e0f193c8e8460d95aa2cf45598a6707d2201a305c8ed23722e42005c00b152a2cd2001c4990005085e0d081a71c5d016602c8a1d0c16286a02cc60d1441002e30689c2800b069c70e4003800a000c01987910f3a126489f800b00b1000e3ce800283e307c410b85d10de107a60f488aa8c73101c3b889730c710ad615a91fc835306a40d68dac8def275c1f689f284bb097413181ec8dcf365470381bf1c7511b64a2844b8ef2253220dc6bb0dcd01d6236841b00ea) (ReplayFast.packedGroup 6 0x11063bd8b12869f0b941a78fd50d110d3e857834f1faa110492d44518ef6299a220c77b02da2caa1a7c59d0e121d3479b856d0c4e1eb43a1864b0e0a09042918341233904961a7812515ad107e35c91d30d72110420f8362875f182c5cd4125824a0d3c1d743ef8e220fba116c61f0459107e115861f0bf50ebe773922a869f04944b9812509aa0d3c56c834f075e04921f7c3170e790ebe773925a869f04943bc87b71dce1a1a173c71315750b3e2668b06857f1ac48e988c108d6135c1a9412b8dca04aa0d5c71d0e422d02092c1251142049491481ab057e1efc56b40af886e17242768ec1059e0d3c42b80af04d63e143c982e686cf137c58242bfa4520afc1b38aed15ce2b842c684ef10ae1e243b188a9113a0c141f78af115ea30bc26f842509362b721b3cacd1596163438e84ed0b4a1ddc56486a108f613bc771885710aa1e241f3883f108622a456a86ad0ae6469451783e3078e457418286f3159e119426f85cb0cf630bc5688ac723ce193421b91d51ab50afe0b6925302da0afa188cb13146a2c3431081fa857f48a458582bf16320c4413b8711083e486c4588ed1116a3e1455783670ada28e409681fb19f22c9a188c41f243622c43c28ed107961ab41f08311075e09ac31f826f150628e480f88251e562bec2c382770ae615b427e905c883f0fb455742bfa4520afc13b8405872e230215fc40516160f8413b8475164e172415f84df15f50afe35086ad12622a0c20f901f2256229c2f98a38835706ac56b84510357049491481ab057e19045768ae715c22bd444e83ef8dea494426f8adc858b1b641629008857f05b4929816d245209de3bb8b2a835704949148277057e295c5768ae715c21a942c685a308f613bc42b8789107e22a444e830515e230bc32681ab0c622b4215fc277159609dc52992291c2a1c745648acd09da163423d84ef1dc6215c7c28a51124212841a88acf0b8e19bc43d82bf0db2049c56843518c42206213bd22924b648a41a886d104ee05b452f85af0e3a0f2c0b6849711623b447cb8aae86a348a42b690111cc6137c368827706a20f2c32183ef14be292c92846438b1e19d42d783cb0c861b540b6827314bd0d460b68afa84ef05b45854167956a0c9c59f412788b218641ca83510736049c0f1827702cd19063bb8ad48b9f1ddc5814553962e10f63bb8b12824b10f42a985cf0c822b9456f8aeb024a1adc52a412588f6168c57986971f9a47bc5688aa7086e087c09286d88c831efc2e7cad716422d1435b8fcd23de173c7f6874b167e2c545348ab5160a1724139821f0cd611dc3ca8f430db1154e2a9864115961b460b68b188c831b4c58e877d163d154e21e85530c821adc8f78fcd15a22a945648a510f6a087c45c46418da646622a9c43d0aa6190434391ef0d6e1df47e6866907961d1438a87250da11c560b68abc8c8310f42a986411f9a1adc5a186f516762c4453285c91fda216458046418aa60f2c7e686410e4a1adc33487450efa1b465898a67167a09cc1f48fad1f2d19068f7877d1565154e35b91ef0da61a1c00d86690ee20f9c7e683cb1032230430083810c821c54445816d10e2154c76887850bbe161c3ad86d12476297a38ac16d164d19061e58b0f1556077452d443d887a2c8c21e8b210f8e10f621e8b4d0f5e10f45a38e310cd21c543a286d3162e2d042e48437165e16342d184ef069e190442b46d38b2615b47f68eeb0da610ee0f2843a8f973a9c752852f1c4110f621e8ad708a348a43df443d887a1fc213ec27d0db110f63d7843d0ef22c44381856d165213bc42b8b3b1f0a33e439c443d8ef2164c24f8fed08a22c442d78b3b160210dc21e47af8f5e2c8c59087c78ef22c723d7c7af169a38c444e8b1724522cbc2c684ef0f1222a4381856d060a1ce430b8b388f5f1ebc3e347c988362d123e3d22d15ad1efe0b68b2c8f6f1de456947b5959213bc56647b38ef22ca23d7d2290ef21a22309c4ed0e2e168c21b8ec10c26215c7c2872911150d3e23d8f3d0125027e4a5805307fe3284855809f069d1e7e1fd83212492204c3cf43df83a60f7a3d6c1cb0e851e4e10d86d88ddf1e4c37747a987c202d23d3c27f24191e8e0bc817f1bb108061008e488bab11e42ea46ef9b9a05f469943738dde0dca189c65306261322116c22d226d1e866f7817d1ab1195e6a8817d1bd112063a8864f0cae12048d9478d836e382a39fc73f0f1a39323cfc703203a0c841b9c373077913d627a8f628017002c5998f73168513f636f86ed0dd613f23cecb9f22ad138e271879d036a3642312c24f212d188e312862300f1138e0dc879c810302040dc84e28e7f1e3439f479d9b7a06cc714437d8e7a1b8c1be479b828a052c0a88dc48f2f0c64787417382e6008c4a94791834a4472399c7330de104ee0db81bd1c190406080837502751e360d281a11c511e0e1ae82de8c3b22c490d44418c3a11047e8477f830a34d23bac0eb233e3f6482e473f836a3842374c6e906f50de61bc87408e331c4484446e78dfe4072369c7031fa50c5e1cf8316879306bc4d48a43079a2a321e3c3c9078e28bc1e98ad6879326544bf83c913511176316839d0e810936126845c8d9331240bb8bc28d132b4c343c16d1651199e5a18ab1070e2a2231bc95d159a488459546339bf205f46b346298c52375c0be8d3a8c53))) (q (q (ReplayFast.packedGroup 6 0x49c02d857516f20d3c032803b16420ffc4a585750ea601ac2c5802907ca027c58240298b0e137c91781fb05ee3db4894895104b603048a6848f083a1c1c1ca802908460a542b7851e80d70ffc13f8b1508f61a840498857107e46948ee403b824e2c84093805b069e01941ff827f00d647742c5857516f22c5458287c9168a021434686a108f61c742768749151a11b40518ab5166e0ba441d803b014102161ff83210ffa204c042406b80b6049c1a7806507fe09fc03591dc831b2d4c3bd8b5682cf10dc2fe406b8e3a13b42ba8b7900a6252c3a48753162a11ec350809310ae215454687c9107e25140358b0501421acc8058609045e0b1a050c86f096d01ae5a2806b086a21bc75f80a1156a03cc59b4065824e016c1a78065169a059c14b8167164215d45bc84ed0e3a46ec0c6416785122c84534858b162a46ec5378b05168a290c13687c908f61c743a4856d202208940b3921d1f1a22d41928b36851315d45bc8b2109da1c7458a80931dc6215442183e70e3a089424d87c880cb049c5a681271642049c02d806505120a5e2c583668513019438e805b09da049c2ba8b79069e0a240c6cb1501263b8c42b8a691f0a20fc23d8749128a290c112818d1d02116459b90151b720e52144cb150e3a13b47718279231a08920c6cb3f10de0b12032c05b024e0d3c032818d162a11ec78f8303168a0f2453483e50e923224521818504c9063658a87c904f229a42c584ed0e9246340c682250c39063638e8167151a2c1455a8f8d07b9019602d812714de1d240c682bd08f6024c42b8f1f06062d141f285f514d20f24521829700ca322414442bd824e2c520c6c05b024e29bc2ba8b79069e2c540c687c8844b29a41f88ab4831b024c42b847b0e3a13b4771874907ce25145348b4507e22ad419087fd031a0214582418d90ce20fc3b182250cd612e421282bd05861afc19286010d8e2cda093c34f024e475c1a7812707fe09fc8ee834f00b6049c0c68b2307fe252c2c685750ea62c5c23d85a309de215c3c4883f11520c1c71886ad09be46940fd82f71eda44a431d869d018245342478825153e1c1c014861521590c1e27787891152215c41f85a308f6163418391a503f618ec34e8619104a2a7a183c4ef0f1222a42c68a8f104a19a45a3418d869e049c1ff827f00b647741a783ff031a11ec35085a9060e2a043e384df234a2be441d8785203d0c1e2d486a108f60ffc2c684ef10ae1e243bc883f115246943f8893d15120f4480f8825060a2c0433280a31665063658482870b4a1ddc27e84df062229fc57b86f907a23cd2093c05b069e049c0c6827d164629ac58b84ef0f1222a42d18307148909f68dd834e831b16340c68b090b5246ec52e8a3704fa0c1e23d858d0e9219dc8ae83070d9e215c760427d8b5211ec3a488a7113e21442bd86d7097628da0c6c58d0e9213b438e85a50eee1de40c6847b09de3b8c42b88550f120f9c42188a91fbe09f453383ad148109f67c283e70e3a1c4424d83c114ca2934232827d14c50f061f883ad145906362d284ed0b1a1d2452d843d09fa1a8c8dd8a3507a619dc136818d22ba0c143668b0d1fb62bdc6d48f7e831b1a8c38e88a5113e210c763876b07ce0fc424d8aaa824f016c093818d16462a3c58b86fb07a2494492b418d80b6049c5918a8f0b1a0f4437d8b1709de49443c488a91ffe209471886650cd21c8c5238b5512de028a093c05b069e14e40938b09150229740c684df15f106362d48777163e407c44f8ec70ada1c0c3cf812d155a0fc42a841278b1a13b438e85a50eee167c2778ee310ae20fc7c2818d007a292448283f114ea049c21d8a86831b13bc3c488a907ce13b42c6874907a20f0480f8fff060a0c3418784df124e2c0c5198afd155206343fe83948b3f29fc2d283d10df63cd426f8af68a73016c3e3858d0e9213b438e84fd09de3b8c3c483e70ef21fc44548a8914ca24f480f83c107e22c041868ab10ffa021227ec779162112ee33b88ae887710dc16243c191521bec412863d0db50eb633b8307860e457213ec43704f90c1e36688ae80b7016c9148b2c810b23041cc83c080b7494c02d834f24521de4585827716322ca418d87110ada40440968aaf164e0c9c2ec8a5e80b7494c1a7877924522c2c13b8a8316322ca404283e707fe0fec90d8a5f155e22c41938785164e407c02d8afa810b137c2d786a115060eb43a28afb0cea11dc80f88a7113e20fc763921b060e2abc1f88a5f234a0f940428a39012a3582183cafb08ee24c49248ecd08760f948558306887720fc49891a5024e297c5938437238a0b0c25d44318b461d2434e80ae87bb0ba459b403b8bb21acc01d40a38e0615b42cd8ed30862028a1d6c3bf07a22414541836b86d60eb2183c703060e4072173c71f05cd0d3e0a38973024b0d3c56c834f159604940a3834f21be0f745638a2f012a17142ce8acd0b4a162c21d4497978a3cf21eec5a107ba167a21dd19f1ae9051e092845f069e04941728ad3024a0d3c564843b092e42bc79b868b15b216a43bd8146852f19b4175826d052d125e79b864f093e2b3221dc2e50b3a1c242b6917d092e189c3a18705048210ea0a3cae315b6051c518434f824a117c1a7443b8a3e10ec2e1449ba02221e42a78538869f0d3c09244978b3a1c243d644758ef62c7a235c77b1655) (ReplayFast.packedGroup 6 0x7c62e984ed08e902b6014834f1e6e199485784470c4e3f5404283bf033e17742b684250c9a090406986e721c202b40f881f503ee08242c581f884131d1c53e8af915fa2aa438e84ed0b8e1bf42a085da83f307e40fec74714fa2be457e8aa90e3a07ee276853b012507e604a85d31ae235b469584ed08ae08820fbc209145907d63a38b0914fe2bdc51a8b0d15561c74276858b03fa03cc0fc41f1961628e45418afb164a025423b842f093906ae520877b147d065e2208b1083231674014418b945a0fc45144171962e2c8c5228b2f0b4613b485785d3160d02b605581eb0159021604285a90b4a2c22095c12b02f605dc6a6412b9c720614698410ba36a05ec0854127824e05ec0ba8dea824f38fc0c08dcc821706146994085a43e2c2a00ac029069e409c014834f05ca171481884cd010a0fec76680ab002a05c4181818b024d005600a9031099a021476680ab064249241fd85c50ea61b9c3fe84eb227a042c7a28127025629ac5148a6514ba296433680950b4a06aa095c74907f604ac270819708f2064458e8b3b147e16940f8419794662be422285a51aa6353c0cb859d1d1d06463a48479043619ac51e8a370b92169424a885710f609ac8c64127965e2ca451c8afb242a02546a787691a95021600a9031099a17140c8919f010a049c5358a2914ca297452c866d012a169427681ab8b1620c2093c749060604ac270812708f206ac58e8b3b147e169427681f18b9209b433c81f6824f178c5548a3315f22bfc0938445043e09b42d288988357086c5168f81041102160428a5e82571d245a08a8f160e29145a385c9079a07d2042ca83165e2ca451c8aaf164e2bec1e683f10bcd005617280150b8a40c4266919f010a04ac0d5818b831629ac2288a6483171d24181818b0d4607c458e8a3f16021694276826d08f2025433c8497092907c63bd8a4104362c0a0d5c0a3165d02160c8808514ca0bcc533408586060e8c4ae919f035602143338b1d147e2c042d280951aad02164ae808505e629020d5cb2905e62caa0c5c749151e2c1c5228b4720420f340fd40858746086c1758aa914fa2be458183870b4a3a0a00ac6b10ea61bfc8be90a3002a15e4042919f23a63f540c583fb06421ff411682908317062c5358a291492299452e8a5f149a29843a3871f0cda08920c5c30303561d240c58b47151228fc58085d51665062e34c81f1031628b410d8aa88317062c3a4871f0412086c53e8af915fa089618783cd09da171c37e82ca84370bac3a480951762353c0fa85a5079a2a02104c71f0e9228ac51b8a3314760c3c2d284ed0b8e1bf47e1849483e31d245478b07148a0eac59c41ab86062a0c5978b2914722abc57d8b25061e0ed490887470e3e485404a85c70dfa34fc3f58f8f09d607c2093cb0707e22aa2014c06b0052027e215834e80d700a41a7806b013e049c26a81aa83ef3cf424a41ab83561f220b8cf4502170c0c08582292311049e01484d5069e00a4035809f237606441818f1f041207dc1a7802900d6027c8dd81910412049c1f385e31e3e2c844a28b45156a2cfc5348a43043e09b444c85a5165a3fb41b58b05077e05c2093d1bb03223c7c181812703ef0f7c5908225165a16947454127a376064453481911e3e0c0c35183e70b9a1ac48e98b21168a290c38e866d04da07dc59685a50ed6326445a844d024d07de5218b4507ce0c6c3a984871fda0dac2108b05233e0efc244866302e20ce4347821b03ed082604f8b4c83f702545d881f5812a11e4132409f80d600a41a7809f03ea13543f881ab87f60c6c3fe9065102613fc12d8290814711ac594409f80d600a40fa84d500520d3c0d58029013e1de4532409f8d46027c3bc87c715621c742d283f10ed622c44298f410145027e3bc809e83eb01ac01484d5069e06ac13e8745168e29ac52286690d320f4c1368ee7165e16340fa87e70bea229c3ad86cd0f16133441541f5a41e0b3a0c8c3ff018a3d140c8810a83570ffc0628f4502163f7c0c8c25706160742035c06b0052064426a87c8832301ac014819109aa2d120c8c34f03220fec190919483230d3c014806b169a1a543a38b21151a2ad438e81ab167e07ec1ff8f45021613341ef81f504363bdc5828b2d1f6a11e42c584ed0b4a0f942bd885710aa3e1407987031112064459b41fb967e08947738b2d09da169423088b110a6125409341ab951a2ad438e87470d6202141128ee7165a13b42d2876b1166210c0798b370e02185c7aa41918c0241e2093c4cd160901ae014806b024e13543f8412789aa38c2060ca83155e0e1c59540a18e3a0b9a035c02900d6135405087790f8e2a242d283d10df63cd4051c4cd160102863bc84d5013f3b9c594406b805213545478b470df60d3c014806b013e16343a28669104a2d0459181ab114a172427691c304a20c3455b83fb2329027e04f84d5168d027e334844b151e2d045918b2f03561724243857d07ea16042758ab70b0e0942035c02909aa1ac4547809f0b1a0afc0358b7f158a13b439280a10e4606445ca406b8b1a1d143348b23104a13b4452806b01431c0430b847f04120964448409f9dce2cba035cab70e4a01aa042c3ff018a107c0e8406b951e03cc59c40659eba0d3a014c34f1eba00a202dcb290efa2caa014c127169a01941a791d7005100ee7cf83ae8053)) (q (ReplayFast.packedGroup 6 0x33dc3968cb4807f16ec32582e309aa026410d80130ca61b2c1c1804309ca112411f80730b7e018c0a7917b09be1db400c80070066414c8a68593003e00fc0428c4b2186326a171c6530eda0b8a007c5bb001d0b9e3f883ae831b1fc40c642e38026167411042dd8026192c36f875f04410b3e3bb801885970f2c56a42c7802617344ce89a3133e269c309899a8577004c110427b8eee269a129c263208d091e64a8c7d05762fb209ac13504a6091c635413599720914642403f833e04d413d401d807e00740214271801230dc06d8ba88437086c003414f829e09c4622403f808a00fc5f342c5934a1de44d442c3800e00cc3c7880f0722321c8028e7c82a312ac075910103ad004e2b682c30b96173436f87390e7a3e84133815d1f7e1354273839522f60264009821d1259053e0a8814f18710b0e00384250c550af681183e0851b00540f3418f831e31240c38c3c851324d44a086051271018e329864b112a1b2a030c06300c21122142c2e305b906561f1819506361764142428382d605a4566427d82ee351a0b8c1711ae109a60ae825b8a363eca12bc9cf13de0e1c4e941b1836227fa11ac16d13cd08c60b689da845f08bc3968e98845f1cac3948e9283d7033c0f580cc845b0bcc72c421b88aa116c67541fb89e63fba0fac023086501be037807321a506660cc89da83b708b40bc8692833305b450a410d8a960b142a3804d0b220432010c2cd00ce05242338012802b066400a8561002a008424283a2833300540108199059a019c133827c833300540108369074506468928075029103b6287923081d31ca4146402b8ac6152a013caa10c6d008600a80210056078c01340819aae05f46f6402b802a00ac010402f89e21512013d0af0e123ef47c0859d0aba045c0138fc8805716749124021802a008418780490252076c00a80811eba0c3c87081310092008407481c507be4654141802b005e0ecc07685bf057903b624485c106ad00ae040830f01d207141ef81c3004203b400a8f5d21c204c401582c70772074c16740e9802a02047ae830f0252012401080e90442139417d40e9802a02047ae8221061e0124870812900420bac0c880b48103005418781290092008407480ed01021594835822e8103005418780e9038a1dc405683e121c204c404081f503321e82040c015061e03a40e28771004203b405683e121c204c416585bf010208d44ae80c116361da42c68eaa81d3005418781290092008407481db8aca0de2074c01500420c3c87083e103b61db445080b5035203a4278855d0b3612fc2a241db802a008418790e107c208840948049016a06a40c8c59b235e139417e40818586061c0fd4021802a359400a830f21c2076c010808107c2071410d9194810300840f28015033e0c3c09890e1038607143b882c703b6088420d808105ce08d41188190846b37bc0c08e9e8463074c1dc41db8b7e00820e9c2791fb107465a48a8d070e2ad20ccc76912b9008600a8d6503a60f847ae822103b600540e983e107ca0ba413c82311eba1a0426a8199004218a437782af04b63d6c90b8261082d066600a84f905120662010c30b03a20ffc3408129009208c42dd905309ce137c20b802109e208d413441db802a074c1f082e91eba07340e7822107fe00541188f5d060e135431486ef04b6139c24641d3802a35940e98f5d044200540e982eb05d202d418581cd0aba166c8cf903d09aa105c34083bb03b6095a0e9c0151aca074a0fec62d082d074e0e980ad002a0ba40fe9199044247bc8ff8310844338c43f887c883a70054450830f026225748708129015a02d419781fd061600f40e88221081e0c443a884a303a50c460b680c0861f3dc400a430b89be4532183c65522990b1e0569033079108be11787ed06661d02154c4f108c6151212bc6e309e2489c78a40d584ae0352146c7650e3508f67398e89051a359a11ac23d046909a634082a920a609a401186c10c464334163423d83b608f2179c1771ae10646250895c81030a5c3d082f301020642181c4f10a4d0bfe252841c85e7460474a8e851b6e357c127859885d700540d482e9a1c23dc2040c24f01010b9e7b68fd90a5102060c280811a19027606e809c859f07d412d865685973b2417f8480858f003c29286dd2269074e84c92408057074c01583b90886463a162c6e10a8d06ae0d58d5e85873a540bf8dea857f293491e8a66857b175c12d8297a34e06140c08d168513049c12dc25b018109f60988129074109ae2fc834d030e1dfa132c1811ba1096e10485a912b9095e0ba81771a3509466f88e42845b08b4721422983fa05fc114422f8ad2159c03c422d82ee3572114c1791b99062e0c58a4484031e8c100422589e2489c2a2422195aa0e1c552421b8aba3d92104c5e9162507f66f481751c7907ee74a81811bd107e6279852283ef3aa42988e2483eb37d40be8d60835705f46f9419782b63eca0c8cde102fa35220b8c17d1bfd00560148065002a44ba01dc601007502be1a9886912c201e2056c3c314f60f2c54640ab8a5a14d471140a382ea3602050c6ad015d005601482e50052064400a834f1faa40c40b880850e1242bc05680a3032e028476680ab035607d42c58f6a8143189c0fb80a10b1607d658081f18ef62c0a050c0a10c4e1d1c0fe81f115122c7491181fb1561) (ReplayFast.packedGroup 6 0x8413b40198b2600640138277165d053e082814e8033164c00c41918b6616d458441139efa0b6c18340198212009c4cf84d509be1c0c09681130032139427382c300d62a0c57d8aaf13ce2c2c80f87871ddd00664df8b7b16d62a445a78b8900d6006423b901f0d3a10dc41c411389ca139c1f740758042135c03a41098142009c2c987b281d32c8c2d88b168143009c2c98b2e804f009c4d480270b0e03a427384e509aa137c0508021042d02863a48575043226ac3bb89a70e0604b416180a081d3009c01d402180ce3594133802080eb13c438182cd00ce22b40c890e1022603a48088075026503462e482730211009e2cd8026813316b4030c5a91405009e01380d1013200540358061041e01d6388819f18de3594166807508e207f42ff8191068e0d241e3843f0555018600a84d109aa135c030433182d60cbe0b689dc800f001c3624269800e09a212dc00704b50c9e003853c832f001c0cb4203800e080a192c00722a10c6600383428627001c3ba4311800e1c6214fc007053d02ee00380ba861f001c8aa430b800e420215ac00705690c1e00385488537001c14d4301800e136a14ec007053900de003803683c3001c0f042ff800e0c02028c00700a10bf6003833485f7001c8fa42f7800e3c1215cc00705710bce00384bc85df001c89e42ed800e0db2175c0070e690ba600386c285cf001c2a142e3800e406a081c00702050b76003847c859f001c82e42c7800e225a15dc0070a110aa60038f0a8523001c3314149800e1bc2068c0070ea6026400a82a900d50266013816b13e1009e2cd802680c30fbc1104027813201ac24280d1057615d43bc8777004e00540cf82cd00ce01d40fe806081a302640358015090a067c15d889d12ba01d6003852b0e4e05246b282cd00ce0e741cf81d70522034403a819121660d1c65f8cc7111e30f215dc099000e0054035875305530c6c80d4099858e026415488c107320e6c1ca816b0ef227b204cc2c701320aa60b581b881330b1c15d85870e060aa404c812d02d615d41538da913ca27ac4f180930d3613da163c16b13e50b0e1a988c08577135404cc57502d60262154c2cd00ce40040c842a1a34a25fa144c59513250a0e4f289d3139a043c4f5427b96261df45884271835a2692050c99f133226744cd8993134619d435082ed064e0f9c050898484ab284c3be8a1484a319c4511412f88f604ba123c2470efa0662126c67113d9091e5098b43141627fc3098a1e847f025421c423593e627b43bc89f0813327cc04c89ec83db09540f642298506087611a89d6843726a410bc27b1355083e5a4925515ad08064f981b99d7a27ba06ac0d50e5a1bba0c6c68104ea0bdc39d8f2a829f2d6c2d989fa827705ac2f84135800e05747e3873281d3001c3a982b91f6502663bc89f102d62cb2043c087137a169c4df40878b5a16cc4dc408581d20352039c319229a02f41b887ab0f2d018e8a684ad04a208041b8872f045101861e58ad280b3069c3c6401d803a1cfa022c045037a01143c881b91b3d011602281a7098901163c88e4c808716d42d989ae807f1b8c39e403b858a26aa010c0211ac900ce23782a8803b069c09d40198a560cc2009c08705fd003e0a284dc801b1c0c2f2400988ae155a003c00d000e004c00485cb0b9a0a22004c653009a196c02384c90dd615340098061009230c45f98cf31706340a003c00f088e003c00986530cb61bac32585cd0ba2018c2c1876d003200cc0218007189e312c01f876909be13543658c3f013201644428f2318721cac5ce8b510b122e1a003c0430066194c031876d0032196c375800f0b0611bc325800709aa1b2c04c8059003a15742b78f9b010a0022003c007099a194c3b68019002617342ae80450fe200ea022c6530eda006432d86eb001e160c00986071a05001e329876d0032196c23780070aba011424c8073087e453418940738026172c2e682e717950116009818c8087194c031876d0032196c375800f0b06004c2e585cd0c5e13540218c4b0aba0112021c013070617342e5862f00c6135404c804322ea098432982ef0eda006432d86eb001e160c2ae804500130024007800719de319465a845521e21a0a022cb790eee085a019c65300c61db400c800f000e00cc32585cd0ba2311c67e807300121da435d84d519b20264676804508aa053c68086cb00b222146588c7d026a05343958610829f001c007809919da115402286bb188e00240098033138e0bbc8ba8383192a32c411f8261029a083c86b8fb1033e4a2c828824680e7004c2e685cb0c5e003c1738d0080c7170c007c59d0026003c02680490ca61bac2a685bb043a1db44ac82cf12b50166078846f070900fe00985cb0b9a0b9c627400f807e0d6c2dd80f1001e16fc329876d00b20b742729205138a13548bd85870026164c10b82c7189605e466540598b3a00fc1ad85bb0026003c12989c50b7e053c15086530eda001c01982bb0d76135404c917b003a164c10b8c4b1a063194004824c807f194c3b680190b76004c375865d0dda192c36f82e309ca1b2c26a8063089245ec130803f0ebe0ab415985850776021402c8cca807f167432e864b0ca60b8c365801309ca1124130803f055e16fc13885bb09aa026410d8383008608fc031814f22f61aec3b6801907ca0cac1618593010a)))) (q (q (ReplayFast.packedGroup 6 0x6dc70141899a3a060c0d580b701c203dc31990ed1b8e302c0e38f03052e079c0b181710e5a04f48b387c30f8a203c427813f0652048c6f2824f071d048e81c829b0cc103de05b80e101ee06240f3819f038601942eb8dc70a561da407c82cb024506261f380b702aa05840b18dc7052e05c407c81b50e5a0624195801513a6082c4f740f7816e03dc0be82cd02aa05840b18d2b052e05c40da872d03120cac00a885f13dd0b360be80b701c2079c0cf81c300ca175c695852b0ed2442c165c7c30f8a1fec40e85b702da0fda161c0e1038641b2158d18521990ab60e183008427438428e850d06820b9c10988a28553001c8b742759bf606d46e4420d837606dc6c6420b807e0dea052c20d04ea1a3415882ad014a082c02442918b6a16c44de41ad852206b435d803a835b06b40d387030e72217c0cb8270835b06b4148c7090b3a09b6136851306ed09b635d84910a0a03bc2748471100904d63a681351f3107c62c984f8832f16fc00c4053a15e0edc384874d032e014c8d680a10c4e13d2076c1f1160d02c626680d480a70b9402980b1204e0052058c26d016203b2136c403135502c61eb801508be26aa029d12f204e0054058805307fe0a44154808481630b0c34a83d9077e409c00a8747130a1dbc4bf826d131a267c8578f811332268423c80b08587409c00a89a4855323047db82a88483148c1208520857716fc08c426589e21c0c19282cc847308e40bd8264855f058478191a101c2403490c42a981422a8a115c39304160a020fcc2a71e6507ce353861b045617ea0a4c6590ca20394163413589e21c0c6b2813503e5013e2c9804f0b8601a40fc4047808e05220ebc04703ad02be02380ae8347011c0d14105808e041200cc047003104660238118854f011c2ac4299808e0d8a148c04706e50a2e02386228507011c18b427b808e0be2106c047041909c602385de8023011c00841f7808e106203cc0470729017e02384c680bb011c1aa404d808e3c4a024c079008f011c463805f00ba013402485c10b7e152c03281e6839b34b40d98d0e808f011c02481cd03ed051e201814683ef011c02481f684d338ac0d98dbe84b7173c58341a18b6a16ac5c64005a37a06840024255934e0b2c5a441498e220c7c0a44251865a2662123c59304633cbc2c040ad815a26a40568231078a2652118c0ad131908be0de81b71c3d08960db8e18843338940d08e46829f02f4180814e842f073c0e68fcb05ae0b6c16740af8e06134c0574215802a2632103c20700cd083e14c85650345081e10384df0ae6230414584f10e06159409a8caa83fb26a41e2898c83ef02f446d41db8dee0fcc1f58ad880cb019406741d78aba068a0d8c1031245069e2b2801a834700642e1419189e21c2417f412587ae0052067c12500d502a67f080a9019d06260a1916d0715028605087090b3a1d843a681890b8202ec05b41898e121d7434590af233d054617683a2821305a457440a185ca157408482e50ada0282092c015076e04920a7c14f1bae06ec6bd414f834e068c6c1413b839a073c20580ca82731a7c4cb813b15d903ae07582a682671d5410041198b760062075c0eb165e16cc58c410980362692082c56d003103ae2d685a7164503a60c880e881ab28140a78a05020a16942d689f881a31a0415440ab9ea61af406840a981160a42050c9ab010b26943bd89a68033167400c407582d617da019c16b0461009e4fb877b13e9006600c88a100ea09c4013859b003200cc8f78973247e1d3c381881911820c2c25781d680eb006401980750b363d741a7876d0cb2192400a87111f9a25cc8f786b70e9e13c411282e31ee2151428c8319061a0cfc1a0811908c618d47d78cad087e0abc0ed800b078e08bc3064075806600647ae8027069d00ce00c88a100ea00cc00c858704e21dc47d591fd07ce40444d489a50cd2085203ac019114200cc138801900663f344bc80750ee23e543a7802703f901d620080bd12e63df2019c5930065018e3e580ab03ed00ce0508019006601d44508063095602a47e6874f04a202f45a48301010a12a406a40638e9e48fc0758fab00c601ce1978a1680c73df402280bd16921034180837106ea035421f80730f5611c4056806281d73f342008f951efa094409980bc80eb00cc05080190e9e22842cd923f00ea206446091fd072e09a40a887a880eb3e543b686491f5622847e6874f247e1c0c40c88c108e217fc0a88fbf217e0c6c8dd870f05763c7c28585eb068a0622019c0a10032042403a859b006502a67d58f7c806722842c380a91efa00cc075843f08c600bc7e6824681d71d3c07591fd1ee2078418087a881d73f342c382468153101c8fe4033a47e1d3c02280bd060204e407580a9087e007c019908480eb166c03a41398c52016c2d5827a80eb028400c8109114210047be8f951f9a48fc09980bd1ee209540d88075041e13ba099c139026600cc7e0420f90ae3e14141407580ea2832084c0a100321dc43b681091e0e40441f0859b11421d3c91f88191182096c0a880b48213166c08441fd85c2427409c81010e820dfc85d410980323f347ca80a10eda1924450874f247e20644608471217e3efc18d82b9057641c41a2836e814325cc00c40758efa282a013c59b00e9006600c80270b262cb200cc0a10032042401384e70b26) (q (ReplayFast.packedGroup 6 0x3da00bc027002a005c0008ef9001e40cc725802d0351009e00a801700023be4007903303aa06a4013802d839e3be406f914d01f6054c278802d014a3f2c85a8426805b01dc2af81f6804f05e474f40178002003c06f80170586063c16e813101ed005e00780011df2001c16e910f21f6063c15786e8800f000400780df000d003e0008ef9229a1a3404180df004e00540e381c92376005c007802d1f96103c018822b0352132c261829d009a0a02018d14d1df21a3414f402d801e00048a68027038e07240628216801f000406f8083004e071c77c80150392005c8dd832b033e063c2148c4918560a941a38c971966003c1ac835f081e0b6463f402785ba00963a980238ea208a200fc07100e5005e4b9813a801f050406e824f0712202c42540079ee203da000c0f5004a00b413586c900020d1c00a8fb7003e03fc00382eb0345001e1d190f302a2031c38482bc800300b408580390c9e19440188017005a0094330812b049e036407a86c90602082c0a180f901ca3df406482b705b2008c07e835f000e08b4000805502e62d9429585ed02421f8c1134001801e460c00091ce800f00b407a86c90602082c0128f7d05b203f41af80e5019201ec00f80230cc20364095814301f20104135815f022e039c1a5855d023a08740b98006802f00b408580f50d9200e401883010416050c07c84b100ca14ac0c980e7023e1f043e28829103a16e426084d5099a152c8c980550a2a01f40138e511ad6025400b406581ea00b4364810b007200c4180820b028603d401686c90602019410580f90982135402a819301ce14d4507811f14161f14427877b027e28342b6822c80cb12c4016820b01f21d9c0c980e70982015429a903f023d015672a81771ad900c6328864f0062015404f80ce80ab00b401281c9041603e407a826b002a0d2c10e832b033e02ec07e802d004a072410580f90286067c295811f0f761f3c3278651006202fc36480f509821354061854b232604ac06c815f032a029c0ff8e5c806300b407a826b002a0d2c10e80250392082c0a180f900820d04388832b033e1b2401880e50a56047c3e187dd00ea032c05d802300f603f4061812b01b2001c1938f66807300b408586c904d6009407a803900ca067c00a81c906560d2c105821d008203e40a180e5006214ac08f87c30fba01d4065802300f6022c04480bb01fa0154061812b01b2001a018c147019d001e12580310f7a1f043dd8a850f9e3dd4229800709d2124404d81df1a71001e26f80070562029c72740c385d20b4205dc14306be047484887c280eb0adc16c81e901f90196012802d0d92044c01cc02d0d920094032804b12e6031406180cf039200e42a54065805a1b2413580bb01e9012e261830702920bca016c02501ea03840ad81c703cd009607a80651ace05dc72580e102b60a3403280f519b6359c0bb8e4b055a389c07c815b01c2060c74f834b06820d1c74d807506b20d7c73f81e701ea336c1568e27028601040ad80e1033e3acc025811f005a19fc16980251de245cc07b402d9ce6092c6b38e89047a00b2025ccdb0a5e0144758402d81b61f0c3e087e5005a0bc422986bd00963ad203ac06501ea336c6b381771c960ab471381831d3e0d1c74d8143069639cc125832b01f201d40cf867305bd01d607a8d6702ee2474725406581ea048c03290e1041601d4085815d0d92038c1ac836501fa096417783a681fb09f471a40e3824603d41358065002a01d408580e301b204ac7db802521c2082c07c8041034a03f428b851d0e1a08b418a8145043a047412487c1224639440bb8d6a81fb048c07a826b00ca01d40858fb701fa072c1de86510eba4652071cfb7003e038c1318253018e3b7c3819023039501d609180f500ca438410580f9002a0694135838106ba050c3c187c3101e05c403a838f048a093c09581ef04fa1a1203ac12301ea019400a81a500ea09aa0b8c12301ea0194870820b01f200540d287830f86203c0a1835d04d60874125838f00eb1c9c3968075017608b203ac0150dba1d4c3a7875100e90196091826b01ea0cac388834b068e042c03281a5043a092c0b8820b0afe0c046a0874f0ea206aa10ece3302ee350a105cd2b02ee383a0d2c5ef034a312418041ab93de27cc10e83b71d7901d603a813880cb03d4091826b068e064c0e7876900ca04c43b88d6512b9048e07a80e10246067c00a81c301ee1dc40d58769041612144ae420b8aca04320d5c32b1aea38b40c18eab06960d1c73a8e9d049605c20cac473009505c607c835d028619cc3c14123923a03d203ac1990ef61ddc091807523f20cc2091ca1723f2284a07ac0b701c20b0c07a8359024603e40ca819f038e18cc1ae8365052e058407b852b03560cdc2298563075205c439384a68357351c0be8dde81ef005407b8ffb069d06562eb80b701c2079c0b181711e060a5c09e82c3024603e40db852f023e06263e2884f0e5a015a091cdc702fa34aa07bc015069e033c8a491bb013e065207ac0b701c203dc31981c721da079c7818163052e05c4396818902fa34ac07a8d6d2306238c09f40f5816e038407b863321da06240be8d2b17861e040e38f03052e079c0b181710e5a04f48b381231bca093c1c788090f7603d429785d6831302dc07080f70c66071c0f3813d21da371c07c8189023a) (ReplayFast.packedGroup 6 0x1aec110801b0962016c559804f033e046c2d884010346299c81780b31065016e02786bb1f2a0882027c0bb0efa1aec110804f23de19c412380c2809f02ec3be8ad50cd21d1435d82210156006c58f80cb14ce1adc338816f009e016a065c9731626032c7e68b3c81972acc10f8ad504e60fa439284b304aa3e5a055c0bb0efa2acc33487450d7608843b689730ee23eac0f886910d5e2c4c1f38a6701922cf423d8273015502ee35d8221017607c406480cb1eba48ac8cc40cb8ce21aec110897316922c547d58a690eda1abc59f816f23323e5455a829310ee21042aa40bb8d7608844b986bb04423f3459f92290175032635d805b1659031e0ce87cd047d03162ae801a81872cac0b78ad481772d2458a8b2d1642168c09740af802a1d5a053c1b70376363a050c53f062101de8fd841080cf07cc142405180a2359c0c18e9e80a306140c38d5880330064028819680330c6c1dd909f114201dc028831b0ea6196413c80671e660c4c05081f9056600641308078814309ac10d40418ea639ec07282fb0081019e18d80f100ce1e9a02ec31b0e220174050401980da0b040ad81d30436006413540a186360eea03bc077073e0454160407780a2117403c405186361d4c028831b1e1e0a8c0b2825f00f1019e1318492809326ac03b8992806b0a244d5400388b6000a011c02313da028401a82e5037100d601189ed006a081c4f2403581421c0c024802313da04b44f580a713ce02ec03384ed015e278c76088571f0a222c3008034815f029c4f384ed0e06012401189ed025a27ac05080bb12f21d9c26789e1092a1e2445b8461018627c426c85d3015e272c4e990a303b5030e05389e7004627b405080bb0e06012409689eb12f213b424a8789116e118445488571f0a21543a4901f139e0d4401a901113d218044e986f911120d847fe40bb8ece081c07540a193e6008c45089ec8093011c2a7802313da029c4f3855d0ada15bc2b589e513de080405089e10092168c0614049804627b438b89f1014e279c2768f4110ae21547c288430a6e012405d80c389aa278a024c02313da139c024828b09aa186c4f489e31e9a27aa050c02309be27b2011c023014215b433840238d76011c11a802300cf011c4f880a7018a279a011c0a713ce008c4f2897313c6168c23d804713e219a43a4809310ae059c7c44023818627bc38180470d7608d439e80670ee21d3c7b88267004503162c6897881870c24023c59d008d029e05380c5018627b40d3804e818b029c2cb824d0187228405340bb886a10dc8f589ea814f029c7ea8234814f029c17289f0814f04cc2b68073118102960b08084806b01cc3a040098b7e078c004815b006a175c4bc40358012056c0b180bb014a029c0b08d55001203e429781890069029e00480a501f214bc01a87bd0f6205840ad8163027a46440538d16814b00240aa815b014a25e205dcd711a3606044bc400982c602ec0db8d73033e16fc05d81b3036e05840ad8d751a1e175c68f8d5723221cb43dc8009109e35bc02b852b02e502ee2df815502c2056c0b1813d1a2234a46928d2b23221ee4427819f0e5a156c02b84570a56349c0b980bb1a0902fe5f4903922060b5434082fc817706cc0dd8d2c814f346c297872d0a661f144278056814b34ac0c08d10813f02cc533409d813a02cc535877714d1027658b87771629026e58b843d162900e601c8b2e812b06f4106408b9fda07ea044c8a11f9a49ba042c0150171020e042856d0105021604180850e820aac84d8279067a0eea042c2ab0106068c153873d20fe0a52041c2790106480486f822081071cdc3b6407d844a3a5a03dc25b160901de1f6899480cb081c01480651ec101ce2b984df09ce139415d807280eb23042b685870ae6137c27384e500e7398c141870304820574177407184a226a2032c125069d01562de810480a71ddc4c1404d83aa05ec0cd4047808e02840d140478016417c7ea80530f31002e00580470e221d7433e920907ae01540268b2880ab05b4569400b8e221d74327849f0e9a0f6c38587110eba192418980470cfa48241eb862700aa01940f081351f7a0d040c890a10c6e18bc00580ed012a162c6bb4065a4120f5c023834f04510156023920907ae0f6c517816d14710136245870b0e22189c05090cd1fa5011e388875d0cfa2694388875d0cca48241df83d70e160f6c3138047133225fc4d0899504da09bc4b989ab0d2a01342028992809b171c79c8817089a3b9c4cf40478e221d7433e80850e161c444cc89ab12e609b2018d01100620c72020c0cd0d560b1a00bc161002d00e613b8b2c806f08a43234033813e051a018c15f040500b632f81488057052c0bf8110804f0ae415a402382ae00da00bc1631001003e0cc80330211001e1178e25036a3a82000c00700020b743a987510e9e04e40078f90800f000477c8017054a2724007828701be067c00a8fdf000e0b0c01180270e9e10a46248c63192e0d1c1248cb3029a03dc0988427056e0272013c001001e037c07b8001002e0054007802701064534388830309e210b40234027802a0d0417180df01ed008e0008007002e0054161800f01be08e41a080f719b60b8a00bc0011df2003c819801700460b7200bc001002e009c8a684cd1f95009e000914d1df2003c06f82c303c6005405284630056))) (q (q (ReplayFast.packedGroup 6 0x8c01283a3003e014403c806f037e01ac060812680f3006400a80250746007c3a982dd052d01be6d981811afd01ae70d81811b89014600c804d002a008c0128753003e0e8c028808502b6055470e81b31b6a0b74040405180320134012801f0746390400a8023000a43840ba8dec809b037c07a40259f2a03d40128f950142008c01cc16b007100967ca80f5004a0064042808b0142164c0ad91ad00d500962c9802f01fa170c06983f9015a02840118f95013602740178019004601347e58025013e057c0378078809b008c3a980b700a243840f5804d01890326597858d0b160322069c27906420ef2056c02f01f1028600c801507f603ea00cc3d5005e0062020c0ff008101ce086823680db15b401740278e2202840d8401d803a073c011400f80da0aec00780ad00e6009c011826b0352063c87082dd095903060aa8084815f03e4074400f8b7e003a052c85f005d003e8a280a500e6009c017810b001d029603980a5015e3694042815b01a502be039808b82c6021203dc0f10a220c92039c0730216011c02ac02f00aa00ea01ec20f005d009e00a80470aba00540238027002a032c4d5803d0ef2004201ec01501e9007e08b808b12ba02bc0608ee7041203dc3bb8ab3005e007c082803d1dde22c43c280f502d2407c320807b04fe043a057c08b015e095c0b580f4822f02bc01140178d76005a010c3510041004600880208187030c010407580ea0082032c0650041006600c80208083010401040d181a2008208ac2070041044e0c6802080771aec01d411188ca0082087c2f700410436729802080f301e4010410b91420082084c61900410416356802082071aa401040ff8d02008207ec4df004103e626a8020803f3b9c0578209057e07c412b80f912ba105400f40f98ee2037c206401f803e090a06fc8a1002d022e450808a81270c84903401781161dc42018021034e0ff47e681a3002e004a045c02f004303e4010816b134901ae245808a804f009c3b84033833e053a010c023006600ec06f806b004207940eb40338ee23d740498033008d02ae1e780aa81f348a459440f18a2206c200fd02d003d00ae0ec9025005502d616e8059016a038e48e83bf05ba09ac48e8118814f31340bb8bc880ef011c1a780768133038408640178e021c440d1801722ce46b41d0873081271dc42ae8026808f011c4ce4091814e183a039c9ab01ea00440784047808e00ec00880f5008f011c02dc979132a48a432240478ee214ac03989a5003625cc04c899b00b61adc4c280cb132a10244c981a31f9a011c4d183811fda077410f899f0eb2024202dc05b00e725cc06589950e9647b426f899b1326266433a84770d6e3f344c289a304e61a9408785c9074901563b88565004d004606584d506a2081c4ce84df00ea26544cd8999134200442e386f900aa03f4039900701f1004633a8207133a137c03a899506a226842e386f901fa0efc07180f90d020814008899f0126215c60d82c90a02261207ec4770cea1d6c453889f114220fc7638d991356486c4c286a10b5e0f9c2f982a081f703d43b9805a81bb00ec03980f4812322e40494027804e068a028c00100a202da033c28f00fe1892030c0270ee1015e01c819f00c216ac2a94051833e0c040cd40138e7a0a9c39c400b9ee204c4094852b033e170c0f881c503861dc407a80df002a135420b84df09ca1c4403380910016336c7588dbb1d663fac7e48057108a1e940098d6700a2456410983228027180c81e914b00260aa40fa400b838a1dc4098842700163f7c18d80dd0466097479940919d7603ec3b4809081f73ac439687291d3609c475a405980b20862027c7452005011e023804e80c3011c030409b808e026a03dc04700f501c6023807081f3011c0fe40ad808e02b207bc04703a100a6023802881eb011c10d403b808e00ea078c047058903b602383c880d7011c03540e3808e0f1a01ec0470079037e023822081bb011c8ee40d9808e0f8a067c0471609032e02389a88193011c5ac40c7808e2cb205dc04707c901b602383e08087010c14889b6804f1d3c4508fab018e13c4036802701761034132805a80db031c2ae8fcd12e63e548d680c909f601b47e08fe6819346b487684fa818f07147b8401f90ca0072007c0470272007c3bb800e814705ec0c28baa804b3674012819b0602028a062c1851a0d027e0c080c4813b011c04e809e8073011c01c40c582f635ea031c04700c5030e1ea801881771ad404240b38206468a024ce0102fa35ca006c39f0ae20454024874103da003202ec01b2021012e025811280930cec01f400ba1c2002c1f3877102620124388810709f2070c0ea81290aba07947e48021084a11a411080390532137c03d858b00ce109c8dd805d077e031c0c5406784f6019a024c03523ae0122055c215004502664d281ad133102262d985ad1631018603081a116d202645ba4061942e01845134063965e1de4596405b805e2692027c8a10ee23f343a787411b4a00fc39e837f0e22022400b90ed03ce376c201844f133a26541f081fd00c500be02386bb044202ec3be802f12e62c4a017c0bb0efa016c559804f0d76088425880ab0eda3eac0f88f5d0d5e299c0648671167a02cc2d5821f03ae0314017902d047636aa055c04f0d7608840558f5d004502ae05d877d163e) (ReplayFast.packedGroup 5 0xc0118009000e00643b8800c801f008c001801d00320b74007801b02fa247413a400f9a5a06d46b440098036008c001801901c2007416e83bf0f3a016c0c1803c800700dc00e801b22ce000c1df801105ba038448e81c1017e079c0048183003e00cc01d828f005625fc1958083001d00ee15d80431d1d00ce0c183bf1bda379c147806712fe0adc04184128023000c00d8023002205fc0c180408023000c1df80370a9e006c00f80dd01ea00ec6d2803f0e82004408490351fc641fc06581af06fa408c03940038036000c019801f0576008c0488043808603d2020c1cd011a0102019c0030036008c01981cd011a01040c082bb012100ce001808f057600ca020cd8303663722001c01b003a0b7448e80030576175a001c01b003e000c006c01b01c2079c07a803b002203f4020800d0175000e00d801d05ba03840f3800900fe00dc0e0891d0f36459c05f80231d0e01f4712824f057602fc74380db1bea3aac04b8003050e035c75181370bc2012a01ec17f01c6347a01bc01b007a00dc3b880df00c2042c007805d00ed00de00d85c10036007401b803d057601a475c8049008700ec03a403d803a006c01e8043006e01a402480f48087170400d403d8036007c11185c1003a006c01180371c5601240d9891d1b7d00de8b391ad0046017c16e815504d100ce00e80230bae06141808090805b0aec013c0250002037c8fe40258036038417a81e702c60b0c01180610a96026426080568003006c07082f5004600940008023011202c40644025810e4724021401f81be0184023401d8ea61d4401b401b8046006c25a801d0ea21d3c3a980fd007a133406a804720a2029a00ec2bb096a45343a9848301464894023401b8346008c00d80bd003a003c019810701be007c007856d000a02ec0d480f4803f008c00d80bd008a140c03d401d82b21c44013830e8037006c00f83010046068c283801d0572009200ec56d0009006e0d1801f0602008c0eb8047016a0364007801d05ba141c00d83110821006e00d810301f2044c07f80a8803f068c2ae801e804b02ec012401f805a003c16e82bb1cf602dc00f804d0096192402883bb0176034402cc01700750146007801f009a008c19081010762016402882d5010603b2028c0e5019a25cc20a404d803a024c1de402d8576170c38880b305760b742b680b7005a008c073802f01fa01c2016ce7b0b0100960768058803f09fc0164019812a138a002c019004a0e8c00f805121c201ac011804d123a0012026c06b0046006402890e1004a0e8c00f8d8902b60214026406b80320054035405180a20132035cf5d01e9014615d8019002a)) (q (ReplayFast.packedGroup 4 0x15740054007a28a001c063858b019d001600280090b8203bc78180a4801301b40d14005800a068c01785650051001600a87110b82004c0174001819600140048000800b48a40068005133d0036007899c800b00240078047002200144bf80c3131a1bec13c80fd001a1d1438e84ed0b4a26647a08f3510aa0efc4218f3b132603cc02789a113461c040884005801e011c006800500a500460088009001e011c03a80fd00320a1c914819f0ea6005c4ce899f1332264c7a0802107f61e244d08031115202ac1824019a452003400483590e3e004407e8075002e006433b800f001a1d9c004899d133e26644cd84ed1e823b8c42a878907ce00d442188a9020a3ffc218898d13461c440884019801203e200bc00f04220032008c9a70eee0032007c00d0ece002408a80f4801b002408589aa8013015402c8046800f16342c78afa80070aec000801b22ce46b40118003000e002403084f9071a02442bb806280130004001801b0046002411891c901d1002607580170452007a003c0030036038417a8025004e18e407540018002002400d8023000606dc0dd82bb017205540ad80911af2060400f80f48003006c00180010c7200b2000c023001200040f880068003000c15d80008013008c0018115021602ba003c03901e9000e00d8223001e) (ReplayFast.packedGroup 0 0x20aec00280fd000600140328029000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26287 : (runProg 6 (evenMask 217) (s26287,get4 s26287 0) p26287).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6017 := (m.poolC false [5, 46] [48] 0 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 45] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h13 h32 h64 h78 h96 h104 h106 h111 h112 h123
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u77 := (R u13 Z599 13)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s26287 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3568,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z888,Z5009,Z888,Z888⟩,⟨Z1594,Z6130,Z1594,Z1594⟩,⟨Z2666,(R Z7164 u111 111),Z2666,Z2666⟩⟩,⟨⟨(R u13 (R u1 Z186 1) 13),Z3805,(R u13 (R u1 Z186 1) 13),(R u13 (R u1 Z186 1) 13)⟩,⟨(R u117 Z1065 117),(R (R Z5343 u32 32) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1905 117),(R Z6438 u111 111),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2783 117),Z7638,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u65 Z427 65),Z4252,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1229 u96 96),(R (R Z5594 u32 32) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u121 Z2128 121),Z6694,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u13 Z659 13),(R Z4763 u78 78),(R u13 Z659 13),(R u13 Z659 13)⟩,⟨Z1394,Z5815,Z1394,Z1394⟩,⟨(R (R Z2345 u77 77) u111 111),Z6897,(R (R Z2345 u77 77) u111 111),(R (R Z2345 u77 77) u111 111)⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3635,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z938,Z5048,Z938,Z938⟩,⟨(R u65 Z1700 65),Z6202,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2703,Z7250,Z2703,Z2703⟩⟩,⟨⟨Z257,Z3874,Z257,Z257⟩,⟨Z1113,Z5412,Z1113,Z1113⟩,⟨Z1949,Z6493,Z1949,Z1949⟩,⟨(R u53 Z2820 53),(R Z7738 u111 111),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z517,(R (R Z4372 u32 32) u96 96),Z517,Z517⟩,⟨(R u121 Z1274 121),(R (R Z5623 u32 32) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u106 Z2184 106),Z6746,(R u106 Z2184 106),(R u106 Z2184 106)⟩,(R u57 Z3013 57)⟩,⟨⟨(R u13 Z706 13),(R (R (R Z4832 u32 32) u78 78) u96 96),(R u13 Z706 13),(R u13 Z706 13)⟩,⟨(R Z1441 u96 96),Z5903,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u106 Z2391 106),Z6944,(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3378⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3686,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z973 4),(R (R Z5124 u32 32) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1797,Z6318,Z1797,Z1797⟩,⟨(R u53 Z2729 53),(R Z7441 u111 111),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z321,(R Z3988 u78 78),Z321,Z321⟩,⟨Z1141,Z5496,Z1141,Z1141⟩,⟨(R u104 Z2010 104),Z6542,(R u104 Z2010 104),(R u104 Z2010 104)⟩,(R u104 Z2891 104)⟩,⟨⟨(R u4 Z551 4),(R (R Z4460 u32 32) u96 96),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1320,(R (R Z5646 u32 32) u96 96),Z1320,Z1320⟩,⟨Z2224,Z6796,Z2224,Z2224⟩,(R (R Z3103 u123 123) u128 128)⟩,⟨⟨Z724,(R Z4890 u78 78),Z724,Z724⟩,⟨Z1505,Z6014,Z1505,Z1505⟩,⟨(R u112 (R u104 Z2498 104) 112),(R Z7031 u111 111),(R u112 (R u104 Z2498 104) 112),(R u112 (R u104 Z2498 104) 112)⟩,Z3427⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3763,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u68 Z1012 68),(R (R Z5241 u32 32) u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1848 68),Z6386,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2751 117),Z7491,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4138 u32 32) u96 96),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1178,Z5541,Z1178,Z1178⟩,⟨(R u112 (R u104 Z2071 104) 112),Z6602,(R u112 (R u104 Z2071 104) 112),(R u112 (R u104 Z2071 104) 112)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u68 Z589 68),Z4628,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1352,Z5722,Z1352,Z1352⟩,⟨(R u106 Z2271 106),(R Z6845 u111 111),(R u106 Z2271 106),(R u106 Z2271 106)⟩,(R Z3207 u128 128)⟩,⟨⟨(R (R Z784 u32 32) u48 48),(R (R Z4979 u32 32) u96 96),(R (R Z784 u32 32) u48 48),(R (R Z784 u32 32) u48 48)⟩,⟨(R (R Z1549 u78 78) u96 96),Z6062,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2605,Z7108,Z2605,Z2605⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3581,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z899,Z5023,Z899,Z899⟩,⟨Z1598,Z6154,Z1598,Z1598⟩,⟨Z2670,Z7191,Z2670,Z2670⟩⟩,⟨⟨(R u65 Z213 65),Z3829,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1082,(R (R Z5348 u32 32) u96 96),Z1082,Z1082⟩,⟨(R u117 Z1913 117),Z6453,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2787 117),Z7656,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z446,Z4282,Z446,Z446⟩,⟨(R Z1233 u96 96),(R (R Z5599 u32 32) u96 96),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u106 Z2167 106),Z6718,(R u106 Z2167 106),(R u106 Z2167 106)⟩,(R u121 (R u106 Z2978 106) 121)⟩,⟨⟨Z663,(R Z4779 u78 78),Z663,Z663⟩,⟨(R Z1415 u32 32),Z5831,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2356,Z6906,Z2356,Z2356⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3645,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z948,(R (R Z5060 u32 32) u96 96),Z948,Z948⟩,⟨(R Z1734 u42 42),Z6218,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2707,(R Z7262 u111 111),Z2707,Z2707⟩⟩,⟨⟨(R Z276 u78 78),Z3878,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1119,(R (R Z5431 u32 32) u96 96),Z1119,Z1119⟩,⟨(R u104 Z1963 104),Z6506,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u117 Z2834 117),(R Z7760 u111 111),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z526,(R (R Z4426 u32 32) u96 96),Z526,Z526⟩,⟨(R u121 Z1280 121),(R (R Z5628 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2188 106),Z6759,(R u106 Z2188 106),(R u106 Z2188 106)⟩,(R u64 Z3069 64)⟩,⟨⟨Z710,(R (R (R Z4836 u32 32) u78 78) u96 96),Z710,Z710⟩,⟨(R Z1445 u96 96),Z5970,(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨Z2415,Z6957,Z2415,Z2415⟩,Z3385⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3727,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z982 4),(R (R Z5195 u32 32) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1813,Z6336,Z1813,Z1813⟩,⟨(R u117 Z2737 117),Z7451,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z329,(R Z4016 u78 78),Z329,Z329⟩,⟨Z1154,(R (R Z5510 u32 32) u96 96),Z1154,Z1154⟩,⟨(R Z2029 u111 111),Z6556,(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R u104 Z2904 104)⟩,⟨⟨(R u4 Z560 4),(R (R Z4466 u32 32) u96 96),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1328,(R (R Z5650 u32 32) u96 96),Z1328,Z1328⟩,⟨(R Z2239 u123 123),Z6819,(R Z2239 u123 123),(R Z2239 u123 123)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z748,(R Z4898 u78 78),Z748,Z748⟩,⟨Z1509,(R Z6020 u111 111),Z1509,Z1509⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7050 u111 111),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3445⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3780,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1018,(R (R Z5245 u32 32) u96 96),Z1018,Z1018⟩,⟨(R u104 (R u68 Z1857 68) 104),Z6402,(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨(R u53 Z2755 53),(R Z7509 u111 111),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z372 68),Z4196,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1182,Z5563,Z1182,Z1182⟩,⟨(R u104 Z2079 104),Z6622,(R u104 Z2079 104),(R u104 Z2079 104)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u13 Z602 13),Z4676,(R u13 Z602 13),(R u13 Z602 13)⟩,⟨Z1365,Z5730,Z1365,Z1365⟩,⟨Z2278,(R Z6853 u111 111),Z2278,Z2278⟩,(R u64 Z3221 64)⟩,⟨⟨(R u1 Z814 1),(R (R Z4985 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1564,Z6076,Z1564,Z1564⟩,⟨Z2610,Z7118,Z2610,Z2610⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3589,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z911,Z5030,Z911,Z911⟩,⟨(R Z1602 u96 96),Z6174,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2691,(R Z7199 u111 111),Z2691,Z2691⟩⟩,⟨⟨Z237,Z3837,Z237,Z237⟩,⟨Z1093,Z5396,Z1093,Z1093⟩,⟨Z1924,Z6468,Z1924,Z1924⟩,⟨Z2806,Z7683,Z2806,Z2806⟩⟩,⟨⟨(R Z466 u42 42),(R (R Z4318 u32 32) u96 96),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R u57 Z1242 57),(R (R Z5604 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 Z2174 106),Z6731,(R u106 Z2174 106),(R u106 Z2174 106)⟩,(R u121 (R u106 Z2982 106) 121)⟩,⟨⟨Z667,(R Z4796 u78 78),Z667,Z667⟩,⟨(R Z1420 u32 32),Z5855,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R (R Z2370 u42 42) u48 48),(R Z6914 u111 111),(R (R Z2370 u42 42) u48 48),(R (R Z2370 u42 42) u48 48)⟩,Z3353⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3671,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z958,Z5112,Z958,Z958⟩,⟨(R u106 Z1755 106),Z6226,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2714,Z7401,Z2714,Z2714⟩⟩,⟨⟨Z289,Z3882,Z289,Z289⟩,⟨Z1126,(R (R Z5439 u32 32) u96 96),Z1126,Z1126⟩,⟨Z1977,Z6518,Z1977,Z1977⟩,⟨(R u117 Z2844 117),Z7787,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z538,(R (R Z4440 u32 32) u96 96),Z538,Z538⟩,⟨Z1302,(R (R Z5638 u32 32) u96 96),Z1302,Z1302⟩,⟨Z2198,Z6781,Z2198,Z2198⟩,Z3076⟩,⟨⟨Z714,(R Z4851 u78 78),Z714,Z714⟩,⟨Z1474,Z5981,Z1474,Z1474⟩,⟨Z2419,Z6982,Z2419,Z2419⟩,Z3413⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3733,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u4 Z989 4),(R (R Z5222 u32 32) u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1817,Z6350,Z1817,Z1817⟩,⟨(R u117 Z2741 117),Z7464,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z334,(R Z4032 u78 78),Z334,Z334⟩,⟨Z1160,(R (R Z5516 u32 32) u96 96),Z1160,Z1160⟩,⟨(R u112 (R u104 Z2061 104) 112),Z6564,(R u112 (R u104 Z2061 104) 112),(R u112 (R u104 Z2061 104) 112)⟩,(R u57 Z2918 57)⟩,⟨⟨(R u4 Z566 4),Z4508,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1337,Z5699,Z1337,Z1337⟩,⟨(R (R Z2263 u42 42) u48 48),Z6829,(R (R Z2263 u42 42) u48 48),(R (R Z2263 u42 42) u48 48)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R (R Z755 u77 77) u111 111),Z4946,(R (R Z755 u77 77) u111 111),(R (R Z755 u77 77) u111 111)⟩,⟨Z1519,Z6036,Z1519,Z1519⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7073,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3470⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3786,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u53 Z1036 53),Z5291,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u104 (R u68 Z1863 68) 104),Z6414,(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,⟨(R u53 Z2759 53),(R Z7528 u111 111),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u104 (R u68 Z379 68) 104),Z4212,(R u104 (R u68 Z379 68) 104),(R u104 (R u68 Z379 68) 104)⟩,⟨(R Z1208 u32 32),Z5576,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6644 u111 111),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,(R (R u121 Z2945 121) u123 123)⟩,⟨⟨(R u13 Z619 13),Z4726,(R u13 Z619 13),(R u13 Z619 13)⟩,⟨Z1373,Z5746,Z1373,Z1373⟩,⟨(R u106 Z2284 106),Z6874,(R u106 Z2284 106),(R u106 Z2284 106)⟩,(R (R (R Z3260 u111 111) u123 123) u128 128)⟩,⟨⟨(R u65 Z845 65),(R (R Z4989 u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1571,(R Z6092 u111 111),Z1571,Z1571⟩,⟨Z2634,Z7132,Z2634,Z2634⟩,Z3538⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3596,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z916,Z5035,Z916,Z916⟩,⟨(R u1 Z1674 1),Z6186,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2697,Z7238,Z2697,Z2697⟩⟩,⟨⟨Z250,Z3861,Z250,Z250⟩,⟨Z1101,Z5407,Z1101,Z1101⟩,⟨Z1942,(R Z6481 u111 111),Z1942,Z1942⟩,⟨(R u53 Z2810 53),Z7695,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z493,Z4352,Z493,Z493⟩,⟨(R u121 Z1265 121),(R (R Z5617 u32 32) u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u106 Z2180 106),Z6738,(R u106 Z2180 106),(R u106 Z2180 106)⟩,(R u57 Z3003 57)⟩,⟨⟨Z671,(R (R (R Z4826 u32 32) u78 78) u96 96),Z671,Z671⟩,⟨Z1429,Z5861,Z1429,Z1429⟩,⟨(R u106 Z2380 106),Z6936,(R u106 Z2380 106),(R u106 Z2380 106)⟩,Z3372⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3680,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z967,(R (R Z5119 u32 32) u96 96),Z967,Z967⟩,⟨Z1787,Z6306,Z1787,Z1787⟩,⟨Z2718,Z7430,Z2718,Z2718⟩⟩,⟨⟨Z304,Z3886,Z304,Z304⟩,⟨Z1134,Z5476,Z1134,Z1134⟩,⟨(R Z2001 u40 40),Z6526,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u117 Z2848 117),(R Z7843 u111 111),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z544,(R (R Z4452 u32 32) u96 96),Z544,Z544⟩,⟨Z1314,(R (R Z5642 u32 32) u96 96),Z1314,Z1314⟩,⟨Z2212,Z6789,Z2212,Z2212⟩,(R (R Z3099 u123 123) u128 128)⟩,⟨⟨(R u13 Z719 13),(R Z4868 u78 78),(R u13 Z719 13),(R u13 Z719 13)⟩,⟨(R Z1497 u77 77),Z5994,(R Z1497 u77 77),(R Z1497 u77 77)⟩,⟨(R Z2426 u48 48),(R Z6998 u111 111),(R Z2426 u48 48),(R Z2426 u48 48)⟩,Z3420⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3739,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u68 Z1004 68),(R (R Z5235 u32 32) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1828 4),Z6366,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2745 117),Z7479,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4070 u32 32) u96 96),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1172,(R (R Z5520 u32 32) u96 96),Z1172,Z1172⟩,⟨(R u104 Z2066 104),Z6586,(R u104 Z2066 104),(R u104 Z2066 104)⟩,(R u57 Z2927 57)⟩,⟨⟨(R u68 Z581 68),Z4612,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1341,Z5707,Z1341,Z1341⟩,⟨(R Z2267 u48 48),Z6839,(R Z2267 u48 48),(R Z2267 u48 48)⟩,(R u64 Z3174 64)⟩,⟨⟨(R Z780 u48 48),Z4975,(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1535,Z6050,Z1535,Z1535⟩,⟨Z2582,Z7080,Z2582,Z2582⟩,Z3493⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3792,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u117 Z1058 117),Z5324,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u53 Z1879 53),Z6424,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2763 53),Z7578,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u13 (R u1 Z398 1) 13),Z4236,(R u13 (R u1 Z398 1) 13),(R u13 (R u1 Z398 1) 13)⟩,⟨Z1215,(R (R Z5589 u32 32) u96 96),Z1215,Z1215⟩,⟨(R u121 Z2121 121),(R Z6680 u111 111),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u13 Z655 13),(R (R (R Z4738 u32 32) u78 78) u96 96),(R u13 Z655 13),(R u13 Z655 13)⟩,⟨(R Z1389 u123 123),Z5794,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2306,Z6884,Z2306,Z2306⟩,(R u64 Z3266 64)⟩,⟨⟨Z864,Z5003,Z864,Z864⟩,⟨Z1590,Z6114,Z1590,Z1590⟩,⟨(R Z2660 u123 123),Z7141,(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3575,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z890,Z5010,Z890,Z890⟩,⟨Z1595,Z6138,Z1595,Z1595⟩,⟨Z2667,(R Z7167 u111 111),Z2667,Z2667⟩⟩,⟨⟨(R u65 Z202 65),Z3806,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u117 Z1067 117),(R (R Z5344 u32 32) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1907 117),(R Z6440 u111 111),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2784 117),(R Z7640 u111 111),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4262 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1230 u96 96),(R (R Z5595 u32 32) u96 96),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u106 Z2163 106),(R Z6702 u111 111),(R u106 Z2163 106),(R u106 Z2163 106)⟩,(R u121 (R u106 Z2975 106) 121)⟩,⟨⟨(R u13 Z660 13),(R Z4765 u78 78),(R u13 Z660 13),(R u13 Z660 13)⟩,⟨Z1396,Z5816,Z1396,Z1396⟩,⟨(R Z2346 u77 77),(R Z6898 u111 111),(R Z2346 u77 77),(R Z2346 u77 77)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3639,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z940,Z5052,Z940,Z940⟩,⟨(R u65 Z1703 65),Z6206,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2704,Z7252,Z2704,Z2704⟩⟩,⟨⟨Z264,Z3875,Z264,Z264⟩,⟨Z1114,Z5416,Z1114,Z1114⟩,⟨(R u104 Z1954 104),Z6494,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u53 Z2821 53),(R Z7745 u111 111),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z519,Z4416,Z519,Z519⟩,⟨(R u121 Z1276 121),(R (R Z5624 u32 32) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u106 Z2185 106),Z6751,(R u106 Z2185 106),(R u106 Z2185 106)⟩,(R u57 Z3014 57)⟩,⟨⟨(R u13 Z707 13),(R (R (R Z4833 u32 32) u78 78) u96 96),(R u13 Z707 13),(R u13 Z707 13)⟩,⟨(R Z1442 u96 96),Z5954,(R Z1442 u96 96),(R Z1442 u96 96)⟩,⟨Z2412,Z6946,Z2412,Z2412⟩,Z3380⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3719,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z976 4),(R (R Z5125 u32 32) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1802,Z6322,Z1802,Z1802⟩,⟨(R u53 Z2732 53),Z7448,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z322,(R Z3994 u78 78),Z322,Z322⟩,⟨Z1143,Z5500,Z1143,Z1143⟩,⟨(R u104 Z2013 104),Z6544,(R u104 Z2013 104),(R u104 Z2013 104)⟩,(R u104 Z2895 104)⟩,⟨⟨(R u4 Z554 4),(R (R Z4462 u32 32) u96 96),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1322,(R (R Z5647 u32 32) u96 96),Z1322,Z1322⟩,⟨Z2230,Z6802,Z2230,Z2230⟩,Z3105⟩,⟨⟨Z736,(R Z4891 u78 78),Z736,Z736⟩,⟨Z1506,Z6016,Z1506,Z1506⟩,⟨(R (R u112 (R Z2503 u111 111) 112) u128 128),(R Z7034 u111 111),(R (R u112 (R Z2503 u111 111) 112) u128 128),(R (R u112 (R Z2503 u111 111) 112) u128 128)⟩,Z3428⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3775,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u68 Z1013 68),(R (R Z5242 u32 32) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u104 (R u68 Z1851 68) 104),Z6388,(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨(R u117 Z2752 117),Z7492,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4140 u32 32) u96 96),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1179,Z5556,Z1179,Z1179⟩,⟨(R u104 Z2072 104),Z6610,(R u104 Z2072 104),(R u104 Z2072 104)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u68 Z590 68),Z4632,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1355,Z5723,Z1355,Z1355⟩,⟨(R u112 Z2273 112),Z6846,(R u112 Z2273 112),(R u112 Z2273 112)⟩,(R Z3208 u128 128)⟩,⟨⟨(R u112 Z791 112),(R (R Z4980 u32 32) u96 96),(R u112 Z791 112),(R u112 Z791 112)⟩,⟨(R (R Z1550 u78 78) u96 96),Z6066,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2607,Z7109,Z2607,Z2607⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3583,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z901,Z5025,Z901,Z901⟩,⟨Z1599,Z6156,Z1599,Z1599⟩,⟨Z2671,Z7192,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z214 65),Z3830,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1087,(R (R Z5349 u32 32) u96 96),Z1087,Z1087⟩,⟨(R u117 Z1914 117),Z6454,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2788 117),(R Z7657 u111 111),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z452,Z4290,Z452,Z452⟩,⟨(R Z1234 u96 96),(R (R Z5600 u32 32) u96 96),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u106 Z2169 106),Z6719,(R u106 Z2169 106),(R u106 Z2169 106)⟩,(R u121 Z2979 121)⟩,⟨⟨Z664,(R Z4780 u78 78),Z664,Z664⟩,⟨(R Z1417 u32 32),Z5836,(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨Z2357,Z6907,Z2357,Z2357⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3647,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z950,(R (R Z5075 u32 32) u96 96),Z950,Z950⟩,⟨Z1735,Z6220,Z1735,Z1735⟩,⟨Z2709,(R Z7284 u111 111),Z2709,Z2709⟩⟩,⟨⟨(R Z279 u78 78),Z3879,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1123,(R (R Z5432 u32 32) u96 96),Z1123,Z1123⟩,⟨(R u104 Z1965 104),Z6508,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u117 Z2835 117),(R Z7763 u111 111),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z531,(R (R Z4434 u32 32) u96 96),Z531,Z531⟩,⟨Z1288,(R (R Z5629 u32 32) u96 96),Z1288,Z1288⟩,⟨Z2189,Z6760,Z2189,Z2189⟩,(R u64 Z3070 64)⟩,⟨⟨Z711,(R (R (R Z4837 u32 32) u78 78) u96 96),Z711,Z711⟩,⟨(R Z1446 u96 96),Z5972,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2416,(R Z6968 u111 111),Z2416,Z2416⟩,Z3386⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3729,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z984 4),Z5202,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1814,(R Z6338 u111 111),Z1814,Z1814⟩,⟨(R u117 Z2738 117),Z7457,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z330,(R Z4027 u78 78),Z330,Z330⟩,⟨Z1155,(R (R Z5512 u32 32) u96 96),Z1155,Z1155⟩,⟨(R u104 Z2057 104),(R Z6558 u111 111),(R u104 Z2057 104),(R u104 Z2057 104)⟩,(R Z2907 u128 128)⟩,⟨⟨(R u4 Z561 4),(R (R Z4467 u32 32) u96 96),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1331,(R (R Z5651 u32 32) u96 96),Z1331,Z1331⟩,⟨(R (R Z2240 u111 111) u123 123),Z6820,(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R Z752 u77 77),(R (R Z4908 u32 32) u96 96),(R Z752 u77 77),(R Z752 u77 77)⟩,⟨Z1510,Z6022,Z1510,Z1510⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7070,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3446⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3782,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1023,(R (R Z5246 u32 32) u96 96),Z1023,Z1023⟩,⟨(R u68 Z1859 68),Z6406,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2756 53),Z7510,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u104 (R u68 Z373 68) 104),(R (R Z4202 u32 32) u96 96),(R u104 (R u68 Z373 68) 104),(R u104 (R u68 Z373 68) 104)⟩,⟨Z1186,Z5564,Z1186,Z1186⟩,⟨Z2083,Z6634,Z2083,Z2083⟩,(R u121 Z2942 121)⟩,⟨⟨(R u13 Z603 13),Z4682,(R u13 Z603 13),(R u13 Z603 13)⟩,⟨Z1367,Z5731,Z1367,Z1367⟩,⟨(R u112 (R u106 Z2279 106) 112),Z6859,(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,Z3237⟩,⟨⟨(R u1 Z817 1),(R (R Z4986 u32 32) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1565,Z6082,Z1565,Z1565⟩,⟨Z2611,Z7124,Z2611,Z2611⟩,Z3530⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3591,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z913,Z5032,Z913,Z913⟩,⟨(R Z1603 u96 96),Z6178,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2692,Z7200,Z2692,Z2692⟩⟩,⟨⟨Z243,Z3840,Z243,Z243⟩,⟨Z1095,Z5403,Z1095,Z1095⟩,⟨Z1929,Z6474,Z1929,Z1929⟩,⟨(R u53 Z2807 53),Z7692,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u106 Z476 106),(R (R Z4320 u32 32) u96 96),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u57 Z1244 57),(R (R Z5605 u32 32) u96 96),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u106 Z2175 106),Z6733,(R u106 Z2175 106),(R u106 Z2175 106)⟩,(R u57 Z3000 57)⟩,⟨⟨Z668,(R (R (R Z4800 u32 32) u78 78) u96 96),Z668,Z668⟩,⟨Z1422,Z5858,Z1422,Z1422⟩,⟨(R u112 (R u106 Z2375 106) 112),Z6915,(R u112 (R u106 Z2375 106) 112),(R u112 (R u106 Z2375 106) 112)⟩,Z3355⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3674,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z961,(R (R Z5115 u32 32) u96 96),Z961,Z961⟩,⟨Z1761,Z6294,Z1761,Z1761⟩,⟨Z2715,Z7407,Z2715,Z2715⟩⟩,⟨⟨Z301,Z3883,Z301,Z301⟩,⟨Z1127,(R (R Z5440 u32 32) u96 96),Z1127,Z1127⟩,⟨Z1990,Z6520,Z1990,Z1990⟩,⟨(R u117 Z2845 117),(R Z7791 u111 111),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z540,(R (R Z4446 u32 32) u96 96),Z540,Z540⟩,⟨Z1305,(R (R Z5639 u32 32) u96 96),Z1305,Z1305⟩,⟨Z2204,Z6782,Z2204,Z2204⟩,Z3093⟩,⟨⟨(R u13 Z716 13),(R Z4853 u78 78),(R u13 Z716 13),(R u13 Z716 13)⟩,⟨Z1478,Z5982,Z1478,Z1478⟩,⟨Z2420,Z6988,Z2420,Z2420⟩,Z3415⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3735,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u4 Z990 4),Z5224,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1818,Z6354,Z1818,Z1818⟩,⟨(R u117 Z2742 117),Z7466,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4035 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1161,(R (R Z5517 u32 32) u96 96),Z1161,Z1161⟩,⟨(R u104 Z2062 104),Z6570,(R u104 Z2062 104),(R u104 Z2062 104)⟩,(R u57 Z2920 57)⟩,⟨⟨(R u68 Z574 68),Z4520,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1338,Z5703,Z1338,Z1338⟩,⟨(R (R Z2264 u42 42) u48 48),Z6834,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R (R Z757 u77 77) u111 111),(R (R Z4953 u32 32) u96 96),(R (R Z757 u77 77) u111 111),(R (R Z757 u77 77) u111 111)⟩,⟨Z1520,Z6042,Z1520,Z1520⟩,⟨Z2560,Z7077,Z2560,Z2560⟩,Z3471⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3787,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u53 Z1038 53),Z5303,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1864 68),Z6416,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2760 53),Z7535,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z387,Z4218,Z387,Z387⟩,⟨Z1209,Z5582,Z1209,Z1209⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6646,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,Z2946⟩,⟨⟨(R u13 Z621 13),Z4732,(R u13 Z621 13),(R u13 Z621 13)⟩,⟨Z1375,Z5751,Z1375,Z1375⟩,⟨(R u112 Z2287 112),(R Z6875 u111 111),(R u112 Z2287 112),(R u112 Z2287 112)⟩,(R (R Z3261 u111 111) u128 128)⟩,⟨⟨(R u65 Z849 65),(R (R Z4990 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1572,Z6094,Z1572,Z1572⟩,⟨Z2635,Z7133,Z2635,Z2635⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3611,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z917,Z5042,Z917,Z917⟩,⟨(R u65 Z1689 65),Z6188,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2699,Z7244,Z2699,Z2699⟩⟩,⟨⟨Z251,Z3866,Z251,Z251⟩,⟨Z1104,Z5408,Z1104,Z1104⟩,⟨(R Z1945 u40 40),(R Z6482 u111 111),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u53 Z2817 53),Z7701,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z512,Z4364,Z512,Z512⟩,⟨(R u121 Z1268 121),(R (R Z5619 u32 32) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u106 Z2181 106),Z6743,(R u106 Z2181 106),(R u106 Z2181 106)⟩,(R u57 Z3010 57)⟩,⟨⟨Z672,(R (R (R Z4827 u32 32) u78 78) u96 96),Z672,Z672⟩,⟨Z1430,Z5864,Z1430,Z1430⟩,⟨(R u112 (R u106 Z2385 106) 112),Z6937,(R u112 (R u106 Z2385 106) 112),(R u112 (R u106 Z2385 106) 112)⟩,Z3373⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3682,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z968,(R (R Z5121 u32 32) u96 96),Z968,Z968⟩,⟨Z1788,Z6310,Z1788,Z1788⟩,⟨(R u53 Z2721 53),(R Z7431 u111 111),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z307,(R Z3982 u78 78),Z307,Z307⟩,⟨Z1135,Z5478,Z1135,Z1135⟩,⟨Z2003,Z6534,Z2003,Z2003⟩,⟨Z2859,(R Z7849 u111 111),Z2859,Z2859⟩⟩,⟨⟨Z545,(R (R Z4454 u32 32) u96 96),Z545,Z545⟩,⟨Z1315,(R (R Z5643 u32 32) u96 96),Z1315,Z1315⟩,⟨Z2215,(R Z6790 u111 111),Z2215,Z2215⟩,(R (R Z3100 u123 123) u128 128)⟩,⟨⟨(R u13 Z720 13),(R Z4874 u78 78),(R u13 Z720 13),(R u13 Z720 13)⟩,⟨(R Z1498 u77 77),Z5998,(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨(R u112 (R u104 Z2491 104) 112),Z7005,(R u112 (R u104 Z2491 104) 112),(R u112 (R u104 Z2491 104) 112)⟩,Z3422⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3749,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u68 Z1006 68),(R (R Z5236 u32 32) u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1833 4),Z6370,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2747 117),(R Z7483 u111 111),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4072 u32 32) u96 96),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1175,Z5529,Z1175,Z1175⟩,⟨(R u112 (R u104 Z2067 104) 112),Z6588,(R u112 (R u104 Z2067 104) 112),(R u112 (R u104 Z2067 104) 112)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u68 Z583 68),Z4616,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1346,Z5717,Z1346,Z1346⟩,⟨(R (R Z2268 u42 42) u48 48),Z6841,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,Z3183⟩,⟨⟨(R (R Z781 u32 32) u48 48),Z4976,(R (R Z781 u32 32) u48 48),(R (R Z781 u32 32) u48 48)⟩,⟨Z1544,Z6052,Z1544,Z1544⟩,⟨Z2585,Z7085,Z2585,Z2585⟩,Z3495⟩⟩,⟨⟨⟨Z175,Z3799,Z175,Z175⟩,⟨(R u117 Z1059 117),(R (R Z5327 u32 32) u96 96),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u53 Z1885 53),Z6430,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2780 117),Z7579,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u65 Z415 65),Z4238,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1218,(R (R Z5590 u32 32) u96 96),Z1218,Z1218⟩,⟨(R u121 Z2123 121),Z6682,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u13 Z656 13),(R Z4743 u78 78),(R u13 Z656 13),(R u13 Z656 13)⟩,⟨(R Z1390 u123 123),Z5795,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2316,Z6886,Z2316,Z2316⟩,(R u64 Z3269 64)⟩,⟨⟨Z873,Z5004,Z873,Z873⟩,⟨Z1591,Z6118,Z1591,Z1591⟩,⟨(R Z2661 u123 123),(R Z7142 u111 111),(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3577,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z895,Z5011,Z895,Z895⟩,⟨Z1596,Z6142,Z1596,Z1596⟩,⟨Z2668,Z7168,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z207 65),Z3809,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u117 Z1069 117),(R (R Z5346 u32 32) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1909 117),Z6442,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2785 117),Z7648,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R Z436 u77 77),(R (R Z4264 u32 32) u96 96),(R Z436 u77 77),(R Z436 u77 77)⟩,⟨Z1231,(R (R Z5596 u32 32) u96 96),Z1231,Z1231⟩,⟨(R u106 Z2164 106),Z6714,(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R u121 Z2976 121)⟩,⟨⟨(R u13 Z661 13),(R (R (R Z4771 u32 32) u78 78) u96 96),(R u13 Z661 13),(R u13 Z661 13)⟩,⟨Z1397,Z5823,Z1397,Z1397⟩,⟨(R (R Z2347 u77 77) u111 111),Z6902,(R (R Z2347 u77 77) u111 111),(R (R Z2347 u77 77) u111 111)⟩,Z3331⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3641,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z941,Z5055,Z941,Z941⟩,⟨Z1712,Z6208,Z1712,Z1712⟩,⟨Z2705,(R Z7254 u111 111),Z2705,Z2705⟩⟩,⟨⟨Z270,Z3876,Z270,Z270⟩,⟨Z1116,(R (R Z5418 u32 32) u96 96),Z1116,Z1116⟩,⟨Z1957,Z6498,Z1957,Z1957⟩,⟨(R u53 Z2822 53),Z7749,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z523,(R (R Z4422 u32 32) u96 96),Z523,Z523⟩,⟨(R u121 Z1277 121),(R (R Z5626 u32 32) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u106 Z2186 106),Z6753,(R u106 Z2186 106),(R u106 Z2186 106)⟩,(R u57 Z3015 57)⟩,⟨⟨(R u13 Z708 13),(R (R (R Z4834 u32 32) u78 78) u96 96),(R u13 Z708 13),(R u13 Z708 13)⟩,⟨(R Z1443 u96 96),Z5958,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2413,Z6950,Z2413,Z2413⟩,Z3382⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3725,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z978 4),(R (R Z5126 u32 32) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1803,Z6330,Z1803,Z1803⟩,⟨(R u53 Z2735 53),Z7449,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z327,(R (R (R Z3998 u32 32) u78 78) u96 96),Z327,Z327⟩,⟨Z1146,Z5505,Z1146,Z1146⟩,⟨Z2016,Z6550,Z2016,Z2016⟩,(R u104 Z2897 104)⟩,⟨⟨(R u4 Z555 4),(R (R Z4464 u32 32) u96 96),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1325,(R (R Z5648 u32 32) u96 96),Z1325,Z1325⟩,⟨(R (R Z2236 u111 111) u123 123),(R Z6803 u111 111),(R (R Z2236 u111 111) u123 123),(R (R Z2236 u111 111) u123 123)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z737,(R Z4894 u78 78),Z737,Z737⟩,⟨Z1507,(R Z6017 u111 111),Z1507,Z1507⟩,⟨Z2507,Z7042,Z2507,Z2507⟩,Z3430⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3776,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u68 Z1015 68),(R (R Z5243 u32 32) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1853 68),(R Z6390 u111 111),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2753,Z7502,Z2753,Z2753⟩⟩,⟨⟨(R u104 (R u68 Z367 68) 104),Z4178,(R u104 (R u68 Z367 68) 104),(R u104 (R u68 Z367 68) 104)⟩,⟨Z1180,Z5557,Z1180,Z1180⟩,⟨(R u112 (R u104 Z2073 104) 112),Z6614,(R u112 (R u104 Z2073 104) 112),(R u112 (R u104 Z2073 104) 112)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u68 Z592 68),Z4638,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1358,Z5724,Z1358,Z1358⟩,⟨(R u112 Z2274 112),Z6848,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3209⟩,⟨⟨(R u112 Z793 112),(R (R Z4982 u32 32) u96 96),(R u112 Z793 112),(R u112 Z793 112)⟩,⟨(R (R Z1552 u78 78) u96 96),Z6070,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2608,Z7114,Z2608,Z2608⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3585,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z903,Z5026,Z903,Z903⟩,⟨(R Z1600 u96 96),(R Z6158 u111 111),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2677,Z7193,Z2677,Z2677⟩⟩,⟨⟨(R Z225 u77 77),Z3833,(R Z225 u77 77),(R Z225 u77 77)⟩,⟨Z1088,(R (R Z5350 u32 32) u96 96),Z1088,Z1088⟩,⟨(R u117 Z1917 117),Z6462,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2789 117),Z7658,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z461,Z4302,Z461,Z461⟩,⟨Z1235,(R (R Z5602 u32 32) u96 96),Z1235,Z1235⟩,⟨(R u106 Z2171 106),Z6721,(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R u121 (R u106 Z2980 106) 121)⟩,⟨⟨Z665,(R (R (R Z4786 u32 32) u78 78) u96 96),Z665,Z665⟩,⟨Z1418,Z5837,Z1418,Z1418⟩,⟨Z2358,Z6908,Z2358,Z2358⟩,Z3351⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3649,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z952,(R (R Z5089 u32 32) u96 96),Z952,Z952⟩,⟨(R u106 Z1743 106),(R Z6222 u111 111),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2710,(R Z7287 u111 111),Z2710,Z2710⟩⟩,⟨⟨(R Z280 u78 78),Z3880,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1124,(R (R Z5434 u32 32) u96 96),Z1124,Z1124⟩,⟨(R u104 Z1966 104),Z6513,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u117 Z2836 117),Z7764,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z532,(R (R Z4436 u32 32) u96 96),Z532,Z532⟩,⟨Z1299,(R (R Z5630 u32 32) u96 96),Z1299,Z1299⟩,⟨Z2194,(R Z6761 u111 111),Z2194,Z2194⟩,(R u64 Z3071 64)⟩,⟨⟨Z712,(R Z4848 u78 78),Z712,Z712⟩,⟨(R u13 Z1450 13),Z5974,(R u13 Z1450 13),(R u13 Z1450 13)⟩,⟨Z2417,(R Z6979 u111 111),Z2417,Z2417⟩,Z3388⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3730,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z986 4),(R (R Z5209 u32 32) u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1815,(R Z6340 u111 111),Z1815,Z1815⟩,⟨(R u117 Z2739 117),(R Z7458 u111 111),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z332,(R Z4028 u78 78),Z332,Z332⟩,⟨Z1156,(R (R Z5513 u32 32) u96 96),Z1156,Z1156⟩,⟨(R u112 (R u104 Z2058 104) 112),(R Z6560 u111 111),(R u112 (R u104 Z2058 104) 112),(R u112 (R u104 Z2058 104) 112)⟩,(R u57 Z2916 57)⟩,⟨⟨(R u4 Z563 4),(R (R Z4468 u32 32) u96 96),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1335,(R (R Z5652 u32 32) u96 96),Z1335,Z1335⟩,⟨(R (R Z2241 u111 111) u123 123),Z6825,(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R (R Z753 u77 77) u111 111),(R (R Z4924 u32 32) u96 96),(R (R Z753 u77 77) u111 111),(R (R Z753 u77 77) u111 111)⟩,⟨Z1517,Z6030,Z1517,Z1517⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7071,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3455⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3783,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u53 Z1027 53),Z5263,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1860 68),Z6410,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2757 53),Z7512,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4204 u32 32) u96 96),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1203 u32 32),Z5565,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u57 Z2095 57),Z6638,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u13 Z609 13),Z4708,(R u13 Z609 13),(R u13 Z609 13)⟩,⟨Z1368,Z5738,Z1368,Z1368⟩,⟨(R u112 (R u106 Z2280 106) 112),Z6865,(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,(R (R (R Z3258 u111 111) u123 123) u128 128)⟩,⟨⟨Z833,(R (R Z4987 u32 32) u96 96),Z833,Z833⟩,⟨Z1566,Z6086,Z1566,Z1566⟩,⟨Z2613,(R Z7125 u111 111),Z2613,Z2613⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3593,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z914,Z5033,Z914,Z914⟩,⟨(R Z1604 u96 96),Z6182,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2693,Z7205,Z2693,Z2693⟩⟩,⟨⟨Z248,Z3854,Z248,Z248⟩,⟨Z1098,Z5404,Z1098,Z1098⟩,⟨Z1931,Z6478,Z1931,Z1931⟩,⟨(R u53 Z2808 53),Z7693,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u106 Z482 106),Z4336,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u57 Z1245 57),(R (R Z5606 u32 32) u96 96),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u106 Z2177 106),Z6736,(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R u57 Z3001 57)⟩,⟨⟨Z669,(R (R (R Z4813 u32 32) u78 78) u96 96),Z669,Z669⟩,⟨Z1423,Z5859,Z1423,Z1423⟩,⟨(R u112 Z2376 112),Z6934,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3357⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3675,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z964,(R (R Z5116 u32 32) u96 96),Z964,Z964⟩,⟨Z1765,Z6298,Z1765,Z1765⟩,⟨Z2716,Z7419,Z2716,Z2716⟩⟩,⟨⟨Z302,Z3884,Z302,Z302⟩,⟨Z1128,(R (R Z5441 u32 32) u96 96),Z1128,Z1128⟩,⟨Z1995,(R Z6522 u111 111),Z1995,Z1995⟩,⟨(R u117 Z2846 117),Z7792,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z541,(R (R Z4448 u32 32) u96 96),Z541,Z541⟩,⟨Z1310,(R (R Z5640 u32 32) u96 96),Z1310,Z1310⟩,⟨Z2207,Z6783,Z2207,Z2207⟩,Z3094⟩,⟨⟨(R u13 Z717 13),(R Z4854 u78 78),(R u13 Z717 13),(R u13 Z717 13)⟩,⟨Z1495,Z5986,Z1495,Z1495⟩,⟨Z2421,(R Z6989 u111 111),Z2421,Z2421⟩,Z3417⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3737,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u68 Z999 68),Z5233,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1822 4),Z6358,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2743 117),Z7470,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4038 u78 78),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1163,(R (R Z5518 u32 32) u96 96),Z1163,Z1163⟩,⟨(R u112 (R u104 Z2064 104) 112),Z6574,(R u112 (R u104 Z2064 104) 112),(R u112 (R u104 Z2064 104) 112)⟩,(R u57 Z2922 57)⟩,⟨⟨(R u68 Z577 68),Z4592,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1339,Z5704,Z1339,Z1339⟩,⟨(R (R Z2265 u42 42) u48 48),Z6835,(R (R Z2265 u42 42) u48 48),(R (R Z2265 u42 42) u48 48)⟩,Z3158⟩,⟨⟨Z758,Z4960,Z758,Z758⟩,⟨Z1531,Z6044,Z1531,Z1531⟩,⟨Z2576,Z7078,Z2576,Z2576⟩,Z3472⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3789,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u117 Z1053 117),(R (R Z5314 u32 32) u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1871,Z6418,Z1871,Z1871⟩,⟨(R u53 Z2761 53),(R Z7561 u111 111),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u1 Z389 1),Z4222,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1211,Z5585,Z1211,Z1211⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6674,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u13 Z653 13),(R Z4735 u78 78),(R u13 Z653 13),(R u13 Z653 13)⟩,⟨Z1379,Z5752,Z1379,Z1379⟩,⟨Z2295,(R Z6878 u111 111),Z2295,Z2295⟩,(R (R Z3263 u111 111) u123 123)⟩,⟨⟨(R u65 Z851 65),Z4998,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1573,Z6102,Z1573,Z1573⟩,⟨Z2639,(R Z7134 u111 111),Z2639,Z2639⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3613,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z930,Z5044,Z930,Z930⟩,⟨(R u65 Z1692 65),Z6190,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2700,(R Z7245 u111 111),Z2700,Z2700⟩⟩,⟨⟨Z253,Z3868,Z253,Z253⟩,⟨Z1108,Z5409,Z1108,Z1108⟩,⟨(R Z1947 u40 40),(R Z6484 u111 111),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u53 Z2818 53),(R Z7727 u111 111),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z514,Z4368,Z514,Z514⟩,⟨(R u121 Z1270 121),(R (R Z5621 u32 32) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u106 Z2182 106),Z6744,(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R u57 Z3011 57)⟩,⟨⟨Z678,(R (R (R Z4829 u32 32) u78 78) u96 96),Z678,Z678⟩,⟨Z1435,Z5866,Z1435,Z1435⟩,⟨(R u112 (R u106 Z2386 106) 112),Z6942,(R u112 (R u106 Z2386 106) 112),(R u112 (R u106 Z2386 106) 112)⟩,Z3375⟩⟩,⟨⟨⟨Z88,Z3683,Z88,Z88⟩,⟨Z969,(R (R Z5122 u32 32) u96 96),Z969,Z969⟩,⟨Z1789,Z6312,Z1789,Z1789⟩,⟨(R u53 Z2722 53),Z7434,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z310,(R Z3984 u78 78),Z310,Z310⟩,⟨Z1137,Z5485,Z1137,Z1137⟩,⟨(R u104 Z2007 104),Z6538,(R u104 Z2007 104),(R u104 Z2007 104)⟩,(R u64 Z2877 64)⟩,⟨⟨Z546,(R (R Z4456 u32 32) u96 96),Z546,Z546⟩,⟨Z1316,(R (R Z5644 u32 32) u96 96),Z1316,Z1316⟩,⟨Z2217,Z6791,Z2217,Z2217⟩,(R (R Z3101 u123 123) u128 128)⟩,⟨⟨(R u13 Z721 13),(R Z4875 u78 78),(R u13 Z721 13),(R u13 Z721 13)⟩,⟨(R Z1499 u77 77),Z6002,(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨(R u112 Z2493 112),(R Z7006 u111 111),(R u112 Z2493 112),(R u112 Z2493 112)⟩,Z3424⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3756,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u68 Z1008 68),(R (R Z5238 u32 32) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1834 4),Z6374,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2748 117),Z7484,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z351 4),Z4122,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1176,Z5531,Z1176,Z1176⟩,⟨(R u104 Z2068 104),(R Z6590 u111 111),(R u104 Z2068 104),(R u104 Z2068 104)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u68 Z586 68),Z4620,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1347,Z5719,Z1347,Z1347⟩,⟨(R u112 (R u106 Z2269 106) 112),Z6843,(R u112 (R u106 Z2269 106) 112),(R u112 (R u106 Z2269 106) 112)⟩,(R Z3205 u128 128)⟩,⟨⟨(R (R Z782 u32 32) u48 48),Z4977,(R (R Z782 u32 32) u48 48),(R (R Z782 u32 32) u48 48)⟩,⟨(R (R Z1547 u78 78) u96 96),Z6054,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2601,Z7098,Z2601,Z2601⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3801,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u117 Z1062 117),(R (R Z5340 u32 32) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1900 117),Z6434,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2781 117),Z7597,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u65 Z421 65),Z4242,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1221,(R (R Z5592 u32 32) u96 96),Z1221,Z1221⟩,⟨(R u121 Z2125 121),(R Z6690 u111 111),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u13 Z657 13),(R Z4750 u78 78),(R u13 Z657 13),(R u13 Z657 13)⟩,⟨(R Z1391 u123 123),Z5804,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R Z2342 u111 111),Z6889,(R Z2342 u111 111),(R Z2342 u111 111)⟩,(R u64 Z3275 64)⟩,⟨⟨Z882,Z5007,Z882,Z882⟩,⟨Z1592,Z6122,Z1592,Z1592⟩,⟨(R Z2663 u123 123),Z7154,(R Z2663 u123 123),(R Z2663 u123 123)⟩,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3579,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z897,Z5021,Z897,Z897⟩,⟨Z1597,Z6150,Z1597,Z1597⟩,⟨Z2669,Z7190,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z208 65),Z3823,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1076,(R (R Z5347 u32 32) u96 96),Z1076,Z1076⟩,⟨(R u117 Z1911 117),Z6450,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2786 117),(R Z7649 u111 111),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z440,Z4278,Z440,Z440⟩,⟨(R Z1232 u96 96),(R (R Z5597 u32 32) u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u106 Z2166 106),Z6716,(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u13 Z662 13),(R Z4778 u78 78),(R u13 Z662 13),(R u13 Z662 13)⟩,⟨Z1398,Z5829,Z1398,Z1398⟩,⟨Z2348,Z6905,Z2348,Z2348⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3644,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z942,Z5056,Z942,Z942⟩,⟨Z1724,Z6214,Z1724,Z1724⟩,⟨Z2706,Z7261,Z2706,Z2706⟩⟩,⟨⟨(R Z275 u78 78),Z3877,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1117,Z5429,Z1117,Z1117⟩,⟨(R u104 Z1961 104),Z6502,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u117 Z2833 117),(R Z7751 u111 111),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z525,(R (R Z4424 u32 32) u96 96),Z525,Z525⟩,⟨(R u121 Z1279 121),(R (R Z5627 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2187 106),Z6757,(R u106 Z2187 106),(R u106 Z2187 106)⟩,Z3052⟩,⟨⟨(R u13 Z709 13),(R (R (R Z4835 u32 32) u78 78) u96 96),(R u13 Z709 13),(R u13 Z709 13)⟩,⟨Z1444,Z5962,Z1444,Z1444⟩,⟨Z2414,Z6952,Z2414,Z2414⟩,Z3384⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3726,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z980 4),Z5189,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1805,Z6334,Z1805,Z1805⟩,⟨(R u53 Z2736 53),(R Z7450 u111 111),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z328,(R (R (R Z4000 u32 32) u78 78) u96 96),Z328,Z328⟩,⟨Z1151,(R (R Z5509 u32 32) u96 96),Z1151,Z1151⟩,⟨Z2022,Z6552,Z2022,Z2022⟩,(R u104 Z2901 104)⟩,⟨⟨(R u4 Z557 4),(R (R Z4465 u32 32) u96 96),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1326,(R (R Z5649 u32 32) u96 96),Z1326,Z1326⟩,⟨(R (R Z2238 u111 111) u123 123),Z6814,(R (R Z2238 u111 111) u123 123),(R (R Z2238 u111 111) u123 123)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z739,(R Z4895 u78 78),Z739,Z739⟩,⟨Z1508,(R Z6018 u111 111),Z1508,Z1508⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7049,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3441⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3778,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u68 Z1016 68),(R (R Z5244 u32 32) u96 96),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1854 68),Z6394,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2754 53),Z7503,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z371 68),Z4190,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1181,Z5558,Z1181,Z1181⟩,⟨(R u112 (R u104 Z2076 104) 112),(R Z6618 u111 111),(R u112 (R u104 Z2076 104) 112),(R u112 (R u104 Z2076 104) 112)⟩,(R u121 Z2940 121)⟩,⟨⟨Z595,Z4674,Z595,Z595⟩,⟨Z1363,Z5729,Z1363,Z1363⟩,⟨Z2276,Z6852,Z2276,Z2276⟩,Z3211⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R Z4983 u32 32) u96 96),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1553,Z6074,Z1553,Z1553⟩,⟨Z2609,(R Z7115 u111 111),Z2609,Z2609⟩,Z3527⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3586,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z908,Z5028,Z908,Z908⟩,⟨(R Z1601 u96 96),Z6162,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2690,Z7198,Z2690,Z2690⟩⟩,⟨⟨Z228,Z3835,Z228,Z228⟩,⟨Z1090,(R (R Z5351 u32 32) u96 96),Z1090,Z1090⟩,⟨Z1919,Z6466,Z1919,Z1919⟩,⟨Z2805,(R Z7682 u111 111),Z2805,Z2805⟩⟩,⟨⟨(R Z462 u42 42),Z4310,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u57 Z1239 57),(R (R Z5603 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u106 Z2173 106),(R Z6728 u111 111),(R u106 Z2173 106),(R u106 Z2173 106)⟩,(R u121 Z2981 121)⟩,⟨⟨Z666,(R Z4794 u78 78),Z666,Z666⟩,⟨(R Z1419 u32 32),Z5854,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2368,Z6913,Z2368,Z2368⟩,Z3352⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3651,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z956,(R (R Z5102 u32 32) u96 96),Z956,Z956⟩,⟨(R u106 Z1749 106),(R Z6224 u111 111),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2713,(R Z7290 u111 111),Z2713,Z2713⟩⟩,⟨⟨Z281,Z3881,Z281,Z281⟩,⟨Z1125,(R (R Z5435 u32 32) u96 96),Z1125,Z1125⟩,⟨Z1975,Z6514,Z1975,Z1975⟩,⟨(R u117 Z2843 117),Z7778,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z535,(R (R Z4438 u32 32) u96 96),Z535,Z535⟩,⟨Z1300,(R (R Z5631 u32 32) u96 96),Z1300,Z1300⟩,⟨Z2196,Z6780,Z2196,Z2196⟩,Z3072⟩,⟨⟨Z713,(R Z4850 u78 78),Z713,Z713⟩,⟨Z1469,Z5978,Z1469,Z1469⟩,⟨Z2418,Z6980,Z2418,Z2418⟩,Z3412⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3732,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u4 Z987 4),Z5217,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1816,Z6342,Z1816,Z1816⟩,⟨(R u117 Z2740 117),Z7461,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z333,(R Z4031 u78 78),Z333,Z333⟩,⟨Z1158,(R (R Z5515 u32 32) u96 96),Z1158,Z1158⟩,⟨(R u104 Z2059 104),Z6562,(R u104 Z2059 104),(R u104 Z2059 104)⟩,(R u57 Z2917 57)⟩,⟨⟨(R u4 Z564 4),Z4502,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1336,Z5686,Z1336,Z1336⟩,⟨Z2242,(R Z6826 u111 111),Z2242,Z2242⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R (R Z754 u77 77) u111 111),(R (R Z4939 u32 32) u96 96),(R (R Z754 u77 77) u111 111),(R (R Z754 u77 77) u111 111)⟩,⟨Z1518,Z6034,Z1518,Z1518⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7072,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3469⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3784,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u53 Z1032 53),Z5266,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u104 (R u68 Z1862 68) 104),Z6412,(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,⟨(R u53 Z2758 53),Z7522,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u104 (R u68 Z378 68) 104),Z4206,(R u104 (R u68 Z378 68) 104),(R u104 (R u68 Z378 68) 104)⟩,⟨(R Z1207 u32 32),Z5572,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u57 Z2100 57),(R Z6642 u111 111),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u13 Z615 13),Z4720,(R u13 Z615 13),(R u13 Z615 13)⟩,⟨Z1372,Z5740,Z1372,Z1372⟩,⟨(R u112 (R u106 Z2281 106) 112),(R Z6866 u111 111),(R u112 (R u106 Z2281 106) 112),(R u112 (R u106 Z2281 106) 112)⟩,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨(R u65 Z840 65),(R (R Z4988 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1568,(R Z6090 u111 111),Z1568,Z1568⟩,⟨Z2623,Z7128,Z2623,Z2623⟩,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3594,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z915,Z5034,Z915,Z915⟩,⟨(R u1 Z1663 1),Z6184,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2694,(R Z7235 u111 111),Z2694,Z2694⟩⟩,⟨⟨Z249,Z3860,Z249,Z249⟩,⟨Z1100,Z5405,Z1100,Z1100⟩,⟨Z1933,Z6480,Z1933,Z1933⟩,⟨(R u53 Z2809 53),(R Z7694 u111 111),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z487 u78 78),Z4340,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u57 Z1248 57),(R (R Z5607 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u106 Z2178 106),Z6737,(R u106 Z2178 106),(R u106 Z2178 106)⟩,(R u57 Z3002 57)⟩,⟨⟨Z670,(R Z4825 u78 78),Z670,Z670⟩,⟨Z1424,Z5860,Z1424,Z1424⟩,⟨(R u112 Z2377 112),Z6935,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3359⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3677,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z966,(R (R Z5118 u32 32) u96 96),Z966,Z966⟩,⟨Z1782,Z6302,Z1782,Z1782⟩,⟨Z2717,Z7424,Z2717,Z2717⟩⟩,⟨⟨Z303,Z3885,Z303,Z303⟩,⟨Z1129,(R (R Z5442 u32 32) u96 96),Z1129,Z1129⟩,⟨(R Z1998 u40 40),(R Z6524 u111 111),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u117 Z2847 117),(R Z7827 u111 111),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z543,(R (R Z4450 u32 32) u96 96),Z543,Z543⟩,⟨Z1311,(R (R Z5641 u32 32) u96 96),Z1311,Z1311⟩,⟨Z2210,Z6788,Z2210,Z2210⟩,Z3098⟩,⟨⟨(R u13 Z718 13),(R Z4858 u78 78),(R u13 Z718 13),(R u13 Z718 13)⟩,⟨(R Z1496 u77 77),Z5990,(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨(R Z2424 u48 48),Z6997,(R Z2424 u48 48),(R Z2424 u48 48)⟩,Z3418⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3738,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u68 Z1002 68),Z5234,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1827 4),Z6362,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2744 117),Z7472,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4039 u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1169,(R (R Z5519 u32 32) u96 96),Z1169,Z1169⟩,⟨(R u112 (R u104 Z2065 104) 112),Z6582,(R u112 (R u104 Z2065 104) 112),(R u112 (R u104 Z2065 104) 112)⟩,(R u57 Z2926 57)⟩,⟨⟨(R u68 Z580 68),Z4598,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1340,Z5705,Z1340,Z1340⟩,⟨(R Z2266 u42 42),(R Z6836 u111 111),(R Z2266 u42 42),(R Z2266 u42 42)⟩,(R u64 Z3170 64)⟩,⟨⟨(R Z779 u32 32),(R (R Z4966 u32 32) u96 96),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1533,Z6046,Z1533,Z1533⟩,⟨Z2581,(R Z7079 u111 111),Z2581,Z2581⟩,Z3486⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3791,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u117 Z1056 117),Z5319,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u53 Z1874 53),Z6422,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2762 53),Z7576,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u13 (R u1 Z392 1) 13),Z4224,(R u13 (R u1 Z392 1) 13),(R u13 (R u1 Z392 1) 13)⟩,⟨Z1212,(R (R Z5587 u32 32) u96 96),Z1212,Z1212⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6678 u111 111),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u13 Z654 13),(R Z4737 u78 78),(R u13 Z654 13),(R u13 Z654 13)⟩,⟨Z1384,Z5793,Z1384,Z1384⟩,⟨(R u13 Z2299 13),Z6879,(R u13 Z2299 13),(R u13 Z2299 13)⟩,(R u64 Z3265 64)⟩,⟨⟨Z859,Z4999,Z859,Z859⟩,⟨(R Z1576 u32 32),Z6110,(R Z1576 u32 32),(R Z1576 u32 32)⟩,⟨Z2658,Z7135,Z2658,Z2658⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3620,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z935,Z5047,Z935,Z935⟩,⟨(R u65 Z1698 65),Z6194,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2701,Z7248,Z2701,Z2701⟩⟩,⟨⟨Z254,Z3873,Z254,Z254⟩,⟨Z1110,Z5411,Z1110,Z1110⟩,⟨(R Z1948 u40 40),Z6486,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u53 Z2819 53),Z7737,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z515,(R (R Z4370 u32 32) u96 96),Z515,Z515⟩,⟨(R u121 Z1271 121),(R (R Z5622 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u106 Z2183 106),(R Z6745 u111 111),(R u106 Z2183 106),(R u106 Z2183 106)⟩,(R u57 Z3012 57)⟩,⟨⟨Z705,(R (R (R Z4830 u32 32) u78 78) u96 96),Z705,Z705⟩,⟨Z1436,Z5869,Z1436,Z1436⟩,⟨(R u112 Z2388 112),(R Z6943 u111 111),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3376⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3684,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z970,(R (R Z5123 u32 32) u96 96),Z970,Z970⟩,⟨Z1790,Z6314,Z1790,Z1790⟩,⟨(R u53 Z2725 53),Z7440,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z316,(R Z3986 u78 78),Z316,Z316⟩,⟨Z1140,Z5494,Z1140,Z1140⟩,⟨(R u104 Z2009 104),Z6540,(R u104 Z2009 104),(R u104 Z2009 104)⟩,(R Z2882 u40 40)⟩,⟨⟨(R u4 Z548 4),(R (R Z4458 u32 32) u96 96),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1317,(R (R Z5645 u32 32) u96 96),Z1317,Z1317⟩,⟨Z2219,Z6794,Z2219,Z2219⟩,(R Z3102 u123 123)⟩,⟨⟨Z723,(R Z4882 u78 78),Z723,Z723⟩,⟨Z1500,Z6010,Z1500,Z1500⟩,⟨(R u112 (R u104 Z2495 104) 112),(R Z7028 u111 111),(R u112 (R u104 Z2495 104) 112),(R u112 (R u104 Z2495 104) 112)⟩,Z3425⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3757,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u68 Z1010 68),(R (R Z5239 u32 32) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1838 4),Z6382,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2750 117),(R Z7486 u111 111),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z361 68),Z4126,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1177,Z5540,Z1177,Z1177⟩,⟨(R u112 (R u104 Z2070 104) 112),Z6594,(R u112 (R u104 Z2070 104) 112),(R u112 (R u104 Z2070 104) 112)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u68 Z587 68),Z4626,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1349,Z5721,Z1349,Z1349⟩,⟨(R u106 Z2270 106),Z6844,(R u106 Z2270 106),(R u106 Z2270 106)⟩,(R Z3206 u128 128)⟩,⟨⟨(R (R Z783 u32 32) u48 48),Z4978,(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨(R Z1548 u96 96),Z6058,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2602,Z7103,Z2602,Z2602⟩,Z3500⟩⟩,⟨⟨⟨(R u13 (R u1 Z180 1) 13),Z3803,(R u13 (R u1 Z180 1) 13),(R u13 (R u1 Z180 1) 13)⟩,⟨(R u117 Z1064 117),(R (R Z5341 u32 32) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1903 117),Z6436,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2782 117),Z7601,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u65 Z422 65),Z4250,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1224,(R (R Z5593 u32 32) u96 96),Z1224,Z1224⟩,⟨(R u121 Z2126 121),(R Z6692 u111 111),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z2973 121)⟩,⟨⟨(R u13 Z658 13),(R (R (R Z4755 u32 32) u78 78) u96 96),(R u13 Z658 13),(R u13 Z658 13)⟩,⟨(R Z1393 u123 123),Z5813,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R (R Z2344 u77 77) u111 111),Z6890,(R (R Z2344 u77 77) u111 111),(R (R Z2344 u77 77) u111 111)⟩,Z3319⟩,⟨⟨Z885,Z5008,Z885,Z885⟩,⟨Z1593,Z6126,Z1593,Z1593⟩,⟨(R Z2665 u123 123),Z7163,(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3566⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26287 ok26287)
