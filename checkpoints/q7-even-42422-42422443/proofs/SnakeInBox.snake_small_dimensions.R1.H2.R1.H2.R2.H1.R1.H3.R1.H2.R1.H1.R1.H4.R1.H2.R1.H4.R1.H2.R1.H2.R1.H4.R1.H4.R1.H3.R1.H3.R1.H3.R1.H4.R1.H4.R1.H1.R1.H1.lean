import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1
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
private def s36341 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457359) (lf 1022438072430329888) (lf 90117)) (node (lf 88255274378863047984037892) (lf 126452897726540) (lf 8117261029244364079126) (lf 88255274378863047984037892)) (node (lf 100344827939109294114947140) (lf 963864884029112364) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1859787) (lf 15033417786) (lf 1859787) (lf 1859787))) (node (node (lf 1384593) (lf 3539325) (lf 1022435875822960708) (lf 1384593)) (node (lf 90673421238059478307602444) (lf 131956428808304) (lf 6936768493214165762080) (lf 90673421238059478307602444)) (node (lf 14698569923) (lf 8456159278) (lf 14698569923) (lf 14698569923)) (node (lf 2007267) (lf 8412697195586731589710) (lf 2007267) (lf 2007267))) (node (node (lf 1812127763) (lf 94563100622853) (lf 8117306059743079727116) (lf 1812127763)) (node (lf 103915996881045) (lf 1135001672419213340) (lf 8117504237917893689392) (lf 103915996881045)) (node (lf 16711885001) (lf 98964502691892) (lf 16711885001) (lf 16711885001)) (node (lf 2056411) (lf 1117012562812010586) (lf 2056411) (lf 2056411))) (node (node (lf 51129505521691) (lf 1080962875541815348) (lf 7674692289463813898254) (lf 51129505521691)) (node (lf 13624729795) (lf 1035941170838618140) (lf 13624729795) (lf 13624729795)) (node (lf 1013431976446263456) (lf 1117010363385823286) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3277089) (lf 846754801915494414) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1597575) (lf 3473755) (lf 1022413883576811558) (lf 1597575)) (node (lf 30239724216359) (lf 1026933971449659397) (lf 792716004769005590) (lf 30239724216359)) (node (lf 114912858300615) (lf 8855364991469339918380) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175177957) (lf 123159127375948) (lf 16175177957) (lf 16175177957))) (node (node (lf 13624270987) (lf 94560953008133) (lf 1022439175968505948) (lf 13624270987)) (node (lf 26941189349391) (lf 1117018059967332357) (lf 7305793446681575456800) (lf 26941189349391)) (node (lf 1098997070428668052) (lf 981897974504865838) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 8121131061) (lf 9298239990318203011150) (lf 8121131061) (lf 8121131061))) (node (node (lf 10182836931262867980292) (lf 1135001673023848492) (lf 8191201122429109239820) (lf 10182836931262867980292)) (node (lf 66524279119897) (lf 98959670804508) (lf 8117540273311982485564) (lf 66524279119897)) (node (lf 9224371956933029675210) (lf 9298122882434240004148) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8523849841) (lf 138553498517628) (lf 8523849841) (lf 8523849841))) (node (node (lf 51131384569869) (lf 125351036895237) (lf 6936669407425293664276) (lf 51131384569869)) (node (lf 98530627489893313900199942) (lf 1080983764853276700) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1099008066820260036) (lf 125352782102582) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3457325) (lf 846758100450377748) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1613957) (lf 3408231) (lf 1022431476434206768) (lf 1613957)) (node (lf 3288670245) (lf 1026938371710943318) (lf 6936714446720102334490) (lf 3288670245)) (node (lf 1712209) (lf 1026943871886327852) (lf 1712209) (lf 1712209)) (node (lf 7449731119) (lf 1117012562409111628) (lf 7449731119) (lf 7449731119))) (node (node (lf 43433863553039) (lf 117653515763717) (lf 6936642381429482881036) (lf 43433863553039)) (node (lf 16174686381) (lf 1135033558995271782) (lf 999887085186564128) (lf 16174686381)) (node (lf 122610110881991) (lf 125359358771246) (lf 122610110881991) (lf 122610110881991)) (node (lf 8121147495) (lf 8486529212276024311894) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214797335) (lf 15033475118) (lf 7969660050658608447502) (lf 2214797335)) (node (lf 94905178115550791936065562) (lf 117653515976732) (lf 990906274210873424) (lf 94905178115550791936065562)) (node (lf 1826911) (lf 9150611980239078457396) (lf 1826911) (lf 1826911)) (node (lf 3293449) (lf 9298276037806919712880) (lf 3293449) (lf 3293449))) (node (node (lf 1269903) (lf 119852807700485) (lf 6125057704176870785044) (lf 1269903)) (node (lf 5436416071) (lf 1117019159478976540) (lf 5436416071) (lf 5436416071)) (node (lf 66527500755045) (lf 131948912148538) (lf 66527500755045) (lf 66527500755045)) (node (lf 3424567) (lf 1022420479572934678) (lf 3424567) (lf 3424567)))) (node (node (node (lf 204817) (lf 3359091) (lf 891816086956720188) (lf 204817)) (node (lf 3959808043) (lf 1026940570868416602) (lf 8191345245313766752282) (lf 3959808043)) (node (lf 1080978823360086160) (lf 1116987274044571692) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 1085498367919390896) (lf 126452293746764) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 5436088337) (lf 136348368306204) (lf 8117261023746805940236) (lf 5436088337)) (node (lf 33538930286629) (lf 136348502573176) (lf 8191291207615796346916) (lf 33538930286629)) (node (lf 1549287205854838808) (lf 138546921832494) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 8120901689) (lf 1080987070501879898) (lf 8120901689) (lf 8120901689))) (node (node (lf 12416458905) (lf 98959939239941) (lf 7305631307199385174030) (lf 12416458905)) (node (lf 139100905971885) (lf 138546787074076) (lf 139100905971885) (lf 139100905971885)) (node (lf 14967038159) (lf 113254932774966) (lf 14967038159) (lf 14967038159)) (node (lf 3326229) (lf 1022424876948422668) (lf 3326229) (lf 3326229))) (node (node (lf 15100813465) (lf 138547525812282) (lf 7969822183543728963604) (lf 15100813465)) (node (lf 1663051) (lf 94566456082476) (lf 1663051) (lf 1663051)) (node (lf 909411) (lf 1080981565829988410) (lf 909411) (lf 909411)) (node (lf 3195205) (lf 1022425977399590938) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 155659) (lf 3260753) (lf 1022408385884373028) (lf 155659)) (node (lf 99517413499043) (lf 136348368306252) (lf 6789122477532624715798) (lf 99517413499043)) (node (lf 100344827939107644646129676) (lf 1035922479140782124) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9224444023323630321834) (lf 1080990361923141690) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1646761) (lf 3441023) (lf 1022431477910601798) (lf 1646761)) (node (lf 97318390243469) (lf 138553498501125) (lf 792721502327144480) (lf 97318390243469)) (node (lf 14564352149) (lf 15032860718) (lf 14564352149) (lf 14564352149)) (node (lf 2023651) (lf 981897976920883278) (lf 2023651) (lf 2023651))) (node (node (lf 14161191059) (lf 963864887183458348) (lf 6936768482219049484300) (lf 14161191059)) (node (lf 9002839869819446395028) (lf 3892690972) (lf 999895881279586352) (lf 9002839869819446395028)) (node (lf 9150593986187843141784) (lf 1116991671688069172) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 8389369917) (lf 1117018066946818148) (lf 8389369917) (lf 8389369917))) (node (node (lf 33537051025421) (lf 1135006071070359604) (lf 882783599270068238) (lf 33537051025421)) (node (lf 55530505150531) (lf 113258154016796) (lf 55530505150531) (lf 55530505150531)) (node (lf 811075) (lf 1080983764853276726) (lf 811075) (lf 811075)) (node (lf 3195173) (lf 1022431474152505358) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1335443) (lf 3162463) (lf 1022424878693253158) (lf 1335443)) (node (lf 88859811120682653817520134) (lf 1117005965339246597) (lf 8117414151631694954518) (lf 88859811120682653817520134)) (node (lf 114912858267791) (lf 1008923975818592300) (lf 114912858267791) (lf 114912858267791)) (node (lf 15906676909) (lf 113258154016844) (lf 15906676909) (lf 15906676909))) (node (node (lf 1155085) (lf 98964972404764) (lf 5903597691702104670220) (lf 1155085)) (node (lf 1450033) (lf 1135032459349426276) (lf 7674737335355692335136) (lf 1450033)) (node (lf 48934106587159) (lf 113258154016814) (lf 48934106587159) (lf 48934106587159)) (node (lf 16980582645) (lf 1135020364251758670) (lf 16980582645) (lf 16980582645))) (node (node (lf 810731505810817156) (lf 94566456066055) (lf 8191237151226128269324) (lf 810731505810817156)) (node (lf 11511308765289616048152) (lf 963869282075574300) (lf 7674737355146901635140) (lf 11511308765289616048152)) (node (lf 9224371956382669815962) (lf 8855419039062914973748) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3195139) (lf 9150666049822886068324) (lf 3195139) (lf 3195139))) (node (node (lf 10805797007) (lf 126452897726518) (lf 693635713455046676) (lf 10805797007)) (node (lf 98531217821735768159698950) (lf 125359358771228) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892455) (lf 1117024657037197366) (lf 1892455) (lf 1892455)) (node (lf 3457327) (lf 1022431474555158548) (lf 3457327) (lf 3457327)))) (node (node (node (lf 319495) (lf 3211625) (lf 124806381764656) (lf 319495)) (node (lf 7046832169) (lf 1080981567373705302) (lf 747682207518474266) (lf 7046832169)) (node (lf 12396576851988690042896) (lf 1135030262943416364) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1974385) (lf 126458870415436) (lf 1974385) (lf 1974385))) (node (node (lf 13892722831) (lf 119855827861532) (lf 8191020978444014092300) (lf 13892722831)) (node (lf 1080961228892078224) (lf 1135039056419192944) (lf 6789194542823244169252) (lf 1080961228892078224)) (node (lf 119311441649815) (lf 138553498501166) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523800663) (lf 8855473100950141190230) (lf 8523800663) (lf 8523800663))) (node (node (lf 3825410069) (lf 126452763508782) (lf 6493929531958414721038) (lf 3825410069)) (node (lf 33539064504349) (lf 131948911968284) (lf 33539064504349) (lf 33539064504349)) (node (lf 69825364418639) (lf 9298239976024551850036) (lf 69825364418639) (lf 69825364418639)) (node (lf 3260685) (lf 138001326563388) (lf 3260685) (lf 3260685))) (node (node (lf 14966513807) (lf 15033491514) (lf 8191093040436098662420) (lf 14966513807)) (node (lf 5973286981) (lf 1135039055815114780) (lf 5973286981) (lf 5973286981)) (node (lf 62129454243881) (lf 963883575726948410) (lf 62129454243881) (lf 62129454243881)) (node (lf 3227961) (lf 1022435872735952918) (lf 3227961) (lf 3227961)))) (node (node (node (lf 598041) (lf 3539315) (lf 972880880249536572) (lf 598041)) (node (lf 11611234443) (lf 1080983766396960858) (lf 6789140497428692369440) (lf 11611234443)) (node (lf 1728595) (lf 963869282075574318) (lf 1728595) (lf 1728595)) (node (lf 958563) (lf 1135043453861691468) (lf 958563) (lf 958563))) (node (node (lf 11879456911) (lf 138546786828295) (lf 6493974566855176880140) (lf 11879456911)) (node (lf 93091568025198314593337380) (lf 94561087356956) (lf 7674692302657953431590) (lf 93091568025198314593337380)) (node (lf 1549304248486395928) (lf 123157382348852) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 136905641107641) (lf 8486529214475047567450) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1269787) (lf 927840488210939956) (lf 720654012684435470) (lf 1269787)) (node (lf 1548449) (lf 119852807847964) (lf 1548449) (lf 1548449)) (node (lf 123710025212065) (lf 126450682921014) (lf 123710025212065) (lf 123710025212065)) (node (lf 3277079) (lf 1022438071088152588) (lf 3277079) (lf 3277079))) (node (node (lf 15100813465) (lf 113258623778892) (lf 8117414150532183326740) (lf 15100813465)) (node (lf 13893198019) (lf 8855247897879028072492) (lf 13893198019) (lf 13893198019)) (node (lf 811051) (lf 123159932780602) (lf 811051) (lf 811051)) (node (lf 3162439) (lf 1022439171539320858) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211609) (lf 1022420480512458788) (lf 77978150488493595035746308)) (node (lf 125905692598437) (lf 8456339461) (lf 720658410730946582) (lf 125905692598437)) (node (lf 44535523106831) (lf 94566456180780) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584194637) (lf 1117024657037197370) (lf 7584194637) (lf 7584194637))) (node (node (lf 1812045835) (lf 9060073477) (lf 124807858159686) (lf 1812045835)) (node (lf 130304812884133) (lf 15033475198) (lf 828750299346173984) (lf 130304812884133)) (node (lf 14832836757) (lf 8456192046) (lf 14832836757) (lf 14832836757)) (node (lf 2056371) (lf 1135030265225117774) (lf 2056371) (lf 2056371))) (node (node (lf 12013756563) (lf 123156845395975) (lf 6936804511016068513804) (lf 12013756563)) (node (lf 30239992635415) (lf 119852807602204) (lf 8117459206319666413624) (lf 30239992635415)) (node (lf 104576584825608357357961290) (lf 1008919578308886580) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1139548161054703836) (lf 1117019166458445926) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 33537319477269) (lf 5100716037) (lf 5682272796012252938260) (lf 33537319477269)) (node (lf 15369543875) (lf 1035945568885194780) (lf 15369543875) (lf 15369543875)) (node (lf 1859779) (lf 125359358771254) (lf 1859779) (lf 1859779)) (node (lf 3326245) (lf 124804100063246) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1089541) (lf 3514795) (lf 1022438072832983078) (lf 1089541)) (node (lf 1035920284480454790) (lf 1135020364721520718) (lf 6493974574551758274586) (lf 1035920284480454790)) (node (lf 131406606491847) (lf 9298122878036193493036) (lf 131406606491847) (lf 131406606491847)) (node (lf 8523751535) (lf 1080981565829988428) (lf 8523751535) (lf 8523751535))) (node (node (lf 81000833945388945089052676) (lf 9060139036) (lf 7969633027961332547596) (lf 81000833945388945089052676)) (node (lf 62125695672361) (lf 1080990361923141637) (lf 891800694129475616) (lf 62125695672361)) (node (lf 52232641470487) (lf 1117010363385823278) (lf 52232641470487) (lf 52232641470487)) (node (lf 16980549861) (lf 9298140915524447191126) (lf 16980549861) (lf 16980549861))) (node (node (lf 10256777027746147745798) (lf 8925954094) (lf 8191291194421656813580) (lf 10256777027746147745798)) (node (lf 136901614280873) (lf 1035926877187244060) (lf 936856481612562500) (lf 136901614280873)) (node (lf 68725718605853) (lf 1026943872423198772) (lf 68725718605853) (lf 68725718605853)) (node (lf 3416479) (lf 1117018060370149476) (lf 3416479) (lf 3416479))) (node (node (lf 1319063) (lf 138547391594550) (lf 6789122476433113088020) (lf 1319063)) (node (lf 127008023109831) (lf 138553498501148) (lf 127008023109831) (lf 127008023109831)) (node (lf 108203214782563297027211302) (lf 136347898544182) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3309873) (lf 124804502716436) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1368199) (lf 3342697) (lf 1022425979412856888) (lf 1368199)) (node (lf 12416524455) (lf 1135024762163740677) (lf 7969822186842263846938) (lf 12416524455)) (node (lf 132505178595529) (lf 9298185928430976794668) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129722695761) (lf 15033417804) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1140973581) (lf 125353386082332) (lf 6493929530858903093260) (lf 1140973581)) (node (lf 3959873587) (lf 131950321844336) (lf 8191147092427720228900) (lf 3959873587)) (node (lf 9076798002144061571270) (lf 125352782102574) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986667575) (lf 9150666042126304673878) (lf 7986667575) (lf 7986667575))) (node (node (lf 5973155865) (lf 136348368306222) (lf 5903651735997144842254) (lf 5973155865)) (node (lf 68723570860061) (lf 5100748828) (lf 68723570860061) (lf 68723570860061)) (node (lf 123710025195727) (lf 1135006070600597556) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244303) (lf 1022401787203895308) (lf 3244303) (lf 3244303))) (node (node (lf 1318945) (lf 126452897726522) (lf 8117315071340380995604) (lf 1318945)) (node (lf 7047159881) (lf 138546921832476) (lf 7047159881) (lf 7047159881)) (node (lf 108807456308923179341512744) (lf 1080977167783411770) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3391803) (lf 1022405086678351898) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1253511) (lf 3187075) (lf 990895280369664060) (lf 1253511)) (node (lf 26941055082509) (lf 1135026961925505114) (lf 738678306798600224) (lf 26941055082509)) (node (lf 6107586627) (lf 1080962874132037678) (lf 6107586627) (lf 6107586627)) (node (lf 974931) (lf 1008923978100293710) (lf 974931) (lf 974931))) (node (node (lf 14026940557) (lf 9060728860) (lf 7969714092754625363980) (lf 14026940557)) (node (lf 93091568025198314593222676) (lf 94563100622876) (lf 828759095439196208) (lf 93091568025198314593222676)) (node (lf 14564384921) (lf 98961147248692) (lf 14564384921) (lf 14564384921)) (node (lf 1121531563521802424) (lf 1026940570264436826) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10404368996933625331722) (lf 981883683739484212) (lf 7969732108252646506510) (lf 10404368996933625331722)) (node (lf 12685090993) (lf 131948912148508) (lf 12685090993) (lf 12685090993)) (node (lf 123709890961617) (lf 123159127375926) (lf 123709890961617) (lf 123709890961617)) (node (lf 3277083) (lf 1022398488803180558) (lf 3277083) (lf 3277083))) (node (node (lf 12013838499) (lf 119852807847943) (lf 8191246162823429537812) (lf 12013838499)) (node (lf 14698504331) (lf 963864884029079596) (lf 14698504331) (lf 14698504331)) (node (lf 1941731) (lf 1117012562409111610) (lf 1941731) (lf 1941731)) (node (lf 3293511) (lf 1022413883174158368) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1597573) (lf 3342681) (lf 1022435873675477028) (lf 1597573)) (node (lf 8412526037914533249156) (lf 963883579015348302) (lf 7969741119849947774998) (lf 8412526037914533249156)) (node (lf 52232104501263) (lf 94566456328236) (lf 52232104501263) (lf 52232104501263)) (node (lf 7315693613) (lf 136347898544186) (lf 7315693613) (lf 7315693613))) (node (node (lf 11476770955) (lf 117656804573189) (lf 124808529248336) (lf 11476770955)) (node (lf 8707655931444491223180) (lf 1080989262411497477) (lf 7969840204539308245024) (lf 8707655931444491223180)) (node (lf 14832672917) (lf 136347495530542) (lf 14832672917) (lf 14832672917)) (node (lf 9224480056518695862450) (lf 9150621001731984375886) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 29139004497941) (lf 1035922481355735084) (lf 7305757406889440149516) (lf 29139004497941)) (node (lf 1515577) (lf 131948911902748) (lf 8191246184813662093372) (lf 1515577)) (node (lf 104576584825607806998102042) (lf 8043744285419708792884) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 9335178535360133824700) (lf 1135039062526099568) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 51131384602653) (lf 117653515976709) (lf 5903651739295679725588) (lf 51131384602653)) (node (lf 47834058006599) (lf 117656200593436) (lf 47834058006599) (lf 47834058006599)) (node (lf 107598678076773038304280644) (lf 15033417782) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3260711) (lf 1022407285298987028) (lf 3260711) (lf 3260711)))) (node (node (node (lf 565253) (lf 3457381) (lf 846773493613166640) (lf 565253)) (node (lf 2751782949) (lf 113258758389838) (lf 7969714100451206758426) (lf 2751782949)) (node (lf 8781587041621250719886) (lf 8855419034664868462636) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7449927759) (lf 123159932780620) (lf 7449927759) (lf 7449927759))) (node (node (lf 79174300680324) (lf 5100503045) (lf 5903624713299868942348) (lf 79174300680324)) (node (lf 11216124826914660876304) (lf 1117019160351539302) (lf 936836690403262496) (lf 11216124826914660876304)) (node (lf 103367511432038389123694614) (lf 1080983764853276718) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16443547829) (lf 1080987070233444438) (lf 16443547829) (lf 16443547829))) (node (node (lf 14429642899) (lf 117653515911173) (lf 999876090070286348) (lf 14429642899)) (node (lf 1116994424494424216) (lf 98964502642716) (lf 990900776652734534) (lf 1116994424494424216)) (node (lf 139103322218715) (lf 1135030263480287284) (lf 139103322218715) (lf 139103322218715)) (node (lf 3178761) (lf 1080990362862747750) (lf 3178761) (lf 3178761))) (node (node (lf 1826977) (lf 9060728886) (lf 7969714097152671875092) (lf 1826977)) (node (lf 8486466157489772093574) (lf 1117018059967332380) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1071983720075411622) (lf 119852807847994) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3473717) (lf 1022408384944848918) (lf 3473717) (lf 3473717)))) (node (node (node (lf 139269) (lf 3457387) (lf 1022439173552586808) (lf 139269)) (node (lf 828759099802173604) (lf 117656670683222) (lf 846761399320805402) (lf 828759099802173604)) (node (lf 132506252353737) (lf 9150666019036560490540) (lf 132506252353737) (lf 132506252353737)) (node (lf 7583965233) (lf 1135032458745249868) (lf 7583965233) (lf 7583965233))) (node (node (lf 2214731789) (lf 131950321729564) (lf 6493947545257412608012) (lf 2214731789)) (node (lf 1482805) (lf 1135043453861691399) (lf 8191183121224739258404) (lf 1482805)) (node (lf 9076798002144061472918) (lf 1135039055815114798) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2039929) (lf 1117010363788755030) (lf 2039929) (lf 2039929))) (node (node (lf 14563877015) (lf 138547525812270) (lf 6051252710184853962766) (lf 14563877015)) (node (lf 68723570745373) (lf 15032860700) (lf 68723570745373) (lf 68723570745373)) (node (lf 15101321423) (lf 15032860726) (lf 15101321423) (lf 15101321423)) (node (lf 3178773) (lf 1022413881831981068) (lf 3178773) (lf 3178773))) (node (node (lf 158331889221648) (lf 136347495383045) (lf 7969786154746709934100) (lf 158331889221648)) (node (lf 14027399365) (lf 123156845412396) (lf 14027399365) (lf 14027399365)) (node (lf 893027) (lf 981902372551442490) (lf 893027) (lf 893027)) (node (lf 3522875) (lf 1022418280818081818) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1253509) (lf 3416479) (lf 103361073143868) (lf 1253509)) (node (lf 90673421238059478307651620) (lf 125359359041636) (lf 7969741125347505913888) (lf 90673421238059478307651620)) (node (lf 1728659) (lf 113254932594734) (lf 1728659) (lf 1728659)) (node (lf 679987) (lf 9150548944137946316878) (lf 679987) (lf 679987))) (node (node (lf 7674638256168252850316) (lf 94561624227845) (lf 6125057699778824273932) (lf 7674638256168252850316)) (node (lf 99517816152213) (lf 1026915279751708700) (lf 7305793455477668479024) (lf 99517816152213)) (node (lf 136903762043081) (lf 1035926877187293236) (lf 136903762043081) (lf 136903762043081)) (node (lf 1040507) (lf 9150666044325327929434) (lf 1040507) (lf 1040507))) (node (node (lf 119857170497674) (lf 1026919680013271092) (lf 7231916388498450808846) (lf 119857170497674)) (node (lf 103366442483872) (lf 963883575726948380) (lf 103366442483872) (lf 103366442483872)) (node (lf 1013431976714764496) (lf 113258154016822) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3490077) (lf 1022407284896333838) (lf 3490077) (lf 3490077))) (node (node (lf 1351717) (lf 125353251864652) (lf 8191345242015231868948) (lf 1351717)) (node (lf 51132727140421) (lf 1116987273641377836) (lf 51132727140421) (lf 51132727140421)) (node (lf 1958115) (lf 126458870415418) (lf 1958115) (lf 1958115)) (node (lf 3457357) (lf 1022424878290599968) (lf 3457357) (lf 3457357)))))) (node (node (node (node (node (lf 155653) (lf 3490127) (lf 1130524463487221792) (lf 155653)) (node (lf 88255274414891845003001860) (lf 131948912148485) (lf 693636812966674454) (lf 88255274414891845003001860)) (node (lf 100344237589254090412032012) (lf 981879282807029804) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1859755) (lf 1035953265466703930) (lf 1859755) (lf 1859755))) (node (node (lf 1646737) (lf 3359103) (lf 1022438074846249028) (lf 1646737)) (node (lf 97318390292621) (lf 131956428824688) (lf 7674638256163890004000) (lf 97318390292621)) (node (lf 14698569875) (lf 113254932627502) (lf 14698569875) (lf 14698569875)) (node (lf 2007251) (lf 8855419053356566134862) (lf 2007251) (lf 2007251))) (node (node (lf 10134659219) (lf 94566926090284) (lf 8191093036038052151308) (lf 10134659219)) (node (lf 6936804533563976614036) (lf 94566456066076) (lf 8191291214212866113584) (lf 6936804533563976614036)) (node (lf 16711884953) (lf 981883680853688372) (lf 16711884953) (lf 16711884953)) (node (lf 2072701) (lf 1135026961321525338) (lf 2072701) (lf 2072701))) (node (node (lf 15944730714125) (lf 1116991671687872517) (lf 8117414147233648443406) (lf 15944730714125)) (node (lf 14161600707) (lf 1080977167783411740) (lf 14161600707) (lf 14161600707)) (node (lf 1013430876934635680) (lf 1135024762163740726) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3293473) (lf 1022420479036063758) (lf 3293473) (lf 3293473)))) (node (node (node (lf 1204363) (lf 3490139) (lf 1022418281623388198) (lf 1204363)) (node (lf 56628540203047) (lf 1026933973664432206) (lf 7674674279463350894614) (lf 56628540203047)) (node (lf 114912858300559) (lf 9150512896649229615148) (lf 114912858300559) (lf 114912858300559)) (node (lf 16980517101) (lf 1080977167783411788) (lf 16980517101) (lf 16980517101))) (node (node (lf 11476885643) (lf 94566925828124) (lf 124809334554716) (lf 11476885643)) (node (lf 26941189316623) (lf 1117018060839911524) (lf 7969876233336327274528) (lf 26941189316623)) (node (lf 1098999269451923604) (lf 123159127375918) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 8389566565) (lf 1080977168723214414) (lf 8389566565) (lf 8389566565))) (node (node (lf 10182836931263069331460) (lf 1135001672419213319) (lf 846753702739410956) (lf 10182836931263069331460)) (node (lf 11511025036863824265240) (lf 98959939239964) (lf 8191345264005464424508) (lf 11511025036863824265240)) (node (lf 9224371956933029675162) (lf 963869284760207412) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8523817073) (lf 9150621013826612281444) (lf 8523817073) (lf 8523817073))) (node (node (lf 85837127663781805736280076) (lf 125353251864630) (lf 7674539170375017906196) (lf 85837127663781805736280076)) (node (lf 98531217785703672605851654) (lf 1117012562409111580) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1099008066820260004) (lf 1117019159478976566) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3506477) (lf 1022420479438716948) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1105927) (lf 3424615) (lf 1022435874480783408) (lf 1105927)) (node (lf 3825541157) (lf 1035945571099918422) (lf 6494001596149522546714) (lf 3825541157)) (node (lf 62127843434573) (lf 1035951071141085228) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175194343) (lf 1135026961187029068) (lf 16175194343) (lf 16175194343))) (node (node (lf 9961448974183116652550) (lf 117656804573212) (lf 7231790286609372577804) (lf 9961448974183116652550)) (node (lf 132503030833297) (lf 126452293746693) (lf 6936723459416915230756) (lf 132503030833297)) (node (lf 135804653084887) (lf 126458870415406) (lf 135804653084887) (lf 135804653084887)) (node (lf 8121147479) (lf 8855464093750886432854) (lf 8121147479) (lf 8121147479))) (node (node (lf 3825410071) (lf 15033491502) (lf 8117234003248553295886) (lf 3825410071)) (node (lf 11585104749883086422042) (lf 119852807667740) (lf 999913473465630800) (lf 11585104749883086422042)) (node (lf 52232909938767) (lf 1026919679543509044) (lf 52232909938767) (lf 52232909938767)) (node (lf 3326217) (lf 1117024657439916144) (lf 3326217) (lf 3326217))) (node (node (lf 14966546575) (lf 119855693643834) (lf 6493992585651732906004) (lf 14966546575)) (node (lf 5973286983) (lf 1135033558256893980) (lf 5973286983) (lf 5973286983)) (node (lf 57731273498697) (lf 136347495530554) (lf 57731273498697) (lf 57731273498697)) (node (lf 3522871) (lf 1022424877619511318) (lf 3522871) (lf 3522871)))) (node (node (node (lf 335889) (lf 3391859) (lf 1022425979681292348) (lf 335889)) (node (lf 3959775267) (lf 1035947767908483077) (lf 990876587396923418) (lf 3959775267)) (node (lf 1080987069898670224) (lf 1135001672554086444) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 132507124760752) (lf 1117024657037197388) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 5436219409) (lf 136348502523932) (lf 8191048000041778364428) (lf 5436219409)) (node (lf 33538930286613) (lf 138546921832453) (lf 6789194543922755797030) (lf 33538930286613)) (node (lf 1549304248486510616) (lf 98959939256372) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 66527500640313) (lf 1117015867520909402) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14563942553) (lf 98964972453940) (lf 7674566188674247294990) (lf 14563942553)) (node (lf 138551150149804) (lf 8456192028) (lf 138551150149804) (lf 138551150149804)) (node (lf 1008928926708973774) (lf 117653516156982) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3162391) (lf 1022425976460066828) (lf 3162391) (lf 3162391))) (node (node (lf 1319057) (lf 8926511162) (lf 8117396136133673811988) (lf 1319057)) (node (lf 5302231115) (lf 810742494819418156) (lf 5302231115) (lf 5302231115)) (node (lf 909387) (lf 1117010363385823290) (lf 909387) (lf 909387)) (node (lf 3227973) (lf 1022431474957811738) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 286731) (lf 3342673) (lf 1022413883442593828) (lf 286731)) (node (lf 125905692565667) (lf 136348502523980) (lf 7674566193072293806102) (lf 125905692565667)) (node (lf 100344827939109294114897932) (lf 1080958476085575724) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1941613) (lf 1117019159478976570) (lf 1941613) (lf 1941613))) (node (node (lf 7379454317793767374980) (lf 3473791) (lf 1022435875957178438) (lf 7379454317793767374980)) (node (lf 103915728511117) (lf 138553498574972) (lf 6936804522011184791584) (lf 103915728511117)) (node (lf 14832787653) (lf 131948912001070) (lf 14832787653) (lf 14832787653)) (node (lf 2023635) (lf 1026943874168029262) (lf 2023635) (lf 2023635))) (node (node (lf 10403111059) (lf 981879282806915077) (lf 7674638245168773726220) (lf 10403111059)) (node (lf 9002857884217955877012) (lf 5100650524) (lf 7674692312553558081592) (lf 9002857884217955877012)) (node (lf 1794139) (lf 1135006070465986612) (lf 1794139) (lf 1794139)) (node (lf 114852565098911132447113276) (lf 1135032465456332900) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 51129237069837) (lf 98964502642693) (lf 891790798524825614) (lf 51129237069837)) (node (lf 55530505183301) (lf 981902372551442460) (lf 55530505183301) (lf 55530505183301)) (node (lf 811043) (lf 1117012562409111606) (lf 811043) (lf 811043)) (node (lf 3227941) (lf 1022435872199081998) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597587) (lf 3277151) (lf 1022425978204897318) (lf 1597587)) (node (lf 88859811120685952419553286) (lf 1117005966212005966) (lf 936831192845123606) (lf 88859811120685952419553286)) (node (lf 122609573945487) (lf 8412679162496524402732) (lf 122609573945487) (lf 122609573945487)) (node (lf 16980484269) (lf 981902372551442508) (lf 16980484269) (lf 16980484269))) (node (node (lf 42333143965709) (lf 98959536390151) (lf 6051171644292049518604) (lf 42333143965709)) (node (lf 26941189365801) (lf 125352782102533) (lf 7969885240535582031904) (lf 26941189365801)) (node (lf 52232775721031) (lf 981902372551442478) (lf 52232775721031) (lf 52232775721031)) (node (lf 16712114405) (lf 1008926177660452950) (lf 16712114405) (lf 16712114405))) (node (node (lf 1237015) (lf 98964972404782) (lf 882782499758440460) (lf 1237015)) (node (lf 12416622761) (lf 981883680853491740) (lf 891820485338775620) (lf 12416622761)) (node (lf 1810525) (lf 9150566944242804670516) (lf 1810525) (lf 1810525)) (node (lf 3260675) (lf 9298240002412830916708) (lf 3260675) (lf 3260675))) (node (node (lf 1319067) (lf 131948911968261) (lf 6051252713483388846100) (lf 1319067)) (node (lf 118211393167559) (lf 126458870415388) (lf 118211393167559) (lf 118211393167559)) (node (lf 57731273252903) (lf 1135039055815114806) (lf 57731273252903) (lf 57731273252903)) (node (lf 3178801) (lf 1022435872601735188) (lf 3178801) (lf 3178801)))) (node (node (node (lf 581639) (lf 3228009) (lf 846777891659677752) (lf 581639)) (node (lf 7046897705) (lf 1117010363385823237) (lf 7674638252865355120666) (lf 7046897705)) (node (lf 12396716465226540187664) (lf 123156846067756) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 62129856913457) (lf 131956428636236) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 13892706443) (lf 15032614917) (lf 666609717644263436) (lf 13892706443)) (node (lf 1466419) (lf 1135039055815114759) (lf 7231916400593078714404) (lf 1466419)) (node (lf 135804250415255) (lf 15033417774) (lf 135804250415255) (lf 135804250415255)) (node (lf 8523800631) (lf 9150621006130030886998) (lf 8523800631) (lf 8523800631))) (node (node (lf 5972893717) (lf 131948911902725) (lf 6936651389728249266190) (lf 5972893717)) (node (lf 68723570860085) (lf 136347495350300) (lf 68723570860085) (lf 68723570860085)) (node (lf 1576312102422495310) (lf 1080962875072053300) (lf 1576312102422495310) (lf 1576312102422495310)) (node (lf 3326221) (lf 1022395190134030348) (lf 3326221) (lf 3326221))) (node (node (lf 1826967) (lf 125351036928005) (lf 6494001592850987663380) (lf 1826967)) (node (lf 7047028805) (lf 131949851967516) (lf 7047028805) (lf 7047028805)) (node (lf 66528037642341) (lf 981897974504865850) (lf 66528037642341) (lf 66528037642341)) (node (lf 3277113) (lf 1022438071759241238) (lf 3277113) (lf 3277113)))) (node (node (node (lf 79791760605869320014184452) (lf 3252619) (lf 1022435875286089788) (lf 79791760605869320014184452)) (node (lf 94569476931722) (lf 1117012562409111557) (lf 6936714450018637217824) (lf 94569476931722)) (node (lf 6107619411) (lf 981883680853491758) (lf 6107619411) (lf 6107619411)) (node (lf 958547) (lf 136347898544204) (lf 958547) (lf 958547))) (node (node (lf 14026940559) (lf 138547525812252) (lf 6789122472035066576908) (lf 14026940559)) (node (lf 93091568025198314593337364) (lf 810742494416699420) (lf 8117414160427787976742) (lf 93091568025198314593337364)) (node (lf 15101272279) (lf 1080962874132054068) (lf 15101272279) (lf 15101272279)) (node (lf 136905708437720) (lf 8855464095949909688410) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 50031738724379) (lf 963869282075574277) (lf 6125057700878335901710) (lf 50031738724379)) (node (lf 1515697) (lf 15033008156) (lf 1515697) (lf 1515697)) (node (lf 123710025179345) (lf 138546787221558) (lf 123710025179345) (lf 123710025179345)) (node (lf 3293463) (lf 1022439170599796748) (lf 3293463) (lf 3293463))) (node (node (lf 15100813457) (lf 113258757996620) (lf 8191201126827155750932) (lf 15100813457)) (node (lf 14698537163) (lf 9150395803058917769260) (lf 14698537163) (lf 14698537163)) (node (lf 614443) (lf 1026940568519524410) (lf 614443) (lf 614443)) (node (lf 3211591) (lf 124804905369626) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1138821) (lf 3227993) (lf 1022424878559035428) (lf 1138821)) (node (lf 125906229502117) (lf 8926511180) (lf 6125057705276382412822) (lf 125906229502117)) (node (lf 61029271347279) (lf 123156845658156) (lf 61029271347279) (lf 61029271347279)) (node (lf 7584194605) (lf 1135039055815114810) (lf 7584194605) (lf 7584194605))) (node (node (lf 1812062219) (lf 9060139013) (lf 1022435876628267088) (lf 1812062219)) (node (lf 130304812884109) (lf 15033491582) (lf 7231970441589584003104) (lf 130304812884109)) (node (lf 14564237461) (lf 113254932774958) (lf 14564237461) (lf 14564237461)) (node (lf 1859795) (lf 123159127769166) (lf 1859795) (lf 1859795))) (node (node (lf 14161240211) (lf 1026915279751708677) (lf 7231952416195958210572) (lf 14161240211)) (node (lf 11437512781245968695334) (lf 15032762396) (lf 8191345261806441168952) (lf 11437512781245968695334)) (node (lf 104576584825608357357961242) (lf 9150512901047276126260) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1139548161054703804) (lf 1135033564967960678) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 51129505521685) (lf 8926101558) (lf 5903633724897170210836) (lf 51129505521685)) (node (lf 15369576645) (lf 1080981565829988380) (lf 15369576645) (lf 15369576645)) (node (lf 1859747) (lf 131956428636214) (lf 1859747) (lf 1859747)) (node (lf 3162407) (lf 1022401787740766228) (lf 3162407) (lf 3162407)))) (node (node (node (lf 106501) (lf 3375461) (lf 1022439172344627238) (lf 106501)) (node (lf 126455112851590) (lf 1135020364855738446) (lf 6789122479731647971354) (lf 126455112851590)) (node (lf 122609439662223) (lf 963864886713696300) (lf 122609439662223) (lf 122609439662223)) (node (lf 7584211023) (lf 1117010363385823308) (lf 7584211023) (lf 7584211023))) (node (node (lf 81000834017446539126980612) (lf 3892543493) (lf 8117206980551277395980) (lf 81000834017446539126980612)) (node (lf 11215841098488869093392) (lf 1080990363332509798) (lf 7969930276531855818784) (lf 11215841098488869093392)) (node (lf 47834326425623) (lf 1135024762163740718) (lf 47834326425623) (lf 47834326425623)) (node (lf 2072821) (lf 981902374967394390) (lf 2072821) (lf 2072821))) (node (node (lf 84023517546404981246148614) (lf 5100650501) (lf 936825695286984716) (lf 84023517546404981246148614)) (node (lf 136901614280857) (lf 1080962874132037660) (lf 972885278631592004) (lf 136901614280857)) (node (lf 68725718491165) (lf 1035951071677956148) (lf 68725718491165) (lf 68725718491165)) (node (lf 3482023) (lf 1135032458879664228) (lf 3482023) (lf 3482023))) (node (node (lf 14966595735) (lf 138547525812278) (lf 6936696429023057936404) (lf 14966595735)) (node (lf 7896134315035445444742) (lf 15033417756) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 131407143297191) (lf 138546921832502) (lf 131407143297191) (lf 131407143297191)) (node (lf 3375413) (lf 1022401787874983958) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1630343) (lf 3359083) (lf 1022431476971077688) (lf 1630343)) (node (lf 11879653541) (lf 1135024762768031830) (lf 8117396139432208695322) (lf 11879653541)) (node (lf 132506252353743) (lf 1026915281496997932) (lf 132506252353743) (lf 132506252353743)) (node (lf 7584161873) (lf 1035953265466703948) (lf 7584161873) (lf 7584161873))) (node (node (lf 2214731791) (lf 126450682527749) (lf 8117243009348296425484) (lf 2214731791)) (node (lf 12148170915) (lf 131949851967495) (lf 792723701350400036) (lf 12148170915)) (node (lf 8191327264458147414166) (lf 1117019159478976558) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712130791) (lf 9298239994716249522262) (lf 16712130791) (lf 16712130791))) (node (node (lf 10268893333) (lf 136348502523950) (lf 6125012664882062114830) (lf 10268893333)) (node (lf 33538661785629) (lf 113254932627484) (lf 33538661785629) (lf 33538661785629)) (node (lf 15101321435) (lf 5100748854) (lf 15101321435) (lf 15101321435)) (node (lf 3260687) (lf 1022405085738827788) (lf 3260687) (lf 3260687))) (node (node (lf 1297054836503805968) (lf 131948912001029) (lf 6789194534027151147028) (lf 1297054836503805968)) (node (lf 13490512069) (lf 810742494416715820) (lf 13490512069) (lf 13490512069)) (node (lf 108807751456828358694338600) (lf 1117005965339246650) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3440955) (lf 1022407285701640218) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1384583) (lf 3219847) (lf 1130524465366270012) (lf 1384583)) (node (lf 33538393350157) (lf 119855223881733) (lf 6789149504627947126816) (lf 33538393350157)) (node (lf 6107586579) (lf 1116991671687872558) (lf 6107586579) (lf 6107586579)) (node (lf 974899) (lf 8412679181188222074958) (lf 974899) (lf 974899))) (node (node (lf 11879587985) (lf 94566925844524) (lf 8117288045344570212364) (lf 11879587985)) (node (lf 101716973740181) (lf 963864884028997660) (lf 7674692308155511570480) (lf 101716973740181)) (node (lf 123709622509769) (lf 963869282075623476) (lf 123709622509769) (lf 123709622509769)) (node (lf 136905708208312) (lf 8855473103149164445786) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 10404369013426299748362) (lf 123157382332421) (lf 8191093037137563779086) (lf 10404369013426299748362)) (node (lf 12685090977) (lf 136347495530524) (lf 12685090977) (lf 12685090977)) (node (lf 123709890961569) (lf 1080977167783411766) (lf 123709890961569) (lf 123709890961569)) (node (lf 3375389) (lf 1022399588314824718) (lf 3375389) (lf 3375389))) (node (node (lf 11476983971) (lf 15033008133) (lf 8117504222524730900500) (lf 11476983971)) (node (lf 51132458688581) (lf 981879282806997036) (lf 51132458688581) (lf 51132458688581)) (node (lf 2056429) (lf 1135026961187029050) (lf 2056429) (lf 2056429)) (node (lf 3342663) (lf 1022418281220735008) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1138823) (lf 3359067) (lf 1022438072698765348) (lf 1138823)) (node (lf 8412526040113556504708) (lf 981897974504865797) (lf 747680008495218710) (lf 8412526040113556504708)) (node (lf 100949364644900102929465414) (lf 7896134299634698403884) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8389501005) (lf 138546921832506) (lf 8389501005) (lf 8389501005))) (node (node (lf 13624254603) (lf 125353386082309) (lf 1022438076188426328) (lf 13624254603)) (node (lf 8707709976289488486540) (lf 1080989263820882020) (lf 8117414157129253093408) (lf 8707709976289488486540)) (node (lf 1098999269854691524) (lf 138546787221550) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 2007157) (lf 9298194954321929224270) (lf 2007157) (lf 2007157))) (node (node (lf 83417800140907063963435012) (lf 1080958477495304236) (lf 7674692288364302270476) (lf 83417800140907063963435012)) (node (lf 31339772813353) (lf 136347495284764) (lf 7969930291925018607676) (lf 31339772813353)) (node (lf 122610379350171) (lf 1008923976355463220) (lf 122610379350171) (lf 122610379350171)) (node (lf 8523735135) (lf 131956428750960) (lf 8523735135) (lf 8523735135))) (node (node (lf 33537050976269) (lf 119852807667717) (lf 6125012668180596998164) (lf 33537050976269)) (node (lf 56630151028807) (lf 123159932780572) (lf 56630151028807) (lf 56630151028807)) (node (lf 107598678076773038304280612) (lf 1035953265466703926) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3309863) (lf 1022408384810631188) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1155205) (lf 3506533) (lf 1022420481317765168) (lf 1155205)) (node (lf 3288670247) (lf 981902372551442437) (lf 8117288053041151606810) (lf 3288670247)) (node (lf 8781650092566125297806) (lf 9150566939844758159404) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7449927727) (lf 1026940568519524428) (lf 7449927727) (lf 7449927727))) (node (node (lf 94567463469188) (lf 9060319260) (lf 6124985642184786214924) (lf 94567463469188)) (node (lf 11879686313) (lf 1117019159478976519) (lf 8117540257918819696672) (lf 11879686313)) (node (lf 122610110882003) (lf 1117012562409111598) (lf 122610110882003) (lf 122610110882003)) (node (lf 2007221) (lf 1117015867252473942) (lf 2007221) (lf 2007221))) (node (node (lf 963853893275631750) (lf 117656670355502) (lf 5903624714399380570126) (lf 963853893275631750)) (node (lf 11585104750433446281258) (lf 3892756508) (lf 999907975907491910) (lf 11585104750433446281258)) (node (lf 16980353243) (lf 123157382938676) (lf 16980353243) (lf 16980353243)) (node (lf 3211529) (lf 9298276032309361573990) (lf 3211529) (lf 3211529))) (node (node (lf 10403111055) (lf 5100748805) (lf 8117288049742616723476) (lf 10403111055)) (node (lf 8486466157489704943750) (lf 1135032458745249820) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1108012517094375590) (lf 15033008186) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3522869) (lf 1022413882503069718) (lf 3522869) (lf 3522869)))) (node (node (node (lf 204805) (lf 3539307) (lf 124806918635576) (lf 204805)) (node (lf 1400875) (lf 123159932780549) (lf 8191246166121964421146) (lf 1400875)) (node (lf 132506252353681) (lf 9298239971626505338924) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507124990160) (lf 125352782102604) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 3288473613) (lf 131948911755271) (lf 6789095450437302304780) (lf 3288473613)) (node (lf 33538661834789) (lf 1135043454599921784) (lf 828752498369429540) (lf 33538661834789)) (node (lf 9076798001593970114710) (lf 131949851967534) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121131065) (lf 1135024762298269782) (lf 8121131065) (lf 8121131065))) (node (node (lf 10805780629) (lf 8926511150) (lf 6125039686479826386958) (lf 10805780629)) (node (lf 12685058221) (lf 126450682773532) (lf 12685058221) (lf 12685058221)) (node (lf 122610245099727) (lf 131948912001078) (lf 122610245099727) (lf 122610245099727)) (node (lf 3195157) (lf 1022418279878557708) (lf 3195157) (lf 3195157))) (node (node (lf 158331889188880) (lf 136348368306234) (lf 8117360107336654782484) (lf 158331889188880)) (node (lf 14564270277) (lf 1026915279751725100) (lf 14564270277) (lf 14564270277)) (node (lf 1007725) (lf 123159664312378) (lf 1007725) (lf 1007725)) (node (lf 3350935) (lf 846761398985261082) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1384581) (lf 3441021) (lf 124807187071036) (lf 1384581)) (node (lf 90673421184014633310388236) (lf 125359359058020) (lf 8117315077937450762272) (lf 90673421184014633310388236)) (node (lf 14698602707) (lf 15032827950) (lf 14698602707) (lf 14698602707)) (node (lf 111830139851395718072385586) (lf 9298122896727891165262) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1204243) (lf 94566925910060) (lf 6493992581253686394892) (lf 1204243)) (node (lf 103916265447589) (lf 1035922479140667420) (lf 882802290967740464) (lf 103916265447589)) (node (lf 15101272265) (lf 1080962874132086836) (lf 15101272265) (lf 15101272265)) (node (lf 1007707) (lf 9298239996915272777818) (lf 1007707) (lf 1007707))) (node (node (lf 18143888236565) (lf 1035926877187244037) (lf 7674638246268285353998) (lf 18143888236565)) (node (lf 4765294659) (lf 981897974504865820) (lf 4765294659) (lf 4765294659)) (node (lf 8302034753247350751392) (lf 123159664312374) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3178785) (lf 1022408384407977998) (lf 3178785) (lf 3178785))) (node (node (lf 29140078370853) (lf 125353386082380) (lf 999880488116797460) (lf 29140078370853)) (node (lf 44535388872717) (lf 1135001672419295276) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056431) (lf 131956428636218) (lf 2056431) (lf 2056431)) (node (lf 3490125) (lf 1022425977802244128) (lf 3490125) (lf 3490125)))))) (node (node (node (node (node (lf 286725) (lf 3178833) (lf 1022439171941974048) (lf 286725)) (node (lf 88255274414894044227608580) (lf 131950321729612) (lf 6125039690877872898070) (lf 88255274414894044227608580)) (node (lf 100344827885064449117683724) (lf 123156845510700) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 2056395) (lf 1117018059967332410) (lf 2056395) (lf 2056395))) (node (node (lf 1384601) (lf 3383707) (lf 1022439174357893188) (lf 1384601)) (node (lf 103915460059301) (lf 136354475212805) (lf 7969786161343779700768) (lf 103915460059301)) (node (lf 14832836819) (lf 117653516009518) (lf 14832836819) (lf 14832836819)) (node (lf 2007219) (lf 9150566958536455831630) (lf 2007219) (lf 2007219))) (node (node (lf 10403094675) (lf 927836086473162757) (lf 6936723446222775697420) (lf 10403094675)) (node (lf 9002857885867424759972) (lf 98959536537628) (lf 8191345257408394657840) (lf 9002857885867424759972)) (node (lf 136904298930377) (lf 123157382529076) (lf 136904298930377) (lf 136904298930377)) (node (lf 8389566557) (lf 1035953273654001764) (lf 8389566557) (lf 8389566557))) (node (node (lf 33537051025429) (lf 1116991672560844852) (lf 8191201123528620867598) (lf 33537051025429)) (node (lf 8338874188302428700867) (lf 1117005965339246620) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 827491) (lf 117656200593462) (lf 827491) (lf 827491)) (node (lf 3326241) (lf 1022424877082640398) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1335435) (lf 3539291) (lf 846767996055027750) (lf 1335435)) (node (lf 88858040197222780681601030) (lf 1080977167783411717) (lf 828744801788035094) (lf 88858040197222780681601030)) (node (lf 122609573945543) (lf 9298086849239174463532) (lf 122609573945543) (lf 122609573945543)) (node (lf 16175177901) (lf 1117005965339246668) (lf 16175177901) (lf 16175177901))) (node (node (lf 13624369291) (lf 9060073500) (lf 124809468772446) (lf 13624369291)) (node (lf 11142328842871013457958) (lf 1117018059967332359) (lf 8191237162221244547104) (lf 11142328842871013457958)) (node (lf 1098999269854576788) (lf 1117005965339246638) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 8389566517) (lf 9298276019115222040654) (lf 8389566517) (lf 8389566517))) (node (node (lf 12147925139) (lf 1135001673158066220) (lf 7969876222341210996748) (lf 12147925139)) (node (lf 94300641405253634983526424) (lf 98961147199516) (lf 990895279094595644) (lf 94300641405253634983526424)) (node (lf 9224371956933029609626) (lf 1008926175378751540) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8389599345) (lf 9298194966416557129828) (lf 8389599345) (lf 8389599345))) (node (node (lf 85837127663780156267462668) (lf 126450682740741) (lf 8117261028144852451348) (lf 85837127663780156267462668)) (node (lf 98531217821732469624815622) (lf 1135026961187029020) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1099004218327990436) (lf 1135033558256894006) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3522861) (lf 1022424877485293588) (lf 3522861) (lf 3522861)))) (node (node (node (lf 122887) (lf 3457383) (lf 1022438073504071728) (lf 122887)) (node (lf 7046766629) (lf 1080981565829988357) (lf 6789149501329412243482) (lf 7046766629)) (node (lf 62127843434569) (lf 1080987067414872108) (lf 62127843434569) (lf 62127843434569)) (node (lf 16175194319) (lf 119855223881804) (lf 16175194319) (lf 16175194319))) (node (node (lf 9961593089371192508422) (lf 119852807454725) (lf 7674512144379207122956) (lf 9961593089371192508422)) (node (lf 16174686377) (lf 126452763705446) (lf 7305658340891777351716) (lf 16174686377)) (node (lf 122610110881943) (lf 131956428636206) (lf 122610110881943) (lf 122610110881943)) (node (lf 8121147447) (lf 9150611998930776129622) (lf 8121147447) (lf 8121147447))) (node (node (lf 5972893719) (lf 125353251864622) (lf 5903633721598635327502) (lf 5972893719)) (node (lf 1548349) (lf 15032827932) (lf 8191345279398627213400) (lf 1548349)) (node (lf 69825364451415) (lf 1035926878798266420) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195149) (lf 1135039055949430896) (lf 3195149) (lf 3195149))) (node (node (lf 1826971) (lf 15032860677) (lf 6936714443421567451156) (lf 1826971)) (node (lf 7047028807) (lf 126452293746716) (lf 7047028807) (lf 7047028807)) (node (lf 66528037642343) (lf 138546787221562) (lf 66528037642343) (lf 66528037642343)) (node (lf 3178809) (lf 1022425977131155478) (lf 3178809) (lf 3178809)))) (node (node (node (lf 598033) (lf 3424627) (lf 936852083230507068) (lf 598033)) (node (lf 3959775243) (lf 1080983764853276677) (lf 6125057710773940551712) (lf 3959775243)) (node (lf 8855446076609906933904) (lf 98959670804526) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 132506990543024) (lf 1135039055815114828) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 9731956877) (lf 138546786828293) (lf 693631315408535564) (lf 9731956877)) (node (lf 31339638464533) (lf 138547391611004) (lf 792724800862027814) (lf 31339638464533)) (node (lf 12691900403601495359512) (lf 98961147215924) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 113643491687329514818043960) (lf 1135030266030424154) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 14564139161) (lf 98961147199493) (lf 7969714093854136991758) (lf 14564139161)) (node (lf 1548473) (lf 113254932774940) (lf 1548473) (lf 1548473)) (node (lf 123710025212121) (lf 119852807847990) (lf 123710025212121) (lf 123710025212121)) (node (lf 3211543) (lf 1022431474018287628) (lf 3211543) (lf 3211543))) (node (node (lf 15100813457) (lf 9060728890) (lf 7231970434992514236436) (lf 15100813457)) (node (lf 6107537483) (lf 8043591158634331406380) (lf 6107537483) (lf 6107537483)) (node (lf 909355) (lf 1135024762163740730) (lf 909355) (lf 909355)) (node (lf 3293509) (lf 1022435873004388378) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 548875) (lf 3424599) (lf 1022418281489170468) (lf 548875)) (node (lf 125906229436579) (lf 138546787221509) (lf 7969714098252183502870) (lf 125906229436579)) (node (lf 1695823) (lf 1116987273641410604) (lf 1695823) (lf 1695823)) (node (lf 7584194661) (lf 1135033558256894010) (lf 7584194661) (lf 7584194661))) (node (node (lf 1138699) (lf 3506559) (lf 1022438074980466758) (lf 1138699)) (node (lf 130304007577741) (lf 138553498501127) (lf 7969822190140798730272) (lf 130304007577741)) (node (lf 14832836805) (lf 136347495383086) (lf 14832836805) (lf 14832836805)) (node (lf 2023603) (lf 1080987069696573518) (lf 2023603) (lf 2023603))) (node (node (lf 12013723795) (lf 123156845395973) (lf 8117360102938608271372) (lf 12013723795)) (node (lf 9002857885867424645268) (lf 113254932529180) (lf 8117414170323392626744) (lf 9002857885867424645268)) (node (lf 52233044189211) (lf 98964502839348) (lf 52233044189211) (lf 52233044189211)) (node (lf 139104664395965) (lf 125359358984292) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 51131384569883) (lf 98964973010996) (lf 936826794798612494) (lf 51131384569883)) (node (lf 11953832472922519257092) (lf 123159664312348) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1876195) (lf 1135026961187029046) (lf 1876195) (lf 1876195)) (node (lf 3260709) (lf 1022438071222370318) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1597603) (lf 3318163) (lf 1022431475763118118) (lf 1597603)) (node (lf 92370185240710) (lf 1117005966346223694) (lf 8191345243114743496726) (lf 92370185240710)) (node (lf 131405666967695) (lf 8855401020266358947884) (lf 131405666967695) (lf 131405666967695)) (node (lf 1957999) (lf 123159664312396) (lf 1957999) (lf 1957999))) (node (node (lf 42334217805837) (lf 98965106622492) (lf 6493893502061884063756) (lf 42334217805837)) (node (lf 26941189365777) (lf 125353252077668) (lf 8117459193125526880288) (lf 26941189365777)) (node (lf 52232775720983) (lf 123159664312366) (lf 52232775720983) (lf 52232775720983)) (node (lf 2040053) (lf 8855419057754612645974) (lf 2040053) (lf 2040053))) (node (node (lf 47832446984211) (lf 3624255493) (lf 8191246158425383026700) (lf 47832446984211)) (node (lf 12416622745) (lf 123157382332444) (lf 7969930296323065118788) (lf 12416622745)) (node (lf 68725718605901) (lf 9298140896832749518900) (lf 68725718605901) (lf 68725718605901)) (node (lf 3293443) (lf 1080989263351119972) (lf 3293443) (lf 3293443))) (node (node (lf 14966595739) (lf 131950321729590) (lf 6125039689778361270292) (lf 14966595739)) (node (lf 118211393151171) (lf 131956428636188) (lf 118211393151171) (lf 118211393151171)) (node (lf 108203214782563847118798918) (lf 131949851967542) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3244337) (lf 1022438071625023508) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1171591) (lf 3260777) (lf 1022420481854636088) (lf 1171591)) (node (lf 11342766245) (lf 1117010364258517078) (lf 8117360110635189665818) (lf 11342766245)) (node (lf 12396716465226405969936) (lf 8855464070661142249516) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 7584210993) (lf 136354475212876) (lf 7584210993) (lf 7584210993))) (node (node (lf 927820697673220230) (lf 15033491484) (lf 5682272791614206427148) (lf 927820697673220230)) (node (lf 3691421747) (lf 1135039056553410672) (lf 7674638258362913259556) (lf 3691421747)) (node (lf 118211661586583) (lf 1080989262411497518) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986798679) (lf 9298194958719975735382) (lf 7986798679) (lf 7986798679))) (node (node (lf 3825475609) (lf 131950321729582) (lf 7305586271203111387150) (lf 3825475609)) (node (lf 33539064438813) (lf 138546787041308) (lf 33539064438813) (lf 33539064438813)) (node (lf 1576329145188302926) (lf 9298276004821570879540) (lf 1576329145188302926) (lf 1576329145188302926)) (node (lf 3162383) (lf 1022398488668962828) (lf 3162383) (lf 3162383))) (node (node (lf 1826959) (lf 125353251864634) (lf 6789149498030877360148) (lf 1826959)) (node (lf 5973352521) (lf 1135043453861691420) (lf 5973352521) (lf 5973352521)) (node (lf 62129454227529) (lf 123159127375930) (lf 62129454227529) (lf 62129454227529)) (node (lf 3309881) (lf 1022439171270885398) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1106053) (lf 3408249) (lf 990895278759051324) (lf 1106053)) (node (lf 1417261) (lf 1117012563281772634) (lf 7305649331493499338784) (lf 1417261)) (node (lf 5839151171) (lf 123157382332462) (lf 5839151171) (lf 5839151171)) (node (lf 958515) (lf 138546921832524) (lf 958515) (lf 958515))) (node (node (lf 10805715085) (lf 8926511132) (lf 6936696424625011425292) (lf 10805715085)) (node (lf 93091568007182266614972436) (lf 94561624227868) (lf 8191345251910836518950) (lf 93091568007182266614972436)) (node (lf 14564384969) (lf 1135006070465806388) (lf 14564384969) (lf 14564384969)) (node (lf 136905708437688) (lf 9150612001129799385178) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 50031738707987) (lf 963869285229969460) (lf 6493992582353198022670) (lf 50031738707987)) (node (lf 1515681) (lf 125351037075484) (lf 1515681) (lf 1515681)) (node (lf 123710025179297) (lf 8456339510) (lf 123710025179297) (lf 123710025179297)) (node (lf 3326231) (lf 76972794077196) (lf 3326231) (lf 3326231))) (node (node (lf 2617548835) (lf 117656670355532) (lf 846758100785922068) (lf 2617548835)) (node (lf 13893197963) (lf 9297969755648862617644) (lf 13893197963) (lf 13893197963)) (node (lf 109412288176133264657432618) (lf 1035947767908483130) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3227975) (lf 1022407286104293408) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1204357) (lf 3277145) (lf 1022425978070679588) (lf 1204357)) (node (lf 6641602578041397330052) (lf 9060728908) (lf 6789149499130388987926) (lf 6641602578041397330052)) (node (lf 52232238784527) (lf 1080958476085723180) (lf 52232238784527) (lf 52232238784527)) (node (lf 8389501029) (lf 131949851967546) (lf 8389501029) (lf 8389501029))) (node (node (lf 9597722763) (lf 8925921287) (lf 1022438075651555408) (lf 9597722763)) (node (lf 6936768500368374268044) (lf 1035953267547095140) (lf 7305757417884556427296) (lf 6936768500368374268044)) (node (lf 16443449493) (lf 119852807847982) (lf 16443449493) (lf 16443449493)) (node (lf 1859763) (lf 9298185947122674466894) (lf 1859763) (lf 1859763))) (node (node (lf 7748434236364146507923) (lf 1026915281966759980) (lf 8117396131735627300876) (lf 7748434236364146507923)) (node (lf 11437512781245968695318) (lf 125351036829724) (lf 999900279326097464) (lf 11437512781245968695318)) (node (lf 104576584825608357357895706) (lf 9298086853637220974644) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1139548161054572732) (lf 126458870612070) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 33537319477261) (lf 113254932594693) (lf 6789077440436839301140) (lf 33537319477261)) (node (lf 1026930679425286276) (lf 1117010363385823260) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1876069) (lf 136354475212854) (lf 1876069) (lf 1876069)) (node (lf 3211559) (lf 720657310883774484) (lf 3211559) (lf 3211559)))) (node (node (node (lf 172037) (lf 3391845) (lf 124805710676006) (lf 172037)) (node (lf 126455045701766) (lf 113258154016773) (lf 6936696432321592819738) (lf 126455045701766)) (node (lf 8781650092566125297862) (lf 1008926174841880620) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7584210991) (lf 1135024762163740748) (lf 7584210991) (lf 7584210991))) (node (node (lf 95117487743115) (lf 8925954076) (lf 5534689831825006821388) (lf 95117487743115)) (node (lf 91882494582086001678942224) (lf 1080990363466727526) (lf 8117504229121800667168) (lf 91882494582086001678942224)) (node (lf 52232641372183) (lf 117656200593454) (lf 52232641372183) (lf 52232641372183)) (node (lf 16980549813) (lf 1026943874704900182) (lf 16980549813) (lf 16980549813))) (node (node (lf 10256777044238889312262) (lf 8926101550) (lf 8191345237617185357836) (lf 10256777044238889312262)) (node (lf 16711622825) (lf 1116991671687872540) (lf 936857581124190278) (lf 16711622825)) (node (lf 1567320846287601692) (lf 1080987067951743028) (lf 1567320846287601692) (lf 1567320846287601692)) (node (lf 3514795) (lf 9150666050922397696102) (lf 3514795) (lf 3514795))) (node (node (lf 1319055) (lf 8456159237) (lf 7305631310497920057364) (lf 1319055)) (node (lf 8486430125394151096454) (lf 1035953265466703900) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1108016365720846534) (lf 113254932774970) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3391797) (lf 1022405086409916438) (lf 3391797) (lf 3391797)))) (node (node (node (lf 139271) (lf 3391851) (lf 1022435875017654328) (lf 139271)) (node (lf 12416524453) (lf 1135024762902249558) (lf 8117414153830718210074) (lf 12416524453)) (node (lf 123709085573265) (lf 9150620983040286703660) (lf 123709085573265) (lf 123709085573265)) (node (lf 7584161841) (lf 1080989262411497548) (lf 7584161841) (lf 7584161841))) (node (node (lf 3288473615) (lf 126452897726492) (lf 5903651734897633214476) (lf 3288473615)) (node (lf 12148170899) (lf 1135043453861691397) (lf 6936804524210208047140) (lf 12148170899)) (node (lf 9076798002144061571222) (lf 126452293746734) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712130775) (lf 1080981566769725526) (lf 16712130775) (lf 16712130775))) (node (node (lf 10805780631) (lf 138546786975749) (lf 6493947546356924235790) (lf 10805780631)) (node (lf 68723570810925) (lf 117653516009500) (lf 68723570810925) (lf 68723570810925)) (node (lf 123710025162959) (lf 117653516009526) (lf 123710025162959) (lf 123710025162959)) (node (lf 3293455) (lf 1022407284762116108) (lf 3293455) (lf 3293455))) (node (node (lf 1297054836503805968) (lf 131950321729594) (lf 6936768486617095995412) (lf 1297054836503805968)) (node (lf 14027399367) (lf 94561624244268) (lf 14027399367) (lf 14027399367)) (node (lf 108807751488355205487591464) (lf 1135020364117164090) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3473723) (lf 1022408385213284378) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1646727) (lf 3375485) (lf 999902478013808700) (lf 1646727)) (node (lf 33538124849165) (lf 119855693938778) (lf 6936723457217891975200) (lf 33538124849165)) (node (lf 1761491) (lf 1135006070465789998) (lf 1761491) (lf 1761491)) (node (lf 811091) (lf 8486466157483194499150) (lf 811091) (lf 811091))) (node (node (lf 14027071633) (lf 810742494416699397) (lf 8191075021639542636556) (lf 14027071633)) (node (lf 103915996995749) (lf 981879282806915100) (lf 8117414165925346115632) (lf 103915996995749)) (node (lf 136904298930391) (lf 981883680853540916) (lf 136904298930391) (lf 136904298930391)) (node (lf 136905573990584) (lf 9298194960918998990938) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 14698111123) (lf 123157382996020) (lf 7305658328797149446158) (lf 14698111123)) (node (lf 12685025441) (lf 138546787221532) (lf 12685025441) (lf 12685025441)) (node (lf 123709890896033) (lf 1117005965339246646) (lf 123709890896033) (lf 123709890896033)) (node (lf 3440925) (lf 1022401787338113038) (lf 3440925) (lf 3440925))) (node (node (lf 12013854883) (lf 15033475148) (lf 8191291198819703324692) (lf 12013854883)) (node (lf 42336231399437) (lf 123156845477932) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941707) (lf 119855223881786) (lf 1941707) (lf 1941707)) (node (lf 3375437) (lf 846764697520144416) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1204359) (lf 3391835) (lf 1022439172210409508) (lf 1204359)) (node (lf 8412526040113757855876) (lf 123159127375877) (lf 6789194535126662774806) (lf 8412526040113757855876)) (node (lf 100949364644900102929465358) (lf 8412643133699505373228) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8389500973) (lf 963883575726948428) (lf 8389500973) (lf 8389500973))) (node (node (lf 10403045515) (lf 136348502523909) (lf 1022439175700070488) (lf 10403045515)) (node (lf 8707709974640019669132) (lf 1080989262411497479) (lf 8191201133424225517600) (lf 8707709974640019669132)) (node (lf 990910679371776148) (lf 8456339502) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 8389599349) (lf 1035941172449427534) (lf 8389599349) (lf 8389599349))) (node (node (lf 10182728842672787832836) (lf 1116987273641295877) (lf 7969840193544191967244) (lf 10182728842672787832836)) (node (lf 31339772813337) (lf 138546786975772) (lf 8117504244514963456060) (lf 31339772813337)) (node (lf 121510733439131) (lf 8855401024664405458996) (lf 121510733439131) (lf 121510733439131)) (node (lf 14093884496544902529118) (lf 1135043460572610680) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 51129237020685) (lf 15033475126) (lf 6493947549655459119124) (lf 51129237020685)) (node (lf 56630687899719) (lf 1026940568519524380) (lf 56630687899719) (lf 56630687899719)) (node (lf 107598382910851810972958756) (lf 1080989262411497526) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3375405) (lf 1022413882368851988) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1220741) (lf 3539301) (lf 1022424879364341808) (lf 1220741)) (node (lf 3825541159) (lf 123159664713814) (lf 8191075029336124031002) (lf 3825541159)) (node (lf 8781650092566125265038) (lf 9298140892434703007788) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8523735119) (lf 1035947767908483148) (lf 8523735119) (lf 8523735119))) (node (node (lf 94567664820356) (lf 113254932381701) (lf 6493920523659648335884) (lf 94567664820356)) (node (lf 132503030833321) (lf 1135033558256893957) (lf 8191345248612301635616) (lf 132503030833321)) (node (lf 119311441748167) (lf 1135026961187029038) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023543) (lf 1135030265761988694) (lf 2023543) (lf 2023543))) (node (node (lf 1253401) (lf 119852807602181) (lf 6493920524759159963662) (lf 1253401)) (node (lf 11585104750433446281242) (lf 5100716060) (lf 972891875701358672) (lf 11585104750433446281242)) (node (lf 16980386013) (lf 8486529193584326639668) (lf 16980386013) (lf 16980386013)) (node (lf 3227913) (lf 1117019159881777254) (lf 3227913) (lf 3227913))) (node (node (lf 1269911) (lf 113254932627461) (lf 8191075026037589147668) (lf 1269911)) (node (lf 1646665) (lf 125352782102556) (lf 1646665) (lf 1646665)) (node (lf 9076870067985174806694) (lf 125351037075514) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3359031) (lf 1022418280549646358) (lf 3359031) (lf 3359031)))) (node (node (node (lf 335877) (lf 3285391) (lf 882808887701962812) (lf 335877)) (node (lf 3154485291) (lf 1026940568519524357) (lf 8117504225823265783834) (lf 3154485291)) (node (lf 1080987069898670280) (lf 1080958477025542188) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 132507124990128) (lf 1080990361923141708) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 5435957261) (lf 131950455947292) (lf 6936669403027247153164) (lf 5435957261)) (node (lf 33538661834773) (lf 136347898544133) (lf 8117414159328276348964) (lf 33538661834773)) (node (lf 1777753) (lf 1135043453861691438) (lf 1777753) (lf 1777753)) (node (lf 8121032793) (lf 1026943874973335642) (lf 8121032793) (lf 8121032793))) (node (node (lf 12416393365) (lf 9060728878) (lf 6493974567954688507918) (lf 12416393365)) (node (lf 16980091061) (lf 131948912001052) (lf 16980091061) (lf 16980091061)) (node (lf 14967070935) (lf 138546787074102) (lf 14967070935) (lf 14967070935)) (node (lf 3277077) (lf 846753702403866636) (lf 3277077) (lf 3277077))) (node (node (lf 1297054836503805968) (lf 136348502523962) (lf 792714905257377812) (lf 1297054836503805968)) (node (lf 14564335817) (lf 1116987273641312300) (lf 14564335817) (lf 14564335817)) (node (lf 893003) (lf 1026938369496236090) (lf 893003) (lf 893003)) (node (lf 3547567) (lf 1022420479841370138) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1646725) (lf 3473789) (lf 1022425980218163268) (lf 1646725)) (node (lf 90673421238059478307651596) (lf 126458870415365) (lf 747685506053357600) (lf 90673421238059478307651596)) (node (lf 14430134467) (lf 131948911968302) (lf 14430134467) (lf 14430134467)) (node (lf 2023669) (lf 963883578411368526) (lf 2023669) (lf 2023669))) (node (node (lf 1543675923) (lf 94561892663301) (lf 6936714439023520940044) (lf 1543675923)) (node (lf 103916265447573) (lf 1080958476085461020) (lf 8117459201921619902512) (lf 103916265447573)) (node (lf 16711950553) (lf 1116991671687921716) (lf 16711950553) (lf 16711950553)) (node (lf 1007675) (lf 1080983765792981082) (lf 1007675) (lf 1007675))) (node (node (lf 18143888236557) (lf 1035926879268028468) (lf 7969786151448175050766) (lf 18143888236557)) (node (lf 13356277955) (lf 123159127375900) (lf 13356277955) (lf 13356277955)) (node (lf 1013431976714764448) (lf 1035945568885194806) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3211553) (lf 1022413881966198798) (lf 3211553) (lf 3211553))) (node (node (lf 55528894341157) (lf 126450682920965) (lf 5903651740395191353366) (lf 55528894341157)) (node (lf 51132727140365) (lf 94566456148012) (lf 51132727140365) (lf 51132727140365)) (node (lf 1958091) (lf 136354475212858) (lf 1958091) (lf 1958091)) (node (lf 3359055) (lf 1022431475360464928) (lf 3359055) (lf 3359055)))))) (node (node (node (node (node (lf 155655) (lf 3244369) (lf 124805308022816) (lf 155655)) (node (lf 99517145063587) (lf 136347495530501) (lf 6493974572352735019030) (lf 99517145063587)) (node (lf 100344827939109294114947084) (lf 1026915279751823404) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1663147) (lf 125352782102586) (lf 1663147) (lf 1663147))) (node (node (lf 1646745) (lf 3408255) (lf 124807723941956) (lf 1646745)) (node (lf 103915728511141) (lf 136354475212807) (lf 8117360113933724549152) (lf 103915728511141)) (node (lf 14564352197) (lf 119852807700526) (lf 14564352197) (lf 14564352197)) (node (lf 2056439) (lf 9298140911126400680014) (lf 2056439) (lf 2056439))) (node (node (lf 12013707411) (lf 963864884028997637) (lf 8117315066942334484492) (lf 12013707411)) (node (lf 9002857885867424759956) (lf 3624255516) (lf 990888682024828976) (lf 9002857885867424759956)) (node (lf 136904298930329) (lf 1080962874132234292) (lf 136904298930329) (lf 136904298930329)) (node (lf 8389566525) (lf 1080989269927788644) (lf 8389566525) (lf 8389566525))) (node (node (lf 51129237069845) (lf 1135006070465789957) (lf 7305793436785970806798) (lf 51129237069845)) (node (lf 1613893) (lf 1135020364117164060) (lf 1613893) (lf 1613893)) (node (lf 843875) (lf 123159932780598) (lf 843875) (lf 843875)) (node (lf 3178789) (lf 1022425976594284558) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1597579) (lf 3277149) (lf 1022420480646676518) (lf 1597579)) (node (lf 88859811084653856798556166) (lf 1080977169192976462) (lf 7674692293861860409366) (lf 88859811084653856798556166)) (node (lf 131405666967751) (lf 927836089694666796) (lf 131405666967751) (lf 131405666967751)) (node (lf 16980484325) (lf 1135020364117164108) (lf 16980484325) (lf 16980484325))) (node (node (lf 7453250302387237781643) (lf 98959536390149) (lf 5534662810227242549260) (lf 7453250302387237781643)) (node (lf 11142328842320922066958) (lf 1135032458745249797) (lf 882793494874718240) (lf 11142328842320922066958)) (node (lf 1761367) (lf 1135020364117164078) (lf 1761367) (lf 1761367)) (node (lf 7852564533) (lf 1117005965742243918) (lf 7852564533) (lf 7852564533))) (node (node (lf 12147957909) (lf 94566926499884) (lf 8117450174931155845132) (lf 12147957909)) (node (lf 11511308765289750265880) (lf 927840484519739420) (lf 999902478349353020) (lf 11511308765289750265880)) (node (lf 9224362949183415074970) (lf 8412697181293080428596) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3162371) (lf 1035953267077333092) (lf 3162371) (lf 3162371))) (node (node (lf 10805797015) (lf 126452763508790) (lf 8191048004439824875540) (lf 10805797015)) (node (lf 98531217821735768226848774) (lf 119855223881756) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9003074083391570215076) (lf 126452293746742) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3408175) (lf 1022425976996937748) (lf 3408175) (lf 3408175)))) (node (node (node (lf 188423) (lf 3539303) (lf 1022439173015715888) (lf 188423)) (node (lf 3825606697) (lf 1080981567239487574) (lf 7305658335394219212826) (lf 3825606697)) (node (lf 62127843434513) (lf 1117015864433901612) (lf 62127843434513) (lf 62127843434513)) (node (lf 16040911055) (lf 125359358771276) (lf 16040911055) (lf 16040911055))) (node (node (lf 9961593105863934074886) (lf 119855693643804) (lf 8117234002149041668108) (lf 9961593105863934074886)) (node (lf 16174686353) (lf 126452897923174) (lf 8191102056431446442020) (lf 16174686353)) (node (lf 135804250415303) (lf 136354475212846) (lf 135804250415303) (lf 135804250415303)) (node (lf 8523800679) (lf 1026938371241181270) (lf 8523800679) (lf 8523800679))) (node (node (lf 2214797333) (lf 126450682675205) (lf 6124994650483552600078) (lf 2214797333)) (node (lf 33539064504365) (lf 126450682740764) (lf 33539064504365) (lf 33539064504365)) (node (lf 69825364451407) (lf 9150666023434607001652) (lf 69825364451407) (lf 69825364451407)) (node (lf 3244301) (lf 1135043453995942008) (lf 3244301) (lf 3244301))) (node (node (lf 1237135) (lf 15033475130) (lf 7231862348601457147924) (lf 1237135)) (node (lf 5436416069) (lf 1117024657037197340) (lf 5436416069) (lf 5436416069)) (node (lf 62129454243913) (lf 8456339514) (lf 62129454243913) (lf 62129454243913)) (node (lf 3211577) (lf 1022431474689376278) (lf 3211577) (lf 3211577)))) (node (node (node (lf 335897) (lf 3473779) (lf 1022431477239513148) (lf 335897)) (node (lf 11611234467) (lf 1080983766262743130) (lf 6493992592248802672672) (lf 11611234467)) (node (lf 1080987069898621072) (lf 927840484519739438) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 974965) (lf 131949851967564) (lf 974965) (lf 974965))) (node (node (lf 10805715087) (lf 138547391594524) (lf 6125039685380314759180) (lf 10805715087)) (node (lf 33538661720085) (lf 138547525828732) (lf 828753597881057318) (lf 33538661720085)) (node (lf 12691900403601495359512) (lf 981883680853508148) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 136905775325369) (lf 123159933075546) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 7969822190145161576596) (lf 98964972601396) (lf 8117288046444081840142) (lf 7969822190145161576596)) (node (lf 1548465) (lf 117653516156956) (lf 1548465) (lf 1548465)) (node (lf 123710025212113) (lf 15033008182) (lf 123710025212113) (lf 123710025212113)) (node (lf 3227927) (lf 1022435872064864268) (lf 3227927) (lf 3227927))) (node (node (lf 1843361) (lf 113254932774917) (lf 7969840197942238478356) (lf 1843361)) (node (lf 6107553867) (lf 1008905284120641580) (lf 6107553867) (lf 6107553867)) (node (lf 811083) (lf 117656200593466) (lf 811083) (lf 811083)) (node (lf 3342661) (lf 1022438072027676698) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 286739) (lf 3178841) (lf 846766896543399972) (lf 286739)) (node (lf 99517413531813) (lf 138547391594572) (lf 8117288050842128351254) (lf 99517413531813)) (node (lf 52232238784583) (lf 1135001672419328044) (lf 52232238784583) (lf 52232238784583)) (node (lf 8389533805) (lf 126452293746746) (lf 8389533805) (lf 8389533805))) (node (node (lf 1006739467) (lf 3539327) (lf 1022439174492110918) (lf 1006739467)) (node (lf 103915460010125) (lf 138553498591356) (lf 8117396142730743578656) (lf 103915460010125)) (node (lf 16443482329) (lf 138546787074094) (lf 16443482329) (lf 16443482329)) (node (lf 2056419) (lf 1117015866715603022) (lf 2056419) (lf 2056419))) (node (node (lf 14161207443) (lf 123156846125100) (lf 792710507210866700) (lf 14161207443)) (node (lf 31339772698647) (lf 117653515911196) (lf 8191237175415384080440) (lf 31339772698647)) (node (lf 51133398212635) (lf 8043708256622689763380) (lf 51133398212635) (lf 51133398212635)) (node (lf 139104127525053) (lf 1080990369439416422) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 18143888187405) (lf 8925954102) (lf 972855591817641998) (lf 18143888187405)) (node (lf 11953940559313576148996) (lf 1026938369496236060) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1892579) (lf 119855223881782) (lf 1892579) (lf 1892579)) (node (lf 3309861) (lf 1022439170734014478) (lf 3309861) (lf 3309861)))) (node (node (node (lf 7158066364012550996100) (lf 3342687) (lf 1022435873809694758) (lf 7158066364012550996100)) (node (lf 1035920284480454790) (lf 1135020364117164037) (lf 6125039693076896153626) (lf 1035920284480454790)) (node (lf 122609439695047) (lf 9150548925446248644652) (lf 122609439695047) (lf 122609439695047)) (node (lf 7584211047) (lf 1035945568885194828) (lf 7584211047) (lf 7584211047))) (node (node (lf 80999653353768227677749252) (lf 8925921308) (lf 6936615359831718608908) (lf 80999653353768227677749252)) (node (lf 62125695688749) (lf 125353386295396) (lf 8191246169420499304480) (lf 62125695688749)) (node (lf 48934106488855) (lf 1080981565829988398) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712114357) (lf 9150566962934502342742) (lf 16712114357) (lf 16712114357))) (node (node (lf 10256632912558071889926) (lf 8925921326) (lf 8117504218126684389388) (lf 10256632912558071889926)) (node (lf 16711622837) (lf 1026919677798285340) (lf 8191291225207982391364) (lf 16711622837)) (node (lf 51133398229021) (lf 981883683269722164) (lf 51133398229021) (lf 51133398229021)) (node (lf 3326211) (lf 9298276031209849946212) (lf 3326211) (lf 3326211))) (node (node (lf 10805764239) (lf 138546787041285) (lf 6493974571253223391252) (lf 10805764239)) (node (lf 127007486173379) (lf 136354475212828) (lf 127007486173379) (lf 127007486173379)) (node (lf 108203214782563847118798886) (lf 1135043453861691446) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3260721) (lf 1022439171136667668) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1237127) (lf 3309929) (lf 1022424879901212728) (lf 1237127)) (node (lf 11879653543) (lf 1117010364392734806) (lf 792718203792261146) (lf 11879653543)) (node (lf 123709085573321) (lf 9150611975841031946284) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129856716849) (lf 138553498501196) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1187857) (lf 125351036682245) (lf 5903633720499123699724) (lf 1187857)) (node (lf 3959857203) (lf 131949851967493) (lf 8117360116132747804708) (lf 3959857203)) (node (lf 135804116066455) (lf 1117018059967332398) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986798647) (lf 1035945570495938646) (lf 7986798647) (lf 7986798647))) (node (node (lf 5972959257) (lf 136347495284741) (lf 8117243010447808053262) (lf 5972959257)) (node (lf 68723570860077) (lf 8456159260) (lf 68723570860077) (lf 68723570860077)) (node (lf 123710025195735) (lf 1116991672091082804) (lf 123710025195735) (lf 123710025195735)) (node (lf 3211535) (lf 1022399588180606988) (lf 3211535) (lf 3211535))) (node (node (lf 999887088542466190) (lf 126452763508794) (lf 6936723450620822208532) (lf 999887088542466190)) (node (lf 7047094345) (lf 136347898544156) (lf 7047094345) (lf 7047094345)) (node (lf 66528037642313) (lf 1035941170838618170) (lf 66528037642313) (lf 66528037642313)) (node (lf 3359035) (lf 124804636934166) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1187975) (lf 3449251) (lf 1022438074309378108) (lf 1187975)) (node (lf 33538393350181) (lf 1135026961791287386) (lf 8117306070738196004896) (lf 33538393350181)) (node (lf 5839151123) (lf 1026919677798285358) (lf 5839151123) (lf 5839151123)) (node (lf 974947) (lf 8043744299713359953998) (lf 974947) (lf 974947))) (node (node (lf 11879456909) (lf 8455946247) (lf 7674566187574735667212) (lf 11879456909)) (node (lf 93091568025196665124454420) (lf 94561892663324) (lf 8117396151526836600880) (lf 93091568025196665124454420)) (node (lf 16711885015) (lf 98964502659124) (lf 16711885015) (lf 16711885015)) (node (lf 1121531563521802424) (lf 9298185953719744233562) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 50031738707979) (lf 981883680853491717) (lf 6936714440123032567822) (lf 50031738707979)) (node (lf 1450145) (lf 126450682920988) (lf 1450145) (lf 1450145)) (node (lf 123710025113761) (lf 981897974504865846) (lf 123710025113761) (lf 123710025113761)) (node (lf 3162395) (lf 124803965845516) (lf 3162395) (lf 3162395))) (node (node (lf 11208532131) (lf 119852807847941) (lf 8191237155624174780436) (lf 11208532131)) (node (lf 14698504387) (lf 810742499382820908) (lf 14698504387) (lf 14698504387)) (node (lf 1958125) (lf 1080983764853276730) (lf 1958125) (lf 1958125)) (node (lf 3260743) (lf 1022408385615937568) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1335429) (lf 3293529) (lf 1022431475628900388) (lf 1335429)) (node (lf 8412490009117514285188) (lf 963883575726948357) (lf 7305658333195195957270) (lf 8412490009117514285188)) (node (lf 43435743043599) (lf 1135001672419475500) (lf 43435743043599) (lf 43435743043599)) (node (lf 7315693645) (lf 1135043453861691450) (lf 7315693645) (lf 7315693645))) (node (node (lf 10403029131) (lf 113258757996549) (lf 1022439175163199568) (lf 10403029131)) (node (lf 8707709976289488486564) (lf 1035953267681312868) (lf 7674692299359418548256) (lf 8707709976289488486564)) (node (lf 16443482309) (lf 15033008174) (lf 16443482309) (lf 16443482309)) (node (lf 1728691) (lf 1026933973194670158) (lf 1728691) (lf 1728691))) (node (node (lf 1220629) (lf 1035922479140667397) (lf 7231970430594467725324) (lf 1220629)) (node (lf 11437512780695877238806) (lf 126450682675228) (lf 8117459208518689669180) (lf 11437512780695877238806)) (node (lf 104576584816600607743361050) (lf 927840487741177908) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1139548160517701820) (lf 1117024664016584816) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 51129505521677) (lf 113258757996598) (lf 8117243013746342936596) (lf 51129505521677)) (node (lf 1630279) (lf 1135024762163740700) (lf 1630279) (lf 1630279)) (node (lf 57731139018789) (lf 138553498501174) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227943) (lf 1022405086275698708) (lf 3227943) (lf 3227943)))) (node (node (node (lf 303109) (lf 3424613) (lf 1022418282294476848) (lf 303109)) (node (lf 1384489) (lf 113258624172110) (lf 7674566195271317061658) (lf 1384489)) (node (lf 8191291231262545068174) (lf 8412697176895033917484) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8523735143) (lf 117656200593484) (lf 8523735143) (lf 8523735143))) (node (node (lf 774698310208405636) (lf 9060171804) (lf 5682263784414951669772) (lf 774698310208405636)) (node (lf 11216124826914795094032) (lf 1117019159478976517) (lf 8191291205416773091360) (lf 11216124826914795094032)) (node (lf 103367511432038939215151174) (lf 123159932780590) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007269) (lf 1035951073959657558) (lf 2007269) (lf 2007269))) (node (node (lf 14429659287) (lf 113254932529157) (lf 990868890815528972) (lf 14429659287)) (node (lf 16711622809) (lf 1135006070465789980) (lf 8191345269503022563398) (lf 16711622809)) (node (lf 15101305051) (lf 1117015864970772532) (lf 15101305051) (lf 15101305051)) (node (lf 3383707) (lf 9298240003512342544486) (lf 3383707) (lf 3383707))) (node (node (lf 14966595727) (lf 8926511158) (lf 7674566191972782178324) (lf 14966595727)) (node (lf 8486466154191170060422) (lf 1080989262411497500) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1108016365720846502) (lf 117653516156986) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3424565) (lf 1022407285433204758) (lf 3424565) (lf 3424565)))) (node (node (node (lf 204807) (lf 3441003) (lf 1022438074040942648) (lf 204807)) (node (lf 12416589993) (lf 117656200593413) (lf 8191201130125690634266) (lf 12416589993)) (node (lf 132505178595473) (lf 1035922480751755308) (lf 132505178595473) (lf 132505178595473)) (node (lf 62129454063665) (lf 1117018059967332428) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5435957263) (lf 131948911755269) (lf 6125012663782550487052) (lf 5435957263)) (node (lf 98968060313746) (lf 1135043454465704056) (lf 8117396144929766834212) (lf 98968060313746)) (node (lf 9076770979996205891734) (lf 1117024657037197358) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577781975) (lf 9298276023513268551766) (lf 16577781975) (lf 16577781975))) (node (node (lf 12416393367) (lf 138547391594542) (lf 693632414920163342) (lf 12416393367)) (node (lf 68723570810909) (lf 119852807700508) (lf 68723570810909) (lf 68723570810909)) (node (lf 15101321431) (lf 119852807700534) (lf 15101321431) (lf 15101321431)) (node (lf 3326223) (lf 1022408384273760268) (lf 3326223) (lf 3326223))) (node (node (lf 158331889221656) (lf 131950455947322) (lf 7674638249566820237332) (lf 158331889221656)) (node (lf 14564270279) (lf 981879282806931500) (lf 14564270279) (lf 14564270279)) (node (lf 108807751488355205353373736) (lf 113258154016826) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3506491) (lf 1022413882771505178) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1187973) (lf 3391869) (lf 1022439173821022268) (lf 1187973)) (node (lf 90671650296583557193433100) (lf 125359358771205) (lf 7305658338692754096160) (lf 90671650296583557193433100)) (node (lf 1794259) (lf 98964502642734) (lf 1794259) (lf 1794259)) (node (lf 811059) (lf 8855401038958056620110) (lf 811059) (lf 811059))) (node (node (lf 14027202705) (lf 810742499852582956) (lf 720652913172807692) (lf 14027202705)) (node (lf 103915996995733) (lf 123156845395996) (lf 8191201142220318539824) (lf 103915996995733)) (node (lf 123709622509721) (lf 123157382381620) (lf 123709622509721) (lf 123709622509721)) (node (lf 1024123) (lf 1035947769519194202) (lf 1024123) (lf 1024123))) (node (node (lf 14698111115) (lf 1026919677798285317) (lf 6789194530728616263694) (lf 14698111115)) (node (lf 12416589985) (lf 8456339484) (lf 12416589985) (lf 12416589985)) (node (lf 123709622460577) (lf 1135020364117164086) (lf 123709622460577) (lf 123709622460577)) (node (lf 3473693) (lf 1022405085873045518) (lf 3473693) (lf 3473693))) (node (node (lf 8338730055520019054755) (lf 125351037075461) (lf 936830093333495828) (lf 8338730055520019054755)) (node (lf 51132458688525) (lf 1026915279751790636) (lf 51132458688525) (lf 51132458688525)) (node (lf 1941675) (lf 125359358771258) (lf 1941675) (lf 1941675)) (node (lf 3440973) (lf 1022420480244023328) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1335431) (lf 3440987) (lf 124805576458276) (lf 1335431)) (node (lf 1368103) (lf 123159127842894) (lf 7674638250666331865110) (lf 1368103)) (node (lf 100949364644899552838074382) (lf 8486430109994477797420) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7315497005) (lf 981897974504865868) (lf 7315497005) (lf 7315497005))) (node (node (lf 11476787339) (lf 138547525812229) (lf 124809066119256) (lf 11476787339)) (node (lf 8707709976289488437388) (lf 1080989263955099748) (lf 846764697855688736) (lf 8707709976289488437388)) (node (lf 1098999269854691476) (lf 963883575726948398) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 8121131109) (lf 9150666037728258162766) (lf 8121131109) (lf 8121131109))) (node (node (lf 10182836929063844724740) (lf 1116987274514333740) (lf 8117414146134136815628) (lf 10182836929063844724740)) (node (lf 66524279136309) (lf 8456093724) (lf 8191291220809935880252) (lf 66524279136309)) (node (lf 121510733373595) (lf 9150548929844295155764) (lf 121510733373595) (lf 121510733373595)) (node (lf 8523849849) (lf 136354475262072) (lf 8523849849) (lf 8523849849))) (node (node (lf 51131384569877) (lf 15033491510) (lf 6789095454835348815892) (lf 51131384569877)) (node (lf 56630687948871) (lf 1035947767908483100) (lf 56630687948871) (lf 56630687948871)) (node (lf 107598678076771388835266596) (lf 1117018059967332406) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3440941) (lf 1022418280415428628) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1351813) (lf 3359079) (lf 1022425978875985968) (lf 1351813)) (node (lf 7046766631) (lf 1026938369496236037) (lf 720660609754202138) (lf 7046766631)) (node (lf 8781650092016033906830) (lf 981879285223211052) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8523735087) (lf 1080983764853276748) (lf 8523735087) (lf 8523735087))) (node (node (lf 1171471) (lf 113258757996572) (lf 6789068428839538032652) (lf 1171471)) (node (lf 11879686289) (lf 1135033558861054054) (lf 990879885931806752) (lf 11879686289)) (node (lf 119311441748119) (lf 119855223881774) (lf 119311441748119) (lf 119311441748119)) (node (lf 8523817079) (lf 123159664640086) (lf 8523817079) (lf 8523817079))) (node (node (lf 1677910037) (lf 119855693643822) (lf 6936642382528994508814) (lf 1677910037)) (node (lf 11585104750433446215706) (lf 113254932594716) (lf 8191345275000580702288) (lf 11585104750433446215706)) (node (lf 138553499295962) (lf 8855464075059188760628) (lf 138553499295962) (lf 138553499295962)) (node (lf 3260681) (lf 1135033558391292006) (lf 3260681) (lf 3260681))) (node (node (lf 14966546583) (lf 117653516009477) (lf 720657311219318804) (lf 14966546583)) (node (lf 4899528773) (lf 1080990361923141660) (lf 4899528773) (lf 4899528773)) (node (lf 62129454243941) (lf 126450682921018) (lf 62129454243941) (lf 62129454243941)) (node (lf 3408183) (lf 846759199962005526) (lf 3408183) (lf 3408183)))) (node (node (node (lf 598021) (lf 3482023) (lf 1022424880169648188) (lf 598021)) (node (lf 3959791659) (lf 1026940570734198874) (lf 936833391868379162) (lf 3959791659)) (node (lf 1008921229322158224) (lf 9298276000423524368428) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1085498367919390896) (lf 1117019159478976588) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 3288604689) (lf 136347495137285) (lf 7674539165976971395084) (lf 3288604689)) (node (lf 29140480991253) (lf 136348368355448) (lf 8191201135623248773156) (lf 29140480991253)) (node (lf 1549304248486510664) (lf 136347898544174) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 8121032761) (lf 1035951074228093018) (lf 8121032761) (lf 8121032761))) (node (node (lf 14563877013) (lf 98964972421172) (lf 6789122473134578204686) (lf 14563877013)) (node (lf 16980091053) (lf 136347495383068) (lf 16980091053) (lf 16980091053)) (node (lf 14967070927) (lf 8456192054) (lf 14967070927) (lf 14967070927)) (node (lf 3293461) (lf 1022420478901846028) (lf 3293461) (lf 3293461))) (node (node (lf 1319065) (lf 138547391594554) (lf 6936804515414115024916) (lf 1319065)) (node (lf 972891882211819716) (lf 1135001672419229740) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 892971) (lf 1035945568885194810) (lf 892971) (lf 892971)) (node (lf 3178821) (lf 1022424877887946778) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1253521) (lf 3506557) (lf 1022431477776384068) (lf 1253521)) (node (lf 90673421238057828838834188) (lf 126458870685798) (lf 6789194540624220913696) (lf 90673421238057828838834188)) (node (lf 14430134419) (lf 138546787041326) (lf 14430134419) (lf 14430134419)) (node (lf 2056437) (lf 1008926177123582030) (lf 2056437) (lf 2056437))) (node (node (lf 1812111379) (lf 94566925942828) (lf 7231862344203410636812) (lf 1812111379)) (node (lf 101716973625493) (lf 1116987273641295900) (lf 891809490222497840) (lf 101716973625493)) (node (lf 15101272217) (lf 1135006070465839156) (lf 15101272217) (lf 15101272217)) (node (lf 2072827) (lf 9298276025712291807322) (lf 2072827) (lf 2072827))) (node (node (lf 33537319477275) (lf 1080962874132037637) (lf 792711606722494478) (lf 33537319477275)) (node (lf 13624713411) (lf 1026933971449659420) (lf 13624713411) (lf 13624713411)) (node (lf 1013431976714698912) (lf 1080981565829988406) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3244321) (lf 1022418280012775438) (lf 3244321) (lf 3244321))) (node (node (lf 88253503491431971867082756) (lf 126452763508812) (lf 6125012669280108625942) (lf 88253503491431971867082756)) (node (lf 51132458639373) (lf 94563100737580) (lf 51132458639373) (lf 51132458639373)) (node (lf 1958059) (lf 138553498501178) (lf 1958059) (lf 1958059)) (node (lf 3408207) (lf 1022435873407041568) (lf 3408207) (lf 3408207)))))))
set_option maxRecDepth 524288 in
private def p36341 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x203c3b1c8710ec5512e283808a90c721e4431867a943310442578a18a83f0754a0f87668eb721cc3ad54498a5a3942a23cbef06963042a22c3c909d1510ea0d873aa8831dfc0ee47558f6220b43aa543f856e1ec44168755018550f625a8419143150ee07e8130a87350e474985431d7d50e62a285471ce150de77394359cfe152475553b19e423b942a28ebc8e8b4ec43a25433876e10faa18c507285f116c045542d8d8e1b3c6d9542b859e0b4467647c190de1f02a14c6a7284f21bca12c8650cf51ed644382e910f21ed2409c86b1025508e3bd874d90e21d32a10c813283f21ac3bf5349a83e4d24758541f8a8a1524743541d908a1f52a0dc8730e8950660b180f30115505e1a7834b11ed19fe1ee86ea8bf719fc1b585fb0cb9505607a808a8cff19fc34386eca827011c3b2813094bf298452f808aa82329e453d808a8f7f4d843df540f89d21cfe035873f10294ff639e886b100d4fee3a8878b90d61e2a557caad155e022a9e7c0eb01154f360b2808aa79713bc26a48238d9215142358513104620c43eb888d067e179438e53918c7e1b249b853498a8e39ea6a0c2c7058a022a252c33f1a26146224ec49d0d061292689c7d90fba2092684c70127992fae37f93ca901b21bc406481b903633f242cc4772691206e6a78d0910360f946898d2a9037206c6a686231a8e18c43158beb04be189c6a085851a121bf430585ed10b2217c3ea88211a2634ac9c8834d16694e4668f8b34a6eb03dc0454d1f8dfa05ac29793909a27206c6a68d371a2617d42f9853926e9344e40d8d4d0c562fac12f86271a82161468486231a8e1bf43058541279e34ac6a786311a6e153c2a88d1f1a261b241f193570e394f3e68493fd279d4f4e3ee87d8a79f206c6a68d0907ca15043158beb04be189c6a085850c46351c37e860b1a9e18c42f68d3710b2217c410851108d64fea40dc81b17d618949e78d46908b217c422481b9a9e206c442887504be0d3c37e860b0bea17cc3908d471a6e18846848d410b0a1a8c385852b0a5a34ac23b93650a4e344c0b4863d07c60cfc429c5ed27a61f5240dc81b1a56214c2a98d3690a71f3c37e825f069e0cfc0b4881b1a5617d42f984770a51206e6a7885310361f3c12f834f0dfa182c19d86790cee34241f2852d0bda1c6c288540da6f621d2a05c2d128131bf419d47fd910a1ff29ebc58727ad501e30086930a4d50161cf85aca807188c389476f90e21dbaa00c78127ff1cfc03547c990d61f229fec52f16694fee2ab8d1ea7f3205c3e6c82d0f994fce27593f2a7ef13ac2be47378e6e1e729fac8590bd921de31283eb27dd1cc63988876a7e711d426a53f1910a206a26cc63f2715134e26c868b09a54ed60bd93b4a7df191430443e987da0fa401745b18b0e16c29f6c58f0b2608ba9f5c73710a617b29f4c5570b014f9e38585ed10ea221442953e58ff620c43d153e386ce197239ac73510454f8643c881c88c7118c40e53df908622229eec5910b2600ba9edc47b0aba14a29ecc87d0ff3217c3fc53c38c26110c1f18883815a101a42ac58d0d62189c2d147d1a786220a3d3c5870bda215439887a71082221c15385b108321c72399c5870fa21f5439887330f4e210442c82a70b62105c2f6484390de210a9aad3550bd94f5e1cf85b0a77b1c749de82a4a7ab17b441093d390be21629b8c6fb04c205ac9b8871ca7a309841688342a79f1c846a753cd8d6614ec38853cb8a7a1acc38853c9903622143fa53c78cb2194c98453c590364f0e4428874a783217c3d453bf8df20984153871d277b1ea442f888aa7770c9c03587cb0e7f217439f53b986fa0ed2186c03f049a07bc10c430386061a1418653b780a2093c11640b780760a2c05b53b5828e03fc08d81d727671d6c9d8c8730ef94ebe23d8522821303640e941078212041c34c53ad87aa109c23052b38976130c34c52aba75a4aac1e092b2a5234a4493f824b25114a46123824925214eb61e183cd25514eae01e815d011516ce2c785b30c114ea60f78216a74f1aec18353a58b1a16441ca53a3849e093414b52a1a5424ac41df92a6a5430f141e592a084d707cc13553a180a20944045539f820a04a29cec10502ba04a29cdc6550cb24ae29ccc10505fe04a29cbc03b016d1e264398788a72b093402881ef04611fa643887e8a7271bdc3e787d70e6e1cd443a88230a26145433585dd0e154e461a086790a2d4e3e37f86270d621c4a9c6c335066e022a9c5c6f90d961c729c4c5d90e1621d439b87cf10c20cec2f4867a8bb317642ef867b06764e1e432886f0fa54e1629b938389fa15f29b2c4770a6e1c042a89364a7031e7c3fb937fa6be17ac20453798a764de29bec17502ee00ba9acc47b0e024d6429483ef07694dee44287cea6f3157c9bbc70126eb11dc29044638e62221a22ec45d0106118a9b9c3e3080d4d369a68528875b0eb4017535f8c3e4d7a9b8d363067d4d6e2c286a70c324d6a9b7c6ff0c561acc1af8712a6db16342d0536b8ece21ac3a8536983f20aa413c53678e0211ec2ad936587d614829b1c88726c321e43e8535f815a09fa9aec2cf06754d6e0fe859e900b1d344388804a6b30fac23d8528a6af17b4443935590f221529a9c2d106814d464428882a69f1cd4446534d8902120c017534b87020eea9a4c53b0a414d1e130825f17b9) (ReplayFast.packedGroup 6 0x19ea3a1c8610cf517b642d85ec8e83215c2f6406b8e8601aa39dc74100d51ce639d806a8e5f1ce403540118e5e0042395c72b00211cb639680108e531ca400853718c7e4dc23ecc7d90fba223c9de481d910e21e440e851886871bf41a1433d8dfa0cf21a0c6fd06811c2e37b870a8a2b1bec28a45198df61462288c6fb0a21144e37d85128a2f1bec28b459b8b0a166a2cec5850b39167e2c2859e8703014c1c0545b8d5e516aa2fc58f28bd500e37f9402816f03bc05b53b980a64ee29edc70127b54ebe38093aea75309349d4539d807a4e729cfc03d273d08b6028822c84630144118423580a208d21dbc053076d0eee02983ba876b014c1da43b380a60eca1dcc05307714d2e029934a846701441194217807e085a292c7010a49148e38085228a531c0429445218e021482293c7010a4d216638088588e2b1bfc38a40bb807602ea05cc03b017107de2c981f6870b16441c24129807a04a2066c04d019916f62c785bc8277013c09d40bd807602f22d1c58d0b4516962c685a48b77163c2dd45b98b1e16e22dbc58f0b6d16d62c785b4842b00fc10a421d807e087210cc03f0431086e01f821a872b01041ca45a78b1a169a38cc6ff0e311c5e37f87168e271bfc38947118dfe1c42a45c6f72915007e01f801ea91f18842d054078e02501a9f6c05127d94e9602093a4a69f13f437947278e4e00428fec0e307824ff21c1c3b70b220e0c34c50cfa19e464c0c191fc88ff1a6408a880288fb11f423f802e9007180c30080a727b91c7631b85ae883b1be431e841d0e3a4d3c401438188420e041da48698d021a2437547bd859a1be435381fd05d21eec3d987dd110a223c43487bd0e3a19ec2588314a91b1aac37542798c3207f413c548b8df61be4781548980a6134aa43c63b0d8e1c72a41c5930c06086414c547f8b0a161c792547d8d8e1b247665461836a07342c054559d22152475e544b8daa50ce26a86830ddd4eee36a86ad09de1bba8a8c02707da50ca511c47509411bd635694548de71bcc33e86f493d31414a25498f82f6063c87049698a0e1602245c6ad09161a624a4c6ad08ee1a62498c9310326065c8644931a3f2063c89a401f80e6007c10c48658b0606b42bc47cfa2a242a40c1913a8f531ab428086ea882f191422b866086771914228865a845f0cbc181403180621abc197945b0d1a1bb2036c5870c761b3c9dd4031845e263c37b80410b4201b400b807b006208b4a3a8417125625e44b1897d0c2a0984168833b04461b3c31d87d50e66217c3d48968882f01b403d8017045e263c018822d28ea1bdc02085a128c2187420b8945139a2a5412e91ad04461b3c31d87d50e66217c51187a98f521914a3d82a4882f08bc4c7803128c2187416686a500da01ec00b822d28ea1bdc01e80410b0a105c498894904be0cec36787cf0fa62214437887510ca520a20bc22f131e00c4a3081fd0b0a005c009861d0d4a01b403d822d28ea1bdc03b8019007e01f412e947f235a1f3c44288330f3a21d4a3e859f04fe1c2c32283ff019a0ed44ff89e9082e284aa3fc1fd04da51d4117898f007e273c111836325854eee11185ae931f00ec01f8345112a505c4b188ff86aa23fa44ac2c1053d00c6a3f895f0c3a1bdc02085a100621b64352898f134622544978261059e46b42c281fd0f9e2214419879d0f66166c2cf827905d20bbc12483cb055a05249dd5479807a0104a3c47378e6e1f3aa3fc95f28c3518435286f70082168401e88f311fe24548d686150f9e221443a947ea90b1a0c25f86eea8c30b04a3054838e1619ec29584690d5a128aa40c7b305d20c64376547f8e16243c2959478a8eb163ca3a547d8f3a09e4a3dc2a90cb91e8642f87a0a8f313f424e547783063f429aed231235e060c874522f8c8a114c21e51ad84c24d72873d22f21ce060c8d654758da6517a8e6d245239a05ec93954738c8a114c33054718c861972a37c6ad0dd951b623585450a25200642f8800a8d751a48768183246951a60bd818f21b9516e01e803f28b5519e16b869890731bf4130833a8f7320e442f87b8a84b20dc437879ea70f4f043ea4abf90de11a4a1245a9a70e19ea117c03f0b52519c2c78abf00da005c03d8957045e402411189b0a8cf16a42fc865d0082168455486810d121bb4a3382c11241519e0fe832f1311519611c9034a887510c03554638c8a114c32d5461807600fc32e85ff053116a635685a8882f097430c81fd082d517e32185b68b5316a4572545d86d619722d4c5a91462191432d845315154ef637c871c8b5316a42a48a8b14a645ae36a87a789ea1baa2d4c63d0b5226c436582c128b916a602085a1155201b400b807b124216a455f86d30c8608b42db45a98c32004c206806d00ee03344ab801700f616a411787a7136201f400c840d00da16a41da86c704ba18f437c803b007e088c20b93bd04de09c488247a78d8e18644ab825d0c7a1be41a289b104461ccca0589de882f1b1c31e86f9044645ac96284170f4d16862c685a0a8bb00ec01f829f068a0d6c4c482990df2096c4ef871d059e221c9b0833a8b431aac2d0545b865e0c22a2cc4ef09a1515e42f8838a8ab13f4250444b8896076c404885d0f011cf6435873d00d5514e40581d50fb61e129fec44b27fa01aa0abc157011551460a783c9289f076ca1084e6a89b)) (q (ReplayFast.packedGroup 6 0x9a401755058d161bc2423c6292a091f0e0368223108e1f0c18b55bb88ba119c075843e821f04ec087810d0d3156e61d087f30ead514e0709453089156de31485a2ab6b00cc06e872eab670364019804701fa1ce43ad818f023956c607f817b023956be2b88660ab5b1ae42d347b18fe61db221ec37b071910de21b843c856b1cec3d882b4ab57021428455a981ee119aad3c07f0a115696097800f0449568e33e868b093d56863f38760ab3f058c284559d8b7e3b2aacdc08901021192accc3c50e79565e1218037008e050c9ff55958a121ab43698698ab2710a40665591812e05e2ac7d4c709d6117a088c1110d31563607e811cab1707c410c55898236002405747498e920472415c7531055561e04b80b8ab0b1e3c3af5583811e0314058941b0e9d560608d9557026155fe04c957d81e202e223ec3eb0abe14a21d6c47d2ac2134409c83acaaf7094c10c557984aa085aabbc52d0a622daaabac767026155ce23d84d4aae315149b8556f8a8a3b72ab6c101025d55ae06a80d3250555a604980c4aacf038406b915ca38f00d401c8037238d55961e69098a05f422c81785ab213d558e39d882d0bad558623e84d4a6a70f4c9a9555f83da07faaaec289042d556e3d0935eaab303b405e55578eb61d92aaac0e50179554e31f93bcaaa31edc175554f848a4ffa3a4c7490eb955361f28408aa974ffc27255498c7e3312aa3d3f10ee5551669a8f0703fa3112272c81509c9550e3158712aa8318aca9fc35f0e2554f632386d7076216d2a9dc1fd0d4e166aa9cc5eb068554de33993bcaa6b0d2c42e55338c5654c63598712aa5f1b04a13552d8d6a0d74389552b86a20d2c59955298bbe1c2aa93c1fd05d1549630a861d18990fa61f48608aa470d440b594eeaa431c7c78b551f89ea5432a8ec6d70d31546e35c936caa33179c28855018d4a1874a8055178c36392aa8ac095005d3cd636786c51e6916ee35585baaa270d44a88c16b1045543e3699506aa1b1b54a8354bb8d4a52eaa85c47509ad542630d870aa78b186c9e255078d5e0cbc37755058426168aa81c6d70b6d54061aa870aa9ff161c3679426a9fb3c5c38f8f1aa6b319049ac54fb87ce0f9471154f984be0d3ca0554f78e8621d2a00d40103a553d639e8750a9e7181c14d54f185a20cf2a77d393067933ee67d8d490692384a67dc35706a233eaa76c251046553ae0418394a9d3127c24e86b70729539e23a849ea9cb01fc233429185221822a71c75b0e71538610994df8c52169aa6ec25f067d536e1048296a9b30e5c26854d78a5e1452a6ac7790345534e42c85f51a11534601282d6a99f1cd428954cd88ee126aa65c6a90da6189c9c794310b460d7c1ae8335299307c410a45bb8da61bac37684dd066a12dc1cb85b50b7617bc11681ef0b45531e1be83b2a98b141437554c388ea126aa60c53d0e2952fe9f08510a97b52d442854bb86ae1c2aa5cc38d0fce01aaa5bc6270d621c42a5ac735111a4ef2a59d3e128d152c629d8714a927189ca4954af87c64f9aa56c4550b0152ae0b28508a95313bc375549f89fa527aa53c53d093d529625b880d103d528e0ae8128a94307f48fe549f8d5a1baaa4ec1070251526e39d87b1056d4f169e2870aa933092c11e871ca92f1ca43a754958d6e4db2a49c6b126d952463668889101a12dc26e86f2a90b0984a4254878c4e2faaa42c3510e16503419f54838d661c52a40c801104151b69b0885ca8d311ac296943f87ca1442a1dc5370a414f9e37b826106a24f9aa18c6a90dd950161f3851085770afc15d808aa7eb1cec3d882b8a77f153c23d8520a7331854385538984c20d0a9acc25d106d10de2fe8436a6a70df41db534d8e6a14423dec6c90f7947f635394808e67190439951ad809647f28a8c0d5287d129637e84a49a3f1bdc9c4498f8b1a520a4a4c01b22a1225622c9430910b0f9468f48238dfa208a2edc701269917662ed85d890f31b34a0248738c7e4efa438c05326b11c762c3871c90df1be4a43486b8d165212433c701129121860c9898e90bf0644a34485d8dfa46b242dc0472875215e312889490a31be4a36484d82ba4e6219fc6fd067d16662c28598823700d408d45ad8b0e16b2100c0370401080e01b820283ff00dc0ff438d80720e321c7c039071d02ce01980b2815f00cc05740b1806602c2099c047026504c60238130826b011c09a412f808e04ba08fc035023d030e02280c2818b011406240c7808a031a113c049044d08a60248228844b01241124123806a048a102c037040908ae024822a824300d4090411d806a0472425c6fd26a50e8e02583a2874b012c1d243a180960e821d4c04b07510e9e02583a68b5f161c2d7483590f220d23a1c8850e8520fe442883e8e572174395479990ba1e623c6c85d0f191d2642e87489063217442647af90ba1eba3a9c85d0ea5202642e88088fdf21743f747ed90d6212a3f1c86b0fc51e5e43587968ecf21ac3b347dd90d61fb23e1c7dd0f851eee3ee87ba8f4b1f743d247fb90621fea3bcc8310ef120de42f93f48f6f21bc3db482f90de20da3edc7db105d1f9e3ed87e6909f1f6c42848198fb62062405c7db10151fce3ed87f2905b20b442747b1905a1ec23cdc82d0f351e3e416878e8e5321cc39447e190e61f82393c8710e4d20a643888288f2721c43c9467b90ce) (q (ReplayFast.packedGroup 6 0x22ab92c0932dc159aeb358f0e820f1b9c3748106ae471b74274572187aa10a41d9571f8fe601aa14fc2e506510a5614a85f7053d5c763d883a4ae37058c2165719831e5c5e0ee95890ef95b661d296d9071d5c5610a960b04315c4e07680b88a9b035c20a850d018a20ac2a65705828e5c12a0fc141283e04c2b88c4770a4d5c3e3e6876aae1b0344062570b8c421972b84c3d707655c1e3ad877d03b95c1607e96c8ae07025407280b8ae0311dc29156ff87ba15dc284559980965662b7ec015003a022ab7dc1f105ad004e009801b01155be61e0840f08915626a0d9588adef0ffc05856f587ba03d422f437f86fe0e52b79c863108216c2b78c1290d5a041ab77c6d50da60edab76c6470b6d5bae17e94a2ab63051cad856e9822611dc0bc56e785fa4e7204cc09901361822b72c03503ba1df43bf875b0e7a001c08e53f989d24fe419456e3882a031229ac7090a6958061269600adc3104406256af806a5abab6fc37b0b560e8ab25c6252c955b7629e9482adb711d426d442d807603b40454423884610b4304438d877e0dec1d0838d2db31f843f556d78c42518ab6ac55f0a415b4e2578130850303fc172811a84ef09dc2ef8280a8430754a1084e0aa9f00dc0a2804707a2553ab68c02701995b3e11c81ed04055b3612a85a2ad9711d427786ad094158be06f962ead93064cb63c1d527660472b62c3d30866531ab61c0930185217e42f90b702fe4302a9fc62b0d0254fab55d6ab032a05fc7a856c1852e0a7407780b8ad7f12bc7e753a3a74608c2b5ec09d27b95876b48961cad6f180cb5b56bbad46403482682e71f3d5ae60698f88ad6f0a74abd829aad6b1a4c340838709415a8609f80fd025d397e2df8e5ead3b5a7484383c721315196b509465203d5ace173955ead63053c0a38faaad5f4ffcb56c75d02395aae7ee817d1ebd5aa601f803b05395a9e06c96a5812202baabdc58d0b2655eaacec0e301aa3e22768c58d0b1e3b44ace8ec4ad475a8c7d182e11f315a8e17182e520215a86122823f20115a7e01c803720255a761e783cb20fd5a6eb4d819102fe3e4ab4dcfa302f63f72b4cc0d901c23d92b4bd671175d56263ad9588ad2b2dbc2e08b6cad2700d401c8fa4ad135a247af818f1f455a260c89688ad23006c03780b8ad1f59047f5568d85fe589ab45c09501995a260ca8f4c856b195c15a5021a042412411d9034a043092411f9020915b0f5c45656878ed204c2b42cff902f63f7ab41c8370faa0d02b40c2a31f2159062c6858f2c8159fe0a081471f9259cc7d5567d8ef21f5ab29c131289a1382b20d6412ca659ee2e285cb176959e606893feacef2054274567382a659cab3ac74d01851d163a281d4ace7040c09456278b1a164cb1356718b1a163c5d585c1175159be82b86e3213559b6b358f050b963c3ab35c5c10b8a3c1ab34d37b0f65599e829904f07f63d6a8a8c04905464542b32c4290769598e2cb8ff8acc30504098565f8096011c7e2565d8172008c094565b8d121a4c2c7859109ae135421283b4acaf595cb2cc6dd0dbe4152b2bd05b0dc2427ab2ad36310b9594e2c6858f177e17045db5651819210eab27c3412c9b17ac28b564b8586198239dc82d0e7522b62c7859109820eda15ac2a3056922a645488ad011559261ec8394ac8f0af432e5645861e3ed2b0fc03d2c3d590e80f8fb105ca416ab20c58d0b1e58fe5dc8bc70b7e2f02b1ec3d92c6158ee4439639a6c20cf2b1bd0a3200e06040c996211fd63ec4038939eac6b40342cb904eac6758cc8008f69031e05f47d695f71fcd58ceb198f530302064c7a895f71e9958ce0cb818b033a3f44afb8f96ac43428c0c09620ac6303c4233562f8e7a5812b16d0990cb24122b15c0f108bd19fe34486810cfd58a60bb817527b9589e12a8218ac4b1a9c2cb82e8a86b50e4a1a5623a11e42742578fcca35b10448d656219fd6428c0c981971f623dbcb0fc1052c3b025c9ee561b8d021c42b0cc82527a60cf2b0bc6b10e31211e35c8846ac2b15146ed56138e7e1382b08c7ef1029583e0fa82d6ac1b0c34b00960b8c524db2b04c159099204eab03c4cd099e1a62b02c77f03b5580e1288230ac0307bc10a55ff81de4e5aafec30d0b6d57ee0ad8128abf3490487e8183238957de0af939eabeb1604af9c66306ee1bcaaf8d38d0de557be38f8b1aabdb13bca8653c5a8d214b49e246659a82198e33285ef0cc521e62c38878abd71aa4a0155e98ca6106aaf3c47b09a157961d886d709a1578e2a793aeabc32c74585c6b316162c64aefc62317d5576e321865aa983078427b85809617530458586112bb62c6cae9834517d618ac3138ae9162a172c584825f06ba2c1416781fd0b3620cc9bd9408abbb4fac3ce467b906e19eaa56c1e52959576e29e84fd17d61c54305862b0c4e0d145748b152bb22c140fe95db08f3126c24e868b08f2528c37755db962a574c1c395d70b3e127c41e81170f760bbc1668b06aba71a6c58995d3162a1a8c3538b1d160a14f4aecc35d0e29575e34586eaaba7574c58e862717d62c4aaeac6210b460bfc37955d396261a7458d84fd0d4a570458255d184be5022ae7c25f15d157360f7822c857f0afc05c55cb87de0e52ae4c68d0609571e3459506ab8b153c26855c3842618a414b55c1865e1bcaadfc4750a1156f614f829b0412) (ReplayFast.packedGroup 6 0x47160fe8353238959f6b3e81a4b0831864c1d583faec60d02c1ec6130c22304ac1dc2cf068e57440fe9762b0734dec41958378c820f8c9f557e387ce5f8ac1ac5ff053560ce3128298af035dfcbc08520b063189414d582f8c6e16c2c16c261068160ae2e58f04b053183441b577d8b0e5df2c13ce4f1d22110c78c5825b04a34121b0c6b50c560d8438956a98c0e0fbc1f896a9005d609669a84431a21608e05d97890136149ac10d6112f461982292c3eb0a49607e3118710b03b07e417445258abe14929d7c55d275d0bd617a8698b0374d84bf99354b0334d443ce5817807e00f41855815844616c2431c6fd26c2218ac09c24d0461603e31f980eb023118ca02580f8c7a328a059c08f01a202ca252c16b0949603642e8cc890c75fcc431580b8c36391abe9d74b2fa560260cd90d4a8271ca409f9412b00f010401f85a6b00b07bc14c5803822e0baac00c5870c720f9c41b552f8b0e54ba9b4d3690b455ffe395875caffb1eec44057fb8c021a62bfcc3d12a955fde0b58516afeb0b5434c57f38bd219dca04557389ea1b54ab957f186321bc2bf7c18321e55fb61e4954aafd7314c2df8c56afd31b4c2da57e787c620dabf2c7af0ed152be30d8641295d5f8e32088368b7b014402985bc8f3308943cc87688f071e0c10146c1811208c22d7c62f0b8a1b042d757e1a84607523a2c09101b205f43a257df9c06211c67c57dd834a0bbc3db8774af93161cbe4455187d615442925467805600b4a3357db88861002becc5870c7220dabebc54f2bcd0e0636b8380a52705a41a051e5a526063c8f2564fa7e24decb2757d581c2507abe9c11102f15f462a9977eaa8f551c0d257cfa7e2145abe6c17b24a55f2e28b85e7284d5f263669426af8f20bc3a0472d8f1e1cb2be2c6fd103e2094a1393d30bd20d0abe1c03f00760a52be0c3db0af55efe36b945eaf7b02b430f827caf770f8c20457b9a3d2447c0c7929aaf6f187c41b57b58336067494d57b387ce1462bd8cf411e56170479b57af8b963ceabd6d253251e05f488a57ab8322065486557a987ca145abd3c09901715e960c88195217d5e8e07780bcaf435e84bd181932f46061c91857a3a33a06048d757a1a50e476c0bd924caf3f03c4b9c579d8b7e3cfabcdc5c51e4d5e667808ea70a863b62bcbcef71d9e150c74e5795810208542d157938c2609f2bc8cf5d2f123f6abc7c3e50bda20dc9e98821110952fe2358545297e221abc6c7a1106e193413e578b8e6a1452bc4c09701755e1e160975eab9319f4ae454db84ce536abc2c2a90cc55e0e30a86a30b35120e291852509065e061f8802eaeff12041f78520aefb098431d96838dfa5a0abbdc6170b0a07f412e835327d61e749af57798b8201b2bbbc6f90c7e098441b87d510420d0c33c8516abbb0abc12e95dd04f95dd601282672d8143f6056835321f95dce3d28880a85f1164a1757718b7e01b2ae8c2cf068e5742bb1c6a70faa1f4ca2b87b70b361b7c17447bd8b0a1ef2413c6dd104d5bce2c396f2adcb051cb7253f982a24fe2acac58f2b290eb62b083acad8f051cb6356c9828e5b22baec4872bad0e0e0298382ac2b0f44bb1541f8202507a2a6c0930a995756b0a8de88d5f1abcaea55b3828256ca3e1c6cf0f85563e1ec958eaa4714c4a91498f8be2263a9dac03527695d5e16895d082670514099574787a25d72b92c1492ead00861ec802082ab013c0aa428182920a02b7fc0d72e495b8606b96e0adc7035cb7156df87965b7ab69c1452da55ace11c96b2acff053cb3f561d80765872b23c6252c8d560e0689582a983155ca6054ad8ab252b2a62c6d329895486390952089c7056427156f582c65bfab6ac5772de95ade1f596d4aabf08e4aaf56a78be25adab45c17d2d4d21e631c8878abb71884aed555d84a65572ab5c0d72ad5559e0719566a9331b1ca4c55258c1e549238ec6c70e39216e09f885aaceb093c11853d18dfa4f42426c03d1099573606a82b72cea1eaaa70c24d2b990396072968a8d731ae4a7054c787a6531a1c0c3d5070117ee2f985faa7730f4c9dc53a9807e4ea216ac2d52e8d477e0c791deaedf151c28a576da96a14529e6c25727995dae129821489c7132c09d44df89be01a4271561181e202f2a22c6b70b49209e1e486530bae511441888148a6b038c32c8535089a20244134133895e04040994c21ac22138260fcc1f0c863082bb4c047028a1cf2a8dc2152a36085abb3c1ed04015d9635585a2aec7092cbb0c1510e795d7e312865eaebb054437184e8aeb703bcb9c4805900a1122bacc5ff0c0e10fababc2e502455d560789586aea717bc2ff82968f071e3c3c14021808203c4045802107295d4615c974f8f5e1e02ba6c6d509b55d2e05280a30c115d2607a8466ae8f0b4c017541581d6117a0aac15528291efe16883170f7e50222d6c5eb0bca2004422841b0ca616b2200c3e3080153dea5d82cd29ed5416341950490d7134c36a886b09a15d162c8858f0d261a24268974387aa0ed2ba0c49d09361aec9cf55a78106569ab0bc6272c2d5cfe3918f18ae7b0d3c5ac573b86920cf2b9cc097272d5cde3908baca8ab515479057358d161a0c37557338a4e06b42905731827e5632b97c6210b455cb633e84a08223044c088572b87fa067404780d101615ca6286854a8e8b1d14058572787ae)))) (q (q (ReplayFast.packedGroup 6 0x62b4a3d989e9edb1b14239871f0a6e4f4c44798590dbe3db2c2ccb870c7a62b49de8b9730771504bff4f6d8aa60d6c29b84770a461484bc485f50bfa3db4bffc4eb2a5f079c2be4f6d84be11cc1a286fd1eda51ecc554f6da7a6223c3ea86c50c7a62b471a80ad1eda5eda238c71f0e4611cc2388f190e461c7c2398bb726ca3bec6a486a1068a1b1416886fd179205ac19e87d50fa621143e0952f1da611d427597ff0aaa579479b57ff88e61c7c39182d12f8b619466c552fa7a6223c3e9846b0a8a6164a134bb788e61c7c39183450d8a0b445e4876b8e3e1c8c750876b176e3bea3b5c71f03ce11dc29b85530a4615f40b484eb067a4d8cc5744718e3e11cc1a286c52a5e11c469c8c49063e1a8416086250ed6218e322865c8ed73a44c0682d10c7a1bf43ea87d327a61edc3e0888f05d60ba418a8313315a08e40f6885b0ed6393c3c783e30402161430b883704c23322238c47308e21914229978706c511c638f8473068a1b1416897c53076631c44488870f6e1f049b094f128160994131826131960c7c35082eb062a218c01a80fd008e32f40b584712ffe5cc2c65cd2d02d62cdac63d83b0e3e11cc1a286c51a2a0c7c35085e10fa653c442e8cbd316605ac5c345e185a21bf43db87c105d60c5408b812b0bc26304c62c541313b62749de45e1a6924ef42f0863d284e3a1c2358e7ab18311d427584d309aa19f436b93b90941345668a98b31a5960ee1a2853730766216a788169182960ee38f8473068a1b1416887d327a61edc44797f7063e1a8417481f90aa614dc23b862505825c0429080a50c0e17f414c9803af0e116c05c57f78a6e3454c568d2103ce154c9fb57c588e60d8ab1cc71f31392ede5db98b2aa5f11cc13683629dbf171443c4be988ea2fa269fc62328e530562a9970097d313acaf24bb7910e05acb1c49118a5e05ac2ecc3e51dbe19d428b44738e460d141af835d08e61a6c334869f0d42176429d853d17d11766a5b87110c4634fa239c35f0e460d14c6085d9176e19d42398ee1188a2eb4bab87d71c961cd42978ede88e70d141af835d31822edc2ec867517d20c7c36282d10dfa188c35987110a56305461a8af712222434609847308e211ac0b583e5067a1f4c3eb87b70f821cd417582e9062a0c4c28a81ed04721c6c42d876b0eca1e3c394820104ca185cbc74c158a560c7c33a82d12eae1f4c3eb97630f6e1cd417481f9182a54bc76f85a3175154be2d18e469dbf05ac12f86fd07ca187c76f4c15aeae1f545cd8edd1c726214316864530ae39fa5f4c2d1165a2f9c692816b04be5d5c68287d70a5e0f9430f8735182a5a0a5dbc5d90cea11a41ae8723068a0b44aef8be9063e14f43598beb296e182c5db8c3915fa11ac0b58c2d067a13ac3e9849f0f6e600a5dbc7230dfa097cbab983b0fae3bac5db8e550e6a05ac29783e51dbf3054bc74be98dfa2ccc5f48d2917d605ac12f97571a0e182c3eb852f07ca5e3c39a8c158e3614522ecc7230d8a0b4460a85d91dc22eb40b598c51c95176616886c506ba3054c6386230d661c4429585d9186a2bdc609816b2f891766362834505a2176437e975730761f4c3eb94272a5e1cd42f38367319661d476f97f71755632e76e97f71751631e5968d2502d663146824c158d8a0d1416885d906ba1c8caef98c70a7a52dcc658c3915fa30540b598c4af8b0f94be28516b1971c8cbab983b0fae3bac5db8e550e6a63260b597a8b18f2ccc694816b1a0e6316be297a98a5e5ea2c60c35f0e460d14168835d317e6304c61cd090bea154c42c58c1988a34d4bab97630a7652dc78358bf8c463422c5ec1f726f95f2e0b597cab17715149de576383fa1864bb158b98e463beac5bc7d30f6e34b461e831f05d207f4b6b8eeeb16b53c4bab816b187962ce31e8547277962c60f3857eb15f1c8c7698ea1315b18f42a493bcb157309471398a184be6284c33589d8c7e6272c54c5f5314f17f432e54d5a9aa1f5ac52c7231a91628e040807f0671627e12f8b97313e38d2c50c7372f79627e30f80ad30ce0d3413ec73704f9627631e8ca6b137079c1bc5899a76e0de2c4bc6430b7162561608378b127211403644f38aae53042c084f31a81624607281ceb11f619cae88b36b11b1b5c26a588b82a604eac44c35304ba0abcbde588784c20d3405682af28121cdcbc95885b0ce097c056861f0faa1fe43d097bd26be0aa40fc86610b4e11041c3840ab1070984c3d551d8b1e5472c40c16b27a161fe9bd885ca8bf190cb8586d7276e517ac3ec6250cb961eec3b9408b0f30d3ca7c9877a81a1c2ac3ac6432e1561ce549871f151d61c62c2867ab0df05a49e8586d8f6e0ba2c35c2572755617603f82c8ae7f6174b9f8f20b0d318c431e8e8caaa3554443d551d88f65472c33c34d2ead591e12a97532c8d546611187d30f820c4a0ecc87b10ea509c9f8951883af075c03081d8b0b7616c6ff58658d8a088c03686df062554a69b087312a525022c31c5c530c34f44a0e806cb0bf05a49ed585d8db21c94a7e583784c260dac2dc71f1c0161662f093bcb0af1bf412f97b787c65eda2d7c2230b5d61563918dfab0a75d2c0bc5851975a1c8c5d9584f8c1a0abca9d984da84a09e2c25c0972e25612616782eeb08f07f4a9d98458f720bbab34c2cf04be07f41a0966905dd610e1a4834d17cd) (ReplayFast.packedGroup 6 0x151c0b594d69a173454c6682c10c4a11c4be1820f1a1605acc5993d1194d342e7438a710c7a62b49de8eb10a82079c27583790b0231d6196942e8b371ed42ec8349069a11cc38f812d0d8a1f549e99457111e3454c6682c10c4a11c40fc821318ea62cc7138e950d3e185c2cd85c10cba190c74d4c758dfa3a1c7218eef0c7a0f8c2c2861726ce17b23dac5d9069a11cc38f812d0d8a342c44393610bc3154c29b84772e0214840b48c7527a22f7a2ecc4730e3e04b436285d90bc21ed432284532f0e2c04bab93d3111e15645d2882383ce160458e84eb0c7e62ec5cb47b5b18e221c9b0940b04c22c722f0c53708ee4d94c2c888726c253c4bab8169160231d429345d9825a1c7c23987b5214e17843628f6d0c8a114cbc385d9187a305c0b5852f104663422ecc6c5025a11cc2f087b50e3e429c7b684530fae1cd4a3d852b28da63142ec547b8d8a04b423985e10f6a1c7c8538f6d08a61f5c39a946d02d624442f18e3509d615542bc546d84be1b1409684730bc21ed438f90a71eda114c3ea87a11c865e14bde50a7a9e2502c0b593669edb1c7c3ea93d3310a223c2758f6d0a56429cc66862508e2084ca36816b3166389c74a83e50b0a185cbbb8ca6a8db1bf47438e431dde18f41f194638b0a185c41b936784c232f2853d89d0882155cc674f6d8aae5ffa3dac4770a6e11cc38f812d0d8a1ed4685888726c253c472cc1690aa6148a685d36508ee14dc7b68bb718eb189416086070bfa0fc4c01829a8f6b11dc29b87b50bea2ede2a985208f6b154c362853708ee4d94239871f0a425ffc2fe947b2eae4f4c447826d315662b4c4f45e188e61c7c09686c505a2178459b831f0d422edc63a87b5160131d638f84730bc22edc59b86c505a25d5cbb193d31776223c3109463318d1ed6160862528e611c4c6381f90f692ede239871f0bc22cdc350831f025a1b14168853708ee4d94c2c8d0b110e1ecc9b082e92eae07e458088298c4a11c22f0c6c50e3e11cc414831f0d422edc8538c750bc21914229978731aa30f263ac2d10d8a0c7c38f84730d42429c3e987c1062a04ac3db82eb022e1f5c39a826d2ec631d4c5b89112dae3962853d4f110ba05ac65e45e18fa64f4c44785e098eb4f4c4479639310a4ef42a098c0976f14dc362812d0e3e11cc41486a1063e0b4423b8bb718ea342c31284710f666072685d35126f653c4a0581690bca148c2a093bc98eb4d947b6888728da2f7a5dbc6c5025a1c7c239882926ca1a8418f82d104da5d5cb1c87d327a61edc44782eb277a045c2a097012f12079cbdc8193033a43b2414c2d11052632c696833d0fae4f4c39a888f1a2a1914229978717da244468548298a6e4d94bfb8553110e5c0463a936130dd11ce0968bb70d6a500caa084730e4620a45d6834d18892ede2398723025a20a45db8349151a2eb2239c723025a11cc85386b52a82500cb6e8c451dc22eb472597571a262442853c723025a429c4148a8d26de3112238c2c1052a5d4c23850a7825a4e3c39182d12eae20a45db9763151a3c1a5dbcd35151b1acca014829825a5b72239c12d0d6652c2238c297070355fcbc3412d88e60d1438f847107020d6c6248bb12eae1f5c39a812d1dca2444727412d88e61c7c1c08bb71d220d14238835b18925d5c9e9888f0fae1de43ea87a104be2ec439186c50a160fac09684a726ce617c2958e4f31424d7c0568241034a068c0a380df03b61dec3c088290f5e152caa982b6825b11cc38f8381176e3a441a2847106b65cfc36c855f1d220fac23b8c492eae1f5c3bc87d50f421fe412f8bb10d7614842948e4f0a5605a4bc498a126be02b430f81a3034a0aa41208117025a12841c3840b0882198a096cebd151a2a240a380df05b258bc0ed83bd0ef61df4284874d0eb6056408f8009025a070406290a6976f0d1438f8473070211c41ad8c492eae1f5412f8bb12e7e1bf431e8e4f31425edc15485850b0e3c2cc3a8f12870311c438f872308e61b141688381176e4d94c5c8bc9316a05ac3ea87d30bc621143e08ed308ea13ac2aa97c5abca5f1479b438188e21c7c239838126ca62d4238838108a64d9438f84730d8a0d6cc5e8c3d160263560b598d38bc6634661898c589d61554c6745e3a7a6223c3eb873508d615149de85e30a3162f623883810ab21f5c39a84530e3e11ccc6298bd09d6633ac5ed365174a62f45cb852b08d61514a1f8b74b18b114cc6284eb0b020dd433158c58fae1cd42298345317a14ac2ec98c5319f079c2c058c5a6ca13fc27d98c48bb305ac41185d91c6963162298a6f14e21992c5ec45306d215fa1c0c71f08e61b141c098bd316b0d14bab835b316a2c02c5ec71f27a6223cc4298c50e3e4f4c447835b319a13acc6397ff0a5662f2c66cc3d31663092c63cb8731662e92c5ec71f313a11041b48580b13b1f543fc989d1d0e389c1f280ad0c3e101ac4ed3d3111e1f543fc98b31c8602b430f9372b10b4f4c447871f269262721c0c3450a6e62149e9888f0e3e11cc362835b07023db629b8c2503ce154cc56857d09d630c21c0c7d30f821c7c36282d11eda0c54189821f0aa604ac36284730a6e4f4c44798592fa211dc2918521014a17d430385fd317a13ac26984d5070215e2c5ec25f0faa1e842398345318e28c45198e2705aa4d7c0fc98bcb18f4f4c44784730d8a)) (q (ReplayFast.packedGroup 6 0x13f439dc6ad0ddd175639d85d4981310d45adc3d7076d1e9e16098308a4737e42918beb1c0637b46df87a70a5e2d6a3d3ce0d1c0637b42918dbf07ca18ac60486231c121e9c6ef846b1bf2144441087f91c1615646e793c316b5382e7078df90a4614f43118e090e46382c27e952e9c1b380c6f687a71bbe15147074e039bf2630c2914cf987d64de2291ce0d0a4637e24e8c5312f89273e23b943a8a47383c6df989d13a2273c3d38ddf0d5a13f467c8ded08ee4d942a985210a46126c6e78b5b2696572c2a48533266e0f649a2933f0af612bc20881a9034e453a67cc9d10f4e377c364846b0a5a1c8470481e708e605b46e749d1939e380c35187a71bbe14dc6f68dbf16b615149e2871f0e420d141ab83591c16382467c81e7065e625460449cf8f4e377c2ca89cf0a5614dc6f68dbf16b615141f2861b28d21c7c41087351c161fe443f94bb0e423824a4783872fbe10240568c08939f273c4e887210e3e382470581e709fa523c2c183930de6116c9c647a79c1e617c70687a70d5a627638f8e0a8f4f1e9cc2fcdf92bbe617a3d3ce0d1c1e1c7c3d386d51c151e9e6fc8e0d1c1e1c7c3d38e0ab11f0d7ca0154d9a9b2106ac42c6b70b45620635b98778daa52a2c37c4530b0161b60b1808b07ae0f7421b585f9c1e3824391985f1c154f2e23a93cab0cb00940148178b0bf13ac35986d50dd556963b387972b49616604780c28a3b1a64088851d02f160ee311982f8d521c42c0ec28b2eb560461f2861f015a101c1e3954cb00f14dcb80857b3007056c9cf57f7a1d606748d85381815a187c9c057e7804601fc09457c588d6150ca0257bf8a6e3052b5bc4772d6d5536297954caf6b0e1c08b84a2a887510cb4557919a2a000cb0957858a864f129b4c62126d261d29d9d3b302455e0607e96aeaec70f9441b560190aa58042db5647857a591ab9dc18f2f692fa62aa8be8ad531b24c56551d8e025472b29c6c7305d55ce2a79572aa771864a9d56398c4654b2a7bc6a529ed576e2e08f2cabb361dca7855cf86920d345f7493192624af48de819d21e916be853941d0b5d54661689519214d570e130885390a6429a63ac3790cc20cac63a55819d8e30cc3b58d22aa730f7422f54d784c2573aa5fc655207152c640f8825284e4f4c2f48340a8f7088c39946b58d6a57621c0c627300d084e160835b0426570cba9838110ad212ea06884aa8db1cdc9af546380fe117a9b3d78901760fc49ed50a785a220e27cac0fd2b013db642c87178bea1c5a777c26704593a6e1be839497bf4d849f08bde9d2b11dc23e4e598c7a5eda721c61b0c2a2db21f4c64507d134560a29652888f111c20d4d0b8092011c18b4c9b82d65cea612c2970536082401796a9012e149a60bc49f094613ec1ca4bdfaa721462580c61b2fcd2b363219786922311f474848e9872a128a472c2c130e9208e31294728f6b1bf431f8261106d1dae34f82d1063e07f4ae883470e5b61b43e945e184125dd22ecc6fd04be184c41b447388a615642bf447187b6128a0b7c72d040105b6c598547302104b60278137285d0486239871f02422ec40b68ee502d611c4239871f02422ec40b68ee51c9e05acb9f812d0d8a0b443eb85e30e6a3af40b78c49069a24420b6c4730e3e04845d8973f02da619c62482c10c4a218c23981210e3e3a44096847302425cfc38f8bb102da619c62485d90c4a0b0436282d108e2617c75e98ad1116222442287c128e23c4cc328cc88bb3189416086070bfa0fc414d957d2f0d11c69e88cc882db11cc38f812108ee5cfc09686c50faa1f4c3d087c102da3a4432284710b370b04c3e44719c9e2ec41688c4904be0d34bde82a91762393c62480ad08fa5e240e081ab215e33241bc82a306320c4a0b6d3d3111e1f54239871f0242393c5d8973f025a1b14168863d315a3af40b78c4902da0d34c2b80ad30be3d742fa85fd304105be31284710fa61f043ea884519925384c3297bf1e2505b67278bb118920d34c2b80ad2f210486239871f0e4604845e4816d1df639940b584730e3e1c8c0b793d119b105be29783e502d61c8c38f84730d8a0b443ea87d30fae4f4c2f188450f821cd44478ed30a2a145cc59854108d23a8427597c482db1c8c239871f02421b1429b93651d4218f40b6888b110e515c9b0872308e61c7c5e482d10d8a4d943b5834d18b633ec29b812d0aa61aec23b8ac9159a1484b8085f50c0e0fc40b496c1068607e410482130bbe5e0479581050d3e167c1c384a282db4ef4c1d98ae82431c7c239859b0bc22e943628b7507ca048422981e70ab215fc2c0852b09d6208ca5f8b9682431c7c239859b0bc22e945ba85d90d8a0b44c638b871116222444388450f824d840908b010582189458e986528e22f0a090c63d11d6239447488e705a2097c1a3988f30ae0d0c2c285870b12162c0b7816d17762f0c39581e730ea576c3c0875d058a50bc0eb8121024e3e522f0c6c508e61c7c2cd812d0a6e4d94c2c888726c211dc2f082d104be39641a1459b8bb211cc38f86c5069a1ed42cd84530c8a5e1c61e816b31a630f4c408bde8b371ed42ec8349069a11cc38f812d0d8a0b442cd8d0b1116221c9f08c170c4a11c4612816b06864f442f58c9b0a8e329a64dc5150a5e326a612c6fd1d0e34b4721863d04260f8ca318eee982f309461e8c1707ce) (q (ReplayFast.packedGroup 6 0x420abbac6930d025dc61ed849ea8873fe47b08fdf01b2051ca215727acae1c1ab5ec10b2d795a06b409034acfb0974c2754a788ea13ac35994a68bff353c6a185c11a8917de2fb85ff0cb955465e7872517a1548609f93f4a9fb03640a394dd831e074aa6ac71f0e421c1aa5ed73f02314f3e1ee93cea92f0f54045548186aa0d6445449ddaaa21c2a4ebc9c913ca13f44ee871f13c2577c4eb541d8d924f0e235816c93af1c8c4eb538787ae0f7421a4483aefe4df424150338c3a4f0a7a1c3d72c12132401583b29e8309441164f2982920ca43e3875b0f12047c00782029e3f3ae42a28ee086ff273c30086070bea13ac29b8f1708f60dfa78ec62904165dd2784c04f00a6136a1bfcf09093e127435b837e9e2f14dcb804f11a92e0312784c4eb0e0259cc9cf980709a601fc74f437f89d6578c23d837f010e0f4c9cf94bd093d3be6aa9936327113b8e05c80bd0c4a026275dc3fd082a560a74fc3d5275a118421086089cc7014cb934e4d869a02b4a6a8d469c230b3c64d4d47869a537266bd3b909a531662c9823520652f1e31d93868e0f04643838bc68bc71b242f147079e861c1c77c8e1102d6351c62c8e6307ca14bc7268f4106a2186c66b8d1f2eed39363838ef907ca38441af938f1e52335c2c286172eed351e3838ef91c22351c7a08e63313a1cd4298816b07ca630a6a3ce4d1a8e3a3e1ae96dc9c9b398c12f834d0e0e3be40b582cf06821f543d0853d26be52dc0fe8f289bfb097c1a686fb3192187c33a978e9b5318741ac870a8e0f14dc3834c1584ba4d7a383c553182a38440b48bc71cc6534c7a0861b0a6636a43838e0c9a6f0f9cbe29481083d1c1e3838d370cda19a47a194fd26ca14dc60a8e631d3e05a41f1863d1c225a0c1308cd69a6f186c7314bdf8a8a11ac2f18bdf0686221c2f2c5e52779311e23597b2975f5074bb848e5acfa0d0208cc8e51e3a2ebc78b8623023234247714baf9c9a239478e81191dc63a3c6238baf1a6e14ec35a4baf975e02b46fe834d04be239478e8ebb0ff657443ea87a12f264d7c32c81f903fa3c2435886270b4e52dc1c3852b08053a3e4728f1d0232331c7714e5987aa0eda663c62b1a1123965d78dfd06a21bf475d87fb1e3e5484663826111ca311cc578d1f1e221a6c33686a328123c243ea86210f4239340568e5926be5ef474781f9055219142d38661070e11042014f1191ca311c30e8f1f198e18fc6fe8261175e0d4408c8ee31a3e1c2ca4293e730f621d40b483e10ce64d449de85410a5311dc29448e59e3e548431282c110c623926cac2cf0d4a61ea472cf1f2a420b0478888e530ea3c243518d951bfa331c1308baf06a20b44c57987a9e233a3c78f8cc70c7e37f41308baf06a23c44363989f1b2a429c11187d527a616c49e0888f054e10649de589f9bfa21049b0940b1b294f5e36693d6afeb1aec380860107e25fd2bfdc7012ff614a2a8cc6c727792a1e3679518950b57440d1d3632d510466c4f8f1d316e0d7c5d78c470232629c78b41199bfa627c78e98b706be311c12f8345175e05ac1ae8d37059e0d043ea87a10d663aec3fd8779150e2a1431187111c9a14acbde80ad26be60440d281a303f60464b1758a78c26629c72658b7b13e3c7435994031c9a3c5c3088baf314f0f9478f8dfd02d614bcc5d43ed87da032c21f58298b0a60a2c4fcdfd313e62f469b834b059e2ebc0b598a727a62204c5b58a79bfa629c1a0589f988e627c6fe8ebb0e6a62e4c6183e51c99630e30e834f04be145c335867930f5347e33a86690cde19dc68f58bb9d761cd46fe85170cea62eac5ec35b0e06142c6fe8baf06a205ac2988e4d0a7e0f9430d906d1e3e62eebbb8cc68817098419f44038816177420158b7b1563932c57d8af175d239630a861d1e12239462358a784c2331a75dd8a71e3a3aeca908f1e854b18d403682230caa0a92c53cbaf0fae37f4c538361188e619c6ca58a7975e629c3eb8dfd1a6e0d2441c8cc6b14f37f41688d94b13b0d3c30e825f0fae21fc298816b0e1619b41a04ebb9e3e37f46638d950fae0b44c4e8c4727a205a4446863f0d964ef42a098b71dc6629c75d96a91d2a3a3ac53c2c10c4a11ecc538528b16f37f46ca87d7316e4f42c5ccdfd316f05ac5d75387a14e088c9c382a48e5b0b3ca9a834b0d4a1cb2c5ac099016d62be2998e4ca7af18e49eb58ad87de0e12bb7c3e72edd62ae299861b2975628604b802eb13f14c45d7589d84be5744a048d37068a0d3c35d94031e3962561af9482b0bf19e433887d92711210e31c839f0b0e1d049aa88430ffe57a6af48878b06f1aec01f803d06115036a068340b0630d3c58145b58c8616d2893c6fd306d4406893859722015f8e32d865d01ee117a8f2c5570d0619f427b813709a92b365e28acd1605445e8f29116afbf0f542c04d6f9ade04846e555d99be657160908d8caa6f37540908d76aa5f36ac0908e128897053c070844a990718f431f8c82a97b1a0c33e95c49e57098479554afa5ea460c15192eaa87715049c553c384ba4d529bcc2612fc531d631282c106b631d28a7c54726e13cae37c863d07c620dc3ea888b2a6e5022707c7f90eed38361a895d88b531be416885a92815382e2df88789c1314cca574e0381ee11826fcc7231e5537b62a294bc9bbf18cc31a8ca89b9f17142df8f2e9b7f) (ReplayFast.packedGroup 6 0x23c2c785912dc65c3483f840d08325d0c83e4f2f80661e2c7c18f2f209d3e0e3b386890d2a1a3c2c78681047a0c3c114873d026a0ef4253839d1e6b0e0c83e4f3381f63f7c07f81011f4a3f0c01e804f10053cbeb73905f109a4e7480982d904ea557a796c0d301be3df26fcc5f90be2633c32e4c9ba9aa37e479745998b8216fc38340218b32326c34480211b7e366264dcf2d0b3217e42f886811e661c4c6d9865d19353cce2cc8db11e6a326c7998db29e6b3cb4c5e4f338b1a16646d0953f06ba2ff467798411abd3cb62cc836700421a2434086ed0d0217c43898db30b1e369c2c68da100421a542c98db10b8241ec64d82c1058a2ff410b8355060a33ba64dcdb10e4a36b2436c86d1fe520d6c1b898c8247048c02583c529c51a7e01e85930b220274082802e8bff183c30a8f2c8b331a7c2ff859919c220d41ad8c7719222c7c6658c9b27a62204c558c9c99370b342ff83450b321a2434986950d02326c19e8cbf02d2154cbfd4ac784be61ea41ac599163e16645f0869f19c2163466886150d4617fc1a28c9105a2097cc3d853319391a7e2ff835d2a7e1664010858d0b26086c41a900d158e1a7a793c1c702292b1e66881fd17c120d62cc869f063e0084344943119bd1a7e2cc8c768bff166441a8ac70042413434f86890d261a5434085ff1f823c9cc1b8307020606f40d881c703964f747ee97fb1fee3e0c046814d01a6030c6488cbf0e9a05ac3bd81d29e4f3c9c63b45ff9e4e008482686890d2a16342c78681061e409c9ca830520f61bb42ff4f278b1e164c7938235204d3c9e010904d063a0b642c68593061e3f047998f27010a054c10c96a29e670b64010904d0b1a163c2c9859102065a8c10c907b011216ac8318139076d3c9e0de81b1038e3f747fb8f8301a65b0c3a6877b03a604a4b4d469f809e014434f4d439a860d5c1a48e1a9a872f441a58b62958f166434085f1158e350c6488351069a1c4c6314d439a862d8a6a2cfb91f9e16ac7e24d43958e60c434085f10e262f42563d53f19c232441a88b1e90db59147f748358b1e33542ccc5990b1e164c11a80210d121a0441a902310da1bb470c486d8dbe40d234fcfc1061e409a2ccc6890d020084376886d0be2163c3408ac7044616641b3871320f63cfc2c78351178916662c78ac7044600842cc989b1e2916662c78ac7320616341118f270d3e21b416885f1068a20e43ea87d327a6515c3db88810b32315cc1c8d452a5a3cfc5e28da90a6639822ccc3450b1e1634793869f0d261a04a9f835b1e7e351430a870b063e0bac2cc852b2f692b1e436858f0b2608d481a486d8b1e164c11a80210d1217e42f886810dda576c32e82c12f3a21b481186df06ce1c4c813834f1e8d21b6344868100421bb4aed85f10bf21974160979d300e196c34a858d0b1e2b1c11199031e4e2b14b2c876b07ba17fc6a08127061120d62918223192100861b580208dcb63a4581402186ca350c83d86810be21c4ca2e84dd063217e4301858d0b1e19748248f33065e0caca5e9009052e07e40108f2d1e8a1c1c3519783106a21b46d68f350dc900862f88603052e5a3414d832b02ca1a4c2c686812c5a15c401084a2a01316342c98217203e09bcc808c5c9e67350c1b2907b0d0217c438986030b1a589c80f8297288d350e1b296030bf2180c2c685f10b1e350c799836b0cba576c79c8dad065e088cb139009052e5eca799c36b1a8617c42fc865d19b5350e32498ff2f360cbc6a185930b1a0cd410c86810be20d943898f3306d6180c2f882972fd664141aa903ab20b0abcbf558ff8b1a163c66a8cdb0b7e3342a2ec36531fe1a0434486eb28ba576cb0190350be2163c38999030e4a3cfc6d9822319c1640e79e8db10446337ac80cc610e4a318ac7fc6810d121baca2e95db2c0640d42c78f391b5a088c66d5551aaa22f2ac7ec4fd10d163e6c7c8ffaabb75e6c2c6858f0e0e576c79c5565aaca0f441e79092aacb559484f58fb8b1a1644b2458f99fde16ac80358f787960f4484056038b1e164cb0158f58b1e16441db855b076963ce1da907cb1e341f42cb9014958f26e4563822312b93cce2c6858f1e6563beb319006b1db17c45f557b39e5a5ecc6a558ebb1d2318c5818351182163a6c748e1b06b22d8ac74c34f069a2f42c73c7a504fd60e6a9d98392ba163960099396a8ef51dc0c7817d1f255e762c6858f2f3a314ac71c5f10bf2196ac03c58d0b26601ac5dcf6107fa41faa23d44731763542a23d44706aa0d3c68058e19ebe417c1fd9066b1bf512479058dd9ea63fc41388fecb1b7085c17d829ab1b3354459c85311a5d51dea3b8f96b1af093c9f658d5a08a406c1388f68b1a71a8ca4258d18486091c80558cf8b1e164c1628230b19b0d6c1bc58cb848e037c15c58c7a04616ac82858c58b1e164426483b68bab16ac2ea58c3a012165c81458bd8bf217c432e545d8bf217c4a2e579d98c2170462b5663acc63fb2799d79d1e6562ee79981fd18c562e63928e189a8716342c78d42a89351247734d439a8616fc6a240cb819610eac5bc35b042d62be31786331d39629e167834b05d1627e34486930d2a1a3c34081b1035611fabcdc58f2f355fae2c6858f2fd55e6ebcd85cb309f16fc79e579b8b1a163cbcd8f30850f16342c98287300f094c10b57b383fa3172bc9d01b0b2e))))) (q (q (q (ReplayFast.packedGroup 6 0x3f7c07f8133209e007c16c81170d2a1a04184814902361d6c3be957b207a1d7e06f81d2803f08947ef80ff0266413c0a4801f02361d7c3e694432f39170e04880db015d007e1128fdf0266413ca218149022e00d434486930d2a1a3c2c6858f0b26164434082e505c6404c82f803f2af6086400f821b061a0a3c81e8089210e09b48148f6101b60124b5287470e7a5664b86907d2cca11fa112c133209e045c2e182e5202655ec11245c38266045c34a86812eaa3d842e1901306123e5482f96a704ea2baa7cac133022e1a5434085c306125d547ca8ff906ea404c7b086030be240f414c827115d5170e7ca8ff92eaa3d848268133209e510c0a480350b1a163c2c9949704360c34843826d2052562402487391662170c597549782661a5408b8681060e3e54a2ec3691ff1413606d836f20793e56099904f0292045c82680df01b2034c81e8f611f0a55ec01d981d009a070cb5e96bb210a3f0c3e28f94a887092c843504d8266413c0a481d30266413c0a481170efe1e043e487af1e4e404cabd903d048e413416c979ca09b04cc82781172af640f41238149006a16342c785930b22086c1868219210e09b481480892b320acc83e82a3076a10a47c24f278efa1d6cb9242258d1217e42f88681210e1bb432e964082670894a0d8f27026640f41b68ff9209a037c8049087207a17e42f8865d0caa237446c96410cfe4e32804c0f101d63d847c29497011e02ba099d00902664136a218f27031e5d547b05009a88608943ad858d0b2640247b0803b012e5574c0e901320be0b9c1bb8ff9028e046c07d80fd27ba013c7e15009844a506ca4d90091f0a023c057826d300e41348095009a9365174112900920260ddc7fc81472b12413613a904ca9370364099545d85b2589c80982e72099510ea2e8ff9044a506c7ef94431ec2060ca4d83772079526e06d94972d4951767ef94431ec20894a0d81472d165914a4b957920bd510e7ef80ff293608943ad955f1ff25a140a3811b05b2589c809945d28860914843545d9e4e163c2c883bd00ca421cb8683c528ba41f43b483b50ea6103421495691f09526e024949aaabf0ddc81e95db2abe591607f82250eb6061408d82d905ce589c80955db82c23c9c078803b044a1e240a5813f21023f0c1ee93a102aa40a412a901306e6417c13796b2a8873f7c07f82250eb63fe4b42814702360b64b13901305ce417ca21957986e240f2a4dd6032051510e01a8ff9028e037cb4294009e4f08943c48117006a1a4c34a85930b22580c81480491f820dac81e823b06da3fe40a3949b05463e140269579288600ec04a8f27005d510eabc836d2c0640a41b5903d04760124b4e80351ec2525ca21557986d640f4b019029006a012411287891f8208ec1b68ff9028e526c15181c11f09526e83f86592d3a526aaafc37320bd525e2c6859304da09c4abc9012a09b0dc482f5009809a095c112941b0b1a164c01f9627042e557417d82d904da3d8482f819b2b125a9409f8fdf2d7a3f0a7e0d07f0b1a164c07180d701ba40f47c28f611e665574804905f202609b4b594225ac0640a48268fc3027e089401a80490eca517439c836b1f8240f2a2ecfc30b1e16441de9087078a41f41db84a710b53cd61de86890d2a1a3c2c7868121020f0cb2d8f34a09b41341b5903ca09b41347e0c0df1f814136814823b009200d4bd98739028e3f061b68ff8850f03840ea42258b1a164c03182390476404c81e82872aba08947b047c5894e163c2c884ad096a42045ad907c8457012411f8738844b417c0cd877d03ba04ce1bb8ff8800b3e94c6b90290d2a163c3408319000a55ec111901306120b945984005847a01242c685932c8a00f4b49904d1f82576ca4b8ff901e6056caaf822b28ba0c947e187c50f961d8c3c98225000a07b49ff901304a655747b080d11f0a013434f93cf01163f7c84083d5026641f2a4bd04d2bb63f04b49823d009216342c983270f8a1f2c3c98225000a07b49ff901301b255747b0422bac8a054c027904d2bb63f0401e823d01e6557ca2e83250f8a421c3c98225045607b42d5901320fa094ca4b55db829a53d61b78ff8a09b5a4cb22803d047a012430086030b1a164c1878fc3009e040c9ee904d038e06f40538ff91f0a3f7caae814d2f365b0cb4f94f4a8bb41fc18c86950b1a164c34095db05b2517406e80d71ec23e14aae8f3306095a4e18c86890b1a163c3408fc12f663f0c18790870dda367c2e18da2ac8b0c64abd9645061e3f0cb4997b3ae1a421ab49c3192af659141878fc306de3fe4bcd8fa520260b940a49693047a01249ff87cb2f3b3f04194579b81a6071c7c257838b82421ab86c3bd31ee0f14b2cd8c520f955ee34a8681050e0c1cabd56459f4a052411e901303da0b9411287930f8a0c8aaedc23d2af6404c0f682250f261f14aed8ff92abe59147d2814906455916abd90132bb63fe4aaf823d03da08943c987c52ce63f0c0a18fc10649576e83f80e1029a404c0f6969f047a012411287932d3a1cbaaafc2d92af6404c17094e386ea417aa2ec23d00920c943e287cb0f2608940029447ad3a4ffa826c30f204f06c47e15009812a57fa7e0c6df210d3cce04a80b69e5f3e1406880a9008a163c2c9800f1e6606f40e281ab1f8642147fc80fd02823e947c187510f2e3cbc11a90289f07) (ReplayFast.packedGroup 6 0x1bbcb998ff88ddf00149ca8fa4803f404c171800f000a3e9434486810a363f7c00f84910ece3fe40bf905f2dd61bba3b3c4910d12541cafd401f801e0b8c28d8fdf003e404c3448681004655f47b0817d03123fe482f83730dd9007e171800f000a3e942c7859120fe40a47fc94430a363f7c0d9855f036e15747e183bb1f0a040483e96ff0ea21d9cb69801ea88700147d2907f05c6003c2fc86010d261a048418527093604142a5961d115a3e1421c98bb20fa1044710502985c600147d286010d2640a48418527272b065c082903dac3a3d82814c0051f4a007c80984dd10d1409eaa79676a02704640028fa505c6003c2ae9013061a4202809c03d0c021a4c0af850900ea1244b148526a01316342c7966c9e5f040c9ee45c38e3e2ec2171c5c305c6421c7979083201259c42c6858f0a623c4c2e08f0aa0133cbc3c64fc18b1a163cb4a4f95832e2daa797c0051f4a124484385c30dba42022e1cf2f000a3e9429f85c302313cbe17185f10d02420c3888e59aaee2ec42978e4e963306fc401482b895e2e322e1c6890d021bac2f8868109221c42171c5c305c614fc84145c38be21a0441587132a7e0d742e1482baa7e30d44158f61015a38e2415d53f0bf217c4b0897a3304241fc81e86591dc10b8e1718b9b1dca14cc71c478d8be2586a2e1caf50b1a2e742c98b2b043607f480942e38be214acb0d400f8c021a4c842800f210614841718fdf0a1a170c7b0818b1735170eb81800f0bf218043c6843b087e0f542e186930d02631424d478d9f0a003c84286930d02170c24d878d082a106483f907d07ba63123c6d085001e420c1718fdf0a1a180434985211cfd170e842800f21060b8c7ef850d0c021a4c29085f10d02073c1b4905f0e3206343848ba485c71804349800f0a4200147d2810505c656447b042e3800a3e942a580a905c618040078f85210642142fc907f087662ec20a8e2085c700147d2854b1f0a03440079083210a0b8c07a80f71ff240f40cb8f830e9e1d34a0d877b201207540a6904e85c700147d282e307ba1804007854b1f0a034404790830bf2117c206843f318a3f0c062874d0ef6170c3aec1ab1ff1170e0cb814103a90b8e00781558d261a0424d400fa10a003c0579081064a00147d286890d261a5434081550a165fecbaa8f610a960b8c7c2454b809a1a7a192c4a7095604cc83e42e3a10a163c2c882e32e8a39c41dd841920f90b8e842840d1f0620ac2a54155815e42040079085000a3e9401e86890d2616342c982e3094e1354784974509a2054c081842907564f747c280450a7e54fcb088f61006603441928155042e004c7fc901301ee053c81e908704825c34b094325800a3e94b3980812c72119a186c6dd210d0b8e840813320fa12ac29f8b8d2a7e584408d8f608267163c2c88e58823730a40568e2c815f00142488fa4801f00147d280af1ff241fc3448693001e3f7c082849121020f3400381a71f86135468a8a3d056a1a7c7978f60801f00147d2907f210a00f40b484912102046c007880f0e9a1d8c0ff8fc3009e040c09993dd012a0234b718f8483ff04043e28130826700f40278103035e200a08dc145204d02be0028fa5015e032e0a7801e815f41fc07080051f4a076c3bf8813001e007e2489080801f41fc84280051f4a0f3427087c5000e040c7e14007a10a00147d2803d0bf218042c78591094e1f142558fc320fa013c1dd80cb27b90016007903d003e3fe406f8133209e001c0029685029206f40e281db1f8642143bd80fd0f8a1d8cb30401f800e00140d58fdf030a0da482f400f800e00140078f61031e066ca718ff8801f0dbc00380051ff25a140c8981d20bd001e099904f022e091c121903d2af6404a002c01f20fe04cc8278149000a3f0c07e800f1ec202bc08d875d000e1e347e040af8266413c2c6859305b20b94171901320be0a3c10d400f800a3f0c07e8047003e41fc099904f0292045c01a858d0b260374003811b05b20b94809957b043640f4843969d04da195c9fa4007808e04cc8278149006a511c3ae4005803e41fc099904f0292045c01a86950b1e1a0402782251f2a1f2c3ae9395000e3e1402287390f1202bc809830905ca0a0408d8fdf01f6003c0ff8203056a3d84138903d16620014bc18324856b164c2c8803b314102be00f907f272a00d41128133209e05240038f85008a1ce4a0d8f950eba013c08b85f90b1a17c42c98591007e55ec81e82b505b2046c07d800901fe00bc7ef80971ec202bc13693a9210e197c814865705462c6215ac133022e55ec81e8045209e052401a858d0b260c3410d9029210e09b415a4007803e41fc9ca8f950eba08940278133209e052401a858d0b26510c81e8007202600fcb5e8fdf01fe046c16c82e3061a086c82f9029210e09b4147822b1ec2506c2e140079f2a1d74a21903d003e41fc9ca8225009e04cc8278149006a0b94140811b1fbe001c00796bd0e7200ec3c48f6104e207faa21c133209e045cabd9013050206ec7ef539581c60384a7a903c9f2b007c83f878d1f2a3f060718fc1207a635c8144f95806a007c83f82250266413c0a48f9527fd4136b818f609f2b01248148133209e16347ca830d20260b944554f95822e1a542c78681272a0c22112c3bd079a0f04b2c9080803f04cc00f81170d2a1a04183945d044a)) (q (ReplayFast.packedGroup 6 0x104406540a78c0217e405f80a7037210fa053c6030c02029c02086890d261a54347858f0b261a040299353100604e41d6849308fd003e05f80050bf218042c798fb001e14369dc93530ac210ea007c2250372003a0ebcfe71f5a3f2cab4936b10b5032e0658e270a62387a065c52f0a663a1a007c601000a63ec2fc80bf08721a7c34486930d2a1a04bfd80cb1ec2124c24c84d11f4a075c7e196ff0ea21d5c40987db1ce6426c286800f1cfd39ce2c6858f09565ca47398e7509be170485141d783ae42327e1d093212a12ac2868e6e9f4b1a4c34484d10c0217e405f84391fca3f8425585791ce13d8600280cb0c0263ec2fc80bf087216342c88f610a9a3e0a7c2c3691fb9201640296fe9f071a04349849e9ec31a5434086890d265fec00298fb01da17e42c685f10b2212342688395017a54fc3d4865b00423aeea6a9348819763ec0768fe9211e425c75d907701963ebc01a81872142123484e80bd214a052c147828b203a411c12086572359032ec7d86950d021a2434997fb0c0217e405f84390d3e124c24c90a10af2032a75dc185031a3ebc24c90a08d3f63ec2c7840d27721f142c7840d277263ec2c685911d763f8c1ca83db0d3e419c0c2818d1f52126484a469fa132424c36e90890d1217e434985f10d020dcc0d983750de23f1c26b86610d3d3aee2c7840d277210447f080ed0b1a16441ca80bd0172021c0118ebb093204a4846818d06b6418a75dcfa7030a0da483142258356089250cd0a1211a12d47e547c5800e1d7684b8411211d0c96b118325095612b47e24325a11612d47e442258eba089405f80050d1217e430086930b1e4014c7d843b1ffa4ee420a8ffb064a12347ff84d10956160473847678b1a164404b94eb01710c962c793b91f2e63ec80286010d261484800819d1ea60c94be093a4856b013c15a43258d121a4c1928a1f09b60ad608582b48ebb00142c685912c9206b400287458b1a1644186854d87b60e52186d0071ffe3ff434485f90be21a041864225817e001434485f90c0216342c886810926126411298fb0a9a06b47ff90011ffa1d14b0f8f53072a06841fe83d31fee401c21c8ffb2dce10447f986f10dc638923a2cffd1ffe02fc2fc8601009e014c33f8fb5087228647fd46efa1463f2c36e869f895e3b422a6c1ab20090896002822531f615043008499017e17e42c7843b2772001c24986930a821a242c793b909a216342c98591213642342558e75072a022485185ab046240c2112c0050b1a1644b248224864b50d401042258a821804349852b0a42001424980bf0bf2163c21d93b9000e075e00780cb9c4214bc73f400f8a8214ac2bc4007882a106484440058bf2180434985f1000a3e9400780072106032c1128f8503ae3f7c0828325210a14842a68ff90aee13ac5f5907f08761054b0e802131764d2470f853116c915362fc83250196003c2a6802103ae3f7c00390830dde18043498521210a08947c284eb026641f421f841916f615145bc454d83ae3f7c00390830dde08947c28325210a00147d2810520fe3aec81e4325800a3e940eb8fdf020a032c0039083001e15b47fc86ef2c3a0c920ebc2251f0a032c0039083001e15342b6856b115a3fe483f907d0302075cb7f454d800e08947c280cb2106163c2c890850a9a3fe40c0869f07ba1d14206841931e51d16069956903af1d340eb469f800e15342bf800e8a9b001c84190850a1a1a4c30081690a4e08947c280cb001e17e42f886810aee41fc21d871109fa10542a68e850e3e3a1a192cf61044a3e1406580072106003c2b588ad20fe62ec83e84112b05089606580072106003c0028fa5009a1a7c7ef8225064a3f0c3ae90850ada3fe40a097031ec262ec3a2475d8eba001c02680051f4a1a7c7ef9083031641323aec007210601340028fa50d3e3f7c2868601044a1a4c293970331762da2192c22520fe01340028fa50d3e3f7c0658007210600f408181c927ba421404680951ec262ec0c580dd01621d2c40596f920fa0f5cc624225844a071c7e14225801e032c2bb8ff9009a00147d2869f1fbe15ac84280072106060408087c52cc21d8c0ebc77b03ad07fe257941e81970554003c0071ff206c40658fdf001e001c7fc8573210215d42b490851f8605140ff876d103208941b6904e81971d74003c0051f4a1244840800707a2421a003c0051f4a001c7ef84912102152c7c280cb001e1d9c83f85672eaa42147b083251f061d4479ac81309c11d9e0028fa50922110484086890bf217c43409087061b1bac32d80af8dba02ba003c0cb001e001c2b3856520fe42041e680e110560c342744225a10241fc1e686e109d102be3298706800f032c84280af21021d9c00383252f360894415c8132c09089618684de800f013c0028fa5007a040c9ee808d210a41fc003822501c2138440788130e9a1dfcb7181d51f0a05f48264767a10a02bc06581d11f8607fc3b68819210a3f0c3e29081001e160479a830d09cd032e00280cb1f4919fe344869305c7013c02984d6803f0134a8a400f801e0b8c2ae80051f4a007c7e183df8206622a00fc7672102003c171801f0aba0f7cc7a882b20f90f7e809867f0ece003c171858f0b22157c1dd83de8ecf02bc0028fa505c61a4c3008527003e00f42c98591119a4df200fc2e30c021a4c00f90830a4e) (q (ReplayFast.packedGroup 6 0x3cbe02494009c6b02dcb46873f065e59023a2c04f1e5d1cfe00298fb2aca001c02085930b22427c3a2814f009e040c73f802f012a3e4205bc00531f6559400380410d1216342c785930b221a043788fa3202a02dc39f90272c82013c0818feb005e02547c88e351cfe557482498132d011cfe00298fb0bf21a542c685f10b261a0439f40b7a02a0014c7d85f90d2a16342f885930d0202dc39fc65f2aba0c1408dc28b2f4502de003800531f602dc057c181015d02de80a80071f461a2434086f1000a63ecab28feb1fca3f8c7f38fd90236066412587071fba195c1808fd71fa602dc01b80951eea011439f9746a02b001c7d186890d021bc480e800531f655942c685932ce604a48159027202a40a410d828f207b3f9c0cc8fdca04f409cb47502b804663ec2fc86030b1a17c42c9865f016e5574b6095fea053001c7d1800531f655942c68593202a06040bf821b051e41ba813d6410e8b001c002858f1f9e1d14a0f84a726a54076002858d0b22021c1ca5015800e074400280412c6e405480e81811fca3f4c8138fb2a03b426c80d90271f95405608d81812cdd404e353984683ff07fc7e3500983ba3fe6ba782b29fbf3e147b78f671eaa053c12296129f8b037c06c8f589f87053c0a08fc89f5b012c024902a9f4b42641fe8f6e9f47053c7ccc14d20a93e1601b80331ea939fe0228007000a163c0ea877b0f021d34ab4840d277239fc9ff8037202e5bfc80a4e7f846e4fb4a324e35afc25b0a3aec0e12d711d5e01a80371f311d167f590991f9e5f540ebd09f2d7e424208dcfe51fd61b8c7ec411596ce38d42988e2a814f040468a4007800e00142c68591014e59243a240a7800a1d740eb8f851016029c0db8fa51016029c24c80410d1217e430086930d2a1a0473f84d1086a00840d781a9022a0c94bfd87571f4654fc08d4f85800a075c7d2880b0be217e4002865b10d21a242b4802131da1804349858d0b22273c1ca83d309a23e127d2c80b0d261804b9985f10d021c447d1c6890bf2180434985f110d2196c05381b7035e39fc26d80211f0b10d47134f838ca658b2057c5f10bf2196c4349095214602bc84d41158b26164408a475d800a202c3ae4ebb80423aec7c74115809a025401786930d2a06bc0d481149ceb1c846cb475d800a075c05381b7014e17c42fc865b10d21d7430080211cea39fc21a94d51f065cfc7524f838be217e432d86810e260dd45c196412c593d8680481189cff1a24349858f26a606bc26a4e758bf20084300858d0b2239d428684349ceb63b4434875d170a1c7c5c34e738e0e1c8476b475d8b1a1644b24875c9c4f16342c78c9b29aa4d2484e90a50dba166479d4b7f809a35023aec75d1017123424984488ebb163c20693b90eba3e4484c9091081e06dc85240a79f2217c42fc865b10d23e2c0578f88801f1b743834007800a003c00380a68ebb1a2434098e30dd65902003c00503ae163c20693b9000e06e43ae4805a132104484847db91c60484458474b811e57321d6c40d2869075ec7d8004814f163c20693b90b1a16447fd841103ad003e00780a707591a7e2c685910a1b0f4c1ca43ad800a16342c89649000a02fc2fc86010a1a10e484885f90b1a17c42c783ac8a1b17e4300858f0a19029e00780bf000a17e4300858d0be2163c1cb80a731f610e484c83ad97020eb45bf454d827e5e02186c3c32ec1075eb248ffc814f003c2208601072e17e405f8439014e0e5c2c78b810b1a2dfc2fc85f1200e63e42df8b8331ae197a053c0a70c020e5c2fc80bf088210e406b800f000a153434f874b03ae2de43a586010d265ccc0d985630ada0c320ebc6890d26129c0d681b309ae124c0eb474b872e1a24349874b16f206c426d474b8362286234fc0ed091a02f4a9f8b8710d2008438f8b848a9b001400780a70c020e5c2fc80bf088210e42a6869f091a06b4344869309a2069c1928b788d3f163c5c0858d16fe17e42f883ad2145153600283970c0217e405f8441087222fc0208803313e0e5c34486930926040c26b8b7909320c3684d84af1f9502c61a7870a814f0e5c1e0800f000a029c18680b088931a4c2c685910d025dc41ca430d8c020e5c2fc80bf088210e42c685f10b1e2dfc5c0830d16ca0ff47b783ad8b7e196c5c1430d8a5618041cb85f9017e110421c869301da612c293822596f62d9405e852d2a7e2e1a058c6010bf202fc22084390b1a16447e880b1117e587c2a6852b1f0502c606b8f53011e0ff4058874b10161122053c601072e17e405f84410872029c29586930c0205a42938225170e63b45be42258a5a2dea053c3c101ae2012007c0050c021a4c112800f014e0c34800852731f63ff405f85f90c0216342c8839501060f4c05e84391ff654fc1d6430db1f6123418640a79fa23d4ca3b818b09324002007c225000a003c05384990d3d1bbeb2b81188d3f1bbc34f4757a86a3daa377c3690dde06140c18f5e8ddf3d340c48fa28d3f3d4400280a709323e4c0cd8f84814f02fc020858f014e4ee49d28075077a0f641ed9775100603ec08187570be217e4340871131fa196c34f86ef03163d3c7b18f67095e34523abc6930d12135c2f886010a4e1a04c7187110f521a7c377818b1cb23d3c7b18f67095e3aaa377c6930d12135c84686ef21351a7e34986010a4e3f847f18fe7075b) (ReplayFast.packedGroup 6 0x3e1c00282871f22164c2c6955d1ef2165c01d80cf0b1e0f743b38f7331ae3dec2d58a97279a3dfc1878d9a8ecf0f7400280d3012a1d5c7c3837b050e3e442c9858d2aba3de42cb803b00ca033c0278159279a022c7bf824f1ef616ac11487e5071d08a60f6806500c61e6c3c7882d04525b3c18f85d28eaf025406782fb084a1d5c0698287012a00147c885930b1a55747bc859702660f54253806100ca018c1c386930d0263147c584a109c2054c0818129102e584416c878f04da08123abc1d10e7f561c0e7469f88520bea286c69309451126002838731e216acc6142fd8d960b445ef42fb8b1e1644ba142b58f3204ba143c0df01c23cb47e29041012b0254abe4007846e0924125824505f640da002c0051016001a112c0ff2d8d07761e093fe815f0f149ff4007815e0774143800683ff16342c990212aba5192003c0af03fe08fc11281dd000e0ad4b0181dc85f7180c2c685f10b26402cc6d9626856b019c03182370b1a164c7cd8f5728ca589c10b82d904da5c620ffc225015e019c031823703ba001c2c685931f6207fcb13821705b20bec136907b03220ad4b8b8f6e856b0774057828783fe16342c9955d2c0640820ffd60328c902be00280af093207fc7d580072d62077415a8757000a63ec84980e12aca14347f282870ece3d9a143c1ff000e0014c7d96b11f56424c07082b5006a427c84595990efe53720ffc1dd000a63ecab282b5050e001c224869f0eae053c18c82fd03fd1a7e057800531f655940ee82b50b22163424c84490d3e0e540418757050e001c0a787672e0602e4046873f006a143439e8fe11eea1d44b70473f829e3e9c7c98f712dfe1cfc3a8469f8eae001c0a7800531f61a7c7d480352c250bf601a803700660bf47a64757ac063eb239fc8132e451a7e003814f000a63ec844804b095612bc84b8fc7037e3f8c28684991f5114360bd875688930014c7d8007019e1d74b4c83bd812a02e215ac69f00090a1e002858d0b221434003814f000a02bcc7d82871ede0ef484c80e12aca4244025803328010a1e848804b000e001405798fb213203840a7956509323ec401a82b483bb001405798fb2aca001c2c685911f46112414381dd213e42647b780e109323ec41ca803507a6424402582b5ac261ce40eb875b056a56c47f541dd800a02bc2248287000e3e8cc7d95650b1a164424c81dd20aa414c7ad8f9f01c200d41ca83d320a2012cb098739095e1d6c7de95b1056a3f620eec005015e63ec24c81dd08920a1c0038fa32aca2a9439f475781fe5aba39fc0af000a1264c7d80070e7e03843ae97031ec9077634486810de217e42c685f10b1e00d43ab8fab2af61b8c32f81dc954b00140578449050e1a2434086f131f617e42c685f10b1e011458c86e3154a2aec32d859896333d9cb818f8a8e7f001c002873900d61d6c40c97471f563d9cad887671fc9112639f82490496091481b844920191cfe82d82470486412480f8449893255ea143c00701b2001405798fb2aca0a1c1de84992dca3ec21dec007000a063c24c8fb0850f02bc0038005050e0ef40c784991f3d0ef600298fb050e001c06c80331f46559434f905100965002143c0071f46001405798fb2aca0a1c1de84991f550ef600380d9006600142c685910dc6143424c940f00963e9a143c0070d121a04378800531f617e42f8818f0cb65902112c005093202ba0eecab70b322a82057c00531f602ba0e4c2490482091c80f968d20b502be057800703a207240ee909b1ece0ff42c18f9483bb001c0e480e1000a16342c880af072a0f4c1de80870892053c11284e1102a204c3bf81dd050e1cfc0cb818103323d8c7a88f5f00964e7c1808fde8e7f3da4846803302fa06540258fe720de4ffcb73824b20ad077600380e1000a16342c8839500ea0104b1081dc844b001c0a781c9000a16342c880af072a0f4c1de8089010e01d422480410b1e0894b1090a321223e945b7839f28a508963448681044a092c12282fd0e7e1bc482b819707fa3f045b9473f8b1e164cb46823128c90bf67aa968d1eb5089625382fd0b1a164c11280331f0a5a3410c8f5b05b21b8c9fc42fdacbe040c09d4225829e03840ffd3ff102a5c8a0e4c0050b1a1644057839507a60ef403a8449000e010484a90931eca4264844814f0066065c06c804b03fe0894b0984af095607247e38b19212d0896125824520a65a3480b41c9895e12ac7e381c9212d07fe082810303fe3f8a057c007000a63ec05797030eb902be3498681093e02bc05bd6912c3d02be80e800531f6559400380b72d1a0894b3f9673025240ac05790270db21cfc17e8fea8e7f0014c7d9565000e1cfca20881309d23f2480c8047006e091439e40af800e59fcab281d1000a0104b1b80af05fb163c7f28fd31f6600dc12280472c26129c25793531fc1089605b800705fa089471ad03d030205fc83742258be202dcb4686930c02149c00298fb2aca001c02085f91c6a197c12b80ef1faa39fc0a78fc32126426c0278745275602541e98f8b0872422c20882249cff17e42f8800531f6197cb4680071cfe3f74a3297031ef23cbc7bd4fdd84ae4fb27eacfeb1fca3f4c0a782451e5e635c7ea4fd7808a5002797c0371e5d38d605b968d000a63ecab280070b1e164c71a8feb1fca3f4cb20814f006e091419882311faa)))) (q (q (ReplayFast.packedGroup 6 0xfc02086b70b4f18842d3479b88ee00f402086b30f35202e1ae822e8d2f1a5ca2d47c78b0a50a23cdc53b09451e668dc90f1030648e23cac03d00821aecc1b869709451d76b0c85128eaf46ecbf7923a8d830d4c0b596688d631aaca6f44db8c42136a34fd0c1236605f48d045b3829a4782224c2cb0891155630e8ac68a9728c42a38a6e8a1b54ec1a3984c89b71c94568447d8e4a2b7a232c03d008213ac24e43818d620e02224c2cf106910ce7fc81da877b0f4c74d40a1819a009c012809f014216cc36083b486eb03ac1ea84292da20ed2143c033008a59e20f6c489092a1a62060cbcd015704845a6401f8e422d7200ec1e70c42114c27994728023007404a80111f6a02ac00f8fc701ae038c7b98fbb2aaa3f3c344868106ee0b043768f60803f007404a80111f6a02ac34486930d2a1a0400f97552ab25c0ca9f8f730a7e0354bfd8fbb0abe0b0422e401f8022007400f809500223ed405581ed06ee55547dd80d51ee5007e7e786890d023ef437686df0231007604a80111f6a00141c386930d02030400880ab1f8e035cb818f72802300141c386930d02004400f801d018315d4143401d803e02acb0880c1003e0044055803b000a0e1c34986950b1a164c3408375077a0f740b184a30866557414582bb060a00740944433819e0ef400f83dd0bf217c432e8466877b05541bad53f0156007cbaa86950d021a24349853f2ff606e400840c1803e00440558005070e1a4c30185f10d020304a9f83752eaa15d41b9853f06ee11f414b96d52d1a12821bac0c103da0042143c577093507b600283870d26180c2f8868106e60ddc14b968d0945030600f9611015501562248004803f00441b781b52b3a3df406b9040802302ac04a80cf050e02542198fd102020dd404a8fd1015616342c9801f1eee03540498ff12aba3fb4c6b83bd000a02547fd837b200e015403180391fde63e40f680110e521fcc3ca96df0182089a219c095015610ccbaa8ffc88930e1c340850c8867025406b81c11eed0ef60e7838d884a0bea1bac023019e02e405542879ffa035c1de8f76803f00ec2c98591003d02ae14380ab01b603447be8095036a3fc2055c75d01560c8c099828701a2025400283870b1a163c1ba98d706ee3ed47bb8fff200e63e47fd84af1d82598c0e0968d28ee2e421bac75d01560c8c099828701a20254344858f0d021bc4c6b837508920e347e48fcf1f7a351421944498d121a043788ff30b1e3ffc80398f908671b8c6d1438db1ae1a2434086f1064604cc2c796571b46360481784af064a06dc7c34375b1ae0dbc43643238d121a4c19184d681570a1c06d80dd012a0dd47fe904106ee1a24340828701ba0dd406d904131ae40b47e385f90b1a17c4829830f213202ac376865b0dbe16646cf40ab850e037406d904131ae40b47e3858f20a60c3c6b480ab168d0dd621980cf07ba0dd41c698bd08c90e360028375050e036c0688f7d0d3e40fc1bd8fbb00ca10342159047096a0e841c687eb07fe02ac3ad90452e6212447ce43758a96058c219828701a2033c002858d06ea1a7c7b98f9106ee3dfcc6b8f7b061e112473182531ef2165c6c84449800a163401f855513450dd61bb875731ae35141ba84db1f223e1c2d58f7a86eb635c34a858d007e00f4c1b87990892631c4bc83752d451e6634a9837007a00fc81a964320b60c3c4af475787ba1a542c6858f31ae0ddc3ab84db007e00f454a9837134e25f4b218005070e165cc619635061e3eda26dc04d02c60f7434486930d025064376959f09b62dfc215959a8eaf00142c6858f1ee63e447bd8f7f061e26a46cd89a70b2e50641298f788aab165c7bc454b87ba0a1c06d80d1012a033c00283870b1a163c7bb8ff1009a1a7cc6b8fef31f2152c9e6803f31de2a522a5d0071f6a1a242c786811fe61bb418786df1b4510ce14380db012a00142c7843309d6152c2bb81330ae215ac7da8ff11ff6400480298d7096a0ffcc7c8e2e88670a1c06e8095000a0e1c34486930d0210cc26b84d50aaa0bec3ab8ffc88670a1c06d8095000a0e1c349868108661d743e3879b0f323ed23e3c0050b1e3ffc821856f0aea635c192909b205e0ffc717479b81b602540308065000a1e6c7f88ffb31ae0dec25798f918420e923cdc005070e1a4c34087998aea126a3aec2870a97034406e80951ffa06d47c44155800a0e1c0aa4433850e034406e8065000a0e1c349858f0b221a0409983bb1f8e3e248498433212e1d742a58fe28ecf0f5c27583b68a97152c250475d895a029a3abc56909350c8e1ea965a85c35ad40024287812a3d4c1438f4b01aa0dbc7ac4287812a06d47a9409580ca033c00280d901a60a1c04a96991e96635c7b78f570d3e3d8c1bd85ab05c23d3c1918f5102021d5c1d287b12cc11d5e34f8f63096a12bc7b58f67085615aca9c4323800a1a7c7b1837b0a96070c7a68f6b096a5c7442d42e1812a036406981c71e9502560708095050e00142c9858d2aba405c170859721310b86143836b012a0384143875d31ae40b479990670b261634aae901700c2018c34a858f0d02414c18282e11a7a5b3c3c487c70646088c63740958b260a1c2c7967501a602543b38f8b0eae3e1c00282871f22164c2c6955d1ef2165c344858f0d023dec2d587990dd63c8a3ccc6dd1f211d9e06980950eae) (q (ReplayFast.packedGroup 6 0x4fc49bd888526ca29d241ac381002a2b94c5588ec8a9711ac28b4017802e005403c807700f601f441a40178a960fcc00b801513c609841c0801515ca18541a288ed1b2a0e0400a8ae50a66284a1f9c015131908be55f84a2802f0054463898d070200ec01f8857002a005c572822f11fd005e1c08041291e00ec01f8857002e01ec116947511b226c449788fb1346264c4d386f704ba18ec1f948d9807600fc42b8015124e01ec020948f002a01e403b807d155e01ec00b822d28ea005401f81fd2586256c1118ac4918f005456f8015131a00ec01f8857002a249c1c0801515ca0d5403c8077007e01ec03e89b706720c7c96a81fd106b20d455748b5831e05ec86c48278b2e209a454c261178d20de3539526901707f48fe937b2ba11ac62e5967c8bdb098412f88f2870300545488bb7070111a611193d687030e04234801500f601e403b807d155d11a6234854b802a256a234c469002a2b7a234c0152bbe2b4435996dd1d1e172caa08345131a59f449344658c562faa1fbc6fb2f1d00c63118660802b0fdc00a8a8b002a0fdc2348ac912ae00f401d803f008200c42f68a532d9611943588ad70a6e248435f88e714de152c42b834526e2277a2f6c3f7002a00c45188a0f08d22b2441a8aa90c2e17b44ab803b007e1524405892110ae0d1479589de90170fdc00a80311462283c2348ac90bda255c31f86f904ba5edc3cdc88b2d5100c61fb8015006224843588a530d921e6a358c01507ee283c3588469159220d455489570c7e1be45a389a92ef6239a3cdc01507ee11a456485ed12ae18fc37c8a0f106a2aa430b86b10062248412e883711164d9453785452aa51ac61f183e514624d945374031802a0fdc2348ac90c4a0b04018947312bd17b62c2883515510fde23483f6894b098425243f78bda0fdc9b7891a87ef0fdcaef890e8d2f0d340fe946d2ba117b61c086970bda2a6caef8a788d2f2814aef89f48bdb18642c2879b0d6617b412e863f0df201e403b807b00fa1a5c46c88c72c72500c1f288a9068a20dc45a87d510b91a5e30c85850f3617b412e863f0df21a5c35883e5106e20846fe89632c722752358ca672c7225c234bc79b04ba18fc37c81fd2ef60d4c9af83e50f3a61fc4e145ed929a577c4a043f785820fda234c0150e4611a44ab8951176e2502234c469002a19242f6872315ae2a0401e80410dea13f41b595048bdb005450780150bda2624308872315ae192454086310df2239c34b89210d625f0c55483450b0a277c130885d2f1e1f54537883707c64d945184697802a239c4c4872315ae00ec01f8041055e02b487d81fd18de2aa22f6c0150e462b5c01e803f28b60cbc4ef82cb11ce0c0c1ad9887124111a62f6846906c21aec391880b06ba247cc0b89db14120b2cc4388e08bdb0e04391864900ee01ec164825b312a2a8c08c852b0a7216143068a0911c229b44ed83e502d65dda234c72308d20fdc391891f176e243a234c3810c9201dc01d803f008201f4157846914f225d40fe90fb2596119c4fa83fb259911a61c08bb7154626140fe8a09007e00ec87d80ad11c10fde1af97c287eb147c0bc425b8d52550200ac7210e0600f4020801504b60fd44c086a50e3e535454089ad0d5a1bd4a3c82cd16322364234852b14ce289cc5543f584b6535412d8703007a01041fa8a8084b7005412d88350d761c7c38183f712be2a8c6c08b4716321a8c54b8a4d154a29b21fbc8350c361c0c03c807700f601f4018862507ee243c4ce9411065e1a8c4e387950a5661e21fbc041007a0fd634b86f4873b00f40208951128213f4ae386f484b71c7c00a803d0082240c41a825b07ea24ac479895112820d5435696cb16320e7212dc71f0c361c0c3128031130a096c29988e087eb1c7c03c8077007a010403d807d07ea23dc4c289750d5a5b2c58c896d29022a944b843f58e3e186c37c803d00820fd448a891f121e1614b6594790dea242429588a308d21b24a7b88fa87eb18fc38f86f900f201dc01e804100f601f412e835507e62a8c53c86ad2d962c645208aa514bd0fce1aa861b0b0a07f41fb935b07e6540443e87a107ea20da1f9c3f307fe639c2f643f786aa186c419883d105e4fac3d2887b04fe0fdca8043f587ea09fa481c6a30d4a25e23dec53330f50e7649d8aa5127d006632197e8802b0054381871f140a240c0188a08802b005438f8a0928b60cbc3468dbf13e900564c98a0500f6005c1168079007a00ec00a8019007e010403e8a2b28ea523c49a896713f227fcb65863f06aa07f4111813b13da0edc87c921323824b0c3de92c506d20c6c1ce95b324c928ae38f8a0892f320d44bc425b807600fc160885705320d144ed825b1b2908be01e803f068a08bca0b49038c4a240a513c07b002e08b436586f910f60764a7f87c70a8e15145138a9514562934a9e8ab8944f289c523953d15652a56020948f28ea2a526c0c03b007e1c1c48f8d4586b6215a69ec2cd0f8d31be35585a48d6300fc02086b098431a8c9e24a8195161c84540480b807a00fc4054bb78a7a51e22a6c0470a992dfe36986ea8b531b2c2d44b47807a010423a84eb09412c6601e804108ee14dc2514abb88ee14dc5db4aa58a8a4f1254bc35911c126a635d86b3131125f6b12935a92bf046438f8a8a90db01e401e804100fa1274adf84a2906b) (ReplayFast.packedGroup 6 0x96c35480350a7252dc35a983b305e1c542fa860b068a4efc3bb8551137625944fb88d314051dde01b803511ea244c47e86a7059e61143b94551806a229c48b85510eee262c56788d31555245e01a89bf147e25ac4698a44916716fc4a648a7806a235c45988a7119e234e2df82cf1299154631b86f90b0e00dc3bb825f26be1e7c3ce882f26f64fac1f185510b3b1dcc2ce897e8aa325dc51082cf252615422cec037007216fc2ce477792c2272c4e987730b7e20cc41f936510f226f22efc947157a177c5318a7d0a721ddc55b982f0bea2aea3bbc947157a29f456187232bbe2ac22efc5df11a614bc4fe45df8bbe234a3b9c03700721a9c2cf45df8bbe148c4a38abd069a0d2448b836112f5177e01980350eee177c2ee852302d606943b993f126f6145c33c8340941319b43358033006a05ac0d2964f0ee51dde0198039006a28240d287770ff255344fe4a0fb0324ef2504c16b0a4527e6364816c928f29f44fc8946934b00cc01c97ba928f26944a389fd0a66234a44ac2c100ee0844331889513aa0cdc37949a58c3627f24a3ca0910ea4dec4d28947214e148a504c70b0d3a1a9455b897b140b13f4ae049ff806e00e4351859e93f3234c1a88522803b39647724015802a00723a2c0150e8927d600a93ce93db0054bfa49e9802a398a241c0150905199600a866493c70054c3649df802a31d24edc01518490fa600a83e8825b005409644f3802a13ca4eac015285d0b5600a82d4939b00549e649c7802a57c24e1c0152c4126de00a962893630054ade49ad802a55824c7c015131d11fe00a847e9007005440142bb802a0aea4d4c01513d1269e00a9418912b005444a49a3802a35024cec01527b9176e00a85da932700549d0402f802a00ba045c0150115263631f89569313088c4ba498584e64fd24c0c27304de42aa4bcc6a3273121c627a86d52ae6579c0de81b12fbe21c24bad3d727be5aa24b4d4ed0de507860f089688903120423d83ba92e300541ee937488970f34225491f8c6a247a0eec04b03b91b0635386c08d2f097c34b447d859e11f2186c04b061925b61fe8f9492cf150c69b4963869636524afc6f72065256e3648bde86ff153c1bf49578d9237b24a8c6fb26f1253630c90128ea705ec3a9444988861122286c25f0a19251635298a6928311047c140b18c3a02c249fc58f18b124ee31f985e926b14bcc08492f81a65b0a495c6311bbd249e0689858860b1aec182430b8d760c2a26bc47509ad2486309978c923f184caee491b8dee53da0ecc6fb03b1111e3198446922b1bdc580490f8d065d72484c6112fb5240ebf096e291ff091cb1748fb85125d6a0eec0e103b90e8609f80fd096a0e84b4348f78e422a3a479c723023123b623a84ef09b51f6e3ed88b689af014c02784ef0daa135a457c053009e11ecba643098d760c22451c17b050121b606997068fdf00549c6475381a60892084c149031e3c9c084403f807e2f3477f852f1cd100fe01f85330a5a2e8a1d0c7530fde031400683a08f2b0dec1df838e8d8b00cc068872e8d7311d436a94588bdb11dc78b9803093d136e356849e89670f1c1e7932a88930f8c319841a826b08f418783272e1e04d21f9cf210a662eca1cec6d50d5a52a21c0c4b30b610c1e013802b02f109f60759592845f035406d90b283e3051409841578886373203ec6a90b7e1bac369852280f7457c93982a324fd01e600a93cd0dd901de3109764808300540278156807f2dcc2988e40807b1aec1b58303060e094c0f882168077097c13e90a6802f00e41fd83c72971005600b8015059660dc35d8365302d00561c080770d46185403c8015007624bc130987b007601e403d8381069e0fcc47d403b802a01e41c080770d46185401d834f158d00ee01e801500f20e0403b86a30c2a005c01d803f00821c2c43a872526f6429c4798d451299010603c807b07020d441f988a2807b005403c807b00fa0e0403b86a30c2a2544130987b069e0fcc48f401587021c24295807d002e1aec4368381002a264c29988ae802b01f400a8adf0a5600f41c080170d762c6449a852d127d00f603c86c5070201dc35185850dee005c35d803d0082429c11787d280f700544f18017007e00f4181835b068a0e0403b86a30c2a17b403d407d80f2005c01f803d065e0c0c1ad85ed068a516c165838100ee1a8c30a807b8f2a61ea03cc01513c501de00b86bb007e010403b85a5139901de00b801500f201dc020807b00fa0e7435c8aae873b005c00a807900ee00fc020807b00fa0e74ad68aae873b0e7448a8017007e010435d85a4873b0e741c08015155a136c56f439d873a005c00a832f089223b455686211426621c568439d8702005c01f8041128a56b4310894d0e4a0e723cac52b0f29239e856818f22790e061c0801515c9238612e834d2f7a1cdc85348d9a2d20a8c93e447d8d4a11f2463c5432a4520d61a5953511521f5432a989288fb0d2cc4143f3807600fc1b2836b0529005e00a8a91002a005c5688835146e0fcc43a93f107020054572803d0082231c295853714ea5f1452c96cb08f9231e1c0801511c22b921f9c015002e2b441c08ae507e6231c46c48e1a8f211f246cc381002a2b9430794bb11d9231e392852b28f22b7a41ac01515220054476895b13c609841c08ae507e60d2c509883510ea))) (q (ReplayFast.packedGroup 6 0x213e36986ab0dd920fe1ea842928291306260856286870b440b58342906705ac2f247ff82d6351a3ddcccd09b236723d1c32f2861179644687d70bc91e1612d888d0eba1f5caf59639068a1dd429187850bcb0cf433c85e48eeb57ac31187748f3f0d7459947858a4605ac59895d115f51dde3658da48eeb1b4ca38837128611d7631b95188bcb1d7419f86730bc91dce22b96508e871acc25046c183c6077c04546198c3e1e843fc80ad26fd17b637d976287230e44092802e8bbf04a401482148baf00cc01c912b22261b8c892427b802a09ea177c033006a239213dc27b068a0bbc1ad89f3151200cc01b80350c3624344e288cb04be09fc3ce87a327e24dec3bc87fb110a06944d28a5b02d23a5450e42ef84f627cc5448973138a232c35298ab2ffa186213dc345006600dc12d835d04f660bca5b860b0eee271412f827f0f3e20bc01c897326b629da13dc3450a7627140198039006a0bbc13d896f12ca23d40b5861f034a383caa642ef806600dc01c88c5117222841f2861f04be09fc9f2840884f70b3c0198037006a0bbc13d890a85df00cc01b8039006a0bbc3ba9381034a05ac4f742ef859e00dc01a87b705de282452d459d86624eaa29cc0f108c110161ec846088071ab427e85ed27090bb6bb9827e84f705ac50497dc802b177c29c827b15c6005427e80150bbe14e413d8403154e1bcc4d7840514a2227c176855183ce1564a5686c10b010bb6517898912a909ee00a84030bbe09ec55586ab0b0e26d4367916b14ae4d3c0f386f7006e00d418c832f13161a9416682ed0f661d0c2358a730a6b154c9c2427b8b3a00542ef840304f6154429a85d72dae1c849b28a648d83113c3f7459d802a177c201827b0aa214d42eb84052dae15142ce45d78bae286c2a2839d142d175e2a081e7270914d62ef8403002a09ec2a886370d8e14d44f38897006600dc30d8721144a2254482893704ba4ef444587a104fe0d6445e4535802a177c201827b0aa213f4b6b93650a6a0e742cec721148914d629a872114c914d623585350c3651a49e486c08a6b1b1c37b8587132257044b286a5059a1d0c3d985348aa3288427e859d0c6e175c4d084fd2716154444445d789fa150444d936514ba151451f81e7295a1604227859f8fde4eea13dc0150806177c13d859f0a8215242a38a3f10e229722cfc9a10c6e1b1c9de888909fa15442cec6f30d4a0cbc4bb4551806e00d43db86f306320cbc3b989768a6b00dc01a84fd0de60c6419789650d4a1dca13dc5df002a154413d88931312224213dc7210bbe00542a8827b13561c844c4894a84f7005439085df0aa215241cf84050c6e100c2c38895291e4d4c2ce827b131224f4188c46b0a920e7c36386f72d5225d40b688890e0a2034a7f8311097109ee37b805f006600dc4cd88f9125a0f9c30e825d26b2257c9f588210ffe1e74a3497c5083609fc13d85310a69167602c805b00be01740f3855326764abc2eb81db109e1e122a8c4050d8e1bdc44c8721148a22544cc89070c3a24e4111825d0e6653e44df44058d5645aa00ac4030bbe14e456a889d154215445258add29aa276400a8a29140e14e456a861b0b0e10143fa9127129d15462ef8403154214e456a855114524d945038a6b0c360f94235852d0d821fd49f885110a8a2b722a8ca070c7214e456a86f70b0e186c1f184050fea1fe49f5887d11be62ac4c188470aa22472202c61b0809100e2ef859d0806185c29c8ad513fe20ec3fd86c114d64d945148405934a14cc46f44038b3a185c2ca85df0b3e1a8c4ff883b107a1fec3dd86c1080613f4356840526ca14dca6683bd1066285c4d28533118120ce36a97d6880b00dc01a8a3b1336547c9dd896f06321dca201c61713fe20ec3fd8833107e177c019803908060f8c4d28e0b080a14ac299844109fa1bcc2c183770cc6235a201c61713fe20ec3fd86c10806266c9b289948807185c4ff883b0bbe1fec360883326a200cc01c8403143628d431b886f07c2102429988bc90df50ec4e744038c2e27fc41d87fb0d8213f49b28a730c6e100c29988c48807185c4ff883b0ff61b044199351006600e420184410e422994a1d95f48d8300cc01c83e50a5a10222cfc539135e167c3538a05130d167e27e8617007200dc2cf883d0f761bcc01b803506320cbc3b989868b3b177c29c859d0d8228323b9c2cd05d91b0630a89ff105e21ec360852b09fa22e4a5d95c112c91b06499861513fe20cc9a885df03ce284427e857d0a8221ba30cc037006a0d2cc24459d8bbe16744a7853915aa18544ff882f10f625e437b85870c762764130874107c2237c2988abb14d516762ef853915aa27641a888de8aa3097c4ec45398b3a281c2ce94871542185c30c8a6b0a72625448e85390d6a577cb6e834506fe154230cd4871542185c35996dd1d1e55041a288df0ee624722cec8d30b3a1864a438a5c8c33167430c825b0b0e14f4aef8beb2dba52dc30583451396244c54c88cf04be18bc1fb4619a90e27da2cec25b0b3a185c30c89008b3b234c12d803300721b0445388a1121655343fb882f2bbe3a3c2ce48a78d82234c01a96dd068a0d74453877312de2704aef82cf116629923b9c037007214bc9c0882f0ee6167c5048960914f1654aef88a68d83234c12d88b913de2404b6e803506ba259436089ba91a7) (q (ReplayFast.packedGroup 6 0x36ecae88c1287271b4c2c786ff296e532c245949286271b2c189431d8b7e60e218ace5107260c74036825b1b760b3c1a395d10faa1f4c9bd87c11c9618c41d68e490b0e1d742ec83e1062a1b54716854519f238e218ac541059e21642a086c71c72151471683151acd0eb616c86a90da6191ca508e470da658021c9cdbb1c420c7472896a91c5a1b5435482cf068e57443eb937b0e6a52847238627296e14ac5b583711a1238e21b8c16b2edd0c7612d8c1280db57ac1b2806d0de5042616798392ba21f543e986f328ae1edc18c897c80db57ac1b3825b0eea57ac3119639307601b41b294310daa0c742ca848d0922192433196112daa15c4437808101d6087411998bf0ac60cec08492d1258e440c8b992d9048e023c8a8433ba87250da18ec6232bd619149f1431b805600b416b42e98d964dc2153c0132dfa05e2084c2a70b2e4a948f7930f021244a2153d2c123f64c54084913884f718f49de96a90eba1b2c6be406dabd6188cb1c983b0676524c18e878506360b4403688ab0eea1b64295827b317e0a9c3ff93d3111e1f5c39a87d30f6e05ac03b81f9068a1aa4aef9881091a0e4cbf194390dd61bcc31685130d7a0c64335846b277a0ba4691431d8c8a5c2c1b888e4863701b43c288ab0eea58e436c95eb307614ac13d833b317e0a9c3ff834529260e1c03b81f90faa18640b58d6d3102178c6b142a7a9260e1c03b81f9307614acaf58345054e339cae887d50c323592153c25f29260e1c03b81f9307614acaf583450c921b6416894090faa211430c8d03192a39144f888bd1c7901b6c5f87852bd60d14b1c825b054e0c6c5f28bf300da217218dc785054e0984455983b0a5657ac1a2825b02d60cfc3eb806d0e6a2ff4428839d17e10a9ec5f88ab0f0a58e412d8bd317aa2f5c708806d8f0a096c036826111bd01b63ea884527821e1436c95eb0eea60ec295827b068a58e4324825b075a2fbc62b892917c21b3c31d8223150e22a403682a70b620c6c18e88ce875b096c1d688dfabbe2f621d6c7d30f821e1416886cb1a164f4c44787d506761b64af58775307614ac13d83450c92096caa988df123223bc19a833706e2198cb8589d50c8a62fcc4083ad183d23bea49983b11cb123437948df8c7e1b2c42293c104462a1c454806d0f7e0a9cb2988d38496050c467c0d5078a4fd2455c33b0f0a57ac1a2877504b6535c4558aed15d22c0c57d86cb214e18fc1118a8711521f549e987bf06320aa49e08845111e50c4b8582a72ca61d7436a8645083212d460d48ab84b657ac3c294d7068a58e445594092ba20b4459048ab8f0a1b64af58775307614ac13d83452c7219243ea87d3108a1f0446788d316422c1459888ab05a21b2c1118a87115201b4b29831729320ab41e281432ac5234e36c86490eea58e4af58345307614ac13d878506761f5442288cf11be234cc408b41150a2cfcb6b8b4491bf2c2c58948d38fa61f0436c86490eea58e4af58345307614ac13d878506761f5442288cf0d960b3c68587f9292622f446a88d3058e0b141b886f313522eaa469c3870a56198cb8584410c8a2dbc5c0861f080122f61118a87115201b4b299499063a0ab445e48cf969e2f144778b1f16721b3c31d8223150e22a4156806d0b620c6c18e88bd878a558a19dc33b0c462fac786433b84b614143c28775117a233caef833b317e38ea19dc7750f0a096c28295eb117a233c12f83452c72188cc5f8a611dd2349c2c386372ba21f549e987a130ae223cbde8e810eba0aa419d956f1d6a105c2cf48cf919e577c78248cfabd60d142c386371196577c72348cb84be187c1fb48bd84be58e45da8b2f0b0e18dcc5f95d1173a2db43ea861f0bd921be331865d0c8a54e23c2c785292657acc1d848d06ca1bca3c2c8bd0f0a57ac3ba85230c6e1b1c37c983b0a560d14b1c825b2bbe62fc1ce95d50eba222c44488870f424f844378cf516ae321c6018deb1b7207f460a486f919636f4678886f1b6d232e1f2851108d630046ee8cf316aa5dec6424785b07614acb1c86792bbe62fc1ce88cb119e0f9446095d5269a1e12467cd53059a33c2465ccf5059a355a462c365277523066af82cd1a0122f6aef8e008bcb54eca12935e8a0b301c5fb8c4118a6048462786cb0bca079c5ed8af92dba14141a285410aa64dc461b45e598a22be46298bf70242179462748b987de0fc401745e58bca3102282c53d270507a60f488b90a0a15dc33248b983d6271c22c95f28bcb314c2f28c371167079c29a45e58bca15042a28547188230ac60e8bf702421c846278c4d03ce13d4c3745e586a214c40b593930bca53bc19f87350cf25932417c3ef13d91d0634c849b070e0012317ce01068e0b3c12f862f0b0e184c3a08bb3105e0fdc773853b296e3c342df953a8e831bf43e9874106820f841f281691dce11dc29d8526914f18ecc0a42e7a63e47d417392e09143066c875489d845a094437642df8f7e12d42d842dd810e539216dc2dd05b60b7c8f542dda3920b7496f447188e2127a44dc4250ac5226627784eb0231225e12b82550529224e07897a689cf0514273944d03e10c5635693cb09de04acbf88314813317d42fe80992e250ad60808170801718a4bb24009847656943a880c30012002c15a4891820212b4098487187ca14bc288486f88d61f1a182c2530609) (ReplayFast.packedGroup 6 0x4ecca7e40af809602ba085c10b0275243632c913292171924a5e49078cb247da482d1bf0a9a48422d0c6290b410b9e1738d3a9203142425388ff90b6555cb9848fd87ae13240ac850891f335bc74242f98d760be434c48f5809201148ad48df91be4bbc12092d691bf090c12392ce918b231446f824904764b9a46fc8c525c608fc97848c5847a092c12392e483df07bc9db48abab421e523d8d55129aa03060608b60853f090c14f43a7895e5b4c3d883a690bf1a7c0ca885e9087172cc1c483d830a062485c469fa8d61a7a004c2a300110e8620c83a0826b42fc0a690b5026a42ea255c1430269103e255840f1ce120ee0908bca8ff70cbc6df47c78e462d8a3ddc13702cd1e963908b628f4705e4c56802e8ef311aca5297c48d5313d49f4464f8b1a18a430442f58d760bd2325c47509da1282317c04d13e9052e0a5814f02a246c221cc6010bf210e223cc0f107b2056cabe96112d22022c01382112c9111c607883d908bd0ede0a7942087270214c2e438382d6256a13bc5ad108508c6012827680fb07d4118406d80fa0d7403694870a7a13f423c890f0de6136c1b994a30b0600acb24431b8a0614049cf88e8862b0e0c18d83b685df06040bd91f884b70b3c1688cee83f7021c094847080db0bbc03e835d00da096c3178315072607ec1738f1f2baa06941748485310e136646f8c34890b2e342a28b9a85d332b42a28cb683f70c541c9807d06ba01b412d82e919122d6467b8d591bf6301431a81fa85d30c541c9807d06ba0d1412d848509b22fd457b8c3505d22f6226cc07d068a097ca0493d3111e192c58984d91689192e03e834504be50249e9888f0faa1e841ae806d04b64d7c0fc88552a8a192cc4381fd18d9192e3dd988719810e4e03e835d04b60e4c7868d3b1c022ecc34b8c4a8c5f534c0e285e58a7634242fa97108a2b00a4094448b8d961b1c3648d7c834b0b3c0d244858ce60d1416782d1165a3194677937119cd11e6354853d09fa11e2209c2af11510e4ea438315072601f41ae806d04b634ec6258f150c5e3c6a18ac07d06ba0c520b3c1df02cd0d1e074808a863b090c1728f2885df231403e42798aba534a13bc02305ad06961668d5880fb1aa438a853b00f904260a688fe80fb4e3c0d2807d2dba3b7203ec27911ea07f40d2848b021201b412d82ef06a61a5c6f7827700fa17ac2f242ef84f223d40d286a900da2e845ab831d11f21b4c5cf4279834a096cb6e8c3483f762243658a0e834b4e3c13c84851c0e121413c87a309160f9447a81090d521c4c30587150a564e3c03682cf068e097cae887d50fae1fe43d087350ef22ef4056816b1c9a4d7c49a97bd080e3f6c28a82ef2d0606940a381fb01c6104c3278a9d27f9121613c87a30df623d424586a9090a0b3cae8869710161f4c35e86d50f8e11ac5cc448584f22d8c24583e50f4623d413c810900da096c13b8e1484f31e8c13c88f5091604249c7806d04b65b746fb83e516b237ec13bc0ad06a607f435487130c161c54295807d2a7620ec41e87fb0f4a101c32c827680fb1aa438985ef271e1c5403e85bf0922148c24286d3275216da13cc8f509161aa4389860b0e2a14ac9c7806d059e0d1c12f95d10faa1fe43d096dd1156161434b9839101609e42f686d30c9618dc5df48ab84be0f945d480ad2f7a101c32c8f068f471aa438a852b11ea122c1f287a3115623f4419825b2dba2bda419c16b06925e2c41948fd8a8a096c35496dd30ee30a2455c25b2dba30123d1c25b182201b412d8c5d04b64e3c282858509161e8c35487130c1623f44558b0307ee09845f048fd84b618d45f048f591ea1e8c12d96dd17cd23d63d188f52dba349247ac48b0f464e3c03696dd1a6a34ec3188d31165a22f467b448b8f465b7418ac3151a0912161a981fd238a4904afc817b2ab249aa084d6dd090a04240b487a30d521c54295806d091634d469d863112ae13bc68d448b890a1e8c69244858d521c4c2f789010a82042412d87150f4617d42f8938f0dfe2414b6e848b11fa13bc242943903820c1c47a4905adba0c52480d6dd1202096c35487152f1205a4295938f062a23f41f28515104a4f4c48395d1120a37da483caf71c223012482c3152ba207f487e8b5892031e8c9c7825b30ca086a47ecc351dba2e6c34b8de891f30b3c405c347101523d621f96ef11df044434c94d102f104260e2810891cb066c0ca91bc91bf151461441098d521c4c08485ef271e1e8c379939d0bea070421f83bd2bae1282227c455089e022a3c2d6cb077a1ae2173cd250a8a346a084d6dd02110b6e2a2854716f109be5d38b8b16562bd45bd8a8516ad042603686a908ba4e3c3d1825b0de60cd410e8715273a05a4295878506d609bc18a82e705b604240ab88df07ca1454689938884df1174c128be7263e4b8413793028f0b1aa438a81bd0f09042661a8edd1bd20d1c08448df998a110c65147a38d521c5419787a30d1a4e9c24886f2919f2eb4465cb6b08862df245ec58509f120de89091eb031e4a723dcc8370f724d6a455d5cf160521be13a87ff8b2e14123c2c53b06761dd636a93ca82af37ec0ab8dba8d9f1b3c32c865524bd1b3e9258653249d17664c0916f04e242ba289c655260513e61a688ca891715042fa85ef09f24e1c19d43ad807200dc01990fe862b096c18a888726c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x47a2504ca13253605ec92a49f5a5ee4c9c32b931e85df27d4177923d030e46f2177c2ef0326469a4fad26123f205ec95e4983a26a49840be92bc834328244fa81a0917322e498e817f24b922e645c817f264a195c97a48b9a49a195c9314861aeb626f23abc8b92e21184e3ab88610c2643540ce91988c27062c0c390b88017084400543af80a65bb41d789828c1b183430985048b7f28d415785be94af455c151924894a7397c72b4a51820a05e2526c0e9121a062c3674a4b865e0de24a4d55512924e5a523c2232de5283e50792bc948b37fc1a48d3894834b048b48419256128fe1ee8e0285bb0f7416e42258d9e27fc4828947044a241a51dc02b072908169fd82049273183c3088b749233246449c4a0fa55a10648b349f793ee05f40bd90be935f26bc8d18a0f246d26be4d78a0f02fa43124d7c9af236d16fe28285bf188528de51b8946945728ac90f4a37921a063c4834a35998616fc6604a13833e28440c39234916b22d49ae49ff928e1b3c509817b13fd11fe34086950d2611fa430c8610eae06040cb90b69233037c48c494d84ce0a62499c94d126528c677794e1053128beb4882bb2f4528764ec89e7034343bc0d092969333266450e49d993ce276494d495f8cb2257a4abc17f02f647b2486c9570caa2432503c01d140d28ae32a922a945301d40388508944300743ab42dd85ba142249ed5b1120f24f432a8906926f24dc5d84a1b8d4a4f12074ca2101d1266650d8999236d288632c8a20944f0f742334a1b94362872512d17b0caa4632510c653260d03a69808655268101e6074807893ff24f432b89068eaf27fc3ab4a1da4ba47cc0bd92b49437064c0c091a2942f1964bd04a138d9e251c509817b0caa47da4a0d62d128219548204a13a496475c0bd9282928f4e6c4a34a11832606640c091a093db28444f690bd032a4752508d28121d2066c8d74009828600224f6c18f032244224f3c9e713da447c0be9254941b06340d090d493cf05fc0cc89e693eb06640cb911a91d323a45068197032642f24dac9f5136927f64f78a11235122d64fe88b502fa42f2508c18f21c9283e0bd818f21bd26a64d49142941b44340c791da94134ad498e8195225d281e72c8b9a803b007429985311c71281613384829407061491d4999830e48da4bac2d5274d00261878008923b011c48e41dd83ba2664a0048c5918a25d439e42df84460b7a4b5c15902151d1e4b58747259209149784987930e4ad24ffc861234a05f4863485f82ca0ce241ec8051f211a7e42f869f107a60248cc49fd916a46724fbd0db031e467a4fad7ab2246063c8f649f386920d5c6ae49f1811256aa4f7c17b02fa432a4f6c197030243724d5c1ed05ee26aa4f3c19521c1276687981892475274e869818f232d272e5968bb106962d624d2cbcd16be0d2c59a48e9a50e26948d7429d8be2180c14e428d88ee5dfc474428385060a3430449c5938a272c8918199226d272e0ca81972649271687b929f03424afa4e0c5f529e526fe2f79834937b27044de89bf217206848dd49c1938206540c88199218d2706bdc8193032e43024dfc19f2e7643ca4ded0ed2e7646ca4dad29f237e066c87b45c58b96171472949658c9226d248bc91712c926ee8df90f7030648fa4dad67b2c7d0a461eb83b8850b0a1414849af830643ba4d5c15f293926a60c78193216526960ce90e8934318c4c5746b78d6e56da243c48713220e524cdc147280126661e583c5265126566e797af1e4925fe0258049008a45d24bdc035007200cc8614913ae2a562c4bf4905922624121e0c5c707824cd41df9330923b012c48e496592ca464c0a191b092ef08dc11988c492ab25544ca496b8e8e25ea4aac141029a487432b92249227037c4aa490592aa038c06d90ee8b9f244c97892d305ca4772259d2910966241406d896b21dd1736c7798dd0a09153600282951eb240ec824886f201512ce94889772506153487443c1878212ca2e3c5cd0b9e171c79149958282053491149918b22519a4c5c9290efa1d6cb9895b12405261e9438657257d25ce0238972930707d401741dd81c207543bf87810e7a07742594975808e25d24a6c0df129925ae071896a92ef25dc8db4933926625324a7c0df2011245e0a3894e920b2414954920b236e245c95c49058cae2412499c0e312651d1e1248241048e25f496d400d80721cf43a383ff2dee0034a5c498193024bec1df92fe93030f2c1e292f892f725f44bd4905920a0f04958454d888203742a6497f8b261a624bec2372c1a23124bdc24304964b4a4bbd1af0cae46fa4bac04b0092485a4b9c049008a451a4b7c051049e022a2d9c14b0b6525ae07092891297252c08c49658292051c09f920892c345248bf917722da45e41e59596868f01341a3495f8ca648824adc25304ae0c0a4abd10f0ca6442a4aac95501b203848854955a1d2037494149399272457406890e8840f081c184454da5064a2490383cf0a99253e0a6814123292536ab5956722f5252e2e2982a928f4a0c3299288927b477432991d69273036406990ac92274a248ee8913221d24d649a8adb0e462b9a49bc725023124d632494d50e4a2b82499c0d522c524b602983d3011524a60a381d2824700d412480df028e048a48ec04522991ffe13887fe9233035406d90a8922f0f142a64913828e) (ReplayFast.packedGroup 6 0x528a2efc08728c50e461f783f10d5a5334b2483d900ee117c040807f0bbe08341c84a7983f63c741ca48778e0221da40ec81d316529deaea8e0090db21b46ff4a7581d654e2539c62527dd10eeaaa80bb2c22026c21d483b90761c1a537c9312e720bba536cc03015a36e2535cee71e4214c46258e011dce3c84665861d02d61a74a42420785a6081a4e9c9d3241d299e4c38491130520ee5ae883b169126a64d4916694cb441c8e8818f24f5298ec6580df142129867868df702423642055c0ab17a1297ec2d871f10d922467008d3b1b323c544488cca90db21b47904a5d9ca214bc7734a4d9ca202b46254a378dae16d2515cf1b1bf604846c94a258ed604846b38bf519d21a5c6c84987930e46f487a8183247927765d989ab968a04845ac40318c8a00c24c5c18f02f6433425590d6930f261c8d3817d2191261e0c7817b21c52606c1c8b5e92cb35c42a38d868b87170c5d9495f800a0ffc1fc8f64929b603469c42d794ba0f2c1df918a843b0b5c10e894c927b0f7432f476b9c0234ec6258d990ed63c3248ec645087d2406480928701b643ca480c0df01b24432465ceff2bb23c0a460c3dd0cc522be00283cb077e4242448c31f150d21b60908d968f9b51d44548a7e858701340298436857b0af4161808a8eef37bc65c90a71b111b161f1977a8d2317d4342c5fd0cc117cea948886882f1b142fa84168b9f25e430a895110f90cc6198808a853f1f3414f455ba6c6554a278d42b10724f4c447875d0eee554a265c55d115d01e60268078801b0d9c006855b00410e865c48b8516a6048459f42318d3208c405d42f581261a42112c37b077e0e9210ec2f52df502668a282a3240901f63f483a4801b192404c83dd2e9211d4006848f09de02641ee84910c9258c4513845d010203aca9e84f112161bfc29d835f06ba08742ad822509961a64c518a6300fa0e842e790f7251249c446c827117c1173e32a88b512c90e864488965055e173a112c55b0c920034277809909e2242c22e8a2706be1c3c29d86ff0ac254f407580cf091a123c24888c1044a252c1579221261226048ee917f07424bfa2adc723113113c622e848d08ea123c1ee9493292a5114342853f0bde17cc2fa82f50ab613c2342ca27010211d41ee9495288a582c2f785f30bea5324959869909e3131cadd4225898e109cbe9409989de0034248809911fa06c4112970314c206f44838947028e27fc49e886d11962892112c1bd04490266006849109de1a1427889010132612caac835f120b4f6c29f4901ae06129c483868510b61d8c09f8933128e1dec0ed44f1801a124448384f109da24044868a37030606ac367490383061b3a460ca2708ba03ac2b081ce912322d446088910caa27ba460c18f02fa19548d448918caa4392342c95f145507b634281ec8ee7034c0ea469181c2240a01ec36700791a1634286908b67051c2d943f58df6600214fc149053d096e12d88c0814b02941fa46c58c8a1dca302c14f112109ae02286c4813f027c13540998c0a026211cc2392ecd200e0a29790802f037400b47558d4a2772259ce930886394224acee70e423b9221ac76310b50a4e73a8d98801b0d9421a84ef096610d400682932e061d52149c293092a13bc48586ff0f1a26aa3aac4c30996073a259c0ed1216128e1af80bc852713bc48584ed08ea10d4a5b86b30e22128c1498395004e02ea243ccc90e42332a21ac4ef121600342438755092a13bc9d786ff0e2252dc3c685ef0bea26ac36b84c3098e10d42594755890e003432483dd2e92289c22e806f01d615840e78103100613bc48584950ac2073c26586ff1355121e1b48486896729344b28a5f11964d0a243c4ef09da11d400686130eaa241448594b7090e1b5c26384cb12ca12cc4c589068eab003427784ed08ea192422e84670ac203ac0e784cb1216121e37f86b3296e1ad424384a287832bfc577812115d90ace64b852f196d00360e084ef001a1574a69890a801b003415986b30e220a4cbc4400d85661bfc35994b70e2217bc2f885f5078200342b0843e801b0acc278864908ba00340d680e90eaa1ad49cf4755930e297c28943c188ea131c1de89ab0945003648c82b30d661c442f894b70dfe13bc27684f10c92117407c8755020a124c4d586d70986131c2658179123a004c0748947121a0f0411b8955032e25b40068a5f265d1d5615994b70d6613b423a84a3060e0e52159c4ef1215031e06a80c70eaa0aca531c6ff06ba23ba4bec6010bf210ea3a3c97d0e8d29862b0843694bf2ecc5be854717350ad604982b494bb46241e29186927b24f436746918d221a544d542af98960abc66548f791ee2a4a289d3c70a264d0a52dcbb30e422ec24c3c907033a243226cc4d91895067e94e92bd033e46f23edc7db11e122e645c898685b7296c16d8b7b0a922e2a52dcb99174e150c5c44a539d6a55bc78645c58b8a294a52cd79914b2151c2a28e7894b33a142a48eae946b16442c786010bf23022509ce511c7215147164a11ae9e076a32bd231247e195c91b46b7828e0472108c2110d6d260e4c18a110302065c8714a11a47a062c87a4485890a2eca504ca09142248f40cc9260942305fc0c692bc94134a7492b81812645280e5048a03142246ec0bf91a4942328440c691989407282450981911405282650491b31422)) (q (ReplayFast.packedGroup 6 0x515441a892e930b1a8c706496d9c0225a6c698f0c929728ac4a58a60929f14ec7b6494b8e46172c25993428bb715246e6410f821e04ec2c986010046176a497cf1b1d7215247464835890e1c841498e011e2a20d469d47a382ee05d4241848d0f45241e0569102920714ec38b48b988223a3244dc119129659aa449cee702d63802439c8f71505215e483890312191dbe770852f1c951d7e53f8a3d133e2a4c50f898912851d0638085f50bfa5e9a34dcf413131149e94791bb05ca49ba254c6810d2a1a4c3a04457877a08444964451848e2612225c49d07b253a2207c9bf30f90ece4df970b10ad0e46322970b2c910ba630795168343012c0229160833f037c0699154825f055404ed483013902fe75e8f211d22365c66489891e250276097809d017e5c0453b93b1090a0d445018111140e4c8492a816b1d5612b40e3922882270ecc5d940bf813a04bc05f93232e02281a088c3df039d02fe04e812f14122e345d986c916b22ec44e58ac70696044493092bd276a47e44ee83df168a2c4c08c922d039e0cbc05f9313061e21ca088ca0917665c042928a9d157102760d0819f067629dc9d88485081a0d4408982e70d76281c990929b20e6053c04e8179020a568c088409d811a025c04e918315620314a1181da822706840cf8a77090a4ec41a88169059e044c26c825f06824f4c44098ab1425044e0d0819f14ee0b3c24293b106a20cec0b48a072536044c22b820904c20d049e988812976183c11dcf1f1e3508261748cca822741cc990840d060e52f432486250c8a112cc29931d0226041422894e8833f0684097819f158e08ea0cfc1a1025e08ec0d0812f140e067c2e1811904122afa0cfd2bd033e0654082959122690ad604b8a508477281c9914209a68a4af40a7826d0c920b04312930528e21d7c4b4823b25d9068610481a105690bc6991929d032e44820d0c6bb158e04bc241847726ee5adca669823298e0bc41f58a8b0722068455f42f1825e4ddc2fe85f50d765334bbf82f1041a5cba1d9cb8d0a922df215ac209158e04bc23b93772d6e608c15a83eb15160e44a5e8a7d157e531c0d0c1a1081e4a5498b819722310e46991929d224225b498f42b5825e4ddc104847730465adc563977f0722046415a847730465adc5638527273e021c2ef83b315162b44254452788ee608c56142b5a6464a7489081970b8508260bb812f0906099c15a820926ee17d4b6042b5825e0ad2254d31d081e4c5a15ac48302ea5dfc15a94bd08ee1ab453c8a7c8863091c4a7442f8bfa17d453e82f1ac92196a0fec25f059e07f4c1f42b591264dda0b9c46b10e104bea4182f1038a04bc0e68ac725364c840a792552306034c0ed877b0e9a55a420685630396142c92a929b2306034c0a781db0ef61dbc91482b5155a2762097c1cd03960714178812f0ac610340b9925526424a6c8c1814f01a6076c141d4232ad105ce0978563038a0bc40b989d9057e0d446ed8e01191237a438f898d023205fc22b9003151237ec44d8431085e0a0c45c42bf85fa3c820b9cbb30b86046422b8ab8825f0714178850b0abe0afc92a9321253641b483892292306053c06981db0202024c3bd874d0ec61dbc497812f2da659840b990a705a24c5c36884a90fa6531ca13869b29990afe4e58ad71406276409284770a4e276c1f882be93b7149c2fa860707de276a56bcbb3171a2df45a289dd1626262408c950f17552b1e5638a45948a0d641a88c04948b31241a68dfe9397272c5228ad593960d441ab8cf6956f332c38f8cc8943b37ec69a847d19891c1630a980a85e30bc450345258a4a046217ecee51d7a37fc6cb816b05f914964ee886d289214c46f481211b0d0bc60e282f12e222ab474a8ad102320e4455f845d143a279c0ab84db06a20d3462444dba1da062c91a43918bfa17d41c8865a85e3071429287010a825c442fa860707e22b4444996c102321174551870505120bc4a6d84da8e0b5c4430385f50536195e1b586f285e3045c30385f52d8207e41f9986915a2046405c828900fe5bc435e93bd1112221c3db93610cae0de418c8ab70e0a1c841784ab7929a37fa32bc9cb156e2a9c0c6865691270b0444944578c8a115cbc342f185e234d2568c9dd10da14cc564cdbb1ca204846b34ac797625cf457b4ac58fde0de2561c9bd1546170c08c4abf97625cdc5d94abd8d863afa1f9c3f31ca12ae6b9b8bb0956f06644e5475f8ebe037cba84ab395424a148b2928d241a002493c47a98d5a2abc3d44ab181b2034c8594aaf8d16126a42bc2c10c4a215c14d889704ce086238bc7172e212ab623b98228eaf2d745e4834f15f9136e23b84db024a1d5a0cfc19f032247e2555c6c90d962d021f5c3eb08b92aa66a18d0106a235424f9c9f319c52a9e67d8b3317920d2c5ae4aa388ee136a550caa101be034c8be4aa1a50a03548b24a9d8582292a54dcd4316710e161ec83d50709115e2288457138d2a66b078698952f0d645f14355869e0d54591439188ee0e4426d474ba5ea4c9488f918304921d2a54acdc5152339a40908d6a81572d840558bcc9127189438085fd1382224cbaf4a8f8d921b2c6bd4a8ba642447494c896d26352a2690792ad095e4aea540c4b31e3529f635694cc8417082c03b4a058e020fac2af8a0514e50cce38f811886630ccc198459d8b3a) (q (ReplayFast.packedGroup 6 0x7b60f68df7191230146dd897904ba02b417641ed83da31ec4c28cc083db0984a42840b0d461f54723955b0a0905de1f8803d005a292c1a2835b065e07040de8169118217ec036808100de105c10684930922122418082f7291e029411981f7057e0cec45c81ed0d7a281c0bb41f789064ddc30381f6841b00f420b806f07e200b4525834506b6230403680bf067614fc498979f0cc502fe19786ad02d200f40368477136e029414887a305a60c24433820d0d7a0a3429580bf02ef1c140bb82cb12da332a165d80f277a221c9b087310e1625e43368df7271233020bbc6f70bb605dc165854912d2332a165cc29195a35ec75b825d28f6351a0bbcca331a63a2a052c6ad0a0617eca3a86d32b2a07d444e402d8a06070401e88c100da0fc44e595f7005a0de437383350cc662a4052979f04ce105c0bb8bb3171a2d6457b8b2d150a2df20bbc9bd106e14ac246948f02ed099e4c9947501f105de0b4806f082e0ceca2a8289136e219c43a82cb02ed0296c548663066a230431283b328e203c407c402d80da272c0b4803d06c61894a38802d17662ec45c68b1316b22cb45a28bab0df21b2c13093d1034a1a942c382230fa6509c3df84b1127500b601e806d06c61894a3881c111820294016830716b6198cc54820b923a117a016c03d0c4a51c4431806d13961d7c148802d0529029601e806d06c61894a3895f713960fc4037841705220a54016833b0a7e24c40788662805b00f4312806d13961ab40b485fb02ea11dc4db87a3005a099c105831b0a560294304862d051221d49a881770ce6096c0d293bd1a22152468d42959e4233246ff945509e10a263828979297634c20bbd35126f60cf46ed8e012d52373207cc08b13d224743af407991ca43d40c890c8807b03e41b3836b00da0fc428185010d5a00f40bb8abf051204441a3807904a65722144c69f12b60c0c077828931c905de4e5817713c60ba20bbcabf13961a7c17480ef129500f6280850301f201b401e8ac710e60aea01ec0f90a0614040b48295055200f42488489062a2a0c6628d931bf625d4454870102ee5dfc78782d52b290c56036836b0a06140435688f705760fac36986ec807b01b455f836706d60c0c0fc803d15060aec28e403d86d601b447b82bb07d6213c01e429580da2afc35685010a0603e41b5836705520fc44e595f7052a2a0c6628d931bf60aec62288e11c950a5603688f7090e0aec43083eb0a56213c369860d052a37fc69c942b1892202c78542958e420a52174c975157e0afc3078495090e1c8429882959c0211f469d40f9852a03e41f8850105d20c54088804d01922b1218ac2e9052a03e474a850100da0fc452589cb157e25d434f963113fd0ba614a80f91d2a01b41b2946f0da60d144ba82e906b60faa174c975157e20d415f429581f201b41f88295092257dc35696b714960cbc1ad86ed068a1b4c1f58974852b01b41f882e91496272c1bc86e90dce2afc07c829530ca0afc4ba869b2dda20d214ac50103821c040ba8177052a28d421b8867075e0c52174c06d157e0d94a37868d02d203e403682e906b60c240fc946f0da60d1428e83eb890e0a4c1f58dff1e26104c624451d998a37ec6228e4b08160984a3643eb890e0a4c3908e011e2a0abc45442e986ca51bc369834500da0d8c17482bf106a25d2174d6b70a5612342d082e9199237fc78c8d971e2625345d78f0a85d30ba441a8a1c852b0f740e083f10e020fac0ba81772d6e276cb18852b091a14744f689b52df6583c14a85a52dda16fc50f40f988ba140c07c410f96262eac4c48b4481f301b41f888cf0dce1ba41b2832f13962afc4e0870101f2278c34f89ff31222a0c08740f9919e0d94036832f1396270437486e707e207040ba817710e6267428085b70fde02ec07c45b78e0211dc43389912df6583cb8497530b6e24bc3a048cf80da0fc449f895531220de44df8363157e1aec37686d3119e251e367894702fa24324dfc9bf157e12444f1833b1305278e248970092ab24fc03686d907e207044998379068a278c1b182d90d761bb43698977119e144c4a394550bb625540ed877f0f920ca424382930e422a1c78a49e386f201b41ad89e30da651ba4f1c8cf125e144a4e0c33b13ea25d249fc06d07e206f41ef8379137e0d8c55f86bb13fe24fc37649bf868a0d6c55f89ff1d723c6c6628d351bf63a34b2a96a88bb7376c2ed8e0092eb2eb475c8f1b047626fa4a5d5870172026c29449498d2a26dcbfd43f186da0fc249fc6d3119f3ae478d8d93198a3a344c48f0e917341647c790471f9a002449f43f186de06e40da83f1023227c451495a72dea278c1b48663297a4e3ca69833b12951d2ec558d348e834c7c4fa9319117246121f8c1ab037206d40f1836907e2198c46085fb0c9201b42fb946f31521a2436985292daa14fc5038645123a29cc4a496ef158e00b43a58235295d0fc61f883dd2e910fc6036836903c606ac0dc83f11d2a14fc50380e9175a3ae478d8f191bf6544c77043f187e20cec29f8a0726464cfc0ab88cf06a2609a1f8c8730d5a14a4b8085f50c020fc41f78741138214ac248848d157e25d49b68857143f3c646fd8cc51a6a549423e400981aa0022504c4871989276e2fc8133087d0b0e32282c313b64e1c33249db8bea17f432d49bf9bf63b849c88cc4925f) (ReplayFast.packedGroup 6 0x7dc0b48079005a04640c186b3303e188cc5f96390a5612349b68a250ed632246ed898d1bd107de03c802d07e202940f6c35f00f200b408c834506b6297c44886430b3506362b1833b14cd060e016811910da1a740b48ac90c3614ccc2d8a5f290a332a05fd5231dcd029616088c129560de203cc02d0232614405286b3017e0d1438a80a5005a02fc1a280790d66569c1f884910d3e550c05e410f821e05fc0c291be821f46a40c8923e80f300b405280bf068a1accad383f12b0e060c29d84912a86043c0e2807883070464b0b89c51456172c530410f94ee0d3426c40bf805a029435995a713e20fc416e80bf0bca550405e89750592251a05fc3f1005a02940e295a72b0e05a4359811929a66194aa080bf0d6a52dcafb810f14dd02fea69816905ba1acc4f88119091a124405f938f03da08ec52985cb136902fe387954106ba4db410a810f017e060c7258c452a8a241a0c1c7230cb2194c7008c4b1a761434786410f847629dc26c82e714a660f40fe40e9a4b2255c94f40a5a97a00b603680e917622afc0748bb3171a1b24016854109ba02945cd846b16d651a440f8735101a223425b839700321d745d540a581d200b42af847716fa14040748bb3171a029408740e980da03a2088c6d105a2509a074c1111e423afc106802d0a820fc40c180e9031a312c1ac81f70c26124ca478f0d0d460af4280855f051107de088818d1896060c75f802d0a822ab40fb418d81d2060c0888f211d7e2a4c106802d0a820fc47008351031a184c249948f1e1a1a8c14582bd9dce4f14728428b8a02140c15e98a92e21063628080e90a06044454982bd03060834016828b031a158a145c6250a02157cb88962b0d0903a60c181111d7e0834016854107e203a462581f71e36157c55683f3051507de7908ee731be07da074c20d03060fc401681111d7e03a47908e0106a23c6c2a083f31ca20a2c2af8ee7278a1a943518d3b108e3c32145c4b308ba4ad492e817d225d03a60548f211c020d4478d85010a820fcc72896310516045c0748ee71126551ca3440e980421c042af9711096617d42fe931d316a03a2145ca0313320a2c50b41f788d63b9c7008893299e62720c1c491091a0444790820d005a0fc470081f71ca214fc2af8e9305d2523c0c142e99e3614fc2af845d096626ba0fbc1111e4238041a8848d005a02a4728853f03ee157ca478e930307060c78642958e6a21fc4bc41f782223c8478d860f0a563afc01685411ca214fc2af8e9309660f8c20387f70fea1fe440687fd10fa11244bc870b073e3c3433586670b763c520c6c64503ee61f2088c06d0222281c1f8820d031a14fc17485010a060a5417689d8852b04440c683f1041a14fc17485fb148a0d8c1778a210a02140c24482f72b2a0a54088802d0a820a4c31f93bd110e4f849b08173214e4dc46c342ef8a02140c176d6912c221992174c02d0222158c0c682d58c8a166a169c52319860acc69942bfad363fda14ac6c90d8e3ada088c02d0abe0634106850102220a26b8885f50bfa5f8a088c20d031a1794295848d291e0444522802d0abe1504547980f277a222c44393610e620a246ff8d972eae3122144c7050e1625e43348df71d16391cc2b850482230634246948f005a14ac10685e50abe15041f8862505820444a38980f151e4ef4443873105120d6c525428985120a52159c55b10b905ce6ed8dbb02e637a2149cc89196e0acca888cac851b18c4aa4427f8e421d2c725418d80da00b42a0818d057e09fc3908dfa84ff0d4413f418d80da00b42a0855f30d20a34504829304160b4c0c64293a77a1b2436582931d71063644588870ff24d8441c8189031a0d4478c8e911c9e609c3089372851b00b42af806d0a820a3450482d3151e3be2169c66d0cee0b446b88d671c12365a146c06d0417082c6fd427f92ea0a34364827f04150b2e68f8914807b00f4b54428d8e423af213fc49526e2121a133ceab0a623af2106c1c50059082e3908dfe840f03bcac341f7ad220af4bd141ed85e2124403c41838b0a1a8c7048cca82ef1a4c344894881f346c48758183246502fe89891f5031e4ada03cc079106d00f69b1840a805b01b401e802d05822b1c16382a90a0614044d1896f133e250c3e689c8805b0fc4088802d017e2ecc5898b59168a03e4365863f0fb2429a088c06d068a292c4e540f982263a5424240bf8a0600b401e806d07e204440bb835b017e5c0407c86452e1610ec50386131306124c18084d914a6284c0569101226d02fe01e802d00da02fa0bbc3f1007a00b4281811100da05dc1b1411191820de419a8663315218bc088826701e21a7a0bbc02d007a01b41f880bf2e0203e4322987c81f30cec177898307be624205fc53f315214a2016c169007a23041f8802d14960d6c1a280bf17662e345898b59168a1b2c31f840b29ae1f549e985e3108a223c5cd93bd08ee029416f8baa817f00f4016832f038223040bb80bf060e51bc33198a92dde082a05fc177007a230405f84912d6e4ddc22f8690817f00f44608477014a0fc40168a4b068a0d6c07c96b70ebe02fa07cc03d118211dc052817502ee0fc40168a4b068a0d6c1978503038205a42fd806d0a56123428f948f01f201cc10398bd017e17dc11a83e904b2182c0fc81ed199237fc6248e4f04c2102c056873704fd)))) (q (q (ReplayFast.packedGroup 6 0xcee30d87bc85970d4466f8e6b04c2190429982ca862f0a2c15e82d103ce0cd417488c705ce0c4e2a997bf0a6e2aecbbf857d0afe17d42fe84fb2bee5c24baa84611c0626f40408363146216e217ec2d10da20d4443a831326f6429c65f42bd990236b415e8cef0e4a0a546d842bd9b5a183c13089630e4a14c415e8db085170a2c18b82fd1c261c8c70b83358da6527a17ec2fd02420b441c186c9052a3a9466e8eff0a925efc0b48ef885fb0b441c181210d92079c17e853505ef4d2469682f719790bf636482fd0a923a9218bc1e7062e53543908dd12d52221c9f089d10a6a37ba18bc35105a20e0c0f394d50e420c5cb54888726c214d43bb43178a6a3a0a145c1e7051636ac6ae8d770a925aa444393e104fe363439185351b5d0a2e18b828a86371aeca8794c51496141c15d4317852a5352145c6c9051635746bb8c7f19da152417b428b85160c5c3908d5a862f1c843648ceb1ae631f418ac54905650c4e43a93f110f61bdc23585312f950c0e235816b0a8608ec13f41fd8da211ac298816b03f90bf617e87231a922a9c1598cd885fb353466e82f786920aca178cea10e463a92177ce1305db1c8c70b42e99d461c9475342e79dfa1c9478041fb87de11dc29b81fb182e572cafb94cc85bb16142e742bd83ce14d46c787211b110a5636987fa8527363c6bc8da10a620a544e8428d86ae0d4467a428b86a227ca105c585123d04be1058dcc822711ac3618543073e50143bc8821108a1b7443c409d8b1211b4a13402d813a00b4052c06d014900b604e8113176200b45d995c10665044e04e8bb3171a2ec45968b5915aa1b2408984850515044e04e8bb3171a2ec45968b5915aa04bc3648e9502260a2e1598b12825f02745d88b6b02d22cb43528b8d119a2ecc0168b5915aa0b3c5528b9b136e0a2c57b836304be0d042e193d302322204a80852b1546600c097428b813a2ec459686a517662e345b58ad5154a2e6c5ac82cf0c360a2c2e18119013a2ecc5c686c9119a00b43568b7f175618dc19e93d31102223c38593bd0a562814089428b813a2afa0fec6a506ae1c2c48d88750bce5f3a0fbc4630eb9060e1f393d52f8905ce2e5953a813b02740c18e0103ee29dc6f486f90d6607f46fd981f311e58e4a01852b180a33dc1a28dbb02e6187c05683e510421fe43d0840919120e1c31f825d2ef64d7c6fb81f90b4d07f603688f283ef02740c18e010a761acc036981f30aa046204ec18303fa04640fb809d051a3afc14988931dce11acb1c828b1a750a3604e81832c7207f408c809d051a060a149c183317e0272146c12103ee1accc47981f317e610c2958d871af633a40b5846b10a208ee16786a10511027604e823b1d7e224c773846b1ca25ea441293d31b324f44665428b86920b3c350828931923942144c6fd296109fe0b58c4684cf11acc64409d83061acc016853b299a0e1c00281fd198e08ec5498c4b069a366416882671a760d7438b809d1ed9099e6cc8c4b0a76046418f87b9296e3c3211dc1fd043f0464104c723145507f60368183805a060c104835103fa21b408c4209b0b607f408c4183805a060cc2d8dff023238046ed8c891ab21ab45bf8523044636ec10495c119ed082631b86c9034a62ac43e887b10ea21143e093510b620c5c25a875c813b06b404e418383060464436818302321c7c34e8ccb1b32429c9e9888107e654247284183805a1ab40c18b7f1e2633246cb8a8706321bca0c1c02d2b8200b43568b7f03063afc69d8f150d4a3664368825b0dfa332c130827f0c76088c3ea87d30f7e21141c097c8831b1a242544183805a06343568b7f030601dc0fc86f3063208244a2872d0f660a4c10f8cac841333a46368a871a65060e0168a8f0d5a2dfc37e81831af632b475b8d1b1d6a429c13082230c2a1ccc23e8e710a565adc1334183830600b454786ad16fe08246608d311b223c1413082b30b0e088c2d484b10f7d08260c1802d0d5a2dfc30a823b041221d4503870a84134d449bd827f04121d74661427fa14e2174674423b8c2a060c10f88750e1614ac55186f3273a528cb88802b085d087e9a8937b2d52082c74a8169081653c463d420b9946429c6b841fdab82272a0c6c02d031a38047908f1b06a252f46cc8ccb214e098435687d5278221141528b7f1e290636105828d297a00b411d8ebd1b2e0bf4664818d03fa4f444e581692a1e541c789868b131224420c6c2611b2e0b4478c8a8f297a1f543e993d3278221143e0888f054a4ef478994550da6063418c8313043e5bb211dc28d151e52f4016872106a23ae46c98cc504c2429c3ea93d3108a2204447827f277a543c16f8f0e83fb33248538d9683db0e1c484418d8da61cea0c1c6a50d4634c207cc6d30d561bc203cc9f701f100b603c802d014b277408c407980f2060c546802d03fa046411d83f1005a01e4052818386ce07f40c18079005a569c1f881ed0c46128c431818c83db07b40fe802d023208ee52f8a6a83fb060c03c802d2b4e0fc411d81fd0582240c05e869f092227644f38a4509b507f6016823b07e2060c03c95a71d2a54e40fe869f00f200b4ad380bd07e2029211dc367005a01e40c195a71d2a54e40fe834502320fc40f698bf017a184c295886d15921a7438f985b1d26332c106cd1f1c1107f624886912e2107de35f8abc8307) (q (ReplayFast.packedGroup 6 0x38da0ecc1d906a20794298816b0a8609fc9c9873510fe62744bc81fd214e25745f0889519a107f64dc8293112a2ff20f2c3511b1e32fc85386ad09fa1f545bf884508d23bda0ecce89195211ac0b581d927a235e20ecc7d70e6a632471440cb807a1ab427e8b7f0916076406595c103ca32ac634853107ce151c41941e586a2453c7158d190d4a060a065c351193e39bc0658e1d04c218fc68f861b07ed076635684fd16fe07640f295c106a20a2c6358c952d521f44c5541d986a2032c0ec861b2b820a446508c6703fa31e2148c35108fa544468741d98d92387cab88c92807b07642a981e7007a2b9c29b8abb0afe15f422c8290807b076401e82ca83f731fc0908cdc807b07ec0f385532f7e14dc55d81690afe181cbaa82e7007a360c0908ed6807b5aa444393611a8e00f41a287a718be04845fd403dad52221c9b0803d29e231fa173d5371d4907660ec82cb9576154c29b81e70afa275c27d829189fe268cc54425b8e3e378a0ecc25b03f6076465a871f196107660ec8e7d1c6e0a4476c41d98aa6079cbdf8537157605a42be85f507c213ec27f82950e3e293c719820d03b23b2a14ac71f1cf1096e12d81fb0aa614dc55d85f50bfa0a544ae81e70afa13ec15ec4ff05790a5655d85fd0bea154c29b81e70afa13ec27f871f12a60af20ecc61b06a2161c0ec977c84b722cc12d855303ce5efc29b8abb02d215f42fa85fd09f613fc14a82bd9346197214ac26106a20cfc3ea93d3111e5aa450a82cb05231a740c1425baf7e2aec0b483e104b60a4474e8ea71c52161c31d869d0c3614cc9f3429186a2102c38f87d51c4a3a6430d85870f69096e2a981e70a6e15f427f84fb157617d41068a39132e0484516420d934651c20fdc5532f7e14dc27e88652efe2a8c53e84030d5e59220f2c3510d921524b5482b3110e4d8485388392fe619e43368e091ad233941cf832f292107663368e0883070d44299820c82ff4deca7841159b1627446ba40f9805a03e40bf81151daa3b6c6f38e7d1d9e183c1a887251db20794759816b07ce3614168977d196904560bf80f9005a060c73d947d03b23ac46f298b31d62221c9f083710a5e04520ecced303ca0af20c1c17f01f200b4a6a818311661c847568e771d9214c42a381f706e1060e3908de082ff03e4016817f03063cfc7548ae31c363d142c3863903b23c0c14a8f471dbe210437e8f4515760f84736861126aa098467041d9873e18e4366858708d6150c1f3827f1042207c4008845101a107c20d844710f212dc25c8651088a1724bb4895107ea1d4413280c2830700b407c817f03060764383869d1c2a3ce42c38ea31cce07b67048cda83b338541a88ea31e720e7c31c86cd159e2b4c36c81e51dfa11ac298854307ce27444b387791042207c39a8801108a203443f841b10f24f5c25c8979079e035c11f81452ac5060e4d081831bae148c0ec8df503ca62e20ecc39f0d9a161c30786f703d9060e30789a10dee076417481fb04b6161c366839f0e4a0b9c52c8531030507ee0ec82e90aa6096c1cf81e703f61c9429b857d0afe39ac51f853325fa195499c425b8e4a3cf20ecc9a111660a440ec82ec83db14c417841d989fa57041cf86cd0b0e183c37b825b03b207b469798d905e3150c0c1c9d1030616b441041ed86a2183c0fe84fd0d5a183c37586f31c8a1a2c18c853331561d5443e81170ff207b437a41d99b1e33bc23585310a861a940ec94ba85db0d44bcb8ef70a6205ac9c98da7214e3352148c60f1d1213f46bc81fd2b82345a0f2c5530a6e13f49c28a7d0af20794202417f81f20a440bf8ea11e6e36ac4c48cd882ff0a4407c802d067a0bb401680f905220cf44d0817f26920bc41c0839f0e460e1477f417f805a03e4148833d05e20e041cf854903ce1c8c0bf83171b5d0e063918f3a867b0cf46ea85231aba2624647433d93421b244599349067a0d241d78381073e0ecc19796a9292211ac6c6898919790ece696942b07050ebe743816b194e35dc1688ef8867b4d2419e8381073e0c5c6c6838587ce09fc4108801108a57a21c0cef5068309fc39a888d2d510cf63648e8726e2329a0bfc55303f64abc0cc817f032a064499b925b225a47c4baa84910b010c5e1cf85490d925aa444588870b5a4d84a054291a9aa1b2414882950e4237bc6e8831388d614c40b64295916600b2148c0f9005a22cc390829106a20a2c7798d89131232e2148c3511d060a2e298951083f70a441dd934b077212041c2858081f300b40fd80f905163b5476d833506250a2e1458eb11da64d2415e8e7b0c7a37946c186cb277a221c9b08e11052a3482145c7211d5a378473b853102d6151c1a89393081632ba07cc28b1daa3b6c07c83138e4a3b62145c28b1bca360c09080f91dad0af63918ed685171c846f08d7f024203e438341fb851600b207cc6d301f22aec23b85fd0b7a20ba07cc4fd0d5a5efc29b8abb02ea2a8c0fd939d01f10a2e14582bd1b663aa470d8f4519c2098418983171e060d0c689827e862f36cc1688ce115ce154c29b8abb1cda120c2fa988718c60d6c2f0431385160af470d8ce11d52079c6a88d4310ba1f5c39a827f06263c0a13fc54304fd0af614582bd1c2a1c9419a8e18857b0a2c15e82d1062e0a5417488c705ce0b441a897bf02d253c43ea82cb0d3a1c9466d8e6704c2) (ReplayFast.packedGroup 6 0x8ec3fc888317dd0b2e60c8d0d1086396a161c6fd1e623184735858504be099c1f280ad12422082152c06d0c621c8c23282a50a8a38cc617948709f2161476242a58ab2079c14ac53d1d1e15fc2be84552c2213fc533939f14dd0a4e149936508ca01b4aef8e8f290e30e47758707308234a2149ccf9290e2facb6e862b00da3a3c1a282931e0234bc61f8ef10d6232fa149c7231c8234ac61d86971dd9082e3918de2822b0f9c1f28db481f3045401e802d2bbe01b45f585f51576082c6e88e151b8237bc6f080f90a5e4f0a105cbeb0bea2aecb6e8345290e14f4c4a8e8f00da0a4c14a820b0a8e150c6f342959bea1c8c6f8420b852624ac14a820b19221c8c646420b87ce1bec15282c3041636dc6008ddd2ef633ca105c3e70df611acbe288710a32062c5ff820b1b790b0e41087a10e46371c680988918210a966e18e0519fa5dec60642959bea321c6dc8a6d1bd6300c37c83e304150a4e6e987231bad0a4671281211ac10a2eb1d96a8851319d4c644115807a045401641e582d60f9429781f92eed0456aef853d00da3a3cb6e9895290e2fac1a285f50c162aec08a870703ca3a8c66d8e670c820a2a0f2c6bf03ca39dc657914f1d59079635f81e5051205ac235854507ca099c252823b18e10a267418cb9062a34a20f2ce231a0e0c0c71f41158c1624ac08a81e5051256046c242898d860a241458ca918ee0c0c65f428b8dfa0984145816b07ca14bc1fb81f98cd207e2145ce891a5e30fc3628ef085131b0c7148e45060634320f2ce6b18c23cc445e8f00822b24ac0f2872314b239e47198cb1022a3abc1f186710949079649586c90e46045652c881b05662f7464c8ccf117a32ea01ec1e5022a00b401e8e1b191e37949b28df30a8a11ac31f86c91b8a52d4438427f932a5ec2109cce119b21c8c66e4115805a00f40f2811483fb0d241a68bec822b4d9408a81fd03f633820fec21304c20a240fe8edb1b6609fc1a141fd85120484548852f03f90a26ae28f0284ff1f5c39a816b0bc60a2a08ac4fd26ca156408a81e70afa14ac0f081fd05a20a24130827f06861f543eb93c1108a1cd41488ed3054a3b32148c3830517099c736428985a233846598383197909fe53881d883fb360c6d98c7f03fa3632109ced71e8e337401f8eff03fb05ac4c641e5807a07f40f241e188a615640f3858103c20b0a0fec02d03ce114c2ac858109fe0b0a0f2c03d005a07940fe8e151b5a3b541a893651dfa11ac10987d70e6a63247334213a14e336a0fec1e5005a00f4109802d13ca1c940fe8e1884b7097c4254213842632d49b28eb30a620d4430782610c6a347c1fb8e368427084c1a8872504b609fc0b5846b29e2344cc64427fa6ca32fc7808261214e04543ea8ef727822114152425b8da20b449b28351193a391473582610c6a429ca9181150faa398442282de8427183c64082610c6a4d946c7853106a2347c1fb8d6c83cb00f4016872103ca356c6458de10da218fc6f093651bde15149de8887296637020f2c1e51afe04843838a4903fb13f40ec41e586a24d94a6a84fd0ab2079c2be852b2a2229a40ecc5510de5045627e86d30c8e36fc2de855081f31afc3648de281970984168869d067500f601680f9007a032c08a8e1b1be6379423586c91baa05b42978dc4822b032c01680f9007a04546708edb1d523c0c0b5827f104a4f4c9e88db2822b03e40169349022a05ac0f281d91cf632cc76b83e712761afc40e41d9a69207620f2c16b2692076473d8a5519660f9c49d84a50a320d141a4834d0e6a3484618888d03ce0c6c13d41d98d920d041d74115a69200b47588cbd0d920bdc08a95c51dfd045608a8345069a30f40f38a9c822b1b24aa9888726c20984a058d8c819700b407c803d019604540ec8c911bea379c6eb89e51c3214c4be2869d10421cd4422887f1b5230440f2835703ce34046af89df0426190c70397790a45079634e97851b8d07660ec825b0a621b24235871f02da374a0ecc71f1be1045601e8351022a0764298816b03ca32d473e8ed907ce1a740fc8e091c6d07e633a866f0cee0a2428b41e588d605ac298835103ca5f142a18735272662740fc81fd0d861a74144978505a235b20feccdf18c260b410982cf1a9d07e61a885312f8a1cd443f897902d6150c9c98cd127a20a4a0f2c46b02d614c41a88ea70d861a740f2897901621c2c74b8c270bba084c2a5823b1a2d0796235816b10ea4fc4bd48e2883b3045401e81d90a6639120eccf010d3a0d440ec870b0c3639120ecceb31e021a7417e8d8e822b0d4401e948b022a14c40b581d90a8e0dc438f9393103e1cd4205887f313a32c44bc8bdd08d6333c160821330ea31cc66986a5059e5f220ecc29506a21b242a2871f26e2329208ac03d03b2045438f8eae822b045438f8cba822b152436483512aa6221c9f09361214e1c7c08a41d98e3e3a12065c02d01f200f406581d91bea379c6eb853113a2208439a887f03ce07941a2835906ae304454e8d0083cb27944bc8e07112a523c03b8c11070e07e430c8dc683b3032c01e81d91bb237246aa86cb3166221c39884fd1b6e62acae08cf283b3032c01e86c903b20c4c6ab8c8713120cd429141d98d92320c6e58545277a221c9f094691b69032e01e83510196076465a8e7d1d6614c432082611b0a429c3ea8d1f122a))) (q (ReplayFast.packedGroup 6 0x73c04f80eb084603340508a3681370d8c09a8663017e13dc04d40e5821202641bc834501f2039409b9673026a188c1af86632c2201e45f5806d02320d5cc5f8ac9063e361c6ac8d9918f6099c5fa413580a20d8c3128663017e026cabe8459004a083411a40bf8c4a02fa072c1cf09a6039437f8623046234fc2c0845b01410396072836282130b4c3118beb06f20b4c1af870d00da188c0fa8491013203e41758139097e23f427181c7091a25fc09a98bf14ce22d403c83b310c625ec23182a30f9e0b5c08442eb86f20b4c1af862303ea124404c8345039e555403c898705d6218c53a42eb80da188c07c86610d2200c432193db02320d5c448831f12c90b4e0fa80f909d607ca15bc4192ad107ce0f9853e83eb07d43118beb06f207d41af806d013203e41189673038e121c45a8079076604641ab86e1063e0dc41518c7a8463073c269883f0cc507d607c809906f20d8c07296730296071c1368649094e07cc29f8581025a08dc0fa8919116a01e415c8a630f5a1e6440986e109bd07d6147825883e703e40bed8a927b5039631281cf09a605f42c0947304fa0dd4072802504d21b5ca2f86432bfa0a620bec4d308ea135436b83750d22241205fc1f328e208d204cc0f92776026407c85570aba150405f812f8d66607a04cc0f90ac2155c2ae83792776026426184c1097604bc6fc84830dfe1c3434c81f50b6a08d209ac6ff2c22638c118412f81f24eec04c8491039a072c1bc84a70cc6045c1af9611116a01e41d982b7025e262c0bd818f0dbe4392097c12f0dbe12ac09a817d232104be4f791a8822f03e42ab855d2776150405f4099890a188c07c85610aae19743318643013208cc044808108bd026624286230cba190c4bb8663088218b424481cd039603e42b085570a820de41a28649094e04641ab8891034a2b242ef86bf05a64ef44458889110e20043db9361025e0f8c20e841b072e0e6c04c88b500f20ecc151843681331a8448c8117093204a417585d701f60c841f48098856f433c00487ce813325cc95088c527fe1eb43b48131240e026415b40bf82320d5c43681a514be02fcc2d448986f212141af8487ac22198a242c0f90907155c2ae853e8903046423bca5f112111b63718118867711d419d41f383e66012234d7e50571119618f811888c7328c65b85471995115620494e683f733840fd8c8e889359cc3ba4447a61a494c0c491148693483c869817d24010a3614688ca852b0a54bd2834888071afc3658402888b4a34928817b23c10d261a4928a887710ec20484a08877123466b4437863e31ea04dd57d01362412217d10b249605f4941441fa20a473c0c79274882f59cc34f441387a20f2c95143b38766439a05ac307097a02d41da44098cfa1a0c26a44038d8e368a1fac04710050bf68b382fd24f50fce4ec89e7141a136a1f8c035006e46aa1c1c6e32ff10bde17b8383267a0f2c99643ef8bae00521f4c1db0efe0fa439e43eb806a00cc001813121690fa60248047242a486c90c86e3289d0eee23a972d27e50ece1d990bb02fa466a1d9c18f02f6435a1d7c3cd078e4a8a189d1cd047249a217bc3cd075d052e2d9814b0765033611a8233004a020406641fd83fa0bdc1894341a7e61b5cc6083b5010e4e7a05ac58f11dd00be1ab98430681002e1be83bd2d22002c78e892d016a00ba1c0c09707010ece9468149029a46e21b8d0b106e245921d7c3c7079e4cca1c2c85b21a2063c903438387920f44998433d867a4a621c0d865135a04e40bc4371831e45021abc1191a7633a40908cf686a75aac7fb42f1a616489c97982f123010d2645091b0868701cc038833886830d4c602433da3ce063c88e42f180124ba2087d18305e248a2074c10f01d10ceeb39849109a90c660ad949c862f0f54ba443159c2e317c3838cdd1b5e104c79d430386a6386412f830286270d4454b43039cd63d1c70c98ab059e503217ec2a3018d07f617b81fd19fd0bde1a9834906ae303a178d2f500124baa176cf450bfe0ba670a8f451a9611f466d42df85be151c2a28e7685bf3a0c2a48eac817702ecbf380bc8317062c16f81970302436216fd24d02fa44320c5d231250e062c87442c3af5a0b0c0cb818121b50b0e161923283270b7c17481930302467a174d7cd23c50b7e919928f030e46c2165c2cb23c64a3c0c7911485975fdc0c98197217d0b0e0c590ea852b44448ef928a84ef62946a6425d9cca1c8c734423b873e09da0b6c25d07ce1bec0b686710cea4d5cc59416d87ce1beca02816d104219bc9ac420b9a9e1a947a340f9847603e401e802d058600b401e823b052a577c6f0806d04150b0e9b28df50df6119460895df290e5b7470a8dc71c0e0d1405683e50b0a247c6484295805a00f407c823b2bbe11942ac81e700da33e47479487052a0b0c39185451bdd0b0e37c8dc3181a1c1c67e8df11c0a32341f286312ef508ee07c803d047600b2152c25f2f7a1e749f8937b11090a4e1f284f9069a07e211dd5df0475099e30f81e4847701b4149816b054a1c1c1618ed51cce1acc747846b0d86099caa08d4b2b9e08ea161c55903ce11947479487052a15147188d1d185a1a5c76142a58ab2079c152846500da14f47478beb290e15fc3058441058630cc76c8d2310863b1a161d5cf02d611ac16186c30596099c29783e51042) (q (ReplayFast.packedGroup 6 0x1acc043808500fe04f40bc84d309aa619418380a30d121b5c10a822d10aa25dc1ca849b075a1c3c74f82f707d2005206ad67301f2073c09a967301f211d41a28079001a031e515870680f3135436b8078817f004c1bc835f017601b400480f90aae15840e2845d023228ac39182af096610ba050c723055d02661198235010a145203cc1191456009e3918890802703e4004812f002606f408b802700f2059c1bc836309a663041dd94ad08ad01ee48c891700f6076c473877b0efe01143b183eb070a47648e9961523b901ee94291af240e064c07e84e707a24a2203cc0f909d604ba013c1bd017e07041bc836304da0d14253939f020a57dc04c93f3025a0dfc042813d23ca53040bc84d30afa24644c786870dae1034213842130ca08b424c808d04d2193c14283ef0e8e00540ed83e90ef61e043a687af018a258415c85c7231e46240fa9450802b25cc55996130792104c953401381f24eec0c581c72ce603e409b812b025e045c1bc836304da002427585810296005400988b500f201ec32a89fd1375004e1ea828f2afa03c429c802500260ec411a8258802b13ac0a5847504da0d1425384d10cfa1af436b84a1004e246445a8079048e01ec32a81f5002a028406381db08661dfc3e48813064e0ca426f82cd06e21f0c15182a10f7e148a063c7990342552c26f83c3102e46d414f926c81435384050843313de295a050c7cf14822364063407b8e0e298c3708798804f0f640a5826d068a0a3cabe80f10a72009c012808d002610341ca8235046e16540d281f500f6028406f81db0ef61dfc3a68813018a137c8b88445063a4502050c0a1033e034c0bd913c80f7052c1f881f300f6035489d9159063a457a03dc97f00f645948b083c32a9501ee06280c705461d4403d9279061a49da0fac7250e4607ec70d8db30b5e3cfa0f9d1af24ce49fc0c9831c834b052c38381a503e6037c50882b883e7052c0508aa101a61b848bb40a183b61dec3be874d0f120314050817b22a906960c981a515420354370915e834b0ae43d687ab0f161d3418980c50dc245920c9d2850dc249fa0c5c12f022e03e40bac1cf026b13ac9f984d30b021b5c1ba412f801203e49dd94bc821f0024a5e409f97f230345ee88a918a900c602986c107aa198a00eccc919961c7c44c4009801200740d581c5006203e40de809f021203e2018c0090c4600c41b395308063002400e80f9038a06f404f86230dfe62fc35983070062230408784c710c602d2087c009003a06ac1bc835f317e1acc311806d0e2203e40de81c5013e0c1c018848d26da28dc1ab81190ed629845128ac90df2148c6448c051bd20f9431b977a806311d43a184d50dae043c1c88030813f188c37f939f020a57dc23a98bf010e134c26a830702f21a2436b974b0c8a0ed2004c009003a06f40e281ab01f2027c084c4eb30de630204fd39f025a114ca60400980120b040fe801d2eb60d9c0d580f9013e218414a852b277604241ab8119034a616c43686db0aa904261ab846517e9027e00482c103fa042400e4009803a06f40e281ab01f20de41b18625013e0024a3998c1025b57dc2be84d30a6e0c1c1a040bf89ea512a050d1cb0472470a04fc6632eaa02fa004c01d03560de41a283630142042431281c1037a071407c8475277604b43808175013e163c36b84d5043a5474247800915a2046204fc0f92776027a096c5250a7e00264d489d30596299400488e8821f11d421d8454821306f40e280f92bee112423a84d50dae1202050c01d03560de41b181bd038a03e405080f12c96190c04f86d509de50ca050d587003902660e282b5273e01fc4a5401d803a0264160955501f206d41b381cd038e0fcc34f833b0892124433e86d709a6500c1ba81fd28c2120204cc01d06de007416280f90132155c0e7804f025a13ca04cc01d05825e8c1b380f907e61a7cb3981cf0aba2a3429f401d813200741b48a8c803b028407c809903ce05f432484a7036a06c41b4812f003a111c084840f29c207f446f92f524aa48a496e911f045e050c080813104e211a2084c0a1025e02641b481e701f205f400e8447036206d4084810f05aa07f2097c09906d2028407c817d2ab220a431294e110c604261b481b1036a06e40f380f90eea14944e59323295e118a072d8730231028604c81e703e5027e08c809b939611da04cc09b025e03e404d93af01320de41b1826d0c4a027c0288663017e03c406681372ce65e840c980a11182083411a802501710286a7086490afa052c53186f301c9027e1bc836301f2026c04f80a11182042402781372ce6184c14780f104b2022a084c0a106f20d8c13680f901364ebc04c8649094e033430982c302be04a407d810909d60072084c18b048e24041a482b9028655d43d640cdae06073a050c09f06f20d8c13680f901364ebc04c86490afa02840279673038e5e840c9814b0c26091c531828f01e203341ea89c701cb14942938356819b15f44358525141e0bf2050c1cf09a60dd423a988c813f0de41b180f9013602641a286492f0e1914321809f09de15fc240409f84da0de407c809f2ce6071cbd081930296184c4cc8933048e298c14788f507e24fd495593b9075d027e26984092772530a04dc09906f203e40848df901ca026c37f86230e1a0d7c331809f027212fc2718a98813f) (ReplayFast.packedGroup 6 0x401a04cc0991ffd027e00280392a96053c04f40bb82a2053c7f940b5b1a240da054c0850b01028e7ff809f828a3ed204dc049008e3ee204ccf67032a41aa044c2bf2d363f440c28f96810f5aac1a98f5303123f42042c55701f101fe1a682a4805f002435d8031280600ba03cc5ab148500f62ae80f88077046453d85c114fd00c6004835d005f00f408c886d15921584c2d8a5f00f61a740c18e92804f5a247a98ff703363e5a012d6330319003e32a800e80470efc1e4908a803b0204042965c8017230401884d28013002c1b6800880275c0c39f400b8016004c00e802f00110076009800b00124e741b283f28027004c00e8008801703e400584eb0016124400483650012004c00e806d06d62a344f689b50caa031a00ec06d31461accaa080bc8027004c07c84ef0015005673294d51ccd004e004800b01f20dac2758013038e005400981bd004900560098009037a59cc05180b4802700240058165003a0054a5e80130672095403c81c100fd00560098015004e0264004401d8026002c2488015838200240138365019a1a7a009c0090016059401381cf273a0d9419c98a3002a004c4de40158012002c0b28027067209444b98255046e628c1b281cf273a03e424691c72b0e24644f68897136a007448581fd222e107c1e582a30bb244fca90914a802700ecb9c400b81f20e7401180270016005407c400b802606f400540798bee60ca005c00900264e74005836506d627b40048013273a002c013802301f204244da865519f602243834023802603e401380bb004500be1b289bc8047004c0de80f9004e0024009939d06ca134c204811908ea288c26a83bd0dae4e3c04d401381f2002c00480230026021a011c00b01f2009c00480230892021a011c00b0012021c005802501f2009c00496732946134c011836b04fa00ba012c0270012073c1b284168017027c013800901f2002c2c0857d0a565844baa957d2afe5c0c012836506d61a6c1ce80e901f2009c0e7813700120ce412a9647052e5d4c305862b0c52540c13f807929aa1c1cc278f3080f31c9438f82e880175c0c0059789001603e404f8009016a4d9c03c806d0a7d01e603c8008801702a4013800901f2027c00580bb837a1dd2005c337039e0d9409c96cb00161ae2054c0f90012009c04f98a3068602a44a595a3070202d61b28a0281534dbc051c0270012628c050c94b0a7d027e01380092ce602669ce80cc81131b7419e4027838a03e41ce8026810f0d9434f407f86c60fca013c1b9004d01ee55b8118804f009c03d869f06ca002203dc00901f2057401385610aae0ce4044808104ae117c017c9470cc6031a013c1b9004e01b401740278012009c03cd8a3017900be03c802701f2155c2ae8363005d01e605d8027838a009c07c839d01f200249b7855706e6058419c803bac8e52f2013d36f004e03e41ce80f90aae52f2013c00906ca03e42ab855d2c8e009c017c53f1405009e0ae839d0671005629e93f68027155cb398174801300241b780128013004c07c93bb002a13ac0178581001201e401d8e0317d2009cbaa94a706fe05a41548367037a619414a89b50812134c1dd807b2ed61b7c1de81fd062a027c2d194d50606206a00ac02f00f2009c07c93bb0026002403f80f9297a13b4ad486b3040e534c37f83670382619434d9531271e00542f785b9113626d203fd3bb297a0d9c0de938f010d01e6013816901f24eec23a8013001259cc08295f7273e021403f802f0812134c26a86870d121b5c03c94bd06fe16042be852b275a614c1c9860b0c52026405081f50146082c7a38cdf290a3862051d4d504ba084c70b81e51dfd028617694d504ba084c70981e51df502665548cfb051a5354391825d07ca084ca3f97771c2d01e6aa082c8805f0714013c0f900260024013809900f213ac2c087bb007628bc0174079a77601e204cd3bb0aae01e6a5e86b32a825e8c017c3670d3d009e07c93bb08ea004c0049673004e073c1b38135297a1acca419541092200bc03c402780260d9c00980f9277600242ab94bd0d66550437f95310be2031c1c9949d0dae0464017802680f71eec269805307560aea01dc47507aa0f64268867d0c95004e01d801306d24e3c0dc81b1035601b403d81e303ce002407c86b32a8255640638087144e215a043c47509a60ef43a1407b81f2002400981df025200ec35993bb2a82021c0f380c70dfe01ec01181e30172600c2f280292ce606d41b4938f2906026410d849104b2134cb7e83170756144c48686cf0142062417840a182322a040ab812112c9021e0dc801280f7163c36b8318807703e400993bb03ce043a00ac4bd098e23bc4be80b48027004c07c8015294e00ec043801506f2004c1af806d001203e4063800d00f602840de840908aa1c3c05140a1814222d203dc0f90012004c036837906be031c01d8015015206f40e084a7001a01ec050c0a1023102a645a89af0cb2031a01dc01506f2004c07c94a700120d14036835f015204645158723307a0abc6658e011b3200ec62540a389a60f5423a94d30942619418384672f2a0e52043c0f90ac2155c004845d038a03e42b085570aba0de4009835f00da002408c8a2b0e460abc2598893249500561bc801306be01b437f800901f2129cb398475017602fc06a81c1273e0414afb891929a6))))) (q (q (q (ReplayFast.packedGroup 6 0x1a5404f82e1010602d205dc3670141026e2fc85f10135008e05097a3002617e42f8953f0046026e32d809a8147052cb4b402381e2008a050c5f10bf21974009814b014654fca9680092c820282051c5f10bf2197404d40a18b1a02845d48af7165a61045ac40a1829616345dc8aff13022cd2011c0150026028200ac01506de008c00980a30922052c37740a386d60052011c013002a008c04c8695014602d69d3957b2d762cb2051c01501460b84041c0f70105028e01185f10d021c4c00980150046026404fc14b0bf217c432d89371759026634a858d0b260024013955d0615020e1ee89cc80470d9c00ac0150132004c2f886810e26052c2fc85f100621974b20802306d2401a011c14b0be217e432e9641209207240418491071a427c0119091029e012c05140838be217e432e810e802b06e40418099002612442fc86030b1a17c432e801506f25a3414b809f2c2202fc2a681790209027e30185f1052e17e432e858d12823c1c78c8c4506b204d204cc5f10d02026404f83690e25027e04c85f10d021c4c04c801305c217e42f8865d029600c4a9f88ad000a00e42c685f10b2659044578fb12092401c8488095009654b410d901f0482266a04cc2e10132004c0a585f90be2027c49e959f0cbe15840d6962b0271027e009809b829652f204cc0830026022600a81c50111020e009814b006200560a585f90be224dc32e8bac802700542ba85710ace004c07b808301361164160986b1346601c05d965702a6026204dc0150be21a0405a87130106004c2b385710aea1a2434a858f0b260354b2b9675025e14dc04d83232e8a0cec0a98305089d026e0a5813301360424192809f1da2427a06ac0150be21a0405a87130106004c2b380210ae2052c0ae8257089e5d1429b8e26816b0d9c009409b8e8a17e4010814b02660fb471340998296001401c858f00220c8c09998d702120c94a328ecb2fda40ba009c083002a17c400985f90cb9004e2b380210ae215d40a5800500720e1c301858d0be2163c340801301d20264389829b06f25a342a685cd013653540e4817904fe427c7b783c9029e09cc4919400813314f40a5858f0b1a15c42ba856700260d94b2b80bb01d20084002803901320c0405a94d51936097413f8ad90716062a04cc14b0d120084b39833b02660c9473940138c0617c4b088013052e5a341bc4013ac2203c41ad96730025020e00a857105c1005604c8491010617e4010814b0b1a17c42c78681002a196c1b3871301aa048ea6a827e81ab17e42f8865b0296001484c8f6f07f6005ea6a825c802b020c2fc8099004215cc2f895af002a009c06a401586ca16344a080210b26048c0948237002a54fc1ae821a802b052c01094d50b1e163400283871936005413f8acb2cce0e2480390991ede053400b40d58296535406a412382961a5418494d5001203564a0853d1791020e04c84910be21a040b287130bf200840a586950b1a164c041955d0616196c06a96bb29aa09da06ac36b0107059404c85730bf217c4ad7837912821a0438980210d2a020c06a830b154e026a041c09902ca15cc2fc85f12b5e0de42c78941004215943018591052e589c16c81752e06561c4be808309d614dc16f83b5024604ac802819120ed05d60a580891075059604c849106ce02642fc80210be256bc4a0836502ca5e2404c85650d1217e401085f12b5e25041b281652aaa25f42b9814b0d261a5434097fb09d614f416f8ebb025640143a98fe882cb052c2c6858f2a7e0a3c1ad94d504fe590c6a441618e3e0082051c00500720254a0040998a7a026204dc14b0b1a04d464d409981320db41b78160813302642c080cd05c102660ba8165029600142fc85f105c2061404d98070132196cb20818921323dbc80f827507f62bc204cc185300e028c04c80050bf217c432d80bf031206547b28f6f1eaa09144134189829600141c3858d0b1e638409a907b0b8a395204dc0a3002255940a58005007217e430185f10b1e164c14e968d2746026c0c4865b2cae04bcb20818ba81e427a0c4c09b01460044ab2800500720264b2b812f281d061605180112aca001401c85f90c0616342f8866105360584b468941017e153408281c902f2236ca004179829602640ca800f1edd05d61708581019a0b840b285f90b1a17c42c98011014605e4aae818531ae026c32d8174830b0594170836b02f31604301814b0bf217c433081612d1a250414b80852c821d5c83d4175aaca052c00280392cae5194383940f2126194c84f416586ce0d940b0c14b0bf217c433089412e4d055e1a785548297052c43441398d121a3c09c414b89de13f4016413d8c0616342f8829931aa141209cc1b7036611fa09ac0052022165c83d412f825e092c11f9022825f416c11e9034825b0c0410d412b8be217e432e8f9d1f623ebc32a82de824742948029047211e048c7d74129800a0e1c34486930d1e16342c98681316e244a08bc959158222a44d9410f92822eb2084d8d71f5902fe14e80050b1a02fa082c0050b1a3d7c80887ff20f503a604a8ff101b63d4a06ac005070e17c42c982552a35008e0118004819b155c1ef40b5816a6344120900c81473f0c05140bb81763e647ff40c7800a0e1cbc98597032e3d5204fc00507921a2434984d50022027c0998324817f3fb47fb8f5310de) (ReplayFast.packedGroup 6 0x523c72186ad16fe01e4ae0805510ea4d4403ec27b0eba2e0203ccb77174e2ef46108b9880ab25e438586a5165d00fe2c38cdb1c2a18ec9f340178152005c3d8403b82ae2c0a013cd6f1d11008639287211e01005e29b852b002e0084012cba10b021aa45a48bcb0ab22e4c3658023a7862e0a00bc0210d5214dc29585810a8215640098721174a2e5c2358016802724e4a458b99169e2f445bb8ba717121b441f2946908d6208440f823b101a2f14a8785bb00262ce2010c6a901f100765e88b7717322e9c54d8a1b1671005e3908ba5172e27e45c340158d7e1b245ca40139a7a2ef2008c14d0861001e1e183a6800b052c0088005002a1a4c3448a291e1206e40034011800a001c00880130c021a4c3c69733140d004600990a3002a001400385f90be2004432d865d07ba0b144d3401182963d82002c011000e004c0a580050bf21804349858d0be2163c00a856d0aee14843c6865b007e008400b83f921321c7c13f4011802a001c00985f90be215dc3c68098800f163c011800700a2014c00898f914fd0046003814b004600442c7858d00750046003814b00461a3c009818d1452129c008809f0a8201bc00d800501723dbc04383ff1175004602988af009e004402880430026001401c8fcb206242348518141047e0dec2d5807d0e5d001e0098023000e007402a8005010201e40128f5307fe009a012c0130046001c00e8055010201e40124087829606640cb8f5f00623daa012c0230026052c00286010d261a3c2c6802701460ffc297802503323d7c1808031018e148476e4081803a001c00a80230102257c0134081802601540a585f90be21a04b0f9407140e54fc38c80bd2f46569c32f800d0ede590200ec0070046004c02a801d200e004c4e1800500f23dbc1ff8b6a80f3004cb0f9611280e54fc503401d800e008c8038013000a270c84c83f916d5001e009801500aa057c8519001004601e41ee8081003a001a040c3dd134656a2003c0131ed201e4002801500aa428c1e59001012a008c01c858d0b26411400380872d1a415c0a6809b0102093451390310c9201249fa845104da04b4837409b802601542c685f10b26164410c8217024a0c044d8401d812a004c002838701e25d54b1597032c22022c7f3840d1f1a09b411b801d041e55a416c9793040a406a043c013000a0e1cbc9813c80f3004c02a80132002008c00990952146052c00285f90be23d84051865f004e0fec7b480b7023638d2013c14b023216342c78e470b823922011c023004e00542b5809b00f217e4344802100a61804026843f0d263c2400985210f1a052c002808707fe02d40508f6a816b009c01180150bf201bc0298601009a15ac21f807508c2006c2cd9396813717e40298601009a10fc34986891e12013c7e78f91212250f485240798d261a24784805300a2013c009858f214640c48468a1900f1009e2fc85f10cb6009a043c14b0b1a163c5058a010b8227ea013c027004600141c3804f0022052c0298051008600e42c6858f013602d413f80870a66257c1fc81ff1ffa3f1c0a081dc816b01340298439000a42647c883f9100a27aa011c0130f1a008a013c0130f19008e01185f9002a009c1ee85f1057a15ac010860107ba0014275801707fe02d429c970313b502d60a5858d0b1e048c7b740178296005a050d3490e3e2962011c5f9002a009c0108013000a00e42f8858f0b26400401180950c92114c17d908d00960efc851865d010659d482b9031025e053436f85d4804f00542c785910ece026c00285f90be2009c8038ffd07f2196c043c14b0b1e16342e28e550b323972013c095013600140a585f90b1a17c42c7865b010e02844af83f9023642640139066814317e42f8865b0296005c01040878bf217c432d8005070e5a7404d814b0b1a163c4a08707010e426413f86df0e12414c1b29066810f052c002858d0b1e0fe40438e551cba201c2cc87e3087a424204dc5f90be2026632d80230041021e1fc844c804f1c2413f40238296163c2c680130246428a00ac1550027052c3448693002601d401180150ae6567c0dc8f08802b005400985f1013654b40044015802a052c0728012802b008c00985750029008e009807100de006c03a814b0046027c013953f014214249cb80870ac254e404c40a18026052c0138023013e17c434087130062026a013c0130046009c04fc14b00a6013c34486931e1228a41928a3c804f008c04f80130036009cabe8086813f233400940878046004c038806f00e601d40a580310112021a04dc67f0296014c027858d0b1e230c47188d111aa17040eb4099809a014c21c814b0b1a163c47188d111aa026c45f40898a360a9a013c0230296004c04f8031004e124404c8088804f052c029804f0b1a163c33f8a3d0076075a011c53d0296004c029804f0d121a4c0118f09004e15c41928a4f02c2295204dc5c11079009e2fc8013009a18040298023087e1a4c3448f090296638c29b8ebb0f8a03e445f4023802615942b38015b1c600540a58934802b19fc0a58053009e16342c78a49153e2ad42cc81d6802702ec01380a100460054009814b0dde17c43408713013603dcc3583d50d121a4c268802c804f1244011c0270be21a040118712804f0054009868102ee14fa011c3690be21a0405d8713004602ec00980a1004e)) (q (ReplayFast.packedGroup 6 0x155c04d811911321b54a8380a0813f1bf4ae1409b8ac215742ab809b0146027cb1c80bc813f3a4c7738f1b0c6602f45d98e5114ba027c1b08c4a817b00245d940a38aae026c05180092c720822051c5571355028600485571765026e2ae855701363b9c79085411b320b44a918bb28137155c52f409981f22d9a04ac6d50d5a11d405140819626578404a8b0f114a0204af78b1e8103079c2ab8080812b2c7c3648b090dfa574c58382d102422c6c04a85410aa615645888b0d08d662cc444880d284e5f242c28b170b762c5204ac8a503ce2c245838121163600949c1408189ea00942be407f86a20d34492403f865e00fa03ec4eb01f201f200ec52f003901f629e86b30e2217d455d862b0c161c54a4395df09fa13ac1ae807d179e2f2c5818bbd16c6210c59c407d86ba00541a2870300fa1c8c5d08b930f3e2d742a282b32bc101f637c8707172a2bfc5b98bb917462d7c59a86310b0a11ac1f2825f059e1a9c33d4015802a2e643618bce80771564c5840278aca004a012c4fd0025008e22d84590cae2b12009c53d0025007604f864d00fd004e009801d004603e400e80130a6e0e7446540238a6e2e9200ec025002600740118537073a01f2011c023003b005c00e845908a6009400980092a3e0204013803f2a3e14ac29b809511f2268c31e8379068a1c7c37b8e411b1637c465d861b07c64d1c68f8852804f00ec29b8026807f0b04c6640278d3a009c6fa8cbf0306391201dc5371e01009629b8025002603e403e8ba6804b14dc00b801d08a6004c3568b7f004a03e45c58b7b16862e7c4c48b10804b03e45d340218e422cca00ec021003a0e74a6a4021803a004c29b8efd073a0082011c0130a6e2e9a00ec0f9002614dc5d08721174d004e012801317a2005c00e845b08b2008c2cf80c08047114c5c3852b283a2e5a00ec02500262f44295801d073a1ec200ecbc90c622dd45cb846b0a8a1b24a5a943e8027009400b852b00260e7400e87b108a60e842a3863d007e008c38f80a11696269459a93bd05a21a942f940238c7a151c22c809513aa268c195837906b61c7c04383c102da2c6a00ec39d16c62d3c1688bcf0d3a1ec422c801d012a27544d1832b06f20d6c01d401d96ee186c5b18b3908fa2c7a009c025002e14ac009801d08a61c7c01180150131008e22c845b138d00763d88aab003a15443908023172500766df86d3003a15143908b92803b1c845b88b93177e07dca3440138a162ddc5cc8b630026116c22c845305b62e2400e94690e6a21fc4e38bcf0d3a044c0588bc51606190c4ef401397961ec428581d905b6004a01fc71f16bd009601f80170ace110429580bd001203e404a951f08ea2a5405f82e70a8e18f4012845913aa268c195837903f60d141ad80c702d6026c60740c78c7a151cbb788250e6a4f4c446840b277a1afc70b402587ca00940b582ee804b18f42a3976f004a208436b880129b1009620180252ed902fe07c80092a3e114c5f480c71c2e05ac05f40c78e4654ba05fc3e51c2e1c1c79d86110b0e5ddc0fd40bd807e005c2958e6d1c36002407c80951b6602f475480bf1e8a11644ea89a306560de4670835b0c82027c63140bf82d618443198ce104c24f443ea87d70bda1cd414440bd801203e4a8f8f4702d6114c5f48f451e7e618c6704005800a0be205dc00510ed02de0028ee2816b0014b7840ad800a041a054c0052c0d028e0028698807f005c295800901f2543404a803f014602a422c89d513460cac1bc834506b61c7c056816b268e0cfc9c985470522308c38d809e815b374c6e18c0d190632342a3861b02d902a6004950d29a9028e00480952a1a1104051845913aa268c1958379068a0d6c054869d015a02dc0b580b4816f187430d8c18816b1c2ca42887502fe3202056cdc7022a304430d80ad1b524f6420340a99c3239ac7538cdf268e347c30d864107ed028e004950d014602a40b587251c2902a6004950d01461a743928e151cce3a8ca7d835103f207b2051ce191cd63a9c3838db106a205ac30d83e50c660b440fc968304c2337a01fc0092a1a159c295845329aa00fa04ac137024e0cb40b3403f88ea579401f8e1902d6025201fc4752bca1a743928e671e72186c1f2803e812b38647358f3d1b620d4430d83e505a25df466f408186560cb44ea407d8e3e2e8a02ac37b0749009631886371e6d005e9f480170152160429b852b00aa0094060405597a2009604a87b0802f4fa429b80a90a56028c00b8b75174a2e5c2a2846b287e1cd444685810a6e2e9436498b30ab22e1a00bc581002e02a429b8497014614ac0128b7f0a8257042ac807d110e1cc40408b6916ae2cac137861b0696225402a408181022d9c59e8b6506222dba040c3e500fa221c9f0851128d219ac33c8b55010254a2012c537014614ac3908024814716042a095c10039028635f86cb1695027e0b582928137187c0b640799062139200bc5370b02155c2958017015201e4055852b002e02a403c80958a82156404a871f002a2e8c04ccb9527862e1204acbcf16ee2e9c5cc8b8916c61a749e2834f02262b32043c61d0c362bc203cc39d0d5a2dfca47854100f22f44a3f8b75174a2eec5cb8b6108d60f9430b851110421ed458e40798a82156403c95c1010e0b04331408786aa2bbc1a58aea81032d541a58b2880f3) (q (ReplayFast.packedGroup 6 0xccada808f00d21c9c07d813a8247092c01b806912d60f7c7ed8fa1017a56144514067806e161c2c2806700d208a43f8410f89263e82063c009076d01061ec80f7008102f62c5858505ca080a056c5870b0a1b8c12583d10ba502962c48585071d01a626490610096015c03383c52e3d014e07080df20ca40e4127805280cf16242c384a7099241841e283a480c316242c2838f00b70f2c83c405780ae3fd40a08fbf028e3e84081814f20d201a42c485870b0a0f7cb0484a709264184b6c905c80af01a403385890b0a015c0d38fbf027e050c7d0904b017a1e443f380c680af018403485891fb6015c82581510292050c8348fa11f7e06cc1ef9075035e129c2648f8120c2106409140579fb6015c7d0813f03623efa02bc0691e9216242c3810f0fd6015c7df83df2ce6129c35d82f3074a02a4830405780b6015c033858b0b1205140809069015a02943c38727012602447c097031eb902b6087884900d2019c7a485870b0a528c056907910be174412b94be821f01a403385890b0a1e243f080a52ce63efc063c145071e41a405fc49320b902962c5858505b20bfc05240bd8b161614c01884d05b20296101900e813300b44ee839d0231013e3248099009e1ec204fc4eb0135013e09a804f09fa079c009404f826a192402784fd0afa15e40f5810e809f02640278135013e031c2a08bd109fa1ab430885530aae2e9c5cc852d28d220843fc8401070e5cd424d404f826a026404f83e3018e02fc39084750daa192405285410a8e2e94027837e814b13f4319950d017a2d345d280a5271503360f3809a814b1b5427e888b110e20049f0841b072e1ae4a8580a5019a23b205fc099026a02fc3908b97013e1b2437c83e30c220cd45e1823b0f3502fe04f8549017d04d604c8a5a814b14ac00697c50d722e5a027c04f139d026604c96dd0149026638180990a7a0486036809f07c618cc1af835d296e045c3e383e30c66184439186fd16062ce45de825f0b0a5f1c0b9411796be2bfc0998bb90dfa097cc1487d52ba1043e23084050f51027e08b8b87013e043a08bc7211711031e2218b890e42110c5c380c7021f01b45c240c78886027e3918b88813302945d84077833a5cc2011cb99017e2e4c5aa80c7172e1c7c5ca8b8d0132186c0878b7907c618f40118b8f00de523c03b8af301022d04a6394e1069e625c04f85871721008e5aa80bf1726031c5cb85950e3e2e545c68071004a008cbe886ad09fa5334b2480168047031c5cb871f172a2e340878b79013201c45c5852d09fa005c011834505ba0202087c07108a6039627e8016818f577c5c640bf817e01b43908b96817f1c8c5ca40bd8a6e153caf1977f021d02ee2ba801281731cacb5640af893e243c24e402782b2014a006c00d004d028e00680bc8137003405f4017801a005a011c00d004500960068024802700340094083801a020a045c00d0d810226006820c810b003418d407f801a61aa03ac00d0b3901ce006833080e300340f4406f801a2252029c00d12e10146006971a809f0034417404d801a277a021c00d139900f6006842c806300344e3402f801a4eaa00dc00d011500663f7800d826a03e400685570279003626b8019026a006c01880a3001a2a0a00dc019297a006c09a806f0d6602e402995310bea1c54017804f007a1a7c24884d30136046201ec07100de01cc03a82a701122162017c1b9007a028c09a80090d76014c027835d2db61a341b693a709221c5200cc01903ce00ba00cc0190e0600f60728043026900be017803d00de01c40398050807b00f4026813d01f204d2026c04d00321c7c08c84cb005900f601e8134809b0134549405180ea0a9a026c135010a04f407c402f826a013c02681cf010a00bc021c4d701f1006609a805302421b640368019113e27844ac8ac104c2010c492807f02c20b644d9814b285a045c5739867029a1efc15682ab0faa050c19488450f96229c057871c8087048403689e100a6006409a804d0582010c0b4816b14e2002401f81b902fa031cbac80ba80870b04136812100da256402980191582278444f8649026a0144021804d009e0024197803f035626cc0a59861248e47fc8a9924311a64912090c15502422b9a0b0c0090269055609a9639001104864d989e102422b6a0a6c9e1150e2b020a5c9591582088c4d9409b8136272209cc3692db904d609a88eb00da1f6a09ac8f1026a1c8446e4135919a079c458804d0272013c0e7816900a648bc45f88f1116e1f6c04080c1026a1524461413d89d6028a09cc8cd0aae15642a988c3117e23244788053027a04e446a413d91620c44478413980321c7c471410f8af215f4c01810e826b0b443658ef88267002459a40278ad2009a097c50f067d04b60c0941e825719f4557412991560472093d63d0c8a58aa091d5b92ad1046e18781412ad9045616c80088227034c1418772821f11d42254109828e05ec17a4107833a1d24b9540e9884a531a060c4f50daa45ac34182e30de60304331845908b61fba060c0e909ea1bcc12b86d522d61a0c17183370026275406040e989ea1bcc1bb84f50cc615bc074410593120202074c0a303d103565a68bd1172e2e1c4c48bc2802f005c2c140c794aa25645738a33158226244d940c18de60ddc2c140bf802615f205ec0130af5028e02794888143) (ReplayFast.packedGroup 6 0x41841e98037007a24b47ae80cf01e6039c1fe93ff20723e0422682b1016500de40b878f103200047df804700ae162c2c2823700d6080c071900f04a640e2007d065079a00047df800f1f0234540008fbf095a00e483a400fa0ca00a47fa80431f420f340008fbf008a012c68a80291fea00cc7ae80ed006e403c0ad84dd004e41740008fbf095e4184496825304aa41e433186f3001e40e2025c0d7004e41740008fbf008e015c2c585890e5201243b2840d082204c483084a7298d011604780931eba612c7ed4043804e41740008fbf008e00d407e804320ea011425384af007241847c094c701ae10340248093035a3f6a024c58b0b123c42022c04320ea00047df80fd006a011c2c5858910b61d94394808d2e263d7404780911f02070c7ed404380023efc07e83cd095a3452014d065079a03840148fa109ba010c25380011f7e03f40e896c920da004c016404380023efc42d876d00ae20642704039804e41740008fbf094e12bcb629060805341940e884dd0052028c01480e1079a009c82e80011f7e04f425384af20c21564a63402b8b12161c25783a4805300a4013905d093241b404c802d030200240cb855d1fb60494ac88f5c805303841e680011f7e015c83a84ad0269009e030805b004e3fd43ef87630fca1e3c0008fbf005241a40218fa102be00e406780df01c2014c015903920ca40947ed80830236412a01cc0011f7e011c02b87e7007201ac3f090790456091481294e1201d010e01c87e7004e3fd401490690fc21df43ef87e900023efc02380570b1616242c380fd0e4e0124035804500823e0481c808f1eba03bc025904b0106010c83283d720c210441d1404b848608f480781ef204901260138ff50fce1d840008fbf00ae0384832813f2b1901160e08fdb02f624a2020c24920f100a60138ff50fce1d840008fbf00ae00a47d080fd023e045435b40298fca20b4014815d00fe412a015c58b0b0a018c06f80d920723d74b9c88fb04da0804807402980721f7c0138ff500523f6c3f08811070e00ac7ae8041012e1374b7497408083137402b8013008100ae0138ff50fc21df402b802b20da009c26e801300ae1f84408804189c2129c016402b81b2065c0ea40298ec600047df80470b16162408086050e4e41d404981cd1f01009e01c802703563f6a013c7df00023efc023858b0b1204043938093036a3e02002c0011f7e011c2c58589035a06dc7ed8f810202019a000c0570b121614000905d000a3e8408183df094e009c830960920d20f241c787e110221382013c0051f420f7c253800120ba161c2c282250fd61f843ca4005800a069c7ed800120ba00e42c5858901fe06bc7c0804501261c9c3ef8060800b00140de8fda800b000482e802720d20f247fa80051f420294ad095b0800b000482e802720d20f242c485870b0a0f7c25380052db24182002c3df1fea001406f80e1207241941ea8078800b0f7c26684cf094e000482e802720d20f247fa80571e92162c2c280c705b21aec00280a9201e0bcc82582430f06076a013c159004e042c7ed8ff507be3e840bd813b01f600a4015800120ba00e402b804120c23d0c1eb840d02263e04b9080c920ca006c1e380e1046e5004024869b2049010602b85850251009e7fa800120ba161c25384c5099241d483083bf00aa1f743a881bd1fb601a406982b6800306f402081b11fb60004832804b20d20f34013903901c6015c7fa81c71f02042420a80931f4203141ef8751094e3cd2025c1bd1fb6043c07f81b11fea05ec01390390002419407196c68083072c83a400180820004834810f00964184013903901be0004834813f00ae07543be875b0ef61fa40ac85890b0e5b1cad880fb1fb604ec0df81bb094e41d47c084190751012e013903901be00048349609091a03ec081906d2d923e82000c3d90002012c01a80331f423d740a980f10035012e83c83d1004e40e4124800103623fd406f83d900ae012c830837d015a129c09b801b01e203ac7ae8f81050e20540a140ad80ae0f7cb908fa11f0204fc7eb404b8096037c02b85890b0e4ffc39787810fd20e9425383df1f4204fc4944001804e40e40d88ff520f208dc06f80570b1616141e88001204a0944126904b201e02b442487ed0f121dfc101811503a5000606f8057000201a60e38f80800301242c585870546089c3c987970e5e1d4400080c280cf024c3934027804e01060d88ff4804f01a4020904b00ce0f7c7d0813f01ee41a4013896b046e094c7ed900f0502561405e40f780d20104825806707be3e8409f81d101ee026426e80570afa1b8407490610786050427440f789ba412c00990790de611b2033c0690082412c1ec8067028e41a2033c0f702b2009c4b7823704a641e48128067201d010612b8040828f129c0a08143028b0f4483c414380ae13820a0c817105a01fe056907880f3129c07b805702a601fc00d896f209641e411b8253204a403c03390690dc60f4403c80ac827f063c0bd81239eba5d547ed4069a0ca06c47fa80e100d241a41e68123094e04f602b813590561382091c1c71f0201141ef8fa1006a06c47fa906500d241a4070836b2096015c091877f01f20752091d61520f101a60d88ff506d6412c83283db20f2056407080570b16162412583cf0246403c129801b068e03bc7c08f5d008a)))) (q (q (ReplayFast.packedGroup 6 0x12025c00b10d9000e00580028093002cc2d404780162692022c00b16c1010e0058362804f17ac097402197122f141cf8b9880170084005853d00fa04e42c1400b804e002a006c00d17a100de1dc84590cc500d62ab809e801700d40054021804200240054021801a58e4036821e803b1504bff82da80170264006800b00da577c391883a801b003400e862717d6026200ec6b3001a2d8c005801d002e008401b9541160500de4218bbc8043003401095df013100860068bca803b3a3c04c800d80420024006835d129e3b9cb1c8f1b0d66380401b9541003a312a006c00d1c02028407c400d801a00d201bcb7700123a3c728400b80da046474780092dba01b4aef8707290e14f474786b32a822dcc0908bcf26ca18c45d183e5022d001e0f3836f000e002c13c94bd035605f2005c037000f079c00595ed000d002e1b481e7008602640048361297a06e4005820f1051010e1b481e7008a010c6254045843e04645468a5e808706ac0f3836901320114a5e804311262934700834d21b901160f3809900120dbcb1c98eb0089002e0d8836f0016022a022c11910da1a74a5e800530b6297c0be8c4b1126149412d8da8808754ccaac404189fa026a01ec0311b7d00deaf6855d0e02112401b93db0bea02543ba8785310a0434b7d403788f6157401e403180e2004c22d8459003100be038934f09fa14ac2fd858308b6116401886ad0c425234b66802f2b4500c603986ad015e057405a8075147604aa009c0130b05008629e8034802f2c940108b37013200c4593801716562ce40278b330e3e04cc060833516422ca41888b30804302640108031806e2ccc59c87210e4600c201bc099006e577c59b403788a62ce4381871f026601c40724031806e2cda00bc01726ca026200bc099002e2cdc010cb25009e577c59940178132008459c87030e3e04cc03884fd002e116422d80308043008459c403d89de1b540de84d480732dd40278bc8806f01b409940358d6a0022019c32f269e00aeaf6802c801f0b1c162800f0cad00a637e81108007000c3ab40278ae202ea00dc35b0109003e28085030035001e0048098800b365c1998d988007000c1a8834d18b5000e60583591c250006003802b20d200140008fbf00523e8407e800f0006011c2c5858903e21d943948027011a55f47ae4027805600047df80291f42000c3ad8077017641b2003c5890b1600047df80291f4203f40078047005641a400281f10eca1ca40018587004e1034003906108523e0401a80930245009e2c4858b00023efc0148fa101fa003c0238729004e417400183d908e23d7404794151f0100ae01980291f42000c01e8ff5027e00ac7ae80d9006e41840008fbf00ae15ac0ea90750ef612d421a4033800600e40198a751f0100f601c96d5000500e600180331f0200dc83080011f7e00a47d085890b0e10342159075096a0ea43f9876d10b500ce2c4858b00023efc0148fa101fa003c023802b1eba023c39487650e9e1c9c01b90610006015c019885b2d42249c1cc826b04424094a70900f0082090c81c8083209500ce0008fbf00523e8407e800f008e00ac0198f5c806f00ac7ae80011f7e00a47d080fd001e009c82e80470b1616241be80352e12129c01b8f81011e504a01bc02720ba00ac7ae8003006a03acac7403580023efc0148fa101fa003c0018047081a10a47c0803381a2023c024402b804e417400183d91e9203c40158033004e4174246906d000603c40148fa100023efc2bb856b1fea41d425a970520c2034cac784291f0100ce0148fa1000600047df80330aee3fd409f88fe8067000c078802720ba0f647a4802bac62049c05b4029804e41742499069000a009c82e849920da00a47ae802b1fea03640cb8145076d00ae013905d00523d740158fdb000a000c1ec80570b16161407a815b3006006c16c82370066403c1018791103205142704033846e001400780011f7e011c02b825504a641e4825903901b60e0a015c005001e00047df80470b16162408080910e521d940f84029804e417424c906d000a003c00183d900023efc023858b0b121614baa8fdb020200a47fa815b08f200f4abe9559201e08dc046826d02dd00162538004805304b403280a6800b000c013905d000200147df400f8006009c82e80011f7e00d402e805f00b23e84249906907ea129c002c4ad095e41d407490608007003c7d08003000a41b2001c00320d2009c246905c800b00047df80fd000a3fd483280e12d91003e0019069004e02fa002c02720ba000c83483db20ca058c0078fdb000a3d74019809100563e040738029003500ae0008fbf0202012a014c5890b1600047df800f1fb604040028f5d0066011c048872920ca037402b82370e720f3c83c4005800641a4013905d021e009c82e800320d2123483683db00a203b40008fbf001e3f6c080804700ae162c2c48035030e047405c8759011a00a40029075096a41841de8211272d00a60008fbf030e23fa007c00f30963d72007c00320d2009c82e848d20da00047df84931f4203f48328057020e06a47c0400380523fd4832802720ba010c7d0849900523fd483280431f42056c1e680011f7e015c836800f000604047ed980305b200ac27084ad035a41d2015c3cd004e41740008fbf008e015c4078811102a1fa4a0d88090056) (q (ReplayFast.packedGroup 4 0x5f640448bc4800700345d3801d0005003e0098001169e0b44581825f0016003404c94090fae1cd427e81e7013615042a98ba7000751a45bb40018132004c0138001001e010c3908b8315fa000c12f80331691010e00780388067068ca05400f80e2003c01e845908b600641bc80330085000601386c90026014c1d0863d0a92015438f808715fe2dcc1a7804507c6004c57f825f0dfa1e84bdb97d90b0a00045e08bb900861aec9b440459116554c040403b8e561dc40b84027804e00ec2298055007b003c331403b80a600c62ac84fd0199009e04087210e3e004c9b28027007600c40f08afe8077114c295803a806318741a7863f0e3e11f468f801700662e8c02d8b72804f18fc00982610d921bf457e8003174218742a29553110e4d84398981b1072009c02c401f8da6026427e803c80272d8c02f801316a600c459d801f00461b4c08285228063026402f801316a2013c5ae804509fa00c2022c05f1b7e026200fc0450132017c06087a516b9004e04c805f09fa026402f805d16c601140098071003d017604c8b6308a601745ae405f96be011438f8b6280bb1c84022405b84be18742f6852d0faa21f441c80598cda02c2016c1e70059002e00586e48073002c01c40578016035202ac00b0155014e00587b080a3002c03d40058016) (ReplayFast.packedGroup 3 0x4c42005c0031796003c0278b768007000c02980990062002a007c5590081002e00186c900261bf40058017059e00e4390952b0d4a2d2446b88db170600ccb5485e904ca098c145888900520274237846b0075002e04080010006014c04c84a703ce006c02b872116922e0c4c48bbe8007000400982c10132208c0f3808104c2000c02a83a10e3e2d2c0198989008e2f04321804c800700041608823094e004c00f802f00de00fc02b80171c8611f2000c001001a003c5e7869d0132014c0098b4f1606002c0f382d1001a187412f86fd2812055c3ea87d70a561cd42398b890006154c55d857f0afa17d41f083dd09fe))) (q (ReplayFast.packedGroup 2 0x4c160809910462e24040800f174e11ac1f38b4f17121904130800d0dfa0b440089875177a390cc384011971219045e28021148d003e04c80010582154cc5489ce801702640f38003001a000413684a70026009400582c1003e208c017806f007a00fc0108037255a4bf4721845908b6005c23e80190022) (q (ReplayFast.packedGroup 1 0x1602880050232012c0248ac906a2032a001c0090003000c00080350131000e00380018046000400580528003000c006800b179e1a7425380150002) (ReplayFast.packedGroup 0 0x40038009000600ac0024007800e00b2004c03501f1)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36341 : (runProg 6 (evenMask 217) (s36341,get4 s36341 0) p36341).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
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
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3906 := (m.poolC true [22] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4205 := (m.poolC true [22, 37] [1] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4525 := (m.poolC true [38, 47] [1] 0 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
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
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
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
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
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
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6021 := (m.poolC false [5, 51] [48] 0 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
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
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6109 := (m.poolC false [9, 15] [48] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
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
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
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
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6555 := (m.poolC false [29, 45] [60] 0 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h48 h64 h78 h79 h95 h96 h102 h106 h116
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u31 := (R u95 Z1553 95)
  have u93 := (R u96 (R u95 (R u79 Z1582 79) 95) 96)
  have u91 := (R u96 (R u95 (R u79 Z1585 79) 95) 96)
  have u87 := (R u96 (R u95 (R u79 Z1587 79) 95) 96)
  have u127 := (R u96 (R u95 (R u79 Z1589 79) 95) 96)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s36341 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3684,Z6334,(R u1 Z4 1)⟩,⟨Z887,(R Z4496 u102 102),Z7184,Z887⟩,⟨Z1945,(R Z5106 u93 93),Z1945,Z1945⟩,⟨(R u117 Z2747 117),(R (R (R Z5571 u48 48) u93 93) u127 127),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z169 68),Z3879,Z6610,(R u68 Z169 68)⟩,⟨Z1102,(R Z4658 u48 48),Z7424,Z1102⟩,⟨(R u121 Z2126 121),(R (R (R Z5221 u87 87) u91 91) u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2932 121),Z5726,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4141 u102 102),Z6802,(R u1 Z398 1)⟩,⟨Z1331,(R Z4766 u78 78),Z7674,Z1331⟩,⟨(R u106 Z2282 106),(R (R Z5339 u93 93) u127 127),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z5836 u127 127),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z656,Z4298,Z6995,Z656⟩,⟨(R u65 Z1698 65),(R Z4854 u78 78),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2505 u128 128),(R Z5478 u91 91),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3472,Z6061,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3738,Z6402,(R u65 Z27 65)⟩,⟨Z922,Z4529,(R Z7236 u116 116),Z922⟩,⟨Z2004,Z5144,Z2004,Z2004⟩,⟨(R u117 Z2780 117),(R (R Z5656 u48 48) u102 102),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u65 Z214 65),(R Z3977 u78 78),Z6690,(R u65 Z214 65)⟩,⟨Z1132,Z4681,Z7461,Z1132⟩,⟨(R u106 Z2186 106),(R Z5260 u87 87),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u57 Z2950 57),Z5748,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z465 u42 42),Z4182,Z6845,(R Z465 u42 42)⟩,⟨Z1410,(R (R Z4784 u78 78) u91 91),Z7759,Z1410⟩,⟨Z2342,Z5388,Z2342,Z2342⟩,⟨(R u64 Z3266 64),(R (R Z5852 u48 48) u127 127),(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨Z672,(R Z4345 u91 91),Z7058,Z672⟩,⟨Z1787,(R Z4879 u78 78),Z1787,Z1787⟩,⟨(R Z2607 u116 116),(R (R Z5498 u91 91) u127 127),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3531,Z6129,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3786,Z6470,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z982 4),Z4598,Z7310,(R u4 Z982 4)⟩,⟨Z2030,(R Z5172 u48 48),Z2030,Z2030⟩,⟨(R u53 Z2822 53),(R Z5684 u102 102),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z291,(R Z4013 u78 78),Z6738,Z291⟩,⟨(R u96 Z1223 96),Z4704,(R Z7486 u116 116),(R u96 Z1223 96)⟩,⟨Z2220,(R (R Z5292 u48 48) u87 87),Z2220,Z2220⟩,⟨(R u57 Z3001 57),Z5802,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4226 u48 48) u87 87),Z6896,(R u4 Z551 4)⟩,⟨Z1472,(R (R Z4804 u78 78) u91 91),(R Z7838 u116 116),Z1472⟩,⟨Z2401,Z5405,Z2401,Z2401⟩,⟨Z3357,Z5869,Z3357,Z3357⟩⟩,⟨⟨(R u95 (R u79 Z745 79) 95),(R Z4389 u93 93),Z7082,(R u95 (R u79 Z745 79) 95)⟩,⟨(R u4 Z1825 4),(R Z4895 u78 78),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2668,(R (R Z5528 u93 93) u102 102),Z2668,Z2668⟩,⟨Z3575,Z6194,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3833,Z6541,(R u4 Z152 4)⟩,⟨(R u53 Z1038 53),Z4628,Z7392,(R u53 Z1038 53)⟩,⟨(R Z2079 u102 102),(R Z5191 u127 127),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R Z2909 u128 128),(R (R Z5701 u102 102) u127 127),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4038 u78 78),Z6775,(R u4 Z352 4)⟩,⟨Z1299,(R Z4728 u127 127),Z7554,Z1299⟩,⟨(R (R Z2264 u42 42) u48 48),(R (R Z5312 u87 87) u127 127),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨(R u64 Z3071 64),(R Z5819 u48 48),(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4257 u93 93),Z6939,(R u68 Z589 68)⟩,⟨Z1544,(R (R Z4824 u78 78) u93 93),Z1544,Z1544⟩,⟨(R u79 Z2445 79),(R (R Z5443 u91 91) u102 102),(R u79 Z2445 79),(R u79 Z2445 79)⟩,⟨Z3420,Z5998,Z3420,Z3420⟩⟩,⟨⟨(R u79 Z791 79),(R Z4416 u93 93),Z7123,(R u79 Z791 79)⟩,⟨Z1871,(R (R Z5072 u87 87) u127 127),Z1871,Z1871⟩,⟨(R u53 Z2726 53),(R Z5555 u93 93),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3633,Z6266,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3692,Z6350,(R u1 Z12 1)⟩,⟨Z895,(R Z4502 u102 102),Z7191,Z895⟩,⟨Z1949,(R Z5110 u93 93),Z1949,Z1949⟩,⟨(R u117 Z2752 117),(R Z5577 u93 93),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z173 68),Z3883,Z6630,(R u68 Z173 68)⟩,⟨Z1114,(R Z4665 u48 48),(R Z7432 u116 116),Z1114⟩,⟨(R u106 Z2166 106),(R (R (R Z5228 u48 48) u87 87) u93 93),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 Z2936 121),(R Z5731 u127 127),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4154,Z6819,(R u65 Z422 65)⟩,⟨Z1338,(R (R (R Z4770 u78 78) u87 87) u93 93),(R Z7685 u116 116),Z1338⟩,⟨Z2293,(R Z5360 u102 102),Z2293,Z2293⟩,⟨(R u64 Z3174 64),(R Z5840 u48 48),(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨Z660,Z4306,(R Z7014 u116 116),Z660⟩,⟨Z1718,(R (R Z4858 u78 78) u127 127),Z1718,Z1718⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z5484 u91 91),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3489,Z6078,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3750,Z6418,(R u65 Z31 65)⟩,⟨Z941,Z4541,Z7253,Z941⟩,⟨Z2010,(R Z5158 u48 48),Z2010,Z2010⟩,⟨(R u117 Z2786 117),(R (R Z5662 u102 102) u127 127),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z228,(R Z3986 u78 78),Z6716,Z228⟩,⟨Z1182,Z4686,Z7468,Z1182⟩,⟨Z2193,(R (R Z5267 u87 87) u127 127),Z2193,Z2193⟩,⟨(R u121 Z2973 121),(R Z5752 u127 127),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4187 u127 127),Z6860,(R Z487 u78 78)⟩,⟨(R Z1420 u32 32),(R Z4790 u78 78),Z7797,(R Z1420 u32 32)⟩,⟨Z2347,Z5393,Z2347,Z2347⟩,⟨Z3319,Z5857,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z733 79),(R Z4352 u91 91),(R Z7066 u116 116),(R u79 Z733 79)⟩,⟨Z1791,(R (R Z4883 u48 48) u78 78),Z1791,Z1791⟩,⟨Z2613,(R Z5503 u91 91),Z2613,Z2613⟩,⟨Z3540,Z6146,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3794,(R Z6486 u116 116),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z989 4),Z4608,(R Z7330 u116 116),(R u4 Z989 4)⟩,⟨(R Z2052 u48 48),(R Z5176 u48 48),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z2859,(R (R Z5688 u48 48) u102 102),Z2859,Z2859⟩⟩,⟨⟨(R u79 Z316 79),(R Z4020 u78 78),Z6745,(R u79 Z316 79)⟩,⟨(R Z1231 u87 87),Z4714,Z7501,(R Z1231 u87 87)⟩,⟨Z2224,(R (R Z5296 u48 48) u87 87),Z2224,Z2224⟩,⟨(R u57 Z3011 57),Z5807,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4234 u87 87),Z6905,(R u4 Z560 4)⟩,⟨Z1506,(R (R Z4809 u78 78) u91 91),Z1506,Z1506⟩,⟨Z2418,Z5413,Z2418,Z2418⟩,⟨Z3376,Z5914,Z3376,Z3376⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4396 u48 48) u93 93),Z7092,(R u79 Z749 79)⟩,⟨(R u4 Z1833 4),(R Z4899 u78 78),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2673,(R Z5533 u93 93),Z2673,Z2673⟩,⟨Z3583,Z6214,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3841,Z6549,(R u4 Z156 4)⟩,⟨(R u117 Z1059 117),Z4636,Z7400,(R u117 Z1059 117)⟩,⟨Z2083,(R Z5199 u87 87),Z2083,Z2083⟩,⟨(R u57 Z2916 57),(R Z5705 u102 102),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4043 u78 78),Z6781,(R u68 Z366 68)⟩,⟨Z1310,(R (R Z4751 u78 78) u87 87),Z7591,Z1310⟩,⟨(R (R Z2268 u42 42) u48 48),(R (R Z5320 u48 48) u91 91),(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨Z3094,Z5823,Z3094,Z3094⟩⟩,⟨⟨Z599,Z4270,(R Z6944 u116 116),Z599⟩,⟨(R u96 (R u95 Z1635 95) 96),(R (R Z4841 u78 78) u102 102),(R u96 (R u95 Z1635 95) 96),(R u96 (R u95 Z1635 95) 96)⟩,⟨Z2484,(R (R Z5449 u91 91) u102 102),Z2484,Z2484⟩,⟨Z3427,Z6014,Z3427,Z3427⟩⟩,⟨⟨(R u96 Z803 96),(R Z4470 u102 102),Z7133,(R u96 Z803 96)⟩,⟨(R u117 Z1909 117),Z5084,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2732 53),(R (R Z5559 u48 48) u93 93),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3642,Z6282,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3726,Z6362,(R u1 Z18 1)⟩,⟨Z903,(R (R Z4509 u102 102) u127 127),(R Z7200 u116 116),Z903⟩,⟨Z1984,(R (R Z5114 u93 93) u127 127),Z1984,Z1984⟩,⟨(R u53 Z2756 53),(R Z5581 u93 93),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u1 Z180 1),(R Z3906 u87 87),(R Z6646 u116 116),(R u1 Z180 1)⟩,⟨Z1120,(R (R Z4670 u48 48) u127 127),(R Z7442 u116 116),Z1120⟩,⟨(R u106 Z2175 106),(R (R (R Z5234 u87 87) u93 93) u127 127),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u121 Z2941 121),(R Z5736 u48 48),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4163 u48 48),Z6829,(R u65 Z430 65)⟩,⟨Z1355,(R (R Z4776 u78 78) u87 87),Z7714,Z1355⟩,⟨Z2316,(R Z5366 u48 48),Z2316,Z2316⟩,⟨(R Z3205 u128 128),(R Z5844 u48 48),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z664,(R (R Z4321 u91 91) u102 102),Z7037,Z664⟩,⟨(R u106 Z1746 106),(R Z4871 u78 78),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z5488 u48 48) u91 91),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3496,(R Z6094 u116 116),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z35,Z3763,Z6434,Z35⟩,⟨(R Z967 u91 91),Z4546,Z7295,(R Z967 u91 91)⟩,⟨Z2020,Z5163,Z2020,Z2020⟩,⟨(R u53 Z2808 53),(R Z5676 u102 102),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z250,(R (R Z3992 u78 78) u91 91),Z6726,Z250⟩,⟨Z1195,Z4693,(R Z7472 u116 116),Z1195⟩,⟨Z2202,(R Z5282 u87 87),Z2202,Z2202⟩,⟨(R u121 Z2977 121),Z5794,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4198 u87 87) u93 93),Z6871,(R Z515 u15 15)⟩,⟨Z1435,(R Z4794 u78 78),(R Z7806 u116 116),Z1435⟩,⟨Z2358,(R Z5397 u48 48),Z2358,Z2358⟩,⟨Z3331,(R Z5861 u127 127),Z3331,Z3331⟩⟩,⟨⟨(R u95 (R u79 Z737 79) 95),(R Z4362 u91 91),Z7071,(R u95 (R u79 Z737 79) 95)⟩,⟨Z1808,(R (R Z4887 u48 48) u78 78),Z1808,Z1808⟩,⟨Z2639,(R (R Z5507 u91 91) u127 127),Z2639,Z2639⟩,⟨Z3550,(R Z6162 u116 116),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3800,Z6506,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1004 68),Z4613,Z7348,(R u68 Z1004 68)⟩,⟨Z2062,Z5181,Z2062,Z2062⟩,⟨Z2871,(R (R (R Z5692 u48 48) u102 102) u127 127),Z2871,Z2871⟩⟩,⟨⟨(R u4 Z335 4),(R Z4028 u78 78),Z6752,(R u4 Z335 4)⟩,⟨(R u57 Z1248 57),(R Z4718 u127 127),Z7509,(R u57 Z1248 57)⟩,⟨Z2236,(R (R Z5302 u87 87) u127 127),Z2236,Z2236⟩,⟨(R u57 Z3015 57),Z5811,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4242 u87 87),Z6917,(R u4 Z566 4)⟩,⟨Z1510,(R (R (R Z4814 u78 78) u93 93) u102 102),Z1510,Z1510⟩,⟨Z2429,(R Z5417 u127 127),Z2429,Z2429⟩,⟨Z3385,Z5966,Z3385,Z3385⟩⟩,⟨⟨Z758,(R Z4404 u93 93),Z7103,Z758⟩,⟨(R u4 Z1838 4),(R (R Z4903 u78 78) u127 127),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2689,(R Z5538 u93 93),Z2689,Z2689⟩,⟨Z3591,Z6234,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3866,Z6555,(R u68 Z161 68)⟩,⟨Z1088,Z4644,(R Z7409 u116 116),Z1088⟩,⟨(R u57 Z2100 57),(R Z5204 u87 87),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2921 57),(R Z5718 u48 48),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4048 u78 78) u127 127),Z6788,(R u68 Z373 68)⟩,⟨Z1314,(R (R Z4756 u78 78) u102 102),(R Z7641 u116 116),Z1314⟩,⟨(R u106 Z2272 106),(R (R Z5328 u93 93) u102 102),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R Z3102 u116 116),(R Z5827 u127 127),(R Z3102 u116 116),(R Z3102 u116 116)⟩⟩,⟨⟨(R Z621 u15 15),Z4282,Z6954,(R Z621 u15 15)⟩,⟨(R u96 Z1643 96),(R (R Z4845 u78 78) u102 102),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2491,(R (R Z5457 u48 48) u91 91),Z2491,Z2491⟩,⟨Z3446,Z6030,Z3446,Z3446⟩⟩,⟨⟨(R u65 Z845 65),(R Z4483 u102 102),Z7155,(R u65 Z845 65)⟩,⟨(R u117 Z1917 117),(R Z5093 u91 91),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2738 117),(R Z5563 u93 93),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3649,Z6302,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3732,Z6382,(R u65 Z23 65)⟩,⟨Z914,Z4520,Z7222,Z914⟩,⟨Z1995,(R (R Z5137 u102 102) u127 127),Z1995,Z1995⟩,⟨(R u53 Z2760 53),(R (R Z5585 u93 93) u127 127),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3938,(R Z6666 u116 116),(R u65 Z207 65)⟩,⟨Z1125,Z4677,Z7448,Z1125⟩,⟨(R u106 Z2180 106),(R (R Z5255 u87 87) u102 102),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u121 Z2945 121),Z5744,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z452,Z4172,Z6841,Z452⟩,⟨Z1394,(R (R Z4780 u78 78) u87 87),Z7751,Z1394⟩,⟨Z2321,Z5382,Z2321,Z2321⟩,⟨Z3209,(R Z5848 u48 48),Z3209,Z3209⟩⟩,⟨⟨Z668,(R Z4333 u91 91),Z7053,Z668⟩,⟨Z1770,(R (R Z4875 u78 78) u127 127),Z1770,Z1770⟩,⟨Z2581,(R (R (R Z5493 u48 48) u91 91) u127 127),Z2581,Z2581⟩,⟨Z3503,Z6114,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3780,Z6453,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z973 4),(R Z4552 u127 127),Z7302,(R u4 Z973 4)⟩,⟨Z2026,Z5168,Z2026,Z2026⟩,⟨(R u53 Z2818 53),(R (R Z5680 u48 48) u102 102),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R (R Z276 u78 78) u102 102),(R (R Z4001 u78 78) u102 102),Z6733,(R (R Z276 u78 78) u102 102)⟩,⟨(R Z1208 u32 32),Z4698,(R Z7477 u116 116),(R Z1208 u32 32)⟩,⟨Z2215,(R Z5288 u87 87),Z2215,Z2215⟩,⟨(R u121 Z2981 121),(R Z5798 u48 48),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u79 Z532 79),(R Z4217 u87 87),(R Z6881 u116 116),(R u79 Z532 79)⟩,⟨(R Z1444 u91 91),(R (R Z4798 u78 78) u127 127),(R Z7828 u116 116),(R Z1444 u91 91)⟩,⟨Z2377,(R Z5401 u48 48),Z2377,Z2377⟩,⟨Z3351,(R Z5865 u127 127),Z3351,Z3351⟩⟩,⟨⟨(R u95 (R u79 Z741 79) 95),(R (R Z4368 u91 91) u127 127),Z7077,(R u95 (R u79 Z741 79) 95)⟩,⟨Z1816,(R Z4891 u78 78),Z1816,Z1816⟩,⟨(R Z2662 u116 116),(R (R Z5524 u93 93) u102 102),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3568,Z6182,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3806,Z6522,(R u4 Z148 4)⟩,⟨(R Z1018 u116 116),(R Z4618 u127 127),(R Z7360 u116 116),(R Z1018 u116 116)⟩,⟨Z2073,Z5187,Z2073,Z2073⟩,⟨(R u64 Z2879 64),(R Z5696 u102 102),(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4034 u78 78),Z6767,(R u4 Z345 4)⟩,⟨Z1288,Z4723,Z7519,Z1288⟩,⟨Z2240,(R Z5308 u87 87),Z2240,Z2240⟩,⟨Z3052,(R Z5815 u127 127),Z3052,Z3052⟩⟩,⟨⟨(R u68 Z581 68),(R Z4248 u87 87),Z6932,(R u68 Z581 68)⟩,⟨Z1520,(R (R (R Z4819 u48 48) u78 78) u93 93),Z1520,Z1520⟩,⟨(R u79 Z2436 79),(R (R (R Z5424 u48 48) u91 91) u93 93),(R u79 Z2436 79),(R u79 Z2436 79)⟩,⟨Z3412,Z5982,Z3412,Z3412⟩⟩,⟨⟨(R (R (R Z782 u15 15) u32 32) u48 48),(R Z4409 u93 93),Z7113,(R (R (R Z782 u15 15) u32 32) u48 48)⟩,⟨(R u68 Z1857 68),(R (R Z5066 u48 48) u87 87),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2722 53),(R Z5551 u93 93),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3596,Z6250,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3875,(R Z6561 u116 116),(R u68 Z165 68)⟩,⟨Z1098,(R Z4650 u48 48),Z7418,Z1098⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z5211 u87 87) u91 91),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z2928 57),Z5722,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z384,(R Z4129 u91 91),Z6793,Z384⟩,⟨Z1322,(R Z4762 u78 78),Z7660,Z1322⟩,⟨Z2276,(R Z5335 u93 93),Z2276,Z2276⟩,⟨(R u57 (R u53 Z3116 53) 57),Z5832,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),Z4290,Z6974,(R (R Z650 u78 78) u93 93)⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z4850 u78 78),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R Z2501 u128 128),(R (R Z5463 u91 91) u127 127),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3456,Z6046,Z3456,Z3456⟩⟩,⟨⟨Z864,(R Z4490 u102 102),Z7167,Z864⟩,⟨Z1935,(R Z5099 u91 91),Z1935,Z1935⟩,⟨(R u117 Z2742 117),(R (R Z5567 u48 48) u93 93),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3675,Z6318,Z3675,Z3675⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3686,Z6336,(R u1 Z5 1)⟩,⟨Z888,(R Z4497 u102 102),(R Z7186 u116 116),Z888⟩,⟨Z1946,(R Z5107 u93 93),Z1946,Z1946⟩,⟨(R u117 Z2748 117),(R Z5572 u93 93),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z170 68),Z3880,Z6614,(R u68 Z170 68)⟩,⟨Z1105,(R Z4660 u48 48),Z7428,Z1105⟩,⟨(R u121 Z2128 121),(R (R Z5224 u87 87) u93 93),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2933 121),Z5728,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4142 u102 102),Z6803,(R u65 Z415 65)⟩,⟨Z1335,(R (R Z4767 u78 78) u127 127),Z7675,Z1335⟩,⟨(R u106 Z2284 106),(R Z5355 u102 102),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3158,(R Z5837 u127 127),Z3158,Z3158⟩⟩,⟨⟨Z657,Z4301,Z6997,Z657⟩,⟨(R u65 Z1700 65),(R Z4855 u78 78),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2506 u128 128),(R Z5479 u91 91),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3473,Z6062,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3739,Z6406,(R u65 Z28 65)⟩,⟨Z935,Z4530,Z7242,Z935⟩,⟨Z2007,Z5145,Z2007,Z2007⟩,⟨(R u117 Z2781 117),(R Z5659 u102 102),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u65 Z218 65),(R Z3978 u78 78),(R Z6694 u116 116),(R u65 Z218 65)⟩,⟨Z1135,Z4682,Z7463,Z1135⟩,⟨(R u106 Z2187 106),(R (R Z5261 u48 48) u87 87),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u57 Z2951 57),(R Z5749 u127 127),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z466 u42 42),Z4183,(R Z6846 u116 116),(R Z466 u42 42)⟩,⟨(R Z1415 u32 32),(R (R Z4785 u78 78) u93 93),Z7763,(R Z1415 u32 32)⟩,⟨Z2344,(R Z5389 u127 127),Z2344,Z2344⟩,⟨(R u64 Z3269 64),Z5854,(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩,⟨⟨Z676,(R Z4346 u91 91),Z7062,Z676⟩,⟨Z1788,(R Z4880 u78 78),Z1788,Z1788⟩,⟨(R Z2608 u116 116),(R Z5500 u91 91),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3533,Z6130,Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z88,Z3787,Z6474,Z88⟩,⟨(R u4 Z984 4),Z4604,Z7320,(R u4 Z984 4)⟩,⟨Z2033,(R Z5173 u48 48),Z2033,Z2033⟩,⟨(R u117 Z2833 117),(R Z5685 u102 102),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R Z302 u15 15),(R Z4016 u78 78),Z6740,(R Z302 u15 15)⟩,⟨Z1224,(R Z4705 u127 127),Z7491,Z1224⟩,⟨Z2221,(R (R Z5293 u48 48) u87 87),Z2221,Z2221⟩,⟨(R u57 Z3002 57),Z5803,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4228 u48 48) u87 87),Z6897,(R u4 Z554 4)⟩,⟨(R Z1473 u31 31),(R (R Z4805 u78 78) u91 91),(R Z7840 u116 116),(R Z1473 u31 31)⟩,⟨Z2412,(R Z5407 u127 127),Z2412,Z2412⟩,⟨Z3359,(R Z5870 u127 127),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z746 79),(R Z4390 u93 93),Z7083,(R u79 Z746 79)⟩,⟨(R u4 Z1827 4),(R Z4896 u78 78),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2669,(R (R Z5529 u93 93) u102 102),Z2669,Z2669⟩,⟨Z3579,Z6202,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3835,Z6542,(R u4 Z153 4)⟩,⟨(R u53 Z1041 53),Z4629,(R Z7393 u116 116),(R u53 Z1041 53)⟩,⟨(R Z2080 u102 102),(R Z5192 u127 127),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R (R Z2910 u116 116) u128 128),(R Z5702 u102 102),(R (R Z2910 u116 116) u128 128),(R (R Z2910 u116 116) u128 128)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4040 u78 78),Z6776,(R u4 Z353 4)⟩,⟨Z1300,(R Z4729 u127 127),Z7567,Z1300⟩,⟨(R (R Z2265 u42 42) u48 48),(R (R Z5313 u91 91) u93 93),(R (R Z2265 u42 42) u48 48),(R (R Z2265 u42 42) u48 48)⟩,⟨Z3072,(R Z5820 u48 48),Z3072,Z3072⟩⟩,⟨⟨(R u68 Z590 68),(R Z4258 u93 93),Z6940,(R u68 Z590 68)⟩,⟨(R (R Z1551 u78 78) u93 93),(R (R (R Z4825 u78 78) u93 93) u127 127),(R (R Z1551 u78 78) u93 93),(R (R Z1551 u78 78) u93 93)⟩,⟨(R Z2448 u127 127),(R (R Z5445 u91 91) u102 102),(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3422,Z6002,Z3422,Z3422⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R (R Z4418 u93 93) u127 127),Z7124,(R u96 (R u79 Z792 79) 96)⟩,⟨(R u53 Z1874 53),(R Z5074 u93 93),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2728 53),(R Z5556 u93 93),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3635,Z6270,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3696,Z6354,(R u1 Z13 1)⟩,⟨Z897,(R Z4504 u102 102),Z7196,Z897⟩,⟨Z1950,(R Z5111 u93 93),Z1950,Z1950⟩,⟨Z2753,(R Z5578 u93 93),Z2753,Z2753⟩⟩,⟨⟨(R u68 Z174 68),Z3884,Z6634,(R u68 Z174 68)⟩,⟨Z1116,(R Z4666 u48 48),Z7434,Z1116⟩,⟨(R u106 Z2167 106),(R (R Z5231 u87 87) u93 93),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u121 Z2937 121),(R Z5732 u48 48),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4157,Z6823,(R u65 Z424 65)⟩,⟨Z1339,(R (R (R Z4772 u78 78) u87 87) u102 102),Z7691,Z1339⟩,⟨Z2295,(R Z5361 u102 102),Z2295,Z2295⟩,⟨Z3183,(R Z5841 u48 48),Z3183,Z3183⟩⟩,⟨⟨Z661,(R Z4309 u127 127),(R Z7020 u116 116),Z661⟩,⟨Z1724,(R Z4868 u78 78),Z1724,Z1724⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z5485 u91 91),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3491,Z6082,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3754,Z6422,(R u65 Z32 65)⟩,⟨Z942,Z4542,(R Z7281 u116 116),Z942⟩,⟨Z2012,Z5159,Z2012,Z2012⟩,⟨(R u117 Z2788 117),(R Z5672 u102 102),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z243,(R Z3987 u78 78),Z6717,Z243⟩,⟨Z1183,(R Z4689 u127 127),Z7469,Z1183⟩,⟨Z2194,(R Z5277 u87 87),Z2194,Z2194⟩,⟨(R u121 Z2974 121),(R Z5789 u48 48),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z493,(R Z4190 u87 87),(R Z6861 u116 116),Z493⟩,⟨(R u96 Z1431 96),(R Z4791 u78 78),(R Z7801 u116 116),(R u96 Z1431 96)⟩,⟨Z2348,Z5394,Z2348,Z2348⟩,⟨Z3323,Z5858,Z3323,Z3323⟩⟩,⟨⟨(R u95 (R u79 Z734 79) 95),(R Z4353 u91 91),Z7068,(R u95 (R u79 Z734 79) 95)⟩,⟨Z1796,(R (R Z4884 u48 48) u78 78),Z1796,Z1796⟩,⟨Z2623,(R Z5504 u91 91),Z2623,Z2623⟩,⟨Z3545,Z6150,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3795,Z6493,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z990 4),Z4609,Z7337,(R u4 Z990 4)⟩,⟨(R Z2055 u48 48),(R (R Z5177 u48 48) u127 127),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z2866,(R (R Z5689 u48 48) u102 102),Z2866,Z2866⟩⟩,⟨⟨(R u79 Z322 79),(R (R Z4021 u48 48) u78 78),(R Z6746 u116 116),(R u79 Z322 79)⟩,⟨Z1235,Z4715,Z7504,Z1235⟩,⟨Z2225,(R (R (R Z5297 u48 48) u87 87) u127 127),Z2225,Z2225⟩,⟨(R u57 Z3012 57),Z5808,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4237 u87 87),Z6907,(R u4 Z561 4)⟩,⟨Z1507,(R (R Z4810 u78 78) u91 91),Z1507,Z1507⟩,⟨(R (R Z2423 u15 15) u48 48),(R Z5414 u127 127),(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩,⟨Z3380,Z5954,Z3380,Z3380⟩⟩,⟨⟨(R u95 (R u79 Z750 79) 95),(R Z4397 u93 93),Z7095,(R u95 (R u79 Z750 79) 95)⟩,⟨(R u4 Z1834 4),(R (R Z4900 u78 78) u127 127),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2677,(R Z5534 u93 93),Z2677,Z2677⟩,⟨Z3585,Z6218,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3854,Z6550,(R u4 Z158 4)⟩,⟨(R (R Z1070 u87 87) u93 93),Z4637,Z7401,(R (R Z1070 u87 87) u93 93)⟩,⟨(R u57 Z2095 57),(R Z5200 u87 87),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2917 57),(R (R Z5706 u102 102) u127 127),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4044 u78 78),Z6782,(R u68 Z367 68)⟩,⟨Z1311,(R Z4752 u78 78),Z7593,Z1311⟩,⟨(R u106 Z2269 106),(R Z5323 u91 91),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R (R Z3099 u116 116) u128 128),Z5824,(R (R Z3099 u116 116) u128 128),(R (R Z3099 u116 116) u128 128)⟩⟩,⟨⟨Z609,Z4277,Z6946,Z609⟩,⟨(R u96 (R u95 Z1637 95) 96),(R (R (R Z4842 u48 48) u78 78) u102 102),(R u96 (R u95 Z1637 95) 96),(R u96 (R u95 Z1637 95) 96)⟩,⟨Z2485,(R (R Z5452 u91 91) u102 102),Z2485,Z2485⟩,⟨Z3428,Z6018,Z3428,Z3428⟩⟩,⟨⟨(R u96 Z804 96),(R Z4472 u102 102),Z7134,(R u96 Z804 96)⟩,⟨(R u117 Z1911 117),Z5085,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2735 53),(R Z5560 u93 93),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3644,(R Z6286 u116 116),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3727,Z6370,(R u65 Z20 65)⟩,⟨Z908,(R (R Z4510 u102 102) u127 127),Z7202,Z908⟩,⟨Z1985,(R (R Z5131 u48 48) u102 102),Z1985,Z1985⟩,⟨(R u53 Z2757 53),(R Z5582 u93 93),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u1 Z186 1),(R Z3914 u91 91),Z6654,(R u1 Z186 1)⟩,⟨Z1122,(R (R Z4672 u48 48) u127 127),Z7445,Z1122⟩,⟨(R u106 Z2177 106),(R (R Z5247 u87 87) u102 102),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 Z2942 121),(R (R Z5737 u48 48) u127 127),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4165,Z6831,(R u65 Z431 65)⟩,⟨(R Z1363 u31 31),(R (R (R Z4777 u48 48) u78 78) u87 87),Z7727,(R Z1363 u31 31)⟩,⟨Z2318,Z5370,Z2318,Z2318⟩,⟨(R Z3206 u128 128),(R Z5845 u48 48),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z665,(R (R Z4322 u91 91) u102 102),Z7038,Z665⟩,⟨(R u106 Z1752 106),(R Z4872 u78 78),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z5490 u48 48) u91 91),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3498,Z6106,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3775,Z6438,(R u4 (R u1 Z36 1) 4)⟩,⟨(R (R Z968 u87 87) u91 91),Z4548,Z7296,(R (R Z968 u87 87) u91 91)⟩,⟨Z2021,(R Z5164 u127 127),Z2021,Z2021⟩,⟨(R u53 Z2809 53),(R Z5677 u102 102),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z251,(R (R Z3993 u78 78) u93 93),Z6727,Z251⟩,⟨(R Z1203 u32 32),Z4694,Z7474,(R Z1203 u32 32)⟩,⟨Z2204,(R Z5283 u87 87),Z2204,Z2204⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z5795 u127 127),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨Z517,(R (R Z4205 u87 87) u102 102),(R Z6872 u116 116),Z517⟩,⟨Z1436,(R Z4795 u78 78),(R Z7810 u116 116),Z1436⟩,⟨Z2368,(R Z5398 u48 48),Z2368,Z2368⟩,⟨Z3335,(R Z5862 u127 127),Z3335,Z3335⟩⟩,⟨⟨(R u79 Z738 79),(R Z4364 u91 91),Z7072,(R u79 Z738 79)⟩,⟨Z1813,(R (R (R Z4888 u48 48) u78 78) u127 127),Z1813,Z1813⟩,⟨Z2658,(R (R Z5508 u91 91) u127 127),Z2658,Z2658⟩,⟨Z3563,Z6170,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3801,Z6510,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1008 68),Z4614,Z7349,(R u68 Z1008 68)⟩,⟨Z2064,(R Z5182 u127 127),Z2064,Z2064⟩,⟨(R u64 Z2876 64),(R Z5693 u102 102),(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4029 u78 78),Z6760,(R u4 Z339 4)⟩,⟨(R u121 Z1270 121),(R Z4719 u127 127),(R Z7510 u116 116),(R u121 Z1270 121)⟩,⟨Z2237,(R Z5304 u87 87),Z2237,Z2237⟩,⟨(R u121 Z3027 121),Z5812,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4244 u87 87),Z6919,(R u68 Z574 68)⟩,⟨Z1517,(R (R Z4815 u78 78) u93 93),Z1517,Z1517⟩,⟨(R u79 Z2431 79),(R (R (R Z5419 u91 91) u93 93) u102 102),(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3386,Z5970,Z3386,Z3386⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R Z4405 u93 93),Z7107,(R (R Z779 u15 15) u32 32)⟩,⟨(R u68 Z1848 68),(R Z5057 u87 87),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2690,(R Z5539 u93 93),Z2690,Z2690⟩,⟨Z3593,Z6238,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3868,Z6556,(R u68 Z162 68)⟩,⟨Z1090,(R Z4645 u127 127),Z7412,Z1090⟩,⟨(R u57 Z2102 57),(R Z5205 u87 87),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2922 57),Z5719,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4122 u87 87),Z6789,(R u68 Z377 68)⟩,⟨Z1317,(R Z4759 u78 78),Z7646,Z1317⟩,⟨Z2273,(R Z5331 u93 93),Z2273,Z2273⟩,⟨(R (R Z3103 u116 116) u128 128),Z5828,(R (R Z3103 u116 116) u128 128),(R (R Z3103 u116 116) u128 128)⟩⟩,⟨⟨(R Z625 u15 15),(R Z4285 u48 48),Z6956,(R Z625 u15 15)⟩,⟨(R u96 Z1644 96),(R (R Z4846 u78 78) u102 102),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2493,(R Z5460 u91 91),Z2493,Z2493⟩,⟨Z3451,Z6034,Z3451,Z3451⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4485 u48 48) u102 102),Z7159,(R u65 Z849 65)⟩,⟨Z1929,(R Z5094 u91 91),Z1929,Z1929⟩,⟨(R u117 Z2739 117),(R Z5564 u93 93),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3651,Z6306,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3733,Z6386,(R u65 Z24 65)⟩,⟨Z915,Z4521,(R Z7225 u116 116),Z915⟩,⟨Z1998,Z5139,Z1998,Z1998⟩,⟨(R u53 Z2761 53),(R (R Z5586 u93 93) u127 127),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3950,Z6674,(R u65 Z208 65)⟩,⟨Z1126,Z4678,Z7449,Z1126⟩,⟨(R u106 Z2183 106),(R (R Z5256 u87 87) u102 102),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z2946,Z5745,Z2946,Z2946⟩⟩,⟨⟨Z461,Z4174,Z6842,Z461⟩,⟨Z1396,(R (R Z4781 u78 78) u87 87),Z7754,Z1396⟩,⟨Z2325,(R Z5383 u48 48),Z2325,Z2325⟩,⟨(R u64 Z3219 64),(R (R Z5849 u48 48) u127 127),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨Z669,(R Z4337 u91 91),Z7055,Z669⟩,⟨Z1771,(R (R Z4876 u48 48) u78 78),Z1771,Z1771⟩,⟨Z2582,(R Z5494 u91 91),Z2582,Z2582⟩,⟨Z3505,Z6118,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3782,Z6454,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z976 4),Z4589,Z7303,(R u4 Z976 4)⟩,⟨Z2027,Z5169,Z2027,Z2027⟩,⟨(R u53 Z2819 53),(R Z5681 u102 102),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R (R Z279 u78 78) u102 102),(R (R Z4004 u78 78) u102 102),Z6735,(R (R Z279 u78 78) u102 102)⟩,⟨(R u96 Z1219 96),Z4699,Z7479,(R u96 Z1219 96)⟩,⟨Z2216,(R Z5289 u87 87),Z2216,Z2216⟩,⟨(R u121 (R u106 Z2982 106) 121),(R Z5799 u48 48),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4218 u87 87),Z6886,(R Z543 u91 91)⟩,⟨(R Z1469 u31 31),(R (R (R Z4799 u78 78) u91 91) u93 93),(R Z7830 u116 116),(R Z1469 u31 31)⟩,⟨(R u106 Z2380 106),(R (R Z5402 u48 48) u127 127),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3352,Z5866,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4373 u93 93) u102 102),Z7078,(R u79 Z742 79)⟩,⟨Z1817,(R Z4892 u78 78),Z1817,Z1817⟩,⟨(R Z2663 u116 116),(R (R (R Z5525 u48 48) u93 93) u102 102),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3570,Z6186,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3809,(R Z6526 u116 116),(R u4 Z149 4)⟩,⟨Z1023,(R Z4621 u48 48),Z7380,Z1023⟩,⟨Z2076,Z5188,Z2076,Z2076⟩,⟨(R (R Z2906 u116 116) u128 128),(R (R Z5697 u102 102) u127 127),(R (R Z2906 u116 116) u128 128),(R (R Z2906 u116 116) u128 128)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4035 u78 78),Z6768,(R u4 Z346 4)⟩,⟨Z1293,Z4724,(R Z7520 u116 116),Z1293⟩,⟨Z2241,(R (R Z5309 u87 87) u127 127),Z2241,Z2241⟩,⟨(R u64 Z3065 64),(R Z5816 u127 127),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4250 u87 87) u127 127),Z6933,(R u68 Z583 68)⟩,⟨(R u96 Z1537 96),(R (R Z4821 u78 78) u93 93),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2438,(R (R Z5427 u91 91) u93 93),Z2438,Z2438⟩,⟨Z3413,Z5986,Z3413,Z3413⟩⟩,⟨⟨(R (R (R Z783 u15 15) u32 32) u48 48),(R Z4410 u93 93),Z7114,(R (R (R Z783 u15 15) u32 32) u48 48)⟩,⟨(R u68 Z1859 68),(R Z5067 u87 87),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2723 53),(R (R Z5552 u48 48) u93 93),(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3613,Z6253,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3876,(R Z6562 u116 116),(R u68 Z166 68)⟩,⟨Z1099,(R Z4652 u48 48),Z7419,Z1099⟩,⟨(R u121 Z2121 121),(R (R (R Z5215 u48 48) u87 87) u91 91),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2929 57),Z5723,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z387,(R Z4130 u91 91),Z6794,Z387⟩,⟨Z1325,(R Z4763 u78 78),(R Z7665 u116 116),Z1325⟩,⟨(R u106 Z2279 106),(R Z5336 u93 93),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z5833,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z653,Z4293,Z6976,Z653⟩,⟨(R u1 Z1663 1),(R Z4851 u78 78),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2502,(R (R Z5474 u48 48) u91 91),Z2502,Z2502⟩,⟨Z3469,Z6050,Z3469,Z3469⟩⟩,⟨⟨Z875,(R Z4492 u102 102),(R Z7170 u116 116),Z875⟩,⟨Z1937,(R Z5100 u91 91),Z1937,Z1937⟩,⟨(R u117 Z2743 117),(R (R Z5568 u48 48) u93 93),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3677,Z6322,Z3677,Z3677⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3689,Z6338,(R u1 Z6 1)⟩,⟨Z890,(R Z4498 u102 102),Z7189,Z890⟩,⟨Z1947,(R (R Z5108 u48 48) u93 93),Z1947,Z1947⟩,⟨(R u117 Z2749 117),(R Z5574 u93 93),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z171 68),Z3881,Z6618,(R u68 Z171 68)⟩,⟨Z1107,(R Z4661 u48 48),Z7429,Z1107⟩,⟨(R u106 Z2163 106),(R (R Z5226 u87 87) u93 93),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u121 Z2934 121),Z5729,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4145,Z6808,(R u65 Z418 65)⟩,⟨Z1336,(R (R Z4768 u78 78) u87 87),Z7682,Z1336⟩,⟨Z2285,(R (R Z5356 u48 48) u102 102),Z2285,Z2285⟩,⟨(R u64 Z3170 64),(R Z5838 u48 48),(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩,⟨⟨Z658,Z4302,Z6998,Z658⟩,⟨Z1706,(R Z4856 u78 78),Z1706,Z1706⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z5480 u91 91) u127 127),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3475,Z6070,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3741,Z6409,(R u65 Z29 65)⟩,⟨Z938,Z4537,(R Z7246 u116 116),Z938⟩,⟨Z2008,Z5146,Z2008,Z2008⟩,⟨(R u117 Z2783 117),(R Z5660 u102 102),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z3984 u78 78) u87 87),(R Z6702 u116 116),(R u65 Z219 65)⟩,⟨(R Z1151 u31 31),Z4683,Z7465,(R Z1151 u31 31)⟩,⟨(R u106 Z2188 106),(R Z5265 u87 87),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u57 Z2953 57),Z5750,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u106 Z476 106),Z4184,Z6858,(R u106 Z476 106)⟩,⟨Z1418,(R (R Z4787 u78 78) u102 102),(R Z7764 u116 116),Z1418⟩,⟨Z2345,(R Z5390 u48 48),Z2345,Z2345⟩,⟨(R u64 Z3275 64),Z5855,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩,⟨⟨Z677,(R Z4349 u91 91),Z7064,Z677⟩,⟨Z1789,(R Z4881 u78 78),Z1789,Z1789⟩,⟨(R Z2610 u116 116),(R Z5501 u91 91),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3534,Z6138,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3789,Z6478,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z986 4),Z4605,Z7321,(R u4 Z986 4)⟩,⟨Z2036,(R Z5174 u48 48),Z2036,Z2036⟩,⟨(R u117 Z2835 117),(R (R Z5686 u102 102) u127 127),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4017 u78 78),Z6742,(R Z303 u15 15)⟩,⟨(R u96 Z1226 96),(R Z4706 u127 127),Z7494,(R u96 Z1226 96)⟩,⟨Z2222,(R (R Z5294 u48 48) u87 87),Z2222,Z2222⟩,⟨(R u57 Z3003 57),Z5804,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4230 u87 87),Z6902,(R u4 Z555 4)⟩,⟨Z1500,(R (R (R Z4806 u48 48) u78 78) u91 91),Z7843,Z1500⟩,⟨Z2413,(R Z5411 u127 127),Z2413,Z2413⟩,⟨Z3373,(R Z5871 u127 127),Z3373,Z3373⟩⟩,⟨⟨(R u95 (R u79 Z747 79) 95),(R (R Z4393 u48 48) u93 93),Z7085,(R u95 (R u79 Z747 79) 95)⟩,⟨(R u4 Z1828 4),(R (R Z4897 u78 78) u127 127),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2671,(R (R Z5530 u93 93) u102 102),Z2671,Z2671⟩,⟨Z3581,Z6206,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3837,Z6545,(R u4 Z154 4)⟩,⟨(R u53 Z1043 53),Z4633,Z7398,(R u53 Z1043 53)⟩,⟨Z2081,(R (R Z5193 u87 87) u91 91),Z2081,Z2081⟩,⟨(R (R Z2911 u116 116) u128 128),(R Z5703 u102 102),(R (R Z2911 u116 116) u128 128),(R (R Z2911 u116 116) u128 128)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4041 u78 78),(R Z6777 u116 116),(R u68 Z361 68)⟩,⟨Z1302,(R Z4730 u127 127),(R Z7576 u116 116),Z1302⟩,⟨(R Z2266 u42 42),(R (R Z5315 u91 91) u102 102),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3076,(R Z5821 u48 48),Z3076,Z3076⟩⟩,⟨⟨(R u68 Z592 68),(R Z4265 u102 102),Z6941,(R u68 Z592 68)⟩,⟨(R u96 (R u95 Z1633 95) 96),(R (R Z4838 u78 78) u102 102),(R u96 (R u95 Z1633 95) 96),(R u96 (R u95 Z1633 95) 96)⟩,⟨Z2481,(R (R Z5446 u91 91) u102 102),Z2481,Z2481⟩,⟨Z3424,Z6006,Z3424,Z3424⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z4420 u93 93) u127 127),Z7129,(R u79 Z793 79)⟩,⟨(R u53 Z1879 53),Z5080,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2729 53),(R Z5557 u93 93),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3639,Z6274,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3719,Z6358,(R u1 Z14 1)⟩,⟨Z899,(R Z4505 u102 102),Z7197,Z899⟩,⟨Z1977,(R Z5112 u93 93),Z1977,Z1977⟩,⟨(R u53 Z2754 53),(R Z5579 u93 93),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z175,Z3885,Z6638,Z175⟩,⟨Z1118,(R Z4667 u48 48),Z7439,Z1118⟩,⟨(R u106 Z2173 106),(R (R Z5232 u87 87) u93 93),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z2938 121),(R Z5734 u48 48),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4161 u48 48),Z6825,(R u65 Z427 65)⟩,⟨Z1340,(R (R Z4773 u78 78) u87 87),Z7693,Z1340⟩,⟨Z2299,(R (R Z5362 u102 102) u127 127),Z2299,Z2299⟩,⟨Z3203,(R (R Z5842 u48 48) u127 127),Z3203,Z3203⟩⟩,⟨⟨Z662,(R Z4310 u127 127),(R Z7025 u116 116),Z662⟩,⟨(R Z1734 u42 42),(R (R Z4869 u48 48) u78 78),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5486 u91 91),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3493,Z6086,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3756,Z6426,(R u65 Z33 65)⟩,⟨(R (R Z964 u87 87) u91 91),Z4544,Z7287,(R (R Z964 u87 87) u91 91)⟩,⟨Z2013,Z5161,Z2013,Z2013⟩,⟨Z2806,(R (R Z5673 u48 48) u102 102),Z2806,Z2806⟩⟩,⟨⟨Z248,(R Z3988 u78 78),Z6719,Z248⟩,⟨Z1185,(R Z4690 u127 127),Z7470,Z1185⟩,⟨Z2196,(R (R Z5278 u48 48) u87 87),Z2196,Z2196⟩,⟨(R u121 (R u106 Z2975 106) 121),Z5792,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨Z509,(R (R Z4193 u87 87) u91 91),Z6866,Z509⟩,⟨(R u96 Z1432 96),(R (R Z4792 u48 48) u78 78),Z7803,(R u96 Z1432 96)⟩,⟨Z2356,Z5395,Z2356,Z2356⟩,⟨Z3325,(R Z5859 u127 127),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z735 79),(R Z4354 u91 91),Z7069,(R u79 Z735 79)⟩,⟨Z1802,(R (R Z4885 u48 48) u78 78),Z1802,Z1802⟩,⟨Z2634,(R (R Z5505 u91 91) u127 127),Z2634,Z2634⟩,⟨Z3547,Z6154,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3797,Z6494,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z999 68),Z4610,Z7339,(R u68 Z999 68)⟩,⟨(R Z2056 u48 48),Z5179,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u64 Z2868 64),(R (R Z5690 u48 48) u102 102),(R u64 Z2868 64),(R u64 Z2868 64)⟩⟩,⟨⟨(R Z330 u87 87),(R (R Z4024 u48 48) u78 78),Z6748,(R Z330 u87 87)⟩,⟨(R u57 Z1239 57),Z4716,Z7506,(R u57 Z1239 57)⟩,⟨Z2230,(R Z5299 u87 87),Z2230,Z2230⟩,⟨(R u57 Z3013 57),Z5809,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4238 u87 87),Z6910,(R u4 Z563 4)⟩,⟨Z1508,(R (R Z4811 u78 78) u91 91),Z1508,Z1508⟩,⟨(R (R Z2425 u15 15) u48 48),Z5415,(R (R Z2425 u15 15) u48 48),(R (R Z2425 u15 15) u48 48)⟩,⟨Z3382,Z5958,Z3382,Z3382⟩⟩,⟨⟨(R u95 (R u79 Z751 79) 95),(R Z4398 u93 93),Z7096,(R u95 (R u79 Z751 79) 95)⟩,⟨(R u4 Z1836 4),(R Z4901 u78 78),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2678,(R (R Z5535 u48 48) u93 93),Z2678,Z2678⟩,⟨Z3586,Z6222,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3859,Z6553,(R u68 Z159 68)⟩,⟨Z1076,Z4638,Z7404,Z1076⟩,⟨(R u57 Z2097 57),(R (R Z5201 u48 48) u87 87),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z2918 57),(R (R Z5707 u102 102) u127 127),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4046 u78 78) u127 127),Z6783,(R u68 Z371 68)⟩,⟨Z1312,(R (R Z4753 u78 78) u91 91),Z7627,Z1312⟩,⟨(R u106 Z2270 106),(R Z5325 u91 91),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R (R Z3100 u116 116) u128 128),Z5825,(R (R Z3100 u116 116) u128 128),(R (R Z3100 u116 116) u128 128)⟩⟩,⟨⟨Z618,Z4278,Z6947,Z618⟩,⟨(R u96 (R u95 Z1638 95) 96),(R (R Z4843 u78 78) u102 102),(R u96 (R u95 Z1638 95) 96),(R u96 (R u95 Z1638 95) 96)⟩,⟨Z2487,(R (R (R Z5453 u91 91) u102 102) u127 127),Z2487,Z2487⟩,⟨Z3430,(R Z6021 u116 116),Z3430,Z3430⟩⟩,⟨⟨(R u1 Z814 1),(R Z4478 u102 102),(R Z7135 u116 116),(R u1 Z814 1)⟩,⟨(R u117 Z1913 117),Z5086,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2736 53),(R Z5561 u93 93),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3645,Z6294,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3729,Z6374,(R u65 Z21 65)⟩,⟨Z911,(R (R Z4512 u102 102) u127 127),Z7216,Z911⟩,⟨Z1986,(R Z5134 u102 102),Z1986,Z1986⟩,⟨(R u53 Z2758 53),(R (R Z5583 u93 93) u127 127),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z202 65),(R Z3915 u91 91),Z6658,(R u65 Z202 65)⟩,⟨Z1123,Z4674,Z7446,Z1123⟩,⟨(R u106 Z2178 106),(R (R Z5250 u87 87) u102 102),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u121 Z2943 121),Z5741,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z436,Z4166,Z6835,Z436⟩,⟨(R Z1364 u31 31),(R (R Z4778 u78 78) u87 87),(R Z7730 u116 116),(R Z1364 u31 31)⟩,⟨Z2319,Z5371,Z2319,Z2319⟩,⟨(R Z3207 u128 128),(R (R Z5846 u48 48) u127 127),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z666,(R Z4325 u91 91),Z7042,Z666⟩,⟨(R Z1761 u102 102),(R Z4873 u78 78),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2560,(R (R Z5491 u48 48) u91 91),Z2560,Z2560⟩,⟨Z3500,Z6109,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3776,(R Z6442 u116 116),(R u4 (R u1 Z37 1) 4)⟩,⟨(R (R Z969 u87 87) u91 91),(R Z4549 u127 127),Z7297,(R (R Z969 u87 87) u91 91)⟩,⟨Z2024,(R Z5165 u48 48),Z2024,Z2024⟩,⟨(R u53 Z2810 53),(R Z5678 u102 102),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z257,(R (R Z3994 u78 78) u93 93),Z6731,Z257⟩,⟨Z1205,Z4696,Z7475,Z1205⟩,⟨Z2207,(R (R Z5284 u87 87) u127 127),Z2207,Z2207⟩,⟨(R u121 Z2979 121),(R Z5796 u48 48),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z518 u15 15),(R (R Z4206 u87 87) u102 102),Z6878,(R Z518 u15 15)⟩,⟨(R u96 Z1438 96),(R Z4796 u78 78),(R Z7821 u116 116),(R u96 Z1438 96)⟩,⟨(R (R Z2374 u42 42) u48 48),(R Z5399 u48 48),(R (R Z2374 u42 42) u48 48),(R (R Z2374 u42 42) u48 48)⟩,⟨Z3337,Z5863,Z3337,Z3337⟩⟩,⟨⟨(R u95 (R u79 Z739 79) 95),(R (R Z4365 u91 91) u127 127),Z7075,(R u95 (R u79 Z739 79) 95)⟩,⟨Z1814,(R Z4889 u78 78),Z1814,Z1814⟩,⟨(R Z2660 u116 116),(R (R Z5521 u93 93) u102 102),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3564,Z6174,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3803,Z6514,(R u4 Z144 4)⟩,⟨(R u68 Z1010 68),Z4616,Z7358,(R u68 Z1010 68)⟩,⟨Z2065,Z5184,Z2065,Z2065⟩,⟨(R u64 Z2877 64),(R Z5694 u102 102),(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4032 u78 78),Z6764,(R u4 Z340 4)⟩,⟨(R u121 Z1271 121),Z4721,Z7512,(R u121 Z1271 121)⟩,⟨Z2238,(R (R Z5306 u87 87) u127 127),Z2238,Z2238⟩,⟨(R u121 Z3028 121),(R Z5813 u127 127),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4245 u87 87),Z6920,(R u68 Z577 68)⟩,⟨Z1518,(R (R Z4817 u78 78) u93 93),Z1518,Z1518⟩,⟨Z2432,(R (R Z5422 u91 91) u93 93),Z2432,Z2432⟩,⟨Z3388,Z5974,Z3388,Z3388⟩⟩,⟨⟨(R (R Z780 u15 15) u48 48),(R Z4406 u93 93),Z7108,(R (R Z780 u15 15) u48 48)⟩,⟨(R u68 Z1851 68),(R (R Z5058 u87 87) u91 91),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2691,(R Z5540 u93 93),Z2691,Z2691⟩,⟨Z3594,Z6242,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3873,Z6557,(R u68 Z163 68)⟩,⟨Z1093,(R Z4646 u127 127),Z7413,Z1093⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5206 u87 87),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z2926 57),Z5720,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z378 68),Z4125,Z6790,(R u68 Z378 68)⟩,⟨Z1319,(R Z4760 u78 78),Z7648,Z1319⟩,⟨Z2274,(R Z5332 u93 93),Z2274,Z2274⟩,⟨(R (R Z3104 u116 116) u128 128),Z5830,(R (R Z3104 u116 116) u128 128),(R (R Z3104 u116 116) u128 128)⟩⟩,⟨⟨(R u79 Z638 79),(R Z4286 u48 48),Z6964,(R u79 Z638 79)⟩,⟨(R u96 Z1646 96),(R (R Z4847 u78 78) u102 102),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2495,(R Z5461 u91 91),Z2495,Z2495⟩,⟨Z3454,Z6038,Z3454,Z3454⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4486 u48 48) u102 102),Z7160,(R u65 Z851 65)⟩,⟨Z1931,(R (R Z5095 u48 48) u91 91),Z1931,Z1931⟩,⟨(R u117 Z2740 117),(R (R Z5565 u93 93) u127 127),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3671,Z6309,Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3735,Z6390,(R u65 Z25 65)⟩,⟨Z916,(R Z4525 u48 48),Z7227,Z916⟩,⟨Z2001,Z5142,Z2001,Z2001⟩,⟨(R u53 Z2762 53),(R Z5654 u102 102),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3962,Z6678,(R u65 Z212 65)⟩,⟨Z1127,Z4679,Z7450,Z1127⟩,⟨(R u106 Z2184 106),(R (R (R Z5257 u87 87) u102 102) u127 127),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u57 Z2947 57),(R Z5746 u127 127),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z462 u42 42),Z4177,Z6843,(R Z462 u42 42)⟩,⟨Z1397,(R (R Z4782 u78 78) u87 87),Z7755,Z1397⟩,⟨Z2328,Z5386,Z2328,Z2328⟩,⟨(R Z3237 u31 31),(R Z5850 u48 48),(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩,⟨⟨Z670,(R (R Z4342 u48 48) u91 91),Z7056,Z670⟩,⟨Z1773,(R Z4877 u78 78),Z1773,Z1773⟩,⟨Z2583,(R Z5495 u91 91),Z2583,Z2583⟩,⟨Z3527,Z6122,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3783,Z6462,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z978 4),(R Z4596 u48 48),Z7304,(R u4 Z978 4)⟩,⟨Z2028,Z5170,Z2028,Z2028⟩,⟨(R u53 Z2820 53),(R Z5682 u102 102),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R (R Z280 u78 78) u102 102),(R Z4005 u78 78),Z6736,(R (R Z280 u78 78) u102 102)⟩,⟨Z1221,Z4701,Z7483,Z1221⟩,⟨Z2217,(R Z5290 u87 87),Z2217,Z2217⟩,⟨Z2999,(R Z5800 u48 48),Z2999,Z2999⟩⟩,⟨⟨Z546,(R Z4221 u87 87),Z6889,Z546⟩,⟨(R Z1470 u31 31),(R (R (R Z4801 u78 78) u91 91) u102 102),(R Z7835 u116 116),(R Z1470 u31 31)⟩,⟨(R u106 Z2386 106),Z5403,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3353,(R Z5867 u127 127),Z3353,Z3353⟩⟩,⟨⟨(R u95 (R u79 Z743 79) 95),(R Z4377 u93 93),Z7079,(R u95 (R u79 Z743 79) 95)⟩,⟨Z1818,(R (R Z4893 u78 78) u127 127),Z1818,Z1818⟩,⟨Z2665,(R (R Z5526 u93 93) u102 102),Z2665,Z2665⟩,⟨Z3572,Z6190,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3823,Z6537,(R u4 Z150 4)⟩,⟨(R u53 Z1027 53),Z4625,Z7384,(R u53 Z1027 53)⟩,⟨(R Z2077 u102 102),(R Z5189 u127 127),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R (R Z2907 u116 116) u128 128),(R Z5698 u102 102),(R (R Z2907 u116 116) u128 128),(R (R Z2907 u116 116) u128 128)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4036 u78 78),Z6769,(R u4 Z347 4)⟩,⟨Z1294,(R Z4725 u127 127),Z7527,Z1294⟩,⟨Z2242,(R Z5310 u87 87),Z2242,Z2242⟩,⟨(R u64 Z3069 64),(R Z5817 u48 48),(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4252 u87 87) u127 127),Z6934,(R u68 Z586 68)⟩,⟨(R u96 Z1539 96),(R (R Z4822 u78 78) u93 93),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u79 Z2440 79),(R (R Z5429 u91 91) u93 93),(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3417,Z5989,Z3417,Z3417⟩⟩,⟨⟨(R (R Z784 u32 32) u48 48),(R Z4412 u93 93),(R Z7116 u116 116),(R (R Z784 u32 32) u48 48)⟩,⟨(R u68 Z1862 68),(R Z5070 u87 87),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2724 53),(R Z5553 u93 93),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3620,Z6254,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3877,Z6602,(R u68 Z167 68)⟩,⟨Z1100,(R Z4653 u48 48),(R Z7421 u116 116),Z1100⟩,⟨(R u121 Z2123 121),(R (R Z5218 u87 87) u91 91),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2930 121),(R Z5724 u127 127),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4133 u93 93),Z6796,(R u1 Z389 1)⟩,⟨Z1326,(R Z4764 u78 78),Z7669,Z1326⟩,⟨(R u106 Z2280 106),(R Z5337 u93 93),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z5834 u127 127),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z654,Z4294,Z6977,Z654⟩,⟨(R u65 Z1689 65),(R (R Z4852 u48 48) u78 78),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2503 u128 128),(R Z5476 u91 91),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3470,Z6054,Z3470,Z3470⟩⟩,⟨⟨Z882,(R Z4493 u102 102),Z7173,Z882⟩,⟨Z1939,(R (R Z5101 u91 91) u127 127),Z1939,Z1939⟩,⟨(R u117 Z2744 117),(R (R Z5569 u48 48) u93 93),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3680,Z6326,Z3680,Z3680⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3691,(R Z6342 u116 116),(R u1 Z9 1)⟩,⟨Z892,(R Z4501 u102 102),Z7190,Z892⟩,⟨Z1948,(R Z5109 u93 93),Z1948,Z1948⟩,⟨(R u117 Z2751 117),(R (R Z5576 u93 93) u127 127),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z172 68),Z3882,(R Z6622 u116 116),(R u68 Z172 68)⟩,⟨Z1113,(R Z4663 u48 48),Z7430,Z1113⟩,⟨(R u106 Z2164 106),(R (R Z5227 u87 87) u93 93),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z2935 121),Z5730,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4153,Z6814,(R u65 Z421 65)⟩,⟨Z1337,(R (R (R Z4769 u78 78) u87 87) u91 91),(R Z7683 u116 116),Z1337⟩,⟨Z2287,(R Z5359 u102 102),Z2287,Z2287⟩,⟨(R u64 Z3171 64),(R Z5839 u48 48),(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨Z659,Z4305,Z7009,Z659⟩,⟨Z1712,(R Z4857 u78 78),Z1712,Z1712⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z5481 u48 48) u91 91),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3488,Z6074,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3746,Z6410,(R u65 Z30 65)⟩,⟨Z940,Z4538,Z7251,Z940⟩,⟨Z2009,(R Z5147 u127 127),Z2009,Z2009⟩,⟨(R u117 Z2784 117),(R Z5661 u102 102),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z225,(R Z3985 u78 78),Z6714,Z225⟩,⟨(R Z1155 u31 31),Z4685,(R Z7466 u116 116),(R Z1155 u31 31)⟩,⟨Z2189,(R Z5266 u87 87),Z2189,Z2189⟩,⟨(R u57 Z2955 57),(R Z5751 u127 127),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u106 Z482 106),(R Z4186 u127 127),Z6859,(R u106 Z482 106)⟩,⟨(R Z1419 u32 32),(R Z4788 u78 78),(R Z7766 u116 116),(R Z1419 u32 32)⟩,⟨Z2346,Z5391,Z2346,Z2346⟩,⟨Z3317,(R Z5856 u127 127),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z732 79),(R Z4350 u91 91),Z7065,(R u79 Z732 79)⟩,⟨Z1790,(R (R Z4882 u78 78) u127 127),Z1790,Z1790⟩,⟨Z2611,(R (R Z5502 u91 91) u127 127),Z2611,Z2611⟩,⟨Z3538,Z6142,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3792,Z6482,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z987 4),Z4606,Z7325,(R u4 Z987 4)⟩,⟨Z2040,(R Z5175 u48 48),Z2040,Z2040⟩,⟨(R u117 Z2844 117),(R (R Z5687 u48 48) u102 102),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z306 u15 15),(R Z4018 u78 78),Z6744,(R Z306 u15 15)⟩,⟨(R u96 Z1228 96),(R Z4708 u127 127),Z7498,(R u96 Z1228 96)⟩,⟨Z2223,(R (R Z5295 u48 48) u87 87),Z2223,Z2223⟩,⟨(R u57 Z3010 57),(R Z5806 u127 127),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4233 u87 87),Z6904,(R u4 Z557 4)⟩,⟨Z1505,(R (R Z4808 u78 78) u91 91),Z1505,Z1505⟩,⟨Z2415,Z5412,Z2415,Z2415⟩,⟨Z3375,(R Z5872 u127 127),Z3375,Z3375⟩⟩,⟨⟨(R u95 (R u79 Z748 79) 95),(R (R Z4394 u48 48) u93 93),Z7087,(R u95 (R u79 Z748 79) 95)⟩,⟨(R u4 Z1831 4),(R Z4898 u78 78),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2672,(R (R (R Z5531 u93 93) u102 102) u127 127),Z2672,Z2672⟩,⟨Z3582,Z6210,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3839,Z6546,(R u4 Z155 4)⟩,⟨(R u117 Z1056 117),Z4634,Z7399,(R u117 Z1056 117)⟩,⟨(R Z2082 u102 102),(R Z5197 u87 87),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u57 Z2914 57),(R (R Z5704 u102 102) u127 127),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4042 u78 78),Z6780,(R u68 Z365 68)⟩,⟨Z1305,(R Z4732 u127 127),(R Z7586 u116 116),Z1305⟩,⟨(R Z2267 u48 48),(R Z5319 u91 91),(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3088,(R (R Z5822 u48 48) u127 127),Z3088,Z3088⟩⟩,⟨⟨Z595,(R Z4266 u102 102),Z6942,Z595⟩,⟨(R u96 (R u95 Z1634 95) 96),(R (R Z4840 u78 78) u102 102),(R u96 (R u95 Z1634 95) 96),(R u96 (R u95 Z1634 95) 96)⟩,⟨Z2482,(R (R (R Z5447 u48 48) u91 91) u102 102),Z2482,Z2482⟩,⟨Z3425,Z6010,Z3425,Z3425⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R Z4469 u102 102),Z7132,(R u96 (R u79 Z794 79) 96)⟩,⟨(R u53 Z1885 53),(R Z5081 u48 48),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2731 53),(R (R Z5558 u93 93) u127 127),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3641,Z6278,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3725,Z6361,(R u1 Z15 1)⟩,⟨Z901,(R Z4506 u102 102),Z7198,Z901⟩,⟨Z1982,(R Z5113 u93 93),Z1982,Z1982⟩,⟨(R u53 Z2755 53),(R (R Z5580 u93 93) u127 127),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u1 Z176 1),Z3886,Z6642,(R u1 Z176 1)⟩,⟨Z1119,(R Z4668 u48 48),Z7440,Z1119⟩,⟨(R u106 Z2174 106),(R (R Z5233 u87 87) u93 93),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u121 Z2939 121),(R Z5735 u48 48),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4162 u48 48),(R Z6827 u116 116),(R u65 Z428 65)⟩,⟨Z1349,(R (R Z4775 u78 78) u87 87),Z7709,Z1349⟩,⟨Z2304,Z5365,Z2304,Z2304⟩,⟨Z3204,(R Z5843 u48 48),Z3204,Z3204⟩⟩,⟨⟨Z663,(R (R Z4314 u91 91) u93 93),(R Z7029 u116 116),Z663⟩,⟨(R Z1736 u42 42),(R Z4870 u78 78),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z5487 u91 91) u127 127),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3495,Z6090,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3757,Z6430,(R u65 Z34 65)⟩,⟨(R Z966 u87 87),Z4545,Z7294,(R Z966 u87 87)⟩,⟨Z2014,Z5162,Z2014,Z2014⟩,⟨(R u53 Z2807 53),(R Z5675 u102 102),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z249,(R (R Z3990 u78 78) u91 91),Z6721,Z249⟩,⟨Z1186,(R Z4692 u127 127),Z7471,Z1186⟩,⟨Z2198,(R Z5281 u87 87),Z2198,Z2198⟩,⟨(R u121 Z2976 121),Z5793,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z514 u15 15),(R (R Z4194 u87 87) u91 91),Z6870,(R Z514 u15 15)⟩,⟨(R u96 Z1433 96),(R Z4793 u78 78),Z7805,(R u96 Z1433 96)⟩,⟨Z2357,(R Z5396 u127 127),Z2357,Z2357⟩,⟨Z3327,Z5860,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z736 79),(R Z4361 u91 91),Z7070,(R u79 Z736 79)⟩,⟨Z1803,(R (R Z4886 u48 48) u78 78),Z1803,Z1803⟩,⟨Z2635,(R Z5506 u91 91),Z2635,Z2635⟩,⟨Z3548,Z6158,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3799,Z6502,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1002 68),Z4612,(R Z7341 u116 116),(R u68 Z1002 68)⟩,⟨Z2061,Z5180,Z2061,Z2061⟩,⟨Z2869,(R (R Z5691 u48 48) u102 102),Z2869,Z2869⟩⟩,⟨⟨Z334,(R Z4025 u78 78),Z6749,Z334⟩,⟨(R u57 Z1242 57),(R Z4717 u127 127),Z7508,(R u57 Z1242 57)⟩,⟨Z2235,(R Z5300 u87 87),Z2235,Z2235⟩,⟨(R u57 Z3014 57),(R Z5810 u127 127),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4241 u87 87),Z6913,(R u4 Z564 4)⟩,⟨Z1509,(R (R (R Z4812 u78 78) u91 91) u127 127),Z1509,Z1509⟩,⟨Z2428,(R Z5416 u127 127),Z2428,Z2428⟩,⟨Z3384,Z5962,Z3384,Z3384⟩⟩,⟨⟨(R u79 Z753 79),(R Z4402 u93 93),Z7097,(R u79 Z753 79)⟩,⟨(R u4 Z1837 4),(R (R Z4902 u78 78) u127 127),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2683,(R Z5537 u93 93),Z2683,Z2683⟩,⟨Z3589,(R Z6226 u116 116),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3861,Z6554,(R u68 Z160 68)⟩,⟨Z1087,Z4642,Z7407,Z1087⟩,⟨(R u57 Z2099 57),(R Z5202 u87 87),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z2920 57),Z5717,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4047 u78 78) u127 127),Z6787,(R u68 Z372 68)⟩,⟨Z1313,(R (R Z4754 u78 78) u93 93),Z7639,Z1313⟩,⟨(R u106 Z2271 106),(R (R Z5326 u91 91) u127 127),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R Z3101 u128 128),Z5826,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z619,Z4281,Z6949,Z619⟩,⟨(R u96 (R u95 Z1640 95) 96),(R (R Z4844 u78 78) u102 102),(R u96 (R u95 Z1640 95) 96),(R u96 (R u95 Z1640 95) 96)⟩,⟨Z2489,(R Z5456 u91 91),Z2489,Z2489⟩,⟨Z3441,(R Z6022 u116 116),Z3441,Z3441⟩⟩,⟨⟨(R u65 Z840 65),(R Z4481 u102 102),Z7149,(R u65 Z840 65)⟩,⟨(R u117 Z1914 117),(R Z5087 u127 127),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2737 117),(R Z5562 u93 93),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3647,Z6298,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3730,Z6378,(R u65 Z22 65)⟩,⟨Z913,Z4517,Z7220,Z913⟩,⟨Z1990,(R Z5136 u102 102),Z1990,Z1990⟩,⟨(R u53 Z2759 53),(R Z5584 u93 93),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3930,Z6662,(R u65 Z206 65)⟩,⟨Z1124,Z4676,Z7447,Z1124⟩,⟨(R u106 Z2179 106),(R (R (R Z5251 u48 48) u87 87) u102 102),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u121 Z2944 121),(R Z5742 u127 127),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z440,Z4169,Z6840,Z440⟩,⟨(R Z1367 u31 31),(R (R Z4779 u78 78) u87 87),Z7750,(R Z1367 u31 31)⟩,⟨Z2320,(R Z5372 u127 127),Z2320,Z2320⟩,⟨(R Z3208 u128 128),(R Z5847 u48 48),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z667,(R Z4328 u91 91),Z7049,Z667⟩,⟨Z1765,(R Z4874 u78 78),Z1765,Z1765⟩,⟨Z2576,(R (R Z5492 u48 48) u91 91),Z2576,Z2576⟩,⟨Z3501,Z6110,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3778,Z6450,(R u4 (R u1 Z38 1) 4)⟩,⟨Z970,(R Z4550 u127 127),Z7301,Z970⟩,⟨Z2025,Z5166,Z2025,Z2025⟩,⟨(R u53 Z2817 53),(R (R Z5679 u102 102) u127 127),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z275 u78 78),(R (R Z3996 u78 78) u93 93),Z6732,(R Z275 u78 78)⟩,⟨(R Z1207 u32 32),Z4697,Z7476,(R Z1207 u32 32)⟩,⟨Z2210,(R (R Z5285 u48 48) u87 87),Z2210,Z2210⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z5797 u48 48),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u79 Z526 79),(R Z4209 u87 87),(R Z6879 u116 116),(R u79 Z526 79)⟩,⟨(R u96 Z1439 96),(R Z4797 u78 78),Z7827,(R u96 Z1439 96)⟩,⟨(R u106 Z2375 106),(R Z5400 u48 48),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3341,Z5864,Z3341,Z3341⟩⟩,⟨⟨(R u79 Z740 79),(R (R Z4366 u91 91) u127 127),Z7076,(R u79 Z740 79)⟩,⟨Z1815,(R Z4890 u78 78),Z1815,Z1815⟩,⟨(R Z2661 u116 116),(R (R Z5523 u93 93) u102 102),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3566,Z6178,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3805,Z6518,(R u4 Z145 4)⟩,⟨(R u68 Z1013 68),(R Z4617 u127 127),Z7359,(R u68 Z1013 68)⟩,⟨Z2066,(R Z5186 u127 127),Z2066,Z2066⟩,⟨Z2878,(R Z5695 u102 102),Z2878,Z2878⟩⟩,⟨⟨(R u4 Z341 4),(R Z4033 u78 78),Z6766,(R u4 Z341 4)⟩,⟨(R (R Z1282 u91 91) u93 93),Z4722,Z7518,(R (R Z1282 u91 91) u93 93)⟩,⟨Z2239,(R Z5307 u87 87),Z2239,Z2239⟩,⟨(R u121 Z3039 121),Z5814,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4246 u87 87),(R Z6930 u116 116),(R u68 Z580 68)⟩,⟨Z1519,(R (R Z4818 u78 78) u93 93),Z1519,Z1519⟩,⟨(R u79 Z2434 79),(R (R Z5423 u91 91) u93 93),(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3390,Z5978,Z3390,Z3390⟩⟩,⟨⟨(R (R (R Z781 u15 15) u32 32) u48 48),(R Z4408 u93 93),Z7112,(R (R (R Z781 u15 15) u32 32) u48 48)⟩,⟨(R u68 Z1853 68),(R Z5065 u87 87),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2692,(R (R Z5541 u93 93) u127 127),Z2692,Z2692⟩,⟨Z3595,Z6246,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3874,Z6558,(R u68 Z164 68)⟩,⟨Z1097,(R Z4649 u48 48),Z7416,Z1097⟩,⟨(R u121 (R u106 Z2115 106) 121),(R (R Z5207 u87 87) u127 127),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u57 Z2927 57),Z5721,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z379 68),Z4126,(R Z6791 u116 116),(R u68 Z379 68)⟩,⟨Z1320,(R (R Z4761 u48 48) u78 78),Z7649,Z1320⟩,⟨Z2275,(R (R Z5333 u48 48) u93 93),Z2275,Z2275⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z5831 u127 127),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u79 Z640 79),Z4289,Z6971,(R u79 Z640 79)⟩,⟨(R u96 Z1649 96),(R (R (R Z4848 u78 78) u102 102) u127 127),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2498,(R Z5462 u91 91),Z2498,Z2498⟩,⟨Z3455,Z6042,Z3455,Z3455⟩⟩,⟨⟨Z859,(R Z4489 u102 102),(R Z7161 u116 116),Z859⟩,⟨Z1933,(R Z5096 u91 91),Z1933,Z1933⟩,⟨(R u117 Z2741 117),(R (R Z5566 u48 48) u93 93),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3674,Z6310,Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3737,(R Z6394 u116 116),(R u65 Z26 65)⟩,⟨Z917,(R Z4528 u48 48),Z7232,Z917⟩,⟨Z2003,Z5143,Z2003,Z2003⟩,⟨(R u53 Z2763 53),(R Z5655 u102 102),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3966,(R Z6682 u116 116),(R u65 Z213 65)⟩,⟨Z1128,Z4680,(R Z7451 u116 116),Z1128⟩,⟨(R u106 Z2185 106),(R Z5259 u87 87),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u57 Z2948 57),Z5747,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z464 u42 42),Z4178,Z6844,(R Z464 u42 42)⟩,⟨Z1398,(R (R (R Z4783 u78 78) u87 87) u127 127),Z7756,Z1398⟩,⟨Z2330,Z5387,Z2330,Z2330⟩,⟨(R u64 Z3265 64),(R (R Z5851 u48 48) u127 127),(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨Z671,(R (R Z4344 u48 48) u91 91),Z7057,Z671⟩,⟨Z1782,(R Z4878 u78 78),Z1782,Z1782⟩,⟨Z2585,(R Z5496 u91 91),Z2585,Z2585⟩,⟨Z3530,Z6126,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3784,Z6466,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z980 4),Z4597,(R Z7305 u116 116),(R u4 Z980 4)⟩,⟨Z2029,(R Z5171 u127 127),Z2029,Z2029⟩,⟨(R u53 Z2821 53),(R Z5683 u102 102),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z281,(R Z4008 u78 78),Z6737,Z281⟩,⟨(R u96 Z1222 96),Z4702,(R Z7484 u116 116),(R u96 Z1222 96)⟩,⟨Z2219,(R (R Z5291 u87 87) u127 127),Z2219,Z2219⟩,⟨(R u57 Z3000 57),(R (R Z5801 u48 48) u127 127),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4222 u87 87),Z6891,(R u4 Z548 4)⟩,⟨(R Z1471 u31 31),(R (R Z4802 u78 78) u91 91),Z7837,(R Z1471 u31 31)⟩,⟨(R (R Z2398 u78 78) u102 102),Z5404,(R (R Z2398 u78 78) u102 102),(R (R Z2398 u78 78) u102 102)⟩,⟨Z3355,(R Z5868 u127 127),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z744 79),(R Z4385 u93 93),(R Z7080 u116 116),(R u79 Z744 79)⟩,⟨(R u4 Z1822 4),(R Z4894 u78 78),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2667,(R (R Z5527 u93 93) u102 102),Z2667,Z2667⟩,⟨Z3574,Z6193,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3830,Z6538,(R u4 Z151 4)⟩,⟨(R u53 Z1032 53),Z4626,(R Z7386 u116 116),(R u53 Z1032 53)⟩,⟨(R Z2078 u102 102),Z5190,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R Z2908 u116 116),(R Z5699 u102 102),(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4037 u78 78),Z6773,(R u4 Z351 4)⟩,⟨Z1296,(R Z4726 u127 127),Z7528,Z1296⟩,⟨(R (R Z2263 u42 42) u48 48),(R (R Z5311 u87 87) u127 127),(R (R Z2263 u42 42) u48 48),(R (R Z2263 u42 42) u48 48)⟩,⟨(R u64 Z3070 64),(R Z5818 u48 48),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4254 u91 91),Z6935,(R u68 Z587 68)⟩,⟨(R u96 Z1541 96),(R (R Z4823 u78 78) u93 93),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u79 Z2442 79),(R (R (R Z5430 u91 91) u93 93) u127 127),(R u79 Z2442 79),(R u79 Z2442 79)⟩,⟨Z3418,Z5990,Z3418,Z3418⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R Z4414 u93 93),Z7118,(R u96 (R u79 Z790 79) 96)⟩,⟨(R Z1865 u116 116),(R Z5071 u87 87),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u53 Z2725 53),(R Z5554 u93 93),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3632,Z6262,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3878,Z6606,(R u68 Z168 68)⟩,⟨Z1101,(R Z4656 u48 48),Z7423,Z1101⟩,⟨(R u121 Z2125 121),(R (R Z5220 u87 87) u91 91),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2931 121),(R Z5725 u48 48),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4134 u93 93),Z6798,(R u1 Z392 1)⟩,⟨Z1328,(R Z4765 u78 78),(R Z7671 u116 116),Z1328⟩,⟨(R u106 Z2281 106),(R Z5338 u93 93),(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z5835,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z655,Z4297,(R Z6980 u116 116),Z655⟩,⟨(R u65 Z1692 65),(R Z4853 u78 78),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2504 u128 128),(R Z5477 u91 91),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3471,Z6058,Z3471,Z3471⟩⟩,⟨⟨Z885,(R Z4494 u102 102),Z7175,Z885⟩,⟨Z1942,(R (R Z5103 u93 93) u102 102),Z1942,Z1942⟩,⟨(R u117 Z2745 117),(R (R Z5570 u48 48) u93 93),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3682,Z6330,Z3682,Z3682⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36341 ok36341)
